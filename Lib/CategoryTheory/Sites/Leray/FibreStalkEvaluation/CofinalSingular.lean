/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantNormalization
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.Topology.Sheaves.ConstantSheaf.GlobalSections
import Mathlib.Topology.Homotopy.LocallyContractible
import Lib.Geometry.Toric.A2.LocalSystem
import Lib.Geometry.Toric.A2.Model
import Lib.Topology.Homotopy.CofinalRetraction

/-!
# The canonical stalk evaluation through singular cohomology

For a continuous map `f` and a point `p` with cofinal retractions onto the fibre
(`CofinalRetractions`), the stalk of `Rⁿf_*ℤ` at `p` is the colimit of the sheaf cohomology of
the preimages of the neighbourhoods of `p`.  On the cofinal preimages, which are metrizable and
locally contractible, sheaf cohomology is singular cohomology (`singularOpenComparison`), and
restriction to the fibre is an isomorphism.  The resulting evaluation `canonicalFibreEvaluation`
is characterized by its values on the singular germs (`cofinalEvaluation_existsUnique`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

/-! ### Local connectedness of locally contractible spaces -/

/-- A locally contractible space is locally connected: the track of a null-homotopy of the
inclusion of a small neighbourhood is a preconnected neighbourhood. -/
theorem locallyConnectedSpace_of_locallyContractible {X : Type*} [TopologicalSpace X]
    (h : LocallyContractibleSpace X) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨V, hVU, hV, c, H⟩ := h x U hU
  obtain ⟨H⟩ := H
  let path : V → Set X := fun v => (fun t : unitInterval => ((H (t, v) : U) : X)) '' univ
  refine ⟨⋃ v, path v, ?_, ?_, ?_⟩
  · refine Filter.mem_of_superset hV ?_
    intro v hv
    refine mem_iUnion.mpr ⟨⟨v, hv⟩, ⟨0, mem_univ _, ?_⟩⟩
    show ((H (0, ⟨v, hv⟩) : U) : X) = v
    rw [H.apply_zero]
    rfl
  · refine isPreconnected_iUnion ⟨(c : X), ?_⟩ ?_
    · refine mem_iInter.mpr fun v => ⟨1, mem_univ _, ?_⟩
      show ((H (1, v) : U) : X) = c
      rw [H.apply_one]
      rfl
    · intro v
      exact isPreconnected_univ.image _
        (continuous_subtype_val.comp (H.continuous.comp (Continuous.prodMk continuous_id
          continuous_const))).continuousOn
  · intro y hy
    obtain ⟨v, hv⟩ := mem_iUnion.mp hy
    obtain ⟨t, -, rfl⟩ := hv
    exact (H (t, v)).2

/-! ### Degree zero values and the singular comparison on an open -/

def constantSheafZeroValue (X : TopCat.{0})
  (a : CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf X Zcoeff) 0) (x : X) : ℤ :=
  let s := ((TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections X).hom.app
    (TopCat.ConstantSheaf.sheaf X Zcoeff)).hom a
  ((TopCat.ConstantSheaf.stalkIso X Zcoeff x).hom.hom
    ((TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X Zcoeff).obj ⊤ x (by trivial)).hom s)).down

def singularOpenComparison {X : TopCat.{0}} (U : Opens X) [MetrizableSpace U]
  (hLC : LocallyContractibleSpace U) (n : ℕ) :
  CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X Zcoeff) n U ≃+ Hco U n :=
  haveI : LocallyConnectedSpace (TopCat.of U) := locallyConnectedSpace_of_locallyContractible hLC
  (TopCat.Sheaf.OpenRestriction.cohomologyEquiv U (TopCat.ConstantSheaf.sheaf X Zcoeff) n).trans
    ((((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of U)) n).mapIso
      (@asIso _ _ _ _
        (CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.openConstantRestrictionHom
          U Zcoeff)
        (CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.openConstantRestrictionHom_isIso
          U Zcoeff))).symm).addCommGroupIsoToAddEquiv.trans
      (allDegreeComparison (TopCat.of U) hLC n).addCommGroupIsoToAddEquiv)

theorem singularOpenComparison_value {X : TopCat.{0}} (U : Opens X) [MetrizableSpace U]
  [LocallyConnectedSpace (TopCat.of U)] (hLC : LocallyContractibleSpace U) (n : ℕ)
  (a : CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X Zcoeff) n U) :
  singularOpenComparison U hLC n a = (allDegreeComparison (TopCat.of U) hLC n).hom.hom
    (CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.intrinsicOpenClass U Zcoeff n a) :=
  rfl

def cofinalSingularGerm {X Y : TopCat.{0}}
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (n : ℕ) (V : Opens Y) (hp : p∈V) [MetrizableSpace ((Opens.map f).obj V)]
  (hLC : LocallyContractibleSpace ((Opens.map f).obj V)) :
  Hco ((Opens.map f).obj V) n →+
    (TopCat.Presheaf.stalk (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X Zcoeff) n).obj p : AddCommGrpCat) :=
  (neighborhoodGerm f p Zcoeff I n (allDegreeNormalization f I n) V hp).hom.comp
    (singularOpenComparison ((Opens.map f).obj V) hLC n).symm.toAddMonoidHom

end Geometry.Toric.A2
