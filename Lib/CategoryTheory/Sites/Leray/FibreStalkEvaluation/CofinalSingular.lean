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
import Lib.Topology.Homotopy.LocallyContractibleConnected

/-!
# The canonical stalk evaluation through singular cohomology

For a continuous map `f` and a point `p` with cofinal retractions onto the fibre
(`CofinalRetractions`), the stalk of `Rⁿf_*ℤ` at `p` is the colimit of the sheaf cohomology of
the preimages of the neighbourhoods of `p`.  On the cofinal preimages, which are metrizable and
locally contractible, sheaf cohomology is singular cohomology (`singularOpenComparison`), and
restriction to the fibre is an isomorphism.  The resulting evaluation `canonicalFibreEvaluation`
is characterized by its values on the singular germs (`cofinalEvaluation_existsUnique`): it is
the stalk-to-fibre map followed by the comparison of the fibre (`canonicalFibreEvaluation_closed`),
an isomorphism in every degree including degree zero (`canonicalFibreEvaluation_isIso`).  In degree
zero the comparison evaluates a class as a locally constant function
(`allDegreeComparison_zero_value`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

/-! ### Degree zero values and the singular comparison on an open -/

def constantSheafZeroValue (X : TopCat.{0})
  (a : CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf X Zcoeff) 0) (x : X) : ℤ :=
  let s := ((TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections X).hom.app
    (TopCat.ConstantSheaf.sheaf X Zcoeff)).hom a
  ((TopCat.ConstantSheaf.stalkIso X Zcoeff x).hom.hom
    ((TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf X Zcoeff).obj ⊤ x (by trivial)).hom s)).down

theorem allDegreeComparison_zero_value (X : TopCat.{0}) [MetrizableSpace X]
  (hLC : LocallyContractibleSpace X)
  (a : CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf X Zcoeff) 0) (x : X) :
  zeroCohomologyValue X ((allDegreeComparison X hLC 0).hom.hom a) x = constantSheafZeroValue X a x := by
  rw [allDegreeComparison_eq_comparison]
  change (TopCat.SingularCochainSheaf.zeroCochainEvaluate X Zcoeff
    (((AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0).hom
      ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom
        ((AlgebraicTopology.SingularCochains.complex X Zcoeff).homologyπ 0
          (ConstantCohomologyNaturality.locallyConstantCocycle X Zcoeff
            (ConstantCohomologyNaturality.zeroSections X Zcoeff a))))) x).down = _
  have hz : ∀ z, (CochainComplex.isoHomologyπ₀
      (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom
      ((AlgebraicTopology.SingularCochains.complex X Zcoeff).homologyπ 0 z) = z := fun z => by
    change ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).hom ≫
      (CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv) z = z
    rw [Iso.hom_inv_id]
    rfl
  rw [hz]
  have hv := ConstantCohomologyNaturality.locallyConstantCocycle_value X Zcoeff
    (ConstantCohomologyNaturality.zeroSections X Zcoeff a) x
  change ((show AlgebraicTopology.SingularCochains.Cochains X Zcoeff 0 from
    (AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0
      (ConstantCohomologyNaturality.locallyConstantCocycle X Zcoeff
        (ConstantCohomologyNaturality.zeroSections X Zcoeff a)))
      (TopCat.SingularSmallChains.simplexChain X 0 (ContinuousMap.const _ x))).down = _
  rw [hv]
  unfold constantSheafZeroValue
  simp only
  rw [TopCat.SingularCochainSheaf.extFunctorObjZeroIsoGlobalSections_hom_app_eq]
  rfl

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

/-- On a cofinal singular germ, the stalk-to-fibre map followed by the comparison of the fibre is
singular restriction to the fibre. -/
theorem stalkToFibre_cofinalSingularGerm {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
    (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ)
    [MetrizableSpace (Fibre f p)] (hF : LocallyContractibleSpace (Fibre f p))
    (V : Opens Y) (hp : p ∈ V) [MetrizableSpace ((Opens.map f).obj V)]
    (hLC : LocallyContractibleSpace ((Opens.map f).obj V)) (a : Hco ((Opens.map f).obj V) n) :
    (allDegreeComparison (TopCat.of (Fibre f p)) hF n).hom.hom
        ((stalkToFibre f p Zcoeff I n (allDegreeNormalization f I n)).hom
          (cofinalSingularGerm f p I n V hp hLC a)) =
      Hpull (induced (fibreInclusion f p) ((Opens.map f).obj V)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hp)).hom n a := by
  have : LocallyConnectedSpace (TopCat.of ((Opens.map f).obj V)) :=
    locallyConnectedSpace_of_locallyContractible hLC
  rw [allDegreeComparison_eq_comparison]
  change (ConstantCohomologyNaturality.comparison (TopCat.of (Fibre f p)) Zcoeff hF n).hom
    ((stalkToFibre f p Zcoeff I n (allDegreeNormalization f I n))
      (neighborhoodGerm f p Zcoeff I n (allDegreeNormalization f I n) V hp
        ((singularOpenComparison ((Opens.map f).obj V) hLC n).symm a))) = _
  rw [comparison_stalkToFibre_germ f p Zcoeff I n _ V hp hLC hF]
  congr 1
  rw [← allDegreeComparison_eq_comparison, ← singularOpenComparison_value]
  exact (singularOpenComparison ((Opens.map f).obj V) hLC n).apply_symm_apply a

theorem cofinalEvaluation_existsUnique {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (H : CofinalRetractions f p) (n : ℕ) :
  ∃! E : TopCat.Presheaf.stalk (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X Zcoeff) n).obj p ⟶ Hco (Fibre f p) n,
    ∀ (V : Opens Y) (hp : p∈V) (hm : MetrizableSpace ((Opens.map f).obj V))
      (hc : LocallyContractibleSpace ((Opens.map f).obj V)) (a : Hco ((Opens.map f).obj V) n),
      E.hom (@cofinalSingularGerm X Y f p I n V hp hm hc a) =
      Hpull (induced (fibreInclusion f p) ((Opens.map f).obj V)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hp)).hom n a := by
  let _ := H.fibre_metric
  refine ⟨stalkToFibre f p Zcoeff I n (allDegreeNormalization f I n) ≫
    (allDegreeComparison (TopCat.of (Fibre f p)) H.fibre_lc n).hom, ?_, ?_⟩
  · intro V hp hm hc a
    exact stalkToFibre_cofinalSingularGerm f p I n H.fibre_lc V hp hc a
  · intro E hE
    ext s
    obtain ⟨U, hpU, x, rfl⟩ := exists_neighborhoodGerm_eq f p Zcoeff I n
      (allDegreeNormalization f I n) s
    obtain ⟨V, hVU, hpV, hm, hl, -, -⟩ := H.cofinal U hpU
    rw [← neighborhoodGerm_restrict f p Zcoeff I n _ hVU hpV]
    set x' := (sourceCohomologyPresheaf (F := TopCat.ConstantSheaf.sheaf X Zcoeff) f n).map
      (homOfLE hVU).op x
    have hx : neighborhoodGerm f p Zcoeff I n (allDegreeNormalization f I n) V hpV x' =
        @cofinalSingularGerm X Y f p I n V hpV hm hl (singularOpenComparison _ hl n x') := by
      change _ = (neighborhoodGerm f p Zcoeff I n (allDegreeNormalization f I n) V hpV)
        ((singularOpenComparison _ hl n).symm (singularOpenComparison _ hl n x'))
      rw [AddEquiv.symm_apply_apply]
    rw [hx]
    exact (hE V hpV hm hl _).trans
      (stalkToFibre_cofinalSingularGerm f p I n H.fibre_lc V hpV hl _).symm

def canonicalFibreEvaluation {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (H : CofinalRetractions f p) (n : ℕ) :
  TopCat.Presheaf.stalk (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.sheaf X Zcoeff) n).obj p ⟶ Hco (Fibre f p) n :=
  Classical.choose (cofinalEvaluation_existsUnique f p I H n)

theorem canonicalFibreEvaluation_singular_germ {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (H : CofinalRetractions f p) (n : ℕ) (V : Opens Y) (hp : p∈V)
  [MetrizableSpace ((Opens.map f).obj V)] (hLC : LocallyContractibleSpace ((Opens.map f).obj V))
  (a : Hco ((Opens.map f).obj V) n) :
  (canonicalFibreEvaluation f p I H n).hom (cofinalSingularGerm f p I n V hp hLC a) =
    Hpull (induced (fibreInclusion f p) ((Opens.map f).obj V)
      (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) V hp)).hom n a :=
  (Classical.choose_spec (cofinalEvaluation_existsUnique f p I H n)).1 V hp inferInstance hLC a

theorem canonicalFibreEvaluation_closed {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (H : CofinalRetractions f p) (n : ℕ) :
  letI := H.fibre_metric
  canonicalFibreEvaluation f p I H n = stalkToFibre f p Zcoeff I n (allDegreeNormalization f I n) ≫
    (allDegreeComparison (TopCat.of (Fibre f p)) H.fibre_lc n).hom := by
  let _ := H.fibre_metric
  exact (Classical.choose_spec (cofinalEvaluation_existsUnique f p I H n)).2 _
    (fun V hp hm hc a => stalkToFibre_cofinalSingularGerm f p I n H.fibre_lc V hp hc a) |>.symm

theorem canonicalFibreEvaluation_isIso {X Y : TopCat.{0}} [T2Space X] [T1Space Y]
  (f : X ⟶ Y) (p : Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff))
  (H : CofinalRetractions f p) (n : ℕ) : IsIso (canonicalFibreEvaluation f p I H n) := by
  let _ := H.fibre_metric
  have := stalkToFibre_isIso_of_cofinalRetractions f p Zcoeff I n (allDegreeNormalization f I n) H
  rw [canonicalFibreEvaluation_closed]
  infer_instance

end Geometry.Toric.A2
