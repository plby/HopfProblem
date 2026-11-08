/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalSingular
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Lib.Geometry.Toric.A2.LocalSystem
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.NearbySections
import Lib.Geometry.Toric.A2.Retraction
import Lib.Geometry.Toric.A2.Specialization
import Lib.LinearAlgebra.ExteriorPower.RankFourShear
import Lib.Topology.Homotopy.CofinalRetraction
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# The stalk of the higher direct images at the central fibre

The preimages of the discs about the origin are the tubes `{|t| < ε}` of the cap, and the
Clemens retraction transports to compatible strong deformation retractions of them onto the
central fibre `W` with the inclusion as homotopy inverse (`modelCompatibleFibreRetractions`,
`modelCofinalRetractions`).  The canonical stalk evaluation therefore identifies the stalk of
`Rⁿq_*ℤ` at the origin with `Hⁿ(W; ℤ)` (`modelStalkCoordinates`); a class `α` of `W` is the germ of
its pullback `R_ε^*α` along the Clemens retraction (`fibreClassGerm_evaluation`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open TopCat.Sheaf.OpenRestriction
attribute [local instance] HasDerivedCategory.standard
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

def modelPointFibreHomeo : W ≃ₜ Fibre (TopCat.ofHom q) 0 where
  toFun w := ⟨w.1, w.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem modelPointFibreHomeo_val (w : W) : (modelPointFibreHomeo w).1=w.1 := rfl

/-- The tubes about the central fibre as the preimages of the discs. -/
def tubePreimageHomeo (ε : ℝ) :
    {z : Cap // capModulus z < ε} ≃ₜ ((Opens.map (TopCat.ofHom q)).obj (discOpen ε)) where
  toFun z := ⟨z.1, z.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The central fibre as the zero set of the modulus of the height. -/
def zeroSetFibreHomeo : {z : Cap // capModulus z = 0} ≃ₜ Fibre (TopCat.ofHom q) 0 where
  toFun z := ⟨z.1, show q z.1 = 0 from norm_eq_zero.mp z.2⟩
  invFun p := ⟨p.1, show ‖q p.1‖ = 0 from norm_eq_zero.mpr p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The compatible retractions of the preimages of the discs onto the central fibre. -/
def modelCompatibleFibreRetractions [ModelHypotheses] :
    CompatibleFibreRetractions (TopCat.ofHom q) 0 :=
  cofinalRetractions_of_tubes (TopCat.ofHom q) 0 capModulus clemensRetraction (ContinuousMap.id Cap)
    (fun ε => discOpen ε)
    (fun ε hε _ => by simpa [discOpen] using hε)
    (fun U hU δ hδ => by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp U.isOpen 0 hU
      refine ⟨min r (min δ clemensRetraction.bound) / 2, by
        have := clemensRetraction.bound_pos; positivity, ?_, ?_⟩
      · have := clemensRetraction.bound_pos
        have h1 : 0 < min r (min δ clemensRetraction.bound) := by positivity
        calc min r (min δ clemensRetraction.bound) / 2 < min r (min δ clemensRetraction.bound) := by
              linarith
          _ ≤ min δ clemensRetraction.bound := min_le_right _ _
      · intro t ht
        apply hball
        rw [Metric.mem_ball, dist_zero_right]
        have := clemensRetraction.bound_pos
        have h1 : 0 < min r (min δ clemensRetraction.bound) := by positivity
        have h2 : min r (min δ clemensRetraction.bound) ≤ r := min_le_left _ _
        exact lt_of_lt_of_le ht (by linarith))
    zeroSetFibreHomeo (fun _ => rfl) (fun ε _ _ => tubePreimageHomeo ε) (fun _ _ _ _ => rfl)

theorem modelCofinalRetractions [ModelHypotheses] : CofinalRetractions (TopCat.ofHom q) 0 :=
  CompatibleFibreRetractions.metricComparison _ _ modelCompatibleFibreRetractions
    ⟨modelPointFibreHomeo.symm.isEmbedding.metrizableSpace,
      locallyContractibleSpace_of_homeomorph modelPointFibreHomeo fibre_locallyContractible⟩
    (fun ε _ _ => ⟨tube_metric ε, tube_locallyContractible ε⟩)
    (contractible_basis_of_homeomorph modelPointFibreHomeo fibre_contractible_basis)
    (fun ε _ _ => tube_contractible_basis ε)

/-- Pullback of singular cohomology is contravariantly functorial on classes. -/
theorem Hpull_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (a : Hco Z n) :
    Hpull f n (Hpull g n a) = Hpull (g.comp f) n a := by
  change ((HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff g) n) ≫
    (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff f) n)) a = _
  rw [← HomologicalComplex.homologyMap_comp, ← AlgebraicTopology.SingularCochains.pullback_comp]

def modelStalkEvaluation [ModelHypotheses] (n : ℕ) : TopCat.Presheaf.stalk (modelDirectImage n).obj 0 ⟶ Hco W n :=
  canonicalFibreEvaluation (TopCat.ofHom q) 0
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) modelCofinalRetractions n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff modelPointFibreHomeo.toHomotopyEquiv n).hom

instance modelStalkEvaluation_isIso [ModelHypotheses] (n : ℕ) : IsIso (modelStalkEvaluation n) := by
  have := canonicalFibreEvaluation_isIso (TopCat.ofHom q) 0
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) modelCofinalRetractions n
  unfold modelStalkEvaluation
  infer_instance

def modelStalkCoordinates [ModelHypotheses] (n : ℕ) :
  (TopCat.Presheaf.stalk (modelDirectImage n).obj 0 : AddCommGrpCat) ≃+ Hco W n :=
  (asIso (modelStalkEvaluation n)).addCommGroupIsoToAddEquiv

theorem modelStalkCoordinates_evaluation [ModelHypotheses] (n : ℕ)
  (a : (TopCat.Presheaf.stalk (modelDirectImage n).obj 0 : AddCommGrpCat)) :
  modelStalkCoordinates n a = (modelStalkEvaluation n).hom a :=
  rfl

def fibreClassGerm [ModelHypotheses] (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε≤clemensRetraction.bound) :
  Hco W n →+ (TopCat.Presheaf.stalk (modelDirectImage n).obj 0 : AddCommGrpCat) :=
  (cofinalSingularGerm (TopCat.ofHom q) 0
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n (discOpen ε)
    (by simpa [discOpen] using hε.1) (tube_locallyContractible ε)).comp (Hpull (clemensToW ε hε) n)

/-- The Clemens retraction of the tube restricted to the central fibre is the identity. -/
theorem clemensToW_comp_fibreIntoTube [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε≤clemensRetraction.bound) :
    (clemensToW ε hε).comp (fibreIntoTube ε hε.1) = ContinuousMap.id W := by
  refine ContinuousMap.ext fun w => Subtype.ext ?_
  show clemensRetraction.homotopy (1, w.1) = w.1
  exact clemensRetraction.fixes 1 w.1 (by show ‖q w.1‖ = 0; rw [w.2, norm_zero])

theorem fibreClassGerm_evaluation [ModelHypotheses] (n : ℕ) (ε : ℝ)
  (hε : 0<ε ∧ ε≤clemensRetraction.bound) (a : Hco W n) :
  modelStalkCoordinates n (fibreClassGerm n ε hε a) = a := by
  rw [modelStalkCoordinates_evaluation]
  change (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
    modelPointFibreHomeo.toHomotopyEquiv n).hom.hom
      ((canonicalFibreEvaluation (TopCat.ofHom q) 0
        (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff))
        modelCofinalRetractions n).hom
          (cofinalSingularGerm (TopCat.ofHom q) 0
            (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n (discOpen ε)
            (by simpa [discOpen] using hε.1) (tube_locallyContractible ε)
            (Hpull (clemensToW ε hε) n a))) = a
  refine (congrArg (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
    modelPointFibreHomeo.toHomotopyEquiv n).hom.hom
      (canonicalFibreEvaluation_singular_germ (TopCat.ofHom q) 0
        (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff))
        modelCofinalRetractions n (discOpen ε) _ (tube_locallyContractible ε) _)).trans ?_
  have e : AlgebraicTopology.SingularCochains.pullback Zcoeff (clemensToW ε hε) ≫
      AlgebraicTopology.SingularCochains.pullback Zcoeff (fibreIntoTube ε hε.1) = 𝟙 _ := by
    rw [← AlgebraicTopology.SingularCochains.pullback_comp, clemensToW_comp_fibreIntoTube,
      AlgebraicTopology.SingularCochains.pullback_id]
  have key : (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback Zcoeff (fibreIntoTube ε hε.1)) n).hom
      ((HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback Zcoeff (clemensToW ε hε)) n).hom a) = a := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, e,
      HomologicalComplex.homologyMap_id]
    rfl
  refine Eq.trans ?_ key
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  have hk : (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.induced
      (fibreInclusion (TopCat.ofHom q) 0) ((Opens.map (TopCat.ofHom q)).obj (discOpen ε))
      (CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.fibre_mem_preimage _ _ _
        (map_fibreInclusion _ _) (discOpen ε) (by simpa [discOpen] using hε.1))).hom.comp
        modelPointFibreHomeo.toHomotopyEquiv.toFun = fibreIntoTube ε hε.1 :=
    ContinuousMap.ext fun w => rfl
  exact (Hpull_comp_apply _ _ n _).trans (by rw [hk]; rfl)

end Geometry.Toric.A2

