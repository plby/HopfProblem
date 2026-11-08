/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.NearbyUnit
import Center.Native.CuspFibre.IntegralSpecialization
import Center.Native.CuspFibre.InwardSpecialization
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.BaseChart
import Lib.Topology.Sheaves.FiniteComplementExtension

/-!
# The unit of the model family at the central fibre is the specialization

A class `α` of the central fibre `W` is the germ at the origin of its pullback `R_ε^*α` along
the Clemens retraction of the tube (`fibreClassGerm_evaluation`).  The unit `Rᵇq_*ℤ ⟶ j_*j^*Rᵇq_*ℤ`
restricts the represented section to the punctured disc, whose coordinates are those of its value
at the nearby fibre `F_r`, the class `j_r^*R_ε^*α`; this is the pullback of `α` along the collapse
(`specialization_eq_collapse`).  Hence the unit on the stalk at the origin is the specialization
isomorphism in the stalk and nearby coordinates (`nearbyUnit_eq_specialization`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open TopCat.Sheaf.OpenRestriction
attribute [local instance] HasDerivedCategory.standard
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

theorem clemensBound_spec [ModelHypotheses] :
    0 < clemensRetraction.bound ∧ clemensRetraction.bound ≤ clemensRetraction.bound :=
  ⟨clemensRetraction.bound_pos, le_rfl⟩

theorem clemensBound_lt_one [ModelHypotheses] :
    0 < clemensRetraction.bound ∧ clemensRetraction.bound < 1 :=
  ⟨clemensRetraction.bound_pos, by linarith [clemensRetraction_small]⟩

theorem clemensHalf_spec [ModelHypotheses] :
    0 < clemensRetraction.bound / 2 ∧ clemensRetraction.bound / 2 < clemensRetraction.bound ∧
      clemensRetraction.bound ≤ clemensRetraction.bound := by
  have := clemensRetraction.bound_pos
  exact ⟨by linarith, by linarith, le_rfl⟩

theorem clemensHalf_lt [ModelHypotheses] :
    0 < clemensRetraction.bound / 2 ∧ clemensRetraction.bound / 2 < clemensRetraction.bound :=
  ⟨clemensHalf_spec.1, clemensHalf_spec.2.1⟩

theorem clemensHalf_one [ModelHypotheses] :
    0 < clemensRetraction.bound / 2 ∧ clemensRetraction.bound / 2 < clemensRetraction.bound ∧
      clemensRetraction.bound ≤ 1 :=
  ⟨clemensHalf_spec.1, clemensHalf_spec.2.1, by linarith [clemensRetraction_small]⟩

/-- On the nearby fibre the Clemens retraction of the tube is the retraction of the marking. -/
theorem clemensToW_nearby [ModelHypotheses] :
    (clemensToW clemensRetraction.bound clemensBound_spec).comp
      ((induced (fibreInclusion (TopCat.ofHom q) ((clemensRetraction.bound / 2 : ℝ) : ℂ))
        ((Opens.map (TopCat.ofHom q)).obj (discOpen clemensRetraction.bound))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (by
          show ‖((clemensRetraction.bound / 2 : ℝ) : ℂ)‖ < clemensRetraction.bound
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos clemensHalf_spec.1]
          exact clemensHalf_spec.2.1))).hom.comp
        (nearbyFibreHomeo (clemensRetraction.bound / 2)
          ⟨clemensHalf_spec.1, lt_trans clemensHalf_spec.2.1 clemensBound_lt_one.2⟩).toHomotopyEquiv.toFun) =
      (clemensToW clemensRetraction.bound clemensBound_spec).comp
        (markingInto clemensRetraction.bound (clemensRetraction.bound / 2) clemensHalf_one) := by
  refine ContinuousMap.ext fun x => ?_
  refine congrArg (clemensToW clemensRetraction.bound clemensBound_spec) (Subtype.ext ?_)
  exact nearbyFibreHomeo_val _ _ x

theorem nearbyUnit_eq_specialization [ModelHypotheses] (b : Fin 5)
  (a : (TopCat.Presheaf.stalk (modelDirectImage b.1).obj 0 : AddCommGrpCat)) :
  nearbyTargetCoordinates b ((nearbyStalkUnit puncturedPlane (modelDirectImage b.1) 0).hom a) =
    specializationIso b (modelStalkCoordinates b.1 a) := by
  have ha : fibreClassGerm b.1 clemensRetraction.bound clemensBound_spec (modelStalkCoordinates b.1 a) = a :=
    (modelStalkCoordinates b.1).injective (fibreClassGerm_evaluation b.1 _ clemensBound_spec _)
  generalize modelStalkCoordinates b.1 a = α at ha
  subst ha
  have h0 : (0 : ℂ) ∈ discOpen clemensRetraction.bound := by
    show ‖(0:ℂ)‖ < clemensRetraction.bound
    rw [norm_zero]
    exact clemensRetraction.bound_pos
  let s := singularSection (TopCat.ofHom q)
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) b.1
    (discOpen clemensRetraction.bound) (tube_locallyContractible clemensRetraction.bound)
    (Hpull (clemensToW clemensRetraction.bound clemensBound_spec) b.1 α)
  have hg : fibreClassGerm b.1 clemensRetraction.bound clemensBound_spec α =
      (modelDirectImage b.1).presheaf.germ (discOpen clemensRetraction.bound) 0 h0 s :=
    (germ_singularSection (TopCat.ofHom q)
      (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) b.1
      (discOpen clemensRetraction.bound) (tube_locallyContractible clemensRetraction.bound) 0 h0
      (Hpull (clemensToW clemensRetraction.bound clemensBound_spec) b.1 α)).symm
  have hu : (nearbyStalkUnit puncturedPlane (modelDirectImage b.1) 0).hom
      ((modelDirectImage b.1).presheaf.germ (discOpen clemensRetraction.bound) 0 h0 s) =
      (puncturedSectionGerm b.1 clemensRetraction.bound clemensRetraction.bound_pos).hom
        ((modelDirectImage b.1).obj.map (homOfLE inf_le_left).op s) := by
    have h := ConcreteCategory.congr_hom (germ_nearbyStalkUnit puncturedPlane
      (modelDirectImage b.1) 0 (discOpen clemensRetraction.bound) h0) s
    simp only [ConcreteCategory.comp_apply] at h
    refine Eq.trans h ?_
    change _ = (TopCat.Presheaf.germ ((nearbyExtension puncturedPlane).obj (modelDirectImage b.1)).obj
      (discOpen clemensRetraction.bound) 0 h0) ((nearbyExtensionObjIso puncturedPlane
        (modelDirectImage b.1) (discOpen clemensRetraction.bound)).inv
          ((modelDirectImage b.1).obj.map (homOfLE inf_le_left).op s))
    congr 1
    have h3 := nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app puncturedPlane
      (modelDirectImage b.1) (discOpen clemensRetraction.bound) s
    exact (Iso.hom_inv_id_apply _ _).symm.trans (congrArg _ h3)
  rw [hg, hu]
  refine (nearbyTargetCoordinates_germ b _ clemensBound_lt_one
    ((modelDirectImage b.1).obj.map (homOfLE inf_le_left).op s)).trans ?_
  refine Subtype.ext ?_
  refine (puncturedSectionsCoordinates_evaluation b _ _ clemensBound_lt_one clemensHalf_lt
    ((modelDirectImage b.1).obj.map (homOfLE inf_le_left).op s)).trans ?_
  rw [specializationIso_eq_pullback]
  congr 1
  erw [TopCat.Presheaf.germ_res_apply]
  unfold nearbyFibreEvaluation
  rw [CategoryTheory.comp_apply]
  erw [canonicalFibreEvaluation_singularSection]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change Hpull _ b.1 (Hpull _ b.1 (Hpull (clemensToW clemensRetraction.bound clemensBound_spec) b.1 α)) = _
  erw [Hpull_comp_apply, Hpull_comp_apply]
  refine (congrArg (fun g => Hpull g b.1 α) clemensToW_nearby).trans ?_
  rw [← Hpull_comp_apply]
  have hsp := congrArg (fun G => G α)
    (specialization_eq_collapse clemensRetraction.bound (clemensRetraction.bound / 2) clemensHalf_spec b.1)
  simp only [AddMonoidHom.comp_apply] at hsp
  exact hsp

end Geometry.Toric.A2
