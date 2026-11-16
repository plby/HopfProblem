/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Cusp.RealGauge
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# The real gauge defect and its end isotopy

For real affine gauge data with nilpotent part `N` (`N² = 0`) and shift `d`, the monodromy
`I + N` is a real linear automorphism with inverse `I - N`. The real gauge defect
`E = -δ` is the negative of the real gauge residual; it satisfies the exact covariance
`E(θ + 1, r) = (I + N) E(θ, r)`, so the translations `x ↦ x - u E(θ, r)` of the affine mapping
torus form an isotopy from the identity with jointly continuous inverses, preserving angle and
radius.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff
set_option autoImplicit false
namespace ComplexGeometry.CuspFilling
universe uV uW uF
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {R : RealForm V W} (D : RealAffineGaugeData (F := F) R)
def gaugeMonodromy : V ≃L[ℝ] V where
  toFun x := x+D.nilpotent x
  invFun x := x-D.nilpotent x
  left_inv := by
    intro x
    have h : D.nilpotent (D.nilpotent x)=0 := DFunLike.congr_fun D.square_zero x
    change x+D.nilpotent x-D.nilpotent (x+D.nilpotent x)=x
    rw [map_add,h,add_zero,add_sub_cancel_right]
  right_inv := by
    intro x
    have h : D.nilpotent (D.nilpotent x)=0 := DFunLike.congr_fun D.square_zero x
    change x-D.nilpotent x+D.nilpotent (x-D.nilpotent x)=x
    rw [map_sub,h,sub_zero,sub_add_cancel]
  map_add' := by
    intro x y
    simp only [map_add]
    abel
  map_smul' := by
    intro c x
    simp only [map_smul,smul_add,RingHom.id_apply]
  continuous_toFun := by exact continuous_id.add D.nilpotent.continuous
  continuous_invFun := by exact continuous_id.sub D.nilpotent.continuous
theorem gaugeMonodromy_apply (x : V) : gaugeMonodromy D x=x+D.nilpotent x := rfl
theorem gaugeMonodromy_symm_apply (x : V) : (gaugeMonodromy D).symm x=x-D.nilpotent x := rfl
def negativeBoundaryPolynomial (s : ℂ) : W := -boundaryPolynomial D s
def realGaugeDefect
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {R : RealForm V W} (D : RealAffineGaugeData (F := F) R)
    (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (p : ℝ × Set.Ioo a b) : V :=
  -realGaugeDelta D a b y hy p
theorem realGaugeDefect_formula (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ) (r : Set.Ioo a b) :
    let z : LogStrip D.height := ⟨θ+Complex.I*y r.val,by simpa [logStripOpen] using hy r.val r.property⟩
    realGaugeDefect D a b y hy (θ,r)=
      (ComplexGeometry.realPeriodEquiv R (D.period z.val)
        (D.nondegenerate z.val z.property)).symm
        (D.period z.val (negativeBoundaryPolynomial D z.val-negativeBoundaryPolynomial D θ)) := by
  intro z
  have h : realGaugeDelta D a b y hy (θ,r)=_ := realGaugeDelta_formula D a b y hy θ r
  have hn : negativeBoundaryPolynomial D z.val-negativeBoundaryPolynomial D θ=
      -(boundaryPolynomial D z.val-boundaryPolynomial D θ) := by
    simp only [negativeBoundaryPolynomial,neg_sub_neg,neg_sub]
  rw [realGaugeDefect,h,hn,map_neg,map_neg]
def gaugeTranslationFamily (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContinuousOn y (Set.Ioo a b)) :
    C(ℝ × Set.Ioo a b,V) :=
  ⟨realGaugeDelta D a b y hy,realGaugeDelta_continuous D a b y hy hc⟩
theorem gaugeTranslationFamily_covariant (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContinuousOn y (Set.Ioo a b))
    (θ : ℝ) (r : Set.Ioo a b) :
    gaugeTranslationFamily D a b y hy hc (θ+1,r)=
      gaugeMonodromy D (gaugeTranslationFamily D a b y hy hc (θ,r)) := by
  change realGaugeDelta D a b y hy (θ+1,r)=gaugeMonodromy D (realGaugeDelta D a b y hy (θ,r))
  rw [realGaugeDelta_exact_covariance]
  rfl
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (hΛ : ∀ x, x ∈ Λ ↔ gaugeMonodromy D x ∈ Λ)
def gaugeTranslation_isotopy_specialization (a b : ℝ) (hab : a < b) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContinuousOn y (Set.Ioo a b)) :=
  translation_family_isotopy Λ (gaugeMonodromy D) hΛ D.shift a b hab
    (gaugeTranslationFamily D a b y hy hc) (gaugeTranslationFamily_covariant D a b y hy hc)
theorem real_gauge_end_isotopy (a b : ℝ) (hab : a < b) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContinuousOn y (Set.Ioo a b)) :
    ∃ H : Set.Icc (0:ℝ) 1 →
        ((AffineMappingTorus Λ (gaugeMonodromy D) hΛ D.shift × Set.Ioo a b) ≃ₜ
          (AffineMappingTorus Λ (gaugeMonodromy D) hΛ D.shift × Set.Ioo a b)),
      Continuous (fun p : Set.Icc (0:ℝ) 1 ×
        (AffineMappingTorus Λ (gaugeMonodromy D) hΛ D.shift × Set.Ioo a b) => H p.1 p.2) ∧
      Continuous (fun p : Set.Icc (0:ℝ) 1 ×
        (AffineMappingTorus Λ (gaugeMonodromy D) hΛ D.shift × Set.Ioo a b) => (H p.1).symm p.2) ∧
      (∀ u θ x r, H u (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x,r)=
        (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ
          (x-Λ.mkQ (u.val • realGaugeDefect D a b y hy (θ,r))),r)) ∧
      (∀ u θ x r, (H u).symm (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x,r)=
        (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ
          (x+Λ.mkQ (u.val • realGaugeDefect D a b y hy (θ,r))),r)) ∧
      (∀ u p, (H u p).2=p.2 ∧
        MappingTorus.base (affineLatticeHomeomorph Λ (gaugeMonodromy D) hΛ D.shift).symm
          (H u p).1 =
        MappingTorus.base (affineLatticeHomeomorph Λ (gaugeMonodromy D) hΛ D.shift).symm p.1) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ := by
  obtain ⟨H,h1,h2,h3,h4,h5⟩ := gaugeTranslation_isotopy_specialization D Λ hΛ a b hab y hy hc
  have hE (u : Set.Icc (0:ℝ) 1) (θ : ℝ) (r : Set.Ioo a b) :
      Λ.mkQ (u.val • realGaugeDefect D a b y hy (θ,r))=
        -Λ.mkQ (u.val • gaugeTranslationFamily D a b y hy hc (θ,r)) := by
    rw [← map_neg,← smul_neg]
    rfl
  refine ⟨H,h1,h2,fun u θ x r => ?_,fun u θ x r => ?_,fun u p => ?_,h5⟩
  · rw [h3,hE,sub_neg_eq_add]
  · rw [h4,hE,← sub_eq_add_neg]
  · obtain ⟨p,r⟩ := p
    obtain ⟨⟨θ,x⟩,rfl⟩ := MappingTorus.mk_surjective
      (affineLatticeHomeomorph Λ (gaugeMonodromy D) hΛ D.shift).symm p
    have h := h3 u θ x r
    change H u (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x,r)=_ at h
    change (H u (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x,r)).2=r ∧
      MappingTorus.base _ (H u (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x,r)).1=
        MappingTorus.base _ (affineMappingTorusMk Λ (gaugeMonodromy D) hΛ D.shift θ x)
    rw [h]
    exact ⟨rfl,by simp only [affineMappingTorusMk,MappingTorus.base_mk]⟩
end ComplexGeometry.CuspFilling
end
