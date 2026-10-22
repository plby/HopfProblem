/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFamily

/-!
# Linear covariance

A real-linear map `A : V → V'` complexifies to a complex-linear map `W → W'` (`complexify`).
Along a holomorphic map `h` of bases, `A` is covariant for two period families when its
complexification sends each plane `P_b` into `P'_{h b}` (`Covariant`). Then the complexification
descends through quotient frames to a holomorphic family of complex-linear maps
(`linear_covariance`); for a real isomorphism `A`, covariance is the intertwining of the fibre
complex structures (`covariance_iff_intertwines`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
variable {V' : Type w} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
variable {W' : Type uW} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
variable {F' : Type uF} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
variable {a : Atlas E B} {a' : Atlas E' B'} {R : RealForm V W} {R' : RealForm V' W'}
variable (P : HolomorphicPeriodFamily F a R) (P' : HolomorphicPeriodFamily F' a' R')
include fdE fdV fdW fdF

/-- The complexification `W → W'` of a real-linear map `V → V'`. -/
def complexify (R : RealForm V W) (R' : RealForm V' W') (A : V →L[ℝ] V') : W →L[ℂ] W' :=
  let D : W →L[ℝ] W' := R'.embed.comp (A.comp R.re) + Complex.I • R'.embed.comp (A.comp R.im)
  have hI : ∀ w, D (Complex.I • w) = Complex.I • D w := fun w => by
    show R'.embed (A (R.re (Complex.I • w))) + Complex.I • R'.embed (A (R.im (Complex.I • w))) =
      Complex.I • (R'.embed (A (R.re w)) + Complex.I • R'.embed (A (R.im w)))
    rw [R.re_I_smul, R.im_I_smul, map_neg, map_neg, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul]
    abel
  ⟨⟨⟨D, D.map_add⟩, fun c w => by
    show D (c • w) = c • D w
    rw [RealForm.smul_eq_re_add_im c w, map_add, map_smul, map_smul, hI,
      RealForm.smul_eq_re_add_im c (D w)]⟩, D.continuous⟩

theorem complexify_apply (A : V →L[ℝ] V') (w : W) :
    complexify R R' A w = R'.embed (A (R.re w)) + Complex.I • R'.embed (A (R.im w)) := rfl

/-- `A` is covariant along `h` when its complexification sends each plane `P_b` into
`P'_{h b}`. -/
def Covariant (h : B → B') (A : V →L[ℝ] V') : Prop :=
  ∀ b, (P.plane b).map (complexify R R' A).toLinearMap ≤ P'.plane (h b)

theorem complexify_embed (A : V →L[ℝ] V') (v : V) :
    complexify R R' A (R.embed v) = R'.embed (A v) := by
  rw [complexify_apply (E := E) (F := F), R.re_embed, R.im_embed, map_zero, map_zero, smul_zero, add_zero]

/-- Through quotient frames a covariant map is a holomorphic family of complex-linear maps. -/
theorem linear_covariance (h : B → B') (hh : Hol a.charts a'.charts h)
    (A : V →L[ℝ] V') (hA : Covariant P P' h A)
    (Q : QuotientFrame P) (Q' : QuotientFrame P') :
    ∃ C : B → (F →L[ℂ] F'),
      HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] F') (F →L[ℂ] F')) C
        ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) ∧
      ∀ b ∈ (Q.domain : Set B) ∩ h ⁻¹' Q'.domain, ∀ w : W,
        Q'.matrix (h b) (complexify R R' A w) = C b (Q.matrix b w) := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  -- composites through right inverses of the frame agree and satisfy the equation
  have hdesc : ∀ b ∈ (Q.domain : Set B) ∩ h ⁻¹' Q'.domain, ∀ ρ : F →L[ℂ] W,
      (∀ f, Q.matrix b (ρ f) = f) → ∀ w,
        Q'.matrix (h b) (complexify R R' A (ρ (Q.matrix b w))) =
          Q'.matrix (h b) (complexify R R' A w) := by
    intro b hb ρ hρ w
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    have hk : ρ (Q.matrix b w) - w ∈ P.plane b := by
      rw [← Q.kernel b hb.1, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hρ,
        sub_self]
    have hk' : complexify R R' A (ρ (Q.matrix b w) - w) ∈ P'.plane (h b) :=
      hA b (Submodule.mem_map_of_mem hk)
    rw [← Q'.kernel (h b) hb.2] at hk'
    exact hk'
  have hrinv : ∀ b ∈ (Q.domain : Set B), ∃ ρ : F →L[ℂ] W, ∀ f, Q.matrix b (ρ f) = f := by
    intro b hb
    obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (Q.matrix b).toLinearMap
      (LinearMap.range_eq_top.2 (Q.surjective b hb))
    exact ⟨LinearMap.toContinuousLinearMap ι₀, fun f => LinearMap.congr_fun hι₀ f⟩
  let σ : B → (F →L[ℂ] W) := fun b =>
    if hb : b ∈ (Q.domain : Set B) then Classical.choose (hrinv b hb) else 0
  have hσ : ∀ b ∈ (Q.domain : Set B), ∀ f, Q.matrix b (σ b f) = f := by
    intro b hb f
    simp only [σ, dif_pos hb]
    exact Classical.choose_spec (hrinv b hb) f
  let C : B → (F →L[ℂ] F') := fun b => (Q'.matrix (h b)).comp ((complexify R R' A).comp (σ b))
  -- two maps through right inverses agree
  have huniq : ∀ b ∈ (Q.domain : Set B) ∩ h ⁻¹' Q'.domain, ∀ ρ : F →L[ℂ] W,
      (∀ f, Q.matrix b (ρ f) = f) →
        (Q'.matrix (h b)).comp ((complexify R R' A).comp ρ) = C b := by
    intro b hb ρ hρ
    ext f
    obtain ⟨w, rfl⟩ := Q.surjective b hb.1 f
    show Q'.matrix (h b) (complexify R R' A (ρ (Q.matrix b w))) =
      Q'.matrix (h b) (complexify R R' A (σ b (Q.matrix b w)))
    rw [hdesc b hb ρ hρ, hdesc b hb (σ b) (hσ b hb.1)]
  refine ⟨C, ?_, fun b hb w => ?_⟩
  · let _i := a.charts
    let _i' := a'.charts
    have hQh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
    have hQh' : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, W' →L[ℂ] F') 1 Q'.matrix Q'.domain := Q'.holomorphic
    have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
    have hs : IsOpen ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) :=
      Q.domain.2.inter (Q'.domain.2.preimage hh'.continuous)
    have hQ'h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W' →L[ℂ] F') 1 (fun z => Q'.matrix (h z))
        ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) :=
      hQh'.comp hh'.contMDiffOn fun z hz => hz.2
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F') 1 C _
    refine contMDiffOn_of_locally_contMDiffOn fun b₀ hb₀ => ?_
    obtain ⟨ι, hι⟩ := hrinv b₀ hb₀.1
    let u : Set B := ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) ∩ {z | IsUnit ((Q.matrix z).comp ι)}
    have hu : IsOpen u :=
      ContinuousOn.isOpen_inter_preimage (f := fun z => (Q.matrix z).comp ι)
        (t := {T : F →L[ℂ] F | IsUnit T})
        ((hQh.continuousOn.mono inter_subset_left).clm_comp continuousOn_const) hs Units.isOpen
    have hb₀u : b₀ ∈ u := by
      refine ⟨hb₀, ?_⟩
      show IsUnit ((Q.matrix b₀).comp ι)
      rw [show (Q.matrix b₀).comp ι = 1 from ContinuousLinearMap.ext hι]
      exact isUnit_one
    refine ⟨u, hu, hb₀u, ?_⟩
    have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix
        (((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) ∩ u) := hQh.mono fun z hz => hz.1.1
    have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
        (fun z => Ring.inverse ((Q.matrix z).comp ι))
        (((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) ∩ u) :=
      holOn_ringInverse a (hs.inter hu) (hQ.clm_comp contMDiffOn_const) fun z hz => hz.2.2
    refine ((hQ'h.mono inter_subset_left).clm_comp ((contMDiffOn_const
      (c := complexify R R' A)).clm_comp ((contMDiffOn_const (c := ι)).clm_comp hinv))).congr
      fun z hz => ?_
    refine (huniq z hz.1 (ι.comp (Ring.inverse ((Q.matrix z).comp ι))) fun f => ?_).symm.trans ?_
    · show Q.matrix z (ι (Ring.inverse ((Q.matrix z).comp ι) f)) = f
      exact comp_ringInverse_apply hz.2.2 f
    · rfl
  · show Q'.matrix (h b) (complexify R R' A w) =
      Q'.matrix (h b) (complexify R R' A (σ b (Q.matrix b w)))
    rw [hdesc b hb (σ b) (hσ b hb.1)]

theorem re_complexify (A : V →L[ℝ] V') (w : W) :
    R'.re (complexify R R' A w) = A (R.re w) := by
  rw [complexify_apply (E := E) (F := F), map_add, R'.re_embed, R'.re_I_embed, add_zero]

theorem im_complexify (A : V →L[ℝ] V') (w : W) :
    R'.im (complexify R R' A w) = A (R.im w) := by
  rw [complexify_apply (E := E) (F := F), map_add, R'.im_embed, R'.im_I_embed, zero_add]

/-- For a real isomorphism, covariance is the intertwining of the fibre complex structures. -/
theorem covariance_iff_intertwines (h : B → B') (A : V ≃L[ℝ] V') :
    Covariant P P' h A.toContinuousLinearMap ↔
      ∀ b x, A (fibreJ P b x) = fibreJ P' (h b) (A x) := by
  set A' : V →L[ℝ] V' := A.toContinuousLinearMap with hA'def
  have hA' : ∀ v, A' v = A v := fun v => rfl
  have hJ : ∀ b x, R.embed (fibreJ P b x) = planeJ R (P.plane b) (P.transverse b) (R.embed x) :=
    fun b x => embed_planeComplexStructure R (P.plane b) (P.transverse b) x
  have hJ' : ∀ b x, R'.embed (fibreJ P' b x) =
      planeJ R' (P'.plane b) (P'.transverse b) (R'.embed x) :=
    fun b x => embed_planeComplexStructure R' (P'.plane b) (P'.transverse b) x
  have hconj : ∀ w, R'.conjMap (complexify R R' A' w) = complexify R R' A' (R.conjMap w) := by
    intro w
    refine R'.eq_of_re_im ?_ ?_
    · rw [RealForm.re_conjMap, re_complexify (E := E) (F := F),
        re_complexify (E := E) (F := F), RealForm.re_conjMap]
    · rw [RealForm.im_conjMap, im_complexify (E := E) (F := F),
        im_complexify (E := E) (F := F), RealForm.im_conjMap, map_neg]
  constructor
  · intro hA b x
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_add_of_isCompl (P.transverse b) (R.embed x)
    have hp' : complexify R R' A' p ∈ P'.plane (h b) := hA b (Submodule.mem_map_of_mem hp)
    have hq' : complexify R R' A' q ∈ conjugate R' (P'.plane (h b)) := by
      rw [mem_conjugate_iff, hconj]
      exact hA b (Submodule.mem_map_of_mem hq)
    have h₁ : R'.embed (A' (fibreJ P b x)) =
        -Complex.I • complexify R R' A' p + Complex.I • complexify R R' A' q := by
      rw [← complexify_embed (E := E) (F := F) (R := R) (R' := R') A' (fibreJ P b x), hJ, hpq, map_add, planeJ_apply_of_mem_left R hp,
        planeJ_apply_of_mem_right R hq, map_add, map_smul, map_smul]
    have h₂ : R'.embed (fibreJ P' (h b) (A' x)) =
        -Complex.I • complexify R R' A' p + Complex.I • complexify R R' A' q := by
      rw [hJ', ← complexify_embed (E := E) (F := F) (R := R) (R' := R') A' x, hpq, map_add, map_add,
        planeJ_apply_of_mem_left R' hp', planeJ_apply_of_mem_right R' hq']
    rw [← hA', ← hA', ← R'.re_embed (A' (fibreJ P b x)), h₁, ← h₂, R'.re_embed]
  · intro hA b
    rintro _ ⟨w, hw, rfl⟩
    have hP' := negativePlane_planeComplexStructure R' (P'.plane (h b)) (P'.transverse (h b))
    have hw' : R.extend (fibreJ P b) w = -Complex.I • w := by
      rw [show R.extend (fibreJ P b) w = planeJ R (P.plane b) (P.transverse b) w from
        extend_planeComplexStructure R (P.plane b) (P.transverse b) w]
      exact planeJ_apply_of_mem_left R hw
    rw [← hP', mem_negativePlane, ← R'.extend_apply]
    show R'.extend (fibreJ P' (h b)) (complexify R R' A' w) = _
    have hcomm : R'.extend (fibreJ P' (h b)) (complexify R R' A' w) =
        complexify R R' A' (R.extend (fibreJ P b) w) := by
      rw [RealForm.extend_apply, complexify_apply (E := E) (F := F) A' (R.extend _ w),
        re_complexify (E := E) (F := F), im_complexify (E := E) (F := F), R.re_extend,
        R.im_extend, hA', hA', hA', hA', hA, hA]
    rw [hcomm, hw', map_smul]
    rfl

end

end ComplexGeometry

end
