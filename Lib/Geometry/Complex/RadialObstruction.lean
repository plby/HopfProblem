/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib

/-!
# The flat radial map and a rank obstruction to local diffeomorphisms

The radial map `t ↦ e^{-c/|t|} t/|t|` of the plane (`0 ↦ 0`), for `c > 0`, is flat at the origin:
its derivative there is zero. It is a homeomorphism of the disc of radius `R` onto the disc of
radius `e^{-c/R}`, with inverse `q ↦ (c/(-log |q|)) q/|q|`, and both are smooth away from the
origin.

If two maps `q ∘ f` and `η ∘ t` agree near a point, `f` is a local diffeomorphism and the
differential of `η` at the base point has smaller rank than the differential of `q`, then no such
`f` exists: this is the rank obstruction.
-/

@[expose] public section

noncomputable section

open Set Function Topology Manifold Filter

open scoped ContDiff

universe u v w z

namespace ComplexManifold

/-- The flat radial map `t ↦ e^{-c/|t|} t / |t|`, with `0 ↦ 0`. -/
def flatRadial (c : ℝ) (t : ℂ) : ℂ :=
  if t = 0 then 0 else (Real.exp (-c/‖t‖)/‖t‖ : ℝ) • t

private theorem norm_flatRadial (c : ℝ) {t : ℂ} (ht : t ≠ 0) :
    ‖flatRadial c t‖ = Real.exp (-c/‖t‖) := by
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  rw [flatRadial, if_neg ht, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le (norm_nonneg t)), div_mul_cancel₀ _ hn]

/-- The flat radial map has derivative zero at the origin. -/
theorem flatRadial_hasFDerivAt (c : ℝ) (hc : 0 < c) :
    HasFDerivAt (flatRadial c) (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 : flatRadial c 0 = 0 := if_pos rfl
  simp only [zero_add, h0, sub_zero, zero_apply]
  refine (Asymptotics.IsBigO.of_bound (2 / c ^ 2) (Eventually.of_forall fun h => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id (n := 2) one_lt_two)
  rcases eq_or_ne h 0 with rfl | hh
  · rw [h0, norm_zero]
    positivity
  · rw [norm_flatRadial c hh, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hr : 0 < ‖h‖ := norm_pos_iff.2 hh
    set x := c / ‖h‖ with hx
    have hx0 : 0 < x := div_pos hc hr
    have hq : x ^ 2 / 2 ≤ Real.exp x := by
      have := Real.quadratic_le_exp_of_nonneg hx0.le
      linarith
    have : Real.exp (-x) ≤ 2 / x ^ 2 := by
      rw [Real.exp_neg, show 2 / x ^ 2 = (x ^ 2 / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hq
    rw [show -c / ‖h‖ = -x by rw [hx, neg_div]]
    calc Real.exp (-x) ≤ 2 / x ^ 2 := this
      _ = 2 / c ^ 2 * ‖h‖ ^ 2 := by rw [hx]; field_simp

private theorem contDiffOn_flatRadial (c : ℝ) :
    ContDiffOn ℝ ∞ (flatRadial c) ({0}ᶜ : Set ℂ) := by
  have hnorm : ContDiffOn ℝ ∞ (fun t : ℂ => ‖t‖) ({0}ᶜ : Set ℂ) :=
    fun t ht => (contDiffAt_norm ℝ ht).contDiffWithinAt
  have hne : ∀ t ∈ ({0}ᶜ : Set ℂ), ‖t‖ ≠ 0 := fun t ht => norm_ne_zero_iff.2 ht
  have hf : ContDiffOn ℝ ∞ (fun t : ℂ => (Real.exp (-c/‖t‖)/‖t‖ : ℝ) • t) ({0}ᶜ : Set ℂ) :=
    ((Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.div hnorm hne)).div hnorm hne).smul
      contDiffOn_id
  exact hf.congr fun t ht => if_neg ht

private theorem contDiffOn_flatRadial_inv (c : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℂ => (c/(-Real.log ‖q‖)/‖q‖ : ℝ) • q)
      {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} := by
  have hnorm : ContDiffOn ℝ ∞ (fun t : ℂ => ‖t‖) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} :=
    fun t ht => (contDiffAt_norm ℝ (norm_pos_iff.1 ht.1)).contDiffWithinAt
  have hlog : ContDiffOn ℝ ∞ (fun t : ℂ => Real.log ‖t‖) {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} :=
    Real.contDiffOn_log.comp hnorm fun t ht => ht.1.ne'
  have hne : ∀ t ∈ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1}, -Real.log ‖t‖ ≠ 0 :=
    fun t ht => neg_ne_zero.2 (Real.log_neg ht.1 ht.2).ne
  exact ((contDiffOn_const.div hlog.neg hne).div hnorm fun t ht => ht.1.ne').smul contDiffOn_id

/-- The flat radial map as a homeomorphism of the disc of radius `R` onto the disc of radius
`e^{-c/R}`. -/
def flatRadialDisc (c R : ℝ) (hc : 0 < c) (hR : 0 < R) :
    Metric.ball (0 : ℂ) R ≃ₜ Metric.ball (0 : ℂ) (Real.exp (-c/R)) :=
  have hlt : Real.exp (-c/R) < 1 := by
    have h : -c/R < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hc) hR
    simpa using Real.exp_lt_exp.2 h
  have hfw : ∀ t : Metric.ball (0 : ℂ) R, flatRadial c t.val ∈ Metric.ball (0 : ℂ) (Real.exp (-c/R)) := by
    rintro ⟨t, ht⟩
    rw [mem_ball_zero_iff] at ht ⊢
    rcases eq_or_ne t 0 with rfl | h0
    · rw [show flatRadial c 0 = 0 from if_pos rfl, norm_zero]
      exact Real.exp_pos _
    · rw [norm_flatRadial c h0, Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hc (norm_pos_iff.2 h0) ht
  have hinv : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      ‖(c/(-Real.log ‖q‖)/‖q‖ : ℝ) • q‖ = c/(-Real.log ‖q‖) := by
    intro q hq hq1
    have hl : 0 < -Real.log ‖q‖ := neg_pos.2 (Real.log_neg hq hq1)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hq.ne']
  have hbw : ∀ q : Metric.ball (0 : ℂ) (Real.exp (-c/R)),
      (if q.val = 0 then 0 else (c/(-Real.log ‖q.val‖)/‖q.val‖ : ℝ) • q.val) ∈
        Metric.ball (0 : ℂ) R := by
    rintro ⟨q, hq⟩
    rw [mem_ball_zero_iff] at hq ⊢
    dsimp only
    split_ifs with h0
    · rw [norm_zero]; exact hR
    · have hq0 : 0 < ‖q‖ := norm_pos_iff.2 h0
      rw [hinv q hq0 (hq.trans hlt)]
      have hl : -Real.log ‖q‖ > c / R := by
        have := Real.log_lt_log hq0 hq
        rw [Real.log_exp] at this
        rw [neg_div] at this
        linarith
      rw [div_lt_iff₀ (by linarith [div_pos hc hR] : (0:ℝ) < -Real.log ‖q‖)]
      rw [gt_iff_lt, div_lt_iff₀ hR] at hl
      linarith
  { toFun := fun t => ⟨flatRadial c t.val, hfw t⟩
    invFun := fun q => ⟨if q.val = 0 then 0 else (c/(-Real.log ‖q.val‖)/‖q.val‖ : ℝ) • q.val,
      hbw q⟩
    left_inv := by
      rintro ⟨t, ht⟩
      apply Subtype.ext
      dsimp only
      rcases eq_or_ne t 0 with rfl | h0
      · simp [flatRadial]
      · have hf0 : flatRadial c t ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_flatRadial c h0]; exact (Real.exp_pos _).ne'
        have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have he : Real.exp (-c / ‖t‖) ≠ 0 := (Real.exp_pos _).ne'
        have hlog : -Real.log (Real.exp (-c / ‖t‖)) = c / ‖t‖ := by
          rw [Real.log_exp, neg_div, neg_neg]
        rw [if_neg hf0, norm_flatRadial c h0, hlog, div_div_cancel₀ hc.ne', flatRadial, if_neg h0,
          smul_smul]
        have : ‖t‖ / Real.exp (-c / ‖t‖) * (Real.exp (-c / ‖t‖) / ‖t‖) = 1 := by
          field_simp
        rw [this, one_smul]
    right_inv := by
      rintro ⟨q, hq⟩
      apply Subtype.ext
      rw [mem_ball_zero_iff] at hq
      dsimp only
      rcases eq_or_ne q 0 with rfl | h0
      · simp [flatRadial]
      · have hq0 : 0 < ‖q‖ := norm_pos_iff.2 h0
        have hq1 : ‖q‖ < 1 := hq.trans hlt
        have hl : 0 < -Real.log ‖q‖ := neg_pos.2 (Real.log_neg hq0 hq1)
        have hne : (c/(-Real.log ‖q‖)/‖q‖ : ℝ) • q ≠ 0 := by
          rw [← norm_ne_zero_iff, hinv q hq0 hq1]; positivity
        have hlog0 : Real.log ‖q‖ ≠ 0 := (Real.log_neg hq0 hq1).ne
        have hcl : c / -Real.log ‖q‖ ≠ 0 := by positivity
        rw [if_neg h0, flatRadial, if_neg hne, hinv q hq0 hq1, smul_smul]
        have h1 : -c / (c / -Real.log ‖q‖) = Real.log ‖q‖ := by
          field_simp
        rw [h1, Real.exp_log hq0]
        have h2 : ‖q‖ / (c / -Real.log ‖q‖) * (c / -Real.log ‖q‖ / ‖q‖) = 1 := by
          field_simp
        rw [h2, one_smul]
    continuous_toFun := by
      have hcont : Continuous (flatRadial c) := by
        refine continuous_iff_continuousAt.2 fun t => ?_
        rcases eq_or_ne t 0 with rfl | h0
        · exact (flatRadial_hasFDerivAt c hc).continuousAt
        · exact ((contDiffOn_flatRadial c).continuousOn.continuousAt
            (isOpen_compl_singleton.mem_nhds h0))
      exact (hcont.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      let F : ℂ → ℂ := fun x => if x = 0 then 0 else (c/(-Real.log ‖x‖)/‖x‖ : ℝ) • x
      have hF : ContinuousOn F (Metric.ball (0 : ℂ) (Real.exp (-c/R))) := by
        refine (Metric.isOpen_ball).continuousOn_iff.2 fun q hq => ?_
        rw [mem_ball_zero_iff] at hq
        rcases eq_or_ne q 0 with rfl | h0
        · rw [Metric.continuousAt_iff]
          intro ε hε
          refine ⟨min (Real.exp (-c/ε)) 1, lt_min (Real.exp_pos _) one_pos, fun {y} hyd => ?_⟩
          rw [dist_zero_right] at hyd
          have hyd1 : ‖y‖ < Real.exp (-c/ε) := hyd.trans_le (min_le_left _ _)
          have hy1 : ‖y‖ < 1 := hyd.trans_le (min_le_right _ _)
          simp only [F, if_pos rfl, dist_zero_right]
          split_ifs with hy0
          · simpa using hε
          · have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
            rw [hinv y hy0' hy1]
            have hl : c / ε < -Real.log ‖y‖ := by
              have := Real.log_lt_log hy0' hyd1
              rw [Real.log_exp, neg_div] at this
              linarith
            rw [div_lt_iff₀ (by linarith [div_pos hc hε] : (0:ℝ) < -Real.log ‖y‖)]
            rw [div_lt_iff₀ hε] at hl
            linarith
        · have hq0 : 0 < ‖q‖ := norm_pos_iff.2 h0
          have hq1 : ‖q‖ < 1 := hq.trans hlt
          have hS : {x : ℂ | 0 < ‖x‖ ∧ ‖x‖ < 1} ∩ {0}ᶜ ∈ 𝓝 q :=
            (((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)).inter isOpen_compl_singleton).mem_nhds
              ⟨⟨hq0, hq1⟩, h0⟩
          have hc' : ContinuousAt (fun x : ℂ => (c/(-Real.log ‖x‖)/‖x‖ : ℝ) • x) q :=
            (contDiffOn_flatRadial_inv c).continuousOn.continuousAt
              (mem_of_superset hS inter_subset_left)
          have heq : (fun x : ℂ => (c/(-Real.log ‖x‖)/‖x‖ : ℝ) • x) =ᶠ[𝓝 q] F :=
            mem_of_superset hS fun x hx => (if_neg hx.2).symm
          exact hc'.congr heq
      exact (hF.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _ }

/-- The disc homeomorphism is the flat radial map, its inverse is `q ↦ (c/(-log |q|)) q/|q|`,
and both formulas are smooth away from the origin. -/
theorem flatRadialDisc_spec (c R : ℝ) (hc : 0 < c) (hR : 0 < R) :
    (∀ t, (flatRadialDisc c R hc hR t).val = flatRadial c t.val) ∧
    (∀ q, ((flatRadialDisc c R hc hR).symm q).val =
      if q.val=0 then 0 else (c/(-Real.log ‖q.val‖)/‖q.val‖ : ℝ) • q.val) ∧
    ContDiffOn ℝ ∞ (flatRadial c) ({0}ᶜ : Set ℂ) ∧
    ContDiffOn ℝ ∞ (fun q : ℂ => (c/(-Real.log ‖q‖)/‖q‖ : ℝ) • q)
      {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < 1} :=
  ⟨fun _ => rfl, fun _ => rfl, contDiffOn_flatRadial c, contDiffOn_flatRadial_inv c⟩

section Rank

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {H : Type z} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) 1 N]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold 𝓘(ℝ,G) 1 B]
  {C : Type*} [TopologicalSpace C] [ChartedSpace H C] [IsManifold 𝓘(ℝ,H) 1 C]

/-- If `q ∘ f` agrees with `η ∘ t` near `x`, then `f` cannot be a local diffeomorphism at `x`
when the differential of `η` at `t x` has smaller rank than the differential of `q` at `y`. -/
theorem no_localDiffeomorph_of_rank (t : M → B) (q : N → C) (η : B → C)
    (x : M) (y : N) (ht : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,G) t x)
    (hq : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,H) q y)
    (hη : MDifferentiableAt 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x))
    (hbase : q y = η (t x))
    (hr : Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x)).toLinearMap) <
      Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H) q y).toLinearMap)) :
    ¬ ∃ f : M → N, f x = y ∧ IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f x ∧
      (q ∘ f) =ᶠ[𝓝 x] (η ∘ t) := by
  rintro ⟨f, rfl, hf, heq⟩
  have hfd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,F) f x := hf.mdifferentiableAt one_ne_zero
  have h1 : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (q ∘ f) x =
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H) q (f x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x) :=
    mfderiv_comp x hq hfd
  have h2 : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (η ∘ t) x =
      (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,G) t x) :=
    mfderiv_comp x hη ht
  have h3 : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (q ∘ f) x = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) (η ∘ t) x :=
    heq.mfderiv_eq
  rw [h1, h2] at h3
  have hsurj : LinearMap.range (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 (hf.mfderivToContinuousLinearEquiv one_ne_zero).surjective
  have h4 : (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H) q (f x)).toLinearMap.comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x).toLinearMap =
      (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x)).toLinearMap.comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,G) t x).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap h3
  have hle : Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,H) q (f x)).toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x)).toLinearMap) := by
    rw [← LinearMap.range_comp_of_range_eq_top _ hsurj, h4]
    have hamb : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,H) (η (t x))) :=
      inferInstanceAs (FiniteDimensional ℝ H)
    have hfin : Module.Finite ℝ (LinearMap.range (mfderiv 𝓘(ℝ,G) 𝓘(ℝ,H) η (t x)).toLinearMap) :=
      FiniteDimensional.finiteDimensional_submodule _
    exact @Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin (LinearMap.range_comp_le_range _ _)
  exact absurd hle (not_le.2 hr)

end Rank

end ComplexManifold
