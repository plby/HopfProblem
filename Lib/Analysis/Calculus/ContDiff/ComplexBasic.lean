/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Two smoothness lemmas for complex-valued maps

* `contDiffAt_zpow_complex`: `x ↦ x ^ m` (`m : ℤ`) is `C^n` on `ℂ` at every `x ≠ 0`, and everywhere
  when `m ≥ 0` (Mathlib has the `ContDiff` lemma for `pow` but not for `zpow`);
* `contDiff_ofReal_comp`: a real-smooth real-valued map is real-smooth as a map into `ℂ`.

(Promoted verbatim from `Center/Native/Smooth/ToricCap.lean` and `Center/Native/Smooth/Overlap.lean`,
2026-10-14; the namespace `Center.Native.ToricCap` was dropped.)
-/

public section

open scoped ContDiff

/-! ## Monomials are smooth -/

/-- `x ↦ x ^ m` is smooth at nonzero points, and everywhere for `m ≥ 0`. -/
theorem contDiffAt_zpow_complex (m : ℤ) {x : ℂ} (h : x ≠ 0 ∨ 0 ≤ m) (n : ℕ∞ω) :
    ContDiffAt ℂ n (fun x : ℂ => x ^ m) x := by
  rcases m with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow k).contDiffAt
  · have hx : x ≠ 0 := h.resolve_right (by omega)
    simp only [zpow_negSucc]
    exact (contDiff_id.pow (k + 1)).contDiffAt.inv (pow_ne_zero _ hx)

/-- The real coordinates are smooth into `ℂ`. -/
theorem contDiff_ofReal_comp {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => (f x : ℂ) :=
  Complex.ofRealCLM.contDiff.comp hf

/-! ## Holomorphic maps between complex manifolds: local calculus

A holomorphic map between complex manifolds is a `ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1` map; the identity
is holomorphic, holomorphic maps compose, holomorphy is a local property, and in finite dimension
a complex `C^1` map on an open set is already `C^∞` there. The last fact is the one-variable
Cauchy integral formula applied along complex lines: the derivative of `f` at `x` in the
direction `v` is a circle integral of `f` along the line `x + t v`, which may be differentiated
under the integral sign, so every directional derivative of a `C^1` map is again `C^1`; in finite
dimension this promotes `C^1` to `C^(n+1)` for every `n`.
-/

open Set Function Filter Manifold Topology MeasureTheory
open scoped Real

noncomputable section
universe u v w a b c d

namespace ComplexManifold

section Cauchy
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The derivative form of the one-variable Cauchy integral formula along a complex line:
the derivative of `f` at `x` in the direction `v` is `(2πi)⁻¹ ∮ t⁻² f(x + t v) dt` over a
circle on which the line `x + t v` stays inside the domain. -/
theorem fderiv_apply_eq_circleIntegral {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : DifferentiableOn ℂ f s) {x v : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hmem : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, x + t • v ∈ s) :
    fderiv ℂ f x v =
      (2 * π * Complex.I)⁻¹ • ∮ t in C(0, ρ), (1 / (t - 0) ^ 2) • f (x + t • v) := by
  have hd : DifferentiableOn ℂ (fun t : ℂ => f (x + t • v)) (Metric.closedBall 0 ρ) := by
    intro t ht
    have h1 : DifferentiableAt ℂ (fun t : ℂ => x + t • v) t := by fun_prop
    exact (((hf _ (hmem t ht)).differentiableAt (hs.mem_nhds (hmem t ht))).comp t
      h1).differentiableWithinAt
  have key := hd.deriv_eq_smul_circleIntegral hρ
  have hderiv : deriv (fun t : ℂ => f (x + t • v)) 0 = fderiv ℂ f x v := by
    have h0 : x ∈ s := by simpa using hmem 0 (Metric.mem_closedBall_self hρ.le)
    have hfx : HasFDerivAt f (fderiv ℂ f x) x :=
      ((hf _ h0).differentiableAt (hs.mem_nhds h0)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
    have hfx' : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by simpa using hfx
    exact (hfx'.comp_hasDerivAt (0 : ℂ) hl).deriv
  rw [key, hderiv, smul_smul, inv_mul_cancel₀, one_smul]
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

end Cauchy

section DirectionalDerivative
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- For a complex `C^1` map on an open set, every directional derivative `x ↦ f'(x) v` is again
complex `C^1`: locally it is a circle integral of `f` along complex lines, which may be
differentiated under the integral sign. -/
theorem contDiffOn_one_fderiv_apply {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ContDiffOn ℂ 1 f s) (v : E) :
    ContDiffOn ℂ 1 (fun x => fderiv ℂ f x v) s := by
  have hfd : DifferentiableOn ℂ f s := hf.differentiableOn one_ne_zero
  have hf' : ContinuousOn (fderiv ℂ f) s := hf.continuousOn_fderiv_of_isOpen hs le_rfl
  refine contDiffOn_of_locally_contDiffOn fun a ha => ?_
  -- a neighbourhood of `a` inside `s` on which `‖f'‖` is bounded
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ y ∈ Metric.ball a ε, y ∈ s ∧
      ‖fderiv ℂ f y‖ ≤ ‖fderiv ℂ f a‖ + 1 := by
    have h1 : ∀ᶠ y in 𝓝 a, ‖fderiv ℂ f y‖ < ‖fderiv ℂ f a‖ + 1 :=
      ((hf' a ha).continuousAt (hs.mem_nhds ha)).norm.eventually_lt continuousAt_const
        (show ‖fderiv ℂ f a‖ < ‖fderiv ℂ f a‖ + 1 by linarith)
    have h2 : ∀ᶠ y in 𝓝 a, y ∈ s := hs.mem_nhds ha
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h2.and h1)
    exact ⟨ε, hε, fun y hy => ⟨(h hy).1, (h hy).2.le⟩⟩
  set M : ℝ := ‖fderiv ℂ f a‖ + 1 with hM
  set δ : ℝ := ε / 2 with hδ
  set ρ : ℝ := ε / (2 * (‖v‖ + 1)) with hρ
  have hδpos : 0 < δ := by positivity
  have hρpos : 0 < ρ := by positivity
  have hin : ∀ x ∈ Metric.ball a δ, ∀ t : ℂ, ‖t‖ ≤ ρ → x + t • v ∈ Metric.ball a ε := by
    intro x hx t ht
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    have h1 : ‖x + t • v - a‖ ≤ ‖x - a‖ + ‖t‖ * ‖v‖ := by
      calc ‖x + t • v - a‖ = ‖(x - a) + t • v‖ := by abel_nf
        _ ≤ ‖x - a‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖x - a‖ + ‖t‖ * ‖v‖ := by rw [norm_smul]
    have h2 : ‖t‖ * ‖v‖ ≤ ρ * ‖v‖ := by gcongr
    have h3 : ρ * ‖v‖ < ε / 2 := by
      rw [hρ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg v]
    linarith
  -- the integrand and its derivative
  let c : ℝ → ℂ := circleMap 0 ρ
  have hc_norm : ∀ θ, ‖c θ‖ = ρ := fun θ => by
    simp [c, norm_circleMap_zero, abs_of_pos hρpos]
  have hc_mem : ∀ x ∈ Metric.ball a δ, ∀ θ, x + c θ • v ∈ s :=
    fun x hx θ => (hball _ (hin x hx _ (hc_norm θ).le)).1
  let G : E → ℝ → F := fun x θ => deriv c θ • ((1 / (c θ - 0) ^ 2) • f (x + c θ • v))
  let G' : E → ℝ → E →L[ℂ] F := fun x θ =>
    deriv c θ • ((1 / (c θ - 0) ^ 2) • fderiv ℂ f (x + c θ • v))
  have hcont_c : Continuous c := continuous_circleMap 0 ρ
  have hcont_dc : Continuous (deriv c) := by
    show Continuous fun θ => deriv (circleMap 0 ρ) θ
    simp only [deriv_circleMap]
    exact (continuous_circleMap 0 ρ).mul continuous_const
  have hcont_k : Continuous fun θ => (1 / (c θ - 0) ^ 2 : ℂ) := by
    refine Continuous.div continuous_const (by fun_prop) fun θ => ?_
    simp only [sub_zero]
    exact pow_ne_zero _ (circleMap_ne_center hρpos.ne')
  have hG_cont : ∀ x ∈ Metric.ball a δ, Continuous (G x) := by
    intro x hx
    refine hcont_dc.smul (hcont_k.smul ?_)
    exact (hfd.continuousOn.comp_continuous (by fun_prop) (hc_mem x hx))
  have hG'_cont : Continuous fun p : Metric.ball a δ × ℝ => G' p.1 p.2 := by
    refine (hcont_dc.comp continuous_snd).smul ((hcont_k.comp continuous_snd).smul ?_)
    exact hf'.comp_continuous (by fun_prop) fun p => hc_mem p.1 p.1.2 p.2
  have hG_diff : ∀ θ, ∀ x ∈ Metric.ball a δ, HasFDerivAt (fun x => G x θ) (G' x θ) x := by
    intro θ x hx
    have hy : x + c θ • v ∈ s := hc_mem x hx θ
    have h1 : HasFDerivAt f (fderiv ℂ f (x + c θ • v)) (x + c θ • v) :=
      ((hfd _ hy).differentiableAt (hs.mem_nhds hy)).hasFDerivAt
    have h2 : HasFDerivAt (fun x : E => x + c θ • v) (ContinuousLinearMap.id ℂ E) x :=
      (hasFDerivAt_id x).add_const _
    have h3 := h1.comp x h2
    rw [ContinuousLinearMap.comp_id] at h3
    exact (h3.const_smul _).const_smul _
  have hG'_bound : ∀ θ, ∀ x ∈ Metric.ball a δ, ‖G' x θ‖ ≤ ρ * (1 / ρ ^ 2) * M := by
    intro θ x hx
    have hM' : ‖fderiv ℂ f (x + c θ • v)‖ ≤ M := (hball _ (hin x hx _ (hc_norm θ).le)).2
    have hdc : ‖deriv c θ‖ = ρ := by
      simp [c, deriv_circleMap, norm_circleMap_zero, abs_of_pos hρpos]
    have hk : ‖(1 / (c θ - 0) ^ 2 : ℂ)‖ = 1 / ρ ^ 2 := by
      simp [hc_norm θ]
    calc ‖G' x θ‖ = ‖deriv c θ‖ * (‖(1 / (c θ - 0) ^ 2 : ℂ)‖ * ‖fderiv ℂ f (x + c θ • v)‖) := by
          simp only [G', norm_smul]
      _ = ρ * (1 / ρ ^ 2) * ‖fderiv ℂ f (x + c θ • v)‖ := by rw [hdc, hk, mul_assoc]
      _ ≤ ρ * (1 / ρ ^ 2) * M := by gcongr
  -- the circle integral is differentiable with the expected derivative
  have hΦ : ∀ x₀ ∈ Metric.ball a δ,
      HasFDerivAt (fun x => ∫ θ in (0 : ℝ)..2 * π, G x θ)
        (∫ θ in (0 : ℝ)..2 * π, G' x₀ θ) x₀ := by
    intro x₀ hx₀
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℂ) (s := Metric.ball a δ) (bound := fun _ => ρ * (1 / ρ ^ 2) * M)
      (Metric.isOpen_ball.mem_nhds hx₀) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx₀) fun x hx =>
        (hG_cont x hx).aestronglyMeasurable
    · exact (hG_cont x₀ hx₀).intervalIntegrable _ _
    · have : Continuous (G' x₀) :=
        hG'_cont.comp (Continuous.prodMk continuous_const continuous_id : Continuous fun θ : ℝ =>
          ((⟨x₀, hx₀⟩ : Metric.ball a δ), θ))
      exact this.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun θ _ x hx => hG'_bound θ x hx
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ x hx => hG_diff θ x hx
  have hΦ_cont : ContinuousOn (fun x => ∫ θ in (0 : ℝ)..2 * π, G' x θ) (Metric.ball a δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Metric.ball a δ) θ => G' x θ) hG'_cont 0 (2 * π)
  have hΦ_C1 : ContDiffOn ℂ 1 (fun x => ∫ θ in (0 : ℝ)..2 * π, G x θ) (Metric.ball a δ) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add _).symm,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx => (hΦ x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΦ_cont.congr fun x hx => (hΦ x hx).fderiv
  refine ⟨Metric.ball a δ, Metric.isOpen_ball, Metric.mem_ball_self hδpos, ?_⟩
  refine ((hΦ_C1.const_smul ((2 * π * Complex.I)⁻¹ : ℂ)).mono inter_subset_right).congr
    fun x hx => ?_
  exact fderiv_apply_eq_circleIntegral hs hfd hρpos fun t ht =>
    (hball _ (hin x hx.2 t (Metric.mem_closedBall.1 ht |>.trans_eq' (by simp)))).1

end DirectionalDerivative

section Promotion
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- A complex `C^1` map on an open subset of a finite-dimensional space is `C^(n+1)` for every
`n`: its derivative is `C^n` by induction, one direction at a time. -/
theorem contDiffOn_succ_of_one (n : ℕ) {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ContDiffOn ℂ 1 f s) : ContDiffOn ℂ (n + 1 : ℕ) f s := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [show ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨hf.differentiableOn one_ne_zero, by simp, ?_⟩
    rw [contDiffOn_clm_apply]
    exact fun v => ih (contDiffOn_one_fderiv_apply hs hf v)

end Promotion

section N01
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type a} [TopologicalSpace N] [ChartedSpace F N]

/-- The identity of a complex manifold is holomorphic. -/
theorem holomorphic_id : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (id : M → M) :=
  contMDiff_id

/-- The composite of two holomorphic maps is holomorphic. -/
theorem holomorphic_comp {K : Type b} [TopologicalSpace K] [ChartedSpace E K]
    {f : M → N} {g : N → K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f)
    (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 g) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (g ∘ f) :=
  hg.comp hf

/-- A map which is holomorphic on an open neighbourhood of every point is holomorphic. -/
theorem holomorphic_local {f : M → N}
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f U) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f := by
  rw [← contMDiffOn_univ]
  refine contMDiffOn_of_locally_contMDiffOn fun x _ => ?_
  obtain ⟨U, hU, hxU, hf⟩ := h x
  exact ⟨U, hU, hxU, hf.mono inter_subset_right⟩

/-- In finite dimension a complex `C^1` map on an open set is `C^∞` there: every directional
derivative is again `C^1` by Cauchy's formula along complex lines, so the map is `C^n` for every
`n`. -/
theorem contDiffOn_infty_of_one [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} (hf : ContDiffOn ℂ 1 f s) :
    ContDiffOn ℂ ∞ f s := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  rw [contDiffOn_infty]
  intro n
  exact (contDiffOn_succ_of_one n hs hf).of_le (by exact_mod_cast Nat.le_succ n)

end N01

end ComplexManifold

end
