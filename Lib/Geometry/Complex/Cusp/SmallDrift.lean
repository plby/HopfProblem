/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.PeriodicFan

/-!
# A uniform radius on an extended parameter interval

For a unimodular integral matrix `B` and a holomorphic correction `C`, put
`D(q) = -2π Im C(q)`, `ℓ = log |q|` and the perturbation `D/ℓ` (`perturbation`). With the margin
`c = (2‖B⁻¹‖)⁻¹` (`margin`) there is a radius on which `(1 + ε)‖D/ℓ‖ ≤ c`; then for every
`a ∈ [-ε, 1 + ε]` the real matrix `L_a = B + a D/ℓ` satisfies `‖L_a v‖ ≥ c ‖v‖` and
`‖L_a‖ ≤ ‖B‖ + c`, and the imaginary part of the period matrix `ζB + aC(q)` is `-ℓ L_a / 2π`
(`uniform_radius`).
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling

/-- The real perturbation `-2π Im C(q) / log |q|`. -/
def perturbation {g : ℕ} (C : Correction g) (q : ℂ) : Matrix (Fin g) (Fin g) ℝ :=
  (-2*Real.pi/Real.log ‖q‖) • (C.value q).map Complex.im

/-- The period matrix `ζB + aC(e^{2πiζ})`. -/
def periodMatrix {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (C : Correction g) (a : ℝ) (ζ : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  ζ • B.map (Int.cast : ℤ → ℂ) + (a:ℂ) • C.value (Complex.exp (2*Real.pi*Complex.I*ζ))

/-- The margin `(2‖B⁻¹‖)⁻¹` of an integral matrix. -/
def margin {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ) : ℝ :=
  (2*‖realMatrixOperator ((B.map (Int.cast : ℤ → ℝ))⁻¹)‖)⁻¹

private theorem realMatrixOperator_add_smul {g : ℕ} (A P : Matrix (Fin g) (Fin g) ℝ) (a : ℝ) :
    realMatrixOperator (A + a • P) = realMatrixOperator A + a • realMatrixOperator P := by
  ext v : 1
  simp [realMatrixOperator_apply, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- A radius with the margin estimate and the uniform bounds on the closed extended interval. -/
theorem uniform_radius {g : ℕ} (hg : 0 < g)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : IsUnit B.det) (C : Correction g)
    (ε : ℝ) (hε : 0 < ε) :
    0 < margin B ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < C.radius ∧
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
        (1+ε)*‖realMatrixOperator (perturbation C q)‖ ≤ margin B) ∧
      ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
        (∀ v : Fin g → ℝ, margin B*‖v‖ ≤
          ‖(B.map (Int.cast : ℤ → ℝ)+a • perturbation C q).mulVec v‖) ∧
        ‖realMatrixOperator (B.map (Int.cast : ℤ → ℝ)+a • perturbation C q)‖ ≤
          ‖realMatrixOperator (B.map (Int.cast : ℤ → ℝ))‖+margin B ∧
        ∀ ζ : ℂ, Complex.exp (2*Real.pi*Complex.I*ζ)=q →
          (periodMatrix B C a ζ).map Complex.im =
            (-Real.log ‖q‖/(2*Real.pi)) •
              (B.map (Int.cast : ℤ → ℝ)+a • perturbation C q) := by
  set BR := B.map (Int.cast : ℤ → ℝ) with hBR
  have hdet : IsUnit BR.det := by
    rw [hBR, ← Int.cast_det]
    exact (Int.isUnit_iff.mp hB).elim (fun h => by simp [h]) (fun h => by simp [h])
  set N := ‖realMatrixOperator BR⁻¹‖ with hN
  -- the inverse bound `‖v‖ ≤ N ‖B v‖`
  have hinv (v : Fin g → ℝ) : ‖v‖ ≤ N * ‖BR.mulVec v‖ := by
    have hv : v = realMatrixOperator BR⁻¹ (BR.mulVec v) := by
      rw [realMatrixOperator_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
    calc ‖v‖ = ‖realMatrixOperator BR⁻¹ (BR.mulVec v)‖ := by rw [← hv]
      _ ≤ N * ‖BR.mulVec v‖ := (realMatrixOperator BR⁻¹).le_opNorm _
  have hNpos : 0 < N := by
    obtain ⟨i⟩ : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    by_contra hcon
    have hN0 : N = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    have h1 := hinv (Pi.single i 1)
    rw [hN0, zero_mul] at h1
    have h2 : (Pi.single i (1:ℝ) : Fin g → ℝ) = 0 := norm_le_zero_iff.mp h1
    have h3 := congrFun h2 i
    simp at h3
  have hmargin : 0 < margin B := by
    unfold margin; rw [← hBR, ← hN]; positivity
  refine ⟨hmargin, ?_⟩
  set c := margin B with hc
  have hc2 : c * 2 * N = 1 := by
    rw [hc, margin, ← hBR, ← hN]; field_simp
  -- a bound for the imaginary correction on a smaller closed disc
  set r₀ := C.radius / 2 with hr₀
  have hr₀pos : 0 < r₀ := by have := C.positive; positivity
  have hr₀lt : r₀ < C.radius := by have := C.positive; rw [hr₀]; linarith
  have hcont : ContinuousOn (fun q => realMatrixOperator ((C.value q).map Complex.im))
      (Metric.closedBall 0 r₀) := by
    apply (realMatrixOperatorMap g).continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact Complex.continuous_im.comp_continuousOn
      ((C.holomorphic i j).continuousOn.mono (Metric.closedBall_subset_ball hr₀lt))
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn hcont
  set K' := max K 0
  have hK' (q : ℂ) (hq : ‖q‖ ≤ r₀) : ‖realMatrixOperator ((C.value q).map Complex.im)‖ ≤ K' :=
    (hK q (by simpa using hq)).trans (le_max_left _ _)
  set T := 2 * Real.pi * K' * (1 + ε) / c
  set ρ := min r₀ (min (Real.exp (-T)) (1/2)) with hρ
  have hρpos : 0 < ρ := lt_min hr₀pos (lt_min (Real.exp_pos _) (by norm_num))
  have hρlt : ρ < C.radius := lt_of_le_of_lt (min_le_left _ _) hr₀lt
  -- the estimate on the punctured disc
  have hlog (q : ℂ) (hq0 : 0 < ‖q‖) (hq : ‖q‖ < ρ) : Real.log ‖q‖ < 0 ∧ T ≤ -Real.log ‖q‖ := by
    have h1 : ‖q‖ < 1/2 := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : ‖q‖ < Real.exp (-T) := lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨Real.log_neg hq0 (by linarith), ?_⟩
    have := Real.log_lt_log hq0 h2
    rw [Real.log_exp] at this
    linarith
  have hpert (q : ℂ) (hq0 : 0 < ‖q‖) (hq : ‖q‖ < ρ) :
      (1+ε)*‖realMatrixOperator (perturbation C q)‖ ≤ c := by
    obtain ⟨hl, hT⟩ := hlog q hq0 hq
    have hle : ‖q‖ ≤ r₀ := le_of_lt (lt_of_lt_of_le hq (min_le_left _ _))
    have hp : realMatrixOperator (perturbation C q) =
        (-2*Real.pi/Real.log ‖q‖) • realMatrixOperator ((C.value q).map Complex.im) := by
      ext v : 1
      simp [perturbation, realMatrixOperator_apply, Matrix.smul_mulVec]
    rw [hp, norm_smul, Real.norm_eq_abs]
    have habs : |-2*Real.pi/Real.log ‖q‖| = 2*Real.pi/(-Real.log ‖q‖) := by
      rw [abs_div, abs_of_neg hl]
      rw [abs_of_neg (by have := Real.pi_pos; linarith)]
      ring
    rw [habs]
    have hTpos : 0 < -Real.log ‖q‖ := by linarith
    have hKq := hK' q hle
    calc (1+ε) * (2*Real.pi/(-Real.log ‖q‖) * ‖realMatrixOperator ((C.value q).map Complex.im)‖)
        ≤ (1+ε) * (2*Real.pi/(-Real.log ‖q‖) * K') := by
          gcongr
      _ = (2*Real.pi*K'*(1+ε)) / (-Real.log ‖q‖) := by ring
      _ ≤ (2*Real.pi*K'*(1+ε)) / T := by
          rcases (show 0 ≤ 2*Real.pi*K'*(1+ε) by
            have := Real.pi_pos; have : 0 ≤ K' := le_max_right _ _; positivity).lt_or_eq with h | h
          · have hTp : 0 < T := by
              change 0 < 2 * Real.pi * K' * (1 + ε) / c; positivity
            exact div_le_div_of_nonneg_left h.le hTp hT
          · rw [← h]; simp
      _ ≤ c := by
          rcases (show 0 ≤ 2*Real.pi*K'*(1+ε) by
            have := Real.pi_pos; have : 0 ≤ K' := le_max_right _ _; positivity).lt_or_eq with h | h
          · change 2*Real.pi*K'*(1+ε) / (2 * Real.pi * K' * (1 + ε) / c) ≤ c
            have hK0 : K' ≠ 0 := by intro h0; rw [h0] at h; simp at h
            rw [div_div_eq_mul_div]
            exact le_of_eq (by field_simp)
          · rw [← h]; simp; exact hmargin.le
  refine ⟨ρ, hρpos, hρlt, hpert, ?_⟩
  intro a ha q hq0 hq
  have habs : |a| ≤ 1+ε := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have hP := hpert q hq0 hq
  have hsmall : |a| * ‖realMatrixOperator (perturbation C q)‖ ≤ c :=
    le_trans (mul_le_mul_of_nonneg_right habs (norm_nonneg _)) hP
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have h1 : 2 * c * ‖v‖ ≤ ‖BR.mulVec v‖ := by
      have := hinv v
      have hcN : 2 * c * N = 1 := by linarith [hc2]
      calc 2 * c * ‖v‖ ≤ 2 * c * (N * ‖BR.mulVec v‖) := by gcongr
        _ = ‖BR.mulVec v‖ := by rw [← mul_assoc, hcN, one_mul]
    have h2 : ‖(a • perturbation C q).mulVec v‖ ≤ c * ‖v‖ := by
      rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, ← realMatrixOperator_apply]
      calc |a| * ‖realMatrixOperator (perturbation C q) v‖
          ≤ |a| * (‖realMatrixOperator (perturbation C q)‖ * ‖v‖) := by
            gcongr; exact (realMatrixOperator _).le_opNorm v
        _ ≤ c * ‖v‖ := by rw [← mul_assoc]; gcongr
    rw [Matrix.add_mulVec]
    have := norm_sub_norm_le (BR.mulVec v) (-(a • perturbation C q).mulVec v)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  · rw [realMatrixOperator_add_smul]
    calc ‖realMatrixOperator BR + a • realMatrixOperator (perturbation C q)‖
        ≤ ‖realMatrixOperator BR‖ + ‖a • realMatrixOperator (perturbation C q)‖ := norm_add_le _ _
      _ ≤ ‖realMatrixOperator BR‖ + c := by
          rw [norm_smul, Real.norm_eq_abs]; linarith
  · intro ζ hζ
    obtain ⟨hl, -⟩ := hlog q hq0 hq
    have hnorm : Real.log ‖q‖ = -2*Real.pi*ζ.im := by
      rw [← hζ, Complex.norm_exp, Real.log_exp]
      simp [Complex.mul_re, Complex.mul_im]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    ext i j
    simp only [periodMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      perturbation, hζ, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, hBR]
    rw [hnorm]
    have hlz : ζ.im ≠ 0 := by
      intro h; rw [h] at hnorm; rw [hnorm] at hl; simp at hl
    field_simp
    ring
end ComplexGeometry.CuspFilling
end
