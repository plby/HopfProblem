/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics

/-!
# Marked period matrices are not determined by finite jets

For a period matrix `Q` with invertible imaginary part, the vectors `n + Q m` with integral
`n, m` form a cocompact lattice of `ℂ^g`. An entire map `f` of `ℂ^g` transporting the marked
lattice of `Q` to the marked lattice of `Q'` (`f (z + n + Q m) = f z + n + Q' m`) is a
translation and `Q = Q'` (`RealizationFunctor.FiniteJet.marked_entire_lift_rigid`): every
difference `z ↦ f (z + v) - f z` is periodic and bounded, hence constant by Liouville, so `f` is
affine with a linear part fixing the integral vectors. A biholomorphism of the marked tori that
transports marked periods along paths lifts to such a map (`marked_quotient_lift`), the lift
existing since `ℂ^g` is simply connected.

Consequently no finite jet at a point of a family of period matrices determines the marked
torus: `I` and `I + z^(j+1)` have the same `j`-jet at `0` but different marked tori for small
`z ≠ 0` (`marked_period_not_determined_by_finite_jet`, and its matrix form
`finiteJet_matrix_counterexample`).
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff
open scoped Matrix

universe u v w

namespace RealizationFunctor

namespace FiniteJet

section Affine

/-- An entire map of a complex normed space whose differences along a cocompact set of periods
are constant is affine. -/
private theorem affine_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → E} (hf : Differentiable ℂ f) (P K : Set E) (hK : IsCompact K)
    (hcover : ∀ z, ∃ w ∈ K, ∃ p ∈ P, z = w + p)
    (hper : ∀ p ∈ P, ∀ z, f (z + p) - f z = f p - f 0) :
    ∀ z, f z = f 0 + fderiv ℂ f 0 z := by
  have hadd : ∀ v z, f (z + v) - f z = f v - f 0 := by
    intro v
    let F : E → E := fun z => f (z + v) - f z
    have hFd : Differentiable ℂ F := (hf.comp (differentiable_id.add_const v)).sub hf
    have hFp : ∀ p ∈ P, ∀ z, F (z + p) = F z := by
      intro p hp z
      have h1 := hper p hp (z + v)
      have h2 := hper p hp z
      simp only [F]
      rw [add_right_comm z p v]
      calc f (z + v + p) - f (z + p) = (f (z + v + p) - f (z + v)) - (f (z + p) - f z) +
            (f (z + v) - f z) := by abel
        _ = f (z + v) - f z := by rw [h1, h2, sub_self, zero_add]
    have hb : Bornology.IsBounded (range F) := by
      refine (hK.image hFd.continuous).isBounded.subset ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw, p, hp, rfl⟩ := hcover z
      exact ⟨w, hw, (hFp p hp w).symm⟩
    intro z
    have := hFd.apply_eq_apply_of_bounded hb z 0
    simpa only [F, zero_add] using this
  have hder : ∀ x, fderiv ℂ f x = fderiv ℂ f 0 := by
    intro x
    have he : (fun y => f (y + x)) = fun y => f y + (f x - f 0) := by
      funext y
      have := hadd x y
      rw [← this]
      abel
    have h1 := fderiv_comp_add_right (𝕜 := ℂ) (f := f) (x := (0 : E)) x
    rw [he, fderiv_add_const, zero_add] at h1
    exact h1.symm
  let A := fderiv ℂ f 0
  have hg : Differentiable ℂ (fun z => f z - A z) := hf.sub A.differentiable
  have hg' : ∀ x, fderiv ℂ (fun z => f z - A z) x = 0 := by
    intro x
    rw [fderiv_fun_sub (hf x) A.differentiableAt, A.fderiv, hder x, sub_self]
  intro z
  have := is_const_of_fderiv_eq_zero hg hg' z 0
  rw [map_zero, sub_zero] at this
  rw [← this]
  abel

end Affine

section Lattice

variable {g : ℕ}

private theorem im_mulVec_real (Q : Matrix (Fin g) (Fin g) ℂ) (s : Fin g → ℝ) (j : Fin g) :
    (Q.mulVec (fun i => (s i : ℂ)) j).im = (Q.map Complex.im).mulVec s j := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private theorem re_mulVec_real (Q : Matrix (Fin g) (Fin g) ℂ) (s : Fin g → ℝ) (j : Fin g) :
    (Q.mulVec (fun i => (s i : ℂ)) j).re = (Q.map Complex.re).mulVec s j := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

/-- Every vector is `t + Q s` with real `t, s`. -/
private theorem decompose (Q : Matrix (Fin g) (Fin g) ℂ) (hQ : IsUnit (Q.map Complex.im).det)
    (z : Fin g → ℂ) :
    ∃ t s : Fin g → ℝ, z = (fun i => (t i : ℂ)) + Q.mulVec (fun i => (s i : ℂ)) := by
  let s : Fin g → ℝ := (Q.map Complex.im)⁻¹.mulVec (fun j => (z j).im)
  refine ⟨fun j => (z j).re - (Q.map Complex.re).mulVec s j, s, ?_⟩
  funext j
  apply Complex.ext
  · simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re, re_mulVec_real]
    ring
  · simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, im_mulVec_real, zero_add, s]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ, Matrix.one_mulVec]

/-- The integral periods of `Q` near zero vanish. -/
private theorem lattice_isolated (Q : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) :
    ∃ ε > 0, ∀ n m : Fin g → ℤ,
      ‖(fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))‖ < ε → n = 0 ∧ m = 0 := by
  let φ : (Fin g → ℂ) → (Fin g → ℝ) := fun z =>
    (Q.map Complex.im)⁻¹.mulVec (fun j => (z j).im)
  have hφ : Continuous φ := by
    have hl : Continuous fun v : Fin g → ℝ => (Q.map Complex.im)⁻¹.mulVec v :=
      (Matrix.toLin' (Q.map Complex.im)⁻¹).continuous_of_finiteDimensional
    exact hl.comp (continuous_pi fun j => Complex.continuous_im.comp (continuous_apply j))
  have h0 : φ 0 = 0 := by
    funext j
    simp [φ, Matrix.mulVec, dotProduct]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hφ 0 1 one_pos
  refine ⟨min δ 1, lt_min hδ one_pos, fun n m hnm => ?_⟩
  have hm : φ ((fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) = fun i => (m i : ℝ) := by
    have : (fun j => (((fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) j).im) =
        (Q.map Complex.im).mulVec (fun i => (m i : ℝ)) := by
      funext j
      simp only [Pi.add_apply, Complex.add_im, Complex.intCast_im, zero_add]
      have := im_mulVec_real Q (fun i => (m i : ℝ)) j
      simpa only [Complex.ofReal_intCast] using this
    simp only [φ, this, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ, Matrix.one_mulVec]
  have hdist := hball _ (by rw [dist_zero_right]; exact lt_of_lt_of_le hnm (min_le_left _ _))
  rw [h0, dist_zero_right, hm] at hdist
  have hm0 : m = 0 := by
    funext i
    have h1 : |(m i : ℝ)| < 1 := by
      have := norm_le_pi_norm (fun i => (m i : ℝ)) i
      rw [Real.norm_eq_abs] at this
      linarith
    have : |m i| < 1 := by exact_mod_cast h1
    have := abs_lt.mp this
    simp only [Pi.zero_apply]
    omega
  refine ⟨?_, hm0⟩
  subst hm0
  have hn : ‖(fun i => (n i : ℂ))‖ < 1 := by
    have : Q.mulVec (fun i => ((0 : Fin g → ℤ) i : ℂ)) = 0 := by
      funext j
      simp [Matrix.mulVec, dotProduct]
    rw [this, add_zero] at hnm
    exact lt_of_lt_of_le hnm (min_le_right _ _)
  funext i
  have h1 : ‖(n i : ℂ)‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm (fun i => (n i : ℂ)) i) hn
  rw [Complex.norm_intCast] at h1
  have : |n i| < 1 := by exact_mod_cast h1
  have := abs_lt.mp this
  simp only [Pi.zero_apply]
  omega

/-- The integral periods of a period matrix form a cocompact set. -/
private theorem lattice_cover (Q : Matrix (Fin g) (Fin g) ℂ) (hQ : IsUnit (Q.map Complex.im).det) :
    ∃ K : Set (Fin g → ℂ), IsCompact K ∧ ∀ z, ∃ w ∈ K, ∃ n m : Fin g → ℤ,
      z = w + ((fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) := by
  let Φ : (Fin g → ℝ) × (Fin g → ℝ) → (Fin g → ℂ) := fun p =>
    (fun i => (p.1 i : ℂ)) + Q.mulVec (fun i => (p.2 i : ℂ))
  have hcast : Continuous fun v : Fin g → ℝ => fun i => (v i : ℂ) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hQc : Continuous fun v : Fin g → ℂ => Q.mulVec v :=
    (Matrix.toLin' Q).continuous_of_finiteDimensional
  have hΦ : Continuous Φ :=
    (hcast.comp continuous_fst).add (hQc.comp (hcast.comp continuous_snd))
  refine ⟨Φ '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1), (isCompact_Icc.prod isCompact_Icc).image hΦ,
    fun z => ?_⟩
  obtain ⟨t, s, rfl⟩ := decompose Q hQ z
  refine ⟨Φ (fun i => Int.fract (t i), fun i => Int.fract (s i)),
    ⟨_, ⟨⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
      ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩⟩, rfl⟩,
    fun i => ⌊t i⌋, fun i => ⌊s i⌋, ?_⟩
  have ht : (fun i => (t i : ℂ)) = (fun i => ((Int.fract (t i) : ℝ) : ℂ)) +
      (fun i => ((⌊t i⌋ : ℤ) : ℂ)) := by
    funext i
    simp only [Pi.add_apply]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
  have hs : (fun i => (s i : ℂ)) = (fun i => ((Int.fract (s i) : ℝ) : ℂ)) +
      (fun i => ((⌊s i⌋ : ℤ) : ℂ)) := by
    funext i
    simp only [Pi.add_apply]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
  simp only [Φ]
  rw [ht, hs, Matrix.mulVec_add]
  abel

end Lattice

section Jets

/-- The `k`-jets at `0` of `c` and `c + z^(j+1)` agree for `k ≤ j`. -/
private theorem jet_agree (c : ℂ) (j k : ℕ) (hk : k ≤ j) :
    iteratedDeriv k (fun _ : ℂ => c) 0 = iteratedDeriv k (fun z : ℂ => c + z^(j+1)) 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [iteratedDeriv_const_add hk0 c, iteratedDeriv_const, if_neg hk0.ne']
    have := iteratedDeriv_pow (𝕜 := ℂ) (x := 0) (j+1) k
    rw [this, zero_pow (by omega), mul_zero]

/-- On the unit disc the imaginary part of `z^(j+1)` has absolute value less than one. -/
private theorem im_pow_lt_one (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : |(z^(j+1)).im| < 1 :=
  lt_of_le_of_lt (Complex.abs_im_le_norm _) (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero j))

end Jets

theorem marked_period_not_determined_by_finite_jet (j : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      (∀ k : ℕ, k ≤ j → iteratedDeriv k (fun _ : ℂ => Complex.I) 0 =
        iteratedDeriv k (fun z : ℂ => Complex.I + z^(j+1)) 0) ∧
      ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
        0 < (Complex.I + z^(j+1)).im ∧
        ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
          (∀ w : ℂ, f (w+1) = f w + 1) ∧
          (∀ w : ℂ, f (w+Complex.I) = f w + (Complex.I + z^(j+1))) := by
  refine ⟨1, one_pos, fun k hk => jet_agree Complex.I j k hk, fun z hz0 hz1 => ⟨?_, ?_⟩⟩
  · have := im_pow_lt_one j z hz1
    simp only [Complex.add_im, Complex.I_im]
    linarith [(abs_lt.mp this).1]
  · rintro ⟨f, hf, h1, h2⟩
    set τ := Complex.I + z^(j+1)
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hn : ∀ (n : ℤ) w, f (w + n) = f w + n := by
      have hp : Function.Periodic (fun w => f w - w) 1 := by
        intro w
        simp only [h1]
        ring
      intro n w
      have := hp.int_mul n w
      simp only [mul_one] at this
      linear_combination this
    have hm : ∀ (m : ℤ) w, f (w + m * Complex.I) = f w + m * τ := by
      have hp : Function.Periodic (fun w => f w - (τ / Complex.I) * w) Complex.I := by
        intro w
        simp only [h2]
        field_simp
        ring
      intro m w
      have := hp.int_mul m w
      have hc : τ / Complex.I * (↑m * Complex.I) = m * τ := by
        field_simp
      linear_combination this + hc
    let P : Set ℂ := {p | ∃ n m : ℤ, p = n + m * Complex.I}
    let K : Set ℂ := (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * Complex.I) '' (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hcover : ∀ w, ∃ v ∈ K, ∃ p ∈ P, w = v + p := by
      intro w
      refine ⟨((Int.fract w.re : ℝ) : ℂ) + ((Int.fract w.im : ℝ) : ℂ) * Complex.I,
        ⟨(Int.fract w.re, Int.fract w.im), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩,
        (⌊w.re⌋ : ℂ) + (⌊w.im⌋ : ℂ) * Complex.I, ⟨⌊w.re⌋, ⌊w.im⌋, rfl⟩, ?_⟩
      have hre : (w.re : ℂ) = ((Int.fract w.re : ℝ) : ℂ) + (⌊w.re⌋ : ℂ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
      have him : (w.im : ℂ) = ((Int.fract w.im : ℝ) : ℂ) + (⌊w.im⌋ : ℂ) := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]
      conv_lhs => rw [← Complex.re_add_im w, hre, him]
      ring
    have hper : ∀ p ∈ P, ∀ w, f (w + p) - f w = f p - f 0 := by
      rintro p ⟨n, m, rfl⟩ w
      have e1 : ∀ w, f (w + (n + m * Complex.I)) = f w + n + m * τ := by
        intro w
        rw [← add_assoc, hm, hn]
      rw [e1, show (n : ℂ) + m * Complex.I = 0 + (n + m * Complex.I) by ring, e1]
      ring
    have haff := affine_of_periodic hf P K hK hcover hper
    have hlin : ∀ w, fderiv ℂ f 0 w = w * fderiv ℂ f 0 1 := by
      intro w
      have := (fderiv ℂ f 0).map_smul w 1
      rw [smul_eq_mul, mul_one, smul_eq_mul] at this
      exact this
    have hA1 : fderiv ℂ f 0 1 = 1 := by
      have := hn 1 0
      rw [zero_add, haff, haff 0, map_zero, add_zero] at this
      simpa using this
    have hAI : fderiv ℂ f 0 Complex.I = τ := by
      have := hm 1 0
      rw [zero_add, haff, haff 0, map_zero, add_zero] at this
      simpa using this
    rw [hlin, hA1, mul_one] at hAI
    have hz : z ^ (j+1) = 0 := by
      have : Complex.I + z^(j+1) = Complex.I := hAI.symm
      linear_combination this
    exact (norm_pos_iff.mp hz0) (pow_eq_zero_iff (Nat.succ_ne_zero j) |>.mp hz)

theorem marked_entire_lift_rigid {g : ℕ} (hg : 0 < g)
    (Q Q' : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (hQ' : IsUnit (Q'.map Complex.im).det)
    (f : (Fin g → ℂ) → (Fin g → ℂ)) (hf : Differentiable ℂ f)
    (hmark : ∀ (n m : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) =
      f z + (fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ))) :
    Q = Q' ∧ ∀ z, f z = z + f 0 := by
  obtain ⟨K, hK, hcov⟩ := lattice_cover Q hQ
  let P : Set (Fin g → ℂ) := {p | ∃ n m : Fin g → ℤ,
    p = (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))}
  have hper : ∀ p ∈ P, ∀ z, f (z + p) - f z = f p - f 0 := by
    rintro p ⟨n, m, rfl⟩ z
    have h1 := hmark n m z
    have h2 := hmark n m 0
    rw [zero_add] at h2
    rw [← add_assoc, h1, h2]
    abel
  have haff := affine_of_periodic hf P K hK (fun z => by
    obtain ⟨w, hw, n, m, h⟩ := hcov z
    exact ⟨w, hw, _, ⟨n, m, rfl⟩, h⟩) hper
  have hzero : ∀ M : Matrix (Fin g) (Fin g) ℂ,
      M.mulVec (fun i => ((0 : Fin g → ℤ) i : ℂ)) = 0 := by
    intro M
    funext j
    simp [Matrix.mulVec, dotProduct]
  have hA : ∀ n : Fin g → ℤ, fderiv ℂ f 0 (fun i => (n i : ℂ)) = fun i => (n i : ℂ) := by
    intro n
    have h := hmark n 0 0
    rw [hzero, hzero, add_zero, add_zero, zero_add, haff] at h
    exact add_left_cancel h
  have hAid : ∀ v, fderiv ℂ f 0 v = v := by
    intro v
    have hb : ∀ i, fderiv ℂ f 0 (fun j => if i = j then (1 : ℂ) else 0) =
        fun j => if i = j then (1 : ℂ) else 0 := by
      intro i
      have h := hA (fun j => if i = j then 1 else 0)
      have hc : (fun j => (((if i = j then 1 else 0 : ℤ)) : ℂ)) =
          fun j => if i = j then (1 : ℂ) else 0 := by
        funext j
        split_ifs <;> simp
      rwa [hc] at h
    conv_lhs => rw [pi_eq_sum_univ v]
    rw [map_sum]
    simp only [map_smul, hb]
    exact (pi_eq_sum_univ v).symm
  refine ⟨?_, fun z => by rw [haff z, hAid, add_comm]⟩
  ext a b
  have h := hmark 0 (fun j => if b = j then 1 else 0) 0
  have hc : (fun i => (((0 : Fin g → ℤ) i : ℤ) : ℂ)) = 0 := by
    funext i; simp
  rw [hc, add_zero, add_zero, zero_add, haff, hAid] at h
  have h' := congrFun (add_left_cancel h) a
  simpa [Matrix.mulVec, dotProduct] using h'

structure MarkedTorus {g : ℕ} (Q : Matrix (Fin g) (Fin g) ℂ) where
  lattice : AddSubgroup (Fin g → ℂ)
  mem_lattice : ∀ z, z ∈ lattice ↔ ∃ n m : Fin g → ℤ,
    z = (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))

theorem marked_quotient_lift {g : ℕ} (hg : 0 < g)
    (Q Q' : Matrix (Fin g) (Fin g) ℂ)
    (hQ : IsUnit (Q.map Complex.im).det) (hQ' : IsUnit (Q'.map Complex.im).det)
    (T : MarkedTorus Q) (T' : MarkedTorus Q')
    (a : ComplexGeometry.Atlas (Fin g → ℂ) ((Fin g → ℂ) ⧸ T.lattice))
    (a' : ComplexGeometry.Atlas (Fin g → ℂ) ((Fin g → ℂ) ⧸ T'.lattice))
    (ha : letI := a.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin g → ℂ) 𝓘(ℂ,Fin g → ℂ) 1 (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ T.lattice))
    (ha' : letI := a'.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin g → ℂ) 𝓘(ℂ,Fin g → ℂ) 1 (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ T'.lattice))
    (e : ((Fin g → ℂ) ⧸ T.lattice) ≃ₜ ((Fin g → ℂ) ⧸ T'.lattice))
    (he : ComplexGeometry.Bihol a.charts a'.charts e)

    (hmarked : ∀ (n m : Fin g → ℤ) (u v : Fin g → ℂ)
      (γ : Path (0 : Fin g → ℂ) ((fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))))
      (γ' : Path u v),
      (∀ t, (QuotientAddGroup.mk (γ' t) : (Fin g → ℂ) ⧸ T'.lattice) =
        e (QuotientAddGroup.mk (γ t))) →
      v - u = (fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ))) :
    ∃ f : (Fin g → ℂ) → (Fin g → ℂ), Differentiable ℂ f ∧
      (∀ z, QuotientAddGroup.mk (f z) = e (QuotientAddGroup.mk z)) ∧
      (∀ (n m : Fin g → ℤ) z,
        f (z + (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) =
        f z + (fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ))) ∧ Q = Q' := by
  -- the marked lattice of `Q'` is discrete, so its quotient map is a covering
  have hdisc : IsDiscrete (T'.lattice : Set (Fin g → ℂ)) := by
    refine ⟨(discreteTopology_iff_isOpen_singleton_zero).2 ?_⟩
    obtain ⟨ε, hε, hiso⟩ := lattice_isolated Q' hQ'
    refine isOpen_induced_iff.2 ⟨Metric.ball 0 ε, Metric.isOpen_ball, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    constructor
    · intro hxε
      obtain ⟨n, m, rfl⟩ := (T'.mem_lattice x).1 hx
      obtain ⟨rfl, rfl⟩ := hiso n m hxε
      apply Subtype.ext
      funext i
      simp [Matrix.mulVec, dotProduct]
    · intro h
      have : x = 0 := congrArg Subtype.val h
      subst this
      simpa using hε
  haveI : DiscreteTopology (T'.lattice : Set (Fin g → ℂ)) := hdisc.to_subtype
  have hcov : IsCoveringMap (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ T'.lattice) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm T'.lattice hdisc).isCoveringMap
  -- lift `e ∘ mk` through the covering
  let f₀ : C(Fin g → ℂ, (Fin g → ℂ) ⧸ T'.lattice) :=
    ⟨fun z => e (QuotientAddGroup.mk z), e.continuous.comp continuous_quot_mk⟩
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (e (QuotientAddGroup.mk (0 : Fin g → ℂ)))
  obtain ⟨F, ⟨-, hFl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f₀ 0 e₀ he₀
  have hlift : ∀ z, (QuotientAddGroup.mk (F z) : (Fin g → ℂ) ⧸ T'.lattice) =
      e (QuotientAddGroup.mk z) := fun z => congrFun hFl z
  -- the lift is holomorphic
  have hFhol : Differentiable ℂ F := by
    have h1 : ContMDiff 𝓘(ℂ,Fin g → ℂ) 𝓘(ℂ,Fin g → ℂ) 1 F := by
      letI := a.charts
      letI := a'.charts
      refine ComplexManifold.contMDiff_of_isLocalDiffeomorph_comp ha' F.continuous ?_
      have hc : (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ T'.lattice) ∘ F =
          e ∘ (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ T.lattice) := funext hlift
      rw [hc]
      exact he.1.comp ha.contMDiff
    exact (contMDiff_iff_contDiff.mp h1).differentiable one_ne_zero
  -- the lift transports the marked periods
  have hshift : ∀ (n m : Fin g → ℤ) z,
      F (z + ((fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ)))) =
        F z + ((fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ))) := by
    intro n m
    set p := (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))
    set p' := (fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ))
    have hp : p ∈ T.lattice := (T.mem_lattice p).2 ⟨n, m, rfl⟩
    have hmem : ∀ z, F (z + p) - F z ∈ T'.lattice := by
      intro z
      have h : (QuotientAddGroup.mk (F z) : (Fin g → ℂ) ⧸ T'.lattice) =
          QuotientAddGroup.mk (F (z + p)) := by
        rw [hlift, hlift]
        congr 1
        exact (QuotientAddGroup.eq.2 (by simpa using hp))
      have := QuotientAddGroup.eq.1 h
      rwa [neg_add_eq_sub] at this
    let d : (Fin g → ℂ) → (T'.lattice : Set (Fin g → ℂ)) := fun z => ⟨F (z + p) - F z, hmem z⟩
    have hd : Continuous d :=
      ((F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous).subtype_mk _
    have hconst : ∀ z, d z = d 0 := fun z =>
      isPreconnected_univ.constant hd.continuousOn (Set.mem_univ z) (Set.mem_univ 0)
    have hγ : F p - F 0 = p' := by
      let γ : Path (0 : Fin g → ℂ) p :=
        { toFun := fun t => (t : ℝ) • p
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }
      let γ' : Path (F 0) (F p) :=
        { toFun := fun t => F ((t : ℝ) • p)
          continuous_toFun := F.continuous.comp (by fun_prop)
          source' := by simp
          target' := by simp }
      exact hmarked n m (F 0) (F p) γ γ' (fun t => hlift _)
    intro z
    have h := congrArg Subtype.val (hconst z)
    simp only [d, zero_add] at h
    rw [hγ] at h
    rw [← h]
    abel
  have hmark : ∀ (n m : Fin g → ℤ) z,
      F (z + (fun i => (n i : ℂ)) + Q.mulVec (fun i => (m i : ℂ))) =
        F z + (fun i => (n i : ℂ)) + Q'.mulVec (fun i => (m i : ℂ)) := by
    intro n m z
    rw [add_assoc, hshift, ← add_assoc]
  exact ⟨F, hFhol, hlift, hmark, (marked_entire_lift_rigid hg Q Q' hQ hQ' F hFhol hmark).1⟩

theorem finiteJet_matrix_counterexample {g : ℕ} (hg : 0 < g) (j : ℕ) :
    let Q₀ : Matrix (Fin g) (Fin g) ℂ := Complex.I • 1
    let Q₁ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun z a b =>
      Q₀ a b + if a.val = 0 ∧ b.val = 0 then z^(j+1) else 0
    (∀ a b k, k ≤ j → iteratedDeriv k (fun _ : ℂ => Q₀ a b) 0 = iteratedDeriv k (fun z => Q₁ z a b) 0) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r →
      IsUnit ((Q₁ z).map Complex.im).det ∧ Q₀ ≠ Q₁ z ∧
      ¬ ∃ f : (Fin g → ℂ) → (Fin g → ℂ), Differentiable ℂ f ∧
        ∀ (n m : Fin g → ℤ) w,
          f (w + (fun i => (n i : ℂ)) + Q₀.mulVec (fun i => (m i : ℂ))) =
            f w + (fun i => (n i : ℂ)) + (Q₁ z).mulVec (fun i => (m i : ℂ)) := by
  intro Q₀ Q₁
  have hQ₀ : Q₀.map Complex.im = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Q₀]
    · simp [Q₀, Matrix.one_apply_ne hab]
  have hQ₀u : IsUnit (Q₀.map Complex.im).det := by rw [hQ₀, Matrix.det_one]; exact isUnit_one
  refine ⟨fun a b k hk => ?_, 1, one_pos, fun z hz0 hz1 => ?_⟩
  · by_cases h : a.val = 0 ∧ b.val = 0
    · simp only [Q₁, h, and_self, if_true]
      exact jet_agree _ j k hk
    · simp only [Q₁, h, if_false, add_zero]
  have hdiag : (Q₁ z).map Complex.im = Matrix.diagonal (fun i : Fin g =>
      if i.val = 0 then 1 + (z^(j+1)).im else 1) := by
    ext a b
    change (Q₁ z a b).im = _
    by_cases hab : a = b
    · subst hab
      by_cases h0 : a.val = 0
      · simp [Q₁, Q₀, h0]
      · simp [Q₁, Q₀, h0]
    · have h0 : ¬ (a.val = 0 ∧ b.val = 0) := fun h => hab (Fin.ext (h.1.trans h.2.symm))
      simp [Q₁, Q₀, h0, Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  have hQ₁u : IsUnit ((Q₁ z).map Complex.im).det := by
    rw [hdiag, Matrix.det_diagonal]
    refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    split_ifs
    · have := (abs_lt.mp (im_pow_lt_one j z hz1)).1
      linarith
    · exact one_ne_zero
  have hne : Q₀ ≠ Q₁ z := by
    intro h
    have h' := congrFun (congrFun h ⟨0, hg⟩) ⟨0, hg⟩
    simp only [Q₁, and_self, if_true, left_eq_add] at h'
    exact (norm_pos_iff.mp hz0) (pow_eq_zero_iff (Nat.succ_ne_zero j) |>.mp h')
  refine ⟨hQ₁u, hne, ?_⟩
  rintro ⟨f, hf, hm⟩
  exact hne (marked_entire_lift_rigid hg Q₀ (Q₁ z) hQ₀u hQ₁u f hf hm).1

end FiniteJet

end RealizationFunctor
