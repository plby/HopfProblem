/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.GroupTheory.CoprodI
import Center.Native.HyperbolicBase

/-!
# Faithfulness of the action of `Γ = ℤ/3 * ℤ/4` on `ℍ` (ping-pong)

The two rotations `ell₂` (by `π/2` about `i`) and `ell₁` (by `2π/3` about `t₁ i`,
`t₁ = √3 (1 + √2)`) play ping-pong on `ℍ` with the sets

* `X₂ = {z : |z - 1| < √2 ∨ |z + 1| < √2}` — the complement of the closed sector of angle `π/2`
  at `i` around the upward direction, whose boundary rays are the arcs `|z ∓ 1| = √2` ending at
  the ideal points `±(1 + √2)`;
* `X₁ = {z : |z - c₁| > r₁ ∨ |z + c₁| > r₁}`, `c₁ = 1 + √2`, `r₁ = 2(1 + √2)` — the complement of
  the closed sector of angle `2π/3` at `t₁ i` around the downward direction, whose boundary rays
  are the arcs `|z ∓ c₁| = r₁`, ending at the same ideal points.

Both sectors together cover `ℍ` (the two small discs are internally tangent to the two large
discs at the ideal points), which is the content of the four inclusions `ell₂^k X₁ ⊆ X₂`
(`k = 1, 2, 3`) and `ell₁^k X₂ ⊆ X₁` (`k = 1, 2`); each is a one-line Möbius computation:
`ell₂ z + 1 = 2/(1 - z)`, `ell₂² z = -1/z`, `ell₂³ z - 1 = -2/(z + 1)`,
`ell₁ z + c₁ = 4t₁²/(√3 (t₁ - √3 z))`, `ell₁² z - c₁ = -4t₁²/(√3 (√3 z + t₁))`.
Mathlib's ping-pong lemma (`Monoid.CoprodI.lift_injective_of_ping_pong`) then gives
**`baseAction_injective`**: faithfulness of the triangle-group action.
-/

open Real Matrix UpperHalfPlane Complex
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## Möbius formulas for the generators -/

theorem im_pos' (z : ℍ) : 0 < (z : ℂ).im := z.im_pos

theorem coe_ne_one (z : ℍ) : (z : ℂ) ≠ 1 := by
  intro h; have := z.im_pos; rw [UpperHalfPlane.im, h] at this; simp at this

theorem coe_ne_neg_one (z : ℍ) : (z : ℂ) ≠ -1 := by
  intro h; have := z.im_pos; rw [UpperHalfPlane.im, h] at this; simp at this

theorem one_sub_coe_ne (z : ℍ) : (1 : ℂ) - z ≠ 0 := by
  intro h; exact coe_ne_one z (by linear_combination -h)

theorem coe_add_one_ne (z : ℍ) : (z : ℂ) + 1 ≠ 0 := by
  intro h; exact coe_ne_neg_one z (by linear_combination h)

theorem t₁_sub_sqrt3_coe_ne (z : ℍ) : (t₁ : ℂ) - √3 * z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hz : 0 < (z : ℂ).im := z.im_pos
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_sub,
    Complex.zero_im, zero_mul, add_zero] at hi
  nlinarith

theorem sqrt3_coe_add_t₁_ne (z : ℍ) : √3 * (z : ℂ) + t₁ ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hz : 0 < (z : ℂ).im := z.im_pos
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.zero_im, zero_mul, add_zero] at hi
  nlinarith

theorem ell₂_smul_coe (z : ℍ) : ((ell₂ • z : ℍ) : ℂ) = ((z : ℂ) + 1) / (1 - z) := by
  rw [coe_specialLinearGroup_apply]
  simp only [ell₂, rot_val, cos_pi_div_four, sin_pi_div_four, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val',
    Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : ((√2 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √2 / 2 := by positivity
    exact_mod_cast this.ne'
  have hd := one_sub_coe_ne z
  refine (div_eq_div_iff ?_ hd).mpr ?_
  · have : ((-(√2 / 2) : ℝ) : ℂ) * z + ((√2 / 2 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) * (1 - z) := by
      push_cast; ring
    rw [this]; exact mul_ne_zero h2 hd
  · push_cast; ring

theorem ell₂_sq_smul_coe (z : ℍ) : ((ell₂ ^ 2 • z : ℍ) : ℂ) = -1 / z := by
  rw [ell₂, rot_pow, coe_specialLinearGroup_apply]
  have hθ : (2 : ℕ) * (π / 4) = π / 2 := by ring
  simp only [rot_val, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.empty_val', Algebra.algebraMap_self, RingHom.id_apply]
  have hz := UpperHalfPlane.ne_zero z
  refine (div_eq_div_iff ?_ hz).mpr ?_
  · push_cast; simpa using hz
  · push_cast; ring

theorem cos_three_pi_div_four : Real.cos (3 * (π / 4)) = -(√2 / 2) := by
  rw [show 3 * (π / 4) = π - π / 4 by ring, Real.cos_pi_sub, cos_pi_div_four]

theorem sin_three_pi_div_four : Real.sin (3 * (π / 4)) = √2 / 2 := by
  rw [show 3 * (π / 4) = π - π / 4 by ring, Real.sin_pi_sub, sin_pi_div_four]

theorem ell₂_cube_smul_coe (z : ℍ) : ((ell₂ ^ 3 • z : ℍ) : ℂ) = ((z : ℂ) - 1) / (z + 1) := by
  rw [ell₂, rot_pow, coe_specialLinearGroup_apply]
  simp only [rot_val, Nat.cast_ofNat, cos_three_pi_div_four, sin_three_pi_div_four,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Algebra.algebraMap_self, RingHom.id_apply]
  have h2 : ((√2 / 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √2 / 2 := by positivity
    exact_mod_cast this.ne'
  have hd := coe_add_one_ne z
  refine (div_eq_div_iff ?_ hd).mpr ?_
  · have : ((-(√2 / 2) : ℝ) : ℂ) * z + ((-(√2 / 2) : ℝ) : ℂ) =
        -((√2 / 2 : ℝ) : ℂ) * (z + 1) := by push_cast; ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr h2) hd
  · push_cast; ring

theorem ell₁_smul_coe (z : ℍ) :
    ((ell₁ • z : ℍ) : ℂ) = ((t₁ : ℂ) * z + √3 * t₁ ^ 2) / (t₁ - √3 * z) := by
  rw [coe_specialLinearGroup_apply]
  simp only [ell₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Algebra.algebraMap_self, RingHom.id_apply]
  have ht : (t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  have hd := t₁_sub_sqrt3_coe_ne z
  refine (div_eq_div_iff ?_ hd).mpr ?_
  · have : (((-(√3 / 2) / t₁ : ℝ)) : ℂ) * z + ((1 / 2 : ℝ) : ℂ) =
        (1 / (2 * t₁)) * ((t₁ : ℂ) - √3 * z) := by push_cast; field_simp; ring
    rw [this]; exact mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero ht)) hd
  · push_cast; field_simp; ring

/-- `ell₁²` as an explicit matrix. -/
theorem ell₁_sq_val : ((ell₁ ^ 2 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![-(1 / 2), t₁ * (√3 / 2); -(√3 / 2) / t₁, -(1 / 2)] := by
  rw [pow_two, Matrix.SpecialLinearGroup.coe_mul]
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have ht : t₁ ≠ 0 := t₁_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ell₁, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> nlinarith [h3]

theorem ell₁_sq_smul_coe (z : ℍ) :
    ((ell₁ ^ 2 • z : ℍ) : ℂ) = ((t₁ : ℂ) * z - √3 * t₁ ^ 2) / (√3 * z + t₁) := by
  rw [coe_specialLinearGroup_apply, ell₁_sq_val]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Algebra.algebraMap_self, RingHom.id_apply]
  have ht : (t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  have hd := sqrt3_coe_add_t₁_ne z
  refine (div_eq_div_iff ?_ hd).mpr ?_
  · have : (((-(√3 / 2) / t₁ : ℝ)) : ℂ) * z + ((-(1 / 2) : ℝ) : ℂ) =
        -(1 / (2 * t₁)) * (√3 * (z : ℂ) + t₁) := by push_cast; field_simp; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero ht))) hd
  · push_cast; field_simp; ring

/-! ## The ping-pong sets -/

/-- The ideal vertex `c₁ = 1 + √2` (also the centre of the large circles). -/
def c₁ : ℝ := 1 + √2

/-- The radius `r₁ = 2 (1 + √2)` of the large circles. -/
def r₁ : ℝ := 2 * (1 + √2)

theorem t₁_eq : t₁ = √3 * c₁ := rfl

/-- The ping-pong set at `t₁ i`: outside at least one of the large circles. -/
def pingX₁ : Set ℍ := {z | r₁ ^ 2 < normSq ((z : ℂ) - c₁) ∨ r₁ ^ 2 < normSq ((z : ℂ) + c₁)}

/-- The ping-pong set at `i`: inside at least one of the small circles. -/
def pingX₂ : Set ℍ := {z | normSq ((z : ℂ) - 1) < 2 ∨ normSq ((z : ℂ) + 1) < 2}

theorem sqrt2_facts : √2 * √2 = (2 : ℝ) ∧ (1.4 : ℝ) < √2 ∧ √2 < (1.5 : ℝ) := by
  refine ⟨Real.mul_self_sqrt (by norm_num), ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Inside a small circle means strictly inside both large circles. -/
theorem large_of_small {z : ℍ} (h : normSq ((z : ℂ) - 1) < 2 ∨ normSq ((z : ℂ) + 1) < 2) :
    normSq ((z : ℂ) - c₁) < r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) < r₁ ^ 2 := by
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero,
    c₁, r₁] at h ⊢
  rcases h with h | h <;> constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1),
    sq_nonneg y, sq_nonneg (x - 1 - √2), sq_nonneg (x + 1 + √2)]

/-- Outside a large circle means strictly outside both small circles. -/
theorem small_of_large {z : ℍ} (h : z ∈ pingX₁) :
    2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1) := by
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  simp only [pingX₁, Set.mem_ofPred_eq] at h
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero,
    c₁, r₁] at h hc
  rcases hc with hc | hc <;> rcases h with h | h <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1),
    sq_nonneg y, sq_nonneg (x - 1 - √2), sq_nonneg (x + 1 + √2)]

theorem pingX₁_nonempty : pingX₁.Nonempty := by
  refine ⟨⟨(10 : ℂ) * Complex.I, by simp⟩, Or.inl ?_⟩
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  simp only [normSq_apply, c₁, r₁, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  norm_num
  nlinarith

theorem pingX₂_nonempty : pingX₂.Nonempty := by
  refine ⟨⟨(1 : ℂ) + (1 / 2 : ℝ) * Complex.I, by simp⟩, Or.inl ?_⟩
  simp only [normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_num

theorem pingX_disjoint : Disjoint pingX₁ pingX₂ := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨a, b⟩ := large_of_small h2
  simp only [pingX₁, Set.mem_ofPred_eq] at h1
  rcases h1 with h1 | h1 <;> linarith

/-! ## The four inclusions -/

theorem normSq_sub_one_pos (z : ℍ) : 0 < normSq ((z : ℂ) - 1) :=
  normSq_pos.mpr (sub_ne_zero.mpr (coe_ne_one z))

theorem normSq_add_one_pos (z : ℍ) : 0 < normSq ((z : ℂ) + 1) :=
  normSq_pos.mpr (coe_add_one_ne z)

/-- Strictly outside the small circle at `1`, `ell₂ z` is inside the small circle at `-1`. -/
theorem ell₂_smul_mem_of_lt (z : ℍ) (h1 : 2 < normSq ((z : ℂ) - 1)) : ell₂ • z ∈ pingX₂ := by
  refine Or.inr ?_
  rw [ell₂_smul_coe]
  have hd := one_sub_coe_ne z
  have : ((z : ℂ) + 1) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
  rw [this, normSq_div]
  have hn : normSq ((1 : ℂ) - z) = normSq ((z : ℂ) - 1) := by
    rw [← normSq_neg]; congr 1; ring
  rw [hn, div_lt_iff₀ (normSq_sub_one_pos z)]
  norm_num
  linarith

/-- Strictly outside both small circles, `ell₂² z = -1/z` is inside the small circle at `1`. -/
theorem ell₂_sq_smul_mem_of_lt (z : ℍ) (h1 : 2 < normSq ((z : ℂ) - 1))
    (h2 : 2 < normSq ((z : ℂ) + 1)) : ell₂ ^ 2 • z ∈ pingX₂ := by
  refine Or.inl ?_
  rw [ell₂_sq_smul_coe]
  have hz0 := UpperHalfPlane.ne_zero z
  have : (-1 : ℂ) / z - 1 = -((z : ℂ) + 1) / z := by field_simp; ring
  rw [this, normSq_div, normSq_neg, div_lt_iff₀ (normSq_pos.mpr hz0)]
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, sub_zero, add_zero] at h1 h2 ⊢
  nlinarith

/-- Strictly outside the small circle at `-1`, `ell₂³ z` is inside the small circle at `1`. -/
theorem ell₂_cube_smul_mem_of_lt (z : ℍ) (h2 : 2 < normSq ((z : ℂ) + 1)) :
    ell₂ ^ 3 • z ∈ pingX₂ := by
  refine Or.inl ?_
  rw [ell₂_cube_smul_coe]
  have hd := coe_add_one_ne z
  have : ((z : ℂ) - 1) / (z + 1) - 1 = -2 / (z + 1) := by field_simp; ring
  rw [this, normSq_div, div_lt_iff₀ (normSq_add_one_pos z)]
  norm_num
  linarith

theorem sqrt3_facts : √3 * √3 = (3 : ℝ) ∧ (0 : ℝ) < √3 :=
  ⟨Real.mul_self_sqrt (by norm_num), Real.sqrt_pos.mpr (by norm_num)⟩

/-- Strictly inside the large circle at `c₁`, `ell₁ z` is outside the large circle at `-c₁`. -/
theorem ell₁_smul_mem_of_lt (z : ℍ) (h1 : normSq ((z : ℂ) - c₁) < r₁ ^ 2) :
    ell₁ • z ∈ pingX₁ := by
  refine Or.inr ?_
  rw [ell₁_smul_coe]
  obtain ⟨h3, h3pos⟩ := sqrt3_facts
  have hd := t₁_sub_sqrt3_coe_ne z
  have ht : (t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  have h3c : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3pos.ne'
  -- `ell₁ z + c₁ = 4 t₁² / (√3 (t₁ - √3 z))`
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast (by nlinarith [h3] : √3 ^ 2 = (3 : ℝ))
  have e : ((t₁ : ℂ) * z + √3 * t₁ ^ 2) / (t₁ - √3 * z) + (c₁ : ℂ) =
      4 * t₁ ^ 2 / (√3 * (t₁ - √3 * z)) := by
    rw [div_add' _ _ _ hd, div_eq_div_iff hd (mul_ne_zero h3c hd), t₁_eq]
    push_cast
    linear_combination ((√3 : ℂ) ^ 3 * c₁ ^ 2 * (c₁ - z)) * h3sq
  rw [e, normSq_div, lt_div_iff₀ (normSq_pos.mpr (mul_ne_zero h3c hd))]
  -- `t₁ - √3 z = √3 (c₁ - z)`
  have e2 : (t₁ : ℂ) - √3 * z = √3 * (c₁ - z) := by rw [t₁_eq]; push_cast; ring
  rw [e2, ← mul_assoc, normSq_mul, normSq_mul]
  have hn : normSq ((c₁ : ℂ) - z) = normSq ((z : ℂ) - c₁) := by
    rw [← normSq_neg]; congr 1; ring
  rw [hn]
  have h3n : normSq (√3 : ℂ) = 3 := by
    rw [normSq_ofReal]; nlinarith [h3]
  have h4 : normSq (4 * (t₁ : ℂ) ^ 2) = 16 * t₁ ^ 4 := by
    rw [normSq_mul, map_pow, normSq_ofReal, show normSq (4 : ℂ) = 16 by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
    ring
  rw [h3n, h4]
  have hr : r₁ = 2 * t₁ / √3 := by rw [t₁_eq, r₁, c₁]; field_simp
  rw [hr]
  have ht1 := t₁_pos
  rw [div_pow, show (√3 : ℝ) ^ 2 = 3 by nlinarith [h3]]
  rw [hr, div_pow, show (√3 : ℝ) ^ 2 = 3 by nlinarith [h3]] at h1
  nlinarith [mul_pos ht1 ht1, h1]

/-- Strictly inside the large circle at `-c₁`, `ell₁² z` is outside the large circle at `c₁`. -/
theorem ell₁_sq_smul_mem_of_lt (z : ℍ) (h2 : normSq ((z : ℂ) + c₁) < r₁ ^ 2) :
    ell₁ ^ 2 • z ∈ pingX₁ := by
  refine Or.inl ?_
  rw [ell₁_sq_smul_coe]
  obtain ⟨h3, h3pos⟩ := sqrt3_facts
  have hd := sqrt3_coe_add_t₁_ne z
  have ht : (t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  have h3c : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3pos.ne'
  have h3sq : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast (by nlinarith [h3] : √3 ^ 2 = (3 : ℝ))
  have e : ((t₁ : ℂ) * z - √3 * t₁ ^ 2) / (√3 * z + t₁) - (c₁ : ℂ) =
      -(4 * t₁ ^ 2) / (√3 * (√3 * z + t₁)) := by
    rw [div_sub' hd, div_eq_div_iff hd (mul_ne_zero h3c hd), t₁_eq]
    push_cast
    linear_combination (-(√3 : ℂ) ^ 3 * c₁ ^ 2 * (z + c₁)) * h3sq
  rw [e, normSq_div, normSq_neg, lt_div_iff₀ (normSq_pos.mpr (mul_ne_zero h3c hd))]
  have e2 : √3 * (z : ℂ) + t₁ = √3 * (z + c₁) := by rw [t₁_eq]; push_cast; ring
  rw [e2, ← mul_assoc, normSq_mul, normSq_mul]
  have h3n : normSq (√3 : ℂ) = 3 := by
    rw [normSq_ofReal]; nlinarith [h3]
  have h4 : normSq (4 * (t₁ : ℂ) ^ 2) = 16 * t₁ ^ 4 := by
    rw [normSq_mul, map_pow, normSq_ofReal, show normSq (4 : ℂ) = 16 by
      rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
    ring
  rw [h3n, h4]
  have hr : r₁ = 2 * t₁ / √3 := by rw [t₁_eq, r₁, c₁]; field_simp
  rw [hr]
  have ht1 := t₁_pos
  rw [div_pow, show (√3 : ℝ) ^ 2 = 3 by nlinarith [h3]]
  rw [hr, div_pow, show (√3 : ℝ) ^ 2 = 3 by nlinarith [h3]] at h2
  nlinarith [mul_pos ht1 ht1, h2]

theorem ell₂_smul_mem (z : ℍ) (hz : z ∈ pingX₁) : ell₂ • z ∈ pingX₂ :=
  ell₂_smul_mem_of_lt z (small_of_large hz).1

theorem ell₂_sq_smul_mem (z : ℍ) (hz : z ∈ pingX₁) : ell₂ ^ 2 • z ∈ pingX₂ :=
  ell₂_sq_smul_mem_of_lt z (small_of_large hz).1 (small_of_large hz).2

theorem ell₂_cube_smul_mem (z : ℍ) (hz : z ∈ pingX₁) : ell₂ ^ 3 • z ∈ pingX₂ :=
  ell₂_cube_smul_mem_of_lt z (small_of_large hz).2

theorem ell₁_smul_mem (z : ℍ) (hz : z ∈ pingX₂) : ell₁ • z ∈ pingX₁ :=
  ell₁_smul_mem_of_lt z (large_of_small hz).1

theorem ell₁_sq_smul_mem (z : ℍ) (hz : z ∈ pingX₂) : ell₁ ^ 2 • z ∈ pingX₁ :=
  ell₁_sq_smul_mem_of_lt z (large_of_small hz).2

/-! ## The ping-pong lemma -/

/-- The two cyclic factors, indexed by `Bool`: `false ↦ ℤ/3`, `true ↦ ℤ/4`. -/
abbrev CyclicFactor (b : Bool) : Type := Multiplicative (ZMod (bif b then 4 else 3))

/-- The generators of the factors acting on `ℍ`. -/
def factorAction : (b : Bool) → CyclicFactor b →* (ℍ ≃ₜ ℍ)
  | false => MonoidHom.ofPowEqOne 3 (slToHomeo ell₁) slToHomeo_ell₁_pow_three
  | true => MonoidHom.ofPowEqOne 4 (slToHomeo ell₂) slToHomeo_ell₂_pow_four

/-- The ping-pong sets, indexed by the factors. -/
def pingSet : Bool → Set ℍ
  | false => pingX₁
  | true => pingX₂

theorem pingPong_false (h : CyclicFactor false) (hh : h ≠ 1) :
    factorAction false h • pingSet true ⊆ pingSet false := by
  rintro _ ⟨z, hz, rfl⟩
  let h' : Multiplicative (ZMod 3) := h
  change (slToHomeo ell₁ ^ h'.toAdd.val) z ∈ pingX₁
  rw [← map_pow, slToHomeo_apply]
  have hval : h'.toAdd.val = 1 ∨ h'.toAdd.val = 2 := by
    have h3 : h'.toAdd.val < 3 := ZMod.val_lt _
    have h0 : h'.toAdd.val ≠ 0 := by
      intro h0
      apply hh
      show h' = 1
      exact toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
    omega
  rcases hval with hv | hv <;> rw [hv]
  · rw [pow_one]; exact ell₁_smul_mem z hz
  · exact ell₁_sq_smul_mem z hz

theorem pingPong_true (h : CyclicFactor true) (hh : h ≠ 1) :
    factorAction true h • pingSet false ⊆ pingSet true := by
  rintro _ ⟨z, hz, rfl⟩
  let h' : Multiplicative (ZMod 4) := h
  change (slToHomeo ell₂ ^ h'.toAdd.val) z ∈ pingX₂
  rw [← map_pow, slToHomeo_apply]
  have hval : h'.toAdd.val = 1 ∨ h'.toAdd.val = 2 ∨ h'.toAdd.val = 3 := by
    have h4 : h'.toAdd.val < 4 := ZMod.val_lt _
    have h0 : h'.toAdd.val ≠ 0 := by
      intro h0
      apply hh
      show h' = 1
      exact toAdd_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
    omega
  rcases hval with hv | hv | hv <;> rw [hv]
  · rw [pow_one]; exact ell₂_smul_mem z hz
  · exact ell₂_sq_smul_mem z hz
  · exact ell₂_cube_smul_mem z hz

theorem three_le_card_factor_true : 3 ≤ Cardinal.mk (CyclicFactor true) := by
  change 3 ≤ Cardinal.mk (Multiplicative (ZMod 4))
  rw [Cardinal.mk_fintype]
  simp only [Fintype.card_multiplicative, ZMod.card]
  norm_num

/-- The free product of the factors maps injectively into the homeomorphisms of `ℍ`. -/
theorem coprodI_lift_injective : Function.Injective (Monoid.CoprodI.lift factorAction) := by
  refine Monoid.CoprodI.lift_injective_of_ping_pong factorAction
    (Or.inr ⟨true, three_le_card_factor_true⟩) pingSet ?_ ?_ ?_
  · intro b; cases b
    · exact pingX₁_nonempty
    · exact pingX₂_nonempty
  · intro i j hij
    cases i <;> cases j <;> simp at hij
    · exact pingX_disjoint
    · exact pingX_disjoint.symm
  · intro i j hij h hh
    cases i <;> cases j <;> simp at hij
    · exact pingPong_false h hh
    · exact pingPong_true h hh

/-- `Γ = ℤ/3 * ℤ/4` as the free product of the two factors. -/
def toCoprodI : Γ →* Monoid.CoprodI CyclicFactor :=
  Monoid.Coprod.lift (Monoid.CoprodI.of (M := CyclicFactor) (i := false))
    (Monoid.CoprodI.of (M := CyclicFactor) (i := true))

/-- The inverse of `toCoprodI`. -/
def ofCoprodI : Monoid.CoprodI CyclicFactor →* Γ :=
  Monoid.CoprodI.lift (fun b => match b with
    | false => (Monoid.Coprod.inl : Multiplicative (ZMod 3) →* Γ)
    | true => (Monoid.Coprod.inr : Multiplicative (ZMod 4) →* Γ))

theorem ofCoprodI_toCoprodI_inl (x : Multiplicative (ZMod 3)) :
    ofCoprodI (toCoprodI (Monoid.Coprod.inl x)) = Monoid.Coprod.inl x := by
  rw [toCoprodI, Monoid.Coprod.lift_apply_inl]
  exact Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := false) x

theorem ofCoprodI_toCoprodI_inr (x : Multiplicative (ZMod 4)) :
    ofCoprodI (toCoprodI (Monoid.Coprod.inr x)) = Monoid.Coprod.inr x := by
  rw [toCoprodI, Monoid.Coprod.lift_apply_inr]
  exact Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := true) x

theorem ofCoprodI_comp_toCoprodI : ofCoprodI.comp toCoprodI = MonoidHom.id Γ := by
  apply Monoid.Coprod.hom_ext
  · ext x; exact ofCoprodI_toCoprodI_inl x
  · ext x; exact ofCoprodI_toCoprodI_inr x

theorem toCoprodI_injective : Function.Injective toCoprodI := by
  intro x y h
  have := congrArg ofCoprodI h
  rwa [← MonoidHom.comp_apply, ofCoprodI_comp_toCoprodI, ← MonoidHom.comp_apply,
    ofCoprodI_comp_toCoprodI, MonoidHom.id_apply, MonoidHom.id_apply] at this

theorem baseAction_eq_lift_comp :
    baseAction = (Monoid.CoprodI.lift factorAction).comp toCoprodI := by
  apply Γ.hom_ext
  · rw [MonoidHom.comp_apply, baseAction_a₁, a₁, toCoprodI, Monoid.Coprod.lift_apply_inl,
      Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := false)]
    exact (MonoidHom.ofPowEqOne_ofAdd_one 3 (by norm_num) (slToHomeo ell₁)
      slToHomeo_ell₁_pow_three).symm
  · rw [MonoidHom.comp_apply, baseAction_a₂, a₂, toCoprodI, Monoid.Coprod.lift_apply_inr,
      Monoid.CoprodI.lift_of (M := CyclicFactor) _ (i := true)]
    exact (MonoidHom.ofPowEqOne_ofAdd_one 4 (by norm_num) (slToHomeo ell₂)
      slToHomeo_ell₂_pow_four).symm

/-- The action of `Γ = ℤ/3 * ℤ/4` on `ℍ` is faithful (the ping-pong lemma). -/
theorem baseAction_injective : Function.Injective baseAction := by
  rw [baseAction_eq_lift_comp, MonoidHom.coe_comp]
  exact coprodI_lift_injective.comp toCoprodI_injective

end Center.Native
