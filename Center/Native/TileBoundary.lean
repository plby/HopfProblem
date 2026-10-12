/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CompactCore

/-!
# The boundary identifications of the fundamental quadrilateral

The closed quadrilateral `closedTile` (vertices `i`, `t₁ i` and the ideal points `±c₁`) is a
fundamental domain for `Γ`: its translates cover `ℍ` (`Covering.lean`) and have disjoint
interiors (`BaseDiscrete.lean`).  This module proves the third part, the identifications on its
boundary: **if `z` and `g z` both lie in the quadrilateral and `g ≠ 1`, then `z` is a boundary
point and `g z = σ z`**, where `σ : z ↦ -z̄` is the reflection in the imaginary axis
(`smul_eq_reflect_of_mem_closedTile`).

The reason is that each side pairing coincides with `σ` on its side: on the circle `|z - 1| = √2`
the rotation `a₂` is `z ↦ -z̄` (`(z+1)/(1-z) = -z̄ ⟺ |z-1|² = 2`), on `|z + 1| = √2` so is `a₂⁻¹`,
on `|z - c₁| = 2c₁` so is `a₁`, and on `|z + c₁| = 2c₁` so is `a₁⁻¹` (`ell₂_smul_eq_reflect` …).
The proof is local: near every point of the quadrilateral finitely many explicit translates cover
a neighbourhood (two along an open side, four around `i`, three around `t₁ i`), and an open set
meeting the closure of a tile meets its interior, so a translate containing the point is one of
them (`inv_mem_of_smul_mem_closedTile`).  The quadrilateral is the closure of its interior
(`closedTile_subset_closure_pingRegion`) because near a tight small circle a vertical shift up,
near a tight large circle a vertical shift down, lands in the interior; a small and a large circle
are never tight together (they are tangent at the ideal vertices).

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set Filter
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## Coordinates -/

theorem normSq_sub_one' (z : ℂ) : normSq (z - 1) = (z.re - 1) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply]; ring

theorem normSq_add_one' (z : ℂ) : normSq (z + 1) = (z.re + 1) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply]; ring

theorem normSq_sub_ofReal' (z : ℂ) (c : ℝ) : normSq (z - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply]; ring

theorem normSq_add_ofReal' (z : ℂ) (c : ℝ) : normSq (z + c) = (z.re + c) ^ 2 + z.im ^ 2 := by
  simp [normSq_apply]; ring

theorem c₁_pos : 0 < c₁ := by rw [c₁]; positivity

theorem r₁_eq : r₁ = 2 * c₁ := rfl

theorem c₁_mul_self : c₁ * c₁ = 3 + 2 * √2 := c₁_sq

theorem sqrt2_mul_self : √2 * √2 = (2 : ℝ) := sqrt2_facts.1

/-- The membership in the closed tile in real coordinates. -/
theorem mem_closedTile_iff (z : ℍ) :
    z ∈ closedTile ↔
      ((z : ℂ).re - c₁) ^ 2 + (z : ℂ).im ^ 2 ≤ r₁ ^ 2 ∧
      ((z : ℂ).re + c₁) ^ 2 + (z : ℂ).im ^ 2 ≤ r₁ ^ 2 ∧
      2 ≤ ((z : ℂ).re - 1) ^ 2 + (z : ℂ).im ^ 2 ∧
      2 ≤ ((z : ℂ).re + 1) ^ 2 + (z : ℂ).im ^ 2 := by
  simp only [closedTile, Set.mem_setOf_eq, normSq_sub_one', normSq_add_one', normSq_sub_ofReal',
    normSq_add_ofReal']

theorem mem_pingRegion_iff (z : ℍ) :
    z ∈ pingRegion ↔
      ((z : ℂ).re - c₁) ^ 2 + (z : ℂ).im ^ 2 < r₁ ^ 2 ∧
      ((z : ℂ).re + c₁) ^ 2 + (z : ℂ).im ^ 2 < r₁ ^ 2 ∧
      2 < ((z : ℂ).re - 1) ^ 2 + (z : ℂ).im ^ 2 ∧
      2 < ((z : ℂ).re + 1) ^ 2 + (z : ℂ).im ^ 2 := by
  simp only [pingRegion, Set.mem_setOf_eq, normSq_sub_one', normSq_add_one', normSq_sub_ofReal',
    normSq_add_ofReal']

/-! ## The reflection `σ : z ↦ -z̄` -/

/-- The reflection in the imaginary axis. -/
def reflect (z : ℍ) : ℍ := ⟨-(starRingEnd ℂ) (z : ℂ), by simpa using z.im_pos⟩

@[simp] theorem coe_reflect (z : ℍ) : ((reflect z : ℍ) : ℂ) = -(starRingEnd ℂ) (z : ℂ) := rfl

@[simp] theorem re_reflect (z : ℍ) : ((reflect z : ℍ) : ℂ).re = -(z : ℂ).re := by simp

@[simp] theorem im_reflect (z : ℍ) : ((reflect z : ℍ) : ℂ).im = (z : ℂ).im := by simp

@[simp] theorem reflect_reflect (z : ℍ) : reflect (reflect z) = z := by
  apply UpperHalfPlane.ext; simp

theorem continuous_reflect : Continuous reflect := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  exact (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).neg

theorem reflect_eq_self_iff (z : ℍ) : reflect z = z ↔ (z : ℂ).re = 0 := by
  constructor
  · intro h
    have := congrArg (fun w : ℍ => ((w : ℍ) : ℂ).re) h
    rw [re_reflect] at this
    linarith
  · intro h
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_re] at h
    apply Complex.ext <;> simp [h]

theorem normSq_reflect_sub_one (z : ℍ) :
    normSq (((reflect z : ℍ) : ℂ) - 1) = normSq ((z : ℂ) + 1) := by
  rw [normSq_sub_one', normSq_add_one', re_reflect, im_reflect]; ring

theorem normSq_reflect_add_one (z : ℍ) :
    normSq (((reflect z : ℍ) : ℂ) + 1) = normSq ((z : ℂ) - 1) := by
  rw [normSq_sub_one', normSq_add_one', re_reflect, im_reflect]; ring

theorem normSq_reflect_sub_c₁ (z : ℍ) :
    normSq (((reflect z : ℍ) : ℂ) - c₁) = normSq ((z : ℂ) + c₁) := by
  rw [normSq_sub_ofReal', normSq_add_ofReal', re_reflect, im_reflect]; ring

theorem normSq_reflect_add_c₁ (z : ℍ) :
    normSq (((reflect z : ℍ) : ℂ) + c₁) = normSq ((z : ℂ) - c₁) := by
  rw [normSq_sub_ofReal', normSq_add_ofReal', re_reflect, im_reflect]; ring

theorem reflect_mem_closedTile_iff (z : ℍ) : reflect z ∈ closedTile ↔ z ∈ closedTile := by
  simp only [closedTile, Set.mem_setOf_eq, normSq_reflect_sub_one, normSq_reflect_add_one,
    normSq_reflect_sub_c₁, normSq_reflect_add_c₁]
  tauto

theorem reflect_mem_pingRegion_iff (z : ℍ) : reflect z ∈ pingRegion ↔ z ∈ pingRegion := by
  simp only [pingRegion, Set.mem_setOf_eq, normSq_reflect_sub_one, normSq_reflect_add_one,
    normSq_reflect_sub_c₁, normSq_reflect_add_c₁]
  tauto

/-! ## The generators in closed form -/

theorem a₂_smul (z : ℍ) : a₂ • z = ell₂ • z := by
  rw [Γ_smul_def, baseAction_a₂, slToHomeo_apply]

theorem a₂_pow_smul (k : ℕ) (z : ℍ) : a₂ ^ k • z = ell₂ ^ k • z := by
  rw [Γ_smul_def, map_pow, baseAction_a₂, ← map_pow, slToHomeo_apply]

theorem a₁_smul (z : ℍ) : a₁ • z = ell₁ • z := by
  rw [Γ_smul_def, baseAction_a₁, slToHomeo_apply]

theorem a₁_pow_smul (k : ℕ) (z : ℍ) : a₁ ^ k • z = ell₁ ^ k • z := by
  rw [Γ_smul_def, map_pow, baseAction_a₁, ← map_pow, slToHomeo_apply]

theorem a₂_inv_eq : a₂⁻¹ = a₂ ^ 3 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', a₂_pow_four]

theorem a₁_inv_eq : a₁⁻¹ = a₁ ^ 2 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', a₁_pow_three]

theorem c₁_sub_coe_ne (z : ℍ) : (c₁ : ℂ) - z ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact absurd this z.im_pos.ne'

/-- `ell₁ z = c₁ (z + 3c₁)/(c₁ - z)`. -/
theorem ell₁_smul_coe' (z : ℍ) :
    ((ell₁ • z : ℍ) : ℂ) = c₁ * ((z : ℂ) + 3 * c₁) / (c₁ - z) := by
  rw [ell₁_smul_coe, t₁_eq]
  obtain ⟨h3, h3pos⟩ := sqrt3_facts
  have h3c : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3pos.ne'
  have hd := c₁_sub_coe_ne z
  have hd' : (√3 : ℂ) * c₁ - √3 * z ≠ 0 := by
    rw [← mul_sub]; exact mul_ne_zero h3c hd
  push_cast
  rw [div_eq_div_iff hd' hd]
  have h3sq : (√3 : ℂ) * √3 = 3 := by exact_mod_cast h3
  linear_combination (√3 : ℂ) * c₁ ^ 2 * (c₁ - z) * h3sq

/-- `ell₁² z = c₁ (z - 3c₁)/(z + c₁)`. -/
theorem ell₁_sq_smul_coe' (z : ℍ) :
    ((ell₁ ^ 2 • z : ℍ) : ℂ) = c₁ * ((z : ℂ) - 3 * c₁) / (z + c₁) := by
  rw [ell₁_sq_smul_coe, t₁_eq]
  obtain ⟨h3, h3pos⟩ := sqrt3_facts
  have h3c : (√3 : ℂ) ≠ 0 := by exact_mod_cast h3pos.ne'
  have hd := coe_add_c₁_ne z
  have hd' : (√3 : ℂ) * z + √3 * c₁ ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero h3c hd
  push_cast
  rw [div_eq_div_iff hd' hd]
  have h3sq : (√3 : ℂ) * √3 = 3 := by exact_mod_cast h3
  linear_combination -(√3 : ℂ) * c₁ ^ 2 * (z + c₁) * h3sq

/-! ## The side pairings coincide with the reflection on the sides -/

/-- On the circle `|z - 1| = √2`, `a₂` is the reflection `z ↦ -z̄`. -/
theorem ell₂_smul_eq_reflect {z : ℍ} (h : normSq ((z : ℂ) - 1) = 2) : ell₂ • z = reflect z := by
  apply UpperHalfPlane.ext
  rw [ell₂_smul_coe, coe_reflect, div_eq_iff (one_sub_coe_ne z)]
  rw [normSq_sub_one'] at h
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
  apply Complex.ext <;> simp <;> nlinarith

/-- On the circle `|z + 1| = √2`, `a₂⁻¹ = a₂³` is the reflection `z ↦ -z̄`. -/
theorem ell₂_cube_smul_eq_reflect {z : ℍ} (h : normSq ((z : ℂ) + 1) = 2) :
    ell₂ ^ 3 • z = reflect z := by
  apply UpperHalfPlane.ext
  rw [ell₂_cube_smul_coe, coe_reflect, div_eq_iff (coe_add_one_ne z)]
  rw [normSq_add_one'] at h
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
  apply Complex.ext <;> simp <;> nlinarith

/-- On the circle `|z - c₁| = 2c₁`, `a₁` is the reflection `z ↦ -z̄`. -/
theorem ell₁_smul_eq_reflect {z : ℍ} (h : normSq ((z : ℂ) - c₁) = r₁ ^ 2) :
    ell₁ • z = reflect z := by
  apply UpperHalfPlane.ext
  rw [ell₁_smul_coe', coe_reflect, div_eq_iff (c₁_sub_coe_ne z)]
  rw [normSq_sub_ofReal', r₁_eq] at h
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
  have hc := c₁_pos
  apply Complex.ext <;> simp <;> nlinarith

/-- On the circle `|z + c₁| = 2c₁`, `a₁⁻¹ = a₁²` is the reflection `z ↦ -z̄`. -/
theorem ell₁_sq_smul_eq_reflect {z : ℍ} (h : normSq ((z : ℂ) + c₁) = r₁ ^ 2) :
    ell₁ ^ 2 • z = reflect z := by
  apply UpperHalfPlane.ext
  rw [ell₁_sq_smul_coe', coe_reflect, div_eq_iff (coe_add_c₁_ne z)]
  rw [normSq_add_ofReal', r₁_eq] at h
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
  have hc := c₁_pos
  apply Complex.ext <;> simp <;> nlinarith

/-! ## Circle equivalences: how the generators move the four circles -/

theorem normSq_one_sub (z : ℍ) : normSq (1 - (z : ℂ)) = normSq ((z : ℂ) - 1) := by
  rw [← normSq_neg]; congr 1; ring

theorem normSq_c₁_sub (z : ℍ) : normSq ((c₁ : ℂ) - z) = normSq ((z : ℂ) - c₁) := by
  rw [← normSq_neg]; congr 1; ring

/-- `|a₂ z + 1| ≥ √2 ⟺ |z - 1| ≤ √2`. -/
theorem two_le_normSq_ell₂_add_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ • z : ℍ) : ℂ) + 1) ↔ normSq ((z : ℂ) - 1) ≤ 2 := by
  rw [ell₂_smul_coe]
  have hd := one_sub_coe_ne z
  have e : ((z : ℂ) + 1) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
  rw [e, normSq_div, normSq_one_sub, le_div_iff₀ (normSq_sub_one_pos z),
    show normSq (2 : ℂ) = 4 by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
  constructor <;> intro h <;> linarith

/-- `|a₂ z - 1| ≥ √2 ⟺ |z + 1| ≥ √2`. -/
theorem two_le_normSq_ell₂_sub_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ • z : ℍ) : ℂ) - 1) ↔ 2 ≤ normSq ((z : ℂ) + 1) := by
  rw [ell₂_smul_coe]
  have hd := one_sub_coe_ne z
  have e : ((z : ℂ) + 1) / (1 - z) - 1 = 2 * z / (1 - z) := by field_simp; ring
  rw [e, normSq_div, normSq_one_sub, le_div_iff₀ (normSq_sub_one_pos z), normSq_mul,
    show normSq (2 : ℂ) = 4 by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num,
    normSq_sub_one', normSq_add_one', normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- `|a₂³ z - 1| ≥ √2 ⟺ |z + 1| ≤ √2`. -/
theorem two_le_normSq_ell₂_cube_sub_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ ^ 3 • z : ℍ) : ℂ) - 1) ↔ normSq ((z : ℂ) + 1) ≤ 2 := by
  rw [ell₂_cube_smul_coe]
  have hd := coe_add_one_ne z
  have e : ((z : ℂ) - 1) / (z + 1) - 1 = -2 / (z + 1) := by field_simp; ring
  rw [e, normSq_div, le_div_iff₀ (normSq_add_one_pos z), normSq_neg,
    show normSq (2 : ℂ) = 4 by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
  constructor <;> intro h <;> linarith

/-- `|a₂³ z + 1| ≥ √2 ⟺ |z - 1| ≥ √2`. -/
theorem two_le_normSq_ell₂_cube_add_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ ^ 3 • z : ℍ) : ℂ) + 1) ↔ 2 ≤ normSq ((z : ℂ) - 1) := by
  rw [ell₂_cube_smul_coe]
  have hd := coe_add_one_ne z
  have e : ((z : ℂ) - 1) / (z + 1) + 1 = 2 * z / (z + 1) := by field_simp; ring
  rw [e, normSq_div, le_div_iff₀ (normSq_add_one_pos z), normSq_mul,
    show normSq (2 : ℂ) = 4 by rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num,
    normSq_sub_one', normSq_add_one', normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- `|a₂² z - 1| ≥ √2 ⟺ |z - 1| ≤ √2`. -/
theorem two_le_normSq_ell₂_sq_sub_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ ^ 2 • z : ℍ) : ℂ) - 1) ↔ normSq ((z : ℂ) - 1) ≤ 2 := by
  rw [ell₂_sq_smul_coe]
  have hz0 := UpperHalfPlane.ne_zero z
  have e : (-1 : ℂ) / z - 1 = -((z : ℂ) + 1) / z := by field_simp; ring
  rw [e, normSq_div, normSq_neg, le_div_iff₀ (normSq_pos.mpr hz0), normSq_sub_one',
    normSq_add_one', normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- `|a₂² z + 1| ≥ √2 ⟺ |z + 1| ≤ √2`. -/
theorem two_le_normSq_ell₂_sq_add_one_iff (z : ℍ) :
    2 ≤ normSq (((ell₂ ^ 2 • z : ℍ) : ℂ) + 1) ↔ normSq ((z : ℂ) + 1) ≤ 2 := by
  rw [ell₂_sq_smul_coe]
  have hz0 := UpperHalfPlane.ne_zero z
  have e : (-1 : ℂ) / z + 1 = ((z : ℂ) - 1) / z := by field_simp; ring
  rw [e, normSq_div, le_div_iff₀ (normSq_pos.mpr hz0), normSq_sub_one',
    normSq_add_one', normSq_apply]
  constructor <;> intro h <;> nlinarith

theorem normSq_c₁_sq : normSq ((c₁ : ℂ) ^ 2) = c₁ ^ 4 := by
  rw [map_pow, normSq_ofReal]; ring

/-- `|a₁ z + c₁| ≤ 2c₁ ⟺ |z - c₁| ≥ 2c₁`. -/
theorem normSq_ell₁_add_c₁_le_iff (z : ℍ) :
    normSq (((ell₁ • z : ℍ) : ℂ) + c₁) ≤ r₁ ^ 2 ↔ r₁ ^ 2 ≤ normSq ((z : ℂ) - c₁) := by
  rw [ell₁_smul_coe']
  have hd := c₁_sub_coe_ne z
  have e : (c₁ : ℂ) * ((z : ℂ) + 3 * c₁) / (c₁ - z) + c₁ = 4 * (c₁ : ℂ) ^ 2 / (c₁ - z) := by
    field_simp; ring
  rw [e, normSq_div, normSq_c₁_sub, div_le_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr (coe_ne_c₁ z))),
    normSq_mul, normSq_c₁_sq, r₁_eq,
    show normSq (4 : ℂ) = 16 by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
  have hc := c₁_pos
  have hc2 : 0 < c₁ ^ 2 := by positivity
  constructor <;> intro h <;> nlinarith
where
  coe_ne_c₁ (z : ℍ) : (z : ℂ) ≠ c₁ := fun h => by
    have := congrArg Complex.im h; simp at this; exact absurd this z.im_pos.ne'

/-- `|a₁ z - c₁| ≤ 2c₁ ⟺ re z ≤ 0`: `a₁` carries the left half-plane onto the large disc
at `c₁`. -/
theorem normSq_ell₁_sub_c₁_le_iff (z : ℍ) :
    normSq (((ell₁ • z : ℍ) : ℂ) - c₁) ≤ r₁ ^ 2 ↔ (z : ℂ).re ≤ 0 := by
  rw [ell₁_smul_coe']
  have hd := c₁_sub_coe_ne z
  have e : (c₁ : ℂ) * ((z : ℂ) + 3 * c₁) / (c₁ - z) - c₁ = 2 * c₁ * ((z : ℂ) + c₁) / (c₁ - z) := by
    field_simp; ring
  rw [e, normSq_div, normSq_c₁_sub, div_le_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr
    (normSq_ell₁_add_c₁_le_iff.coe_ne_c₁ z))), normSq_mul, r₁_eq,
    show normSq (2 * (c₁ : ℂ)) = 4 * c₁ ^ 2 by
      rw [show (2 : ℂ) * c₁ = ((2 * c₁ : ℝ) : ℂ) by push_cast; ring, normSq_ofReal]; ring,
    normSq_sub_ofReal', normSq_add_ofReal']
  have hc := c₁_pos
  have hc3 : 0 < 16 * c₁ ^ 3 := by positivity
  have key : 4 * c₁ ^ 2 * (((z : ℂ).re + c₁) ^ 2 + (z : ℂ).im ^ 2) -
      (2 * c₁) ^ 2 * (((z : ℂ).re - c₁) ^ 2 + (z : ℂ).im ^ 2) = 16 * c₁ ^ 3 * (z : ℂ).re := by ring
  constructor
  · intro h
    by_contra hre
    rw [not_le] at hre
    have := mul_pos hc3 hre
    linarith
  · intro h
    nlinarith [mul_nonneg hc3.le (neg_nonneg.mpr h)]

/-- `|a₁² z - c₁| ≤ 2c₁ ⟺ |z + c₁| ≥ 2c₁`. -/
theorem normSq_ell₁_sq_sub_c₁_le_iff (z : ℍ) :
    normSq (((ell₁ ^ 2 • z : ℍ) : ℂ) - c₁) ≤ r₁ ^ 2 ↔ r₁ ^ 2 ≤ normSq ((z : ℂ) + c₁) := by
  rw [ell₁_sq_smul_coe']
  have hd := coe_add_c₁_ne z
  have e : (c₁ : ℂ) * ((z : ℂ) - 3 * c₁) / (z + c₁) - c₁ = -(4 * (c₁ : ℂ) ^ 2) / (z + c₁) := by
    field_simp; ring
  rw [e, normSq_div, normSq_neg, div_le_iff₀ (normSq_pos.mpr hd), normSq_mul, normSq_c₁_sq, r₁_eq,
    show normSq (4 : ℂ) = 16 by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, normSq_ofReal]; norm_num]
  have hc := c₁_pos
  have hc2 : 0 < c₁ ^ 2 := by positivity
  constructor <;> intro h <;> nlinarith

/-- `|a₁² z + c₁| ≤ 2c₁ ⟺ re z ≥ 0`: `a₁⁻¹` carries the right half-plane onto the large disc
at `-c₁`. -/
theorem normSq_ell₁_sq_add_c₁_le_iff (z : ℍ) :
    normSq (((ell₁ ^ 2 • z : ℍ) : ℂ) + c₁) ≤ r₁ ^ 2 ↔ 0 ≤ (z : ℂ).re := by
  rw [ell₁_sq_smul_coe']
  have hd := coe_add_c₁_ne z
  have e : (c₁ : ℂ) * ((z : ℂ) - 3 * c₁) / (z + c₁) + c₁ = 2 * c₁ * ((z : ℂ) - c₁) / (z + c₁) := by
    field_simp; ring
  rw [e, normSq_div, div_le_iff₀ (normSq_pos.mpr hd), normSq_mul, r₁_eq,
    show normSq (2 * (c₁ : ℂ)) = 4 * c₁ ^ 2 by
      rw [show (2 : ℂ) * c₁ = ((2 * c₁ : ℝ) : ℂ) by push_cast; ring, normSq_ofReal]; ring,
    normSq_sub_ofReal', normSq_add_ofReal']
  have hc := c₁_pos
  have hc3 : 0 < 16 * c₁ ^ 3 := by positivity
  have key : (2 * c₁) ^ 2 * (((z : ℂ).re + c₁) ^ 2 + (z : ℂ).im ^ 2) -
      4 * c₁ ^ 2 * (((z : ℂ).re - c₁) ^ 2 + (z : ℂ).im ^ 2) = 16 * c₁ ^ 3 * (z : ℂ).re := by ring
  constructor
  · intro h
    by_contra hre
    rw [not_le] at hre
    have := mul_pos hc3 (neg_pos.mpr hre)
    linarith
  · intro h
    nlinarith [mul_nonneg hc3.le h]

/-! ## Tangencies: a small and a large circle are never tight together -/

/-- On the large circle at `-c₁` (with `im > 0`) both small circles are strict: the two small
discs lie inside the large disc, touching its boundary only at the ideal vertex `c₁`. -/
theorem strict_small_of_tight_large_neg {z : ℍ} (h : normSq ((z : ℂ) + c₁) = r₁ ^ 2) :
    2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1) := by
  rw [normSq_add_ofReal', r₁_eq] at h
  rw [normSq_sub_one', normSq_add_one']
  have hy := z.im_pos
  rw [← UpperHalfPlane.coe_im] at hy
  have hc := c₁_pos
  have hcc := c₁_mul_self
  obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
  have hc1 : c₁ = 1 + √2 := rfl
  have hx : (z : ℂ).re < c₁ := by nlinarith
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hx) (by positivity : (0 : ℝ) < c₁ + 1)]
  · nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : (0 : ℝ) < c₁ - 1)]

/-- On the large circle at `c₁` both small circles are strict. -/
theorem strict_small_of_tight_large_pos {z : ℍ} (h : normSq ((z : ℂ) - c₁) = r₁ ^ 2) :
    2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1) := by
  have := strict_small_of_tight_large_neg (z := reflect z) (by rw [normSq_reflect_add_c₁, h])
  rw [normSq_reflect_sub_one, normSq_reflect_add_one] at this
  exact this.symm

/-- On the small circle at `1` both large circles are strict. -/
theorem strict_large_of_tight_small_one {z : ℍ} (h : normSq ((z : ℂ) - 1) = 2) :
    normSq ((z : ℂ) - c₁) < r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) < r₁ ^ 2 := by
  rw [normSq_sub_one'] at h
  rw [normSq_sub_ofReal', normSq_add_ofReal', r₁_eq]
  have hy := z.im_pos
  rw [← UpperHalfPlane.coe_im] at hy
  have hc := c₁_pos
  have hcc := c₁_mul_self
  obtain ⟨hs, hs1, hs2⟩ := sqrt2_facts
  have hc1 : c₁ = 1 + √2 := rfl
  have hx1 : (z : ℂ).re < c₁ := by nlinarith
  have hx2 : 1 - √2 < (z : ℂ).re := by nlinarith
  constructor
  · nlinarith
  · nlinarith [mul_pos (sub_pos.mpr hx1) (by positivity : (0 : ℝ) < c₁ + 1)]

/-- On the small circle at `-1` both large circles are strict. -/
theorem strict_large_of_tight_small_neg_one {z : ℍ} (h : normSq ((z : ℂ) + 1) = 2) :
    normSq ((z : ℂ) - c₁) < r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) < r₁ ^ 2 := by
  have := strict_large_of_tight_small_one (z := reflect z) (by rw [normSq_reflect_sub_one, h])
  rw [normSq_reflect_sub_c₁, normSq_reflect_add_c₁] at this
  exact this.symm

/-- The two small circles meet only at `i` (`re = 0`). -/
theorem re_eq_zero_of_tight_small {z : ℍ} (h1 : normSq ((z : ℂ) - 1) = 2)
    (h2 : normSq ((z : ℂ) + 1) = 2) : (z : ℂ).re = 0 := by
  rw [normSq_sub_one'] at h1; rw [normSq_add_one'] at h2; nlinarith

/-- The two large circles meet only on the imaginary axis. -/
theorem re_eq_zero_of_tight_large {z : ℍ} (h1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2)
    (h2 : normSq ((z : ℂ) + c₁) = r₁ ^ 2) : (z : ℂ).re = 0 := by
  rw [normSq_sub_ofReal'] at h1; rw [normSq_add_ofReal'] at h2
  have hc := c₁_pos
  nlinarith

/-- `|z + c₁|² - |z - c₁|² = 4 c₁ re z`. -/
theorem normSq_add_c₁_sub_normSq_sub_c₁ (z : ℍ) :
    normSq ((z : ℂ) + c₁) - normSq ((z : ℂ) - c₁) = 4 * c₁ * (z : ℂ).re := by
  rw [normSq_sub_ofReal', normSq_add_ofReal']; ring

/-- `|z + 1|² - |z - 1|² = 4 re z`. -/
theorem normSq_add_one_sub_normSq_sub_one (z : ℍ) :
    normSq ((z : ℂ) + 1) - normSq ((z : ℂ) - 1) = 4 * (z : ℂ).re := by
  rw [normSq_sub_one', normSq_add_one']; ring

/-! ## The quadrilateral is the closure of its interior -/

theorem closedTile_subset_closure_pingRegion : closedTile ⊆ closure pingRegion := by
  intro z hz
  rw [UpperHalfPlane.isEmbedding_coe.isInducing.closure_eq_preimage_closure_image, Set.mem_preimage]
  have hy := z.im_pos
  rw [← UpperHalfPlane.coe_im] at hy
  have hcont : ∀ (c : ℝ) (s : ℝ),
      Continuous fun t : ℝ => ((z : ℂ).re - c) ^ 2 + ((z : ℂ).im + s * t) ^ 2 := by
    intro c s; fun_prop
  by_cases hG : ((z : ℂ).re - c₁) ^ 2 + (z : ℂ).im ^ 2 < r₁ ^ 2 ∧
      ((z : ℂ).re + c₁) ^ 2 + (z : ℂ).im ^ 2 < r₁ ^ 2
  · -- shift upwards: the small circles improve, the large ones stay strict
    rw [mem_closedTile_iff] at hz
    obtain ⟨_, _, h3, h4⟩ := hz
    refine mem_closure_of_tendsto (f := fun t : ℝ => (z : ℂ) + t * Complex.I) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Tendsto (fun t : ℝ => (z : ℂ) + t * Complex.I) (𝓝 0) (𝓝 ((z : ℂ) + (0 : ℝ) * Complex.I)) :=
        (by fun_prop : Continuous fun t : ℝ => (z : ℂ) + t * Complex.I).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), ((z : ℂ).re - c₁) ^ 2 + ((z : ℂ).im + 1 * t) ^ 2 < r₁ ^ 2 :=
        (hcont c₁ 1).continuousAt.eventually_lt continuousAt_const (by simpa using hG.1)
      have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), ((z : ℂ).re - -c₁) ^ 2 + ((z : ℂ).im + 1 * t) ^ 2 < r₁ ^ 2 :=
        (hcont (-c₁) 1).continuousAt.eventually_lt continuousAt_const (by simpa using hG.2)
      filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht1 ht2 ht
      have ht0 : (0 : ℝ) < t := ht
      refine ⟨⟨(z : ℂ) + t * Complex.I, by simp; linarith [z.im_pos]⟩, ?_, rfl⟩
      rw [mem_pingRegion_iff]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at ht1 ht2 ⊢
      refine ⟨by simpa using ht1, by simpa using ht2, ?_, ?_⟩ <;> nlinarith
  · -- a large circle is tight: the small circles are strict, shift downwards
    have hz' := hz
    rw [mem_closedTile_iff] at hz'
    obtain ⟨h1, h2, _, _⟩ := hz'
    have hF : 2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1) := by
      rw [not_and_or, not_lt, not_lt] at hG
      rcases hG with h | h
      · exact strict_small_of_tight_large_pos (by rw [normSq_sub_ofReal']; exact le_antisymm h1 h)
      · exact strict_small_of_tight_large_neg (by rw [normSq_add_ofReal']; exact le_antisymm h2 h)
    rw [normSq_sub_one', normSq_add_one'] at hF
    refine mem_closure_of_tendsto (f := fun t : ℝ => (z : ℂ) - t * Complex.I) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
    · have : Tendsto (fun t : ℝ => (z : ℂ) - t * Complex.I) (𝓝 0) (𝓝 ((z : ℂ) - (0 : ℝ) * Complex.I)) :=
        (by fun_prop : Continuous fun t : ℝ => (z : ℂ) - t * Complex.I).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 < ((z : ℂ).re - 1) ^ 2 + ((z : ℂ).im + (-1) * t) ^ 2 :=
        continuousAt_const.eventually_lt (hcont 1 (-1)).continuousAt (by simpa using hF.1)
      have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 < ((z : ℂ).re - -1) ^ 2 + ((z : ℂ).im + (-1) * t) ^ 2 :=
        continuousAt_const.eventually_lt (hcont (-1) (-1)).continuousAt (by simpa using hF.2)
      have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), t < (z : ℂ).im := eventually_lt_nhds hy
      filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds,
        e3.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht1 ht2 ht3 ht
      have ht0 : (0 : ℝ) < t := ht
      refine ⟨⟨(z : ℂ) - t * Complex.I, by simp; rw [UpperHalfPlane.coe_im] at ht3; linarith⟩, ?_, rfl⟩
      rw [mem_pingRegion_iff]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero] at ht1 ht2 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at ht1 ⊢; nlinarith [ht1]
      · simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at ht2 ⊢; nlinarith [ht2]

/-! ## Local coverings by the adjacent tiles -/

theorem eventually_lt_of_lt {f g : ℍ → ℝ} (hf : Continuous f) (hg : Continuous g) {z : ℍ}
    (h : f z < g z) : ∀ᶠ y in 𝓝 z, f y < g y :=
  hf.continuousAt.eventually_lt hg.continuousAt h

theorem continuous_nsq_sub (g : Γ) (c : ℂ) :
    Continuous fun y : ℍ => normSq (((g • y : ℍ) : ℂ) - c) :=
  continuous_normSq.comp ((UpperHalfPlane.continuous_coe.comp (continuous_const_smul g)).sub
    continuous_const)

theorem continuous_nsq_add (g : Γ) (c : ℂ) :
    Continuous fun y : ℍ => normSq (((g • y : ℍ) : ℂ) + c) :=
  continuous_normSq.comp ((UpperHalfPlane.continuous_coe.comp (continuous_const_smul g)).add
    continuous_const)

theorem continuous_nsq_sub' (c : ℂ) : Continuous fun y : ℍ => normSq ((y : ℂ) - c) :=
  continuous_normSq.comp (UpperHalfPlane.continuous_coe.sub continuous_const)

theorem continuous_nsq_add' (c : ℂ) : Continuous fun y : ℍ => normSq ((y : ℂ) + c) :=
  continuous_normSq.comp (UpperHalfPlane.continuous_coe.add continuous_const)

theorem a₂_smul_self {z : ℍ} (h : (z : ℂ).re = 0) (h1 : normSq ((z : ℂ) - 1) = 2) : a₂ • z = z := by
  rw [a₂_smul, ell₂_smul_eq_reflect h1, reflect_eq_self_iff]; exact h

theorem a₁_smul_self {z : ℍ} (h : (z : ℂ).re = 0) (h1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2) :
    a₁ • z = z := by
  rw [a₁_smul, ell₁_smul_eq_reflect h1, reflect_eq_self_iff]; exact h

/-- Along the open side on the circle `|z - 1| = √2`: the tile and `a₂⁻¹ · tile` cover a
neighbourhood. -/
theorem eventually_cover_side_one {z : ℍ} (h1 : normSq ((z : ℂ) - 1) = 2)
    (h2 : 2 < normSq ((z : ℂ) + 1)) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₂ • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_large_of_tight_small_one h1
  have hz : a₂ • z = reflect z := by rw [a₂_smul, ell₂_smul_eq_reflect h1]
  have e1 := eventually_lt_of_lt continuous_const (continuous_nsq_add' 1) h2
  have e2 := eventually_lt_of_lt (continuous_nsq_sub' c₁) continuous_const h3
  have e3 := eventually_lt_of_lt (continuous_nsq_add' c₁) continuous_const h4
  have e4 := eventually_lt_of_lt continuous_const (continuous_nsq_sub a₂ 1)
    (by rw [hz, normSq_reflect_sub_one]; exact h2)
  have e5 := eventually_lt_of_lt (continuous_nsq_sub a₂ c₁) continuous_const
    (by rw [hz, normSq_reflect_sub_c₁]; exact h4)
  have e6 := eventually_lt_of_lt (continuous_nsq_add a₂ c₁) continuous_const
    (by rw [hz, normSq_reflect_add_c₁]; exact h3)
  filter_upwards [e1, e2, e3, e4, e5, e6] with y hy1 hy2 hy3 hy4 hy5 hy6
  by_cases hy : 2 ≤ normSq ((y : ℂ) - 1)
  · exact Or.inl ⟨hy2.le, hy3.le, hy, hy1.le⟩
  · refine Or.inr ⟨hy5.le, hy6.le, hy4.le, ?_⟩
    rw [a₂_smul, two_le_normSq_ell₂_add_one_iff]
    exact (not_le.mp hy).le

/-- Along the open side on the circle `|z + 1| = √2`: the tile and `a₂ · tile` cover a
neighbourhood. -/
theorem eventually_cover_side_neg_one {z : ℍ} (h1 : normSq ((z : ℂ) + 1) = 2)
    (h2 : 2 < normSq ((z : ℂ) - 1)) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₂ ^ 3 • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_large_of_tight_small_neg_one h1
  have hz : a₂ ^ 3 • z = reflect z := by rw [a₂_pow_smul, ell₂_cube_smul_eq_reflect h1]
  have e1 := eventually_lt_of_lt continuous_const (continuous_nsq_sub' 1) h2
  have e2 := eventually_lt_of_lt (continuous_nsq_sub' c₁) continuous_const h3
  have e3 := eventually_lt_of_lt (continuous_nsq_add' c₁) continuous_const h4
  have e4 := eventually_lt_of_lt continuous_const (continuous_nsq_add (a₂ ^ 3) 1)
    (by rw [hz, normSq_reflect_add_one]; exact h2)
  have e5 := eventually_lt_of_lt (continuous_nsq_sub (a₂ ^ 3) c₁) continuous_const
    (by rw [hz, normSq_reflect_sub_c₁]; exact h4)
  have e6 := eventually_lt_of_lt (continuous_nsq_add (a₂ ^ 3) c₁) continuous_const
    (by rw [hz, normSq_reflect_add_c₁]; exact h3)
  filter_upwards [e1, e2, e3, e4, e5, e6] with y hy1 hy2 hy3 hy4 hy5 hy6
  by_cases hy : 2 ≤ normSq ((y : ℂ) + 1)
  · exact Or.inl ⟨hy2.le, hy3.le, hy1.le, hy⟩
  · refine Or.inr ⟨hy5.le, hy6.le, ?_, hy4.le⟩
    rw [a₂_pow_smul, two_le_normSq_ell₂_cube_sub_one_iff]
    exact (not_le.mp hy).le

/-- Along the open side on the circle `|z + c₁| = 2c₁`: the tile and `a₁ · tile` cover a
neighbourhood. -/
theorem eventually_cover_side_large_neg {z : ℍ} (h1 : normSq ((z : ℂ) + c₁) = r₁ ^ 2)
    (h2 : normSq ((z : ℂ) - c₁) < r₁ ^ 2) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₁ ^ 2 • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_small_of_tight_large_neg h1
  have hz : a₁ ^ 2 • z = reflect z := by rw [a₁_pow_smul, ell₁_sq_smul_eq_reflect h1]
  have hre : 0 < (z : ℂ).re := by
    have := normSq_add_c₁_sub_normSq_sub_c₁ z
    have hc := c₁_pos
    nlinarith
  have e1 := eventually_lt_of_lt (continuous_nsq_sub' c₁) continuous_const h2
  have e2 := eventually_lt_of_lt continuous_const (continuous_nsq_sub' 1) h3
  have e3 := eventually_lt_of_lt continuous_const (continuous_nsq_add' 1) h4
  have e4 := eventually_lt_of_lt continuous_const (continuous_nsq_sub (a₁ ^ 2) 1)
    (by rw [hz, normSq_reflect_sub_one]; exact h4)
  have e5 := eventually_lt_of_lt continuous_const (continuous_nsq_add (a₁ ^ 2) 1)
    (by rw [hz, normSq_reflect_add_one]; exact h3)
  have e6 := eventually_lt_of_lt continuous_const
    (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) hre
  filter_upwards [e1, e2, e3, e4, e5, e6] with y hy1 hy2 hy3 hy4 hy5 hy6
  by_cases hy : normSq ((y : ℂ) + c₁) ≤ r₁ ^ 2
  · exact Or.inl ⟨hy1.le, hy, hy2.le, hy3.le⟩
  · refine Or.inr ⟨?_, ?_, hy4.le, hy5.le⟩
    · rw [a₁_pow_smul, normSq_ell₁_sq_sub_c₁_le_iff]; exact (not_le.mp hy).le
    · rw [a₁_pow_smul, normSq_ell₁_sq_add_c₁_le_iff]; exact hy6.le

/-- Along the open side on the circle `|z - c₁| = 2c₁`: the tile and `a₁⁻¹ · tile` cover a
neighbourhood. -/
theorem eventually_cover_side_large_pos {z : ℍ} (h1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2)
    (h2 : normSq ((z : ℂ) + c₁) < r₁ ^ 2) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₁ • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_small_of_tight_large_pos h1
  have hz : a₁ • z = reflect z := by rw [a₁_smul, ell₁_smul_eq_reflect h1]
  have hre : (z : ℂ).re < 0 := by
    have := normSq_add_c₁_sub_normSq_sub_c₁ z
    have hc := c₁_pos
    nlinarith
  have e1 := eventually_lt_of_lt (continuous_nsq_add' c₁) continuous_const h2
  have e2 := eventually_lt_of_lt continuous_const (continuous_nsq_sub' 1) h3
  have e3 := eventually_lt_of_lt continuous_const (continuous_nsq_add' 1) h4
  have e4 := eventually_lt_of_lt continuous_const (continuous_nsq_sub a₁ 1)
    (by rw [hz, normSq_reflect_sub_one]; exact h4)
  have e5 := eventually_lt_of_lt continuous_const (continuous_nsq_add a₁ 1)
    (by rw [hz, normSq_reflect_add_one]; exact h3)
  have e6 := eventually_lt_of_lt (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)
    continuous_const hre
  filter_upwards [e1, e2, e3, e4, e5, e6] with y hy1 hy2 hy3 hy4 hy5 hy6
  by_cases hy : normSq ((y : ℂ) - c₁) ≤ r₁ ^ 2
  · exact Or.inl ⟨hy, hy1.le, hy2.le, hy3.le⟩
  · refine Or.inr ⟨?_, ?_, hy4.le, hy5.le⟩
    · rw [a₁_smul, normSq_ell₁_sub_c₁_le_iff]; exact hy6.le
    · rw [a₁_smul, normSq_ell₁_add_c₁_le_iff]; exact (not_le.mp hy).le

/-- Around the vertex `i`: the four tiles `a₂^k · tile` cover a neighbourhood. -/
theorem eventually_cover_vertex_four {z : ℍ} (h1 : normSq ((z : ℂ) - 1) = 2)
    (h2 : normSq ((z : ℂ) + 1) = 2) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₂ • y ∈ closedTile ∨ a₂ ^ 2 • y ∈ closedTile ∨
      a₂ ^ 3 • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_large_of_tight_small_one h1
  have hre := re_eq_zero_of_tight_small h1 h2
  have hz1 : a₂ • z = z := a₂_smul_self hre h1
  have hz2 : a₂ ^ 2 • z = z := by rw [pow_two, mul_smul, hz1, hz1]
  have hz3 : a₂ ^ 3 • z = z := by rw [pow_succ, mul_smul, hz1, hz2]
  have e1 := eventually_lt_of_lt (continuous_nsq_sub' c₁) continuous_const h3
  have e2 := eventually_lt_of_lt (continuous_nsq_add' c₁) continuous_const h4
  have f1 := eventually_lt_of_lt (continuous_nsq_sub a₂ c₁) continuous_const (by rw [hz1]; exact h3)
  have f2 := eventually_lt_of_lt (continuous_nsq_add a₂ c₁) continuous_const (by rw [hz1]; exact h4)
  have g1 := eventually_lt_of_lt (continuous_nsq_sub (a₂ ^ 2) c₁) continuous_const
    (by rw [hz2]; exact h3)
  have g2 := eventually_lt_of_lt (continuous_nsq_add (a₂ ^ 2) c₁) continuous_const
    (by rw [hz2]; exact h4)
  have k1 := eventually_lt_of_lt (continuous_nsq_sub (a₂ ^ 3) c₁) continuous_const
    (by rw [hz3]; exact h3)
  have k2 := eventually_lt_of_lt (continuous_nsq_add (a₂ ^ 3) c₁) continuous_const
    (by rw [hz3]; exact h4)
  filter_upwards [e1, e2, f1, f2, g1, g2, k1, k2] with y he1 he2 hf1 hf2 hg1 hg2 hk1 hk2
  by_cases hy1 : 2 ≤ normSq ((y : ℂ) - 1) <;> by_cases hy2 : 2 ≤ normSq ((y : ℂ) + 1)
  · exact Or.inl ⟨he1.le, he2.le, hy1, hy2⟩
  · -- inside the small disc at `-1`: `a₂⁻¹ y = a₂³ y` is in the tile
    refine Or.inr (Or.inr (Or.inr ⟨hk1.le, hk2.le, ?_, ?_⟩))
    · rw [a₂_pow_smul, two_le_normSq_ell₂_cube_sub_one_iff]; exact (not_le.mp hy2).le
    · rw [a₂_pow_smul, two_le_normSq_ell₂_cube_add_one_iff]; exact hy1
  · -- inside the small disc at `1`: `a₂ y` is in the tile
    refine Or.inr (Or.inl ⟨hf1.le, hf2.le, ?_, ?_⟩)
    · rw [a₂_smul, two_le_normSq_ell₂_sub_one_iff]; exact hy2
    · rw [a₂_smul, two_le_normSq_ell₂_add_one_iff]; exact (not_le.mp hy1).le
  · -- inside both: `a₂² y = -1/y` is in the tile
    refine Or.inr (Or.inr (Or.inl ⟨hg1.le, hg2.le, ?_, ?_⟩))
    · rw [a₂_pow_smul, two_le_normSq_ell₂_sq_sub_one_iff]; exact (not_le.mp hy1).le
    · rw [a₂_pow_smul, two_le_normSq_ell₂_sq_add_one_iff]; exact (not_le.mp hy2).le

/-- Around the vertex `t₁ i`: the three tiles `a₁^k · tile` cover a neighbourhood. -/
theorem eventually_cover_vertex_three {z : ℍ} (h1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2)
    (h2 : normSq ((z : ℂ) + c₁) = r₁ ^ 2) :
    ∀ᶠ y in 𝓝 z, y ∈ closedTile ∨ a₁ • y ∈ closedTile ∨ a₁ ^ 2 • y ∈ closedTile := by
  obtain ⟨h3, h4⟩ := strict_small_of_tight_large_pos h1
  have hre := re_eq_zero_of_tight_large h1 h2
  have hz1 : a₁ • z = z := a₁_smul_self hre h1
  have hz2 : a₁ ^ 2 • z = z := by rw [pow_two, mul_smul, hz1, hz1]
  have e1 := eventually_lt_of_lt continuous_const (continuous_nsq_sub' 1) h3
  have e2 := eventually_lt_of_lt continuous_const (continuous_nsq_add' 1) h4
  have f1 := eventually_lt_of_lt continuous_const (continuous_nsq_sub a₁ 1) (by rw [hz1]; exact h3)
  have f2 := eventually_lt_of_lt continuous_const (continuous_nsq_add a₁ 1) (by rw [hz1]; exact h4)
  have g1 := eventually_lt_of_lt continuous_const (continuous_nsq_sub (a₁ ^ 2) 1)
    (by rw [hz2]; exact h3)
  have g2 := eventually_lt_of_lt continuous_const (continuous_nsq_add (a₁ ^ 2) 1)
    (by rw [hz2]; exact h4)
  filter_upwards [e1, e2, f1, f2, g1, g2] with y he1 he2 hf1 hf2 hg1 hg2
  have hc := c₁_pos
  have key := normSq_add_c₁_sub_normSq_sub_c₁ y
  -- `a₁ y` is in the tile when `y` is outside the large disc at `c₁` and `re y ≤ 0`
  have hA : r₁ ^ 2 ≤ normSq ((y : ℂ) - c₁) → (y : ℂ).re ≤ 0 → a₁ • y ∈ closedTile := by
    intro hy hre'
    refine ⟨?_, ?_, hf1.le, hf2.le⟩
    · rw [a₁_smul, normSq_ell₁_sub_c₁_le_iff]; exact hre'
    · rw [a₁_smul, normSq_ell₁_add_c₁_le_iff]; exact hy
  -- `a₁² y` is in the tile when `y` is outside the large disc at `-c₁` and `re y ≥ 0`
  have hB : r₁ ^ 2 ≤ normSq ((y : ℂ) + c₁) → 0 ≤ (y : ℂ).re → a₁ ^ 2 • y ∈ closedTile := by
    intro hy hre'
    refine ⟨?_, ?_, hg1.le, hg2.le⟩
    · rw [a₁_pow_smul, normSq_ell₁_sq_sub_c₁_le_iff]; exact hy
    · rw [a₁_pow_smul, normSq_ell₁_sq_add_c₁_le_iff]; exact hre'
  by_cases hy2 : normSq ((y : ℂ) + c₁) ≤ r₁ ^ 2
  · by_cases hy1 : normSq ((y : ℂ) - c₁) ≤ r₁ ^ 2
    · exact Or.inl ⟨hy1, hy2, he1.le, he2.le⟩
    · refine Or.inr (Or.inl (hA (not_le.mp hy1).le ?_))
      nlinarith
  · rcases le_or_gt 0 (y : ℂ).re with hre' | hre'
    · exact Or.inr (Or.inr (hB (not_le.mp hy2).le hre'))
    · refine Or.inr (Or.inl (hA ?_ hre'.le))
      nlinarith

/-! ## A translate through a point of the quadrilateral is one of the local tiles -/

/-- If the translates `s · tile`, `s` ranging over elements with the property `P`, cover a
neighbourhood of `z ∈ tile`, then every `g` with `g z ∈ tile` has `P g⁻¹`.  (An open set meeting
the closure of the interior of a tile meets that interior, and the interiors of distinct
translates are disjoint.) -/
theorem inv_mem_of_smul_mem_closedTile {z : ℍ} {P : Γ → Prop}
    (hP : ∀ᶠ y in 𝓝 z, ∃ s, P s ∧ s⁻¹ • y ∈ closedTile) {g : Γ} (hg : g • z ∈ closedTile) :
    P g⁻¹ := by
  -- `z ∈ closure (g⁻¹ • pingRegion)`
  have hz : z ∈ closure (g⁻¹ • pingRegion) := by
    have h1 : g • z ∈ closure pingRegion := closedTile_subset_closure_pingRegion hg
    have : z = g⁻¹ • g • z := by rw [smul_smul, inv_mul_cancel, one_smul]
    rw [this, closure_smul]
    exact Set.smul_mem_smul_set h1
  rw [mem_closure_iff_nhds] at hz
  obtain ⟨y, hyP, hyU⟩ := hz _ hP
  obtain ⟨s, hs, hsy⟩ := hyP
  obtain ⟨u, hu, rfl⟩ := hyU
  -- `s⁻¹ g⁻¹ u ∈ closure pingRegion` and `s⁻¹ g⁻¹ • pingRegion` is an open neighbourhood of it
  have h1 : s⁻¹ • g⁻¹ • u ∈ closure pingRegion := closedTile_subset_closure_pingRegion hsy
  have h2 : (s⁻¹ * g⁻¹) • pingRegion ∈ 𝓝 (s⁻¹ • g⁻¹ • u) := by
    apply (isOpen_pingRegion.smul (s⁻¹ * g⁻¹)).mem_nhds
    rw [mul_smul]
    exact Set.smul_mem_smul_set (Set.smul_mem_smul_set hu)
  rw [mem_closure_iff_nhds] at h1
  obtain ⟨v, hv1, hv2⟩ := h1 _ h2
  have hne : (s⁻¹ * g⁻¹) = 1 := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_smul_pingRegion _ hne) hv1 hv2
  have : g⁻¹ = s := by
    rw [inv_mul_eq_one] at hne
    exact hne.symm
  rw [this]; exact hs

/-- **The boundary identifications of the quadrilateral**: if `z` and `g z` both lie in the
closed quadrilateral, then `g = 1`, or `z` is a boundary point and `g z = σ z` is its mirror
image. -/
theorem smul_eq_reflect_of_mem_closedTile {z : ℍ} (hz : z ∈ closedTile) {g : Γ}
    (hg : g • z ∈ closedTile) : g = 1 ∨ (z ∉ pingRegion ∧ g • z = reflect z) := by
  by_cases hU : z ∈ pingRegion
  · left
    have := inv_mem_of_smul_mem_closedTile (P := fun s => s = 1)
      (z := z) (by
        filter_upwards [isOpen_pingRegion.mem_nhds hU] with y hy
        exact ⟨1, rfl, by rw [inv_one, one_smul]; exact pingRegion_subset_closedTile hy⟩) hg
    simpa using this
  suffices key : g = 1 ∨ g • z = reflect z from key.imp_right fun h => ⟨hU, h⟩
  obtain ⟨h1, h2, h3, h4⟩ := hz
  by_cases t3 : normSq ((z : ℂ) - 1) = 2
  · by_cases t4 : normSq ((z : ℂ) + 1) = 2
    · -- the vertex `i`
      have hre := re_eq_zero_of_tight_small t3 t4
      have hz1 : a₂ • z = z := a₂_smul_self hre t3
      have hz2 : a₂ ^ 2 • z = z := by rw [pow_two, mul_smul, hz1, hz1]
      have hz3 : a₂ ^ 3 • z = z := by rw [pow_succ, mul_smul, hz1, hz2]
      have := inv_mem_of_smul_mem_closedTile
        (P := fun s => s = 1 ∨ s = a₂⁻¹ ∨ s = (a₂ ^ 2)⁻¹ ∨ s = (a₂ ^ 3)⁻¹) (z := z) (by
          filter_upwards [eventually_cover_vertex_four t3 t4] with y hy
          rcases hy with hy | hy | hy | hy
          · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
          · exact ⟨a₂⁻¹, Or.inr (Or.inl rfl), by rw [inv_inv]; exact hy⟩
          · exact ⟨(a₂ ^ 2)⁻¹, Or.inr (Or.inr (Or.inl rfl)), by rw [inv_inv]; exact hy⟩
          · exact ⟨(a₂ ^ 3)⁻¹, Or.inr (Or.inr (Or.inr rfl)), by rw [inv_inv]; exact hy⟩) hg
      right
      rw [(reflect_eq_self_iff z).mpr hre]
      rcases this with h | h | h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
      · rw [inv_one, one_smul]
      · rw [inv_inv, hz1]
      · rw [inv_inv, hz2]
      · rw [inv_inv, hz3]
    · -- the open side on the circle `|z - 1| = √2`
      have t4' : 2 < normSq ((z : ℂ) + 1) := lt_of_le_of_ne h4 (Ne.symm t4)
      have := inv_mem_of_smul_mem_closedTile (P := fun s => s = 1 ∨ s = a₂⁻¹) (z := z) (by
        filter_upwards [eventually_cover_side_one t3 t4'] with y hy
        rcases hy with hy | hy
        · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
        · exact ⟨a₂⁻¹, Or.inr rfl, by rw [inv_inv]; exact hy⟩) hg
      rcases this with h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
      · left; rw [inv_one]
      · right; rw [inv_inv, a₂_smul, ell₂_smul_eq_reflect t3]
  · have t3' : 2 < normSq ((z : ℂ) - 1) := lt_of_le_of_ne h3 (Ne.symm t3)
    by_cases t4 : normSq ((z : ℂ) + 1) = 2
    · -- the open side on the circle `|z + 1| = √2`
      have := inv_mem_of_smul_mem_closedTile (P := fun s => s = 1 ∨ s = a₂) (z := z) (by
        filter_upwards [eventually_cover_side_neg_one t4 t3'] with y hy
        rcases hy with hy | hy
        · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
        · exact ⟨a₂, Or.inr rfl, by rw [a₂_inv_eq]; exact hy⟩) hg
      rcases this with h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
      · left; rw [inv_one]
      · right; rw [a₂_inv_eq, a₂_pow_smul, ell₂_cube_smul_eq_reflect t4]
    · have t4' : 2 < normSq ((z : ℂ) + 1) := lt_of_le_of_ne h4 (Ne.symm t4)
      by_cases t2 : normSq ((z : ℂ) + c₁) = r₁ ^ 2
      · by_cases t1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2
        · -- the vertex `t₁ i`
          have hre := re_eq_zero_of_tight_large t1 t2
          have hz1 : a₁ • z = z := a₁_smul_self hre t1
          have hz2 : a₁ ^ 2 • z = z := by rw [pow_two, mul_smul, hz1, hz1]
          have := inv_mem_of_smul_mem_closedTile
            (P := fun s => s = 1 ∨ s = a₁⁻¹ ∨ s = (a₁ ^ 2)⁻¹) (z := z) (by
              filter_upwards [eventually_cover_vertex_three t1 t2] with y hy
              rcases hy with hy | hy | hy
              · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
              · exact ⟨a₁⁻¹, Or.inr (Or.inl rfl), by rw [inv_inv]; exact hy⟩
              · exact ⟨(a₁ ^ 2)⁻¹, Or.inr (Or.inr rfl), by rw [inv_inv]; exact hy⟩) hg
          right
          rw [(reflect_eq_self_iff z).mpr hre]
          rcases this with h | h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
          · rw [inv_one, one_smul]
          · rw [inv_inv, hz1]
          · rw [inv_inv, hz2]
        · -- the open side on the circle `|z + c₁| = 2c₁`
          have t1' : normSq ((z : ℂ) - c₁) < r₁ ^ 2 := lt_of_le_of_ne h1 t1
          have := inv_mem_of_smul_mem_closedTile (P := fun s => s = 1 ∨ s = a₁) (z := z) (by
            filter_upwards [eventually_cover_side_large_neg t2 t1'] with y hy
            rcases hy with hy | hy
            · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
            · exact ⟨a₁, Or.inr rfl, by rw [a₁_inv_eq]; exact hy⟩) hg
          rcases this with h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
          · left; rw [inv_one]
          · right; rw [a₁_inv_eq, a₁_pow_smul, ell₁_sq_smul_eq_reflect t2]
      · have t2' : normSq ((z : ℂ) + c₁) < r₁ ^ 2 := lt_of_le_of_ne h2 t2
        have t1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2 := by
          by_contra t1
          exact hU ⟨lt_of_le_of_ne h1 t1, t2', t3', t4'⟩
        -- the open side on the circle `|z - c₁| = 2c₁`
        have := inv_mem_of_smul_mem_closedTile (P := fun s => s = 1 ∨ s = a₁⁻¹) (z := z) (by
          filter_upwards [eventually_cover_side_large_pos t1 t2'] with y hy
          rcases hy with hy | hy
          · exact ⟨1, Or.inl rfl, by rw [inv_one, one_smul]; exact hy⟩
          · exact ⟨a₁⁻¹, Or.inr rfl, by rw [inv_inv]; exact hy⟩) hg
        rcases this with h | h <;> rw [inv_eq_iff_eq_inv] at h <;> rw [h]
        · left; rw [inv_one]
        · right; rw [inv_inv, a₁_smul, ell₁_smul_eq_reflect t1]

end Center.Native
