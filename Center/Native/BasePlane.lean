/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Center.Native.TileBoundary

/-!
# The explicit chart of the half-quadrilateral

The half-quadrilateral `Q₊ = closedTile ∩ {re ≥ 0}` (vertices `i`, `t₁ i`, the ideal vertex `c₁`;
sides on the imaginary axis, on `|z - 1| = √2` and on `|z + c₁| = 2c₁`) is mapped bijectively
onto the closed upper half-plane, with the ideal vertex going to infinity, by an explicit
composite:

* the horocyclic coordinate `w = -1/(z - c₁)` (`cuspCoord`): the two sides through `c₁` become the
  vertical lines `re w = stripLeft = 1/(4c₁)` and `re w = stripRight = √2/4`, and the axis becomes
  the arc `im w = arc (re w)`, `arc u = √(u/c₁ - u²)`, of the circle through `0` and `1/c₁`;
* straightening the arc, `w ↦ (re w, im w - arc (re w))` (`strip`), carries `Q₊` onto the closed
  half-strip `[stripLeft, stripRight] × [0, ∞)`;
* rescaling to `[0, π] × [0, ∞)` (`stripAngle`) and applying `ξ ↦ -cos ξ` (`chart`), which maps
  the closed half-strip bijectively onto the closed upper half-plane, its boundary (the two
  vertical edges and the bottom edge) onto the real line.

`plane z = chart z` for `re z ≥ 0` and `plane z = conj (chart (σ z))` for `re z ≤ 0` is then a
continuous map `ℍ → ℂ` (`continuous_plane`) which maps the quadrilateral onto `ℂ`
(`exists_plane_eq`), is injective on it modulo the boundary reflection
(`eq_or_reflect_of_plane_eq`), agrees at a boundary point with its mirror image
(`plane_reflect`), and grows without bound at the ideal vertices (`norm_plane_large`).
`Center/Native/BaseSphere.lean` descends it to the homeomorphism `ℍ/Γ ≃ₜ ℂ`.

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set Filter
open scoped MatrixGroups Pointwise Real

noncomputable section

namespace Center.Native

/-! ## The horocyclic coordinate in real terms -/

theorem normSq_sub_c₁_pos (z : ℍ) : 0 < normSq ((z : ℂ) - c₁) :=
  normSq_pos.mpr (sub_ne_zero.mpr (normSq_ell₁_add_c₁_le_iff.coe_ne_c₁ z))

theorem re_cuspCoord (z : ℍ) :
    ((cuspCoord z : ℍ) : ℂ).re = (c₁ - (z : ℂ).re) / normSq ((z : ℂ) - c₁) := by
  rw [coe_cuspCoord, neg_div, Complex.neg_re, one_div, Complex.inv_re]
  simp only [Complex.sub_re, Complex.ofReal_re]
  ring

theorem im_cuspCoord' (z : ℍ) :
    ((cuspCoord z : ℍ) : ℂ).im = (z : ℂ).im / normSq ((z : ℂ) - c₁) := by
  rw [UpperHalfPlane.coe_im, im_cuspCoord, UpperHalfPlane.coe_im]

theorem normSq_cuspCoord (z : ℍ) :
    normSq ((cuspCoord z : ℍ) : ℂ) = 1 / normSq ((z : ℂ) - c₁) := by
  rw [coe_cuspCoord, normSq_div, normSq_neg, normSq_one]

theorem im_cuspCoord_pos (z : ℍ) : 0 < ((cuspCoord z : ℍ) : ℂ).im := (cuspCoord z).im_pos

/-- The left edge of the cusp strip, the image of the side on `|z + c₁| = 2c₁`. -/
def stripLeft : ℝ := 1 / (4 * c₁)

/-- The right edge of the cusp strip, the image of the side on `|z - 1| = √2`. -/
def stripRight : ℝ := √2 / 4

theorem stripLeft_pos : 0 < stripLeft := by rw [stripLeft]; have := c₁_pos; positivity

theorem stripLeft_lt_stripRight : stripLeft < stripRight := by
  rw [stripLeft, stripRight, c₁]
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem stripRight_lt_inv_c₁ : stripRight < 1 / c₁ := by
  rw [stripRight, c₁]
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

theorem stripRight_sub_stripLeft_pos : 0 < stripRight - stripLeft :=
  sub_pos.mpr stripLeft_lt_stripRight

theorem stripRight_sub_stripLeft_le_one : stripRight - stripLeft ≤ 1 := by
  have := stripLeft_pos
  rw [stripRight]
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  linarith

/-- `√2 (|z - c₁|²) - 4 (c₁ - re z) = √2 (|z - 1|² - 2)`: the side on `|z - 1| = √2` is the line
`re w = stripRight`. -/
theorem key_right (z : ℍ) :
    √2 * normSq ((z : ℂ) - c₁) - 4 * (c₁ - (z : ℂ).re) = √2 * (normSq ((z : ℂ) - 1) - 2) := by
  rw [normSq_sub_one', normSq_sub_ofReal']
  obtain ⟨hs, _, _⟩ := sqrt2_facts
  have hc : c₁ = 1 + √2 := rfl
  rw [hc]; ring_nf; rw [show √2 ^ 2 = 2 by rw [sq, hs], show √2 ^ 3 = 2 * √2 by
    rw [pow_succ, sq, hs]]; ring

/-- `4 c₁ (c₁ - re z) - |z - c₁|² = r₁² - |z + c₁|²`: the side on `|z + c₁| = 2c₁` is the line
`re w = stripLeft`. -/
theorem key_left (z : ℍ) :
    4 * c₁ * (c₁ - (z : ℂ).re) - normSq ((z : ℂ) - c₁) = r₁ ^ 2 - normSq ((z : ℂ) + c₁) := by
  rw [normSq_add_ofReal', normSq_sub_ofReal', r₁_eq]; ring

theorem two_le_normSq_sub_one_iff_re_cuspCoord_le (z : ℍ) :
    2 ≤ normSq ((z : ℂ) - 1) ↔ ((cuspCoord z : ℍ) : ℂ).re ≤ stripRight := by
  rw [re_cuspCoord, stripRight, div_le_div_iff₀ (normSq_sub_c₁_pos z) (by norm_num)]
  have key := key_right z
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem normSq_sub_one_eq_two_iff_re_cuspCoord_eq (z : ℍ) :
    normSq ((z : ℂ) - 1) = 2 ↔ ((cuspCoord z : ℍ) : ℂ).re = stripRight := by
  rw [re_cuspCoord, stripRight, div_eq_div_iff (normSq_sub_c₁_pos z).ne' (by norm_num)]
  have key := key_right z
  obtain ⟨hs, h1, h2⟩ := sqrt2_facts
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem normSq_add_c₁_le_iff_stripLeft_le_re_cuspCoord (z : ℍ) :
    normSq ((z : ℂ) + c₁) ≤ r₁ ^ 2 ↔ stripLeft ≤ ((cuspCoord z : ℍ) : ℂ).re := by
  rw [re_cuspCoord, stripLeft, div_le_div_iff₀ (by have := c₁_pos; positivity)
    (normSq_sub_c₁_pos z)]
  have key := key_left z
  have hc := c₁_pos
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem normSq_add_c₁_eq_iff_re_cuspCoord_eq (z : ℍ) :
    normSq ((z : ℂ) + c₁) = r₁ ^ 2 ↔ ((cuspCoord z : ℍ) : ℂ).re = stripLeft := by
  rw [re_cuspCoord, stripLeft, div_eq_div_iff (normSq_sub_c₁_pos z).ne'
    (by have := c₁_pos; positivity)]
  have key := key_left z
  have hc := c₁_pos
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- The arc of the imaginary axis in the horocyclic coordinate: the upper half of the circle
through `0` and `1/c₁`. -/
def arc (u : ℝ) : ℝ := √(u / c₁ - u ^ 2)

theorem continuous_arc : Continuous arc := by
  unfold arc; fun_prop

theorem arc_nonneg (u : ℝ) : 0 ≤ arc u := Real.sqrt_nonneg _

theorem arc_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / c₁) : 0 < arc u := by
  rw [arc, Real.sqrt_pos]
  have hc := c₁_pos
  rw [lt_div_iff₀ hc] at h1
  have : u / c₁ - u ^ 2 = u * (1 - u * c₁) / c₁ := by field_simp
  rw [this]
  exact div_pos (mul_pos h0 (by linarith)) hc

theorem arc_le (u : ℝ) : arc u ≤ 1 / (2 * c₁) := by
  have hc := c₁_pos
  rw [arc, Real.sqrt_le_left (by positivity)]
  have : u / c₁ - u ^ 2 = (1 / (2 * c₁)) ^ 2 - (u - 1 / (2 * c₁)) ^ 2 := by field_simp; ring
  rw [this]; nlinarith [sq_nonneg (u - 1 / (2 * c₁))]

theorem re_cuspCoord_div_c₁_sub (z : ℍ) :
    ((cuspCoord z : ℍ) : ℂ).re / c₁ -
      (((cuspCoord z : ℍ) : ℂ).re ^ 2 + ((cuspCoord z : ℍ) : ℂ).im ^ 2) =
      -(z : ℂ).re / (c₁ * normSq ((z : ℂ) - c₁)) := by
  have e : ((cuspCoord z : ℍ) : ℂ).re ^ 2 + ((cuspCoord z : ℍ) : ℂ).im ^ 2 =
      1 / normSq ((z : ℂ) - c₁) := by
    rw [← normSq_cuspCoord, normSq_apply]; ring
  rw [e, re_cuspCoord]
  have hN := (normSq_sub_c₁_pos z).ne'
  have hc := c₁_pos.ne'
  field_simp
  ring

/-- The right half-plane is the region above the arc: `re z ≥ 0 ⟺ arc (re w) ≤ im w`. -/
theorem re_nonneg_iff_arc_le (z : ℍ) :
    0 ≤ (z : ℂ).re ↔ arc ((cuspCoord z : ℍ) : ℂ).re ≤ ((cuspCoord z : ℍ) : ℂ).im := by
  have hv := im_cuspCoord_pos z
  rw [arc, Real.sqrt_le_left hv.le]
  have key := re_cuspCoord_div_c₁_sub z
  have hpos : 0 < c₁ * normSq ((z : ℂ) - c₁) := mul_pos c₁_pos (normSq_sub_c₁_pos z)
  constructor
  · intro h
    have : -(z : ℂ).re / (c₁ * normSq ((z : ℂ) - c₁)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    linarith
  · intro h
    have : -(z : ℂ).re / (c₁ * normSq ((z : ℂ) - c₁)) ≤ 0 := by linarith
    rw [div_nonpos_iff] at this
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

/-- The imaginary axis is the arc: `re z = 0 ⟺ arc (re w) = im w`. -/
theorem re_eq_zero_iff_arc_eq (z : ℍ) :
    (z : ℂ).re = 0 ↔ arc ((cuspCoord z : ℍ) : ℂ).re = ((cuspCoord z : ℍ) : ℂ).im := by
  have hv := im_cuspCoord_pos z
  have key := re_cuspCoord_div_c₁_sub z
  have hpos : 0 < c₁ * normSq ((z : ℂ) - c₁) := mul_pos c₁_pos (normSq_sub_c₁_pos z)
  constructor
  · intro h
    rw [h, neg_zero, zero_div, sub_eq_zero] at key
    rw [arc, Real.sqrt_eq_iff_eq_sq (by nlinarith) hv.le]
    linarith
  · intro h
    have hpos' : 0 < ((cuspCoord z : ℍ) : ℂ).re / c₁ - ((cuspCoord z : ℍ) : ℂ).re ^ 2 := by
      rw [← Real.sqrt_pos, ← arc, h]; exact hv
    have h2 : ((cuspCoord z : ℍ) : ℂ).re / c₁ - ((cuspCoord z : ℍ) : ℂ).re ^ 2 =
        ((cuspCoord z : ℍ) : ℂ).im ^ 2 := by
      rw [← h, arc, Real.sq_sqrt hpos'.le]
    have : -(z : ℂ).re / (c₁ * normSq ((z : ℂ) - c₁)) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h3 | h3
    · linarith
    · exact absurd h3 hpos.ne'

/-! ## The straightened coordinate and the chart -/

/-- The straightened horocyclic coordinate `w ↦ (re w, im w - arc (re w))`. -/
def strip (z : ℍ) : ℂ :=
  (((cuspCoord z : ℍ) : ℂ).re : ℂ) +
    ((((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re : ℝ) : ℂ) * Complex.I

@[simp] theorem strip_re (z : ℍ) : (strip z).re = ((cuspCoord z : ℍ) : ℂ).re := by simp [strip]

@[simp] theorem strip_im (z : ℍ) :
    (strip z).im = ((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re := by simp [strip]

theorem continuous_strip : Continuous strip := by
  have hc : Continuous fun z : ℍ => ((cuspCoord z : ℍ) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp cuspCoord.continuous
  have h1 : Continuous fun z : ℍ => ((cuspCoord z : ℍ) : ℂ).re := Complex.continuous_re.comp hc
  have h2 : Continuous fun z : ℍ => ((cuspCoord z : ℍ) : ℂ).im := Complex.continuous_im.comp hc
  unfold strip
  exact (Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp (h2.sub (continuous_arc.comp h1))).mul continuous_const)

theorem strip_injective : Function.Injective strip := by
  intro z w h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [strip_re, strip_im] at h1 h2
  rw [h1] at h2
  apply cuspCoord.injective
  apply UpperHalfPlane.ext
  apply Complex.ext h1
  linarith

/-- The scale factor from the strip width to `π`. -/
def stripScale : ℝ := π / (stripRight - stripLeft)

theorem stripScale_pos : 0 < stripScale :=
  div_pos Real.pi_pos stripRight_sub_stripLeft_pos

theorem one_le_stripScale : 1 ≤ stripScale := by
  rw [stripScale, le_div_iff₀ stripRight_sub_stripLeft_pos, one_mul]
  linarith [stripRight_sub_stripLeft_le_one, Real.two_le_pi]

theorem stripScale_mul_width : stripScale * (stripRight - stripLeft) = π := by
  rw [stripScale, div_mul_cancel₀ _ stripRight_sub_stripLeft_pos.ne']

/-- The strip coordinate rescaled to the half-strip `[0, π] × [0, ∞)`. -/
def stripAngle (z : ℍ) : ℂ := (stripScale : ℂ) * (strip z - stripLeft)

@[simp] theorem stripAngle_re (z : ℍ) :
    (stripAngle z).re = stripScale * (((cuspCoord z : ℍ) : ℂ).re - stripLeft) := by
  simp [stripAngle]

@[simp] theorem stripAngle_im (z : ℍ) :
    (stripAngle z).im =
      stripScale * (((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re) := by
  simp [stripAngle]

theorem continuous_stripAngle : Continuous stripAngle :=
  continuous_const.mul (continuous_strip.sub continuous_const)

theorem stripAngle_injective : Function.Injective stripAngle := by
  intro z w h
  apply strip_injective
  have hs : (stripScale : ℂ) ≠ 0 := by exact_mod_cast stripScale_pos.ne'
  have := mul_left_cancel₀ hs h
  exact sub_left_injective this

/-- The chart `-cos` of the rescaled strip coordinate. -/
def chart (z : ℍ) : ℂ := -Complex.cos (stripAngle z)

theorem continuous_chart : Continuous chart :=
  (Complex.continuous_cos.comp continuous_stripAngle).neg

/-! ## The half-quadrilateral in the strip coordinate -/

/-- The half-quadrilateral `Q₊`: the closed tile in the closed right half-plane. -/
def halfTile : Set ℍ := {z | z ∈ closedTile ∧ 0 ≤ (z : ℂ).re}

theorem halfTile_subset_closedTile : halfTile ⊆ closedTile := fun _ h => h.1

/-- Membership in `Q₊` is three conditions: outside the small disc at `1`, inside the large disc
at `-c₁`, `re ≥ 0`. -/
theorem mem_halfTile_iff (z : ℍ) :
    z ∈ halfTile ↔
      2 ≤ normSq ((z : ℂ) - 1) ∧ normSq ((z : ℂ) + c₁) ≤ r₁ ^ 2 ∧ 0 ≤ (z : ℂ).re := by
  constructor
  · rintro ⟨⟨_, h2, h3, _⟩, hre⟩; exact ⟨h3, h2, hre⟩
  · rintro ⟨h3, h2, hre⟩
    have e1 := normSq_add_c₁_sub_normSq_sub_c₁ z
    have e2 := normSq_add_one_sub_normSq_sub_one z
    have hc := c₁_pos
    refine ⟨⟨by nlinarith, h2, h3, by linarith⟩, hre⟩

/-- In the rescaled coordinate, `Q₊` is the closed half-strip `[0, π] × [0, ∞)`. -/
theorem mem_halfTile_iff_stripAngle (z : ℍ) :
    z ∈ halfTile ↔
      0 ≤ (stripAngle z).re ∧ (stripAngle z).re ≤ π ∧ 0 ≤ (stripAngle z).im := by
  rw [mem_halfTile_iff, two_le_normSq_sub_one_iff_re_cuspCoord_le,
    normSq_add_c₁_le_iff_stripLeft_le_re_cuspCoord, re_nonneg_iff_arc_le, stripAngle_re,
    stripAngle_im]
  have hs := stripScale_pos
  have hπ := stripScale_mul_width
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by nlinarith, ?_, by nlinarith⟩
    rw [← hπ]; exact mul_le_mul_of_nonneg_left (by linarith) hs.le
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hπ] at h2; have := le_of_mul_le_mul_left h2 hs; linarith
    · by_contra h; rw [not_le] at h; nlinarith
    · by_contra h; rw [not_le] at h; nlinarith

/-- The three sides of `Q₊` in the rescaled coordinate: the axis is `im ξ = 0`, the side on
`|z - 1| = √2` is `re ξ = π`, the side on `|z + c₁| = 2c₁` is `re ξ = 0`. -/
theorem stripAngle_im_eq_zero_iff (z : ℍ) : (stripAngle z).im = 0 ↔ (z : ℂ).re = 0 := by
  rw [stripAngle_im, re_eq_zero_iff_arc_eq, mul_eq_zero, sub_eq_zero, eq_comm]
  have := stripScale_pos.ne'
  tauto

theorem stripAngle_re_eq_pi_iff (z : ℍ) : (stripAngle z).re = π ↔ normSq ((z : ℂ) - 1) = 2 := by
  rw [stripAngle_re, normSq_sub_one_eq_two_iff_re_cuspCoord_eq, ← stripScale_mul_width]
  have := stripScale_pos.ne'
  constructor
  · intro h; have := mul_left_cancel₀ this h; linarith
  · intro h; rw [h]

theorem stripAngle_re_eq_zero_iff (z : ℍ) :
    (stripAngle z).re = 0 ↔ normSq ((z : ℂ) + c₁) = r₁ ^ 2 := by
  rw [stripAngle_re, normSq_add_c₁_eq_iff_re_cuspCoord_eq, mul_eq_zero, sub_eq_zero]
  have := stripScale_pos.ne'
  tauto

/-- Every point of the closed half-strip is the rescaled coordinate of a point of `Q₊`. -/
theorem exists_stripAngle_eq (ξ : ℂ) (h0 : 0 ≤ ξ.re) (hπ : ξ.re ≤ π) (hi : 0 ≤ ξ.im) :
    ∃ z ∈ halfTile, stripAngle z = ξ := by
  have hs := stripScale_pos
  have hw := stripRight_sub_stripLeft_pos
  have hπ' := stripScale_mul_width
  -- the strip coordinate
  set u : ℝ := stripLeft + ξ.re / stripScale with hu
  set v : ℝ := ξ.im / stripScale + arc u with hv
  have hu1 : stripLeft ≤ u := by rw [hu]; have := div_nonneg h0 hs.le; linarith
  have hu2 : u ≤ stripRight := by
    rw [hu]
    have : ξ.re / stripScale ≤ stripRight - stripLeft := by
      rw [div_le_iff₀ hs, mul_comm, hπ']; exact hπ
    linarith
  have harc : 0 < arc u :=
    arc_pos (by linarith [stripLeft_pos]) (by linarith [stripRight_lt_inv_c₁])
  have hv0 : 0 < v := by rw [hv]; have := div_nonneg hi hs.le; linarith
  let W : ℍ := ⟨(u : ℂ) + (v : ℂ) * Complex.I, by simpa using hv0⟩
  have hW : ((W : ℍ) : ℂ) = (u : ℂ) + (v : ℂ) * Complex.I := rfl
  refine ⟨cuspCoord.symm W, ?_, ?_⟩
  · rw [mem_halfTile_iff_stripAngle, stripAngle_re, stripAngle_im, Homeomorph.apply_symm_apply, hW]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, zero_mul]
    have hv' : v - arc u = ξ.im / stripScale := by rw [hv]; ring
    refine ⟨by nlinarith, ?_, by rw [hv']; exact mul_nonneg hs.le (div_nonneg hi hs.le)⟩
    rw [← hπ']; exact mul_le_mul_of_nonneg_left (by linarith) hs.le
  · apply Complex.ext
    · rw [stripAngle_re, Homeomorph.apply_symm_apply, hW]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      rw [hu]; field_simp; ring
    · rw [stripAngle_im, Homeomorph.apply_symm_apply, hW]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_add]
      rw [hv]; field_simp; ring

/-! ## The cosine on the half-strip -/

theorem cos_re' (ξ : ℂ) : (Complex.cos ξ).re = Real.cos ξ.re * Real.cosh ξ.im := by
  conv_lhs => rw [← Complex.re_add_im ξ, Complex.cos_add_mul_I]
  simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]

theorem cos_im' (ξ : ℂ) : (Complex.cos ξ).im = -(Real.sin ξ.re * Real.sinh ξ.im) := by
  conv_lhs => rw [← Complex.re_add_im ξ, Complex.cos_add_mul_I]
  simp [Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]

theorem chart_re (z : ℍ) :
    (chart z).re = -(Real.cos (stripAngle z).re * Real.cosh (stripAngle z).im) := by
  rw [chart, Complex.neg_re, cos_re']

theorem chart_im (z : ℍ) :
    (chart z).im = Real.sin (stripAngle z).re * Real.sinh (stripAngle z).im := by
  rw [chart, Complex.neg_im, cos_im', neg_neg]

/-- On `Q₊` the chart takes values in the closed upper half-plane. -/
theorem chart_im_nonneg {z : ℍ} (hz : z ∈ halfTile) : 0 ≤ (chart z).im := by
  rw [mem_halfTile_iff_stripAngle] at hz
  rw [chart_im]
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2.1) (Real.sinh_nonneg_iff.mpr hz.2.2)

/-- On `Q₊` the chart is real exactly on the three sides. -/
theorem chart_im_eq_zero_iff {z : ℍ} (hz : z ∈ halfTile) :
    (chart z).im = 0 ↔
      ((z : ℂ).re = 0 ∨ normSq ((z : ℂ) - 1) = 2 ∨ normSq ((z : ℂ) + c₁) = r₁ ^ 2) := by
  rw [mem_halfTile_iff_stripAngle] at hz
  obtain ⟨h0, hπ, hi⟩ := hz
  rw [chart_im, mul_eq_zero, Real.sinh_eq_zero, stripAngle_im_eq_zero_iff,
    ← stripAngle_re_eq_pi_iff, ← stripAngle_re_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rcases eq_or_lt_of_le h0 with h0' | h0'
      · exact Or.inr (Or.inr h0'.symm)
      rcases eq_or_lt_of_le hπ with hπ' | hπ'
      · exact Or.inr (Or.inl hπ')
      exact absurd h (Real.sin_pos_of_pos_of_lt_pi h0' hπ').ne'
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr h
    · exact Or.inl (by rw [h, Real.sin_pi])
    · exact Or.inl (by rw [h, Real.sin_zero])

theorem chart_eq_conj_self_of_re_eq_zero {z : ℍ} (h : (z : ℂ).re = 0) :
    (starRingEnd ℂ) (chart z) = chart z := by
  rw [Complex.conj_eq_iff_im, chart_im, (stripAngle_im_eq_zero_iff z).mpr h, Real.sinh_zero,
    mul_zero]

/-- An integer `k` with `-1 < k < 1` (as reals) is zero. -/
theorem int_eq_zero_of_abs_lt_one {k : ℤ} (h1 : (-1 : ℝ) < k) (h2 : (k : ℝ) < 1) : k = 0 := by
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- `-cos` is injective on the closed half-strip `[0, π] × [0, ∞)`. -/
theorem neg_cos_injOn_halfStrip {ξ ξ' : ℂ} (h0 : 0 ≤ ξ.re) (hπ : ξ.re ≤ π) (hi : 0 ≤ ξ.im)
    (h0' : 0 ≤ ξ'.re) (hπ' : ξ'.re ≤ π) (hi' : 0 ≤ ξ'.im)
    (h : -Complex.cos ξ = -Complex.cos ξ') : ξ = ξ' := by
  rw [neg_inj, Complex.cos_eq_cos_iff] at h
  obtain ⟨k, hk | hk⟩ := h
  · have hre := congrArg Complex.re hk
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, zero_mul, add_zero] at hre
    have hpi := Real.pi_pos
    have hk0 : k = 0 := by
      apply int_eq_zero_of_abs_lt_one
      · by_contra hlt; rw [not_lt] at hlt; nlinarith
      · by_contra hlt; rw [not_lt] at hlt; nlinarith
    rw [hk, hk0]; simp
  · have hre := congrArg Complex.re hk
    have him := congrArg Complex.im hk
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, zero_sub, add_zero] at hre him
    have hpi := Real.pi_pos
    have hi0 : ξ.im = 0 := by linarith
    have hi0' : ξ'.im = 0 := by linarith
    -- `re ξ + re ξ' = 2kπ ∈ [0, 2π]`, so `k = 0` (both zero) or `k = 1` (both `π`)
    have hk1 : (k : ℝ) < 2 := by by_contra hlt; rw [not_lt] at hlt; nlinarith
    have hk2 : (-1 : ℝ) < k := by by_contra hlt; rw [not_lt] at hlt; nlinarith
    have hk1' : k < (2 : ℤ) := by exact_mod_cast hk1
    have hk2' : (-1 : ℤ) < k := by exact_mod_cast hk2
    have hk : k = 0 ∨ k = 1 := by omega
    apply Complex.ext
    · rcases hk with hk | hk
      · subst hk; simp at hre; linarith
      · subst hk; simp at hre; linarith
    · rw [hi0, hi0']

/-- The chart is injective on `Q₊`. -/
theorem chart_injOn : Set.InjOn chart halfTile := by
  intro z hz w hw h
  rw [mem_halfTile_iff_stripAngle] at hz hw
  apply stripAngle_injective
  exact neg_cos_injOn_halfStrip hz.1 hz.2.1 hz.2.2 hw.1 hw.2.1 hw.2.2 h

/-- Every point of the closed upper half-plane is `-cos ξ` for a `ξ` in the closed half-strip. -/
theorem exists_halfStrip_neg_cos_eq (η : ℂ) (hη : 0 ≤ η.im) :
    ∃ ξ : ℂ, 0 ≤ ξ.re ∧ ξ.re ≤ π ∧ 0 ≤ ξ.im ∧ -Complex.cos ξ = η := by
  obtain ⟨ξ₀, hξ₀⟩ := Complex.cos_surjective (-η)
  have hpi := Real.pi_pos
  -- reduce the real part modulo `2π` into `[-π, π)`
  set a₁ := toIcoMod Real.two_pi_pos (-π) ξ₀.re with ha₁
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-π) ξ₀.re
  rw [← ha₁] at hmem
  have hdiv := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) ξ₀.re
  rw [← ha₁, zsmul_eq_mul] at hdiv
  set n := toIcoDiv Real.two_pi_pos (-π) ξ₀.re
  let ξ₁ : ℂ := (a₁ : ℂ) + (ξ₀.im : ℂ) * Complex.I
  have hξ₁ : Complex.cos ξ₁ = Complex.cos ξ₀ := by
    have : ξ₀ = ξ₁ + (n : ℂ) * (2 * π) := by
      apply Complex.ext
      · simp [ξ₁]; linarith
      · simp [ξ₁]
    rw [this, Complex.cos_add_int_mul_two_pi]
  have hξ₁re : ξ₁.re = a₁ := by simp [ξ₁]
  have hξ₁im : ξ₁.im = ξ₀.im := by simp [ξ₁]
  -- make the real part nonnegative using `cos (-ξ) = cos ξ`
  obtain ⟨ξ₂, h2re0, h2reπ, h2cos⟩ : ∃ ξ₂ : ℂ, 0 ≤ ξ₂.re ∧ ξ₂.re ≤ π ∧
      Complex.cos ξ₂ = Complex.cos ξ₀ := by
    rcases le_or_gt 0 a₁ with ha | ha
    · exact ⟨ξ₁, by rw [hξ₁re]; exact ha, by rw [hξ₁re]; linarith [hmem.2], hξ₁⟩
    · refine ⟨-ξ₁, by simp [hξ₁re]; linarith, by simp [hξ₁re]; linarith [hmem.1], ?_⟩
      rw [Complex.cos_neg, hξ₁]
  -- make the imaginary part nonnegative: on the vertical edges `cos` is real
  rcases le_or_gt 0 ξ₂.im with hi | hi
  · exact ⟨ξ₂, h2re0, h2reπ, hi, by rw [h2cos, hξ₀, neg_neg]⟩
  · have hsin : Real.sin ξ₂.re = 0 := by
      have h1 := congrArg Complex.im h2cos
      rw [hξ₀, cos_im', Complex.neg_im] at h1
      have hsinh : Real.sinh ξ₂.im < 0 := by rwa [Real.sinh_neg_iff]
      have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi h2re0 h2reπ
      nlinarith
    refine ⟨(starRingEnd ℂ) ξ₂, by simp [h2re0], by simp [h2reπ], by simp; linarith, ?_⟩
    rw [Complex.cos_conj, h2cos, hξ₀]
    have : (starRingEnd ℂ) (-η) = -η := by
      rw [Complex.conj_eq_iff_im]
      have h1 := congrArg Complex.im h2cos
      rw [hξ₀, cos_im', hsin, zero_mul, neg_zero] at h1
      exact h1.symm
    rw [this, neg_neg]

/-- The chart maps `Q₊` onto the closed upper half-plane. -/
theorem exists_chart_eq (η : ℂ) (hη : 0 ≤ η.im) : ∃ z ∈ halfTile, chart z = η := by
  obtain ⟨ξ, h0, hπ, hi, hξ⟩ := exists_halfStrip_neg_cos_eq η hη
  obtain ⟨z, hz, hzξ⟩ := exists_stripAngle_eq ξ h0 hπ hi
  exact ⟨z, hz, by rw [chart, hzξ, hξ]⟩

/-- `|cos ξ|² ≥ sinh² (im ξ)`. -/
theorem sinh_sq_le_normSq_cos (ξ : ℂ) : Real.sinh ξ.im ^ 2 ≤ normSq (Complex.cos ξ) := by
  rw [normSq_apply, cos_re', cos_im']
  have h1 := Real.cosh_sq ξ.im
  have h2 := Real.sin_sq_add_cos_sq ξ.re
  nlinarith [sq_nonneg (Real.cos ξ.re), sq_nonneg (Real.sin ξ.re)]

/-- On `Q₊` the chart is at least as large as the height in the half-strip. -/
theorem stripAngle_im_le_norm_chart {z : ℍ} (hz : z ∈ halfTile) :
    (stripAngle z).im ≤ ‖chart z‖ := by
  have hi : 0 ≤ (stripAngle z).im := ((mem_halfTile_iff_stripAngle z).mp hz).2.2
  have h1 : (stripAngle z).im ≤ Real.sinh (stripAngle z).im := Real.self_le_sinh_iff.mpr hi
  have h2 : Real.sinh (stripAngle z).im ≤ ‖chart z‖ := by
    rw [chart, norm_neg, ← Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hi), Complex.norm_def]
    exact Real.sqrt_le_sqrt (sinh_sq_le_normSq_cos _)
  linarith

/-- Deep in the cusp of `Q₊` the height in the half-strip is large: for every `M` there is
`ε > 0` such that `im z < ε` forces `im (stripAngle z) > M`. -/
theorem stripAngle_im_large (M : ℝ) :
    ∃ ε > 0, ∀ z ∈ halfTile, (z : ℂ).im < ε → M < (stripAngle z).im := by
  set R : ℝ := max (1 / 2) (M + 1) with hR
  have hR1 : 1 / 2 ≤ R := le_max_left _ _
  have hR2 : M + 1 ≤ R := le_max_right _ _
  have hRpos : 0 < R := by linarith
  refine ⟨1 / (6 * R), by positivity, fun z hz hy => ?_⟩
  have hz' := hz
  rw [mem_halfTile_iff] at hz'
  obtain ⟨h3, h2, hre⟩ := hz'
  have hy0 : 0 < (z : ℂ).im := z.im_pos
  have hyR : (z : ℂ).im * (6 * R) < 1 := (lt_div_iff₀ (by positivity)).mp hy
  -- `im w = im z / |z - c₁|² > 2R`
  have hkey := horoball_key hR1 hy0 hyR hre
    (by rw [normSq_sub_one'] at h3; nlinarith)
    (by have hc : c₁ = 1 + √2 := rfl; rw [normSq_add_ofReal', r₁_eq, hc] at h2; nlinarith [h2])
  have hw : 2 * R < ((cuspCoord z : ℍ) : ℂ).im := by
    rw [im_cuspCoord', lt_div_iff₀ (normSq_sub_c₁_pos z), normSq_sub_ofReal']
    have : c₁ = 1 + √2 := rfl
    rw [this]; nlinarith
  -- `arc ≤ 1/(2c₁) < 1` and `stripScale ≥ 1`
  have harc : arc ((cuspCoord z : ℍ) : ℂ).re ≤ 1 := by
    have := arc_le ((cuspCoord z : ℍ) : ℂ).re
    have hc := c₁_pos
    have : 1 / (2 * c₁) ≤ 1 := by
      rw [div_le_one (by positivity)]; rw [c₁]; linarith [sqrt2_facts.2.1]
    linarith
  have hnn : 0 ≤ ((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re :=
    sub_nonneg.mpr ((re_nonneg_iff_arc_le z).mp hre)
  rw [stripAngle_im]
  have hs := one_le_stripScale
  calc M < ((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re := by linarith
    _ = 1 * (((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re) := (one_mul _).symm
    _ ≤ stripScale * (((cuspCoord z : ℍ) : ℂ).im - arc ((cuspCoord z : ℍ) : ℂ).re) :=
        mul_le_mul_of_nonneg_right hs hnn

/-! ## The plane map -/

/-- The plane map: the chart on the right half, its conjugate mirror image on the left half. -/
def plane (z : ℍ) : ℂ :=
  if 0 ≤ (z : ℂ).re then chart z else (starRingEnd ℂ) (chart (reflect z))

theorem plane_of_nonneg {z : ℍ} (h : 0 ≤ (z : ℂ).re) : plane z = chart z := if_pos h

theorem plane_of_neg {z : ℍ} (h : (z : ℂ).re < 0) :
    plane z = (starRingEnd ℂ) (chart (reflect z)) := if_neg (not_le.mpr h)

theorem continuous_plane : Continuous plane := by
  unfold plane
  apply continuous_if_le (f := fun _ : ℍ => (0 : ℝ)) (g := fun z : ℍ => (z : ℂ).re)
    continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)
    continuous_chart.continuousOn
    (Complex.continuous_conj.comp (continuous_chart.comp continuous_reflect)).continuousOn
  intro z hz
  have hz' : (z : ℂ).re = 0 := hz.symm
  show chart z = (starRingEnd ℂ) (chart (reflect z))
  rw [(reflect_eq_self_iff z).mpr hz', chart_eq_conj_self_of_re_eq_zero hz']

/-- The mirror image of a boundary point of the quadrilateral has the same plane coordinate. -/
theorem plane_reflect {z : ℍ} (hz : z ∈ closedTile) (hU : z ∉ pingRegion) :
    plane (reflect z) = plane z := by
  -- a boundary point of `Q₊` with `re > 0` lies on a side through `c₁`, so its chart is real
  have key : ∀ w : ℍ, w ∈ closedTile → w ∉ pingRegion → 0 < (w : ℂ).re →
      (starRingEnd ℂ) (chart w) = chart w := by
    intro w hw hwU hre
    rw [Complex.conj_eq_iff_im, chart_im_eq_zero_iff ⟨hw, hre.le⟩]
    obtain ⟨h1, h2, h3, h4⟩ := hw
    have e1 := normSq_add_c₁_sub_normSq_sub_c₁ w
    have e2 := normSq_add_one_sub_normSq_sub_one w
    have hc := c₁_pos
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨_, hc3, hc2⟩ := hcon
    apply hwU
    refine ⟨?_, lt_of_le_of_ne h2 hc2, lt_of_le_of_ne h3 (Ne.symm hc3), ?_⟩
    · nlinarith
    · nlinarith
  rcases lt_trichotomy (0 : ℝ) (z : ℂ).re with h | h | h
  · rw [plane_of_nonneg h.le, plane_of_neg (by rw [re_reflect]; linarith), reflect_reflect,
      key z hz hU h]
  · rw [(reflect_eq_self_iff z).mpr h.symm]
  · have hz' : reflect z ∈ closedTile := (reflect_mem_closedTile_iff z).mpr hz
    have hU' : reflect z ∉ pingRegion := fun h' => hU ((reflect_mem_pingRegion_iff z).mp h')
    have hre : 0 < ((reflect z : ℍ) : ℂ).re := by rw [re_reflect]; linarith
    rw [plane_of_nonneg hre.le, plane_of_neg h, key _ hz' hU' hre]

/-- The plane map carries the quadrilateral onto `ℂ`. -/
theorem exists_plane_eq (η : ℂ) : ∃ z ∈ closedTile, plane z = η := by
  rcases le_or_gt 0 η.im with hη | hη
  · obtain ⟨z, hz, hzη⟩ := exists_chart_eq η hη
    exact ⟨z, hz.1, by rw [plane_of_nonneg hz.2, hzη]⟩
  · obtain ⟨z, hz, hzη⟩ := exists_chart_eq ((starRingEnd ℂ) η) (by simp; linarith)
    refine ⟨reflect z, (reflect_mem_closedTile_iff z).mpr hz.1, ?_⟩
    rcases eq_or_lt_of_le hz.2 with h | h
    · -- on the axis the chart is real, contradicting `im η < 0`
      exfalso
      have := chart_eq_conj_self_of_re_eq_zero h.symm
      rw [Complex.conj_eq_iff_im, hzη, Complex.conj_im] at this
      linarith
    · rw [plane_of_neg (by rw [re_reflect]; linarith), reflect_reflect, hzη,
        Complex.conj_conj]

/-- Two points of the quadrilateral with the same plane coordinate are equal or mirror images of
each other, the latter only on the boundary. -/
theorem eq_or_reflect_of_plane_eq {z w : ℍ} (hz : z ∈ closedTile) (hw : w ∈ closedTile)
    (h : plane z = plane w) : z = w ∨ (w = reflect z ∧ z ∉ pingRegion) := by
  -- the chart of a point of `Q₊` is real only on the axis or on the boundary
  have bdry : ∀ v : ℍ, v ∈ halfTile → (chart v).im = 0 → (v : ℂ).re = 0 ∨ v ∉ pingRegion := by
    intro v hv hvim
    rw [chart_im_eq_zero_iff hv] at hvim
    rcases hvim with h | h | h
    · exact Or.inl h
    · right; intro hvU; obtain ⟨_, _, h3, _⟩ := hvU; linarith
    · right; intro hvU; obtain ⟨_, h2, _, _⟩ := hvU; linarith
  -- the two half-planes
  rcases le_or_gt 0 (z : ℂ).re with hzr | hzr <;> rcases le_or_gt 0 (w : ℂ).re with hwr | hwr
  · left
    rw [plane_of_nonneg hzr, plane_of_nonneg hwr] at h
    exact chart_injOn ⟨hz, hzr⟩ ⟨hw, hwr⟩ h
  · right
    rw [plane_of_nonneg hzr, plane_of_neg hwr] at h
    have hw' : reflect w ∈ halfTile := ⟨(reflect_mem_closedTile_iff w).mpr hw, by
      rw [re_reflect]; linarith⟩
    -- both charts lie in the closed upper half-plane and are conjugate: both are real
    have h1 := chart_im_nonneg (z := z) ⟨hz, hzr⟩
    have h2 := chart_im_nonneg hw'
    have hzim : (chart z).im = 0 := by
      have := congrArg Complex.im h; rw [Complex.conj_im] at this; linarith
    have hwim : (chart (reflect w)).im = 0 := by
      have := congrArg Complex.im h; rw [Complex.conj_im] at this; linarith
    have hreal : chart z = chart (reflect w) := by
      rw [h, Complex.conj_eq_iff_im]; exact hwim
    have := chart_injOn ⟨hz, hzr⟩ hw' hreal
    rcases bdry z ⟨hz, hzr⟩ hzim with h0 | h0
    · exact absurd (by have := congrArg (fun v : ℍ => ((v : ℍ) : ℂ).re) this; rw [re_reflect] at this; linarith : 0 ≤ (w : ℂ).re) (not_le.mpr hwr)
    · exact ⟨by rw [this, reflect_reflect], h0⟩
  · right
    rw [plane_of_neg hzr, plane_of_nonneg hwr] at h
    have hz' : reflect z ∈ halfTile := ⟨(reflect_mem_closedTile_iff z).mpr hz, by
      rw [re_reflect]; linarith⟩
    have h1 := chart_im_nonneg hz'
    have h2 := chart_im_nonneg (z := w) ⟨hw, hwr⟩
    have hzim : (chart (reflect z)).im = 0 := by
      have := congrArg Complex.im h; rw [Complex.conj_im] at this; linarith
    have hreal : chart (reflect z) = chart w := by
      rw [← h]; exact (Complex.conj_eq_iff_im.mpr hzim).symm
    have := chart_injOn hz' ⟨hw, hwr⟩ hreal
    rcases bdry _ hz' hzim with h0 | h0
    · exact absurd (by rw [re_reflect] at h0; linarith : (z : ℂ).re = 0) hzr.ne
    · exact ⟨this.symm, fun hU => h0 ((reflect_mem_pingRegion_iff z).mpr hU)⟩
  · left
    rw [plane_of_neg hzr, plane_of_neg hwr] at h
    have hz' : reflect z ∈ halfTile := ⟨(reflect_mem_closedTile_iff z).mpr hz, by
      rw [re_reflect]; linarith⟩
    have hw' : reflect w ∈ halfTile := ⟨(reflect_mem_closedTile_iff w).mpr hw, by
      rw [re_reflect]; linarith⟩
    have := chart_injOn hz' hw' ((starRingEnd ℂ).injective h)
    rw [← reflect_reflect z, this, reflect_reflect]

/-- A boundary point of the quadrilateral is carried to its mirror image by an element of `Γ`
(the side pairings coincide with the reflection on the sides; the vertices are fixed). -/
theorem exists_smul_eq_reflect {z : ℍ} (hz : z ∈ closedTile) (hU : z ∉ pingRegion) :
    ∃ g : Γ, g • z = reflect z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hU' : ¬ (normSq ((z : ℂ) - c₁) < r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) < r₁ ^ 2 ∧
      2 < normSq ((z : ℂ) - 1) ∧ 2 < normSq ((z : ℂ) + 1)) := hU
  by_cases t3 : normSq ((z : ℂ) - 1) = 2
  · exact ⟨a₂, by rw [a₂_smul, ell₂_smul_eq_reflect t3]⟩
  by_cases t4 : normSq ((z : ℂ) + 1) = 2
  · exact ⟨a₂ ^ 3, by rw [a₂_pow_smul, ell₂_cube_smul_eq_reflect t4]⟩
  by_cases t1 : normSq ((z : ℂ) - c₁) = r₁ ^ 2
  · exact ⟨a₁, by rw [a₁_smul, ell₁_smul_eq_reflect t1]⟩
  by_cases t2 : normSq ((z : ℂ) + c₁) = r₁ ^ 2
  · exact ⟨a₁ ^ 2, by rw [a₁_pow_smul, ell₁_sq_smul_eq_reflect t2]⟩
  exact absurd ⟨lt_of_le_of_ne h1 t1, lt_of_le_of_ne h2 t2, lt_of_le_of_ne h3 (Ne.symm t3),
    lt_of_le_of_ne h4 (Ne.symm t4)⟩ hU'

/-- The plane map is unbounded at the ideal vertices: for every `M` there is `ε > 0` such that
every point of the quadrilateral with `im z < ε` has `‖plane z‖ > M`. -/
theorem norm_plane_large (M : ℝ) :
    ∃ ε > 0, ∀ z ∈ closedTile, (z : ℂ).im < ε → M < ‖plane z‖ := by
  obtain ⟨ε, hε, h⟩ := stripAngle_im_large M
  refine ⟨ε, hε, fun z hz hy => ?_⟩
  rcases le_or_gt 0 (z : ℂ).re with hre | hre
  · rw [plane_of_nonneg hre]
    exact (h z ⟨hz, hre⟩ hy).trans_le (stripAngle_im_le_norm_chart ⟨hz, hre⟩)
  · rw [plane_of_neg hre, Complex.norm_conj]
    have hz' : reflect z ∈ halfTile := ⟨(reflect_mem_closedTile_iff z).mpr hz, by
      rw [re_reflect]; linarith⟩
    exact (h _ hz' (by rw [im_reflect]; exact hy)).trans_le (stripAngle_im_le_norm_chart hz')

end Center.Native
