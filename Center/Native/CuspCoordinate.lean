/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.BaseFaithful

/-!
# The cusp of the base: the parabolic fixed point and the horocyclic coordinate

The cusp loop `a₀ = (a₁ a₂)⁻¹` acts on `ℍ` by the parabolic `ell₀ = (ell₁ ell₂)⁻¹` with fixed
point `c₁ = 1 + √2` (one of the two ideal vertices of the fundamental domain).  In the coordinate

  `w = cuspCoord z = -1 / (z - c₁)`   (a Möbius map `ℍ → ℍ` sending `c₁` to `∞`),

the cusp loop is the translation `w ↦ w + 1/2` (`cuspCoord_ell₀`): the product `ell₁ ell₂` is
`T_{c₁} ∘ [[1, 0], [1/2, 1]] ∘ T_{-c₁}` up to sign.  Horoballs at the cusp are the half-planes
`{im w > R}`, invariant under `a₀`; they are the base of the cusp end of the open center
(`Center/Native/CuspEnd.lean`).
-/

open Real Matrix UpperHalfPlane Complex
open scoped MatrixGroups

noncomputable section

namespace Center.Native

/-- The product `ell₁ ell₂` as an explicit matrix. -/
theorem ell₁_mul_ell₂_val : ((ell₁ * ell₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![-(√2 + 3) / 2, (2 * √2 + 3) / 2; -(1 / 2), (√2 - 1) / 2] := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3' : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2' : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hc : (1 + √2 : ℝ) ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ell₁, ell₂, rot_val, cos_pi_div_four, sin_pi_div_four, Matrix.mul_apply,
      Fin.sum_univ_two, t₁] <;> field_simp <;> ring_nf <;> simp only [h3', h2'] <;>
    nlinarith [h2, h3]

/-- The cusp element `ell₀ = (ell₁ ell₂)⁻¹`, the action of `a₀`. -/
def ell₀ : SL(2, ℝ) := (ell₁ * ell₂)⁻¹

theorem baseAction_a₀ : baseAction a₀ = slToHomeo ell₀ := by
  rw [a₀, map_inv, map_mul, baseAction_a₁, baseAction_a₂, ell₀, map_inv, map_mul]

/-- The horocyclic coordinate at the cusp, `z ↦ -1/(z - c₁)`, as an element of `SL(2,ℝ)`. -/
def cuspCoordMat : SL(2, ℝ) :=
  ⟨!![0, -1; 1, -c₁], by simp [Matrix.det_fin_two_of]⟩

/-- The translation by `1/2`. -/
def halfTranslation : SL(2, ℝ) :=
  ⟨!![1, 1 / 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩

theorem c₁_sq : c₁ * c₁ = 3 + 2 * √2 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  rw [c₁]; nlinarith [h2]

/-- `-g ∈ SL(2,ℝ)` acts on `ℍ` as `g` does. -/
theorem sl_neg_smul (g : SL(2, ℝ)) (z : ℍ) :
    ((-g : Matrix.SpecialLinearGroup (Fin 2) ℝ) • z) = g • z := by
  show (Matrix.SpecialLinearGroup.mapGL ℝ (-g : Matrix.SpecialLinearGroup (Fin 2) ℝ)) • z =
    (Matrix.SpecialLinearGroup.mapGL ℝ g) • z
  have : Matrix.SpecialLinearGroup.mapGL ℝ (-g : Matrix.SpecialLinearGroup (Fin 2) ℝ) =
      -(Matrix.SpecialLinearGroup.mapGL ℝ g) := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL]
  rw [this, UpperHalfPlane.neg_smul]

/-- The matrix identity behind the horocyclic coordinate: `-T_{1/2} ∘ cuspCoord ∘ (ell₁ ell₂)
= cuspCoord`. -/
theorem neg_halfTranslation_mul_cuspCoordMat_mul :
    -halfTranslation * cuspCoordMat * (ell₁ * ell₂) = cuspCoordMat := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_neg, ell₁_mul_ell₂_val]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspCoordMat, halfTranslation, c₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [h2]

/-- In the horocyclic coordinate the cusp element is the translation by `1/2` (up to the sign
`-1`, which acts trivially on `ℍ`). -/
theorem cuspCoordMat_mul_ell₀ : cuspCoordMat * ell₀ = -halfTranslation * cuspCoordMat := by
  rw [ell₀, mul_inv_eq_iff_eq_mul, neg_halfTranslation_mul_cuspCoordMat_mul]

/-- The horocyclic coordinate as a homeomorphism of `ℍ`. -/
def cuspCoord : ℍ ≃ₜ ℍ := slToHomeo cuspCoordMat

theorem cuspCoord_apply (z : ℍ) : cuspCoord z = cuspCoordMat • z := rfl

/-- The cusp loop acts in the horocyclic coordinate as `w ↦ w + 1/2`. -/
theorem cuspCoord_ell₀ (z : ℍ) :
    ((cuspCoord (baseAction a₀ z) : ℍ) : ℂ) = (cuspCoord z : ℂ) + 1 / 2 := by
  rw [baseAction_a₀, cuspCoord_apply, slToHomeo_apply, cuspCoord_apply, ← mul_smul,
    cuspCoordMat_mul_ell₀, mul_smul, sl_neg_smul, coe_specialLinearGroup_apply]
  simp only [halfTranslation, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Algebra.algebraMap_self,
    RingHom.id_apply]
  push_cast
  simp

/-- The imaginary part is preserved by the cusp loop in the horocyclic coordinate. -/
theorem im_cuspCoord_ell₀ (z : ℍ) : (cuspCoord (baseAction a₀ z)).im = (cuspCoord z).im := by
  rw [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_im, cuspCoord_ell₀]
  simp

theorem re_cuspCoord_ell₀ (z : ℍ) :
    (cuspCoord (baseAction a₀ z)).re = (cuspCoord z).re + 1 / 2 := by
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_re, cuspCoord_ell₀]
  simp

/-! ## Iterates of the cusp loop -/

theorem baseAction_mul_inv_apply (g : Γ) (z : ℍ) : baseAction g (baseAction g⁻¹ z) = z := by
  show (baseAction g * baseAction g⁻¹) z = z
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem cuspCoord_ell₀_inv (z : ℍ) :
    ((cuspCoord (baseAction a₀⁻¹ z) : ℍ) : ℂ) = (cuspCoord z : ℂ) - 1 / 2 := by
  have := cuspCoord_ell₀ (baseAction a₀⁻¹ z)
  rw [baseAction_mul_inv_apply] at this
  rw [this]; ring

/-- The `k`-th power of the cusp loop acts in the horocyclic coordinate as `w ↦ w + k/2`. -/
theorem cuspCoord_a₀_zpow (k : ℤ) (z : ℍ) :
    ((cuspCoord (baseAction (a₀ ^ k) z) : ℍ) : ℂ) = (cuspCoord z : ℂ) + k / 2 := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, map_mul, Homeomorph.mul_apply, ih, cuspCoord_ell₀]
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, map_mul, Homeomorph.mul_apply, ih, cuspCoord_ell₀_inv]
    push_cast; ring

theorem im_cuspCoord_a₀_zpow (k : ℤ) (z : ℍ) :
    (cuspCoord (baseAction (a₀ ^ k) z)).im = (cuspCoord z).im := by
  rw [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_im, cuspCoord_a₀_zpow]
  simp

theorem re_cuspCoord_a₀_zpow (k : ℤ) (z : ℍ) :
    (cuspCoord (baseAction (a₀ ^ k) z)).re = (cuspCoord z).re + k / 2 := by
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_re, cuspCoord_a₀_zpow]
  simp

/-! ## Horoballs at the cusp -/

/-- The horoball `B_R = {im w > R}` at the cusp, in the horocyclic coordinate `w`. -/
def horoball (R : ℝ) : Set ℍ := {z | R < (cuspCoord z).im}

theorem mem_horoball_iff (R : ℝ) (z : ℍ) : z ∈ horoball R ↔ R < (cuspCoord z).im := Iff.rfl

theorem isOpen_horoball (R : ℝ) : IsOpen (horoball R) :=
  isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp cuspCoord.continuous)

/-- The horoballs are invariant under the cusp loop. -/
theorem baseAction_a₀_zpow_mem_horoball_iff (R : ℝ) (k : ℤ) (z : ℍ) :
    baseAction (a₀ ^ k) z ∈ horoball R ↔ z ∈ horoball R := by
  simp only [mem_horoball_iff, im_cuspCoord_a₀_zpow]

/-- Precise invariance of the horoball `B_R` (the sharpened cusp hypothesis P3a): an element of
`Γ` that moves a point of `B_R` into `B_R` is a power of the cusp loop.  For `R ≥ 1/2` this
follows from the discreteness of `Γ` (Shimizu's lemma: a discrete group containing `w ↦ w + 1/2`
has `|c| ≥ 2` for every element `[[a, b], [c, d]]` not fixing `∞`, so
`im (g w) · im w ≤ 1/c² ≤ 1/4`) together with `Stab_Γ(∞) = ⟨a₀⟩` (the ideal vertices `±c₁` of
the fundamental quadrilateral form one cusp cycle, whose cycle transformation is `a₀`). -/
def HoroballPreciselyInvariant (R : ℝ) : Prop :=
  ∀ (g : Γ) (z : ℍ), z ∈ horoball R → baseAction g z ∈ horoball R → g ∈ Subgroup.zpowers a₀

end Center.Native
