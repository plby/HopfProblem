/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.ConstMulAction
import Center.Native.TriangleGroup
import Center.Native.HomeomorphAction

/-!
# The hyperbolic base: `Γ = Δ(3,4,∞)` acting on the upper half-plane

The base of the open center is the orbifold `ℍ²/Γ` where `Γ = ℤ/3 * ℤ/4` acts on the upper
half-plane `ℍ` through two explicit elliptic elements of `SL(2,ℝ)`:

* `a₂ ↦ rot (π/4)`, the rotation by `π/2` about `i` (order `4` in `PSL(2,ℝ)`);
* `a₁ ↦ ell₁`, the rotation by `2π/3` about the point `t₁ i` on the imaginary axis (order `3`),
  where `t₁ = √3 (1 + √2)` is chosen so that the product `a₁ a₂` is parabolic (`trace = -2`),
  i.e. so that the triangle with vertices `i`, `t₁ i` and the ideal point `1 + √2` has angles
  `π/4`, `π/3`, `0`.

Everything about the matrices is proved (orders through Cayley–Hamilton on the trace, the
parabolic trace by direct computation); the action of `Γ` on `ℍ` is defined through
`Γ.lift` into the group of homeomorphisms of `ℍ`, using that `-1 ∈ SL(2,ℝ)` acts trivially.

What is **not** proved here, and is a registered placeholder of `Center/Native/PLACEHOLDERS.md`:
that this action is properly discontinuous (the Poincaré polygon theorem for the
`(3,4,∞)`-triangle), and that it is faithful.
-/

open Real Matrix UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Center.Native

/-! ## Rotation and dilation matrices -/

/-- The rotation matrix `rot θ ∈ SL(2,ℝ)`; it acts on `ℍ` as the rotation by `2θ` about `i`. -/
def rot (θ : ℝ) : SL(2, ℝ) :=
  ⟨!![cos θ, sin θ; -sin θ, cos θ], by
    simp [Matrix.det_fin_two_of]
    nlinarith [cos_sq_add_sin_sq θ]⟩

@[simp] theorem rot_val (θ : ℝ) :
    (rot θ : Matrix (Fin 2) (Fin 2) ℝ) = !![cos θ, sin θ; -sin θ, cos θ] := rfl

theorem rot_mul (θ φ : ℝ) : rot θ * rot φ = rot (θ + φ) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, cos_add, sin_add] <;> ring

theorem rot_pi : rot π = -1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem rot_pow (θ : ℝ) (n : ℕ) : rot θ ^ n = rot (n * θ) := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih, rot_mul]
    congr 1
    push_cast
    ring

/-- The order-four generator: rotation by `π/2` about `i`. -/
def ell₂ : SL(2, ℝ) := rot (π / 4)

theorem ell₂_pow_four : ell₂ ^ 4 = -1 := by
  rw [ell₂, rot_pow, ← rot_pi]
  congr 1
  ring

theorem trace_ell₂ : (ell₂ : Matrix (Fin 2) (Fin 2) ℝ).trace = √2 := by
  simp [ell₂, Matrix.trace_fin_two, cos_pi_div_four]

/-! ## The order-three generator and the parabolic condition -/

/-- The trace parameter `s = 2 (1 + 2√2) / √3`: the rotation `ell₁` about `t i` has
`t + 1/t = s` exactly when `ell₁ ell₂` is parabolic. -/
def traceParameter : ℝ := 2 * (1 + 2 * √2) / √3

theorem four_le_traceParameter : 4 ≤ traceParameter := by
  have h2 : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √3 < (1.75 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [traceParameter, le_div_iff₀ h3pos]
  nlinarith

/-- The dilation parameter `t₁ = √3 (1 + √2)`: the rotation about `t₁ i` by `2π/3` sends the
ideal points `±(1 + √2)` — the endpoints of the rays at `±π/4` from `i` — to each other, so the
quadrilateral with vertices `i`, `t₁ i` and these two ideal points is the fundamental domain of
the `(3,4,∞)` triangle group.  It is the larger root of `t + 1/t = s` (`t₁_add_inv`). -/
def t₁ : ℝ := √3 * (1 + √2)

theorem t₁_pos : 0 < t₁ := by
  have h2 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg _
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [t₁]; positivity

theorem t₁_add_inv : t₁ + t₁⁻¹ = traceParameter := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h12 : (1 + √2 : ℝ) ≠ 0 := by positivity
  rw [t₁, traceParameter]
  field_simp
  nlinarith [h2, h3]

/-- The order-three generator: the rotation by `2π/3` about `t₁ i`, conjugate of `rot (π/3)` by
the dilation `z ↦ t₁ z`. -/
def ell₁ : SL(2, ℝ) :=
  ⟨!![1 / 2, t₁ * (√3 / 2); -(√3 / 2) / t₁, 1 / 2], by
    have hne : t₁ ≠ 0 := t₁_pos.ne'
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp [Matrix.det_fin_two_of]
    field_simp
    nlinarith [h3]⟩

theorem trace_ell₁ : (ell₁ : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 := by
  simp [ell₁, Matrix.trace_fin_two]
  norm_num

/-- Cayley–Hamilton for `SL(2,ℝ)`: `M² = (tr M) M - 1`. -/
theorem sl2_sq_eq (M : SL(2, ℝ)) :
    (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace • (M : Matrix (Fin 2) (Fin 2) ℝ) - 1 := by
  have h := Matrix.aeval_self_charpoly (M : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_mul,
    Matrix.SpecialLinearGroup.det_coe, map_one] at h
  rw [← Algebra.smul_def] at h
  have e : (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      ((M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 -
        (M : Matrix (Fin 2) (Fin 2) ℝ).trace • (M : Matrix (Fin 2) (Fin 2) ℝ) + 1) +
      ((M : Matrix (Fin 2) (Fin 2) ℝ).trace • (M : Matrix (Fin 2) (Fin 2) ℝ) - 1) := by abel
  rw [e, h, zero_add]

/-- An element of `SL(2,ℝ)` of trace `1` has `M³ = -1`. -/
theorem sl2_pow_three_of_trace_one (M : SL(2, ℝ))
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = 1) : M ^ 3 = -1 := by
  apply Subtype.ext
  have h2 := sl2_sq_eq M
  rw [h, one_smul] at h2
  show (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 3 = -1
  calc (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 3
      = (M : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := pow_succ' _ _
    _ = (M : Matrix (Fin 2) (Fin 2) ℝ) * ((M : Matrix (Fin 2) (Fin 2) ℝ) - 1) := by rw [h2]
    _ = (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 - (M : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [mul_sub, mul_one, sq]
    _ = -1 := by rw [h2]; abel

/-- An element of `SL(2,ℝ)` of trace `√2` has `M⁴ = -1`. -/
theorem sl2_pow_four_of_trace_sqrt_two (M : SL(2, ℝ))
    (h : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = √2) : M ^ 4 = -1 := by
  apply Subtype.ext
  have h2 := sl2_sq_eq M
  rw [h] at h2
  show (M : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = -1
  have h22 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set N : Matrix (Fin 2) (Fin 2) ℝ := (M : Matrix (Fin 2) (Fin 2) ℝ) with hN
  have h3 : N ^ 3 = N - √2 • 1 := by
    calc N ^ 3 = N * N ^ 2 := pow_succ' _ _
      _ = N * (√2 • N - 1) := by rw [h2]
      _ = √2 • N ^ 2 - N := by rw [mul_sub, mul_smul_comm, mul_one, sq]
      _ = √2 • (√2 • N - 1) - N := by rw [h2]
      _ = (√2 * √2) • N - √2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - N := by
          rw [smul_sub, smul_smul]
      _ = N - √2 • 1 := by rw [h22, two_smul]; abel
  calc N ^ 4 = N * N ^ 3 := pow_succ' _ _
    _ = N * (N - √2 • 1) := by rw [h3]
    _ = N ^ 2 - √2 • N := by rw [mul_sub, mul_smul_comm, mul_one, sq]
    _ = √2 • N - 1 - √2 • N := by rw [h2]
    _ = -1 := by abel

theorem ell₁_pow_three : ell₁ ^ 3 = -1 := sl2_pow_three_of_trace_one ell₁ trace_ell₁

theorem ell₂_pow_four_of_trace : ell₂ ^ 4 = -1 := sl2_pow_four_of_trace_sqrt_two ell₂ trace_ell₂

/-- The product `ell₁ ell₂` is parabolic: its trace is `-2`.  This is the condition that the
triangle with angles `π/3`, `π/4`, `0` closes up, i.e. that `⟨ell₁, ell₂⟩` is the
`(3,4,∞)` triangle group. -/
theorem trace_ell₁_mul_ell₂ :
    ((ell₁ * ell₂ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := by
  have hs := t₁_add_inv
  have hne : t₁ ≠ 0 := t₁_pos.ne'
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [ell₁, ell₂, rot_val, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', cos_pi_div_four, sin_pi_div_four]
  -- trace = √2/2 - (√2 √3 / 4) (t₁ + 1/t₁) = √2/2 - (√2 √3 / 4) s
  have key : (t₁ * (√3 / 2)) * (√2 / 2) + (√3 / 2 / t₁) * (√2 / 2) =
      √2 * √3 / 4 * (t₁ + t₁⁻¹) := by
    field_simp
    ring
  have hs' : √2 * √3 / 4 * traceParameter = √2 / 2 + 2 := by
    rw [traceParameter]
    field_simp
    nlinarith [h2, h3]
  rw [hs] at key
  have e1 : t₁ * (√3 / 2) * -(√2 / 2) = -(t₁ * (√3 / 2) * (√2 / 2)) := by ring
  have e2 : -(√3 / 2) / t₁ * (√2 / 2) = -(√3 / 2 / t₁ * (√2 / 2)) := by ring
  rw [e1, e2]
  linarith [key, hs']

/-! ## The action of `Γ` on `ℍ` -/

/-- `SL(2,ℝ)` acts on `ℍ` by homeomorphisms. -/
def slToHomeo : SL(2, ℝ) →* (ℍ ≃ₜ ℍ) where
  toFun g := Homeomorph.smul g
  map_one' := Homeomorph.ext fun z => by simp
  map_mul' g h := Homeomorph.ext fun z => by
    show (g * h) • z = g • h • z
    rw [mul_smul]

@[simp] theorem slToHomeo_apply (g : SL(2, ℝ)) (z : ℍ) : slToHomeo g z = g • z := by
  simp [slToHomeo]

/-- `-1 ∈ SL(2,ℝ)` acts trivially on `ℍ`. -/
theorem sl_neg_one_smul (z : ℍ) :
    ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) • z) = z := by
  show (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)) • z = z
  have : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℝ) =
      -(Matrix.SpecialLinearGroup.mapGL ℝ (1 : Matrix.SpecialLinearGroup (Fin 2) ℝ)) := by
    ext i j
    simp [Matrix.SpecialLinearGroup.mapGL]
  rw [this, UpperHalfPlane.neg_smul, map_one, one_smul]

theorem slToHomeo_neg_one : slToHomeo (-1) = 1 :=
  Homeomorph.ext fun z => sl_neg_one_smul z

theorem slToHomeo_ell₁_pow_three : slToHomeo ell₁ ^ 3 = 1 := by
  rw [← map_pow, ell₁_pow_three, slToHomeo_neg_one]

theorem slToHomeo_ell₂_pow_four : slToHomeo ell₂ ^ 4 = 1 := by
  rw [← map_pow, ell₂_pow_four, slToHomeo_neg_one]

/-- The action of `Γ = ℤ/3 * ℤ/4` on `ℍ` by the two elliptic elements. -/
def baseAction : Γ →* (ℍ ≃ₜ ℍ) :=
  Γ.lift (slToHomeo ell₁) (slToHomeo ell₂) slToHomeo_ell₁_pow_three slToHomeo_ell₂_pow_four

@[simp] theorem baseAction_a₁ : baseAction a₁ = slToHomeo ell₁ := Γ.lift_a₁ _ _ _ _
@[simp] theorem baseAction_a₂ : baseAction a₂ = slToHomeo ell₂ := Γ.lift_a₂ _ _ _ _

/-- `Γ` acts on `ℍ` through `baseAction`. -/
instance instMulActionΓUpperHalfPlane : MulAction Γ ℍ := MulAction.compHom ℍ baseAction

theorem Γ_smul_def (g : Γ) (z : ℍ) : g • z = baseAction g z := rfl

instance : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => (baseAction g).continuous⟩

end Center.Native
