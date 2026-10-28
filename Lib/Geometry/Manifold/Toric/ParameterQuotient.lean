/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Filling
import Lib.Geometry.Complex.Cusp.PeriodLattice

/-!
# The filled parameter quotient of an integral block shear

For a periodic fan `P` with block `P.block = -B` and an integral matrix `L`, the constant
correction `L` (`integralCorrection`) scaled by `a ∈ ℝ` gives the filled quotients
`Fibre P L ρ hρ a` of the height tube by the action
`(u, q) ↦ (u q^{P.block m} e^{2πi a L m}, q)` of `ℤ^g` on the dense torus
(`integral_action_dense`). Their period matrices are `-ζB + aL` (`periodVector_formula`), with
imaginary part `-Im ζ · B` independent of `a` (`imaginary_periods`), and for some radius all the
fillings with parameter in `[-1, 2]` exist together with the smooth joint quotient `Total` over
`(-1, 2)` (`common_filling`).
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace ToricBlockShear
open _root_.ComplexGeometry _root_.ComplexGeometry.CuspFilling

/-- The constant integral correction `L` on the disc of radius `1/2`. -/
def integralCorrection {g : ℕ} (L : Matrix (Fin g) (Fin g) ℤ) : Correction g where
  radius := 1/2
  positive := by norm_num
  less_one := by norm_num
  value _ := L.map (Int.cast : ℤ → ℂ)
  holomorphic _ _ := analyticOnNhd_const

variable {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (L : Matrix (Fin g) (Fin g) ℤ)

/-- The filled quotient for the correction `aL`. -/
abbrev Fibre (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) (a : ℝ) :=
  Filled P (scaledCorrection (integralCorrection L) a) ρ hρ

/-- The joint quotient over the open parameter interval `(-1, 2)`. -/
abbrev Total (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) :=
  JointOpen P (integralCorrection L) ρ hρ 1

/-- The filling data of the corrections `aL`, `a ∈ [-1, 2]`. -/
abbrev Family (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius) :=
  FillingData P (integralCorrection L) ρ hρ 1

/-- The period vector `y + Q x` of real period coordinates `(x, y)` for the period matrix
`Q = ζ P.block + aL`. -/
def periodVector (a : ℝ) (ζ : ℂ) (x y : Fin g → ℝ) : Fin g → ℂ :=
  (fun j => (y j:ℂ)) + (periodMatrix P.block (integralCorrection L) a ζ).mulVec (fun j => (x j:ℂ))

/-- For `P.block = -B` the period vector is `y + (-ζB + aL) x`. -/
theorem periodVector_formula (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) (x y : Fin g → ℝ) :
  periodVector P L a ζ x y = (fun j => (y j:ℂ)) +
    (-ζ • B.map (Int.cast : ℤ → ℂ) + (a:ℂ) • L.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (x j:ℂ)) := by
  have hneg : (-B).map (Int.cast : ℤ → ℂ) = -B.map (Int.cast : ℤ → ℂ) := by ext; simp
  simp only [periodVector, periodMatrix, integralCorrection, hB, hneg, smul_neg, neg_smul]

/-- For `P.block = -B` the imaginary part of the period matrix is `-Im ζ · B`. -/
theorem imaginary_periods (B : Matrix (Fin g) (Fin g) ℤ) (hB : P.block = -B)
    (a : ℝ) (ζ : ℂ) :
  (periodMatrix P.block (integralCorrection L) a ζ).map Complex.im =
    -ζ.im • B.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [periodMatrix, integralCorrection, hB, Complex.mul_im]

/-- Some radius carries the fillings of all corrections `aL`, `a ∈ [-1, 2]`. -/
theorem common_filling [Countable ι] :
  ∃ ρ : ℝ, ∃ hρ : ρ ≤ (integralCorrection L).radius,
    0 < ρ ∧ ρ < (integralCorrection L).radius ∧ Nonempty (Family P L ρ hρ) :=
  filling_exists P (integralCorrection L) 1 one_pos

/-- On the dense torus `m ∈ ℤ^g` acts on the filling for `aL` by
`(u, q) ↦ (u q^{P.block m} e^{2πi a L m}, q)`. -/
theorem integral_action_dense (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius)
    (a : ℝ) (j : Fin g → ℤ) (p : ToricOpen g ρ) (p' : ToricOpen g ρ)
    (hp' : p'.val = ((fun i => p.val.1 i * p.val.2 ^ (P.block.mulVec j i) *
      Complex.exp (2*Real.pi*Complex.I*a*(L.map (Int.cast : ℤ → ℂ)).mulVec (fun k => (j k:ℂ)) i)),p.val.2)) :
  letI := correctedAction P (scaledCorrection (integralCorrection L) a) ρ hρ
  (Multiplicative.ofAdd j) • denseTorusPoint P ρ p = denseTorusPoint P ρ p' := by
  refine (correctedAction_dense_formula P (scaledCorrection (integralCorrection L) a) ρ hρ j p).trans ?_
  congr 1
  apply Subtype.ext
  rw [hp']
  simp only [scaledCorrection, integralCorrection, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

end ToricBlockShear
