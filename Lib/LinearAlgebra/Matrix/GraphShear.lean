/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Block-column period covariance

For square matrices `Z`, `L`, the block row `[Z | I]` and the lower block shear
`[[I, 0], [L, I]]` satisfy `[Z - L | I] · [[I, 0], [L, I]] = [Z | I]`; hence the kernel of `[Z | I]`
is carried by the shear onto the kernel of `[Z - L | I]`.  For an integral `L` the exponential
multipliers `exp (2π i (L j)ᵢ)` of integral vectors `j` are one.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped BigOperators Matrix

namespace Matrix.GraphShear

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The block row `[Z | I]`. -/
def frame (Z : Matrix ι ι R) : Matrix ι (Sum ι ι) R := fun i => Sum.elim (Z i) ((1 : Matrix ι ι R) i)

/-- The lower block shear `[[I, 0], [L, I]]`. -/
def shear (L : Matrix ι ι R) : Matrix (Sum ι ι) (Sum ι ι) R :=
  Matrix.fromBlocks 1 0 L 1

/-- The block row is carried to the shifted block row by the lower block shear. -/
theorem covariance (Z L : Matrix ι ι R) : frame (Z-L) * shear L = frame Z := by
  ext i k
  rcases k with k | k <;>
    simp [frame, shear, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.one_apply, Matrix.sub_apply]

/-- The kernels of the block rows correspond under the lower block shear. -/
theorem kernel_transport (Z L : Matrix ι ι R) (x : Sum ι ι → R) :
  (frame Z).mulVec x = 0 ↔ (frame (Z-L)).mulVec ((shear L).mulVec x) = 0 := by
  rw [Matrix.mulVec_mulVec, covariance]

set_option linter.unusedSectionVars false in
/-- The exponential multipliers of integral vectors under an integral matrix are one. -/
theorem integral_exponential (L : Matrix ι ι ℤ) (j : ι → ℤ) (i : ι) :
  Complex.exp (2*Real.pi*Complex.I*((L.mulVec j i : ℤ):ℂ))=1 := by
  rw [mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I _

end Matrix.GraphShear
