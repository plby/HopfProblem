/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Torus
import Center.Native.HomeomorphAction
import Lib.Topology.Covering.Quotient

/-!
# The two finite cone-point quotients `Sᵢ = T⁴ / Cᵢ`

The fixed data of the two finite cone points: the orders `m₁ = 3`, `m₂ = 4`, the homology
monodromies `A₁`, `A₂`, the fixed translations `v₁`, `v₂` and the signs `σ₁ = 1`, `σ₂ = -1`
with `γ(vᵢ) = σᵢ`.  The cyclic group `Cᵢ = ℤ/mᵢ` acts on the literal torus `T = ℝ⁴/ℤ⁴` by
`ρᵢ([k])([x]) = [Aᵢᵏ x + (k/mᵢ) vᵢ]`, and `Sᵢ` is the orbit space of this action with the quotient
topology, `πᵢ : T → Sᵢ` the orbit map.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Topology
open scoped ContinuousMap

namespace Center.Native.FinitePoint

/-! ## The fixed data -/

/-- The orders `m₁ = 3`, `m₂ = 4` of the two finite cone points. -/
def order (i : Fin 2) : ℕ :=
  if i = 0 then 3 else 4

/-- The homology monodromies `A₁`, `A₂` of the two finite cone points. -/
def matrix (i : Fin 2) : Center.Native.M4 :=
  if i = 0 then Center.Native.A₁ else Center.Native.A₂

/-- The fixed translations `v₁ = (1, 2, -4, 0)`, `v₂ = (-1, -3, 3, 0)`. -/
def translation (i : Fin 2) : Center.Native.Λ :=
  if i = 0 then Center.Native.v₁ else Center.Native.v₂

/-- The signs `σ₁ = 1`, `σ₂ = -1`. -/
def sign (i : Fin 2) : ℤ :=
  if i = 0 then 1 else -1

/-- `Aᵢ^{mᵢ} = I`. -/
theorem matrix_order (i : Fin 2) : matrix i ^ order i = 1 := by
  fin_cases i
  · simpa [matrix, order] using Center.Native.A₁_pow_three
  · simpa [matrix, order] using Center.Native.A₂_pow_four

/-- `Aᵢ vᵢ = vᵢ`. -/
theorem matrix_translation (i : Fin 2) : (matrix i).mulVec (translation i) = translation i := by
  fin_cases i
  · simpa [matrix, translation] using Center.Native.A₁_mulVec_v₁
  · simpa [matrix, translation] using Center.Native.A₂_mulVec_v₂

/-- `det Aᵢ = 1`. -/
theorem matrix_det (i : Fin 2) : (matrix i).det = 1 := by
  fin_cases i
  · simp only [matrix, Fin.zero_eta, if_true]
    decide
  · simp only [matrix, Fin.mk_one, one_ne_zero, if_false]
    decide

/-- `γ ∘ Aᵢ = γ`: the primitive character is invariant. -/
theorem invariant_character (i : Fin 2) (x : Center.Native.Λ) :
    Center.Native.γ ((matrix i).mulVec x) = Center.Native.γ x := by
  fin_cases i
  · simpa [matrix] using Center.Native.γ_A₁ x
  · simpa [matrix] using Center.Native.γ_A₂ x

end Center.Native.FinitePoint

end
