/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect
import Lib.Topology.MappingTorus.SquareZeroWinding

/-!
# Square-zero polynomials and affine untwisting

For a monodromy with `(M - 1)² = 0` the polynomial `p_v(s) = s v + (s (s - 1) / 2) (M - 1) v`
satisfies `p_v(s + 1) = M p_v(s) + v`, and more generally
`p_v(s + j) - M^j p_v(s) = j v + (j (j - 1) / 2) (M - 1) v` for every integer `j`, the second
coefficient being an integer.  Reducing `p_d` for a lattice vector `d` gives a smooth translation
section of class `[d]`.  A path `k` with `k (s + 1) = M k s + c` untwists the affine mapping torus:
`[x, s] ↦ [x - k s, s]` is a smooth isomorphism `A_{M,c} → A_{M,0}` over the circle commuting with
every translation.  Such a `k` exists smoothly for every `M`; the constant conjugacy question is a
different one.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-! ### The square-zero polynomial -/

/-- The polynomial `p_v(s) = s v + (s (s - 1) / 2) (M v - v)`. -/
def polynomial (M : E ≃L[ℝ] E) (v : E) (s : ℝ) : E :=
  s • v + (s * (s - 1) / 2) • (M v - v)

/-- Under `(M - 1)² = 0` the operator `M` fixes `M v - v`. -/
theorem monodromy_nilpotent (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    M (M v - v) = M v - v := by
  have h := congrArg (fun T : E →L[ℝ] E => T v) hM
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

/-- The square-zero polynomial vanishes at `0`, equals `v` at `1`, and satisfies
`p_v(s + 1) = M p_v(s) + v`. -/
theorem polynomial_recurrence (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    polynomial M v 0 = 0 ∧ polynomial M v 1 = v ∧
      ∀ s, polynomial M v (s + 1) = M (polynomial M v s) + v := by
  refine ⟨by simp [polynomial], by simp [polynomial], fun s => ?_⟩
  have hN := monodromy_nilpotent M hM v
  simp only [polynomial, map_add, map_smul, hN]
  have hMv : M v = v + (M v - v) := by abel
  rw [hMv]
  simp only [add_sub_cancel_left, smul_add]
  rw [show (s + 1) * (s + 1 - 1) / 2 = s + s * (s - 1) / 2 by ring, add_smul, add_smul, one_smul]
  abel

/-- The square-zero polynomial is smooth. -/
theorem polynomial_smooth (M : E ≃L[ℝ] E) (v : E) : ContDiff ℝ ∞ (polynomial M v) :=
  (contDiff_id.smul contDiff_const).add
    (((contDiff_id.mul (contDiff_id.sub contDiff_const)).div_const 2).smul contDiff_const)

end Data

end MappingTorus.LatticeModel

end
