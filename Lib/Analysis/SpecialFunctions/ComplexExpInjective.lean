/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Fibres of the complex exponential in real and imaginary parts

`Complex.exp_eq_exp_real_imag`: `exp z = exp z'` iff the real parts agree and the imaginary parts
differ by an integer multiple of `2π` (the "iff" direction recorded here is the forward one, from
Mathlib's `exp_eq_exp_iff_exists_int`).

(Promoted verbatim from `Center/Native/ToricCap/CollarParam.lean`, 2026-10-14; the namespace
`Center.Native.ToricCap` was replaced by `Complex`.)
-/

open Complex

namespace Complex

/-- Two real numbers with `exp (a + bI) = exp (a' + b'I)` have `a = a'` and `b' = b + 2πn`. -/
theorem exp_eq_exp_real_imag {z z' : ℂ} (h : exp z = exp z') :
    z.re = z'.re ∧ ∃ n : ℤ, z.im = z'.im + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨?_, n, ?_⟩
  · have := congrArg Complex.re hn; simpa using this
  · have := congrArg Complex.im hn; simpa using this

end Complex
