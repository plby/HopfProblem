/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Comparing hyperbolic distances in the upper half-plane

`UpperHalfPlane.dist_lt_dist_iff`: `dist z p < dist z q ↔ |z - p|² im q < |z - q|² im p`, read off
from Mathlib's `cosh_dist` formula `cosh (dist z w) = 1 + |z - w|² / (2 im z im w)` (the
perpendicular-bisector criterion used in Dirichlet-domain arguments).

(Promoted verbatim from `Center/Native/Covering.lean`, 2026-10-14; the namespace `Center.Native`
was replaced by `UpperHalfPlane`.)
-/

open Complex UpperHalfPlane

namespace UpperHalfPlane

/-! ## Comparing distances through `cosh` -/

/-- `dist z p < dist z q` iff `|z - p|² im q < |z - q|² im p`. -/
theorem dist_lt_dist_iff (z p q : ℍ) :
    dist z p < dist z q ↔ normSq ((z : ℂ) - p) * q.im < normSq ((z : ℂ) - q) * p.im := by
  have h := Real.cosh_lt_cosh (x := dist z p) (y := dist z q)
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h
  rw [← h, cosh_dist, cosh_dist, add_lt_add_iff_left, Complex.dist_eq, Complex.dist_eq,
    Complex.sq_norm, Complex.sq_norm]
  have hz := z.im_pos
  have hp := p.im_pos
  have hq := q.im_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end UpperHalfPlane
