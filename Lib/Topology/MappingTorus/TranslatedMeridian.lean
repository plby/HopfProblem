/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.AffineUntwisting
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Endpoints of a translated positive meridian

In the affine mapping torus `(x, s) ∼ (M x + d, s + 1)` with square-zero `M - 1`, the zero meridian
in affine coordinates is the square-zero polynomial `k = p_d`, with `k 0 = 0`, `k 1 = d`.  For a
real lift `b` of a translation with `b (s + 1) - M b(s) = λ`, the translated meridian `k + b` runs
from `b 0` to `d + M b 0 + λ`; both ends represent the same point of the mapping torus, so the
deck element of the translated meridian is `t_λ` followed by the positive generator.  Changing the
lift by a lattice vector `μ` changes `λ` by `μ - M μ`.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace MappingTorus.TranslatedMeridian

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The endpoints of the translated positive meridian and the change of the lift defect. -/
theorem endpoints (D : _root_.MappingTorus.LatticeModel.Data E) (d : E)
    (hM : (D.monodromy.toContinuousLinearMap-ContinuousLinearMap.id ℝ E) *
      (D.monodromy.toContinuousLinearMap-ContinuousLinearMap.id ℝ E) = 0)
    (b : ℝ → E) (lambda : D.lattice)
    (hb : ∀ s, b (s+1)-D.monodromy (b s)=(lambda:E)) :
  let k := _root_.MappingTorus.LatticeModel.Data.polynomial D.monodromy d
  k 0 + b 0 = b 0 ∧ k 1 + b 1 = d + D.monodromy (b 0) + lambda ∧
  D.point d (D.lattice.mkQ (k 1+b 1)) 1 = D.point d (D.lattice.mkQ (b 0)) 0 ∧
  ∀ mu : D.lattice, ∀ s,
    (b (s+1)+mu)-D.monodromy (b s+mu) = (lambda+mu-D.integral mu : D.lattice) := by
  intro k
  obtain ⟨h0, h1, -⟩ :=
    _root_.MappingTorus.LatticeModel.Data.polynomial_recurrence D.monodromy hM d
  have hb1 : b 1 = D.monodromy (b 0) + lambda := by
    have := hb 0
    rw [zero_add] at this
    rw [← this]
    abel
  have hend : k 1 + b 1 = d + D.monodromy (b 0) + lambda := by
    change _root_.MappingTorus.LatticeModel.Data.polynomial D.monodromy d 1 + b 1 = _
    rw [h1, hb1, add_assoc]
  refine ⟨?_, hend, ?_, ?_⟩
  · change _root_.MappingTorus.LatticeModel.Data.polynomial D.monodromy d 0 + b 0 = b 0
    rw [h0, zero_add]
  · have hl : D.lattice.mkQ (lambda : E) = 0 :=
      (Submodule.Quotient.mk_eq_zero D.lattice).mpr lambda.2
    have hpos := D.mk_positive d (D.lattice.mkQ (b 0)) 0
    rw [zero_add] at hpos
    rw [hend, ← hpos]
    congr 1
    rw [_root_.MappingTorus.LatticeModel.Data.affine_apply,
      _root_.MappingTorus.LatticeModel.Data.fibreMonodromy_mk, map_add, map_add, hl, add_zero,
      add_comm]
  · intro mu s
    push_cast
    rw [D.integral_apply, map_add, ← hb s]
    abel

end MappingTorus.TranslatedMeridian
