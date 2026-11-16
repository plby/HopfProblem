/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Manifold.Toric.MarkedRealization

/-!
# An unused comparison of the real extensions of a lattice isomorphism

The real extension of an additive isomorphism of lattices, as a linear map, is its real extension
as a linear equivalence (`realMap_eq_realEquiv`).  Moved verbatim from
`Lib.Geometry.Manifold.Toric.MarkedRealization`.
-/

set_option autoImplicit false

open scoped TensorProduct

universe u v w

namespace RealizationFunctor

namespace MarkedRealization

open MarkedLatticeExtension ComplexGeometry ComplexGeometry.CuspFilling

section Coordinates

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type v}

private theorem realMap_eq_realEquiv {L : Type u} [AddCommGroup L] (e : K ≃+ L) (x : RealSpace K) :
    realMap e.toAddMonoidHom x = realEquiv e x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => rw [realMap_apply_tmul, realEquiv_apply_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

#print axioms realMap_eq_realEquiv

end Coordinates

end MarkedRealization

end RealizationFunctor
