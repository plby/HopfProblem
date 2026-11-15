/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Complex.CoefficientLine

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

private theorem nativeCoarse_nonconstant : ∃ x y, nativeCoarseCoordinate x ≠ nativeCoarseCoordinate y := by
  refine ⟨nativeFirstPoint,nativeSecondPoint,?_⟩
  rw [nativeCoarseCoordinate_values.1,nativeCoarseCoordinate_values.2]
  exact zero_ne_one

private theorem nativeScalar_nonconstant : ∃ x y, scalarLift x ≠ scalarLift y := by
  refine ⟨nativeFirstPoint,nativeSecondPoint,?_⟩
  intro he
  have hlow : (⟨scalarLift nativeFirstPoint,scalarLift_spec.2.1 _⟩ : LowerHalfPlane)=
      ⟨scalarLift nativeSecondPoint,scalarLift_spec.2.1 _⟩ := Subtype.ext he
  have h := (scalarLift_spec.2.2.1 nativeFirstPoint _).symm.trans
    ((congrArg modularCoordinate hlow).trans (scalarLift_spec.2.2.1 nativeSecondPoint _))
  rw [nativeCoarseCoordinate_values.1,nativeCoarseCoordinate_values.2] at h
  exact zero_ne_one h

#check nativeCoarse_nonconstant
#print axioms nativeCoarse_nonconstant
#check nativeScalar_nonconstant
#print axioms nativeScalar_nonconstant

end Center.Native.Complex
end
