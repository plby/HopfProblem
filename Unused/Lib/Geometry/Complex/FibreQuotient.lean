/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.FibreQuotient

/-!
# Unused declarations of `Lib.Geometry.Complex.FibreQuotient`

Moved here verbatim from `Lib/Geometry/Complex/FibreQuotient.lean`: the computation rules of the
descended torus map on a class and of the residual fibre map on a class.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uV uW uF uG uT
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B]
variable {T : Type uT} [Group T] [MulAction T B]
variable (D : ConstantAffineAction a V T) (Λ : Submodule ℤ V)
variable (K : ExactLatticeExtension (G := G) D Λ)
include K

theorem extensionTorusMap_mk (g : T) (v : V) :
    extensionTorusMap D Λ K g (Λ.mkQ v) = Λ.mkQ (extensionAffine D g v) := rfl

theorem residualFibreMap_mk (b : B) (v : V) :
    (residualFibreMap D Λ K b (residualLatticeMk D Λ K b v)).val = constantAffineMk D (b,v) := rfl

end
end ComplexGeometry
end
