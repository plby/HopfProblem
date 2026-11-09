/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.ConifoldEdge
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.RegularLocalSystem

/-!
# The native core at the conifold center

On the quotient `U_V = V₀/ℤγ` with its basis `ū, w̄` the generators of the triangle group act by
`g₃ = [[-1,1],[-1,0]]`, `g₄ = [[0,-1],[1,0]]` and `g_∞ = [[1,-1],[0,1]]`. The selected projector
`P = [[1,0],[0,0]]`, exchange `F = [[0,1],[1,0]]` and nilpotent `n = [[0,1],[0,0]]` satisfy
`n² = 0`, `P² = P`, `F² = 1`, `FPF = 1 - P` and `g_∞ = 1 - n`. The orientation sign of the
pair is positive.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace Center.Native.Complex.ConifoldEdge
open _root_.Center.Native.ProjectorExchangeCore

theorem nativeCore_matrices :
    LinearMap.toMatrix basisV basisV g3 = !![-1,1;-1,0] ∧
    LinearMap.toMatrix basisV basisV g4 = !![0,-1;1,0] ∧
    LinearMap.toMatrix basisV basisV gInf = !![1,-1;0,1] :=
  native_matrices

theorem nativeCore_operators :
    LinearMap.toMatrix basisV basisV P = !![1,0;0,0] ∧
    LinearMap.toMatrix basisV basisV F = !![0,1;1,0] ∧
    LinearMap.toMatrix basisV basisV n = !![0,1;0,0] ∧
    n^2=0 ∧ P^2=P ∧ F^2=1 ∧ F*P*F=1-P ∧ gInf=1-n := by
  have hn : n ^ 2 = 0 := (LinearMap.toMatrixAlgEquiv basisV).injective (by
    rw [map_pow, map_zero]
    have h : LinearMap.toMatrixAlgEquiv basisV n = !![0,1;0,0] := native_pair_matrices.2.2
    rw [h]; decide)
  exact ⟨native_pair_matrices.1, native_pair_matrices.2.1, native_pair_matrices.2.2, hn, nativePair.P_sq,
    nativePair.F_sq, nativePair.exchange, native_peripheral_sign.1⟩

theorem nativeCore_orientation :
    _root_.ProjectorExchange.orientationSign orientationV nativePair rangeBasisV = 1 :=
  orientationV_sign

end Center.Native.Complex.ConifoldEdge
