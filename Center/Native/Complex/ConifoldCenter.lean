/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.ConifoldEdge
import Center.Native.Algebra.NoetherComplement.CoreFlag
import Center.Native.RegularLocalSystem
import Lib.LinearAlgebra.TensorProduct.RightComplexification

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
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius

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

namespace Center.Native.Complex.ConifoldEdge
open _root_.ComplexGeometry ComplexGeometry.Conifold _root_.Center.Native.ProjectorExchangeCore

/-- The complexified core `U_V ⊗_ℤ ℂ`. -/
abbrev CoreSpinor := U_V ⊗[ℤ] ℂ

/-- The complex structure of the core through the right factor. -/
abbrev coreComplexModule : Module ℂ CoreSpinor := RightComplexification.complexModule U_V

attribute [instance] coreComplexModule

/-- The coordinates of the core in the extended basis. -/
def coreCoordinates : CoreSpinor ≃ₗ[ℂ] (Fin 2 → ℂ) := RightComplexification.coordinates basisV

/-- The extended basis of the core. -/
def coreBasis : Module.Basis (Fin 2) ℂ CoreSpinor := Module.Basis.ofEquivFun coreCoordinates

theorem coreCoordinates_tmul (v : U_V) (z : ℂ) (i : Fin 2) : coreCoordinates (v ⊗ₜ[ℤ] z) i = (basisV.repr v i : ℂ)*z :=
  RightComplexification.coordinates_tmul basisV v z i

theorem coreCoordinates_inverse (z : Fin 2 → ℂ) : coreCoordinates.symm z = basisV 0 ⊗ₜ[ℤ] z 0 + basisV 1 ⊗ₜ[ℤ] z 1 :=
  RightComplexification.coordinates_inverse_finTwo basisV z

theorem coreBasis_tmul (i : Fin 2) : coreBasis i = basisV i ⊗ₜ[ℤ] (1:ℂ) := RightComplexification.basis_tmul basisV i

theorem coreScalar_tmul (a z : ℂ) (v : U_V) : a • (v ⊗ₜ[ℤ] z : CoreSpinor) = v ⊗ₜ[ℤ] (a*z) :=
  RightComplexification.scalar_tmul a z v

/-- The core as the Hermitian plane. -/
def coreEuclidean : CoreSpinor ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  coreCoordinates.trans (EuclideanSpace.equiv (Fin 2) ℂ).symm.toLinearEquiv

/-- The Hermitian norm of the core. -/
abbrev coreNormedGroup : NormedAddCommGroup CoreSpinor :=
  NormedAddCommGroup.induced _ _ coreEuclidean.toAddEquiv coreEuclidean.injective

attribute [instance] coreNormedGroup

/-- The core as a normed complex space. -/
abbrev coreNormedSpace : NormedSpace ℂ CoreSpinor := NormedSpace.induced ℂ _ _ coreEuclidean.toLinearMap

attribute [instance] coreNormedSpace

set_option linter.defProp false in
set_option warn.classDefReducibility false in
/-- The core is finite dimensional. -/
def coreFiniteDimensional : FiniteDimensional ℂ CoreSpinor := Module.Finite.of_basis coreBasis

set_option warn.classDefReducibility false in
attribute [instance] coreFiniteDimensional

theorem coreComplexModule_transfer : coreComplexModule = (TensorProduct.comm ℤ U_V ℂ).toAddEquiv.module ℂ := rfl

theorem coreBasis_specialization : coreBasis = RightComplexification.basis basisV := rfl

/-- The integral dual of the core. -/
abbrev CoreIntegralDual := Module.Dual ℤ U_V

/-- The extended dual of the core. -/
abbrev CoreExtendedDual := CoreIntegralDual ⊗[ℤ] ℂ

/-- The complex structure of the extended dual. -/
abbrev coreExtendedDualModule : Module ℂ CoreExtendedDual := RightComplexification.complexModule CoreIntegralDual

attribute [instance] coreExtendedDualModule

/-- The extended dual is the complex dual. -/
def coreDualExtension : CoreExtendedDual ≃ₗ[ℂ] Module.Dual ℂ CoreSpinor := RightComplexification.dualExtension

theorem coreDualExtension_tmul (lam : CoreIntegralDual) (z w : ℂ) (v : U_V) :
    coreDualExtension (lam ⊗ₜ[ℤ] z) (v ⊗ₜ[ℤ] w) = z*w*(lam v : ℂ) := RightComplexification.dualExtension_tmul lam v z w

theorem coreDualExtension_basis (i : Fin 2) :
    coreDualExtension (basisV.dualBasis i ⊗ₜ[ℤ] (1:ℂ)) = coreBasis.dualBasis i :=
  RightComplexification.dualExtension_basis basisV i

theorem coreExtendedDualModule_transfer :
    coreExtendedDualModule = (TensorProduct.comm ℤ CoreIntegralDual ℂ).toAddEquiv.module ℂ := rfl

/-- The evaluation of the core tensor its dual. -/
def coreTensorEvaluation : (CoreSpinor ⊗[ℂ] Module.Dual ℂ CoreSpinor) ≃ₗ[ℂ] Module.End ℂ CoreSpinor :=
  RightComplexification.tensorEvaluation

/-- The matrix of an endomorphism of the core. -/
def coreMatrix : Module.End ℂ CoreSpinor ≃ₗ[ℂ] Mat := LinearMap.toMatrix coreBasis coreBasis

theorem coreTensorEvaluation_tmul (s : CoreSpinor) (lam : Module.Dual ℂ CoreSpinor) (v : CoreSpinor) :
    coreTensorEvaluation (s ⊗ₜ[ℂ] lam) v = lam v • s := RightComplexification.tensorEvaluation_value s v lam

theorem coreMatrix_basis (i j : Fin 2) :
    coreMatrix (coreTensorEvaluation (coreBasis i ⊗ₜ[ℂ] coreBasis.dualBasis j)) = Matrix.single i j 1 :=
  RightComplexification.tensorEvaluation_matrixUnit coreBasis i j

theorem coreMatrix_conjugation (A : Module.End ℂ CoreSpinor) :
    Matrix.toLin' (coreMatrix A) = coreCoordinates.toLinearMap ∘ₗ A ∘ₗ coreCoordinates.symm.toLinearMap :=
  RightComplexification.matrix_coordinates coreBasis A

theorem coreTensor_north (z a b : ℂ) :
    coreMatrix (coreTensorEvaluation ((coreBasis 0 + z • coreBasis 1) ⊗ₜ[ℂ]
      (a • coreBasis.dualBasis 0 + b • coreBasis.dualBasis 1))) = !![a,b;z*a,z*b] := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_add, map_smul, coreMatrix_basis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

theorem coreTensor_south (w c d : ℂ) :
    coreMatrix (coreTensorEvaluation ((w • coreBasis 0 + coreBasis 1) ⊗ₜ[ℂ]
      (c • coreBasis.dualBasis 0 + d • coreBasis.dualBasis 1))) = !![w*c,w*d;c,d] := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_add, map_smul, coreMatrix_basis]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

end Center.Native.Complex.ConifoldEdge
