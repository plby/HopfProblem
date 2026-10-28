/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.GraphNormalization
import Lib.Geometry.Complex.PeriodPlane.SymplecticGraph
import Lib.LinearAlgebra.Complex.Realification
import Lib.LinearAlgebra.AffineSpace.Marking
import Lib.Topology.MappingTorus.PeripheralTransport
import Lib.Geometry.Complex.Surface.Covering
import Lib.GroupTheory.FreeProduct.FactorInversion
import Lib.Geometry.Complex.Quotient.ChangeOfMarking
import Lib.Analysis.Complex.Mobius
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Algebra.NoetherComplement.Forms
import Center.Native.RegularStalkMap
import Center.Native.DeckGroupCharacter
import Center.Native.EulerClass

/-!
# The native period convention dictionary

The native lattice data (generators `A₁, A₂, M₀`, fixed vectors `v₁, v₂`, the character `γ`
and the forms `Q_Λ = -6 Q₀⁻¹`), the native period datum and its conversion to the
upper-half-plane presentation, with the induced transport of planes, forms, signatures,
generators, charges, cusp shifts and quotient geometry.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Pointwise
set_option autoImplicit false
universe u v w a b
namespace Center.Native.PeriodConvention
open _root_.Center.Native
open Center.Native.Complex ComplexGeometry

/-- The native lattice data: orders and product relation of the generators, their fixed
vectors and invariant character, and the native forms `Q₀` and `Q_Λ = -6 Q₀⁻¹`. -/
theorem native_data :
    A₁^3 = 1 ∧ A₂^4 = 1 ∧ M₀*(A₁*A₂) = 1 ∧
    A₁.mulVec v₁ = v₁ ∧ A₂.mulVec v₂ = v₂ ∧
    (∀ x, γ (A₁.mulVec x) = γ x) ∧ (∀ x, γ (A₂.mulVec x) = γ x) ∧
    Center.Native.Algebra.nativeQ0 = !![0,0,0,1;0,0,6,0;0,-6,0,0;-1,0,0,0] ∧
    Center.Native.Algebra.nativeQLambda.map (Int.castRingHom ℚ) =
      -(6:ℚ) • (Center.Native.Algebra.nativeQ0.map (Int.castRingHom ℚ))⁻¹ ∧
    Center.Native.Algebra.nativeQ0 0 3 = 1 ∧ γ v₁ = 1 ∧ γ v₂ = -1 := by
  have h := Center.Native.Algebra.native_exterior_comparisons
  exact ⟨A₁_pow_three, A₂_pow_four, M₀_mul_A₁_mul_A₂, A₁_mulVec_v₁, A₂_mulVec_v₂, γ_A₁, γ_A₂,
    Center.Native.Algebra.nativeQ0_eq, h.2.2.2.2.2.2.1, h.2.2.2.2.1, γ_v₁, γ_v₂⟩

/-- The native geometric inputs: the faithful proper base action, the free proper deck action on
`ℍ × ℝ⁴` with its separation and countability, and the exact lattice translation kernel of the
deck projection. -/
theorem native_geometric_receipt :
    FaithfulSMul Γ UpperHalfPlane ∧ ProperlyDiscontinuousSMul Γ UpperHalfPlane ∧
    IsCancelSMul DeckGroup (Total 4) ∧ ProperlyDiscontinuousSMul DeckGroup (Total 4) ∧
    T2Space (Total 4) ∧ SecondCountableTopology (Total 4) ∧
    Function.Surjective nativeDeckProjection ∧
    (∀ g : DeckGroup, nativeDeckProjection g = 1 ↔ ∃ v : Λ, g.val = translationHomeo v) := by
  have hb := native_geometric_inputs
  have H := paperData.openCenterHypotheses_of_baseDiscreteness baseDiscreteness
  exact ⟨hb.1, hb.2.1, H.isCancelSMul, H.properlyDiscontinuous, inferInstance, inferInstance,
    nativeDeck_exact_kernel.1, nativeDeck_exact_kernel.2⟩
end Center.Native.PeriodConvention
end
