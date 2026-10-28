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

/-- The native period datum for the constant `c`: the scalar lift, the first affine function and
the shifted second affine function. -/
def nativeTriple (c : ℂ) (z : UpperHalfPlane) : ℂ × ℂ × ℂ :=
  (scalarLift z,firstAffineFunction z,shiftedSecond c z)

/-- The native period datum is holomorphic, has `Im t < 0` and positive discriminant for an
admissible constant, and transforms by the two native generator formulas. -/
theorem nativeTriple_spec (c : ℂ) (hc : AdmissibleConstant c) :
    Hol baseAtlas.charts complexCharts scalarLift ∧
    Hol baseAtlas.charts complexCharts firstAffineFunction ∧
    Hol baseAtlas.charts complexCharts (shiftedSecond c) ∧
    (∀ z, (scalarLift z).im < 0 ∧ 0 < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (∀ z, nativeTriple c (a₁ • z) = firstTransform (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) ∧
    (∀ z, nativeTriple c (a₂ • z) = secondTransform (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)) := by
  have hT := scalarLift_spec
  have hU := firstAffineFunction_spec
  have hV := secondAffineFunction_spec.1
  have hshift : Hol baseAtlas.charts complexCharts (shiftedSecond c) := by
    have hadd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun w : ℂ => w + c) :=
      (contDiff_id.add contDiff_const).contMDiff
    exact hadd.comp hV.1
  refine ⟨hT.1, hU.1, hshift, fun z => ⟨hT.2.1 z, (admissibleConstant_iff c).1 hc z⟩,
    fun z => ?_, fun z => ?_⟩
  · simp only [nativeTriple, firstTransform, shiftedSecond, hT.2.2.2.1 z, hU.2.2.1 z,
      Prod.mk.injEq, true_and]
    linear_combination hV.2.2.1 z
  · simp only [nativeTriple, secondTransform, shiftedSecond, hT.2.2.2.2 z, hU.2.2.2 z,
      Prod.mk.injEq, true_and]
    linear_combination hV.2.2.2 z

/-- Cusp germs of the native period datum: near the cusp it is
`(-τ + h(q), m(q), τ - h(q) + b(q) + c)` with `h, m, b` analytic in the cusp parameter `q` and
`b(0) = 0`. -/
theorem native_cusp_germs (c : ℂ) : ∃ ε Y : ℝ, 0 < ε ∧ ∃ h m b : ℂ → ℂ,
    AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
    AnalyticOnNhd ℂ b (Metric.ball 0 ε) ∧ b 0 = 0 ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
      nativeTriple c z = (-cuspParameter z+h (cuspExponential z),m (cuspExponential z),
        cuspParameter z-h (cuspExponential z)+b (cuspExponential z)+c) := by
  obtain ⟨ε₁, Y₁, hε₁, h, _u, hh, -, -, hT⟩ := scalarLift_cusp
  obtain ⟨ε₂, Y₂, hε₂, m, hm, hU⟩ := firstAffineFunction_spec.2.1
  obtain ⟨ε₃, Y₃, hε₃, b, hb, hb0, hV⟩ := secondAffineFunction_spec.2
  refine ⟨min ε₁ (min ε₂ ε₃), max Y₁ (max Y₂ Y₃), lt_min hε₁ (lt_min hε₂ hε₃), h, m, b,
    hh.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hm.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))),
    hb.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))), hb0,
    fun z hz => ?_⟩
  have h1 := hT z (lt_of_le_of_lt (le_max_left _ _) hz)
  have h2 := hU z (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz)
  have h3 := hV z (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz)
  refine ⟨lt_min h1.1 (lt_min h2.1 h3.1), ?_⟩
  simp only [nativeTriple, shiftedSecond, Prod.mk.injEq]
  refine ⟨h1.2.1, h2.2, ?_⟩
  linear_combination h3.2 - h1.2.1
end Center.Native.PeriodConvention
end
