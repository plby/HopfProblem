/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CarrierCircuit
import Center.Native.Placeholders
import Center.Native.ClosedCenterData
import Center.Native.RawLowerPage
import Center.Native.CharacterSection
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Center.Native.Complex.NativeRealization

/-!
# The circuit and the six-sphere endpoint for the native center

The native center of `Center/Native/` has a family circuit under its homology and Leray-page
hypotheses, and a six-sphere recognition theorem from its homology alone:

* `native_threeStepCircuit`: the six directed arrows `W4 → W3 → W2 → W1 → W2 → W3 → W4`, with
  world 2 read on the page of `X_ℓ` (`W2 → W3` goes through the transfer conjunct, the paper's
  backward Corollary 4.10); `native_w2_iff`: world 2 holds exactly at `ℓ = 0`;
* `native_w1_zero_of_homology`: homology vanishing in degrees two to five gives a
  homeomorphism from the native zero center to the six-sphere;
* `mathoverflow_1973_of_native_homology`: with an analytic realization of the zero member,
  the six-sphere carries a complex atlas with `C¹` transitions;
* `native_w1_zero` and `mathoverflow_1973_of_native`: the same conclusions under the
  homology and Leray-page hypotheses;
* `mathoverflow_1973_of_native_realization`: the complex atlas on the six-sphere under the
  homology and Leray-page hypotheses alone, the analytic realization being the native one
  (`Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`), constructed on the zero
  member `X₀` itself by its two-cover atlas;
* `mathoverflow_1973_of_identification` in `W4W1/LegacyIdentificationEndpoint.lean`: the same
  with the realization supplied by the old threefold through an identification of the zero members.

The six-dimensional recognition used by `W2 → W1` is
`Shared/Proof/Recognition/SixSphere.lean`. The imports contain neither `Shared.Proof.LCP` nor
`Hopf.Proof`.
-/

open scoped Manifold ContDiff

namespace Center.Native

/-- The six arrows of the circuit for the native center, under the placeholders; world 2 is read
on the page of `X_ℓ` (`P.page ℓ`). -/
theorem native_threeStepCircuit (P : Placeholders) (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧
    (W3 ℓ → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
    (W2 (P.closed.Space ℓ) (P.page ℓ) → W1 (P.closed.Space ℓ)) ∧
    (W1 (P.closed.Space ℓ) → W2 (P.closed.Space ℓ) (P.page ℓ)) ∧
    (W2 (P.closed.Space ℓ) (P.page ℓ) → W3 ℓ) ∧
    (W3 ℓ → W4 ℓ) :=
  (nativeCarrier P).threeStepCircuit ℓ

/-- World 2 of the native center holds exactly for the source framing. -/
theorem native_w2_iff (P : Placeholders) (ℓ : ℤ) :
    W2 (P.closed.Space ℓ) (P.page ℓ) ↔ ℓ = 0 :=
  (nativeCarrier P).w2_iff ℓ

/-- The native closed family as carrier data from homology vanishing in degrees two to five.
Van Kampen supplies simple connectivity, Hurewicz supplies vanishing in degree one, and the
fundamental-class theorem supplies `H₆(X_0; ℤ) ≅ ℤ`. -/
noncomputable def nativeCarrierDataOfHomology (H : closedCenter.HomologyReceipts) :
    Center.CarrierData where
  Space := closedCenter.Space
  Model := closedCenter.Model
  finrank_model := closedCenter.finrank_model
  simplyConnected_zero := toric_simplyConnectedSpace_zero
  ell_eq_zero_of_simplyConnected := toric_ell_eq_zero_of_simplyConnected
  homology_subsingleton :=
    (ClosedCenter.Receipts.of_homology closedCenter toric_simplyConnectedSpace_zero
      toric_ell_eq_zero_of_simplyConnected H).homology_subsingleton
  homologySixEquiv := Classical.choice closedCenter_homologySix

/-- Homology vanishing in degrees two to five makes the simply connected native zero center
homeomorphic to the six-sphere. -/
theorem native_w1_zero_of_homology (H : closedCenter.HomologyReceipts) :
    W1 (closedCenter.Space 0) :=
  (nativeCarrierDataOfHomology H).w1_zero_of_simplyConnected toric_simplyConnectedSpace_zero

/-- Under homology vanishing in degrees two to five, a member of the native family is
homeomorphic to the six-sphere exactly when it is the zero member: a homeomorphism gives simple
connectivity, which forces zero framing. -/
theorem native_w1_iff_of_homology (H : closedCenter.HomologyReceipts) (ℓ : ℤ) :
    W1 (ToricClosed ℓ) ↔ ℓ = 0 :=
  ⟨fun h => toric_ell_eq_zero_of_simplyConnected ℓ (simplyConnectedSpace_of_w1 h),
    fun h => by subst h; exact native_w1_zero_of_homology H⟩

/-- The six arrows of the raw circuit for the native family, under homology vanishing in
degrees two to five and a nontrivial `E₂^{0,3}`: world 2 is simple connectivity together with
the raw lower transfer, which holds at zero framing. -/
theorem native_raw_threeStepCircuit (H : closedCenter.HomologyReceipts)
    (h03 : Nontrivial (toricCuspCap.PageTwoTerm 0 0 3)) (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧ (W3 ℓ → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W1 (ToricClosed ℓ)) ∧
    (W1 (ToricClosed ℓ) → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W3 ℓ) ∧ (W3 ℓ → W4 ℓ) :=
  (nativeCarrierDataOfHomology H).circuit_of_zero_condition toricCuspCap.RawLowerTransfer
    (native_rawLowerTransfer_zero H h03) ℓ

/-- Raw world 2 of the native family holds exactly at zero framing. -/
theorem native_raw_w2_iff (H : closedCenter.HomologyReceipts)
    (h03 : Nontrivial (toricCuspCap.PageTwoTerm 0 0 3)) (ℓ : ℤ) :
    CuspCapData.RawW2 toricCuspCap ℓ ↔ ℓ = 0 :=
  (nativeCarrierDataOfHomology H).simplyConnected_and_iff_zero toricCuspCap.RawLowerTransfer
    (native_rawLowerTransfer_zero H h03) ℓ

/-- The raw circuit of the native family from the local lifts: the two finite-point comparisons
and the cusp lift give a nonzero global section of `R³f_*ℤ`, hence a nontrivial `E₂^{0,3}`. -/
theorem native_raw_threeStepCircuit_of_localLifts
    (H : closedCenter.HomologyReceipts) (F₃ : CharacterSection.FiniteComparison 0)
    (F₄ : CharacterSection.FiniteComparison 1) (C : CharacterSection.CuspLift) (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧ (W3 ℓ → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W1 (ToricClosed ℓ)) ∧
    (W1 (ToricClosed ℓ) → CuspCapData.RawW2 toricCuspCap ℓ) ∧
    (CuspCapData.RawW2 toricCuspCap ℓ → W3 ℓ) ∧ (W3 ℓ → W4 ℓ) := by
  obtain ⟨m₀, hm₀, a₀, ha₀⟩ := C
  obtain ⟨σ, -, hσ⟩ := CharacterSection.exists_globalSection_of_localLifts F₃ F₄ m₀ hm₀ a₀ ha₀
  exact native_raw_threeStepCircuit H (pageTwo_zeroThree_nontrivial_of_globalSection σ hσ) ℓ

/-- Homology vanishing in degrees two to five and a complex atlas on the native zero center
give a complex atlas on the standard six-sphere with `C¹` transitions. -/
theorem mathoverflow_1973_of_native_homology (H : closedCenter.HomologyReceipts)
    (A : AnalyticRealization closedCenter) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) := by
  let h : closedCenter.Space 0 ≃ₜ SixSphere := Classical.choice (native_w1_zero_of_homology H)
  let := A.chartedSpace
  let := A.isManifold
  let := ManifoldAtlasTransport.chartedSpace (H := EuclideanSpace ℂ (Fin 3)) h
  exact ⟨_, ManifoldAtlasTransport.isManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 h⟩

/-- The native zero center is homeomorphic to the six-sphere under the homology and
Leray-page hypotheses, by its homology vanishing in degrees two to five. -/
theorem native_w1_zero (P : Placeholders) : W1 (P.closed.Space 0) :=
  native_w1_zero_of_homology P.homology

/-- Under the homology and Leray-page hypotheses and an analytic realization of the zero
member, the standard six-sphere carries a complex atlas modelled on
`EuclideanSpace ℂ (Fin 3)` with `C¹` transitions. -/
theorem mathoverflow_1973_of_native (P : Placeholders) (A : AnalyticRealization P.closed) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  mathoverflow_1973_of_native_homology P.homology A

/-- Under the homology and Leray-page hypotheses, the standard six-sphere carries a complex atlas
modelled on `EuclideanSpace ℂ (Fin 3)` with `C¹` transitions. The analytic realization of the zero
member is not an input: it is the native one
(`Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`), constructed on the zero member
`X₀` itself by its two-cover atlas; only the topological fields `homology`, `sections` and
`packagingNonzero` of `Placeholders` remain. -/
theorem mathoverflow_1973_of_native_realization (P : Placeholders) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  mathoverflow_1973_of_native P
    Center.Native.Complex.FixedCarrier.nativeAnalyticRealization

end Center.Native
