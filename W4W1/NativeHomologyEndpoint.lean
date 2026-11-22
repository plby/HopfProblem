/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CarrierCircuit
import Center.Native.ClosedCenterData
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# The six-sphere endpoint of the native center from its homology

The native zero member `X₀ = closedCenter.Space 0` is simply connected and carries a smooth
structure. Homology vanishing in degrees two to five (`closedCenter.HomologyReceipts`) makes it
homeomorphic to the six-sphere, and a complex atlas on it transports to the six-sphere:

* `nativeCarrierDataOfHomology`: the native closed family as carrier data from homology
  vanishing in degrees two to five (van Kampen, Hurewicz, and the fundamental-class theorem for
  `H₆(X_0; ℤ) ≅ ℤ`);
* `native_w1_zero_of_homology`: a homeomorphism from `X₀` to the six-sphere;
* `native_w1_iff_of_homology`: a member `X_ℓ` of the native family is homeomorphic to the
  six-sphere exactly when `ℓ = 0`;
* `mathoverflow_1973_of_native_homology`: with an analytic realization of `X₀`, the six-sphere
  carries a complex atlas with `C¹` transitions.

The six-dimensional recognition is `Shared/Proof/Recognition/SixSphere.lean`; the atlas is
transported along the homeomorphism by `Lib/Geometry/Manifold/ChartedSpace/Transport.lean`. None of
these statements involves the Leray-page hypotheses; the family circuit under them is
`W4W1/NativeCircuit.lean`.
-/

open scoped Manifold ContDiff

namespace Center.Native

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

end Center.Native
