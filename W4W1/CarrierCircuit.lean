/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Shared.Proof.Recognition.SixSphere
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Center.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Lib.Topology.Homotopy.RelativeDiskLifting
import Center.Native.Carrier

/-!
# The world circuit for an arbitrary carrier

For any `Center.Carrier` (one page) and any `Center.FamilyCarrier` (an `ℓ`-family of pages; the
receipt lists of `Center/Native/Carrier.lean`) the six directed arrows of the circuit hold.  The
four arrows `W4 ↔ W3`, `W3 → W2`, `W2 → W3`, `W1 → W2` are proved in
`Center/Native/Carrier.lean`; this module adds `W2 → W1`, which is the paper's
Prop. 4.12 in the topological form used by `W4W1`: simple connectivity forces `ℓ = 0`, the
homology receipts and Hurewicz–Whitehead give a homotopy equivalence with `S⁶`, and the smooth
six-dimensional recognition theorem `homeomorphic_sixSphere_of_homotopySixSphere` of
`Shared/Proof/Recognition/SixSphere.lean` (generic Morse theory, moved out of `Hopf/` on
2026-10-12)
turns it into a homeomorphism.

The proof is the one of `W4W1/WorldCircuitCoreB.lean` with the concrete zero center replaced
by the carrier's zero member.
-/

open scoped Topology ContinuousMap ContDiff Manifold

open Center.Native

universe v

namespace Center.CarrierData

variable (C : Center.CarrierData)

/-- Given simple connectivity, the zero member admits a sphere map realizing its top class and
lifting relative disks through dimension six (the paper's Hurewicz–Whitehead step). -/
theorem exists_sphereMap_with_relativeDiskLifting
    (hsc : SimplyConnectedSpace (C.Space 0)) (x : C.Space 0) :
    ∃ f : C(SphereCube.Sphere 6, C.Space 0),
      f (SphereCube.point 6) = x ∧
      SingularMayerVietoris.singularHomologyMap f 6
        (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 6)) =
          C.homologySixEquiv.symm 1 ∧
      Function.Bijective (SingularMayerVietoris.singularHomologyMap f 6) ∧
      Function.Bijective (SixthHurewicz.homotopyMap f (SphereCube.point 6)) ∧
      FiniteCells.RelativeDiskLifting f 6 := by
  let := hsc
  have hM : ∀ k, 0 < k → k < 6 → ∀ y : C.Space 0, Subsingleton (π_ k (C.Space 0) y) := by
    intro k hk hk6 y
    by_cases hk1 : k = 1
    · subst k
      exact (HomotopyGroup.pi1EquivFundamentalGroup).injective.subsingleton
    · exact Hurewicz.pi_subsingleton_of_homology_vanishing y 6
        (fun j hj hj6 => C.homology_subsingleton j (by omega) hj6) k (by omega) hk6
  obtain ⟨f, hpoint, hclass, hH6, hpi6⟩ :=
    SixthHurewicz.exists_sphereMap_of_homologySixEquiv
      (fun k hk hk6 y => hM k (by omega) hk6 y) x C.homologySixEquiv
  let : SimplyConnectedSpace (SphereCube.Sphere 6) := EuclideanSphere.simplyConnectedSpace 4
  have hS : ∀ k, 0 < k → k < 6 → ∀ y : SphereCube.Sphere 6,
      Subsingleton (π_ k (SphereCube.Sphere 6) y) := by
    intro k hk hk6 y
    by_cases hk1 : k = 1
    · subst k
      exact (HomotopyGroup.pi1EquivFundamentalGroup).injective.subsingleton
    · exact Hurewicz.sphere_pi_subsingleton_of_lt 6 k (by omega) hk6 y
  exact ⟨f, hpoint, hclass, hH6, hpi6,
    TopCellLifting.relativeDiskLifting_of_pi_vanishing_of_surjective
      f (SphereCube.point 6) hS hM hpi6.2⟩

/-- A simply connected zero member is homeomorphic to the six-sphere (the paper's Prop. 4.12
in topological form). -/
theorem w1_zero_of_simplyConnected (hsc : SimplyConnectedSpace (C.Space 0)) :
    W1 (C.Space 0) := by
  let := hsc
  let x : C.Space 0 := Classical.choice inferInstance
  obtain ⟨f, _hpoint, _hclass, hH6, _hpi6, hLift⟩ :=
    C.exists_sphereMap_with_relativeDiskLifting hsc x
  have hBuilt : FiniteCells.Built 6 (C.Space 0) := by
    simpa only [C.finrank_model] using
      (MorseCells.built_of_compact_smooth_manifold (E := C.Model) (M := C.Space 0))
  obtain ⟨g, hfg⟩ := FiniteCells.mapsLift_of_built f hLift hBuilt
    (ContinuousMap.id (C.Space 0))
  have hgf := Hurewicz.right_inverse_is_left_inverse (m := 4) f g hH6.1 hfg
  let h : SphereCube.Sphere 6 ≃ₕ C.Space 0 :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg }
  exact homeomorphic_sixSphere_of_homotopySixSphere C.Model (C.Space 0) C.finrank_model h.symm

/-- Simple connectivity of any member forces zero framing and supplies the recognition
hypothesis: `π₁(X_ℓ) = 1 → X_ℓ ≃ₜ S⁶`. -/
theorem w1_of_simplyConnected (ℓ : ℤ) (hsc : SimplyConnectedSpace (C.Space ℓ)) :
    W1 (C.Space ℓ) := by
  obtain rfl : ℓ = 0 := C.ell_eq_zero_of_simplyConnected ℓ hsc
  exact C.w1_zero_of_simplyConnected hsc

/-- The six arrows of the circuit for an arbitrary carrier, with world 2 read as simple
connectivity of `X_ℓ` together with any condition `Q ℓ` that holds at zero framing: `W3 → W2`
through the zero member, `W2 → W1` through the recognition theorem, `W1 → W2` and `W2 → W3`
through the residual character (`π₁(X_ℓ) = 1 → ℓ = 0`). -/
theorem circuit_of_zero_condition (Q : ℤ → Prop) (hQ : Q 0) (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧
    (W3 ℓ → SimplyConnectedSpace (C.Space ℓ) ∧ Q ℓ) ∧
    ((SimplyConnectedSpace (C.Space ℓ) ∧ Q ℓ) → W1 (C.Space ℓ)) ∧
    (W1 (C.Space ℓ) → SimplyConnectedSpace (C.Space ℓ) ∧ Q ℓ) ∧
    ((SimplyConnectedSpace (C.Space ℓ) ∧ Q ℓ) → W3 ℓ) ∧
    (W3 ℓ → W4 ℓ) := by
  refine ⟨w4_to_w3 ℓ, ?_, fun h => C.w1_of_simplyConnected ℓ h.1, ?_, ?_, w3_to_w4 ℓ⟩
  · intro h
    obtain rfl : ℓ = 0 := (w3_iff ℓ).mp h
    exact ⟨C.simplyConnected_zero, hQ⟩
  · intro h
    have hsc := simplyConnectedSpace_of_w1 h
    obtain rfl : ℓ = 0 := C.ell_eq_zero_of_simplyConnected ℓ hsc
    exact ⟨hsc, hQ⟩
  · intro h
    exact (w3_iff ℓ).mpr (C.ell_eq_zero_of_simplyConnected ℓ h.1)

/-- Simple connectivity of `X_ℓ` together with a condition holding at zero framing is
equivalent to `ℓ = 0`. -/
theorem simplyConnected_and_iff_zero (Q : ℤ → Prop) (hQ : Q 0) (ℓ : ℤ) :
    (SimplyConnectedSpace (C.Space ℓ) ∧ Q ℓ) ↔ ℓ = 0 :=
  ⟨fun h => C.ell_eq_zero_of_simplyConnected ℓ h.1,
    fun h => by subst h; exact ⟨C.simplyConnected_zero, hQ⟩⟩

end Center.CarrierData

namespace Center.Carrier

variable (C : Center.Carrier.{v})

/-- `W2 → W1`: simple connectivity forces zero framing and supplies the recognition
hypothesis. -/
theorem w2_to_w1 (ℓ : ℤ) : W2 (C.Space ℓ) C.page → W1 (C.Space ℓ) :=
  fun hW2 => C.toCarrierData.w1_of_simplyConnected ℓ hW2.1

/-- The six directed arrows of the circuit for an arbitrary carrier (one page). -/
theorem threeStepCircuit (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧
    (W3 ℓ → W2 (C.Space ℓ) C.page) ∧
    (W2 (C.Space ℓ) C.page → W1 (C.Space ℓ)) ∧
    (W1 (C.Space ℓ) → W2 (C.Space ℓ) C.page) ∧
    (W2 (C.Space ℓ) C.page → W3 ℓ) ∧
    (W3 ℓ → W4 ℓ) :=
  ⟨w4_to_w3 ℓ, C.w3_to_w2 ℓ, C.w2_to_w1 ℓ, C.w1_to_w2 ℓ, C.w2_to_w3 ℓ, w3_to_w4 ℓ⟩

/-- The source member is homeomorphic to the six-sphere: `W4 0` holds, so the circuit gives
`W1 (Space 0)`. -/
theorem w1_zero : W1 (C.Space 0) :=
  (C.threeStepCircuit 0).2.2.1 ((C.threeStepCircuit 0).2.1 (w4_to_w3 0 ((w4_iff 0).mpr rfl)))

end Center.Carrier

namespace Center.FamilyCarrier

variable (C : Center.FamilyCarrier.{v})

/-- `W2 → W1` on the page of `X_ℓ`. -/
theorem w2_to_w1 (ℓ : ℤ) : C.W2 ℓ → W1 (C.Space ℓ) :=
  fun hW2 => C.toCarrierData.w1_of_simplyConnected ℓ hW2.1

/-- The six directed arrows of the circuit for a carrier with an `ℓ`-family of pages: the
paper's Theorem 1.1 with world 2 read on the page of `X_ℓ`. -/
theorem threeStepCircuit (ℓ : ℤ) :
    (W4 ℓ → W3 ℓ) ∧
    (W3 ℓ → C.W2 ℓ) ∧
    (C.W2 ℓ → W1 (C.Space ℓ)) ∧
    (W1 (C.Space ℓ) → C.W2 ℓ) ∧
    (C.W2 ℓ → W3 ℓ) ∧
    (W3 ℓ → W4 ℓ) :=
  ⟨w4_to_w3 ℓ, C.w3_to_w2 ℓ, C.w2_to_w1 ℓ, C.w1_to_w2 ℓ, C.w2_to_w3 ℓ, w3_to_w4 ℓ⟩

/-- The source member is homeomorphic to the six-sphere. -/
theorem w1_zero : W1 (C.Space 0) :=
  (C.threeStepCircuit 0).2.2.1 ((C.threeStepCircuit 0).2.1 (w4_to_w3 0 ((w4_iff 0).mpr rfl)))

/-- World 2 holds exactly for the source framing: for `ℓ ≠ 0` the member `X_ℓ` is not simply
connected (the residual character). -/
theorem w2_iff (ℓ : ℤ) : C.W2 ℓ ↔ ℓ = 0 :=
  ⟨fun h => C.ell_eq_zero_of_simplyConnected ℓ h.1, fun h => C.w3_to_w2 ℓ ((w3_iff ℓ).mpr h)⟩

end Center.FamilyCarrier
