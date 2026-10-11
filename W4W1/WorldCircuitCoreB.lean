/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Hopf.Proof.Recognition
import W4W1.CenterResidualAssembly
import W4W1.CenterSphereCohomology
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Center.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Lib.Topology.Homotopy.RelativeDiskLifting
import W4W1.CenterTopology

/-!
# Core-B bridge from W2 to the topological W1 endpoint

This late charged adapter constructs a native sphere map, obtains its homotopy inverse by
finite-cell lifting on the native smooth zero center, and applies generic recognition directly
to that carrier with its existing atlas. The framing detector supplies the W2-to-W1 bridge.
The native smoothness receipt retains shared local geometry. The sphere-map input uses native
H6 computed from the native cover and fixed local attachment coordinates; lower homology still
comes through the canonical gluing comparison. No diffeomorphism, complex realization, or
lower-transfer assertion is proved here.
-/

open scoped Topology ContinuousMap ContDiff Manifold

namespace W4W1.WorldCircuit

/-- Given simple connectivity, the native zero center admits a sphere map realizing its
specified top class and lifting relative disks through dimension six.

Direct homology vanishing and homological Hurewicz give native pi2–pi5 at every
basepoint; simple connectivity supplies pi1. The generic generator construction
then gives one map with the specified point and top-class image and bijective
actual H6/pi6 maps. The sphere has the same lower homotopy vanishing, so the
generic disk-lifting theorem applies to the surjective half of this very pi6 map.
All five receipts concern the same map; no finished sphere recognition supplies it. -/
theorem exists_nativeSphereMap_with_relativeDiskLifting
    (hsc : SimplyConnectedSpace (CenterFamily.CenterSpace 0))
    (x : CenterFamily.CenterSpace 0) :
    ∃ f : C(SphereCube.Sphere 6, CenterFamily.CenterSpace 0),
      f (SphereCube.point 6) = x ∧
      SingularMayerVietoris.singularHomologyMap f 6
        (Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 6)) =
          CenterSphereCohomology.centerTopClass ∧
      Function.Bijective (SingularMayerVietoris.singularHomologyMap f 6) ∧
      Function.Bijective (SixthHurewicz.homotopyMap f (SphereCube.point 6)) ∧
      FiniteCells.RelativeDiskLifting f 6 := by
  let := hsc
  have hM : ∀ k, 0 < k → k < 6 → ∀ y : CenterFamily.CenterSpace 0,
      Subsingleton (π_ k (CenterFamily.CenterSpace 0) y) := by
    intro k hk hk6 y
    by_cases hk1 : k = 1
    · subst k
      exact (HomotopyGroup.pi1EquivFundamentalGroup).injective.subsingleton
    · exact Hurewicz.pi_subsingleton_of_homology_vanishing y 6
        (fun j hj hj6 => CenterSphereCohomology.centerHomology_subsingleton j (by omega) hj6)
        k (by omega) hk6
  obtain ⟨f, hpoint, hclass, hH6, hpi6⟩ :=
    SixthHurewicz.exists_sphereMap_of_homologySixEquiv
      (fun k hk hk6 y => hM k (by omega) hk6 y) x
      CenterSphereCohomology.centerHomologySixEquiv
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

/-- A simply connected native zero center has the topological sphere endpoint.

Choose the native sphere map furnished by direct homology. The existing native charts are real
smooth, and the native carrier is compact and Hausdorff, so the generic finite-cell theorem
applies directly to it. Lift the native identity to obtain a right inverse of that same map.
Its actual H6 injection gives a left inverse, hence a homotopy equivalence. Apply generic smooth
recognition directly to the native carrier using the inverse equivalence and native second
countability. No geometric receipt or final homeomorphism is transported through the original
carrier. The map uses the chosen native H6 generator and inherited lower-homology receipts;
no equality of the final homeomorphism with the intermediate homotopy equivalence,
diffeomorphism, or complex realization is asserted. -/
theorem centerSpace_zero_w1_of_simplyConnected
    (hsc : SimplyConnectedSpace (CenterFamily.CenterSpace 0)) :
    W1 (CenterFamily.CenterSpace 0) := by
  let := hsc
  let x : CenterFamily.CenterSpace 0 := Classical.choice inferInstance
  obtain ⟨f, _hpoint, _hclass, hH6, _hpi6, hLift⟩ :=
    exists_nativeSphereMap_with_relativeDiskLifting hsc x
  let : ChartedSpace (ℂ × ComplexPlane₂) (CenterFamily.CenterSpace 0) :=
    CenterFamily.chartedSpace 0
  let : IsManifold 𝓘(ℝ, ℂ × ComplexPlane₂) ∞ (CenterFamily.CenterSpace 0) :=
    CenterFamily.centerSpace_zero_isSmoothRealManifold
  have hBuilt : FiniteCells.Built 6 (CenterFamily.CenterSpace 0) := by
    simpa only [SpecialPeriods.Threefold.real_dimension] using
      (MorseCells.built_of_compact_smooth_manifold (E := ℂ × ComplexPlane₂)
        (M := CenterFamily.CenterSpace 0))
  obtain ⟨g, hfg⟩ := FiniteCells.mapsLift_of_built f hLift hBuilt
    (ContinuousMap.id (CenterFamily.CenterSpace 0))
  have hgf := Hurewicz.right_inverse_is_left_inverse (m := 4) f g hH6.1 hfg
  let h : SphereCube.Sphere 6 ≃ₕ CenterFamily.CenterSpace 0 :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg }
  exact homeomorphic_sixSphere_of_homotopySixSphere (ℂ × ComplexPlane₂)
    (CenterFamily.CenterSpace 0) SpecialPeriods.Threefold.real_dimension h.symm

/-- Simple connectivity in `W2` forces zero framing and supplies the native recognition
hypothesis, with the world statement unchanged. -/
theorem w2_to_w1 (ell : ℤ) (P : ThreeColumnPage.Data ℤ) :
    W2 (CenterFamily.CenterSpace ell) P → W1 (CenterFamily.CenterSpace ell) := by
  intro hW2
  have hell : ell = 0 :=
    CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected ell hW2.1
  subst ell
  exact centerSpace_zero_w1_of_simplyConnected hW2.1

end W4W1.WorldCircuit
