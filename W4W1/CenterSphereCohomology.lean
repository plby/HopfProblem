/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.AlgebraicTopology.SingularCochains.Vanishing
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Mathlib.Geometry.Manifold.Metrizable
import Hopf.Proof.LCP.IntegralHomology
import Hopf.Proof.Recognition
import W4W1.CenterPageEntrance
import W4W1.CenterTopology
import W4W1.Worlds
import W4W1.CenterChargedAssembly
import Lib.LinearAlgebra.ColumnKernel
import Lib.LinearAlgebra.CyclicKernel

/-!
# Low-degree integral cohomology of the zero center

This CHARGED adapter applies the local universal coefficient theorem directly to the literal
zero-center carrier's integral homology receipts. It uses the native charted-space topology and
the canonical
positive-degree constant-sheaf comparison to prove vanishing for the actual integral coefficient
sheaf used by `CenterPageEntrance`.

The degree-one calculation uses projectivity of the carrier's zeroth homology; degrees two through
five use adjacent homology vanishing. The sphere helper receipts are retained separately and are
not inputs to the Center calculation. The final receipts expose degree-one through degree-four
cohomology vanishing without using sphere recognition. This file constructs
no spectral sequence, convergence map, abutment identification, differential, lower page, or world
arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory TopologicalSpace

namespace W4W1.CenterSphereCohomology

/-- The literal small integral coefficient object used by the center's constant sheaf. -/
abbrev IntegralCoefficients : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (ULift.{0} ℤ)

/-- Native integral singular cohomology of the literal zero-center carrier. -/
abbrev CenterIntegralSingularCohomology (n : ℕ) :=
  (AlgebraicTopology.SingularCochains.complex
    (CenterFamily.CenterSpace 0) IntegralCoefficients).homology n

/-- Ext-defined cohomology of the actual integral coefficient sheaf on the zero center. -/
abbrev CenterIntegralCohomology (n : ℕ) :=
  CategoryTheory.Sheaf.H.{0} (CenterPageEntrance.integralCoefficients 0) n

/-- Integral singular cohomology of the standard six-sphere vanishes in degree one. -/
theorem sixSphere_integralSingularCohomology_one_subsingleton :
    Subsingleton
      ((AlgebraicTopology.SingularCochains.complex
        W4W1.SixSphere IntegralCoefficients).homology 1) := by
  let hfree : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains W4W1.SixSphere).homology 0) := by
    exact Module.Free.of_equiv SixSphereHomology.homologyZeroEquiv.symm
  let hprojective : Module.Projective ℤ
      ((AlgebraicTopology.SingularCochains.chains W4W1.SixSphere).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact
    @AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_projective_of_homology
      W4W1.SixSphere inferInstance 0 hprojective
      (SixSphereHomology.homology_subsingleton 1 (by decide) (by decide))

/-- Integral singular cohomology of the standard six-sphere vanishes in degrees two through
five. -/
theorem sixSphere_integralSingularCohomology_subsingleton
    (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n < 6) :
    Subsingleton
      ((AlgebraicTopology.SingularCochains.complex
        W4W1.SixSphere IntegralCoefficients).homology n) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hn2)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  apply AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_adjacent_homology
  · exact SixSphereHomology.homology_subsingleton q (by omega) (by omega)
  · exact SixSphereHomology.homology_subsingleton (q + 1) (by omega) (by omega)

/-- Native degree-zero integral homology via the augmentation: the native full cover is
path connected, so the existing FREE augmentation equivalence sends each point class to one.
Textbook: CENTER_NATIVE_H0_TEXTBOOK.md, native cover and explicit inverse (H0N1–H0N8). -/
def centerHomologyZeroEquiv :
    ((AlgebraicTopology.SingularCochains.chains (CenterFamily.CenterSpace 0)).homology 0) ≃ₗ[ℤ] ℤ := by
  let _ : PathConnectedSpace (CenterFamily.CenterSpace 0) := by
    apply pathConnectedSpace_iff_univ.mpr
    have h := CenterChargedAssembly.partialPatch_isPathConnected 0 Finset.univ
    rw [CenterChargedAssembly.partialPatch_univ] at h
    exact h
  exact SingularHomology.connectedHomologyZeroEquiv (CenterFamily.CenterSpace 0)

/- Canonical source: CENTER_NATIVE_H6_LOCAL_ELIMINATION_TEXTBOOK.md, LE1–LE8,
equations (14)–(16). The native connecting map and actual local bridge product identify H6
with the local regular-attachment kernel. Grouping and the invertible elliptic column give
the fixed cusp coordinate. The forward value is the cusp coordinate of the bridged native
connecting class; its inverse has grouped pair (a, -e.symm (f a)), with a the inverse cusp
coordinate. The same local bridges recover its native connecting coordinates. -/

open ThreefoldHomology.TopDegree W4W1.CenterChargedAssembly in
/-- Native degree-six homology from the native cover and fixed local attachment coordinates. -/
def centerHomologySixEquiv :
    (SingularMayerVietoris.SingularHomology (CenterFamily.CenterSpace 0) 6) ≃ₗ[ℤ] ℤ :=
  (nativeZeroConnectingRegularKernelEquiv.trans
    nativeZeroRegularKernelOldCoordinatesEquiv).trans
    ((groupedAttachmentKernelEquiv.trans
      (LinearMap.kerEquivOfColumnIso groupedAttachmentFifth
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToRegularFamily Option.none) 5)
        ellipticAttachmentFifthEquiv groupedAttachmentFifth_columnIso)).trans
      (overlapFifthEquiv Option.none))

/-- The native top class chosen by the fixed cusp coordinate (LE9). -/
def centerTopClass :
    SingularMayerVietoris.SingularHomology (CenterFamily.CenterSpace 0) 6 :=
  centerHomologySixEquiv.symm 1

/-- The chosen native top class maps to one. -/
theorem centerHomologySixEquiv_topClass :
    centerHomologySixEquiv centerTopClass = 1 :=
  centerHomologySixEquiv.apply_symm_apply 1

/-- Every native degree-six class is the indicated integer multiple of the top class. -/
theorem eq_smul_centerTopClass
    (a : SingularMayerVietoris.SingularHomology (CenterFamily.CenterSpace 0) 6) :
    a = centerHomologySixEquiv a • centerTopClass :=
  eq_equiv_smul_generator centerHomologySixEquiv a

/-- Use direct native H5 and H4 vanishing; retain the original H1–H3 receipts through
the local-construction comparison. -/
theorem centerHomology_subsingleton (k : ℕ) (hk0 : 0 < k) (hk6 : k < 6) :
    Subsingleton
      ((AlgebraicTopology.SingularCochains.chains (CenterFamily.CenterSpace 0)).homology k) := by
  by_cases hk5 : k = 5
  · subst k
    exact CenterChargedAssembly.nativeZeroHomologyFive_subsingleton
  · by_cases hk4 : k = 4
    · subst k
      exact CenterChargedAssembly.nativeZeroHomologyFour_subsingleton
    · have hk3 : k ≤ 3 := by omega
      let _ : Subsingleton
          (SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space k) := by
        interval_cases k
        · exact SpecialPeriods.Threefold.LowDegrees.singularH1_subsingleton
        · exact ThreefoldHomology.SecondDegree.homologyTwo_subsingleton
        · exact ThreefoldHomology.ThirdDegree.homologyThree_subsingleton
      exact (SingularHomology.homeomorphHomologyEquiv
        CenterFamily.zeroComparison k).injective.subsingleton

/-- The zero center's zeroth and first homology receipts give native degree-one vanishing. -/
theorem centerIntegralSingularCohomology_one_subsingleton :
    Subsingleton (CenterIntegralSingularCohomology 1) := by
  let hfree : Module.Free ℤ
      ((AlgebraicTopology.SingularCochains.chains (CenterFamily.CenterSpace 0)).homology 0) :=
    Module.Free.of_equiv centerHomologyZeroEquiv.symm
  let hprojective : Module.Projective ℤ
      ((AlgebraicTopology.SingularCochains.chains (CenterFamily.CenterSpace 0)).homology 0) :=
    @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact
    @AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_projective_of_homology
      (CenterFamily.CenterSpace 0) inferInstance 0 hprojective
      (centerHomology_subsingleton 1 (by decide) (by decide))

/-- Adjacent homology vanishing on the actual zero center gives native cohomology vanishing. -/
theorem centerIntegralSingularCohomology_subsingleton
    (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n < 6) :
    Subsingleton (CenterIntegralSingularCohomology n) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hn2)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  apply AlgebraicTopology.SingularCochains.uliftIntCohomology_subsingleton_of_adjacent_homology
  · exact centerHomology_subsingleton q (by omega) (by omega)
  · exact centerHomology_subsingleton (q + 1) (by omega) (by omega)

/-- Ext-defined cohomology of the actual center coefficient sheaf vanishes in degrees two through
five. -/
theorem centerIntegralCohomology_subsingleton
    (n : ℕ) (hn2 : 2 ≤ n) (hn6 : n < 6) :
    Subsingleton (CenterIntegralCohomology n) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) hn2)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  let _ := CenterFamily.chartedSpace 0
  let _ : MetrizableSpace (CenterFamily.CenterSpace 0) :=
    Manifold.metrizableSpace (modelWithCornersSelf ℝ (ℂ × ComplexPlane₂)) _
  let _ : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) :=
    normedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂)
  let _ : StronglyLocallyContractibleSpace (CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let hLC : LocallyContractibleSpace (CenterFamily.CenterSpace 0) :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (CenterFamily.CenterSpace 0) IntegralCoefficients hLC q).mpr
      (centerIntegralSingularCohomology_subsingleton (q + 1) (by omega) (by omega))

/-- The actual zero-center integral coefficient sheaf has vanishing degree-one cohomology. -/
theorem centerH1_subsingleton :
    Subsingleton (CenterIntegralCohomology 1) := by
  let _ := CenterFamily.chartedSpace 0
  let _ : MetrizableSpace (CenterFamily.CenterSpace 0) :=
    Manifold.metrizableSpace (modelWithCornersSelf ℝ (ℂ × ComplexPlane₂)) _
  let _ : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) :=
    normedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂)
  let _ : StronglyLocallyContractibleSpace (CenterFamily.CenterSpace 0) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  let hLC : LocallyContractibleSpace (CenterFamily.CenterSpace 0) :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (CenterFamily.CenterSpace 0) IntegralCoefficients hLC 0).mpr
      centerIntegralSingularCohomology_one_subsingleton

/-- The actual zero-center integral coefficient sheaf has vanishing degree-two cohomology. -/
theorem centerH2_subsingleton :
    Subsingleton (CenterIntegralCohomology 2) :=
  centerIntegralCohomology_subsingleton 2 (by decide) (by decide)

/-- The actual zero-center integral coefficient sheaf has vanishing degree-three cohomology. -/
theorem centerH3_subsingleton :
    Subsingleton (CenterIntegralCohomology 3) :=
  centerIntegralCohomology_subsingleton 3 (by decide) (by decide)

/-- The actual zero-center integral coefficient sheaf has vanishing degree-four cohomology. -/
theorem centerH4_subsingleton :
    Subsingleton (CenterIntegralCohomology 4) :=
  centerIntegralCohomology_subsingleton 4 (by decide) (by decide)

/-- Paired low-degree receipt for a future actual Leray convergence consumer. -/
theorem centerH2H3_subsingleton :
    Subsingleton (CenterIntegralCohomology 2) ∧
      Subsingleton (CenterIntegralCohomology 3) :=
  ⟨centerH2_subsingleton, centerH3_subsingleton⟩

/-- Combined abutment-vanishing receipt in the three low degrees needed by the three-column
spectral-sequence transfer. -/
theorem centerH1H2H3_subsingleton :
    Subsingleton (CenterIntegralCohomology 1) ∧
      Subsingleton (CenterIntegralCohomology 2) ∧
        Subsingleton (CenterIntegralCohomology 3) :=
  ⟨centerH1_subsingleton, centerH2_subsingleton, centerH3_subsingleton⟩

/-- Combined abutment-vanishing receipt in the four degrees needed to transport all three
alternating outer coordinates. -/
theorem centerH1H2H3H4_subsingleton :
    Subsingleton (CenterIntegralCohomology 1) ∧
      Subsingleton (CenterIntegralCohomology 2) ∧
        Subsingleton (CenterIntegralCohomology 3) ∧
          Subsingleton (CenterIntegralCohomology 4) :=
  ⟨centerH1_subsingleton, centerH2_subsingleton, centerH3_subsingleton, centerH4_subsingleton⟩

end W4W1.CenterSphereCohomology
