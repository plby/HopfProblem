/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspRadiusSections

/-!
# Restriction between geometric degree-one cusp-radius sections

This CHARGED owner removes the remaining choice-dependence in the geometric cusp-radius
calculation. For two nested positive sufficiently small cusp coordinate discs, a deck translate
carries the smaller canonical lifted base into the distinguished component over the larger disc.
A path and the computed cyclic component stabilizer show that this translating deck word
centralizes the primitive peripheral word. The generic cyclic-component restriction theorem then
proves that restriction of geometric degree-one local-system sections is bijective.

This file concerns only the representation-defined geometric local system. It does not transfer
the result through the actual regular `R¹` comparison, construct a cusp target-stalk coordinate,
compare an open-restriction unit with special-fibre pullback, extend a whole-base section, compute
`E₂^{0,1}`, or construct a spectral sequence, convergence datum, abutment, differential,
filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace Topology


namespace W4W1.CenterCuspRadiusRestriction

open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusSections
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleRegularQuotientChartedSpace
  W4W1.CenterRegularHigherLocalSystem.regularCohomologyAction

/-- The exponent of the first free generator detects that a conjugate of the primitive
peripheral word lying in its cyclic subgroup is the peripheral word itself. -/
theorem conjugate_cuspPeripheralWord_eq_self_of_mem_zpowers
    (g : FreeGroup Bool)
    (hmem : g * cuspPeripheralWord * g⁻¹ ∈ Subgroup.zpowers cuspPeripheralWord) :
    g * cuspPeripheralWord * g⁻¹ = cuspPeripheralWord := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hexp := congrArg
    (fun w : FreeGroup Bool ↦ (FreeGroup.generatorExponent Bool.false w).toAdd) hk
  have hkone : k = 1 := by
    simpa [cuspPeripheralWord, FreeGroup.generatorExponent] using hexp
  simpa [hkone] using hk.symm

/-- The deck coordinate carrying a smaller canonical cusp-radius base into the distinguished
component over a larger radius centralizes the peripheral word. -/
theorem exists_commuting_component_transport
    {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    ∃ (g : FreeGroup Bool) (c : CuspRadiusLiftedOpen r),
      c ∈ (cuspRadiusCyclicComponentData r hr hrsmall).component ∧
      (⟨(cuspRadiusBase r' hr').1,
          regularCuspCoordinateDisc_mono hrr (cuspRadiusBase r' hr').2⟩ :
          CuspRadiusLiftedOpen r) =
        PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
          CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
            (regularCuspCoordinateDisc r) g c ∧
      Commute cuspPeripheralWord g := by
  let DU := cuspRadiusCyclicComponentData r' hr' hr'small
  let DV := cuspRadiusCyclicComponentData r hr hrsmall
  let z : CuspRadiusLiftedOpen r :=
    ⟨DU.base.1, regularCuspCoordinateDisc_mono hrr DU.base.2⟩
  obtain ⟨h, hh⟩ :=
    PrincipalCoverLocalSystem.CyclicComponentData.exists_translate_mem_connectedComponent
      (p := CenterCuspRadiusSections.coverProjection)
      (hp := CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap)
      (regularCuspCoordinateDisc_pathConnectedSpace hr hrsmall) DV.base z
  let c : CuspRadiusLiftedOpen r :=
    PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
      CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) h z
  have hc : c ∈ DV.component := by
    change c ∈ connectedComponent DV.base
    exact hh
  let g : FreeGroup Bool := h⁻¹
  have hbase : z = PrincipalCoverLocalSystem.liftedAction
      CenterCuspRadiusSections.coverProjection
      CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
      (regularCuspCoordinateDisc r) g c := by
    apply Subtype.ext
    simp [c, g, PrincipalCoverLocalSystem.liftedAction]
  have hsmall :
      PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
          CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
          (regularCuspCoordinateDisc r')
          cuspPeripheralWord DU.base ∈ connectedComponent DU.base := by
    exact DU.generator_base_mem
  let _ := cuspRadiusLiftedOpen_locallyPathConnectedSpace r'
  rw [← pathComponent_eq_connectedComponent DU.base, mem_pathComponent_iff] at hsmall
  obtain ⟨Γ⟩ := hsmall
  let ΓV : Path z
      (PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
        CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r)
        cuspPeripheralWord z) := by
    let P := Γ.map
      (PrincipalCoverLocalSystem.liftedInclusion CenterCuspRadiusSections.coverProjection
        (regularCuspCoordinateDisc_mono hrr)).continuous
    exact P.cast (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl)
  let T := PrincipalCoverLocalSystem.liftedActionHomeomorph
    CenterCuspRadiusSections.coverProjection
    CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
    (regularCuspCoordinateDisc r) h
  let ΓT := ΓV.map T.continuous
  have hsource : c = T z := rfl
  let d : CuspRadiusLiftedOpen r :=
    PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
      CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
      (regularCuspCoordinateDisc r)
      (h * cuspPeripheralWord * h⁻¹) c
  have htarget : d = T
      (PrincipalCoverLocalSystem.liftedAction CenterCuspRadiusSections.coverProjection
        CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc r) cuspPeripheralWord z) := by
    apply Subtype.ext
    change (h * cuspPeripheralWord * h⁻¹) • (h • z.1) =
      h • (cuspPeripheralWord • z.1)
    simp [mul_smul, mul_assoc]
  let Pcd : Path c d := ΓT.cast hsource htarget
  have hdcc : d ∈ connectedComponent c :=
    pathComponent_subset_component c ⟨Pcd⟩
  have hcomponent : connectedComponent c = connectedComponent DV.base := by
    exact (connectedComponent_eq hc).symm
  have hd : d ∈ DV.component := by
    change d ∈ connectedComponent DV.base
    rw [← hcomponent]
    exact hdcc
  have hpow : ∃ k : ℤ,
      h * cuspPeripheralWord * h⁻¹ = cuspPeripheralWord ^ k := by
    exact DV.overlap_cyclic (h * cuspPeripheralWord * h⁻¹) c d hc hd rfl
  have hmem : h * cuspPeripheralWord * h⁻¹ ∈
      Subgroup.zpowers cuspPeripheralWord := by
    obtain ⟨k, hk⟩ := hpow
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, hk.symm⟩
  have hconj := conjugate_cuspPeripheralWord_eq_self_of_mem_zpowers h hmem
  have hhcomm : Commute h cuspPeripheralWord := by
    have hmul := congrArg (fun q : FreeGroup Bool ↦ q * h) hconj
    exact (by simpa [mul_assoc] using hmul :
      h * cuspPeripheralWord = cuspPeripheralWord * h)
  exact ⟨g, c, hc, hbase, hhcomm.inv_left.symm⟩

/-- Restriction from a larger positive small cusp radius to a smaller one is bijective on
geometric degree-one local-system sections. -/
theorem cuspRadiusRestriction_bijective
    {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      (PrincipalCoverLocalSystem.restrict
        (M := Module.Dual ℤ (FibreHomology 1)) CenterCuspRadiusSections.coverProjection
        CenterCuspRadiusSections.coverProjection_isQuotientCoveringMap
        (regularCuspCoordinateDisc_mono hrr)) := by
  obtain ⟨g, c, hc, hbase, hg⟩ :=
    exists_commuting_component_transport hr' hr hr'small hrsmall hrr
  exact
    (cuspRadiusCyclicComponentData r' hr' hr'small).restrict_bijective_of_commuting_component_transport
      (cuspRadiusCyclicComponentData r hr hrsmall)
      (regularCuspCoordinateDisc_mono hrr) cuspPeripheralInvariantAddSubgroup
      mem_cuspPeripheralInvariantAddSubgroup_iff g c hc hbase hg

end W4W1.CenterCuspRadiusRestriction
