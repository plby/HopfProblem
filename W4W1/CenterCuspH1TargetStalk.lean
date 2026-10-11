/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.CofinalNeighborhoodEvaluation
import W4W1.CenterCuspH1RadiusRestriction

/-!
# The actual degree-one open-restriction target stalk at the cusp

This CHARGED adapter represents the cusp stalk of the actual open-restriction target
`j_*j^*R¹` by sections on any fixed positive sufficiently small cusp coordinate disc. Every
cusp neighborhood contains a still smaller coordinate disc, and the completed radius-restriction
theorem makes restriction from the fixed disc bijective. The generic cofinal-restriction lemma
therefore makes its germ map an isomorphism. Composing the inverse germ coordinate with the
objectwise radius calculation identifies the target stalk with native cusp-monodromy invariants
and with actual cusp-filling degree-one cohomology.

This file computes only the target stalk. It does not compare the actual cusp open-unit with
special-fibre pullback, prove that unit mono or iso, extend a whole-base section, compute
`E₂^{0,1}`, or construct a spectral sequence, convergence datum, abutment, differential,
filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspH1TargetStalk

open W4W1.CenterCuspH1RadiusComparison
open W4W1.CenterCuspH1RadiusRestriction
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterH1CuspSpecialization
open W4W1.CenterR1OpenRestriction

/-- Germs from any fixed positive small cusp coordinate disc represent the target cusp stalk. -/
theorem cuspTargetRadiusGerm_isIso
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    IsIso (JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
      (cuspPoint_mem_cuspCoordinateDisc hr)) := by
  apply TopCat.Presheaf.germ_isIso_of_cofinal_restriction
  intro V hcV
  obtain ⟨s, hs, hsmax, hsV⟩ := exists_cuspCoordinateDisc_subset V hcV
  let t := min s r
  have ht : 0 < t := lt_min hs hr
  have hts : t ≤ s := min_le_left _ _
  have htr : t ≤ r := min_le_right _ _
  refine ⟨cuspCoordinateDisc t,
    (cuspCoordinateDisc_mono hts).trans hsV,
    cuspPoint_mem_cuspCoordinateDisc ht,
    cuspCoordinateDisc_mono htr, ?_⟩
  exact cuspTargetRadiusRestriction_bijective ht hr
    (hts.trans hsmax.le) hrsmall htr

/-- The germ map from a fixed positive small cusp radius as an additive equivalence. -/
def cuspTargetRadiusGermEquiv
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    CuspTargetRadiusSections r ≃+
      ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type) := by
  letI := cuspTargetRadiusGerm_isIso r hr hrsmall
  exact (asIso (JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
    (cuspPoint_mem_cuspCoordinateDisc hr))).addCommGroupIsoToAddEquiv

/-- The target cusp stalk in native cusp-monodromy invariant coordinates. -/
def cuspTargetStalkEquivNativeInvariant
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type) ≃+
      NativeCuspInvariant :=
  (cuspTargetRadiusGermEquiv r hr hrsmall).symm.trans
    (AddEquiv.ofBijective (cuspTargetRadiusEvaluation r hr hrsmall)
      (cuspTargetRadiusEvaluation_bijective r hr hrsmall))

/-- In the target-stalk coordinate, a radius germ is evaluated by the existing native
cusp-invariant radius coordinate. -/
theorem cuspTargetStalkEquivNativeInvariant_germ
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (s : CuspTargetRadiusSections r) :
    cuspTargetStalkEquivNativeInvariant r hr hrsmall
        (JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s) =
      cuspTargetRadiusEvaluation r hr hrsmall s := by
  have hgerm :
      JStarR1.presheaf.germ (cuspCoordinateDisc r) cuspPoint
          (cuspPoint_mem_cuspCoordinateDisc hr) s =
        cuspTargetRadiusGermEquiv r hr hrsmall s := rfl
  rw [hgerm]
  exact congrArg
    (AddEquiv.ofBijective (cuspTargetRadiusEvaluation r hr hrsmall)
      (cuspTargetRadiusEvaluation_bijective r hr hrsmall))
    ((cuspTargetRadiusGermEquiv r hr hrsmall).symm_apply_apply s)

/-- The target cusp stalk is additively equivalent to actual cusp-filling degree-one
cohomology. -/
def cuspTargetStalkEquivCuspCohomology
    (r : ℝ) (hr : 0 < r)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none) :
    ((TopCat.Presheaf.stalk (C := AddCommGrpCat) JStarR1.obj cuspPoint) : Type) ≃+
      CuspCohomologyOne :=
  (cuspTargetStalkEquivNativeInvariant r hr hrsmall).trans
    nativeCuspInvariantEquivCuspCohomology

end W4W1.CenterCuspH1TargetStalk
