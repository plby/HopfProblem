/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterCuspRadiusRestriction
import W4W1.CenterCuspH1RadiusComparison

/-!
# Restriction between actual degree-one cusp-radius sections

This CHARGED adapter transfers bijectivity of geometric cusp-radius restriction through the
completed actual regular-locus `R¹` comparison. Naturality of that comparison and its objectwise
bijectivity show that actual restricted `R¹` sections restrict bijectively between any nested
positive sufficiently small regular cusp discs. The same statement for the ambient
open-restriction target `j_*j^*R¹` is definitionally identical after recording the elementary
inclusion of ambient cusp coordinate discs.

This file proves restriction bijectivity only. It does not construct a cusp target-stalk
coordinate, compare the actual cusp open-unit with special-fibre pullback, extend a whole-base
section, compute `E₂^{0,1}`, or construct a spectral sequence, convergence datum, abutment,
differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspH1RadiusRestriction

open W4W1.CenterCuspH1RadiusComparison
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterCuspRadiusRestriction
open W4W1.CenterCuspRegularCoordinateDisc
open W4W1.CenterR1OpenRestriction
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherComparisonActual

/-- Nested radii give nested ambient cusp coordinate discs. -/
theorem cuspCoordinateDisc_mono {r' r : ℝ} (hrr : r' ≤ r) :
    cuspCoordinateDisc r' ≤ cuspCoordinateDisc r := by
  intro x hx
  exact ⟨hx.1, Metric.ball_subset_ball hrr hx.2⟩

/-- Restriction between actual degree-one regular cusp-radius sections is bijective. -/
theorem actualCuspRadiusRestriction_bijective
    {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      ((restrictedRPositive 0).obj.map
        (homOfLE (regularCuspCoordinateDisc_mono hrr)).op) := by
  apply (Function.Bijective.of_comp_iff'
    (comparisonOnCuspRadius_bijective r') _).mp
  change Function.Bijective
    (((restrictedRPositive 0).obj.map
      (homOfLE (regularCuspCoordinateDisc_mono hrr)).op ≫
        (comparisonHomActual 0).hom.app
          (op (regularCuspCoordinateDisc r'))).hom)
  rw [(comparisonHomActual 0).hom.naturality
    (homOfLE (regularCuspCoordinateDisc_mono hrr)).op]
  exact (cuspRadiusRestriction_bijective
    hr' hr hr'small hrsmall hrr).comp
      (comparisonOnCuspRadius_bijective r)

/-- Restriction between the corresponding actual `j_*j^*R¹` ambient cusp-radius sections is
bijective. -/
theorem cuspTargetRadiusRestriction_bijective
    {r' r : ℝ}
    (hr' : 0 < r') (hr : 0 < r)
    (hr'small : r' ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none)
    (hrr : r' ≤ r) :
    Function.Bijective
      (JStarR1.obj.map (homOfLE (cuspCoordinateDisc_mono hrr)).op) := by
  exact actualCuspRadiusRestriction_bijective hr' hr hr'small hrsmall hrr

end W4W1.CenterCuspH1RadiusRestriction
