/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterR1ZeroCompactKill
import W4W1.CenterR1ZeroCompactLift
import W4W1.CenterR1ZeroStalkCriterion

/-!
# Literal zero-centre `R¹` stalk comparison

This CHARGED module discharges the local lift and local kernel-killing hypotheses of the current
literal stalk criterion by compact/open product charts.  It therefore proves that the current
normalized map from the actual zero-centre `R¹` stalk to literal fibre `H¹` is an isomorphism.

The result is obtained from the filtered-colimit criterion; it does not assert a general proper
base-change theorem, a local-system theorem, or a spectral-sequence-page statement.
-/

noncomputable section

open TopologicalSpace Opposite CategoryTheory

namespace W4W1.CenterR1ZeroStalkIso

set_option warningAsError true
set_option autoImplicit false


open CenterRegularLocalProductZero
open CenterRegularOpenBallZero
open CenterZeroCompactSandwichMaps

/-- The literal current zero-centre `R¹` stalk-to-fibre comparison is an isomorphism at every
regular base point. -/
theorem r1StalkToFibreExtH1_isIso_actual
    (b : CenterR1ResolutionModel.regularOpen) :
    IsIso (CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1 b) := by
  apply CenterR1ZeroStalkCriterion.r1StalkToFibreExtH1_isIso b
  · intro c
    exact CenterR1ZeroCompactLift.exists_local_lift b c
  · intro U hb a ha
    refine ⟨openBallBase b U hb, openBallBase_le_U b U hb,
      center_mem_openBallBase b U hb, ?_⟩
    exact CenterR1ZeroCompactKill.evaluation_zero_implies_sourceRestriction_zero
      b U hb a ha

end W4W1.CenterR1ZeroStalkIso
