/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherLocalConstancy
import W4W1.CenterRegularPositiveCofinalEvaluation

/-!
# Unconditional regular-locus comparison in positive degree

This CHARGED production owner assembles two separately audited inputs. The regular cofinal product
chart supplies actual stalk-to-fibre base change, while the positive-degree compact-product
calculation supplies local constancy. Principal-cover descent therefore identifies the actual
restricted higher direct image with the geometric local system; this owner does not reprove either
input.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace W4W1.CenterRegularHigherComparisonActual

open W4W1.CenterRegularHigherComparison

set_option maxHeartbeats 1000000 in
/-- Both formerly explicit seams in the conditional comparison are discharged in every
positive degree. -/
theorem requiredRegularComparison (q : ℕ) : RequiredRegularComparison q where
  stalkToFibre_isIso :=
    W4W1.CenterRegularPositiveCofinalEvaluation.stalkToFibreExt_isIso_actual q
  section_isLocallyConstant :=
    W4W1.CenterRegularHigherLocalConstancy.section_isLocallyConstant q

/-- Actual restricted `R^(q+1)` is the geometric contragredient local system. -/
def comparisonHomActual (q : ℕ) :
    restrictedRPositive q ⟶ regularGeometricLocalSystem q :=
  comparisonHom q (requiredRegularComparison q)

theorem comparisonHomActual_isIso (q : ℕ) :
    IsIso (comparisonHomActual q) := by
  exact comparisonHom_isIso q (requiredRegularComparison q)

/-- Actual regular-locus `R²` comparison. -/
def comparisonHomTwo :
    restrictedRPositive 1 ⟶
      W4W1.CenterRegularHigherLocalSystem.regularGeometricH2LocalSystem :=
  comparisonHomActual 1

/-- Actual regular-locus `R³` comparison. -/
def comparisonHomThree :
    restrictedRPositive 2 ⟶
      W4W1.CenterRegularHigherLocalSystem.regularGeometricH3LocalSystem :=
  comparisonHomActual 2

theorem comparisonHomTwo_isIso : IsIso comparisonHomTwo := by
  exact comparisonHomActual_isIso 1

theorem comparisonHomThree_isIso : IsIso comparisonHomThree := by
  exact comparisonHomActual_isIso 2

end W4W1.CenterRegularHigherComparisonActual
