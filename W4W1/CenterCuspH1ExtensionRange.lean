/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterH1CuspSpecialization
import W4W1.CenterRegularH1GlobalSectionsActual

/-!
# Degree-one extension range at the cusp

This CHARGED application owner compares the primitive degree-one character selected by global
sections on the regular center locus with the actual cusp specialization.  The primitive
character is fixed by cusp monodromy, so every integral multiple lies in the range of the honest
singular-cohomology pullback from the cusp filling.

This is a native specialization statement.  It does not identify cusp pullback with a
higher-direct-image stalk unit, extend a section of `R¹` across the cusp, compute whole-base
global sections or a Leray-page term, or construct a spectral sequence, convergence datum,
abutment, filtration, differential, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section



namespace W4W1.CenterCuspH1ExtensionRange

open W4W1.CenterH1CuspSpecialization
open W4W1.CenterRegularH1GlobalSectionsActual

/-- The primitive regular degree-one character is fixed by actual cusp monodromy. -/
theorem commonCharacterOne_cusp_fixed :
    cuspMonodromyOne.dualMap commonCharacterOne = commonCharacterOne := by
  apply LinearMap.ext
  intro a
  change commonCharacterOne (cuspMonodromyOne a) = commonCharacterOne a
  change PeriodFamily.FlatTorus.singularH1Equiv (cuspMonodromyOne a) 0 =
    PeriodFamily.FlatTorus.singularH1Equiv a 0
  unfold cuspMonodromyOne
  rw [ThreefoldHomology.BoundaryFirst.boundaryMonodromy_one_coordinates Option.none]
  simp [ThreefoldHomology.BoundaryFirst.latticeMonodromy,
    M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Every multiple of the regular primitive character is a cusp-monodromy invariant. -/
theorem smul_commonCharacterOne_mem_cusp_fixedSubmodule (z : ℤ) :
    z • commonCharacterOne ∈ cuspMonodromyOne.dualMap.fixedSubmodule := by
  change cuspMonodromyOne.dualMap (z • commonCharacterOne) = z • commonCharacterOne
  rw [map_smul, commonCharacterOne_cusp_fixed]

/-- Cusp extension imposes no divisibility condition on the regular primitive line: every
multiple belongs to the evaluated range of actual cusp-filling pullback. -/
theorem smul_commonCharacterOne_mem_evaluatedCuspPullback_range (z : ℤ) :
    z • commonCharacterOne ∈ LinearMap.range evaluatedCuspPullbackOne := by
  rw [evaluatedCuspPullbackOne_range]
  exact smul_commonCharacterOne_mem_cusp_fixedSubmodule z

end W4W1.CenterCuspH1ExtensionRange
