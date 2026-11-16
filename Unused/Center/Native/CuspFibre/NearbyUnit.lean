/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.NearbyUnit

/-!
# An unused value lemma of the native tube homeomorphism

The underlying point of the model tube homeomorphism is the cap inclusion of the native cap
equivalence (`modelTubeHomeo_val`), by definition.  Moved verbatim from
`Center.Native.CuspFibre.NearbyUnit`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre
open TopCat.Sheaf.OpenRestriction
attribute [local instance] HasDerivedCategory.standard
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] nativeModelHypotheses

theorem modelTubeHomeo_val (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) (p : _root_.Geometry.Toric.A2.TubeAt ε) :
    (modelTubeHomeo ℓ ε hε p).1 = toricCuspCap.capInclusion ℓ (nativeCapEquiv p.1) :=
  rfl

end Center.Native.CuspFibre

end

#print axioms Center.Native.CuspFibre.modelTubeHomeo_val
