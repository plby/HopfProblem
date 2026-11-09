/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.PeriodConvention
import Center.Native.HomologyTopology

/-!
# The native marking data of the homology receipts

The regular open `B° ⊆ B = ℍ/Γ ∪ {cusp}` of the native projection, its three punctures, the
marked base point and the marked traversal group, and the inverse images of open sets of the
base in the zero member `X₀`, as used by the Leray page of the projection `X₀ → B`
(textbook P018b).
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native

namespace Center.Native.Homology

/-- The marked base point `z ∈ ℍ°` of the regular locus, chosen from its nonemptiness. -/
def nativeMarkingBasepoint : regularLocus :=
  Classical.choice (show Nonempty regularLocus from ⟨Classical.choose PeriodConvention.native_surface_supplier.2.2.2.2.2.1, Classical.choose_spec PeriodConvention.native_surface_supplier.2.2.2.2.2.1⟩)

end Center.Native.Homology
