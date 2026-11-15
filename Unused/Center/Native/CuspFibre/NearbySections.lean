/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.NearbySections

/-!
# An unused restriction lemma of the native sector values

The value on a sector of a restricted section of the native direct image is the value of the
section (`nativeSectorValue_restrict`).  Moved verbatim from
`Center.Native.CuspFibre.NearbySections`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open _root_.Geometry.Toric.A2 (Sector Hco Hpull Zcoeff sectorFibreHomeo sectorProjection
  sectorCap sectorCofinalRetractions cap_open_locallyContractible canonicalFibreEvaluation
  canonicalFibreEvaluation_isIso singularSection canonicalFibreEvaluation_singularSection
  circuitMatrix Hpull_comp_apply sectorProjection_fibre)
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] nativeModelHypotheses HasDerivedCategory.standard

/-- The value of a restricted section is the value of the section. -/
theorem nativeSectorValue_restrict (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    {U V : Opens CompactBaseCat} (h : V ≤ U) (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U))
    (t : O.domain) (ht : sectorBase ℓ O hO t ∈ V) :
    nativeSectorValue ℓ O hO n ((nativeDirectImage ℓ n).obj.map (homOfLE h).op s) t ht =
      nativeSectorValue ℓ O hO n s t (h ht) := by
  unfold nativeSectorValue
  rw [TopCat.Presheaf.germ_res_apply]

end Center.Native.CuspFibre

end

#print axioms Center.Native.CuspFibre.nativeSectorValue_restrict
