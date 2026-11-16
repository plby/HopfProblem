/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.NearbyChart

/-!
# Unused value lemmas of the native cusp chart

The underlying points of the preimage homeomorphism of the native cusp chart
(`cuspPreimageHomeo_val`) and of its total homeomorphism (`cuspChart_total_val`), and its base
map (`cuspChart_base`), all by definition.  Moved verbatim from
`Center.Native.CuspFibre.NearbyChart`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open ToricCap
attribute [local instance] nativeModelHypotheses

theorem cuspPreimageHomeo_val (ℓ : ℤ) (c : {c : ToricCap.Cap // capHeight c ∈ (cuspDomain : Set ℂ)}) :
    (cuspPreimageHomeo ℓ c).1 = toricCuspCap.capInclusion ℓ c.1 :=
  rfl

theorem cuspChart_total_val (ℓ : ℤ)
    (x : (Opens.map (TopCat.ofHom _root_.Geometry.Toric.A2.q)).obj cuspDomain) :
    ((cuspChart ℓ).total x).1 = toricCuspCap.capInclusion ℓ (nativeCapEquiv x.1) :=
  rfl

theorem cuspChart_base (ℓ : ℤ) (d : cuspDomain) : (cuspChart ℓ).base d = discBase d := rfl

end Center.Native.CuspFibre

end

#print axioms Center.Native.CuspFibre.cuspPreimageHomeo_val
#print axioms Center.Native.CuspFibre.cuspChart_total_val
#print axioms Center.Native.CuspFibre.cuspChart_base
