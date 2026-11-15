/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.ForwardMiddle

/-!
# An unused lemma on the germs of nearby sections

The germ at a point `y` of a nearby global section of `j_* L_b` is the integer germ of its
coordinate (`germ_eq_nearbyIntegerGerm`).  Moved verbatim from `Center.Native.ForwardMiddle`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native

universe u v w

namespace Center.Native.ForwardPage

/-- The germ at `y` of a nearby global section is the integer germ of its coordinate. -/
private theorem germ_eq_nearbyIntegerGerm (ℓ : ℤ) (i : Fin 3) (y : CompactBase)
    (x : ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ (i.val + 1))).obj.obj (op ⊤)) :
    ((TopCat.Sheaf.OpenRestriction.nearbyExtension regularOpen).obj (directImage ℓ (i.val + 1))).presheaf.germ
      ⊤ y (by trivial) x = nearbyIntegerGerm ℓ i y (nearbyGlobalCoordinate ℓ i x) := by
  unfold nearbyIntegerGerm
  rw [AddEquiv.symm_apply_apply]

#print axioms germ_eq_nearbyIntegerGerm

end Center.Native.ForwardPage

end
