/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Collar.Extension

/-!
# Unused lemma on extensions by the identity

The inverse of the extension of a homeomorphism by the identity, from
`Lib.Topology.Collar.Extension`; nothing uses it.  Moved here verbatim.
-/

noncomputable section

open Set Function Topology

namespace Collar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem extendHomeomorph_symm_apply (i : X → Y) (hi : IsOpenEmbedding i) (C : Set X)
    (hC : IsClosed (i '' C)) (φ : X ≃ₜ X) (hs : ∀ x, x ∉ C → φ x = x) (y : Y) :
    (extendHomeomorph i hi C hC φ hs).symm y = extendMap i hi φ.symm y :=
  rfl

end Collar

end
