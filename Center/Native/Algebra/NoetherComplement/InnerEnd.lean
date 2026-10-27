/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed
import Center.Native.Algebra.NoetherComplement.BaseData

/-!
# The Hausdorff open piece and its closed inner end

The open center `X°` is Hausdorff (the deck group acts freely and properly discontinuously), the
native cusp end `e` is an open embedding, and its inner half `e(MT × (0, 1/2])` is closed
(`native_inner_end`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native Module
open scoped BigOperators ContDiff Manifold

/-- The open center is Hausdorff, the cusp end is an open embedding, and its inner half is
closed. -/
theorem native_inner_end : T2Space OpenCenter ∧
    Topology.IsOpenEmbedding toricCuspCap.cuspEnd ∧
    IsClosed (toricCuspCap.cuspEnd '' {z | (z.2 : ℝ) ≤ 1 / 2}) :=
  ⟨(LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness).t2Space,
    toricCuspCap.cuspEnd_isOpenEmbedding, toricCuspCap.isClosed_inner⟩

end
end Center.Native.Algebra.NoetherComplement
