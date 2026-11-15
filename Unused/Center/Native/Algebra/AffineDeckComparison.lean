/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.Algebra.AffineDeckComparison

/-!
# Unused defining equations of the native deck realization

The value of the identification of the free product of the native data with `Γ`
(`nativeCFPEquiv_apply`) and of the realization of a deck element on `ℍ × ℝ⁴`
(`nativeRealizeHomeo_apply`), both by definition; nothing uses them.  Moved verbatim from
`Center.Native.Algebra.AffineDeckComparison` (receipt
`Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

theorem nativeCFPEquiv_apply (g : CyclicFreeProduct nativeAffineData.order) :
    nativeCFPEquiv g = binaryCyclicEquiv 3 4 g := rfl

theorem nativeRealizeHomeo_apply (x : Deck nativeAffineData) (p : Center.Native.Total 4) :
    nativeRealizeHomeo x p = (Center.Native.baseAction (nativeCFPEquiv x.base) p.1,
      (Center.Native.realMat (nativeMatrix x.base : Center.Native.M4)).mulVec p.2 +
        nativeRealEquiv x.shift) := rfl

end Center.Native.Algebra

end

#print axioms Center.Native.Algebra.nativeCFPEquiv_apply
#print axioms Center.Native.Algebra.nativeRealizeHomeo_apply
