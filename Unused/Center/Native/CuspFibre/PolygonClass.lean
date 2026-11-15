/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularHomology.OrientedPolygon

/-!
# Dead helper of the polygon class

`stdSimplexHomeomorphUnitInterval_coe`, a helper of `Center.Native.CuspFibre.PolygonClass` (CF2
N12) that nothing uses, moved here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`,
"Integration and review fixes", F6).
-/

set_option autoImplicit false
noncomputable section

namespace Geometry.Toric.A2
open _root_.SingularChains

theorem stdSimplexHomeomorphUnitInterval_coe (s : SingularChains.Simplex 1) :
    ((stdSimplexHomeomorphUnitInterval s : unitInterval) : ℝ) = s 1 := rfl

end Geometry.Toric.A2

end

#print axioms Geometry.Toric.A2.stdSimplexHomeomorphUnitInterval_coe
