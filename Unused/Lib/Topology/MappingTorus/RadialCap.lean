/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.MappingTorus.RadialCap

/-!
# Unused second name for the interval of radii

`RadialCap.Radius` abbreviates the open unit interval, as `MappingTorus.RadialTranslation.Radius`
does; the radial caps use the latter and nothing uses this one.  Moved verbatim from
`Lib.Topology.MappingTorus.RadialCap` (receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`,
"Amendment 2026-10-27").
-/

noncomputable section
set_option autoImplicit false
open Set

namespace RadialCap
section
universe u v w

/-- The open unit interval of radii. -/
abbrev Radius := Set.Ioo (0 : ℝ) 1

end
end RadialCap

#print axioms RadialCap.Radius
