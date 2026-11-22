/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Center.Native.Placeholders
import Center.Native.ClosedCenterData

/-!
# The closed family of the placeholders

`Placeholders.closed_eq`: the closed family carried by `Placeholders` is the native closed center
`closedCenter` of `Center/Native/ClosedCenterData.lean`, by definition. This module is not imported
by `W4W1/NativeEndpoint.lean`, `NativeSolution.lean` or `Solution.lean`.
-/

namespace Center.Native

theorem Placeholders.closed_eq (P : Placeholders) : P.closed = closedCenter := rfl

end Center.Native
