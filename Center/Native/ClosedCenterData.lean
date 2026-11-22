/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Center.Native.ToricClosed

/-!
# The native closed center as data

The closed toric family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` with the smooth structure of its zero member,
`closedCenter : ClosedCenter`, and the definitional equation `closedCenter_Space` consumers rewrite
with (its companion `Placeholders.closed_eq` is in `Center/Native/PlaceholdersClosed.lean`). This
module depends only on the native construction (`Center.Native.ToricClosed` and below, without the
hypotheses of `Center.Native.Placeholders`): any packet that builds structure on
`closedCenter.Space 0` natively imports it from here, without the old analytic atlas that
`Center.Native.AnalyticRealization` additionally imports.
-/

noncomputable section

namespace Center.Native

/-- The closed toric family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` with the smooth structure of its zero
member; no hypothesis enters. -/
def closedCenter : ClosedCenter :=
  toricCuspCap.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    toricSmoothZero

@[simp] theorem closedCenter_Space (ℓ : ℤ) : closedCenter.Space ℓ = toricCuspCap.Glued ℓ := rfl

/-- The toric zero member has top integral homology isomorphic to `ℤ`. -/
theorem closedCenter_homologySix :
    Nonempty (SingularMayerVietoris.SingularHomology (closedCenter.Space 0) 6 ≃ₗ[ℤ] ℤ) :=
  closedCenter.homologySix_of_simplyConnectedSpace toric_simplyConnectedSpace_zero

end Center.Native
