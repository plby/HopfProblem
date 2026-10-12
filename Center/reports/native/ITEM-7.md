# Item 7 — the fundamental group of the open center (P5, open half)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `dac9af69`.

`Center/Native/OpenCenterFundamentalGroup.lean` (all proved, any rank): `ℍ × ℝⁿ` is contractible
(`ℍ` convex in `ℂ`, Mathlib), hence simply connected; `D.OpenCenter` is path connected; under the
base statements P1′ and P2′ the quotient map is a quotient covering map with simply connected total
space, and Mathlib's `IsQuotientCoveringMap.fundamentalGroupEquiv` gives
**`LatticeData.fundamentalGroupEquiv : π₁(X°, [p]) ≃* DeckGroupᵐᵒᵖ`** — the paper's `π₁(J ∪ N₁ ∪ N₂) = Γ̃`.

What remains of P5 (closed half, needs P3): van Kampen for `X_0 = X° ∪ N₀` with Lemma 2.6, the
presentation (4.5) and `coker R₀ = 0` (the algebra is done: `R_isUnit_iff`, `hiddenKernelRelation_iff`,
and in rank one `RankOne.lean`).  Register updated.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9587 jobs).`;
114 probes, all standard; the native theorems standard.
