# Item 8 — the closed center as a gluing (P3 sharpened; P7, P8, P10 register)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `3eebce38`.

`Center/Native/ClosedCenterGluing.lean`: `CuspCapData` (P3: the cusp end of `X°` as an open embedding
of `MT(M₀) × (0,1)`, the cap `N₀` with its open collar, the compact core); **`CuspCapData.Glued ℓ`**,
the quotient of `X° ⊕ N₀` identifying `cuspEnd q` with `collar (cuspShear ℓ q.1, q.2)` — the paper's
`X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` with the framing shear of `CuspShear.lean` in the definition; the two
inclusions, continuous, with the gluing identity `inclusion_cuspEnd`; **`Glued.compactSpace`** proved
(core ∪ cap); `GluingHypotheses` (P3′: Hausdorff, second countable, `X° ↪ X_ℓ` open, compact
complement) and `SmoothZero` (P4) as the remaining hypotheses; `toClosedCenter`.
`Center/Native/Placeholders.lean` (split out of `ClosedCenter.lean`): `Placeholders` now has
`cusp`, `gluing`, `smooth` instead of an abstract `closed : ClosedCenter`, with `P.closed` defined and
`P.closed.Space ℓ = P.cusp.Glued ℓ` by `rfl`; `nativeCarrier` unchanged otherwise.  The final theorems'
statements are unchanged in form (`P.closed.Space ℓ`), with the sharper `Placeholders`.

P7, P8, P10 (items 8–9 of the plan): no proof; statements kept as in the register, now on the glued
family.  P10 cannot be attacked before P9's page exists; P7's `k ≤ 3` half would follow from P10 by
Lemma 4.11 (`Lib/Algebra/Homology/ThreeColumnPage/LowerDifferentials.lean` has the algebra) once the
abutment of the native page is identified with `H^*(X_0)`.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9589 jobs).`;
120 probes, all standard; the native theorems standard.
