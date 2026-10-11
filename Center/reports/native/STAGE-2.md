# Stage 2 — the carrier interface

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, after Stage 1 (`067e8c3a`).

## The interface

`Center/Native/Carrier.lean` — `structure Center.Carrier` with exactly the receipts the circuit
`W4 → W3 → W2 → W1 → W2 → W3 → W4` consumes from the center family, read off the final-assembly
modules of `W4W1` (`Worlds`, `WorldCircuitCoreB`, `CenterBaseProjectiveDimensionConsumer`,
`CenterLowerPage`, `CenterResidualAssembly` tail, `CenterSphereCohomology`, `CenterTopology`):

| field | the paper | consumed by |
|---|---|---|
| `Space : ℤ → Type`, topological | the family `X_ℓ` | all four worlds |
| `Model`, real normed, `finrank = 6`; `ChartedSpace`, `IsManifold 𝓘(ℝ,Model) ∞`, `T2`, `Compact`, `SecondCountable` on `Space 0` | closed smooth six-manifold `X_0` | `W2 → W1` (`MorseCells.built_of_compact_smooth_manifold`, `homeomorphic_sixSphere_of_homotopySixSphere`) |
| `simplyConnected_zero` | Prop. 4.2 at `ℓ₀ = 0` | `W3 → W2` |
| `ell_eq_zero_of_simplyConnected` | the residual character (Prop. 4.2, the direction the Lean uses) | `W2 → W3`, `W2 → W1` |
| `homology_subsingleton` (`0 < k < 6`), `homologySixEquiv` | Prop. 4.12's homology inputs | `W2 → W1` (Hurewicz–Whitehead) |
| `page`, `lowerTransfer` | the lower page and Lemma 4.11's condition | `W2` itself, `W3 → W2`, `W1 → W2` |

The worlds are restated on the native arithmetic (`Center.Native.W4 W3 W2 W1`, with `p`, `R` of
`EulerClass`); `W4 ↔ W3` and `W3 → W2`, `W2 → W3`, `W1 → W2` are proved in `Center`.
`W2 → W1` needs the generic six-dimensional recognition theorem, which lives in
`Hopf/Proof/Recognition.lean`, so the generic circuit is `W4W1/CarrierCircuit.lean`:
`Center.Carrier.threeStepCircuit (C) (ℓ)` and `Center.Carrier.w1_zero`.  Its proof is
`WorldCircuitCoreB` with the concrete zero center replaced by `C.Space 0`.

`W4W1/CenterNativeBridge.lean`: the `Center.Native` matrices, vectors, `p`, `R` are the
`W4W1.CenterMatrices`/`CenterBoundary` ones (`decide`), and the four worlds coincide
(`w4_iff`, `w3_iff`, `w2_iff`, `w1_iff`).

`W4W1/LegacyCarrier.lean`: the old threefold instantiates the interface
(`W4W1.LegacyCarrier.legacyCarrier : Center.Carrier.{1}`) from the receipts `W4W1` proves —
`CenterFamily.chartedSpace 0` / `centerSpace_zero_isSmoothRealManifold`,
`CenterNativeFundamentalGroup.zero_simplyConnectedSpace`,
`CenterResidualAssembly.ell_eq_zero_of_centerSpace_simplyConnected`,
`CenterSphereCohomology.centerHomology_subsingleton` / `centerHomologySixEquiv`,
`CenterBaseProjectiveDimensionConsumer.lowerPage` / `lowerTransferCondition_of_projectiveDimensionLT`
at `baseUnitSheaf_hasProjectiveDimensionLT_three` — and `legacyCarrier_threeStepCircuit` is the
root statement, obtained from the generic theorem through the bridge.
`W4-W1-Solution.lean`'s `threeStepCircuit` now has this proof; **its statement is unchanged**
(the `rw` through `w4_iff`/`w3_iff` is on the proof side only).

Placement: the instance lives in `W4W1/` (which already imports `Hopf.Proof.*`), not in
`Center/Legacy/` as the brief allowed, because `Center` must stay free of `Hopf` imports for the
isolation grep and because the instance needs the whole `W4W1` chain.

## Statements that changed

None in `W4W1/` outside the three new modules and the root file's proof term.  The `W4W1` modules
were not parametrised over the interface: they *compute* the receipts for the old carrier and are
the instance.  The refactor is therefore "verbatim" in the strongest sense; the replaceable node is
the structure, and a second instance (Stage 3) is a second `def … : Center.Carrier`.

Known weakness inherited and kept (review §C.3): `W2 X P` with the `ℓ`-independent page `P`; the
interface has a single `page`, so `W2 (Space ℓ) page` is propositionally `SimplyConnectedSpace
(Space ℓ)` for every carrier.  Making `W2` depend on the page of `X_ℓ` requires an `ℓ`-family of
pages (`page : ℤ → Data`) with `lowerTransfer (page ℓ) ↔ ℓ = 0` (the paper's Cor. 4.10); the old
instance cannot supply that today (its page exists only at `ℓ = 0`), so the statement of
`threeStepCircuit` would change.  Left for the owner.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9571 jobs).`
* `lake env lean W4-W1-Solution.lean` silent; `#print axioms W4W1.threeStepCircuit` → standard.
* Closure (`scripts/closure_count.lean`):
  `W4W1.LegacyCarrier.legacyCarrier_threeStepCircuit` → 147,049 constants, **15,248** from `Hopf.*`
  modules (unchanged: same receipts);
  `Center.Carrier.threeStepCircuit` (the generic circuit) → 87,023 constants, **437** from `Hopf.*`
  modules, all of them the generic recognition stock (`Hopf.Recognition` 82, `Hopf.SphereTopology` 57,
  `Hopf.Proof.Recognition` 30, the Morse pieces under `Hopf/Proof/Geometry/Manifold/Morse/` 268) —
  the material `NEXT_STEPS.md` §2 lists as movable to `Lib`.
* `grep -rnE '^(public )?import (Hopf|W4W1)' Center/ Center.lean` → 0; census 123.
* Probes: `Center/Proof/AxiomAudit.lean` 47, all standard.
