# Item 1 — the recognition stock out of `Hopf/` (owner decision 3)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `871073df`.

## Goal and result

Before: the closure of `Center.Native.mathoverflow_1973_of_native` / `native_threeStepCircuit`
contained 437 constants from 16 `Hopf.*` modules (all the generic six-dimensional Morse recognition
used by `W2 → W1`).  After: **0** (`scripts/closure_count.lean`, both theorems and the generic
`Center.Carrier.threeStepCircuit`).

## Method

`scripts/closure_decls.lean` (new; kernel environment, proof terms included) lists, per `Hopf.*`
module, the top-level declarations in the closure (`IN`) with their source line ranges, and the
module's other declarations (`OUT`); `item1/closure-decls-before.txt` is its output at `871073df`.
Of the 16 modules, 12 Morse pieces, `Hopf.SphereTopology` and `Hopf.SingularHomology` were wholly
`IN`; `Hopf.Recognition` was `OUT` on lines 176–387 (`SixSphereCube.*`, the cube/sphere homotopy
factorisation) and `IN` on 390–3985; `Hopf.Proof.Recognition` was `IN` on 258–259 (`MetricSixSphere`)
and 564–887 (the Morse-cancellation endgame and `homeomorphic_sixSphere_of_homotopySixSphere`), `OUT`
elsewhere (`SpecialPeriods.Threefold.*`, sphere-map lemmas).  The closure is downward closed, so the
`IN` text never refers to `OUT` declarations.

Destination: **`Shared/Proof/`** throughout — the old proof uses every moved module
(`Hopf/Proof/LCP/*`, `Hopf/Proof/Final.lean` import them), so by the owner's rule they are "both".
No declaration was promoted to `Lib/`: whether the Morse-cancellation theory is "genuinely reusable
textbook material" is the judgement call `NEXT_STEPS.md` §2 reserves for an audited round; the
candidates are the whole of `Shared/Proof/Recognition/MorseCancellation.lean` and the Morse pieces.

Moves (`item1/do_move.py`, `git mv` for whole files; the two splits cut by line range):

| from | to | declarations |
|---|---|---|
| `Hopf/LibShims.lean` | `Shared/Proof/LibShims.lean` | 63 (the import/`export` shim the moved text reads its short names through; it imports `Lib` only) |
| `Hopf/SingularHomology.lean` | `Shared/Proof/SingularHomology.lean` | 2 |
| `Hopf/SphereTopology.lean` | `Shared/Proof/SphereTopology.lean` | 23 |
| `Hopf/Proof/Geometry/Manifold/Morse/{MinimalSystem, MiddleBlocks, CutTransport, BeltCancellation, SurgeryHomology, Rearrangement/{MiddleLevel, SheetArc}, SurgeryCollapse/{BeltIntersections, MiddleFamilies, MiddlePresentation, OuterIndexMinimal}, OrderedCancellation/MiddleIndexBlocks}.lean` | `Shared/Proof/Geometry/Manifold/Morse/…` (same relative paths) | 4+27+52+10+2+2+2+7+6+16+1+5 = 134 |
| `Hopf/Recognition.lean` lines 390–3985 | `Shared/Proof/Recognition/MorseCancellation.lean` | 60 |
| `Hopf/Proof/Recognition.lean` lines 258–259, 564–887 | `Shared/Proof/Recognition/SixSphere.lean` | 14 |

Text edits, all outside declarations: import lines (`Hopf.X → Shared.Proof.X` for the moved modules,
in every importer: `Hopf/`, `S6/`, `W4W1/`, `Solution.lean`, `S6Shortcuts`, `Unused`); in the moved
files the imports of `Hopf` modules not moved and of `S6*` were dropped (`Hopf.DifferentialTopology`,
`Hopf.LCP.IntegralHomology`, `Hopf.Proof.LCP.IntegralHomology`, `Hopf.Proof.AlgebraicTopology.Hurewicz.DegreeSix`,
`Hopf.Recognition`, `S6.TwoExceptionalGluing`, `S6Shortcuts`; none of their constants is used by the moved text —
the closure count of those prefixes is 0) and the `Lib`/`Shared` modules the moved declarations use
directly were added as imports (36 and 17 lines, computed from the dump's `uses`), since they had been
reached through the dropped imports; one note paragraph at the top of each split file; the kept parts
of the two split files import the split-off Shared module; `Shared.lean` imports the 17 new modules;
`W4W1/CarrierCircuit.lean` imports `Shared.Proof.Recognition.SixSphere` instead of `Hopf.Proof.Recognition`.
`SPLIT_MANIFEST.json` (an old split record) still names the old paths; left as a record.

Probes: the moved declarations were probed nowhere (`Hopf` has no audit); 233 `#check`/`#print axioms`
pairs for them were added to `Shared/Proof/AxiomAudit.lean` (the two `IN` constants without a source
range are structure projections).

## Check lines (head of this item)

* envdiff (`item1/envdiff.txt`, `envdiff.json`; dumps of the eight libraries before `871073df` and after):
  `constants before 45032 after 45032`, **`lost 0 added 0 … source declarations: 0 0; names with changed type 0`**,
  auxiliary lost/added/changed 0/0/0, 17 module moves 1-to-1 (296 source declarations), `VERDICT PASS`.
* `lake build Lib Shared Center Solution S6Shortcuts S6 Challenge W4W1` → `Build completed successfully (9647 jobs).`
* `lake build W4W1 Shared.Proof.AxiomAudit Center.Proof.AxiomAudit Lib.AxiomAudit Unused` → green; every
  probe output `⊆ [propext, Classical.choice, Quot.sound]` (4178 outputs: 4026 full, 134 `[propext, Quot.sound]`, 18 `[propext]`).
* `#print axioms`: `Mathoverflow1973.mathoverflow_1973`, `W4W1.threeStepCircuit`,
  `Center.Native.native_threeStepCircuit`, `Center.Native.mathoverflow_1973_of_native` → standard.
* Closure (`scripts/closure_count.lean`, prefix `Hopf`): the three native/generic theorems → **0**.
* Isolation greps (`Lib` ↛ `Shared|Hopf|Center|W4W1`; `Shared` ↛ `Hopf|Center|W4W1|S6`; `Hopf`/`S6`/roots ↛
  `Center|W4W1`; `Center` ↛ `Hopf|W4W1`) → all 0.
* `python3 scripts/lib_stock_census.py --check` → `stock declarations under Hopf/: 38`, `ratchet PASS: 38 <= baseline 1648`
  (was 123: the stock residue of `SphereTopology`, `SingularHomology`, `Recognition` now lives in `Shared/Proof`).
* `W4W1` files importing `Hopf`: 21 (the inherited ones; `CarrierCircuit.lean` no longer does).
