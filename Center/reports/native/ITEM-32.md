# Item 32 — documentation corrections from the page-chain review

Date: 2026-10-20. Model: GPT-6 (Codex); effort: medium. One seat, no delegation.

Correction (review 2026-10-20): the old wording "the action of `a_i⁻¹`" in ITEM-29 and TorusInvariants should read "the pullback along aᵢ⁻¹, hence the Γ-action of aᵢ".

The inverse in the pullback agrees with the implemented left Γ-action; no Lean statement or proof is changed.

F1 check: guarded wrapper `build Center.Native.TorusInvariants` → `Build completed successfully (9038 jobs).` Shared package checkout unchanged.

The stale integration remarks in ITEM-27 and ITEM-29 are preserved, with a dated status line at the top of each receipt: `center/uct` is merged and `Placeholders.notTransfer` consumes `toric_notTransfer_field`.

Guarded wrapper `build Center Center.Proof.AxiomAudit` → `Build completed successfully (9110 jobs).` Shared package checkout unchanged. The named F2 edits were present for this check; this preceded the whole-tree F2 cleanup.

F1 commit: `7943868a`. Dated integration status: `3f40ffca`.

## Validation before the whole-tree F2 cleanup

- Guarded wrapper `build Lib Shared Center Center.Proof.AxiomAudit W4W1 Solution S6Shortcuts S6 Challenge Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit S6.AxiomAudit` → `Build completed successfully (9738 jobs).`
- All 7213 axiom probes in that log use only `propext`, `Classical.choice`, and `Quot.sound`; no unexpected axioms. Shared package checkout unchanged.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- Lib/Shared/Center import isolation searches: empty. `git diff --check`: clean.
- All text outside block comments in the four changed Lean files is identical to base `e6df3e18`.
- Logs: `/home/goblin/seats/docs-page-fix/scratch/{f1-build,center-build,full-build}.log`.

## F2 — mathematical docstrings throughout Center/Native

Scope clarified by the owner on 2026-10-20: all docstring hits across `Center/Native/`, with reports and registers exempt. Numbered progress labels, completion notices and receipt language are replaced by mathematical descriptions of the hypotheses, constructions and conclusions. Valid identifiers and paths (`Placeholders`, `ClosedCenter.Receipts`) remain unchanged. The raw vocabulary search now finds only those identifiers/paths and mathematical uses of "around".

All 43 Lean files below differ only inside docstrings; declarations and proofs are unchanged. No new assumptions. F2 is one commit (this commit).

### Full F2 file list

- `Center/Native/BaseCuspEnd.lean`
- `Center/Native/BaseDiscrete.lean`
- `Center/Native/BaseFaithful.lean`
- `Center/Native/BaseFixedPoint.lean`
- `Center/Native/BaseProjection.lean`
- `Center/Native/CapFundamentalGroup.lean`
- `Center/Native/Carrier.lean`
- `Center/Native/ClosedCenter.lean`
- `Center/Native/ClosedCenterFundamentalGroup.lean`
- `Center/Native/ClosedCenterGluing.lean`
- `Center/Native/CompactCore.lean`
- `Center/Native/CuspCoordinate.lean`
- `Center/Native/CuspEnd.lean`
- `Center/Native/CuspEndProper.lean`
- `Center/Native/CuspStabilizer.lean`
- `Center/Native/CyclicCohomology.lean`
- `Center/Native/DeckGroupCharacter.lean`
- `Center/Native/DeckGroupProper.lean`
- `Center/Native/DeckGroupStructure.lean`
- `Center/Native/HyperbolicBase.lean`
- `Center/Native/LatticeTableHigher.lean`
- `Center/Native/LerayPage.lean`
- `Center/Native/LowerPage.lean`
- `Center/Native/NoTransfer.lean`
- `Center/Native/NoTransfer/FirstHomologyTorsion.lean`
- `Center/Native/NoTransfer/PageAbutment.lean`
- `Center/Native/OpenCenter.lean`
- `Center/Native/OpenCenterFundamentalGroup.lean`
- `Center/Native/Placeholders.lean`
- `Center/Native/RankOne.lean`
- `Center/Native/RegularFibre.lean`
- `Center/Native/RegularLocalSystem.lean`
- `Center/Native/RegularLocus.lean`
- `Center/Native/RegularStalk.lean`
- `Center/Native/Smooth/ClosedCenter.lean`
- `Center/Native/Smooth/OpenCenter.lean`
- `Center/Native/Smooth/ToricCap.lean`
- `Center/Native/ToricCap/CentralFibre.lean`
- `Center/Native/ToricCap/CuspData.lean`
- `Center/Native/ToricClosed.lean`
- `Center/Native/TorusCohomologyAction.lean`
- `Center/Native/TorusInvariants.lean`
- `Center/Native/ZeroCohomology.lean`
- `Center/Native/PROGRESS.md` — standing-protocol progress log.
- `Center/reports/native/ITEM-32.md` — this receipt.

The earlier F1/status commits additionally touched `Center/reports/native/ITEM-27.md` and `Center/reports/native/ITEM-29.md`; TorusInvariants and the progress log appear above.

### F2 validation

- Guarded wrapper `build Center Center.Proof.AxiomAudit`: `Build completed successfully (9110 jobs).` All 399 axiom probes allowed.
- Guarded wrapper `build Lib Shared Center Center.Proof.AxiomAudit W4W1 Solution S6Shortcuts S6 Challenge Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit S6.AxiomAudit`: `Build completed successfully (9738 jobs).` All 7213 axiom probes use only `propext`, `Classical.choice`, and `Quot.sound`.
- Both wrapper runs exited 0; shared package checkout unchanged. Existing linter/deprecation warnings remain.
- Docstring-only comparison against `3f40ffca`: PASS for all 43 Lean files. All text outside docstrings is byte-for-byte identical.
- Full-tree vocabulary scan: no progress-register wording in docstrings; remaining matches are declaration/path references and the mathematical word "around".
- Import isolation searches: empty. Stock census: `ratchet PASS: 38 <= baseline 1648`. `git diff --check`: clean.
- Logs: `/home/goblin/seats/docs-page-fix/scratch/f2-center-build.log` and `/home/goblin/seats/docs-page-fix/scratch/f2-full-build.log`.

Open items: none for this documentation task.

No push or merge. Pre-existing untracked `SEAT.md` is untouched.
