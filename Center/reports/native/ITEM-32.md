# Item 32 — documentation corrections from the page-chain review

Date: 2026-10-20. Model: GPT-6 (Codex); effort: medium. One seat, no delegation.

Correction (review 2026-10-20): the old wording "the action of `a_i⁻¹`" in ITEM-29 and TorusInvariants should read "the pullback along aᵢ⁻¹, hence the Γ-action of aᵢ".

The inverse in the pullback agrees with the implemented left Γ-action; no Lean statement or proof is changed.

F1 check: guarded wrapper `build Center.Native.TorusInvariants` → `Build completed successfully (9038 jobs).` Shared package checkout unchanged.

The stale integration remarks in ITEM-27 and ITEM-29 are preserved, with a dated status line at the top of each receipt: `center/uct` is merged and `Placeholders.notTransfer` consumes `toric_notTransfer_field` (`Center/Native/Placeholders.lean:58`).

Guarded wrapper `build Center Center.Proof.AxiomAudit` → `Build completed successfully (9110 jobs).` Shared package checkout unchanged. The named F2 edits were present for this check; their commit awaits clarification of the whole-tree scope.

F1 commit: `7943868a`. Dated integration status: this commit.

## Final validation of the current working tree

- Guarded wrapper `build Lib Shared Center Center.Proof.AxiomAudit W4W1 Solution S6Shortcuts S6 Challenge Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit S6.AxiomAudit` → `Build completed successfully (9738 jobs).`
- All 7213 axiom probes in that log use only `propext`, `Classical.choice`, and `Quot.sound`; no unexpected axioms. Shared package checkout unchanged.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- Lib/Shared/Center import isolation searches: empty. `git diff --check`: clean.
- All text outside block comments in the four changed Lean files is identical to base `e6df3e18`.
- Logs: `/home/goblin/seats/docs-page-fix/scratch/{f1-build,center-build,full-build}.log`.

## Open owner decision

F2 is drafted in NoTransfer, RegularStalk, RegularLocalSystem and TorusInvariants, but is uncommitted so the complete finding can remain one commit. The whole-tree scan found matching docstrings in 37 additional/current files after the first three drafts (including identifier matches); examples outside the named files include RegularLocus, LowerPage, ToricClosed and ToricCap/CuspData. The instruction to fix every docstring hit conflicts with the restriction to the named files. Awaiting the owner's scope decision; no edits were made outside the named files except `Center/Native/PROGRESS.md`, explicitly required by the overriding standing protocol. Raw scan: `/home/goblin/seats/docs-page-fix/scratch/docstring-hits.txt`.

No mathematical changes or new assumptions. No push or merge. Pre-existing untracked `SEAT.md` is untouched.
