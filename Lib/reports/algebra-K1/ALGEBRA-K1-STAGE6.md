# K1 — Stage 6 receipt: marked lattice extensions

Model: Claude Opus 5.5 (seat `stage6-algebra-K1`, effort high). Date: 2026-10-23.

Worktree `/home/goblin/hopf-stage6-algebra-K1`, branch `seat/stage6-algebra-K1`.
Verified before editing: `git rev-parse HEAD` = `304a1391c1f813eb9ed630699f5f8b620fae007e`
(the brief's head, `center/native`); `sha256sum` of the ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md` =
`ee2061ea270f4ea27a9715a8c905ca605a1b98417acbd133b26d8562ebc74365` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-algebra-K1/lake.sh` only.

Signature check: every recorded declaration of a boundary's node records (`signature` blocks of
ledger §2) is found verbatim, modulo whitespace, in the destination file (docstrings ignored);
the namespace/universe/variable context of every record is reproduced verbatim per node.

## Boundaries

### B01 — N01–N05, `Lib/Algebra/MarkedLatticeExtensions/Basic.lean`

- header `module` / `public import` / `@[expose] public noncomputable section`; new module
  registered in `Lib.lean`, all 22 outputs probed in `Lib/AxiomAudit.lean`.
- outputs: the 22 names of ledger §3 B01, signatures as recorded; constructor data as in the
  representation tables (`extract`, `triangular`, `reconstruct`, `reconstructionIso`).
  `splitEquiv` is `AddEquiv.ofBijective` of `(k, n) ↦ inl k + n • s`, so `splitEquiv_apply` is `rfl`.
- focused check: `lake.sh build Lib.Algebra.MarkedLatticeExtensions.Basic` →
  `Build completed successfully (2410 jobs).`
- axioms: 22 outputs printed, all within `[propext, Classical.choice, Quot.sound]`.
- commit: B01 commit (hash recorded in the next boundary's entry).

