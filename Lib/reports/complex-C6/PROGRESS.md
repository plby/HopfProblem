# C6 (analytic center on the fixed carrier): Stage 6 progress

First seat: Claude Opus 5.5, branch `seat/stage6-complex-C6` from `75971594` (N01–N10, N12–N14, N20;
landed in center/native). Second seat: Claude Opus 5.5, effort high, branch `seat/stage6-complex-C6-2`
from `ebaca7bc`. Ledger SHA-256 `6695e763042372ff07948f2ca148fbcd5f3f3693d5fc79c811f7e7179d04b0d0`
(verified before editing). Receipt: `COMPLEX-C6-STAGE6.md` beside this file; supplier types:
`SUPPLIER-SIGNATURES.md` (re-run at `ebaca7bc`: all 17 former C5-tail waits resolve).
Each boundary is one commit whose subject names it; `git log --oneline` gives the hash.

## Done (first seat, landed)

N01–N10, N12–N14, N20 (N02/N03 adopted). See the receipt.

## Done (second seat)

- Supplier census re-run at `ebaca7bc`: 587 names, 585 resolve, 2 non-declarations; 568 earlier types
  unchanged, the 17 C5-tail names resolve (types in `SUPPLIER-SIGNATURES.md`).
- C6-N11 (`Center/Native/Complex/MarkedAttachment.lean`): commit "feat(Center): the chosen common-height attachment".
- C6-N15 (`Center/Native/Complex/SignedAnnulus.lean`): commit "feat(Center): the signed annular comparison at common height".
- C6-N16 (`Center/Native/Complex/RestrictedComparison.lean`): commit "feat(Center): exterior correction and common-height restriction".
- C6-N17 (`Center/Native/Complex/AnalyticCenterData.lean`): commit "feat(Center): local analytic data and the exact overlap".
- C6-N18 (`Center/Native/Complex/FixedCarrierAtlas.lean`): commit "feat(Center): the direct atlas on the fixed carrier and the new center projection".
- C6-N19 (`Center/Native/Complex/NativeRealization.lean`): commit "feat(Center): the native analytic realization of the closed center".
  Closure of `nativeAnalyticRealization` (`scripts/closure_count.lean`): 85739 constants (after the N15 simplification), 0 `Hopf`,
  0 `Shared.Proof.LCP` (0 `Shared` at all).
- C6-N22 (`Center/Native/Complex/SphereApplication.lean`): commit "feat(Center): the six-sphere atlas from the native realization"
  (committed before N21: N22 depends only on N19, N21 has no consumer). Closure of `nativeSphere`
  (`mathoverflow_1973_of_native P nativeAnalyticRealization`): 118959 constants, 0 `Hopf`,
  0 `Shared.Proof.LCP`; `Center.Native.mathoverflow_1973_of_native`: 103200 / 0 / 0 (unchanged).
- C6-N21 (`Center/Native/Complex/SmoothObstruction.lean`, FREE factors appended to
  `Lib/Geometry/Complex/{Real,Atlas}.lean`): commit "feat(Center): native smooth criteria and obstructions".
  `cuspEnd_boundaryMk` (N15 file) and `shearedCollar_zero` (N16 file) made public for this consumer.
- Simplification after the gate: commit "refactor(Center): conjugate the annular translations by the
  convention bridge" (N15 second bridge removed). Final gate re-run green; receipt section written.

## Review fixes (fix seat, Claude Opus 5.5)

Review `/home/goblin/s6-notes/review/stage6-complex-C6-2-FABLE-REVIEW.md` (MERGEABLE WITH FIXES): F1
`97204f08` (dead N14 import), F2 `d705d252` (shared public `toCollar` pair), F3 `c7329805` (Mathlib
local-inverse route, same statement), F4 receipt (grep filter, dates, N14 has no consumer). Receipt
section "Review fixes 2026-10-28". Final gate green; closures 85736 / 118956 / 103200, each 0 `Hopf`,
0 `Shared.Proof.LCP` (−3 from F2, explained in the receipt).

## Simplification packet 1 — 2026-11-01 (A, D, E; Claude Opus 5.5, effort high)

Branch `seat/stage6-complex-simplification-1` from `43734e97`. Frozen contracts verified before editing:
C5 ledger `393075f3…`, C6 ledger `8dc76059…`, K5 ledger `47ee57f6…`. Receipt section
"Simplification packet 1 — 2026-11-01 (A, D, E)" in `COMPLEX-C6-STAGE6.md`.

- Done: A — `2c9c0c1b` "refactor(Center): publish the C5 discrepancy and model helpers, reuse the
  public crossing lemmas and one fan-generic dense-torus lemma".
- Done: D — `44430fac` "refactor: drop seven unused hypotheses from six cover, base, residual and
  smooth criteria" (all six signatures match the amended records textually).
- Done: E — `1ede38be` "refactor(Center): the signed-annulus discrepancy is the completed-comparison
  discrepancy" (all 19 public N15/N16 `#check` types byte-identical before/after).
- Done: receipt sections (C6 full, C5 and K5 cross-references), final gate green (10217 / 9765 jobs,
  census 38, isolation 0/0/0, diff-check clean); closures 103200 / 85748 / 118968 / 77079, each 0 / 0.
- In progress: nothing.
- Next (coordinator): merge together with packet 2 (items C, F).
- Blocked: nothing.

## Next

Nothing for this seat: all eight boundaries are committed, the final gate is green (receipt section
"Resumed 2026-10-29 (second seat: N11, N15–N19, N21, N22)"). For the coordinator: merge, then register
the native realization `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization` against the P11
placeholder of `Center/Native/PLACEHOLDERS.md` (not edited here).

## Blocked / waiting

Nothing.

## Simplification packet 2 (2026-11-01: C, F)

Seat: Claude Opus 5.5, branch `seat/stage6-complex-simplification-2` from `43734e97`. Frozen
contracts verified before editing: C5 ledger `393075f3…b777`, C6 ledger `8dc76059…2330`. Receipt
section "Simplification packet 2 — 2026-11-01 (C, F)" in `COMPLEX-C6-STAGE6.md`.

- Done: C step 1 — `mathoverflow_1973_of_native_realization` applies N19
  (`nativeAnalyticRealization`); `CuspCompactness` imports `CompletedCuspComparison`; P11 register
  wording replaced (commit "refactor(W4W1): the native endpoint applies the native realization").
- Done: C step 2 — `CuspAnalyticRealization` moved verbatim (100% rename) to
  `Unused/Geometry/Complex/Surface/`; Center root and Center audit imports removed, its four audit
  lines in `Unused.lean` (commit "chore(Unused): archive the pullback analytic realization").
- Done: F — `FrameResidual` moved verbatim (100% rename) to `Unused/Geometry/Complex/Cusp/`;
  Lib root import and its `Lib/AxiomAudit.lean` lines removed, its four audit lines in `Unused.lean`
  (commit "chore(Unused): archive the frame residual lemmas").
- Done: receipt section "Simplification packet 2 — 2026-11-01 (C, F)" in `COMPLEX-C6-STAGE6.md`
  (cross-references in the C5 receipt and `Center/reports/native/P11-RECEIPT.md`); finish gate green
  at `1bb79e34` (closures 103200 / 118956 / 118956, each 0 `Hopf`, 0 `Shared.Proof.LCP`).
- In progress: nothing.
- Next: nothing; for the coordinator, merge with seat 1 (append-only `Unused.lean`/PROGRESS edits).
- Blocked: nothing.

## Retirement packet — 2026-11-02 (N22, N15 layer, N28 visibility)

Seat: Claude Opus 5.5, effort high, branch `seat/stage6-complex-retirement` from `b918e4ed`. Frozen
contracts verified before editing: C6 ledger `64f33598…2dda`, C5 ledger `0d76f218…8f`. Receipt
section "Retirement packet — 2026-11-02 (N22, N15 layer, N28 visibility)" in `COMPLEX-C6-STAGE6.md`.

- Done: item 1 — N22 `SphereApplication` moved verbatim (100% rename) to
  `Unused/Center/Native/Complex/`; Center root and audit imports removed, its six audit lines in
  `Unused.lean`; P11 register wording replaced; `Center/` imports nothing of `W4W1`
  (commit "chore(Unused): archive the six-sphere wrappers of the native realization").
- Done: item 2 — C5 N28 `endR`, `endR_isOpenEmbedding`, `capPoint`, `capPoint_ne` public
  (statements verbatim; docstrings added to the two theorems), four audit pairs
  (commit "refactor(Center): publish the native end over small radii and its collar point").
- Done: item 3 — N16 `RestrictedComparison` and N21 `SmoothObstruction` consume C5 N28 directly
  (`endR`, `endR_isOpenEmbedding`, `psi`, `psi_isotopy`, `continuous_psi(_symm)`, `psi_over`,
  `endR_psi`, `capPoint(_ne)`, `height_map`, `toCollar`, `cuspEnd_boundaryMk`); neither imports
  `SignedAnnulus`; public N16/N21 types unchanged (`pp.all` listing; only the generated
  `toCollar.congr_simp` follows the C5 name)
  (commit "refactor(Center): the restricted comparison consumes the completed-comparison discrepancy").
- Done: item 4 — `initialEnd`, `initialCollar`, `toCollar`, `toCollar_isOpenEmbedding`,
  `cuspEnd_boundaryMk`, `initialDiscrepancy`, `initialDiscrepancy_spec`,
  `initialDiscrepancy_boundary` moved verbatim (the 129-line final section of `SignedAnnulus`,
  with a verbatim copy of the private `base_nativeConventionBridge`) to
  `Unused/Center/Native/Complex/InitialDiscrepancy.lean`; their sixteen audit lines in
  `Unused.lean`; the seven remaining N15 outputs unchanged
  (commit "chore(Unused): archive the initial discrepancy of a common-height comparison").
- Done: item 5 — receipt section "Retirement packet — 2026-11-02 (N22, N15 layer, N28 visibility)"
  in `COMPLEX-C6-STAGE6.md` (cross-references in the C5 receipt and
  `Center/reports/native/P11-RECEIPT.md`); finish gate green at `20bca6c1` (10218 / 9764 jobs,
  census 38, isolation 0, `Center` → `W4W1` 0, diff-check clean); closures 103200 / 118940 / 85721,
  each 0 `Hopf`, 0 `Shared.Proof.LCP` (the −28 / −27 explained by module in the receipt)
  (commit "docs(reports): receipt for the retirement of the six-sphere wrappers and the initial
  discrepancy").
- In progress: nothing.
- Next: coordinator merges; successor check script replaces the two `nativeSphere` closure lines.
- Blocked: nothing.

## Dead-annulus archive packet — 2026-11-02

Seat: Claude Opus 5.5, effort high, branch `seat/stage6-complex-dead-annulus` from `1cc2df9e`. Frozen
contracts verified before editing: C6 ledger `cfb3cbeb…4c5e`, C5 ledger `ccd4510e…274a`. Receipt
section "Dead-annulus archive packet — 2026-11-02" in `COMPLEX-C6-STAGE6.md`.

- Done: items 1–5 — N12 block (Basic 672–767) → `Unused/Topology/MappingTorus/PositiveGenerator.lean`;
  N13 `CovariantTranslation` and N15 `SignedAnnulus` moved whole to `Unused` (100 % / 99 % renames, the
  latter only for its redirected import block); `InitialDiscrepancy` imports the archived
  `SignedAnnulus`; root/audit imports removed; the five Lib and seven Center audit pairs in
  `Unused.lean` (commit `948b501b` "chore(Unused): archive the positive-generator presentation, the
  covariant translations and the signed annular comparison").
- Done: item 6 — duplicate `- Blocked: nothing.` removed (commit `70b8d717`).
- Done: item 7 — receipt section and cross-references (C5 receipt and PROGRESS, C6-N12/N13 entries);
  finish gate green at `70b8d717` (10219 / 9763 jobs, census 38, isolation 0, `Center` → `W4W1` 0,
  diff-check clean); closures 103200 / 118940 / 85721, each 0 `Hopf`, 0 `Shared.Proof.LCP`, 0 `Unused`
  (commit "docs(reports): receipt for the archive of the dead annular-isotopy route").
- In progress: nothing.
- Next: coordinator merges.
- Blocked: nothing.

## Puncture-compatibility packet 2026-11-09

Seat: Claude Opus 5.5, effort high, branch `seat/stage6-complex-C5-C6-puncture` from `a3544ccf`.
Frozen contracts verified before editing: C5 ledger `fc226c86…365f`, C6 ledger `3e818bed…bdf`.
Worklist: §5 of `~/s6-notes/S6-W1-W4/COMPLEX_C5_C6_PUNCTURE_AMENDMENT_RECEIPT.md`.

- Done: boundary 1 (C5 N22), see the C5 PROGRESS block of the same date.
- Done: boundary 2 (C6 N11) — `initialPunctureComparison` chosen once from
  `native_filled_comparison_puncture_exists`, `initialComparison := (…).val`,
  `initialComparison_punctureCompatible := (…).property`; `initialAttachment`, `initialAttachment_eq`
  unchanged; forgetful equation by `rfl` in `Center/Proof/AxiomAudit.lean` (commit
  "feat(Center): choose the initial comparison with its puncture compatibility").
- Done: boundary 3 — consumer rebuild, no source change: `RestrictedComparison`, `AnalyticCenterData`,
  `NativeRealization` green, public types unchanged (commit "docs(reports): receipt for the
  puncture-compatible initial comparison").
- Done: final gate at `21933f81` — 10219 / 9763 jobs, 10206 axiom reports in the allowed set, census 38,
  isolation 0, diff-check clean; closures 118944 / 85725 (+4 each, explained in the receipt), each 0
  `Hopf`, 0 `Shared.Proof.LCP`, 0 `Unused`.
- In progress: nothing.
- Next: coordinator merges; K10 Stage 6 consumes `initialComparison_punctureCompatible`.
- Blocked: nothing.
