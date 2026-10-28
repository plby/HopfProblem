# K7 Stage 6 progress (seat/stage6-algebra-K7)

Brief: `/home/goblin/seats/briefs/stage6-algebra-K7.md`. Ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_PERIOD_CONVENTION_DICTIONARY_LEDGER.md`
(SHA-256 e8504eb1…, verified). Base 146a7854. Receipt: `ALGEBRA-K7-STAGE6.md` next to this file.
Supplier census: `SUPPLIER_SIGNATURES.txt` (1378/1382 resolve; the 4 missing are K6 N35, unused by K7).

## Done

| Boundary | Commit | Note |
|---|---|---|
| B01–B03 | — | reuse only (K6 N03, N06/N07/N10, N11), verified |
| B04 | 9166ef16 | `Lib/Geometry/Complex/GraphNormalization.lean`, namespace `PeriodLinearAlgebra` |
| B05 | 5631057d | new module `Lib/LinearAlgebra/Complex/Realification.lean` (registered in Lib.lean) |
| B06 | 48f6db2b | `Lib/Geometry/Complex/GraphNormalization.lean` (K6 N14 reuse verified) |
| B07 | deed4653 | `Lib/Geometry/Complex/PeriodPlane/SymplecticGraph.lean` (now imports GraphNormalization; C3 N12 reuse verified; private helper `splitTwo`) |
| B08 | 30b839f3 | new module `Lib/LinearAlgebra/AffineSpace/Marking.lean` (registered in Lib.lean) |
| B09 | 1d658775 | `Lib/LinearAlgebra/AffineSpace/Marking.lean` |
| B10 | 103f0b44 | new module `Lib/Topology/MappingTorus/PeripheralTransport.lean` (registered in Lib.lean) |
| B11 | — | reuse only (C3 N24), verified |
| B12 | 17044f45 | `Lib/Geometry/Complex/Surface/Covering.lean`, namespace `HolomorphicCover` (K6 N41 reuse verified) |
| B13 | 9cda6b93 | new module `Lib/GroupTheory/FreeProduct/FactorInversion.lean` (registered in Lib.lean) |
| B14 | d3d0f701 | new module `Lib/Geometry/Complex/Quotient/ChangeOfMarking.lean` (registered in Lib.lean) |
| B15 | 5dddad24 | `Lib/Geometry/Complex/Quotient/ChangeOfMarking.lean` (private helper `symm_equivariant`) |
| B16 | dcb4dcfa | new module `Center/Native/Algebra/PeriodConvention.lean` (registered in Center.lean and Center/Proof/AxiomAudit.lean) |
| B17 | 6da77dc4 | `Center/Native/Algebra/PeriodConvention.lean` |
| B18 | 3ff54bb5 | `Center/Native/Algebra/PeriodConvention.lean` |
| B19 | 662ee452 | `Center/Native/Algebra/PeriodConvention.lean` |
| B20 | bbbe88c6 | `Center/Native/Algebra/PeriodConvention.lean` (private helpers `markingInvolution_sq`, `markingReal_involutive`, `markingComplex_involutive`) |
| B21 | 2f9fbe7d | `Center/Native/Algebra/PeriodConvention.lean` |
| B22 | 834ad807 | `Center/Native/Algebra/PeriodConvention.lean` |
| B23 | 35322438 | `Center/Native/Algebra/PeriodConvention.lean` |
| B24 | 0f2444fe | `Center/Native/Algebra/PeriodConvention.lean` |
| B25 | 84b32141 | `Center/Native/Algebra/PeriodConvention.lean` |
| B26 | 0f86d568 | `Center/Native/Algebra/PeriodConvention.lean` |
| B27 | 3e1e86ac | `Center/Native/Algebra/PeriodConvention.lean` |
| B28 | 232bc934 | `Center/Native/Algebra/PeriodConvention.lean` |
| B29 | 4c33e312 | `Center/Native/Algebra/PeriodConvention.lean` |
| B30 | d39f9e24 | `Center/Native/Algebra/PeriodConvention.lean` |
| B31 | 17ad7f19 | `Center/Native/Algebra/PeriodConvention.lean` |
| B32 | 80f680aa | `Center/Native/Algebra/PeriodConvention.lean` |
| B33 | fe9465e8 | `Center/Native/Algebra/PeriodConvention.lean` |
| B34 | ebd28292 | `Center/Native/Algebra/PeriodConvention.lean` |
| B35 | 3ddae34c | `Center/Native/Algebra/PeriodConvention.lean` |
| B36 | 8b70e06d | `Center/Native/Algebra/PeriodConvention.lean` |
| B37 | 3315be4d | `Center/Native/Algebra/PeriodConvention.lean` |
| B38 | 714097a8 | `Center/Native/Algebra/PeriodConvention.lean` |
| B39 | 64c2210a | `Center/Native/Algebra/PeriodConvention.lean` |
| B40 | 8b5588bd | `Center/Native/Algebra/PeriodConvention.lean` |
| B41 | b5268f07 | `Center/Native/Algebra/PeriodConvention.lean` |
| B42 | bf3df73a | `Center/Native/Algebra/PeriodConvention.lean` |
| B43 | 02f3ec89 | `Center/Native/Algebra/PeriodConvention.lean` |
| B44 | 2748321c | `Center/Native/Algebra/PeriodConvention.lean` |
| B45 | 6f14a3e7 | `Center/Native/Algebra/PeriodConvention.lean` |
| B46 | 160bc3da | `Center/Native/Algebra/PeriodConvention.lean` |

## Integration and review fixes 2026-10-28

Merge head 993b16b1 (center/native eb058ecd: C3 and K6 amendment packets).

| Item | Commit | Note |
|---|---|---|
| 0 integrate the landed C3/K6 amendment forms | b63ed9b1 | green first try, 0 source changes; amended supplier signatures recorded |
| 1 review lows L1–L4 (receipt) | 9529d465 | documentation only |
| 2 optional L5 tidy | — | skipped (would be a public K6 lemma) |
| 3 receipt section, this file | see `git log` | gate green; closure 103200 / 82474 / 70813, 0 Hopf / 0 LCP |

## In progress

—

## Next

Nothing further at this seat. B47 waits for a Stage 1–3 amendment (see Blocked); a fresh seat can start from the draft `/home/goblin/seats/stage6-algebra-K7/scratch/N47_draft.lean`.

## Blocked / waiting

- B47 / N47 RETURNED to Stage 1–3: `marked_regular_meridians` needs a missing argument (existence of
  a marking whose positive meridians lift exactly to `a₁`, `a₂`); details in the receipt. The other
  eight N47 outputs are drafted (outside the tree) but not committed, as the boundary is one commit.

Final gate at 160bc3da: comprehensive build, chain, census, isolation, diff-check and closure all
green (receipt "Final check and closure lines").

## N47 amendment packet 2026-10-28 (ledger 8681fea9…)

Model: codex (xhigh). Base: `bfe3ccb8`; branch: `seat/stage6-algebra-K7-N47`.
This section supersedes the historical N47 return above.

### Done

- Verified all three frozen hashes, the base, and landed K6 amendment.
- Checked all named proof APIs and existing signature dependencies: 291 checks,
  plus additional supplier certificates; verbatim output in `N47_SUPPLIER_SIGNATURES.txt`.
- B47F: `27d0bcec` (`Generating conjugates of free-product factors`).
  Focused build: 1159 jobs; two importing checks and standard axiom lists.
- B47R: `5d2e3b46` (`Endpoints of positive meridians in rotation charts`).
  Focused build: 8776 jobs; three importing checks and standard axiom lists.
- B47a: `061071a1` (`Universal regular cover and native period pullback`).
  Focused build: 9161 jobs; eight importing checks and standard axiom lists.
- B47b: HEAD, this boundary commit (`Compatible positive regular meridian marking`;
  see `git log -1` for its final hash). Focused build: 9163 jobs; two importing
  checks and standard axiom lists. The direct P028 argument gives one correcting
  conjugation. All fifteen signatures match the four records modulo whitespace.
- Comprehensive build passed (10125 jobs), chain passed (9721 jobs), and census
  passed (`38 <= 1648`). All 9209 comprehensive axiom lists and the chain's one
  list use only permitted axioms. Isolation and diff checks are clean.
- The two new root Lib imports were corrected into the import header; the full
  successful build and audits include that correction.
- Closure totals / LCP / Hopf: main theorem `103200 / 0 / 0`, dictionary
  `82474 / 0 / 0`, surface supplier `70813 / 0 / 0`, new marking `72993 / 0 / 0`.
  All existing totals are unchanged. Combined closure runner exited 0; its main
  total also agrees with the independent standard-script result.

### In progress

None.

### Next

Coordinator review and merge of the four boundary commits. No further proof or
check is pending at this seat. Complete results and closure method are recorded
in `ALGEBRA-K7-STAGE6.md`; logs are in the seat scratch directory.

### Blocked

None. No Stage 1–3 or Stage 5 return, supplier wait, or new hypothesis.

## Review fixes 2026-10-29 (N47 packet)

Fix seat (Claude Opus 5.5). Brief `/home/goblin/seats/briefs/fix-stage6-algebra-K7-N47.md`; review
`/home/goblin/s6-notes/review/stage6-algebra-K7-N47-FABLE-REVIEW.md`. Base head 37fcdebc.

### Done

| Item | Commit | Note |
|---|---|---|
| 1 F1 hoist punctured-disc winding helpers | 1a696018 | new FREE module `Lib/Geometry/Complex/Surface/PuncturedDiscWinding.lean`; both private copies removed; 324 public types and definition values of Covering / MeridianEndpoint / PeriodConvention hash-identical before and after |
| 2 F2–F4 PeriodConvention tidy and N47a docstrings | 5f4aa26a | reuse `regularLocus_pathConnected` twice; drop no-op `let := h`; eight mathematical docstrings; public types and values unchanged |
| 3 F5, D1–D3 ledger/receipt notes | d6ba7ddf | receipt section "Review fixes 2026-10-29 (N47 packet)": For the ledger / For the owner; no Lean change |
| 4 receipt items and final gate | see `git log` | comprehensive 10126 jobs, chain 9722, census 38 ≤ 1648, isolation and diff-check clean; closure 103200 / 82474 / 70813 / 72980 (marking −13 from the dedup), 0 LCP / 0 Hopf |

### In progress

None. Review fixes complete.

### Next

Coordinator review and merge. D4 (K8 recertification scope) remains outside this seat.

### Blocked

None.
