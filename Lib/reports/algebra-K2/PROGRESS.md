# K2 Stage 6 progress (projector–exchange core, N01–N37)

Resume from this file and `ALGEBRA-K2-STAGE6.md`.  Contract: ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_PROJECTOR_EXCHANGE_CORE_LEDGER.md` (SHA-256 16f34c35…), §2
records and §3 boundary table.  Elaborated signature skeletons (with `sorry`) of every node are in
`/home/goblin/seats/align-algebra-K2/scratch/revision-probes/ProjectorExchange_<File>_InterfaceCheck.lean`
(production profile, identical signatures); the per-boundary helpers used by this seat are in
`/home/goblin/.claude/jobs/06995e68/tmp/algebra-K2/` (`sigcheck.py N..`, `axcheck.sh Module names..`,
`audit_append.sh [-h Module] names..`).

## Done

All 36 boundaries (N01–N37) committed:

| Boundary | Nodes | Commit | Subject |
|---|---|---|---|
| B01 | N01 | `eafe3c53` | feat(Lib): projector–exchange pairs |
| B02 | N02 | `49881c7c` | feat(Lib): complementary idempotents of a projector–exchange pair |
| B03 | N03 | `1f7d5ca1` | feat(Lib): the exchange isomorphism of a projector–exchange pair |
| B04 | N04 | `afb1ecbf` | feat(Lib): intertwiners and the commutant of a projector–exchange pair |
| B05 | N05 | `fc6d2719` | feat(Lib): matrix units of a projector–exchange pair |
| B06 | N06 | `a934a20d` | feat(Lib): the universal algebra of a projector–exchange pair is M₂(R) |
| B07 | N07 | `7df8fc14` | feat(Lib): the matrix representation of a projector–exchange pair |
| B08 | N08 | `24366c5e` | feat(Lib): kernel and image of the matrix representation of a pair |
| B09 | N09 | `ffaf1843` | feat(Lib): integral summands of a projector–exchange pair |
| B10 | N10 | `a696d1b4` | feat(Lib): the rank-two integral exchange basis |
| B11 | N11 | `39fdafc2` | feat(Lib): triangle operators of a projector–exchange pair |
| B12 | N12 | `79d758d8` | feat(Lib): polynomial identities and units of the triangle operators |
| B13 | N13 | `780a799f` | feat(Lib): integer powers of the peripheral unipotent |
| B14 | N14 | `7861dc23` | feat(Lib): exact finite orders of the triangle operators in rank two |
| B15 | N15 | `dc7d4b57` | feat(Lib): infinite peripheral order and the framed nilpotent |
| B16 | N16 | `d82c63bd` | feat(Lib): triangles and framed triangles |
| B17 | N17 | `42528447` | feat(Lib): the framed basis of a triangle and the recovery sign |
| B18 | N18 | `bd5cbb30` | feat(Lib): recovering a projector–exchange pair from a framed triangle |
| B19 | N19 | `d16724c7` | feat(Lib): rational invariants of a triangle on a rank-two lattice |
| B20 | N20 | `d2e8ecdf` | feat(Lib): the primitive kernel of a triangle and basis completion |
| B21 | N21 | `48f2d355` | feat(Lib): every triangle on a rank-two lattice is framed |
| B22 | N22 | `5a48f585` | feat(Lib): the natural correspondence between pairs and triangles in rank two |
| B23 | N23 | `756bdcc4` | feat(Lib): integral conjugacy of projector–exchange pairs |
| B24 | N24 | `4bb2649d` | feat(Lib): intertwiners of projector–exchange pairs in rank two |
| B25 | N25 | `887104f4` | feat(Lib): orientation signs and oriented conjugacy of pairs |
| B26 | N26 | `d8a241d0` | feat(Lib): both orientation classes of pairs occur |
| B27 | N27 | `dc891563` | feat(Lib): the triangle representation of the free product of orders three and four |
| B28 | N28 | `035338c9` | feat(Lib): the triangle representation has image SL₂(ℤ) |
| B29 | N29 | `f676f2fb` | feat(Lib): a nontrivial word in the kernel of every triangle representation |
| B30 | N30 | `b7e68717` | feat(Lib): rank restrictions for the nilpotent of a pair |
| B31 | N31 | `d227401e` | feat(Lib): the universal square of the exchange element |
| B32 | N32 | `a6021c9a` | feat(Lib): exclusion of conjugates by a vector with 2 v ≠ 0 |
| B33 | N33 | `a55611e4` | feat(Lib): eigenvector obstruction and scalar extension |
| B34 | N34 | `44cd2705` | feat(Lib): even-rank examples and the trivial-summand obstruction |
| B35 | N35 | `e5affa97` | feat(Lib): the characteristic-two collapse of the triangle orders |
| B36 | N36, N37 | `a496bfd1` | feat(Lib): local orders do not force the triangle relations |

## Next

Nothing in the packet: the coordinator's comprehensive gate (final checks already run, see the
receipt).

## Blocked / returns

None.

## Review fixes (2026-10-23)

Fix seat (Claude Opus 5.5) for the zero-context review
`/home/goblin/s6-notes/review/stage6-algebra-K2-FABLE-REVIEW.md` (MERGEABLE WITH FIXES), brief
`/home/goblin/seats/briefs/fix-stage6-algebra-K2.md`.  One commit per finding; review §6 is not in
scope (owner decision pending).  Scratch `/home/goblin/.claude/jobs/06995e68/tmp/fix-K2/`.

| Item | Finding | Status | Commit |
|---|---|---|---|
| 1 | F2 — drop `set_option linter.unusedVariables false` on `intertwiner_eq_zsmul` | done | `6082b6c5` |
| 2 | F3 — `ringHomPair`/`mapPair`, `toLinRingHom`, `toMatrixRingHom` defined once | done | `6ffab404` |
| 3 | F4 — Mathlib originals for `finrank_map_equiv`, `noZeroSMulDivisors`, `zsmul_linearMap_apply`, `pow_mod_of_pow_eq_one` | done (`zsmul_linearMap_apply` diamond-forced → private; `irreducible_of_natDegree_eq_two` profile-forced, kept) | `7e6ab585` `08c0f987` `53ec9e90` `ab24f97b` `2b6a2af3` |
| 4 | F5 — proof-device helpers `private` | done | `520d92da` |
| 5 | F6 — public `orientationSign_reversePair` | done | `6621a58d` |
| 6 | F1/F7/F8 — receipt notes (permutation witness, diamond recipe, de-facto outputs) | done | this commit (see log) |

Review fixes: complete (final checks in the receipt, section "Review fixes — final checks").
