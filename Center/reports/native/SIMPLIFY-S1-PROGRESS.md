# S1 — Stage 6 progress (cone points by the Wang sequence)

Branch `seat/stage6-simplify-S1` from `center/native @ 62194e21`. Ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_WANG_LEDGER.md`, SHA-256
`dda517b6876f5913f017cebe318b71362b81b9b71142c8a0cdcd9a90fbe6efd5` (verified). Brief
`/home/goblin/seats/stage6-simplify-S1/SEAT.md`. Lake only through
`/home/goblin/seats/stage6-simplify-S1/lake.sh` with the git env triple exported.
Receipt (kept current): `Center/reports/native/SIMPLIFY-S1-STAGE6.md`.

## Done

- N01 (W01): reuse-only boundary, no commit (retained declarations checked against the recorded
  types; focused check green).
- N02 (W02): `CyclicIntegralAlgebra.positive_nsmul_injective`. Commit `00b537d5`.
- N03 (W03): new modules `Lib/AlgebraicTopology/SingularCochains/RelativeCup.lean` (relative cup
  product, naturality, forgetting, homotopy invariance of relative cohomology via the cylinder and
  the five lemma) and `Lib/Topology/MappingTorus/RelativeCohomology.lean` (cohomology of a binary
  sum, the ends of the cylinder, the suspension isomorphism, `ε ∪ pr₂^*`, naturality, the
  connecting homomorphism on representatives, the collar retraction, excision of the fibre and
  `cut_bijective`). Both registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`. Commit: see
  git log `(S1-N03)`.

- N04 (W04): new module `Lib/Topology/MappingTorus/Cohomology.lean` (the cohomological Wang
  sequence and its naturality). Commit: see git log `(S1-N04)`.

- N05 (W05): `CyclicIntegralAlgebra.powerNorm` and new module
  `Lib/Topology/MappingTorus/UnrollingCohomology.lean` (strips, unrolling, product splitting).
  Commit: see git log `(S1-N05)`.

- N06 (W06): primitive kernel tori in `LatticeTorus.lean`, new module
  `Lib/Topology/MappingTorus/RestrictionCohomology.lean`. Commit: see git log `(S1-N06)`.

- N07 (W07): norm/extension/image algebra in `CyclicIntegralAlgebra.lean`, new module
  `Lib/Topology/MappingTorus/ImageCohomology.lean`. Commit: see git log `(S1-N07)`.

- N08 (W08): new CHARGED module `Center/Native/FinitePointWang.lean` (monodromy period, signed
  norms); retained exterior data checked. Commit: see git log `(S1-N08)`.

- N09 (W09): cohomology of the quotients, ranks, injectivity of the cover pullback, in
  `Center/Native/FinitePointWang.lean`. Commit: see git log `(S1-N09)`.

- N10 (W10): the two invariant subtori, in `Center/Native/FinitePointWang.lean`. Commit: see git
  log `(S1-N10)`.

- N11 (W11): the product-coordinate images, in `Center/Native/FinitePointWang.lean`. Commit: see
  git log `(S1-N11)`.

- N12 (W12): marked images and signed transport, in `Center/Native/FinitePointWang.lean`. Commit:
  see git log `(S1-N12)`.

- N13 (W13): invariant bases, indices and common lines, in `Center/Native/FinitePointWang.lean`.
  Commit: see git log `(S1-N13)`.

- N17 (W17): reuse-only, the four `SingularCohomologyCoverTransfer` declarations checked; no commit.

- Review fixes (2026-10-22, review `stage6-simplify-S1-FABLE-REVIEW.md`, findings 1, 2, 3, 5, 6):
  commit `dfaaef5d` (code) and the receipt commit; details in the receipt section "Review fixes".
  Unrealized consumer edges (N06 six outputs; N07 `imageIndexEquiv`, `imageIndexEquiv_vertical`,
  `norm_multiple_in_range`, `freeExtensionEquiv_left/_right`) are recorded there for the
  coordinator.

## Next

N14, N15, N16, N18, N19 once the cone-point supplier implementations (N42a–j, N43a–e, N44, N46h:
`Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean` and the three
`EquivariantSliceComparison` declarations) are present at HEAD; nothing else remains.

Signature probe tooling (scratch, not committed): `/home/goblin/.claude/jobs/06995e68/tmp/mkprobe.py
<node> <imports>` turns the ledger's signature blocks into `example : ∀ binders, type := @name`
checks (and `rfl` checks of recorded bodies); `mkax.py <node>` lists the outputs with their
files; `addaudit.py <node> Lib/AxiomAudit.lean` appends the audit probes.

## Blocked

- N14: waiting on supplier Stage 6 (cone-points N42f, N42h, N43c, N43e).
- N15: waiting on supplier Stage 6 (cone-points N42h, N43c).
- N16, N18: waiting on supplier Stage 6 (cone-points N42h, N43c), through N15.
- N19: waiting on supplier Stage 6 (cone-points N42a–N42j, N43a–N43e, N44, N46h).

## B1 move (2026-10-23)

Branch `seat/move-simplify-S1-retire` from `center/native @ 792736b3`; brief
`/home/goblin/seats/briefs/move-simplify-S1-retire.md`; spec: the Stage-6 instruction table of
`/home/goblin/s6-notes/S6-W1-W4/CONE_POINTS_WANG_B1_RETIREMENT_RECEIPT.md`; amended ledger SHA-256
`6080464c…823a0b` (verified at start). Lake only through
`/home/goblin/seats/move-simplify-S1-retire/lake.sh`; scratch `/home/goblin/.claude/jobs/06995e68/tmp/move-S1/`
(environment-diff probes `envdiff-*.lean` and their outputs there). Receipt: section
"B1 move (2026-10-23)" of `SIMPLIFY-S1-STAGE6.md`.

Steps (status, commit):

1. LatticeTorus six → `Unused/AlgebraicTopology/SingularCochains/LatticeTorus.lean`, audit lines
   moved, registered in `Unused.lean`: done (commit `46629e3f`; `lake.sh build Lib Center Lib.AxiomAudit Unused` green, 9751 jobs).
2. CyclicIntegralAlgebra five → `Unused/RepresentationTheory/CyclicIntegralAlgebra.lean`, audit
   lines moved, registered in `Unused.lean`: done (`ffb0fa1a`; `lake.sh build Lib Center Lib.AxiomAudit Unused` green,
   9752 jobs).
3. Environment diff after, final checks, receipt commit: done (receipt section "B1 move
   (2026-10-23)" of `SIMPLIFY-S1-STAGE6.md`, commit "docs(Center): receipt of the B1 move"). Nothing
   left of the B1 move.

## Continuation: seat `stage6-simplify-S1-2` (started 2026-11-08T21:59+01:00)

Branch `seat/stage6-simplify-S1-2` from `seat/stage6-cone-sheaf-naturality @ c0242c33` (verified
`git rev-parse HEAD` = `c0242c330e83b349d3fa6f9fb2059726329dfea4`). Wang ledger SHA-256
`6080464cd0212c9dc8bbd89eac195ad28281ec4e0fb5ecec5937c74862823a0b` (verified). Brief
`/home/goblin/seats/stage6-simplify-S1-2/SEAT.md`; Lake only through
`/home/goblin/seats/stage6-simplify-S1-2/lake.sh` with the git env triple. Scratch (probes,
logs, `lean.sh`/`lake.sh` env wrappers, `mkprobe.py`, `mkax.py`, `addaudit.py`):
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-simplify-S1-2/`. All five nodes go to the new file
`Center/Native/FinitePointSpecialization.lean` (registered in `Center.lean`, probes in
`Center/Proof/AxiomAudit.lean`).

Updated 2026-11-08T22:55+01:00.

### Done

- N14 (W14): `directImage`, `Stalk`, `cofinal_evaluation`, `positive_evaluation_isIso`,
  `zero_evaluation_isIso`, `integerCoefficients`, `integerCohomology`, `integerCohomology_apply`,
  `epsilon`, `epsilon_apply`. Commit: see git log `(S1-N14)`.
- N15 (W15): the 17 outputs (`puncture` … `sliceEvaluation_change`). `nu` is evaluation at the
  chosen punctured point `puncturedPoint` of `sliceEvaluation`; `sliceEvaluation_eq` (independence
  of the point), bijectivity through `toLocalSystem` + `translateSection` (r ≥ 1) and
  `zeroClass` + `constantClass` (r = 0); `specialization_square` through `sliceHomotopy`.
  Commit: see git log `(S1-N15)`.
- N16 (W16): `specialization_injective`, `specialization_range`. Commit: see git log `(S1-N16)`.
- N18 (W18): the nine outputs. Commit: see git log `(S1-N18)`.
- N19 (W19): `extends_iff`, `both_finite_conditions_1/2/3`. Commit: see git log `(S1-N19)`.

### Next

Final gates (full build, chain, audits, greps, closure) and the receipt's final section. (Old N19
plan, done: `extends_iff` from `specialization_germ`, `regularRestriction_square` and injectivity of
`nu`; `both_finite_conditions_*` from `Submodule.map_comap_eq`, `specialization_range`,
`common_lines`, `line_intersection_N18e/f/g` and an intersection of two lines in a torsion-free
direction.) (Old note on N18 kept for reference:
(`regularGenerator` = image of the generator of `TorusInvariants`, identified with γ, q, h;
`regularRestriction` via `toLocalSystem`/`regularSheafIso` of the restriction of global regular
sections).)

Performance note for a resuming agent: in this file, state lemmas with a *variable* base point
(`y : regularOpen`, `y : CompactBase`) and combine `have`s by `Eq.trans`/`congrArg`; rewriting
or `rfl` across `regularMkOpen e` ↔ `baseMk z` forms times out.

### Blocked

Nothing.
