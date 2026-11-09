# Homology receipts (P7) — Stage 6 receipt

Model: Claude Opus 5.5 (claude-opus-5-5), effort as set for this seat (claude, high).
Date: 2026-11-09 (`date -Is` 2026-11-09T00:44+01:00 at start, 02:54+01:00 at the final gate).

Branch `seat/stage6-homology-receipts` in `/home/goblin/hopf-stage6-homology-receipts`.
Base `83efa81164fdc91a848c6bd41be0b10e0bdbfc8a` (verified). Ledger
`CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md` SHA-256
`8890f1156a24d1ad23da5f63c4a40d7c35ed7f6ae630fe76f0cd3191c320c3e2` (verified). center/native merged
in on the coordinator's supplier updates: `1640da61` (Poincaré duality, as `70d734b3`), `6b4a4c2e`
(cusp-fibre stalk packet and K9, as `ca7f1f9f`), `f68e5459` (forward-page batch 8, batch 9 partial,
as `a511967b`).

## Boundaries done (27 boundaries, 39 new public outputs)

Focused check per boundary: `lake.sh build <destination module>`, `#check` of every new output
compared with its recorded `destination_type_certificate` (pp.universes, pp.proofs; equal up to
auxiliary `_proof_N` names and `Bool.true`/`true` in elaborated `norm_num` proofs), and
`#print axioms` of every new output = `[propext, Classical.choice, Quot.sound]`. Probes added to
`Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`.

| boundary | node | commit | outputs |
|---|---|---|---|
| H01 | N01 | `427db512` | `Center.Native.Homology.nativeTopology_zero` |
| H02 | N01a | `48c4e73d` | `Center.Native.Homology.projectionTopology_zero` |
| H03 | N03 | `941a49b1` | `PoincareDuality.simplyConnected_lowCohomology`, `TopCat.SingularCochainSheaf.constantSheaf_lowCohomology` |
| H04 | N04 | `2912991d` | `CategoryTheory.Abelian.SpectralObject.finalGradedPieceAddEquivSubgroup`, `CategoryTheory.Abelian.SpectralObject.finalGradedPieceAddEquivSubgroup_apply` |
| H05 | N05 | `b5788cde` | `DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective_add`, `DerivedCategory.homAddEquivCoyonedaHomologyOfIsKInjective`, `CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyEquiv_add`, `CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyAddEquiv` |
| H06 | N06 | `0be68316` | `CategoryTheory.Abelian.SpectralObject.firstDifferential_bijective_of_lowTotal` |
| H07 | N07 | `de1747e9` | `CategoryTheory.Abelian.SpectralObject.lowerDifferentials_bijective_and_lowTotal_subsingleton` |
| H08 | N08 | `d0b6332a` | `PoincareDuality.homology_two_to_five_of_cap_surjective` |
| H09-N09aa | N09aa | `15b3026f` | `Center.Native.Homology.nativeMarkingBasepoint` |
| H09-N09aba | N09aba | `3a18e9fb` | `Center.Native.Homology.nativePuncturedBaseData` |
| H09-N09ad | N09ad | `4353523b` | `Center.Native.Homology.zeroInverseImageOpen` |
| H09-N09ae | N09ae | `8354b10d` | `Center.Native.Homology.zeroInverseImageOpen_coe` |
| H09-N09af | N09af | `323e1408` | `Center.Native.Homology.zeroInverseImage_restriction_square` |
| H09-N09ag | N09ag | `6d39613b` | `Center.Native.Homology.nativeTraversalMarking` |
| H09-N09ah | N09ah | `d9401f11` | `Center.Native.Homology.nativeParabolicEndpoint` |
| H09-N09aha | N09aha | `bf330fe1` | `Center.Native.Homology.nativeParabolicEndpoint_surjective` |
| H09-N09aj | N09aj | `ee040c6e` | `Center.Native.Homology.NativeParabolicCover`, `Center.Native.Homology.nativeParabolicDeckAction` |
| H09-N09ak | N09ak | `dcedbbca` | `Center.Native.Homology.nativeParabolicProjection`, `Center.Native.Homology.nativeParabolicCovering`, `Center.Native.Homology.nativeParabolicBasepoint` |
| H09-N09al | N09al | `0dd73413` | `Center.Native.Homology.nativeIntermediate_equivariant` |
| H09-N09ala | N09ala | `af7ea33c` | `Center.Native.Homology.nativeIntermediate_over` |
| H09-N09alb | N09alb | `da18575d` | `Center.Native.Homology.nativeParabolicBasepoint_eq` |
| H09-N09an | N09an | `e40e6867` | `Center.Native.Homology.nativeFundamentalMarking` |
| H09-N09aq | N09aq | `40f33ec4` | `Center.Native.Homology.nativeParabolicCoefficientAction` |
| H09-N09as | N09as | `3dd2c075` | `PrincipalCoverLocalSystem.StalkComparisonData.pullback` |
| H19 | N22 | `55ec14f7` | `Center.Native.Homology.totalCohomologyAddEquiv_zero`, `Center.Native.Homology.totalCohomologyAddEquiv_zero_toEquiv`, `Center.Native.Homology.independentLowTotal_zero` |
| H23 | N24 | `2621da18` | `PoincareDuality.fourCapSurjections_of_isPoincareDuality` |
| H25 | N24b | `186b458f` | `Center.Native.Homology.nativeEuclideanChart`, `Center.Native.Homology.nativeOrientation_zero`, `Center.Native.Homology.nativeFourCapSurjections` |

Supplier certificates also checked: `PoincareDuality.isPoincareDuality` (PD N21, landed by the merge)
matches its recorded type.

FREE theorems of the packet now proved: A (`firstDifferential_bijective_of_lowTotal`), B
(`lowerDifferentials_bijective_and_lowTotal_subsingleton`), C
(`homology_two_to_five_of_cap_surjective`), E (`simplyConnected_lowCohomology`,
`constantSheaf_lowCohomology`), the additive abutment (N05), the bottom stable endpoint (N04), the
stalk-comparison pullback (N09as) and the four cap surjections (N24, and N24b on `X₀` with the
landed P-1).

## Waits (no boundary returned to Stage 5 or Stages 1–3)

- H09-N09abb: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via —
- H09-N09ab: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via H09-N09abb
- H09-N09ac: waiting on supplier Stage 6 (FP:N09); direct FP:N09; via H09-N09ab
- H09-N09ai: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via —
- H09-N09ao: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via —
- H09-N09ap: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao
- H09-N09ar: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ai
- H09-N09at: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ar
- H09-N09au: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09at
- H09-N09av: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09at
- H09-N09aw: waiting on supplier Stage 6 (FP:N12); direct —; via H09-N09ao
- H09-N09ax: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ai, H09-N09ao, H09-N09ap, H09-N09at, H09-N09av, H09-N09aw
- H09-N09ay: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao, H09-N09at, H09-N09au, H09-N09av, H09-N09ax
- H09-N09az: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ao, H09-N09ap, H09-N09at, H09-N09ax
- H09-N09aaa: waiting on supplier Stage 6 (FP:N12); direct FP:N12; via H09-N09ai, H09-N09ao, H09-N09ap, H09-N09ar, H09-N09at, H09-N09aw
- H10: waiting on supplier Stage 6 (FP:N10, FP:N12); direct FP:N10; via H09-N09at, H09-N09ay
- H11: waiting on supplier Stage 6 (FP:N10, FP:N12); direct FP:N10; via H09-N09at, H09-N09ay
- H12: waiting on supplier Stage 6 (FP:N10, FP:N12); direct —; via H10, H11
- H13: waiting on supplier Stage 6 (FP:N10, FP:N10b, FP:N12); direct FP:N10, FP:N10b; via H10, H11
- H14: waiting on supplier Stage 6 (FP:N10, FP:N11, FP:N12); direct FP:N11; via H10, H11, H12
- H16: waiting on supplier Stage 6 (FP:N10, FP:N12); direct —; via H09-N09aaa, H09-N09ap, H09-N09at, H09-N09az, H10, H11, H12
- H15: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23); direct FP:N11, FP:N11a, FP:N23; via H09-N09ab, H09-N09ac, H09-N09at, H09-N09av, H12, H13, H14
- H17: waiting on supplier Stage 6 (FP:N12, FP:N23); direct FP:N23; via H09-N09at, H09-N09av
- H18: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23); direct FP:N21b, FP:N23; via H12, H13, H15, H17
- H20: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct FP:N10b, FP:N25b; via H12, H13, H14, H15, H16, H17, H18
- H24: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H20
- H26: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H24
- H27: waiting on supplier Stage 6 (FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N21b, FP:N23, FP:N25b); direct —; via H26

Missing or incomplete supplier boundaries at `a511967b`: FP N09, N09b, N09c, N09d, N10, N10a,
N10b, N11, N11a, N12, N21b, N23, N23a–N23e, N25b (forward-page batches 9 rest, 10, 11, 13–15,
FP-12 N18b–d per the coordinator). The final node N26 (`closedCenter_homologyReceipts`) is not
reached, so the Placeholders-free endpoint wrapper is not added yet.

## Lib/Center edits outside the new declarations

- `Lib/Geometry/Complex/Surface/Covering.lean`: `prependAction` made public and the public wrapper
  `RiemannSurface.isQuotientCoveringMap_pathCoverProjection` of the existing private
  `isQuotientCoveringMap_projection` added (needed by N09ak; no proof term changed).
- Recorded preludes' `set_option maxHeartbeats 4000000` omitted (seat rule); nothing needs it.
- Imports beyond the records' `imports` fields (all inside the allowed layers): `HomologyTopology.lean`
  (`Center.Native.CharacterSection`, `Center.Native.CuspFibre.Geometry`, `Lib.Geometry.Toric.A2.HomologySurjectivity`,
  for the three fibre models); `HomologyReceipts.lean` (`Center.Native.LowerPage`, where the supplier
  `totalCohomologyEquiv` lives, and `Center.Native.HomologyTopology`); `ThreeColumnProducts.lean`
  (`Mathlib.Tactic.Linarith`, `Mathlib.Tactic.IntervalCases`, non-`public`);
  `SingularCochainSheaf/SimplyConnected.lean` (`…Vanishing`, `…CoefficientNormalization`).
- Abbreviations in the waiting lists: `FP:N23` stands for N23 and N23a–e, `FP:N09` for N09 and N09b–d,
  `FP:N10` for N10 and N10a.
- N05 and N09as sit in reopened namespaces declaring the recorded `universe u v w` / `u uF uG`
  order, so the universe parameters match the certificates.
- `@[instance_reducible]` on the class-valued defs of N09aj, N09aq, N24b; one
  `set_option linter.unusedVariables false in` for the recorded binder of N09aba.

## Final checks (at `a511967b` plus the report commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  Build completed successfully (10271 jobs).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: Build completed successfully (9803 jobs).
- All `#print axioms` lines of the gate: only `propext`, `Classical.choice`, `Quot.sound`; no
  `sorryAx`.
- Isolation greps (`--include='*.lean'`): Lib→Shared/Hopf/Center/W4W1 0, Shared→Hopf/Center 0,
  Center→Hopf 0, Center→W4W1 0.
- `git diff --check 83efa811 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: ratchet
  PASS: 38 <= baseline 1648.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0
  from modules with prefix Hopf` (unchanged; the final node has not landed).

## Unsure about

- The visibility change in `Covering.lean` is an API addition to a FREE file not named in the N09ak
  record (which cites the landed generic covering file); a reviewer may prefer a Stage-5 note.
- Certificate comparison is textual on `#check` output; the two normalizations above concern only
  elaborated proof terms inside types.
