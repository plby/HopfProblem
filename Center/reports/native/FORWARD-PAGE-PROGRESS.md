# Forward-page Stage 6 — batch 1 progress

Branch `seat/stage6-forward-page-1`, base `a3544ccf` (center/native). Ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_FORWARD_PAGE_LEDGER.md`, SHA-256
`d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at start).
Records: `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Order: N01, N02, N03, N03a, N03b, N03c, N03d, N06, N06a (one commit per node). A node listed
under Done without a hash is the commit that carries that line.

## Done
- N01: 4158dbde
- N02: 7a1040ef
- N03: 34bc5fd2
- N03a: 35f020ad
- N03b: 02426461
- N03c: 7f7b7c36
- N03d: 88342def
- N06: 928a1973
- N06a: ed5bdef6
- final gate green, receipt Center/reports/native/FORWARD-PAGE-STAGE6.md

## In progress
- nothing — batch 1 complete

## Next
- later forward-page batches (outside this seat)

## Blocked
- none

## Notes
- The recorded preludes carry `set_option maxHeartbeats 4000000`; the seat rules forbid
  `maxHeartbeats` in committed files, so it is omitted (no declaration needs it).
- `Topology.isConnected_preimage_of_closed_connectedFibres` does not use continuity; the binder is
  kept as recorded, with `linter.unusedVariables` disabled for that declaration only.
- N03d: the stalk statement is derived from the sheaf-level isomorphism, which is proved by
  `TopCat.ConstantSheaf.pushforwardHom_isIso` (connected open basis with connected inverse
  images, `inverseImage_pathConnected`) on the base, locally connected as `S²`; the recorded
  body of `degreeZeroUnit_isIso` is kept, with `have` in place of `letI`.
- N06: `LatticeTableHigher.lean` has no `noncomputable section`, so the two quotient
  equivalences are declared `noncomputable def` (types and names as recorded).

# Forward-page Stage 6 — batch 9 progress

Branch `seat/stage6-forward-page-9`, base `a82f0aae` (center/native; `a3544ccf` is an ancestor).
Ledger SHA-256 `d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at start).
Records: `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Order: N07, N08, N08a, N08b, N08c, N08d, N09, N09a, N09b, N09c, N09d, N09e (one commit per node). A
node listed under Done without a hash is the commit that carries that line.

## Done
- N07: 9de57ae5 — `Lib/Topology/Sheaves/FiniteSupport/Cohomology.lean` (new),
  `Lib/Topology/Sheaves/StalkwiseSectionRange.lean` (appended)
- N08: d92515f1 — `Lib/Topology/Sheaves/Cohomology/Cech/SheafificationComparison.lean` (new),
  `Lib/Topology/Sheaves/OpenRestriction/Cohomology.lean` (appended)
- N08a: 221acfa3 — `Lib/Topology/Sheaves/Cohomology/Cech/FullRefinement.lean`, `FullNormalization.lean` (both new)

- N09e: `Lib/Topology/Sheaves/Cohomology/CoveringDimension.lean` (appended)

## In progress
- N08b, partial (14 of 17 outputs): `FullRefinement.lean` appended (B-N08b-1 complete: `refine_id`,
  `refine_comp`, `prismIndex`, `prismIntersection_le`, `prism`, `prism_apply`, `prism_identity`,
  `refinementHomotopy`), `FullNerve.lean` new (B-N08b-3 complete: `totalPrism`,
  `refinementHomotopy_totalPrism`, `refinementMap_id`, `refinementMap_comp`), `FullNormalization.lean`
  appended (B-N08b-2 partial: `coefficientRefinementMap`, `classToRefined` landed; `toOrdered_quasiIso`,
  `toOrderedRefinementHomotopy`, `toOrdered_refinement_homology` open, see Blocked).

- N09, partial: `Lib/Topology/Sheaves/Cohomology/SurfaceCoinvariants.lean` (new; B-N09-1 complete:
  `extensionUnit`, `extensionUnit_isIso`, `extensionToPushforward`, `extensionToPushforward_natural`,
  `extensionToPushforward_stalk_isIso`, `monodromyRelations`, `coinvariants`, `coinvariantQuotient`,
  `coinvariantQuotient_monodromy`, `cellularTopBoundary`, `cellularTopCohomology`); B-N09-2
  (`SurfaceTop.lean`) open, see Blocked.
- N09a, partial: `SurfaceCoinvariants.lean` appended (B-N09a-1 complete: `transportSum`,
  `transportSum_boundary`, `topQuotientSum`, `topQuotientSum_mk`, `topQuotientSum_bijective`,
  `topQuotientSumEquiv`, `transportSum_path_independent`, `coinvariantMap`, `coinvariantMap_mk`,
  `transportSum_natural`); B-N09a-2 open, see Blocked.
- N09b, partial: `SurfaceCoinvariants.lean` appended (B-N09b-1 complete: `extensionTopMap`,
  `extensionTopMap_bijective`, `extensionTopEquiv`, `topComparison`, `topComparison_extension`,
  `topComparison_oriented_cell`); B-N09b-2 open, see Blocked.
- N09c, partial: `SurfaceCoinvariants.lean` appended (B-N09c-1 complete: `cellularCoefficientMap`,
  `topQuotientSum_natural`, `topComparison_natural`, `leftCoefficient_equivariant`,
  `coinvariantLeftPairing`, `coinvariantLeftPairing_mk`), `SurfacePairing.lean` new (B-N09c-2
  complete: `SheafBilinear`, `leftSectionMorphism`); B-N09c-3 open, see Blocked.
- N09d, partial: `SurfaceCoinvariants.lean` appended (B-N09d-1 complete: `rightCoefficient`,
  `rightCoefficient_equivariant`, `coinvariantRightPairing`, `coinvariantRightPairing_mk`,
  `transportSum_rightPairing`), `SurfacePairing.lean` appended (B-N09d-2 complete:
  `rightSectionMorphism`); B-N09d-3 open, see Blocked.

## Next
- nothing further in this batch is reachable without the two blocked inputs (the algebraic boundaries, which
  depend only on B-N07-1 and B-N09-1); N08b remainder (see Blocked)

## Blocked
- RESOLVED 2026-11-09 by seat stage6-forward-page-9-2 (see continuation block below) for N08b, N08c,
  N08d. Original note: N08b `toOrdered_quasiIso`, `toOrderedRefinementHomotopy`, `toOrdered_refinement_homology`, and with
  them N08c, N08d, N09, N09a, N09b, N09c, N09d: all three need the chain homotopy between the
  identity of the full Čech complex and the alternation projector (Stacks 01FG, Godement II.5.2;
  the explicit formula is a double sum over positions and shuffles, whose verification both sources
  omit). The statements are correct; the inhabitant is a large self-contained formalisation, not a
  mismatch. `OrderedCech.refinementMap` is built from `alternatingEvaluation`, so the square with
  `toOrdered` commutes only up to exactly this homotopy.

## Notes
- The recorded preludes carry `set_option maxHeartbeats 4000000`; omitted (seat rule); nothing needs it.
- N07: `finiteSkyscraperIso` is `asIso` of the comparison `toFiniteSkyscraper` (`biproduct.lift` of the
  skyscraper adjoints of the identities of the stalks), an isomorphism on every stalk. Biproduct
  preservation over a `Type u` index for an additive functor is obtained from finite-product
  preservation (`preservesBiproductsOfShape_of_additive`, private). `cohomologyTwo_map_bijective`
  factors `f` through `Abelian.image f`; the kernel window of the long exact sequence is the private
  `hMap_bijective_of_subsingleton_kernel`, the cokernel window is Lib's
  `Ext.postcomp_f_two_bijective_of_subsingleton_quotient` (elaborated before `exact`: unifying it
  against the expected type first unfolds `Ext` and times out).
- N08: the presheaf comparison is proved directly on cochains (Godement II.5.10): a morphism whose
  sheafification is an isomorphism is locally bijective (`GrothendieckTopology.W_iff`,
  `W.isLocallyInjective`, `W.isLocallySurjective`), its sectionwise kernel and cokernel presheaves
  are locally zero, and `exists_refinement_pullback_eq_zero_of_isLocallyZero_of_isZero_empty` kills
  their cochains on refinements. Lib's long exact Čech sequence is for sheaf sequences and is not
  used. `terminalCohomologyEquiv` follows the recorded body; the file now imports
  `Lib.Topology.Sheaves.Cohomology.AddCommGroup` for the group structure on `Sheaf.H`.
- N08a: the full complex is built pointwise on functions of index tuples; d² = 0 follows the pair
  bijection of the ordered proof (`Fin.removeNth_removeNth_eq_swap`). Degree transports in the total
  complex are a `subst`-defined `degreeCast` with commutation lemmas; the recorded
  `totalDifferential_component` keeps its `cast (by congr 2 <;> omega)` (the `unnecessarySeqFocus`
  linter is switched off for that statement only). Helper definitions used in exposed bodies
  (`degreeCast`, `totalComponent`, `refineTotal`, `evaluate`) are public; private names cannot
  appear in `@[expose]`d definitions.
- N08b: `prism_identity` is reduced to a combinatorial identity for an arbitrary function on tuples
  (`prism_sum_identity`, private): the off-diagonal terms cancel through the piecewise pair bijection
  on `Fin (a + 1) × Fin (a + 2)`, the two diagonals telescope to the two ends of the prism. The
  homotopy `refinementHomotopy` has sparse components `prismHom` (a `dite` on `j + 1 = i`) whose
  value is the negative of `homotopyPrism` transported by `totalDegreeCast`; `totalPrism` is
  `homotopyPrism`. `classToRefined` follows the recorded body with the cocycle condition read off
  `complex_d`.
- N09e: covering dimension of the sphere from `SphereTwo.hasCoveringDimensionLE_two_of_homeomorph`,
  Čech vanishing from `cechCohomology_isZero_of_coveringDimensionLE`, transport to `Sheaf.H` through
  the component at `F` of `cechCohomologyToExt`, which is an isomorphism because the two delta
  morphisms compose to identities. The compact Hausdorff space is paracompact by instance. The
  composite identities are read off degreewise with `congrArg` (the recorded `TopCat.Sheaf`
  statements do not rewrite under the `Sheaf` instances).

# Forward-page Stage 6 — batch 9 continuation progress (2026-11-09T02:34:54+01:00)

Branch `seat/stage6-forward-page-9-2` from `seat/stage6-forward-page-9` @ `4939216e` (base `a82f0aae`).
Ledger SHA-256 `d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at start).
Scope: N08b remainder, N08c, N08d. A line under Done without a hash is the commit that carries it.

## Done
- alternation homotopy (helper): 732ab795 — `Lib/Topology/Sheaves/Cohomology/Cech/FullAlternation.lean`
  (new): functions on tuples with coboundary, cone, alternation; the cone homotopy
  `TupleFunction.homotopy` with `h δ + δ h = 1 - A` (acyclic carriers, apex the first entry);
  `alternation`, `alternationHomotopy`, `alternationHomotopy_spec` on full Čech cochains.
- N08b remainder: `FullNormalization.lean` appended: `fromOrdered`, `fromOrdered_toOrdered`,
  `toOrderedHomotopy`, `toOrderedHomotopyEquiv`, `toOrdered_quasiIso`, `refinementMap_eq_fromOrdered`,
  `toOrderedRefinementHomotopy`, `toOrdered_refinement_homology` — N08b complete (17/17).

- N08b remainder: 697d6db8; unused-import cleanup: a7bb9e7e
- N08c B-N08c-1 (`TotalComparison.lean`, 18/18 outputs): ea3c8a6e (refinement system, sheafification,
  sections, coefficient maps, augmentation), 46249956 (`sectionAugmentation_isIso`; `CycleLift.lean` appended),
  a5b199b4 (`totalComparison`, `_on_cover`, `_independent`), e004afd1 (`FullLocalRefinement.lean` new:
  `exists_refinement_forall_tuple`), 482d69d2 (`LocalExactness.lean` new; `cone_locally_exact`; recorded-style
  `show` ascriptions on the `f`-summands, which are only defeq to the `d`-summands), 63b4e953 (staircase
  `exists_refinement_cone_coboundary`, `totalComparison_isIso`)

- N08c B-N08c-2 (`Hypercohomology.lean`, 11/11): 8e56dbce — N08c complete (29/29)
- N08d B-N08d-1 (`TwoBoundary.lean`): 3eb1de60; B-N08d-2 (`TotalBoundary.lean`): 57ed234b, 85755dff —
  N08d complete (8/8)
- final gate green, receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Batch 9 continuation"

## In progress
- nothing — scope complete

## Next
- out of scope here: N09 B-N09-2 and the geometric halves of N09a–d (Stage-5 amendment)

## Blocked
- none in this scope

# Batch 11 — 2026-11-09T06:29:28+01:00

Branch `seat/stage6-forward-page-11` from `seat/stage6-forward-page-9-2` @ `655924a8` (verified at start).
Ledger SHA-256 seen at start: `9bd9eaa739d914ea905e9474030510d857d33ef764e6e52cfecf22526a624fff`; records verified
against the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.
Scope: N14, N14a, N15, N15a, N15c (one commit per node). A line under Done without a hash is the commit
that carries it.

## Done
- N14 (B-N14, 9/9 outputs, `Cech/TwoBoundary.lean` appended): 53ba0583
- N14a (B-N14a, 2/2 outputs, `Ext/CochainTransgressionHomology.lean` appended): d035d214
- N15 (B-N15, 21/21 outputs, `Lib/Algebra/Homology/MappingFibreSections.lean` new, registered in `Lib.lean`): 6fb6b2c9
- N15a (B-N15a, 6/6 outputs, same file appended): 8977329a
- final gate green (at 8977329a), receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Batch 11"

## In progress
- nothing — scope complete except N15c (blocked)

## Next
- N15c once N15b has landed (outside this seat)

## Blocked
- N15c: waiting on supplier Stage 6 (N15b). The record's signatures name
  `CategoryTheory.CochainComplex.MappingFibre.sectionsCohomologyEquiv` and
  `CategoryTheory.CochainComplex.MappingFibre.globalTransgressionBoundary` (N15b outputs, dependency boundaries
  B-N15b-1/B-N15b-2), which do not exist at 655924a8; N15b is out of scope (Stage-5 amendment of N11/N11a).
