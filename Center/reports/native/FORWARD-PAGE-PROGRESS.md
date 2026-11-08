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
- N08a: `Lib/Topology/Sheaves/Cohomology/Cech/FullRefinement.lean`, `FullNormalization.lean` (both new)

## In progress
- N08b (`FullRefinement.lean`, `FullNormalization.lean` appended; `FullNerve.lean` new)

## Next
- N08c, N08d, N09, N09a, N09b, N09c, N09d, N09e

## Blocked
- none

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
