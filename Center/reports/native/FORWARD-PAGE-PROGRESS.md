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

# Forward-page Stage 6 — batch 12 progress

Branch `seat/stage6-forward-page-12`, base `a82f0aae` (center/native; the brief names `a3544ccf`,
the seat prompt and the green-dependency field name `a82f0aae`, which is the actual HEAD at start).
Ledger SHA-256 `d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at
start). Records: `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Order: N16, N17, N18, N18a, N18b, N18c, N18d (one commit per node). A node listed under Done
without a hash is the commit that carries that line.

## Done
- N16: 07b05b97 (`Lib/AlgebraicTopology/SingularCochains/H1Character.lean`)
- N17: d1e3d07b (`Lib/Topology/Sheaves/SingularCochainSheaf/AllOpenComparison.lean`)
- N18: eb2d85a9 (`Lib/Topology/Sheaves/SingularCochainSheaf/InjectiveComparison.lean`)
- N18a: a0d869e2 (same file)
- final gate green, receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` § Batch 12

## In progress
- nothing — N16, N17, N18, N18a complete

## Next
- N18b, N18c, N18d once their suppliers land (re-check: `git grep FullCech -- '*.lean'`,
  `git grep refinedLift -- '*.lean'`); destinations per records FP-N18b/c/d

## Blocked
- N18b: waiting on supplier Stage 6 (forward-page N08a: `TopologicalSpace.OpenCover.FullCech.*`,
  batch 9, seat/stage6-forward-page-9) — absent at HEAD
- N18c: waiting on supplier Stage 6 (forward-page N08c, batch 9; and N18b)
- N18d: waiting on supplier Stage 6 (forward-page N14, batch 11; and N18b, N18c); N14b present

## Notes
- `set_option maxHeartbeats 4000000` of the recorded preludes is omitted (seat rule).
- N16 imports additionally `Mathlib.AlgebraicTopology.SingularHomology.HomologyZero` (listed among
  the record's aggregate provider modules) for `H₀ ≅ ℤ` of a path-connected space.
- N17 imports additionally `…SingularCochainSheaf.GlobalUnitPositive` and
  `…SingularCochainSheaf.BarycentricSmallChains` (landed; the global comparison and small chains)
  for the proof of `comparisonOnOpen_homology_isIso`, whose `hLC` binder is unused (kept as
  recorded, `linter.unusedVariables` off for that declaration).
- N18 imports `…SingularCochainSheaf.ResolutionPositive` (the exact augmented complex of the
  recorded `hLC` binder) in place of `…Augmentation`, and
  `Mathlib.CategoryTheory.Abelian.Injective.Resolution` (`ShortComplex.Exact.descToInjective`).
  The comparison theorem is proved once for an arbitrary exact augmented complex
  (`ExactAugmentedCochainComplex.injectiveDesc`, `…injectiveDescHomotopy`; Weibel 2.3.7, the
  Mathlib `InjectiveResolution.desc` construction with the source only exact).
- N18a imports additionally `…SingularCochainSheaf.AllOpenComparison` (N17, flasqueness),
  `Lib.Topology.Sheaves.ConstantCohomologyNaturality` (landed `homToExactAugmented`) and
  `Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives` (`Ext.eq_zero_of_injective`).
  Proof: degree 0 by left exactness of sections (`CochainComplex.isIso_homologyMap_zero_of_isKernel`);
  positive degrees by `Ext.AcyclicResolution.Hom.extIsoHomology_naturality` with `P = ℤ_U`
  (`freeOpen U`), both resolutions being `Ext(ℤ_U, -)`-acyclic (`cohomologyEquiv` and flasque
  restriction; injectivity), and `Ext⁰(ℤ_U, -) = Γ(U, -)` (`evaluatedSectionsIso`).
