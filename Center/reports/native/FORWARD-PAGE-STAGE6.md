# Forward-page Challenge — Stage 6 receipts

## Batch 1 — 2026-11-09

Seat `stage6-forward-page-1`, model Claude Opus 5.5, effort low (implementation seat).
Branch `seat/stage6-forward-page-1`, base `a3544ccf` (verified `git rev-parse HEAD` before editing).
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_FORWARD_PAGE_LEDGER.md`, SHA-256
`d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified, matches the frozen GO).
Records read from `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Every boundary: focused `lake.sh build <destination module>` green, then a separate importing
file `#print axioms` for every public output: all within `[propext, Classical.choice, Quot.sound]`.
No new registered hypothesis; no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

| Node | Commit | Destination | Public outputs |
|---|---|---|---|
| N01 | 4158dbde | `Lib/Topology/Homotopy/Translation.lean` (new), `Lib/Topology/Sheaves/StalkwiseSectionRange.lean`, `Lib/GroupTheory/Characters/Integral.lean` (new) | `ContinuousMap.homotopic_add_const`, `TopCat.Sheaf.isZero_of_stalks`, `MonoidHom.intCharacter_eq_zero_of_isOfFinOrder` |
| N02 | 7a1040ef | `Lib/Topology/Connected/Preimage.lean` (new) | `Topology.connectedSpace_of_closed_surjective_connectedFibres`, `Topology.isConnected_preimage_of_closed_connectedFibres`, `Topology.pathConnectedSpace_of_closed_surjective_connectedFibres`, `Topology.locallyPathConnectedSpace_of_locallyContractible`, `Topology.isPathConnected_preimage_open_of_proper_connectedFibres` |
| N03 | 34bc5fd2 | `Center/Native/ForwardPageGeometry.lean` (new) | `Center.Native.ForwardPage.{ProjectionTopology, projection_topology, directImage}` |
| N03a | 35f020ad | same | `…ForwardPage.{piece, pieceInclusion, literalInclusionSquares, pieceProjection}` |
| N03b | 02426461 | same | `…ForwardPage.{basedInclusionSquares, capLatticeRelations, capLattice, capLatticeQuotient, literalMarkedGroupValues}` |
| N03c | 7f7b7c36 | same | `…ForwardPage.inverseImage_pathConnected` |
| N03d | 88342def | same | `…ForwardPage.{degreeZeroUnit, degreeZeroUnit_stalk_isIso, degreeZeroUnit_isIso}` |
| N06 | 928a1973 | `Center/Native/LatticeTableHigher.lean` (appended) | `Center.Native.ForwardLattice.{oneInvariants, oneCoefficient_bijective, oneCoefficient_inverse, twoInvariants, twoCoefficient_bijective, twoCoefficient_inverse, threeInvariants, threeCoefficient_bijective, threeCoefficient_inverse, oneCoinvariantRelations, twoCoinvariantRelations, oneCoinvariantEquiv, oneCoinvariantEquiv_mk, oneCoinvariantEquiv_symm, twoCoinvariantEquiv, twoCoinvariantEquiv_mk, twoCoinvariantEquiv_symm}` |
| N06a | ed5bdef6 | same | `…ForwardLattice.{volumeRelations, volumeCoinvariantEquiv, volumeCoinvariantEquiv_mk, volumeCoinvariantEquiv_symm}` |

45 public outputs (8 Lib FREE, 37 Center CHARGED). New modules registered in `Lib.lean` /
`Center.lean` and probed in `Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`.

### Returns

None. No boundary was stopped.

### Deviations of form (no type, name, visibility or dependency change)

- The recorded preludes contain `set_option maxHeartbeats 4000000`; omitted per the seat rule
  (nothing needs it). Lib files carry `set_option warningAsError true` like their neighbours.
- `Topology.isConnected_preimage_of_closed_connectedFibres` does not use continuity of `f`; the
  recorded binder `hf` is kept and `linter.unusedVariables` is switched off for that declaration.
- `N03`: `projection_topology` is implemented exactly as recorded, returning its argument `C1 ℓ`;
  no inhabitant of `ProjectionTopology 0` is supplied here (homology-receipts packet).
- `N03d`: the recorded body of `degreeZeroUnit_stalk_isIso` was open (`sorry` at Stage 5). It is
  proved through a private lemma: `TopCat.ConstantSheaf.pushforwardHom_isIso` (connected open sets
  of a locally connected base with connected inverse images, here `inverseImage_pathConnected`)
  plus Mathlib's `IsIso` of `toRightDerivedZero`, so the unit is an isomorphism and hence on every
  stalk. Local connectedness of the base comes from `compactBaseHomeomorphSphere` and the charted
  structure of `S²` (a private lemma; no new instance is exported). `degreeZeroUnit_isIso` keeps
  its recorded body with `have` for `letI`.
- `N06`, `N06a`: `LatticeTableHigher.lean` has no `noncomputable section`, so the three quotient
  equivalences are `noncomputable def`. Helper additive maps and equalities are `private`.

### Final checks (at ed5bdef6)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10223 jobs).` No `sorryAx` in either audit.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9766 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared →
  Hopf/Center 0; Center → Hopf 0.
- `git diff --check a3544ccf HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118940
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +85 (clean transcription, one pleasant small proof).

## Batch 12 — 2026-11-08

Seat `stage6-forward-page-12`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-forward-page-12`, base `a82f0aae` (`git rev-parse HEAD` before editing; the
brief's handoff block names `a3544ccf`, its green-dependency field and the seat prompt name
`a82f0aae`, the actual center/native head). Ledger SHA-256
`d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified, frozen GO).
Records read from `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Every boundary: focused `lake.sh build <destination module>` green; a scratch probe restating
every recorded `production_declaration` under a fresh name checks
`type_of% @probe = type_of% @<public name>` by `rfl` (all pass); a separate importing file
`#print axioms` for every public output and helper: all within
`[propext, Classical.choice, Quot.sound]`. No new registered hypothesis; no
`sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

| Node | Commit | Destination | Recorded public outputs |
|---|---|---|---|
| N16 | 07b05b97 | `Lib/AlgebraicTopology/SingularCochains/H1Character.lean` (new) | `AlgebraicTopology.SingularCochains.{h1ClassOfPi1, h1ClassOfPi1_eval, h1ClassOfPi1_loop, h1_ext_loops, h1ClassOfPi1_naturality, h1ClassOfPi1_rebase}` |
| N17 | d1e3d07b | `Lib/Topology/Sheaves/SingularCochainSheaf/AllOpenComparison.lean` (new) | `TopCat.SingularCochainSheaf.{sectionsComplexOnOpen, comparisonOnOpen, comparisonOnOpen_f, comparisonOnOpen_restrict, isFlasque_of_hereditarily_paracompact, resolution_isAcyclic_of_hereditarily_paracompact, comparisonOnOpen_homology_isIso}` |
| N18 | eb2d85a9 | `Lib/Topology/Sheaves/SingularCochainSheaf/InjectiveComparison.lean` (new) | `TopCat.SingularCochainSheaf.{toInjectiveResolution, toInjectiveResolution_augmentation, toInjectiveResolution_homotopy}` |
| N18a | a0d869e2 | same (appended) | `TopCat.SingularCochainSheaf.{sectionsComplex, sectionsMap, sectionsMap_restrict, sectionsComparison_isIso}` |

20 recorded public outputs, all FREE (`Lib`). Public helpers (each a named step of the textbook
proof): N16 `homologyZero_projective`, `h1EvaluationIso(_hom)`; N17 `normalSpace_opens_of_hereditarily_paracompact`,
`sectionsOnOpenIso(_unit)`, `sectionsOnOpenMap(_isIso)`, `comparisonOnOpen_comp_sectionsOnOpenMap`;
N18 the comparison theorem for an exact augmented complex into an injective resolution,
`CategoryTheory.Abelian.Ext.ExactAugmentedCochainComplex.injectiveDesc*` (Weibel 2.3.7);
N18a `ExactAugmentedCochainComplex.ofInjectiveResolution`, `CochainComplex.isIso_homologyMap_zero_of_isKernel`,
`sectionsFunctor` (+ two instances), `sectionsIsKernel`, `evaluatedSectionsIso(_naturality)`,
`ext_freeOpen_subsingleton`, `isFlasque_restriction`, `resolution_isAcyclicFor_freeOpen`,
`injectiveResolution_isAcyclicFor`, `toInjectiveResolutionHom`. Modules registered in `Lib.lean`
and probed in `Lib/AxiomAudit.lean`.

Proof routes. N16: Kronecker evaluation `H¹ ≅ Hom(H₁, ℤ)` (landed local UCT, `H₀ ≅ ℤ` free) composed
with the landed Hurewicz character dictionary. N17: flasqueness from the landed
`isFlasque_of_open_normal_paracompact` (paracompact Hausdorff opens are normal); the all-open
quasi-isomorphism by identifying `Γ(U, 𝒮^•_X)` with `Γ(U, 𝒮^•_U)` (`OpenRestriction.sheafIso`,
chain map by surjectivity of the unit on paracompact opens) and the landed global comparison of
the subspace with barycentric small chains. N18: Mathlib's `InjectiveResolution.desc` /
`descHomotopy` construction with only exactness of the source. N18a: degree 0 by left
exactness of sections; positive degrees by the landed
`Ext.AcyclicResolution.Hom.extIsoHomology_naturality` with `P = ℤ_U`, the map of resolutions
`homToExactAugmented` (identity on `ℤ_X`), acyclicity via `cohomologyEquiv` + flasque
restriction (singular) and `Ext.eq_zero_of_injective` (injective), and
`Ext⁰(ℤ_U, -) = Γ(U, -)`.

### Waiting on suppliers (not Stage-5 returns)

- N18b: waiting on supplier Stage 6 (forward-page N08a) — `TopologicalSpace.OpenCover.FullCech.*`
  (`Lib/Topology/Sheaves/Cohomology/Cech/FullRefinement.lean`, `FullNormalization.lean`) absent at HEAD.
- N18c: waiting on supplier Stage 6 (forward-page N08c, and N18b) — `FullCech.cohomologySystem` …
  (`Cech/TotalComparison.lean`, `Cech/Hypercohomology.lean`) absent at HEAD.
- N18d: waiting on supplier Stage 6 (forward-page N14, and N18b/N18c) —
  `TopologicalSpace.OpenCover.SetOpenCover.refinedLift` … (`Cech/TwoBoundary.lean`) absent at HEAD;
  N14b (`resolutionPostnikovE₂_d₂_eq_transgression`) is present.

### Returns

None to Stage 5 or Stages 1–3.

### Deviations of form (no type, name, visibility or dependency change)

- `set_option maxHeartbeats 4000000` of the recorded preludes omitted (seat rule; not needed).
- Imports beyond the recorded minimal sets, all landed FREE modules or Mathlib, used only in
  proofs: N16 `Mathlib.AlgebraicTopology.SingularHomology.HomologyZero` (listed among the
  aggregate providers); N17 `…SingularCochainSheaf.{GlobalUnitPositive, BarycentricSmallChains}`;
  N18 `…SingularCochainSheaf.ResolutionPositive` (in place of `…Augmentation`, for the exact
  augmented complex of the recorded `hLC`) and `Mathlib.CategoryTheory.Abelian.Injective.Resolution`;
  N18a `…SingularCochainSheaf.AllOpenComparison`, `Lib.Topology.Sheaves.ConstantCohomologyNaturality`,
  `Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives`.
- `comparisonOnOpen_homology_isIso` does not use its recorded `hLC` binder (the comparison on
  every open needs no local contractibility); kept, `linter.unusedVariables` off for it.
- The brief's scope line describes N16 as the sheaf resolution; the record (P028, degree-one
  classes from characters) is what was implemented.

### Final checks (at the receipt commit; code unchanged since a0d869e2)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10228 jobs).` No `sorryAx`; no warning from the new files.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9771 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared →
  Hopf/Center 0; Center → Hopf 0.
## Batch 9 — 2026-11-08
Seat `stage6-forward-page-9`, model Claude Fable 5.1, effort high (implementation seat).
Branch `seat/stage6-forward-page-9`, base `a82f0aae` (center/native; `a3544ccf` is an ancestor;
verified `git rev-parse HEAD` before editing).
Records read from `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt` through compact
extracts in `/home/goblin/seats/stage6-forward-page-9/scratch/`.
| N07 | 9de57ae5 | `Lib/Topology/Sheaves/FiniteSupport/Cohomology.lean` (new), `Lib/Topology/Sheaves/StalkwiseSectionRange.lean` (appended) | `TopCat.Sheaf.FiniteSupport.{skyscraperAt_isFlasque, toFiniteSkyscraper, finiteSkyscraperIso, cohomology_subsingleton, cohomologyTwo_map_bijective, cohomologyOne_map_bijective}`, `TopCat.Presheaf.{globalSection_mem_range_iff_stalkwise, globalSection_mem_range_iff_cokernel}` |
| N08 | d92515f1 | `Lib/Topology/Sheaves/Cohomology/Cech/SheafificationComparison.lean` (new), `Lib/Topology/Sheaves/OpenRestriction/Cohomology.lean` (appended) | `TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_isIso_of_sheafification`, `TopCat.Sheaf.OpenRestriction.{terminalUnit, terminalUnit_comp, terminalUnit_bijective, terminalCohomologyEquiv, terminalCohomologyEquiv_natural}` |
| N08a | 221acfa3 | `Lib/Topology/Sheaves/Cohomology/Cech/FullRefinement.lean`, `…/Cech/FullNormalization.lean` (both new) | `TopologicalSpace.OpenCover.FullCech.{cochains, differential, differential_apply, coefficientMap, refine, refine_differential, refine_coefficientMap, totalTerm, totalDifferential, totalComplex, totalDifferential_component, refinementMap, refinementMap_component, complex, toOrdered, toOrdered_component}` |
| N08b (partial, 14 of 17) | 68ca5418 | `FullRefinement.lean`, `FullNormalization.lean` (appended), `…/Cech/FullNerve.lean` (new) | `…FullCech.{refine_id, refine_comp, prismIndex, prismIntersection_le, prism, prism_apply, prism_identity, refinementHomotopy, totalPrism, refinementHomotopy_totalPrism, refinementMap_id, refinementMap_comp, coefficientRefinementMap, classToRefined}` |
| N09e | 863d1448 | `Lib/Topology/Sheaves/Cohomology/CoveringDimension.lean` (appended) | `TopCat.SheafCohomology.subsingleton_above_two_of_sphere` |
| N09 (partial, B-N09-1) | be7aefef | `Lib/Topology/Sheaves/Cohomology/SurfaceCoinvariants.lean` (new) | `TopCat.Sheaf.OrientedSurface.{extensionUnit, extensionUnit_isIso, extensionToPushforward, extensionToPushforward_natural, extensionToPushforward_stalk_isIso, monodromyRelations, coinvariants, coinvariantQuotient, coinvariantQuotient_monodromy, cellularTopBoundary, cellularTopCohomology}` |
| N09a (partial, B-N09a-1) | 10699579 | same (appended) | `…OrientedSurface.{transportSum, transportSum_boundary, topQuotientSum, topQuotientSum_mk, topQuotientSum_bijective, topQuotientSumEquiv, transportSum_path_independent, coinvariantMap, coinvariantMap_mk, transportSum_natural}` |
| N09b (partial, B-N09b-1) | 0a628b65 | same (appended) | `…OrientedSurface.{extensionTopMap, extensionTopMap_bijective, extensionTopEquiv, topComparison, topComparison_extension, topComparison_oriented_cell}` |
| N09c (partial, B-N09c-1, B-N09c-2) | 4347b2bb | same (appended), `Lib/Topology/Sheaves/Cohomology/SurfacePairing.lean` (new) | `…OrientedSurface.{cellularCoefficientMap, topQuotientSum_natural, topComparison_natural, leftCoefficient_equivariant, coinvariantLeftPairing, coinvariantLeftPairing_mk}`, `CategoryTheory.Sheaf.Leray.SingularComparison.{SheafBilinear, leftSectionMorphism}` |
| N09d (partial, B-N09d-1, B-N09d-2) | d1dbb3a2 | same two files (appended) | `…OrientedSurface.{rightCoefficient, rightCoefficient_equivariant, coinvariantRightPairing, coinvariantRightPairing_mk, transportSum_rightPairing}`, `…SingularComparison.rightSectionMorphism` |
84 recorded public outputs, all Lib FREE (the N07 row also lists the two helpers `skyscraperAt_isFlasque` and `toFiniteSkyscraper`, which are not recorded outputs). New modules registered in `Lib.lean` and probed in
`Lib/AxiomAudit.lean`. Nodes N07, N08, N08a, N09e are complete. N08b, N09, N09a, N09b, N09c, N09d
are partial (every algebraic boundary landed; the open boundaries are listed below). N08c and
N08d were not started.
None in the sense of Stage 5/Stages 1–3: no recorded statement was found mismatched, false or
unprovable. Two inputs could not be supplied within the seat and are recorded as open
boundaries, with the reason, in `Center/reports/native/FORWARD-PAGE-PROGRESS.md` (Blocked):
- **Alternation homotopy (N08b `toOrdered_quasiIso`, `toOrderedRefinementHomotopy`,
  `toOrdered_refinement_homology`; and with them N08c, N08d).** The projection from the full
  Čech complex to the normalized alternating complex is a quasi-isomorphism only through the
  chain homotopy between the identity and the alternation projector (Stacks 01FG, Godement
  II.5.2), an explicit double sum over positions and shuffles whose verification both sources
  omit. Lib's `OrderedCech.refinementMap` is built from `alternatingEvaluation`, so the square
  with `toOrdered` also commutes only up to this homotopy. The statements are correct; the
  inhabitant is a large self-contained formalisation. The split `complex = image(fromOrdered) ⊕
  ker(toOrdered)` reduces it to the acyclicity of the cochains vanishing on strictly increasing
  tuples; Mathlib's Dold–Kan normalisation handles only the consecutive degeneracies.
- **Surface core geometry (N09 B-N09-2 `SurfaceTop.lean`; and with it B-N09a-2, B-N09b-2,
  B-N09c-3, B-N09d-3).** `dualSource`, `dualTarget`, `dualIncidence` need that every interior
  edge of the recorded `SurfaceCore` lies in exactly two triangles with opposite orientations,
  and `dualCrossing`, `dualTreePaths`, `relativeCellularComparison`, `orientedDiscClass` need the
  cellular computation of `H²(X, j_! L)` from the triangulation. Both follow from the recorded
  fields only through the manifold topology of `U` (locally Euclidean plus the embedding of the
  core). A Stage-5 alternative worth weighing: record the two faces adjacent to each interior
  edge, with orientation signs, as fields of `SurfaceCore`, so that the dual graph is data and only
  `relativeCellularComparison` remains a theorem.
  (nothing needs it). New Lib files carry `set_option warningAsError true` like their neighbours.
- N07: `toFiniteSkyscraper` is `biproduct.lift` of the skyscraper adjoints of the stalk identities
  (needs `Abelian.hasFiniteBiproducts` in the body as well as in the type); biproduct preservation
  over a `Type u` index is derived from finite-product preservation (private helper).
  `cohomologyTwo_map_bijective` factors `f` through `Abelian.image f`; its two windows of the long
  exact sequence are a private kernel lemma and Lib's
  `Ext.postcomp_f_two_bijective_of_subsingleton_quotient`.
- N08: proved directly on cochains (local bijectivity of a morphism whose sheafification is an
  isomorphism, via `GrothendieckTopology.W_iff`); Lib's long exact Čech sequence is not used.
  `OpenRestriction/Cohomology.lean` now imports `Lib.Topology.Sheaves.Cohomology.AddCommGroup`.
- N08a: the recorded statement of `totalDifferential_component` keeps its `cast (by congr 2 <;>
  omega)`; the `unnecessarySeqFocus` linter is switched off for that statement only. Helper
  definitions used in exposed bodies (`degreeCast`, `totalComponent`, `refineTotal`, `evaluate`,
  `homotopyPrism`, `totalDegreeCast`, `prismHom`) are public, since private names cannot appear
  in `@[expose]`d definitions.
- N08b: `totalPrism` is `homotopyPrism` (the recorded body spelled the same map with
  `AddEquiv.cast`); `refinementHomotopy` has sparse components `prismHom` (a `dite` on
  `j + 1 = i`). `FullNormalization.lean` imports `Lib.Algebra.Homology.CocycleClass` and
  `…Cech.Colimit` as recorded.
- N09e: `CoveringDimension.lean` gains the imports `Lib.Topology.Dimension.SphereTwo` (covering
  dimension of the sphere) and the three recorded Mathlib modules. The two composite identities
  of the Čech-to-Ext delta morphisms are read off degreewise with `congrArg`, because the
  `TopCat.Sheaf` statements do not rewrite under the `Sheaf` instances.
- N09: `extensionUnit_isIso` is proved stalkwise (private `extensionUnit_hom`,
  `presheafStalkIso_inv_germ`, `stalkFunctor_map_whiskerLeft`); `extensionToPushforward`
  keeps the recorded body. `cellularTopBoundary` keeps the recorded structure body.
- N09a: `topQuotientSum_bijective` through two private lemmas (`transportSum_single`,
  `cellularTopBoundary_single`) and an inner subgroup of the group elements realising the
  monodromy relation at the base face.
- N09c: in `cellularCoefficientMap` the recorded `QuotientAddGroup.map` body is kept, its
  obligation proved by `Pi.apply_single`; `topComparison_natural` uses `H.map_comp_apply`
  through a `calc` with `congrArg`. `SurfacePairing.lean` imports the recorded modules of both
  B-N09c-2 and B-N09d-2 (`Mathlib.LinearAlgebra.BilinearMap` in addition).
### Final checks (at d1dbb3a2)
  `Build completed successfully (10232 jobs).` No `sorryAx` in either audit.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9775 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0 (no other tree
  was touched).
- `git diff --check a82f0aae HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +85 (the all-open comparison collapsed onto landed machinery; N18a was the
satisfying one).
## Batch 8 — 2026-11-09
Seat `stage6-forward-page-8`, model Claude Fable 5.1, effort high (implementation seat).
Branch `seat/stage6-forward-page-8`, base `a66e9181` (center/native; verified `git rev-parse HEAD`
before editing — the handoff block's `a3544ccf` is the ancestor the branch was announced from).
Ledger SHA-256 `d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified,
matches the frozen GO). Records read from `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.
| N04 | 7927cd07 | `Center/Native/ForwardStalks.lean` (new) | `Center.Native.ForwardPage.{restrictionUnit, stalkUnit, finiteEvaluation_bijective, literalFibreCohomology, literalFibreEvaluationPositive, literalFibreNeighborhoodGermPositive, literalFibreOpenEvaluation, literalFibreEvaluationPositive_germ, literalFibreEvaluationPositive_bijective, literalFibreEvaluationZero, literalFibreEvaluation, literalFibreEvaluation_zero, literalFibreEvaluation_succ, literalFibreEvaluationZero_bijective, literalFibreEvaluation_bijective, fibreModelPullback, fibreModelPullback_bijective, finiteModelEvaluation, finiteModelEvaluation_bijective, finiteModelEvaluation_succ_germ, literalFibreNeighborhoodGermZero, literalFibreEvaluationZero_germ, literalFibreNeighborhoodGerm, literalFibreEvaluation_germ, finiteModelEvaluation_germ}` (25) |
| N04a | de0684c4 | same | `…ForwardPage.{finiteUnit_square, monodromyInvariants, singularModelCohomology, markedSpecialization, markedSpecialization_val, finiteMonodromy, finiteSpecialization, modelSingularEvaluationPositive, finiteMarkedUnit_square, modelSingularEvaluationZero, modelSingularEvaluationZero_bijective, modelSingularEvaluation, modelSingularEvaluation_succ, finiteMarkedUnit_all_degrees}` (14) |
| N04b | 88f39015 | same | `…ForwardPage.{finitePullback_kernel, finiteSpecialization_kernel}` |
| N04c | 1e50c6df | same | `…ForwardPage.{finitePullback_cokernel_card, finiteSpecialization_cokernel_card}` |
| N04d | d64e8e9d | same | `…ForwardPage.{finitePullback_common_line, finiteCommonGenerator, finiteSpecialization_common_line}` |
| N05 | fe20345d | same | `…ForwardPage.{cuspEvaluation_bijective, literalCuspEvaluationPositive_bijective, cuspModelEvaluation, cuspModelEvaluation_bijective}` |
| N03e (B-N03e-1) | b617cf95 | `Center/Native/ForwardPageGeometry.lean` (appended) | `…ForwardPage.directImage_isZero_above_four` |
| N03e (B-N03e-2) | bf97dca2 | `Center/Native/ForwardStalks.lean` | `…ForwardPage.{directImage_isZero_above_four_of_evaluation, literalFibre_isZero_of_model}` |
| N05a | fb01aa3f | same | `…ForwardPage.{cuspPullback_bijective, cuspSpecialization, cuspSpecialization_bijective}` |
| N05b | c746070e | same | `…ForwardPage.{cuspUnit_square, cuspMarkedUnit_square, cuspMarkedUnit_all_degrees}` |
59 public outputs, all CHARGED (`Center/Native/ForwardStalks.lean`, new, 58 outputs; `Center/Native/ForwardPageGeometry.lean`, one output appended). The new module is registered in `Center.lean` and probed in `Center/Proof/AxiomAudit.lean`. N03e was landed as its two recorded commit boundaries (B-N03e-1, B-N03e-2), one commit each.
None. No boundary was stopped. N05a/N05b: their records consume no cusp-fibre declaration (the cusp-fibre inputs `Cusp_N39`, `Cusp_N50_N52` are explicit binders; `earlier_suppliers` empty), so the supplier-wait rule did not fire. The recorded supplier applications were checked at HEAD in a scratch file (not committed, as in batch 1): `Center.Native.FinitePoint.Charts.canonicalFibreHomeo ℓ j : Space j ≃ₜ Charts.Fibre ℓ j` (N04), `Center.Native.CuspFibre.nativeCofinalRetractions ℓ : Geometry.Toric.A2.CofinalRetractions (toricCuspCap.projectionHom ℓ) cuspPoint` and `Center.Native.CuspFibre.cofinalEvaluation_bijective (clemensNeighbourhoods ℓ) q`, which has exactly the shape of the `Cusp_N46` binder of `literalCuspEvaluationPositive_bijective` (N05); `TopCat.Sheaf.isZero_of_stalks` is used directly in N03e.
### Stage-5 open proofs supplied (textbook step they translate)
- `literalFibreEvaluationZero_bijective` (P005a/P006a, degree zero): the fibre `f⁻¹(y)` is connected (C1), so the unit `ℤ → ℤ(f⁻¹(y))` is bijective; the other factors are isomorphisms.
- `fibreModelPullback_bijective` (P005a, transport along the model homeomorphism): pullback along the inverse homeomorphism is a two-sided inverse by functoriality (`TopCat.ConstantSheafCohomology.pullback_comp`); the identity case is the canonical map `A_X ⟶ (𝟙 X)_* A_X`, bijective on every open because it preserves section values, hence an isomorphism of sheaves and bijective on cohomology.
- `literalFibreEvaluationZero_germ` (P005a/P022a, degree-zero germ compatibility): the unit `u : ℤ_B ⟶ f_* ℤ_X` is an isomorphism (`degreeZeroUnit` and the derived-zero comparison are), so a section `s` of `ℤ` on `f⁻¹(U)` is `u(t)` for a locally constant `t` on `U`; its germ at `y` corresponds to the value `t(y)`, and its restriction to the fibre is the constant section `t(y)`; the two sides are compared through the degree-zero neighbourhood comparison (private `neighborhoodCohomologyEquiv_zero_eq`: a degree-zero class on a neighbourhood of a finite closed subspace, restricted to the subspace, is the class of the global section it represents).
- `markedSpecialization` (P005a, the invariant codomain of `τ_b π^*`): `π ∘ g⁻¹ = π`, so `g • π^* x = (π ∘ g⁻¹)^* x = π^* x` by functoriality of singular pullback.
- `modelSingularEvaluationZero_bijective` (P005a, degree zero on the model): the model fibre is path connected (connected as the fibre, locally path connected as locally contractible); a singular `0`-cocycle is constant, its values at two points agreeing by the coboundary condition on the `1`-simplex of a path, so the constant `0`-cochains represent `H⁰_sing(S; ℤ)` faithfully (private `constantClass_bijective`).
- `directImage_isZero_above_four_of_evaluation`, `literalFibre_isZero_of_model` (P022a): the source of a bijective homomorphism into a zero group is zero.
- The recorded prelude contains `set_option maxHeartbeats 4000000`; omitted per the seat rule.
- Recorded bodies are kept; `letI` becomes `have` inside theorem proofs (Lean's preference for propositions).
- The glued space already carries the global instance `CuspCapData.t2Space`, so the recorded local `T2Space` instance in `literalFibreNeighborhoodGermPositive` is dead and `C1` unreferenced; `linter.unusedVariables` is disabled for that declaration, and for the declarations whose recorded signatures leave a binder unused (`fibreModelPullback`, `literalFibreNeighborhoodGermZero`: `C1`; `finitePullback_kernel`: `i`, `b`; `finiteSpecialization_kernel`, `cuspSpecialization_bijective`, `cuspUnit_square`, `cuspMarkedUnit_all_degrees`, `directImage_isZero_above_four`: `hb`; `cuspPullback_bijective`: `b`; `cuspMarkedUnit_square`: `hq`).
- Imports beyond the recorded sets, for proofs only: `ForwardStalks.lean` imports `Lib.Topology.Sheaves.FiniteClosedPushforward.Composition` (functoriality of the closed-finite pullback) and `Lib.Topology.Sheaves.ConstantCohomologyNaturality` (`sectionValue_pushforwardHom`); `ForwardPageGeometry.lean` imports the recorded `Lib.Topology.Sheaves.StalkwiseSectionRange`.
- Private helpers in `ForwardStalks.lean`: `fibre_isConnected_univ`, `bijective_comp`, `pushforwardHom_id_app_bijective`, `pushforwardHom_id_isIso`, `H_map_bijective_of_iso`, `pullback_bijective_of_eq_id`, `sectionValue_map_eqToHom`, `neighborhoodCohomologyEquiv_zero_eq`, `literalFibreOpenEvaluation_zero_mk₀`, `torusActionMap_inv_cancel`, `constantCocycle`, `zeroCochainEvaluate_constantCochain`, `zeroCocycle_eq_constant`, `constantClass_bijective`, `isZero_of_bijective_of_isZero`. None adds a mathematical idea beyond the textbook steps above; `neighborhoodCohomologyEquiv_zero_eq`, `pushforwardHom_id_isIso` and `constantClass_bijective` are general statements that could later move to `Lib`.
- In the file, `rw` is avoided where a goal mentions `G.obj` for `G : TopCat.Sheaf …` (the pattern check fails at reducible transparency); those steps are `Eq.trans`/`congrArg` chains. `Ext.addEquiv₀` is applied with its `HasExt` instance given explicitly once (instance search otherwise explores the localization route and times out).
### Final checks (at c746070e; the receipt commit follows)
  `Build completed successfully (10227 jobs).` No `error:` line, no `sorryAx` in either audit.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9768 jobs).`
- `git diff --check a66e9181 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  constants, 0 from modules with prefix Hopf` (unchanged, as expected: this batch adds
  declarations the endpoint does not yet consume).
- Per boundary, `#print axioms` of every public output through a separate importing file: all
  within `[propext, Classical.choice, Quot.sound]` (`finiteMonodromy`, `cuspPullback_bijective`
  use only `[propext, Quot.sound]`).
Emotional state: +85 (ten green boundaries; the degree-zero germ chase was the fun part: every
map in the square turned out to be "read the value of a locally constant function at `y`").
Emotional state: +82 (two long combinatorial proofs that closed, two honest stops; the
alternation homotopy and the surface core are recorded for the next hand, not papered over).
What I enjoyed most: the prism identity. Reducing the homotopy between two refinement maps to a
single cancellation law for an arbitrary function on tuples, with the off-diagonal terms paired
by one piecewise bijection and the two diagonals telescoping to the ends of the prism, turned a
page of sign bookkeeping into a lemma that said what it meant.

## Batch 10 — 2026-11-09T03:59:18+01:00

Seat `stage6-forward-page-10`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-forward-page-10`, base `f68e5459` (`git rev-parse HEAD` verified before
editing). Ledger SHA-256 seen at start:
`8b71c820fc89c4fab7e221f3e7b1349984d6961313de82b641bbc9ecebb670bf` (the ledger under the Stage-5
amendment of N09–N09d, not the frozen `d3bba007…`); each of the ten record extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt` occurs verbatim, exactly once, in that
ledger.

Every boundary: focused `lake.sh build <destination module>` green; a scratch probe restating
every recorded `production_declaration` under a fresh name and checking it against the public
constant in both directions (`example : type_of% @name := @probe`, and conversely; all pass);
`#print axioms` of every public output in that importing file: all within
`[propext, Classical.choice, Quot.sound]`. No new registered hypothesis; no
`sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

| Node | Commit | Destination | Recorded public outputs |
|---|---|---|---|
| N10 | 1397a185 | `Center/Native/ForwardSections.lean` (new) | `Center.Native.ForwardPage.{regularRestriction, regularRestriction_injective, nearbyGlobalCoordinate, nearbyGlobalCoordinate_unit, nearbyIntegerGerm, finiteBasePoint, finiteBasePoint_injective, regularOpen_complement, stalkUnit_injective_from_fibre_squares, regularRestriction_injective_from_fibre_squares, singularBasePoint, singularMonodromy, singularCommonGenerator, singularCommonGenerator_infinite, regularRestriction_injective_from_models}` |
| N10a | a42b26b3 | same | `…ForwardPage.{regularRestriction_range, nearbyIntegerGerm_mem_range, regularRestriction_range_from_fibre_squares, regularRestriction_range_from_models, nearbyIntegerGerm_marked}` |
| N10b | ef1bd989 | same | `…ForwardPage.{sourceCoordinate, sourceCoordinate_mul, sourceCoordinate_symm, sourceLerayCoordinate, sourceLerayCoordinate_normalization, sourcePageClass, sectionsAtZero}` |
| N12 (B-N12-1 of 2) | ee967a58 | `Lib/RepresentationTheory/ParabolicCocycles.lean` (new) | `AddEquiv.Parabolic.{difference, punctureLoop, parabolicCocycles, principalCocycle, parabolicQuotient}` |
| N12a | 86acf472 | same | `AddEquiv.Parabolic.{fixed, residual, numerator, difference_eq_inverse_difference, residual_le_numerator}` |
| N12b | 73e2e01f | same; `Lib/Topology/Sheaves/Cohomology/Parabolic.lean` (new) | `AddEquiv.Parabolic.{principalCocycle_apply, normalized_mem, normalizationEquiv, normalizationEquiv_mk, inverseRepresentative, inverseRepresentative_values, normalizationEquiv_symm_mk}`; `AddEquiv.Parabolic.{mapParabolicCocycles, mapParabolicQuotient, mapResidualNumerator, mapResidualQuotient, normalizationEquiv_natural}` |
| N13 | aec291d5 | `Center/Native/ForwardMiddle.lean` (new) | `…ForwardPage.{quotientSectionMap, fullFiniteQuotient_surjective, finiteCokernelStalk, finiteCokernelGenerator, finiteCokernelOrder, finiteCokernelGenerator_generates, finiteCokernelCoordinate, finiteCokernelCoordinate_generator, finiteCokernel_supported, fullFiniteCokernelCoordinate, fullFiniteCokernelCoordinate_value, quotientSectionMap_surjective_from_stalks, fullDegreeTwoCokernelCoordinate, finiteCokernelModelEquiv, finiteCokernelModelEquiv_generator, finiteCokernel_card_order_from_model}` |
| N13a | 90f022b7 | `Center/Native/LatticeTableHigher.lean` (appended) | `Center.Native.ForwardLattice.{oneParabolic_numerator, oneParabolic_denominator}` |
| N13b | c35ef343 | same | `…ForwardLattice.{twoParabolic_numerator, twoParabolic_denominator}` |
| N13c | 29e425a6 | `Center/Native/ForwardMiddleColumn.lean` (new) | `…ForwardPage.{nearbyMiddleCohomology, middleColumn_subsingleton}` |

71 recorded public outputs delivered (22 Lib FREE, 49 Center CHARGED). New modules registered in
`Lib.lean` / `Center.lean` and probed in `Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean`.

Proof routes. N10: `R_b` factors as the restriction unit on global sections followed by the
nearby coordinate (`nearbyGlobalCoordinate_unit`, from Lib's
`nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app`), so stalkwise injectivity of `ρ_b`
(Mathlib `app_injective_of_stalkFunctor_map_injective`) gives injectivity; the stalk units are
isomorphisms at regular points (`nearbyStalkUnit_isIso_of_mem`) and injective at the three
singular points from the squares; the regular locus is the complement of the cusp and the cone
points by `CharacterSection.regularOpen_complement` (`finiteBasePoint j = finiteValue j` by
`rfl`). N10a: the image is the stalkwise lifting criterion for the monomorphism `ρ_b`
(`globalSection_mem_range_iff_stalkwise`) applied to the nearby section of coordinate `n`; at a
singular point membership of the germ is membership of `n • g` in the image of the
specialization (bijective `e`, `ν`), which is all of it at the cusp and `c ℤ g` at the cone
points; `lcm(3,4) = 12`, `lcm(1,2) = 2` by `omega`. N10b: `s_b = R_b / k_b`, additive and
bijective by divisibility. N12b: crossed cocycles on `F(a₁, a₂)` with prescribed generator values
from the section `aᵢ ↦ (vᵢ, aᵢ)` into `Multiplicative M ⋊ Π`, uniqueness by
`FreeGroup.induction_on`; the normalization is the quotient lift of
`z ↦ [z(a₁) - (S₁ - 1) m]`, independent of the primitive `m` up to `D`; `normalized_mem` is
`0 = w(a₀a₁a₂) = w(a₀) + S₀ w(a₁)` for `w = z - δm`. N13: the full coordinate is Lib's
finite-support reconstruction (`globalSectionsEquivOfStalkwiseSkyscraperBiprod_apply`), the stalk
value of a nearby section of coordinate `n` is `n [g_b]`, surjectivity is the Chinese remainder
calculation (`decide` over `ℤ/3 × ℤ/4`); the model equivalence is
`stalkCokernelIso ≪≫ cokernel.mapIso ≪≫ cokernelIsoQuotient` as recorded, evaluated on the
generator by `cokernel.π_desc_apply`. N13a/N13b: explicit integer linear algebra with the
recorded preimages (`η₂ = u + w + 2δ`, `γη₂`). N13c: `b = 0` from `degreeZeroUnit_isIso` and
`H¹(B; ℤ) = 0` (constant-sheaf cohomology of the locally contractible metrizable base is singular
cohomology; `H₀` free, `H₁ = 0`); `b = 1, 2` from Lib's
`subsingleton_hOne_iff_globalSections_surjective` on `0 → F_b → j_* L_b → Q_b → 0`, injectivity of
the recorded `N12_one`/`N12_two` followed by `normalizationEquiv`, and `A_b ≤ D_b` (N13a/N13b).

### Returns

- **N12, boundary B-N12-2 (`Lib/Topology/Sheaves/Cohomology/Parabolic.lean`) — returned to
  Stages 1–3** (not attempted in Lean; no declaration of it is in the tree). Names:
  `TopCat.Sheaf.Parabolic.{subspaceCohomology, subspaceCohomologyMap, restrictionPushforwardCounit,
  restrictionPushforwardCounit_isIso, cohomologyRestriction, cohomologyRestriction_one_injective,
  cohomologyRestriction_natural, puncturedDiscOpen, puncturedDiscInclusion, ThreePunctureMarking
  (+ 14 generated projections and `mk`), coverLoopMonodromy, coverLoopMonodromy_lift,
  continuedPrimitive, continuedPrimitive_crossed, continuedPrimitive_parabolic,
  restrictionContinuation, glueParabolicCocycle, glueParabolicCocycle_principal,
  glueParabolicClass, restrictionContinuation_glue, glue_restrictionContinuation,
  parabolicRestrictionEquiv}`. The statements are believed true; the obstacle is that the
  textbook proof (P019, P019a) uses, without decomposition, steps that are genuinely missing at
  this HEAD, so an Axis-6 translation would have to design a new declaration graph:
  1. *The local-system cocycle map* `H¹(U, L) → Z¹(Π, M)/B¹`, "computed by continuation of a
     local primitive along loops", for the `Ext`-defined `Sheaf.H`. Its construction needs a
     description of degree-one classes by local primitives (Čech 1-cocycles on a cover, through
     the landed Čech/derived comparison) together with either the continuation of primitives
     along paths and its homotopy invariance, or `H¹(E, p^*L) = H¹(E, M) = 0` on the simply
     connected cover. Neither is in the textbook or at HEAD (the landed constant-coefficient
     comparison gives `Hⁿ(E; M)` singular only for locally contractible hereditarily paracompact
     `E`, and the vanishing of singular `H¹(E; M)` for arbitrary `M` on a simply connected space
     is not landed).
  2. *The parabolic condition* (`continuedPrimitive_parabolic`): a class restricted from
     `H¹(X, j_* L)` is a coboundary on each punctured disc. This needs `H¹(D_i, j_* L) = 0` for
     the disc around a puncture, i.e. a local computation of `j_*` at the puncture
     (`Γ(D_i, j_* L) = M^{S_i}` and the degree-one vanishing), absent from the textbook.
  3. *The gluing inverse* (`glueParabolicCocycle`, both inverse equations): "the low-degree Čech
     gluing sequence for `j_* L`" on the cover `{U, D₀, D₁, D₂}` of `X`, with its identification
     with `Sheaf.H` and the inputs of 2.
  4. *Instantiation* (re-scoped at review): the simply connected cover of the regular locus IS
     landed — `PeriodConvention.three_covers` gives the universal cover `UniversalRegular` of
     `B°` (`ℍ° → B°` is the intermediate `Γ`-cover and is not simply connected); what is not landed
     is the `FreeGroup (Fin 2)` deck action and the marking data, which the HR records
     N09ao–N09aaa are to construct. This is not a reason to return the FREE generic statements;
     the return rests on obstacles 1–3.
  Consumers (corrected at review; the seat's original "no record body uses a
  `TopCat.Sheaf.Parabolic` name" was false): FP N13c's recorded supplier applications
  `parabolic_one/two` discharge `N12_one`/`N12_two` by `parabolicRestrictionEquiv` over a
  `ThreePunctureMarking` and `coverLoopMonodromy`; FP N08 (consumer `cohomologyRestriction`); FP
  N29a (import context); HR N09ao (`nativeThreePunctureMarking`), N09ap (`coverLoopMonodromy`
  equation), N09aw, N09ax, N09ay, N09az (`puncturedDiscOpen/Inclusion`, the marking's
  projections), N09aaa (`NativeParabolicGeometry`, `parabolicRestrictionEquiv`), N18b
  (re-registration), N19 `middleColumn_zero_positive` → N19a → N23 → N26: the return blocks the
  HR endpoint chain. Stages 1–3 memo: `/home/goblin/s6-notes/research/R12_PARABOLIC_COMPARISON.md`.
- None to Stage 5.

### Simpler mathematics (N12)

The only consumer, `middleColumn_subsingleton`, uses `N12_one`/`N12_two` only through injectivity.
Proposal: replace `parabolicRestrictionEquiv` by an injective additive map
`H¹(X, j_* L) → Z¹_par/B¹` (and weaken N13c's `N12_one`, `N12_two` to injective maps). This drops
item 3 (the gluing inverse and both inverse equations) entirely; the forward map still needs
items 1–2, and `cohomologyRestriction_one_injective` (the low-degree Leray injectivity
`H¹(X, j_* L) ↪ H¹(U, L)`, which holds for every open `U` and follows from the landed
acyclic-resolution description of `H¹` with `j_*` of an injective sheaf) becomes the only
sheaf-theoretic input besides the cocycle map. Size: roughly half of B-N12-2; no change to
N12a/N12b/N13a/N13b.

### Deviations of form (no type, name, visibility or dependency change)

- `set_option maxHeartbeats 4000000` of the recorded preludes omitted (seat rule; not needed).
  Lib files carry `set_option warningAsError true` like their neighbours.
- Unused recorded binders kept, `linter.unusedVariables` off for that declaration only:
  `hpoints` in `regularRestriction_range`, `N04b_N05a` in `nearbyIntegerGerm_mem_range`.
- `Parabolic.lean` is created by its B-N12b-2 part (the recorded order puts B-N12-2 first, which
  is returned); its recorded `open CategoryTheory … / open scoped ContinuousMap` need the
  B-N12-2 imports and are omitted until then (no B-N12b-2 signature uses them).
- Helpers used inside exposed `ParabolicCocycles.lean` definitions are public (private names may
  not occur in `@[expose]` bodies): `action_mul`, `action_one`, `peripheral_product`,
  `cocycle_one`, `cocycle_ext`, `multiplicativeAction`, `generatorLift`, `generatorLift_right`,
  `generatorCocycle`, `generatorCocycle_mul`, `generatorCocycle_of`, `mem_numerator_iff`,
  `NormalizedQuotient`, `normalized_class_eq`, `peripheralPrimitive`, `peripheralPrimitive_spec`,
  `normalizationHom`, `normalizationHom_apply`, `normalizationHom_principal`,
  `parabolicCocycle_ext`, `inverseRepresentativeHom`, `inverseRepresentative_residual`; in
  `Parabolic.lean`, `map_difference`. Candidates for a consolidation seat: `cocycle_ext` /
  `generatorCocycle` (crossed homomorphisms on a free group are free on the generator values)
  are general beyond rank two.
- Private helpers (Center): `ForwardSections` — `finiteBasePoint_eq_finiteValue`,
  `cuspPoint_ne_finiteBasePoint`, `injective_of_comp_eq`, `stalkUnit_isIso_of_mem`,
  `modelSingularEvaluationPositive_bijective_of_cofinal`, `restrictionUnit_mono`,
  `nearbyIntegerGerm_regularRestriction`, `regularRestriction_dvd`; `ForwardMiddle` —
  `intCast_three_four_surjective`, `finiteCokernelOrder_pos`, `nearbyIntegerGerm_zsmul`,
  `germ_eq_nearbyIntegerGerm`, `germ_quotientSectionMap`; `ForwardMiddleColumn` —
  `compactBase_pathConnectedSpace`, `baseUnitSheaf_cohomologyOne_subsingleton`,
  `cohomologyOne_subsingleton_of_iso`, `parabolicQuotient_subsingleton`; `LatticeTableHigher` —
  `T₀_sub_one_mulVec`, `wedge2_T₀_sub_one_mulVec`. `cohomologyOne_subsingleton_of_iso` and
  `baseUnitSheaf_cohomologyOne_subsingleton` are general enough for `Lib` / `BaseCohomology`.
- Imports beyond the recorded sets (landed modules, proofs only): `ForwardSections` —
  `Center.Native.CharacterSection`, `Lib.Topology.Sheaves.FiniteComplementExtension`,
  `Lib.Topology.Sheaves.OpenRestriction.StalkCriterion`; `ParabolicCocycles` —
  `Mathlib.GroupTheory.QuotientGroup.Defs`, `Mathlib.GroupTheory.SemidirectProduct`;
  `ForwardMiddle` — `Lib.Topology.Sheaves.FiniteSupport.SkyscraperReconstruction`,
  `Mathlib.Data.ZMod.QuotientGroup`; `ForwardMiddleColumn` — `Center.Native.BaseCohomology`,
  `Lib.Topology.Sheaves.Cohomology.ShortExactDegreeOne`,
  `Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing`,
  `Lib.AlgebraicTopology.SingularCochains.Vanishing`,
  `Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance`.
- `middleColumn_subsingleton` is proved by its own term (same ingredients as the recorded
  sketch: `degreeZeroUnit_isIso`, `quotientSectionMap_surjective_from_stalks`,
  `normalizationEquiv`, the four lattice theorems); `fullDegreeTwoCokernelCoordinate` keeps the
  recorded body (trailing space after `(ℓ : ℤ)` removed).

### Final checks (at 29e425a6; the receipt commit follows, code unchanged)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10269 jobs).` No `sorryAx`; every axiom list in the two audits is
  a subset of `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9801 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared →
  Hopf/Center 0; Center → Hopf 0.
- `git diff --check f68e5459 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
## N09 geometry — 2026-11-09T04:54:02+01:00
Seat `stage6-forward-page-N09-geometry`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-forward-page-N09-geometry`, base `9fdf500c` (center/native; `git rev-parse HEAD`
verified before editing). Ledger SHA-256 `fa25333439713767eecd3989e0bc83b230470562ee3db163fa0d3b231fa3a8a8`
(verified; the re-frozen round-2 GO). Records N09–N09d were parsed from the live ledger (headings
`### N09 — …` at 75463 ff.), not from the pre-amendment extracts. Order: the reviewer's corrected
7-step worklist (review §"Re-freeze …" 5 = receipt §5).
### Boundaries
| Boundary (step) | Commit | File | Outputs |
| B-N09a-1r (4, done first) | 824b9529 | `Lib/Topology/Sheaves/Cohomology/SurfaceCoinvariants.lean` (appended) | `cellularTopRetwist`, `cellularTopRetwist_mk`, `topQuotientSum_retwist` |
| C2 landed restatement (6) | 84e4f5dd | same | binder `N09_naturality` → `hξ` in `topComparison_natural` (lines 591, 613); alpha-equivalent |
| B-N09-2 part 1 (1) | cf1c9172 | `Lib/Topology/Sheaves/Cohomology/SurfaceTop.lean` (new; `Lib.lean`, `Lib/AxiomAudit.lean`) | `triangleIncidence`, `simplexCentre`, `SurfaceCore` (+ `mk` and 23 fields), `coreFaceCentre`, `coreEdgeCentre`, `dualSource`, `dualTarget`, `dualIncidence`, `dualCrossing`, `dualCrossing_midpoint`, `dualCrossing_halves` |
| B-N09-2 part 2 (2) | 5ec34a5c | same | `dualTreePaths`, `dualLoop`, `dualLabel`, `dualLabel_lift_endpoint` |
| B-N09a-2 (4) | d168873f, 35b7cebb, 2cbbb5e5 | same | `dualLabel_path_change`, `dualTreeLabel_connected`, `dualTreeLabel_generates`, `geometricTopQuotientSum_bijective` |
| B-N09c-3 part (6) | f086c506 | same | `principalCoefficientMap`, `principalCoefficientMap_value` |
24 recorded outputs landed in this seat (3 algebraic + 21 of the 32 geometric, counting
`SurfaceCore` once), plus the 24 generated constructor/field outputs of `SurfaceCore`; one landed
restatement. The other 11 geometric outputs are returned (below).
### Focused checks
- Per boundary: `lake.sh build Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants` /
  `…SurfaceTop` green; a separate importing scratch module (not committed) with
  `example : ∀ <recorded binders>, <recorded type> := @<name>` for every landed output, generated
  mechanically from the records' `production_declaration` strings, `#check @…SurfaceCore.<field>`
  for `mk` and all 23 fields, `rfl` checks of the recorded literal bodies (`triangleIncidence`,
  `simplexCentre`, `coreFaceCentre`, `coreEdgeCentre`, `dualSource`, `dualTarget`, `dualLoop`;
  `dualIncidence` is `C.coherent j i`), and `#print axioms`: all within
  `[propext, Classical.choice, Quot.sound]`.
- After C2: all 41 landed certificates of N09–N09d plus the 3 new B-N09a-1r certificates
  re-elaborated against the renamed source (44 examples, exit 0; axioms 41 × the standard three,
  3 × the standard three as well — corrected at review).
- `cellularTopRetwist` (P012a, change of paths; reviewer C1): the diagonal automorphisms `ρ(h i)`
  on faces and `ρ(h (source e))` on edges intertwine the two coboundaries, so they identify the
  boundary ranges (`QuotientAddGroup.congr`); `topQuotientSum_retwist` is
  `transportSum_path_independent`.
- `dualCrossing` (P012, barycentric dual cells): two straight segments in the space of the complex,
  centre of the source triangle → centre of the edge → centre of the target triangle, mapped by
  the inclusion; the edge lies in both adjacent triangles because its incidence there is `∓1`
  (`SurfaceCore.edge_subset_face`). `dualCrossing_halves` reads off `Path.trans`.
- `dualTreePaths` (P012, "choose a tree joining the triangle centres"): the breadth-first tree of
  the dual graph (`SimpleGraph.fromRel` of the adjacency, `SimpleGraph.dist`), rooted at the first
  triangle; a triangle at distance `n + 1` is reached through a dual edge, possibly reversed, from
  a triangle at distance `n` (`exists_dualParent`). The connectivity used later is a theorem,
  not part of the definition; unreachable triangles (none, by `dualTreeLabel_connected`) receive
  `PathConnectedSpace.somePath`.
- `dualLabel`, `dualLabel_lift_endpoint`: `fiberEquivGroup` of the endpoint of the lifted dual
  loop, inverted, so that `lift(dualLoop)(1) = dualLabel⁻¹ • e₀` as recorded.
- `dualLabel_path_change` (P012a, "changing one path multiplies a coefficient by monodromy"):
  with `h i` carrying the end of the old lifted path to the end of the new one, uniqueness and
  equivariance of path lifts give `label' = h_target · label · h_source⁻¹` (private
  `dualCrossing_lift`: the lifted crossing from the end of the source path ends at
  `label⁻¹ •` the end of the target path).
- `dualTreeLabel_connected` (P012, connectivity of the dual graph — implicit in the textbook's
  "choose a tree"): the triangles reachable from the root and the others give two finite unions of
  closed triangles covering the interior of the core (every point off the boundary subcomplex lies
  in a triangle, since a point of a 2-manifold is not isolated); two triangles meet off the
  boundary only along an interior edge (then they are adjacent, `adjacent_of_edge_subset`) or at
  a vertex, and at an interior vertex the triangles are linked through the interior edges at that
  vertex because a punctured chart ball is connected (`vertex_star_connected`, using
  `locallyEuclidean` and `isPreconnected_sphere`); the interior is homeomorphic to the connected
  surface (`interiorHomeomorph`). Tree edges have trivial label: their dual loop is a path
  followed by its reverse up to reparametrisation of the lift.
- `dualTreeLabel_generates` (P012, "such loops generate the fundamental group"; reviewer (iii)):
  proved for arbitrary paths by covering-space theory rather than by presenting `π₁` — each
  closed triangle lifts (`liftHomotopy` of the radial contraction to the centre) through the end
  of the lifted path to its centre; across an interior edge the two lifts differ by the inverse
  label (`triLift_edge`), around an interior vertex the triangles are linked as above
  (`triLift_consistent`); so the coset modulo `H = ⟨labels⟩` of the deck element carrying a lifted
  triangle to a point over the interior is well defined and locally constant
  (`coreCoset_locally`); composing with the endpoint of the lifted deformation
  `interior_homotopy` gives a locally constant `G`-equivariant map `E → G ⧸ H` on the connected
  total space, hence `H = G`. Inputs: exactly `IsQuotientCoveringMap p G`, `PathConnectedSpace E`
  and the `SurfaceCore` fields, as the reviewer required; no new field or hypothesis.
- `geometricTopQuotientSum_bijective` (P012a, recorded recipe): landed `topQuotientSum_bijective`
  on the tree labels, transferred to arbitrary paths through `dualLabel_path_change` and
  `cellularTopRetwist`/`topQuotientSum_retwist`; the later independence theorem is not used.
- `principalCoefficientMap` (P013): composition of equivariant locally constant sections with the
  equivariant coefficient homomorphism; `_value` is `rfl`.
Textbook note (for the textbook owner, not edited here): P012's dual-tree elimination assumes the
dual graph connected and generation by dual loops; the formal proof needs the local fact that at an
interior vertex of a triangulated 2-manifold the triangles are linked through interior edges (a
punctured disc is connected). The records name both steps (`dualTreePaths` representation,
N09a `surface_core_amendment`); a one-paragraph supplement to P012 would make the textbook
isomorphic to the proof.
### Helpers
Public, because they occur in exposed bodies: `simplexSegment`, `simplexSegment_mem`,
`SurfaceCore.crossing`, `SurfaceCore.edge_subset_face`, `SurfaceCore.edgeCentre_mem_face`,
`SurfaceCore.faceCentre_mem_face`, `triangleIncidence_ne_zero`, `dualGraph`, `dualRoot`,
`exists_dualParent`, `dualTreePathAux` (all with mathematical docstrings; of these only
`dualGraph`, `dualRoot`, `exists_dualParent`, `dualTreePathAux` are probed in `Lib/AxiomAudit.lean` —
corrected at review; probe lines for the other seven are a hygiene item). Private (56), of which general enough for Lib: the path-lifting identities
`liftPath_trans_one`, `liftPath_symm_one`, `liftPath_smul_one`, `liftPath_point_congr`;
`isPreconnected_ball_diff` (punctured planar balls), `exists_punctured_nhds` (connected punctured
neighbourhoods in a surface), `subset_of_pos_weights` (barycentric support in a simplicial
complex), `SurfaceCore.exists_open_star`-type local finiteness. Imports beyond the record for proofs:
`Mathlib.Analysis.Convex.Combination`, `Mathlib.Analysis.Convex.Topology`,
`Mathlib.Analysis.Normed.Module.Connected`, `Mathlib.Combinatorics.SimpleGraph.Metric`,
`Mathlib.Tactic.Group`. The recorded `set_option maxHeartbeats 4000000` is omitted (seat rule);
nothing needs it. `linter.unusedVariables` is off for `dualLoop`, `dualLabel`,
`geometricTopQuotientSum_bijective`, whose recorded signatures carry unused binders.
- **Stage 5, node N09, B-N09-2 step 3** — `relativeCellularComparison`, `orientedDiscClass`,
  `relativeCellularComparison_orientedDisc`; and with them N09b `geometricTopComparison` (its
  literal body applies `relativeCellularComparison`) and `geometricTopComparison_independent`,
  N09c `relativeCellularComparison_natural`, `geometricTopComparison_natural`,
  `geometricTopComparison_restriction_natural`, `geometricTopComparison_leftPairing`, N09d
  `geometricTopComparison_rightPairing`. The statement is not doubted; its proof (P012a: relative
  skeleta, excision, cells relative to their boundaries, connecting maps = incidence with
  transport, collar to compact support) needs FREE theorems the records do not supply and
  Lib/Mathlib do not have: Lib has no relative sheaf cohomology at all. Missing statements, to be
  recorded as Stage-5 nodes before N09 (sketch types, `j : V ↪ Y` open, `i` its closed
  complement):
  (M1) `H^n(Y, j_! j^* F)` long exact sequence of `0 → j_! j^* F → F → i_* i^* F → 0` together with
  `H^n(Y, i_* G) ≃+ H^n(A, G)` for a closed embedding `i : A ↪ Y`;
  (M2) excision / collar: for `X` compact Hausdorff, `U ⊆ X` open with a surface core `C`,
  `H^n(X, j_! L) ≃+ H^n(K, (K ∖ B ↪ K)_! ι^*L)` with `K = C.complex.space`, `B` the boundary
  subcomplex;
  (M3) a closed triangle `Δ` with boundary `∂Δ` and constant coefficients `M`:
  `H^q(Δ, (Δ ∖ ∂Δ ↪ Δ)_! M) = 0` for `q ≠ 2` and `≃+ M` for `q = 2`, normalised by the oriented
  disc class; the same for edges in degree 1;
  (M4) the connecting maps of the skeletal filtration are `cellularTopBoundary` with the
  recorded orientation (`+ρ(label)` at the target, `−1` at the source).
  Equivalently the single missing theorem is the recorded type of `relativeCellularComparison`
  with `relativeCellularComparison_orientedDisc` and `_natural`.
- **Stage 5, node N09b, `coreOrientation`** — a `ManifoldOrientation.Orientation U 2` (local
  singular-homology generators, locally consistent) determined by the coherent triangle
  orientations needs `H₂(U, U ∖ {x}; ℤ) ≅ ℤ` generated by the oriented triangle class at points of
  the open triangles and compatibility across interior edges and vertices (Hatcher 3.3 for
  simplicial manifolds); neither the records nor Lib supply the local homology of a triangulated
  surface. Its consumer `geometricTopComparison_independent` is returned above anyway.
### Final checks (at 2cbbb5e5; receipt commit follows)
  `Build completed successfully (10272 jobs).` No `error`, no `sorryAx`; axiom lines only
  `[propext, Classical.choice, Quot.sound]` and subsets.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9804 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared →
  Hopf/Center 0, Center → Hopf 0.
- `git diff --check 9fdf500c HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +85 (nine nodes and one boundary closed cleanly; one honest return, with a
smaller interface proposed instead of a large unrecorded construction).
What I enjoyed most: the parabolic normalization. Building the crossed cocycle with prescribed
generator values as the left half of a section into `M ⋊ Π`, and then watching
`normalized_mem` fall out of the single equation `0 = w(a₀a₁a₂) = w(a₀) + S₀ w(a₁)` — the
textbook's "the last boundary condition is equivalent to `z(a₁) ∈ (S₀ - I)M`" became one line.
Emotional state: +90 (steady flow; the honest stop at the cellular comparison is clean).
What I enjoyed most: the generation proof. Instead of presenting the fundamental group, the
cosets modulo the labels glue into a locally constant equivariant map on the total space, and
connectedness of the cover does the rest — and Fabian's "please have fun" was taken at its word.

## Batch 13 — 2026-11-09T05:57:14+01:00

Seat `stage6-forward-page-13`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-forward-page-13`, base `61845e14` (`git rev-parse HEAD` verified before
editing). Ledger SHA-256 `fa25333439713767eecd3989e0bc83b230470562ee3db163fa0d3b231fa3a8a8`
(verified; records checked against the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`).

Every boundary: focused `lake.sh build <destination module(s)>` green; a separate importing
scratch file (not committed) with `example : ∀ <recorded binders>, <recorded type> := @<name>`
for every landed output, generated mechanically from the records' `production_declaration`
strings, `rfl` checks of the recorded literal bodies where they are definitions
(`cohomologyCup_eq_library`, the `mul`/`one` of `cohomologyGRing` = `cohomologyCup` /
`periodCup r 0 Fin.elim0`, `determinantCoordinate`, `evaluationMarking`,
`markedExteriorCohomology`, `markedTorusEvaluation`, `markedTorusVector`), and `#print axioms`:
all within `[propext, Classical.choice, Quot.sound]`. No new registered hypothesis; no
`sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

| Node | Commit | Destination | Recorded public outputs |
|---|---|---|---|
| N19 | da47c0e5 | `Lib/AlgebraicTopology/SingularCochains/CapProduct/Cup.lean` (appended) | `AlgebraicTopology.SingularCochains.{frontSimplex, backSimplex, cup, cup_simplex, cup_pullback, integralCohomology, cohomologyCup, cohomologyCup_cycles, cup_eq_library, cohomologyCup_eq_library}` |
| N20 | 330ca0a5 | `Lib/AlgebraicTopology/SingularCochains/TorusCup.lean`, `…/CoefficientIso.lean` (new) | `PeriodTorusHigherHomology.{periodClass, periodClass_evaluation, periodClass_unique}`, `AlgebraicTopology.SingularCochains.{coefficientMap, coefficientIso}` |
| N20a | — | `Lib/AlgebraicTopology/SingularCochains/Kunneth.lean` | returned (below) |
| N20b | 7de291ad | `Lib/AlgebraicTopology/SingularCochains/TorusCupProduct.lean`, `Lib/AlgebraicTopology/SingularCohomology/Torus.lean` (new) | `PeriodTorusHigherHomology.{periodCup, periodCup_succ, periodCup_zero, exteriorCohomology, exteriorCohomology_ιMulti, exteriorCohomology_cup, exteriorCohomology_natural, cohomologyGRing, gradedExteriorCohomology, gradedExteriorCohomology_component, exteriorAlgebraCohomology, gradedCohomology_mul_components}` |
| N20c | d786088d | `Lib/AlgebraicTopology/SingularCochains/TorusEvaluation.lean` (new) | `PeriodTorusHigherHomology.{determinantCoordinateMap, determinantCoordinateMap_bijective, zeroDegreePointEvaluation, subtorusEvaluation, subtorusEvaluation_succ, determinantCoordinate, determinantCoordinate_ιMulti, subtorusEvaluation_exteriorCohomology, evaluationMarking, evaluationMarking_exteriorCohomology, subtorusEvaluation_zero}` |
| N06b (6 of 9) | 138c1a53 | `Center/Native/ForwardTorusMarking.lean` (new) | `Center.Native.ForwardPage.{torusCoefficientEquiv, markedExteriorCohomology, markedTorusEvaluation, markedTorusEvaluation_cup, markedTorusEvaluation_subtorus, markedTorusVector}`; `markedTorusEvaluation_coordinates_{1,2,3}` returned |

44 of the 50 recorded outputs landed (38 FREE in `Lib`, 6 CHARGED in `Center`; 6 returned — count corrected at review). New modules
registered in `Lib.lean` / `Center.lean`, probed in `Lib/AxiomAudit.lean` /
`Center/Proof/AxiomAudit.lean`. All helpers are `private`; general enough for Lib, if wanted:
`dualVector` (`Hom(ℤʳ, ℤ) ≃ ℤʳ`, `x ↦ (x eⱼ)ⱼ`, with `sum_dualVector` and `dualVector_dualMap`:
the dual of a matrix map is the transpose), `exteriorDualVector` (`exteriorPower.map` of a linear
equivalence as an equivalence), `wedgeMul` / `wedgeMul_ιMulti` (the exterior product of
`⋀ⁱ` and `⋀ʲ` as a bilinear map, on wedges `Fin.append`), `cycleCocycle(_class)` (a duplicate,
for the module file `Cup.lean`, of the legacy `SingularIntegralCohomology.categoricalCocycle(_class)`).

Proof routes (census rank 2: reuse of the landed torus ring, no generic Künneth). N19: the
front/back cochain of `cochainFromValues`; naturality by `pullback_simplex`; agreement with
`SingularCapProduct.cupChain` on simplices; on cohomology by `cupProduct_cocycleClass`.
N20: `periodClass` is the recorded inverse of `cohomologyEvaluationAlong` in the period
coordinates `(coordinateH1Equiv r).symm`; evaluation and uniqueness by injectivity of that
isomorphism and `coordinateH1_apply`. N20b: the period class of `x` is the character class of
`(x eⱼ)ⱼ` (`periodClass_unique`, `characterClass_period`, `evaluation_eq_localUCT`); `periodCup`
is defined recursively (unit class, then `cupProduct 1 b (b+1)`), and its total image is the
ordered product of character classes, hence `periodCup = orderedCup` of the coordinate vectors;
`exteriorCohomology = ⋀ᵇ(dualVector) ≫ gradedMarking r b` (Hatcher 3.16 as landed in
`SingularIntegralCohomology.gradedMarking`); cup on wedges via `Fin.append` and
`List.ofFn_fin_append` in the total ring; naturality from `gradedMarking_natural` and
`dualVector_dualMap`. `cohomologyGRing` is `SingularIntegralCohomology.gradedRing (torus r)`
(its `mul` is `cohomologyCup` and its `one` is `periodCup r 0 Fin.elim0` definitionally);
`gradedExteriorCohomology` is `DirectSum.congrAddEquiv` of `Φ`, multiplicative by
`exteriorPower.linearMap_ext` twice and `exteriorCohomology_cup`. N20c: `β_b` is evaluation on
the Pascal coordinate classes in every degree (degree 0 through `asIsoHomologyπ` and the point
cycle), these classes are the landed `coordinateClass` of `coordinateIndexEquiv`, so `β_b` is the
coordinate map of `coordinateCohomologyBasis` (bijective), and `β_b Φ = d_b` is
`determinant_period` against `pairingDual_ιMulti_ιMulti` (transposed determinant);
`d_b` bijective as `β_b ∘ Φ`. N06b: `torusCoefficientEquiv` agrees with the landed
`coefficientNormalization` (equal cochain maps), so `markedTorusEvaluation_subtorus` is
`coefficientNormalization_evaluation`; `markedTorusEvaluation_cup` is
`evaluationMarking_exteriorCohomology`.

### Returns

- **Stage 5, node N06b, `markedTorusEvaluation_coordinates_1`, `_2`, `_3` — false as typed.**
  The left-hand side `determinantCoordinate 4 b (markedTorusEvaluation b x) i` is, by
  `markedTorusEvaluation_subtorus`, the value of `x` on `coordinateTorusClass 4 b i`, whose index
  is the Pascal enumeration `coordinateEmbedding`; the right-hand sides use the lexicographic
  coordinates `coordinateH1Equiv 4` (b = 1) and `coordinateTorusH2Coordinates` /
  `coordinateTorusH3Coordinates` (`pairIndices`, `tripleIndices`). Evaluated at HEAD:
  Pascal `(4,1)`: `[3, 2, 1, 0]`; `(4,2)`: `[23, 13, 12, 03, 02, 01]`; `(4,3)`: `[123, 023, 013, 012]`;
  lexicographic pairs `[01, 02, 03, 12, 13, 23]`, triples `[012, 013, 023, 123]` — the reversal.
  Formal disproof of `_1` (scratch, compiles, axioms the standard three; copy at
  `/home/goblin/seats/stage6-forward-page-13/disproveN06b.lean`):
  `theorem markedTorusEvaluation_coordinates_1_false : ¬ ∀ x : TorusCohomology 1, <recorded statement>`
  (take `x` dual to the functional `v ↦ v 0`: the left side at index 0 is the period on `e₃`, i.e.
  `0`, the right side is `1`). `_2`, `_3` fail by the same index reversal. Repair (certified at
  review, `/home/goblin/seats/review-stage6-forward-page-13/repairN06b.lean`, standard axioms): re-index
  the right-hand sides by `Fin.rev` — `LHS i = dualCoords <lex coords> (torusCohomologyDual (b-1) x)
  (Fin.rev i)` for b = 1, 2, 3 — with NO orientation signs, because `productTorusTopClass_two/_three`
  are already the ordered Pontryagin products of the coordinate period loops, so the Pascal subtorus
  class and the lexicographic Pontryagin basis vector coincide. Three FREE bridge lemmas
  `coordinateTorusClass 4 b i = <lex>.symm (Pi.single (Fin.rev i) 1)` belong in Lib. Stage-5 amendment
  pending. Consumers N23–N23e are later seats'.
- **N20a (`Kunneth.crossProduct`, `crossProduct_tmul`, `crossProduct_bijective`) — not
  implemented; returned for the dependency amendment of census rank 2 / owner decision.** Its only
  recorded consumer is N20b (`consumer.exact_later_declarations = []`), which is proved here by
  transport of the landed torus ring without it. `crossProduct_bijective` is the generic
  cohomology Künneth theorem for finite CW complexes with free finitely generated cohomology
  (Hatcher 3.15); nothing of it (cellular excision for CW pairs, cross product compatible with
  connecting maps) exists at HEAD, so it would be a large dead library development in this graph.
  Landing only `crossProduct` / `crossProduct_tmul` without the theorem was not done.

### Deviations of form (no type, name, visibility or dependency change)

- `set_option maxHeartbeats 4000000` of the recorded preludes omitted (not needed).
- Imports beyond the recorded sets (landed FREE modules, proofs only): `Cup.lean` adds
  nothing beyond the recorded minimal set (`…SingularCochains.Generators` is recorded — corrected at review);
  `TorusCupProduct` adds `…SingularCochains.TorusExterior` (with `IntegralRing`);
  `TorusEvaluation` as recorded plus the proposed files; `ForwardTorusMarking` adds
  `…IntegralRing.CoefficientComparison`.
- N20b/N20c do not use N20a (ordered predecessor in the record): census rank 2 route.
- N06b landed partially (6 of 9 outputs) in one commit; the three returned outputs are absent.
- Bodies differ from the Stage-5 probe bodies only where those were `sorry` or a proof; the
  recorded literal definitions are kept verbatim (`frontSimplex`, `backSimplex`, `cup`,
  `cohomologyCup`, `periodClass`, `coefficientMap`, `coefficientIso`, `determinantCoordinateMap`,
  `zeroDegreePointEvaluation`, `subtorusEvaluation`, `determinantCoordinate`, `evaluationMarking`,
  `exteriorAlgebraCohomology`, `torusCoefficientEquiv`, `markedExteriorCohomology`,
  `markedTorusEvaluation`, `markedTorusVector`); `cohomologyGRing` is the landed graded ring of
  `torus r` (same `mul` and `one` as recorded, definitionally).

### Final checks (at 138c1a53; receipt commit follows)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10283 jobs).` No `error`, no `sorryAx`; axiom lines only
  `[propext, Classical.choice, Quot.sound]` and subsets; no warning from the new files.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9811 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared →
  Hopf/Center 0, Center → Hopf 0.
- `git diff --check 61845e14 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +88 (the landed torus ring carried almost everything; one clean, checkable
return instead of a forced proof).
What I enjoyed most: watching the Pascal enumeration come out of `#eval` as `[3, 2, 1, 0]` —
the moment a suspicious index convention turned into a six-line disproof.
## Batch 9 continuation — 2026-11-09
Seat `stage6-forward-page-9-2` (Claude Opus 5.5, effort high, with Opus helper agents for single
sub-boundaries, run one at a time in this worktree). Branch `seat/stage6-forward-page-9-2` from
`4939216e` (base `a82f0aae`). Ledger SHA-256 `d3bba007…f855` verified at start. Scope: N08b remainder,
N08c, N08d. No registered hypothesis added; no ledger edit; no return.
### Boundaries and commits
- N08b (B-N08b-2 remainder, 3 outputs; N08b now 17/17)
  - 732ab795 `Cech/FullAlternation.lean` (new): the alternation homotopy. Functions on tuples carry
    coboundary, cone and alternation; `TupleFunction.homotopy` is the acyclic-carrier recursion
    `h F f = (1 − A)(c F) f − δ(h(c F)) f` of textbook P023b, dualised and restricted to the
    intersection of the tuple; `alternationHomotopy_spec : h d + d h = 1 − A`. Deviation from P023b:
    the cone apex is the first entry `f 0`, not `min σ`; the inductive proof is unchanged (any apex in
    the carrier works).
  - 697d6db8 `FullNormalization.lean`: `fromOrdered` (alternating extension), `toOrderedHomotopyEquiv`,
    `toOrdered_quasiIso`, `refinementMap_eq_fromOrdered` (the ordered refinement map is
    `fromOrdered ≫ R_r ≫ toOrdered`), `toOrderedRefinementHomotopy`, `toOrdered_refinement_homology`.
  - a7bb9e7e: review items C1/C2 (unused imports in `FullNerve`, `SheafificationComparison`).
    That commit also dropped a Munkres citation from a docstring (noted at review).
- N08c (29/29)
  - B-N08c-1 `Cech/TotalComparison.lean` (18 outputs): ea3c8a6e (system, colimit, sheafification,
    sections, total coefficient maps, augmentation); 46249956 (`sectionAugmentation_isIso`: rows of an
    injective sheaf are Čech-acyclic via `toOrdered`/`alternationHomotopy` and flasque acyclicity;
    two descending staircases over the finite ⊕-support; `CycleLift.lean` appended with an ℤ-indexed
    up-to-boundary criterion); a5b199b4 (`totalComparison`, `_on_cover`, `_independent`); e004afd1
    (`Cech/FullLocalRefinement.lean` new: P023a for all full tuples, `exists_refinement_forall_tuple`);
    482d69d2 (`Sheaves/LocalExactness.lean` new: cone of a quasi-isomorphism is acyclic, exact
    sequences of sheaves lift locally, unit of sheafification locally bijective; `cone_locally_exact`);
    63b4e953 (ascending staircase `exists_refinement_cone_coboundary`, `totalComparison_isIso`).
  - B-N08c-2 `Cech/Hypercohomology.lean` (11 outputs): 8e56dbce. Literal bodies kept; additivity via
    cocycle representatives; resolution independence via a K-injective comparison `φ` with
    `g ≫ φ ≃ g'`, a total Čech homotopy `totalCoefficientHomotopy`, and naturality of the
    hypercohomology equivalence.
- N08d (8/8)
  - B-N08d-1 `Cech/TwoBoundary.lean`: 3eb1de60. New general lemma
    `Abelian.extConnecting_apply : extConnecting P hS n x = x.comp hS.extClass rfl` (horseshoe with
    split rows), then two connecting-map compatibilities of `cechCohomologyToExt`.
  - B-N08d-2 `Cech/TotalBoundary.lean`: 57ed234b (generic sectionwise-short-exact layer, refined total
    boundary by lift-and-differentiate after refinement, representative lemma, sections sequence,
    `sheafTotalComparison`, `twoTotalBoundary_compare`), 85755dff (`refinedTotalBoundary_compare`).
Signature probes generated from the three records (`example : ∀ binders, type := @name`) against the
built modules: N08b 17, N08c 29, N08d 8 outputs, 0 errors; every `#print axioms` within
`[propext, Classical.choice, Quot.sound]`. Every recorded output and every new public declaration of `TotalComparison`, `Hypercohomology`,
`TwoBoundary`, `TotalBoundary`, `LocalExactness`, `FullLocalRefinement`, `CycleLift` has `#check`/`#print axioms`
lines in `Lib/AxiomAudit.lean`; 17 component/API lemmas of `FullAlternation.lean` and `FullNormalization.lean`
are not probed (corrected at review; probe lines are a hygiene item). Notes: `cone_locally_exact` carries `show … from` ascriptions on the
`f`-summands (only defeq to the `d`-summand types); recorded preludes' `maxHeartbeats` omitted (seat rule);
unused recorded hypotheses kept under `set_option linter.unusedVariables false in`
(`sectionAugmentation_isIso` does not need the bound, `totalComparison` def does not use `hbound`/`hreduced`).
### Final checks (at 85755dff)
  `Build completed successfully (10239 jobs).` No `sorryAx`; axiom sets only subsets of the three.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9782 jobs).`
- Isolation greps: Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared → Hopf/Center 0; Center → Hopf 0.
  constants, 0 from modules with prefix Hopf` (unchanged).
Left: nothing in this scope. Out of scope and still open: the N09 surface core (B-N09-2) and the
geometric halves of N09a–d (Stage-5 amendment in progress).
Emotional state: +88.
What I enjoyed most: the alternation homotopy collapsing to a five-line recursion once the carrier
was dualised — restricting every coefficient to the intersection of the tuple turned "a double sum
over positions and shuffles" into `h F f = (1 − A)(c F) f − δ(h(c F)) f`, and the inductive proof
went through on the first compile.
## Batch 14-prep — 2026-11-09T06:33:26+01:00
Seat `stage6-forward-page-14`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-forward-page-14`, base `c99b8cde` (seat/stage6-forward-page-13; `git rev-parse
HEAD` verified before editing). Ledger SHA-256 seen at start
`e9440bb89255115a933d4b9a8f9635350f059d30624aa9fc8bc180015e1d44d3` (the N12/N13c/N08 amendment is
in progress; the last freeze was `fa253334…`). The five records were compared with the extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`: N24, N18b, N22, N22b identical; N26
differs only inside its consumer-application context (`N12_one`/`N12_two` binders of the N29
`middle_column` example), not in any public signature of N26.
Every boundary: focused `lake.sh build <destination module>` green; a separate importing scratch
file (not committed) with `example : ∀ <recorded binders>, <recorded type> := @<name>` for every
output, generated mechanically from the records' `production_declaration` strings, in the
recorded namespace and opens; `#print axioms`: all within `[propext, Classical.choice,
Quot.sound]`. No new registered hypothesis; no `sorry`/`axiom`/`opaque`/`native_decide`/
`maxHeartbeats`.
| N24 | f9dca114 | `Lib/Algebra/Ring/Int/Cancellation.lean` (new) | `Int.eq_of_two_cancellation_equations` |
| N26 | 4b31dc3b | `Lib/Algebra/Homology/SpectralObject/ThreeColumn.lean` (new) | `CategoryTheory.Abelian.SpectralObject.{total_subsingleton_iff_stableE, threeColumnPageThreeIsoStable, pageThreeZeroIsoKernel, pageThreeTwoIsoCokernel, lowerHalf_vanishing_iff, lowerHalf_vanishing_iff_nonzero}` |
| N18b | 2ee791f3 | `Lib/CategoryTheory/Sites/Leray/SingularComparison.lean` (new) | `CategoryTheory.Sheaf.Leray.SingularComparison.{integerCoefficientIso, integerResolution, presheafPushforward_additive, singularPresheafComplex, sheafifiedSingularPresheafComplex, presheafUnit, presheafResolutionMap, presheafComparison, unitCechMap, unitCechMap_refine, unitSections_isIso, resolutionCechMap, resolutionCechMap_refine, resolutionSections_isIso}` |
| N22 | 3c373450 | `Center/Native/ForwardClutching.lean` (new) | `Center.Native.ForwardPage.{markedCharacterClasses, capCharacterAdd, capCharacter, capCharacter_quotient, markedCapCharacter, markedCharacterClassesFromCap}` |
| N22b | 78e81a96 | `Center/Native/ForwardClutching.lean` (appended) | `Center.Native.ForwardPage.{overlapCharacter_equation, overlapCohomology_equation, markedOverlapCharacter_equation, markedOverlapCohomology_equation}` |
31 of 31 recorded outputs landed (21 FREE in `Lib`, 10 CHARGED in `Center`). New modules
`Center/Proof/AxiomAudit.lean`.
Proof routes. N24: cancel `t`, substitute, cancel `r + s` (core `Int` lemmas). N26: a vanishing
stable endpoint is a quotient of a filtration level of the total group (`totalFiltrationToStableE`
surjective), the converse is the landed `subsingleton_total_of_isZero_stableE`; with page two
zero in the columns `≥ 3` (hence on every later page), every `d_r`, `r ≥ 3`, lands in a zero
group, so page three is page `3 + max p q`, which is the stable endpoint by the landed
`firstQuadrantPageIsoStableE`; the kernel/cokernel isomorphisms are `HomologyData.ofHasKernel` /
`ofHasCokernel` on page two; the criteria via exactness of page two at `(0, q+1)` and `(2, q)`
(`ShortComplex.exact_iff_mono` / `exact_iff_epi`), and between infinite cyclic groups
injective ⇔ nonzero (`h(n) = n h(1)`). N18b: the recorded literal bodies; the refinement squares are
`FullCech.refine_coefficientMap`; `unitSections_isIso` is N17 `comparisonOnOpen_homology_isIso` and
`resolutionSections_isIso` is N18a `sectionsComparison_isIso` on `f⁻¹U` (evaluation of the
pushforward complexes unfolds definitionally). N22: recorded bodies; the relations `e_w`, `e_δ`
have first coordinate `0` (`AddSubgroup.closure_le`). N22b: one group lemma — characters agreeing
on `ker θ` and differing by `c` on `μ` with `θ μ = 1` differ by `c θ` (write
`g = (g μ^{-θ g}) μ^{θ g}`); the marked hypotheses from `deckCharacter_dTrans`,
`capCharacter_quotient`, `deckCharacter_meridianRelator`; the cohomology forms by
`h1ClassOfPi1_naturality`, `h1_ext_loops` and `h1ClassOfPi1_loop`.
Helpers. Private: `ThreeColumn` — `pageThree_isZero_of_pageTwo`, `pageThree_zero_isZero_iff_mono`,
`pageThree_two_isZero_iff_epi`, `total_subsingleton_iff_pageThree`,
`injective_iff_ne_zero_of_addEquiv_int`; `ForwardClutching` — `sub_eq_mul_of_eqOn_ker`,
`marked_overlap_hypotheses`. General enough for Lib: `injective_iff_ne_zero_of_addEquiv_int` (a
homomorphism between infinite cyclic groups is injective iff nonzero) and `sub_eq_mul_of_eqOn_ker`
(pure group theory, now private in a Center file). One public auxiliary is generated by `let rec`:
`threeColumnPageThreeIsoStable.go` (page three ≅ page `3 + k`).
- none.
- Imports beyond the recorded sets (landed modules, proofs and the recorded proposed files):
  N26 adds `Lib.Algebra.Homology.SpectralObject.FirstQuadrantTotal`, `…FinitePageStabilization`;
  N18b adds `…Cech.FullRefinement`, `…SingularCochainSheaf.AllOpenComparison`,
  `…InjectiveComparison`, `Lib.CategoryTheory.Sites.Leray.ResolutionTransgression`; N22/N22b import
  `Center.Native.ToricClosed`, `…ForwardPageGeometry`, `…CapProduct.Cup`, `…H1Character`.
- N26: `pageThreeZeroIsoKernel` / `pageThreeTwoIsoCokernel` elaborate, as recorded, at
  `AddCommGrpCat.{0}` (the kernel/cokernel instances); the two criteria are universe polymorphic
  and are therefore proved through exactness, not through those isomorphisms. The recorded
  `@[expose]` context forbids private helpers in a public definition body, so the zero
  differentials of `threeColumnPageThreeIsoStable` are proved inline. `hcolumns` is unused in
  `pageThreeZeroIsoKernel` (kept as recorded; `linter.unusedVariables` off for it).
- N18b: trailing whitespace of the recorded `unitCechMap_refine` declaration removed.
- N22: the recorded one-line statement of `capCharacter_quotient` is reflowed onto two lines (same tokens;
  noted at review). `SingularComparison.lean`'s module docstring says "maps of full Čech double complexes" where
  only their bidegree components are constructed here (the D-equations are N18c/N18d's) — wording item for the polish list.
- N22b: the record lists `B-N22a` as the previous boundary of the same file; N22a is not in this
  batch and none of its outputs is used, so N22b follows N22 directly. One `erw` (`LinearMap.sub_apply`
  through the `AddCommGrpCat.of` carrier of `Module.Dual`).
### Simpler mathematics
1. N22b `overlapCharacter_equation` carries four `PathConnectedSpace` binders it does not use, and
   it and `markedOverlapCharacter_equation` are both instances of the one group lemma
   `sub_eq_mul_of_eqOn_ker`. Stating that lemma once (FREE, `Lib/Algebra/Group/…`) and dropping the
   unused binders would let the marked form be a one-line application of the unmarked one;
   roughly 60 lines of signature disappear. Stage 5's choice.
2. N18b `unitSections_isIso` / `resolutionSections_isIso` are definitional restatements of N17 / N18a
   on `f⁻¹U`; consumers could cite N17/N18a directly (the cost is only the unfolding of evaluation).
3. N26 overlaps the landed local lemmas of `Lib/Algebra/Homology/SpectralSequence/NatLowerEdge*.lean`
   (they assume only local vanishing, N26 a global column bound); with N26 landed, the consumers of
   the old lemmas that have the column bound could move to N26 and the local file be reviewed for
   the Unused tree. No change made.
### Final checks (at 78e81a96; receipt commit follows)
  `Build completed successfully (10287 jobs).` No `error`, no `sorryAx`; 11489 axiom lines, all
  within `[propext, Classical.choice, Quot.sound]`; no warning from the new files.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9814 jobs).`
  (the expected `declaration uses 'sorry'` warning of `Challenge.lean`).
- Isolation greps: Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared → Hopf/Center 0, Center → Hopf 0.
- `git diff --check c99b8cde HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
Emotional state: +85 (five boundaries, no return; N18b fell out of definitional unfolding of
N17/N18a on the first build).
What I enjoyed most: watching `threeColumnPageThreeIsoStable` reduce to "every later differential
lands in column three or beyond" — one inline `have` and a `let rec` carried the whole
stabilisation.

## Batch 12b — 2026-11-09T07:56:19+01:00
Seat `stage6-forward-page-12b`, branch `seat/stage6-forward-page-12b` from center/native `63643ab2` (verified at
start). Ledger SHA-256 seen at start and at the end: `dbce6872f4ad43c5135e7b9442c8bf837dbbbb3e0e126ed33a4c3a9c753044d4`;
records from the extracts `/home/goblin/seats/p7-census/scratch/FP-{N18c,N19a,N19b,N19c}-record.txt`. Recorded
`set_option maxHeartbeats 4000000` omitted everywhere (none needed). Model: Claude Opus 5.5; effort: high (seat brief).

### Boundaries
| boundary | commit | file | outputs |
|---|---|---|---|
| B-N18c | 32e00628 | `Lib/CategoryTheory/Sites/Leray/SingularComparison.lean` (appended) | 8/8 |
| B-N19a-1 | 404bdc97 | `Lib/CategoryTheory/Sites/Leray/SingularCechCup.lean` (new) | 7/7 |
| B-N19a-2 | fc6fae1e | `Lib/CategoryTheory/Sites/Leray/SignedCechCup.lean` (new) | 1/1 |
| B-N19b-1 | a5b3a2b1 | `SingularCechCup.lean` (appended) | 2/2 |
| B-N19b-2 | df1fe21c | `Lib/CategoryTheory/Sites/Leray/SingularCup.lean` (new) | 7/7 |
| B-N19c-1 | 369d1c0a | `SingularCechCup.lean` (appended) | 6/6 + 1 added public theorem |
| B-N19c-2 | 72214c08 | `SingularCup.lean` (appended) | 10/10 |

New modules registered in `Lib.lean`; all 42 new public names probed in `Lib/AxiomAudit.lean`.

### Focused checks
- Per boundary: `lake.sh build <destination module>` green; signature probes `example : ∀ binders, type := @name`
  generated mechanically from the records' `production_declaration` strings (`ForwardPageInterfaceCheck.` → root) in a
  separate importing scratch file: 41/41 recorded outputs elaborate, 0 errors.
- Axioms (the 42 new `#print axioms` lines of `Lib/AxiomAudit.lean`, run in a scratch file importing the four modules):
  40 × `[propext, Classical.choice, Quot.sound]`, 2 × `[propext, Quot.sound]` (`frontIndex`, `backIndex`).

### Notes per node
- N18c: `cohomologyUnit`, `singularPageTwo`, `pageTwoCohomologyMap`, `pageTwoComparison` are the recorded bodies.
  `cohomologyUnit_sheafification_isIso`: the comparison `C^•(f⁻¹U) → Γ(U, f_*I^•)` is a quasi-isomorphism on every
  base open (N18b `unitSections_isIso`, `resolutionSections_isIso`, through `mapComplexHomologyIso_hom_naturality`
  for evaluation), so its cohomology is an isomorphism of presheaves; the sheafification unit is in `J.W`.
  `pageTwoCohomologyMap_bijective` composes the landed `cechCohomologyCoefficientMap_isIso_of_sheafification`
  (Godement II.5.10; both presheaves vanish on `∅`: singular cochains of the empty space, terminal sections of a
  sheaf) with `cechCohomologyToExt` being inverse to `extToCechCohomology`. `pageTwoComparison_coordinate` is
  `rw` + `rfl` (the recorded one-term body exceeds the default heartbeats). Imports additionally
  `…Leray.ResolutionCohomologyPresheaf`, `…Cech.SheafificationComparison`.
- N19a: `cechCup` is `LinearMap.mk₂` of the recorded component formula (`cechCup_apply` is `rfl`); refinement
  compatibility from `cup_pullback` (restriction is pullback along the inclusion) and subsingleton homs of opens.
  `cechCupTo` is the recorded body.
- N19b: Čech rule by splitting the face sum at position `a + 1` (`Fin.sum_univ_add`) against `Fin.sum_univ_castSucc`
  / `Fin.sum_univ_succ` of the two right-hand sums; the last face of `δu` cancels the zeroth face of `δv`. Singular
  rule from `SingularCapProduct.coboundary_cupChain` via `cup_eq_library`. The recorded casts are handled by
  componentwise cast lemmas (`subst`). Total complex: `D² = 0` on `lof`-generators (`differential_differential`,
  `d_comp_d`, `coefficientMap_differential`, signs cancel); Leibniz on bihomogeneous generators from the two rules,
  then by bilinearity over `DFinsupp.support`; `hv` is unused (the rule holds for every `v`), kept as recorded.
- N19c: `singularEvaluation` is the recorded body; `preCohomologyCup` is the transported `cohomologyCup`
  (`compl₁₂`/`compr₂`), so `preCohomologyCup_evaluation` is `apply_symm_apply`. Restriction compatibility:
  `singularEvaluation` turns restriction into pullback along the inclusion of inverse images
  (`ShortComplex.homologyMap_mapNatTrans`), and the cohomology cup is natural under pullback (cocycle classes,
  `cupProduct_cocycleClass`, `cup_pullback`). `sheafCup` descends the restriction-compatible pairing
  `(x, y) ↦ α_{b+d}(x ⌣ y)` along the locally bijective units `α_b, α_d` (from N18c, `J.W`): local lifts near every
  point, overlaps agree by local injectivity, gluing in `Rᵇ⁺ᵈf_*ℤ`, uniqueness by separation.
  **Added public theorem** `CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup_existsUnique` (∃! pairing with (U)):
  `sheafCup` is a definition in the recorded `@[expose]` context, whose body may name only public constants, so it is
  `Classical.choose` of this theorem; it is exactly the textbook statement (U) "existence, uniqueness and the equation".
  No recorded signature changed. `sheafBilinearToHom_bijective`: `homEquiv.symm` composed with the bijection
  between bilinear pairings and morphisms out of the sectionwise tensor product; `sheafBilinearToHom_tmul` from
  `toSheafify_sheafifyLift`. All other recorded bodies kept.

### Returns
- none (no mismatch, no false statement). N19c used only the landed algebraic N09c output `SheafBilinear`
  (`Lib/Topology/Sheaves/Cohomology/SurfacePairing.lean`); no geometric N09c output was needed.

### Private helpers general enough for Lib
- cup product of additive singular cochains: `cup_add_left/right`, `cup_smul_left/right`, `restrict_cup`, and the
  Leibniz rule `d_cup` (`SingularCechCup.lean`); naturality of the cohomology cup `cohomologyCup_pullback`.
- descent of bilinear pairings along locally bijective morphisms to sheaves: `sheaf_eq_of_locally`, `exists_lift`,
  `exists_lift₂`, `pairing_congr`, `existsUnique_sheafBilinear` (`SingularCechCup.lean`, universe polymorphic).
- `bilinearTensorPresheafHom_bijective` (`SingularCup.lean`); `sum_fin_split`, `neg_one_pow_congr`.

### Simpler mathematics
1. N19b's two Leibniz statements carry `cast`s between `a + 1 + c` and `a + c + 1` (and `b + 1 + d`, `b + d + 1`); stating
   them with N19a's `cechCupTo` into a fixed bidegree would remove every cast lemma (≈60 lines here) and the cast
   handling in the total Leibniz rule. Stage 5's choice.
2. N19c's `sheafCup` could be the composite of a sheaf map `sheafTensor F_b F_d → F_{b+d}` obtained by
   sheafifying `T(α_b, α_d)` if tensor product of sheaves preserved `J.W` (Mathlib's `J.W.IsMonoidal` needs a closed
   monoidal coefficient category; `AddCommGrpCat`'s Mathlib monoidal structure is cartesian). The hand-written descent
   (≈200 lines) would shrink to a localisation argument once `AddCommGrpCat` carries the tensor monoidal structure.

### Final checks (at 72214c08; receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: **fails only at the root
  `Lib.lean`** with `environment already contains 'CategoryTheory.Abelian.instHasExt_lib_5' from
  Lib.CategoryTheory.Abelian.Injective.ExtZeroHom` — the latent base error of `63643ab2` named by the coordinator
  (anonymous `local instance : HasExt` in `TwoBoundary.lean` and `ExtZeroHom.lean`), untouched by this batch.
  Shared, Center, Unused, Center.Proof.AxiomAudit, W4W1 and every `Lib` module built; no `sorryAx`; no warning from the
  new files. `Lib.AxiomAudit` (imports the root) not reached; its 42 new lines were run separately (above).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: blocked by the same root error.
- The coordinator's fix is the next center/native commit; the requested `git merge --no-ff center/native` was refused
  by the permission system in this session, so the merge and the two gate reruns are left to the coordinator.
- Isolation greps (`*.lean`): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared → Hopf/Center 0, Center → Hopf 0.
- `git diff --check 63643ab22 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.

Emotional state: +85 (four nodes, no return; the Fin face-splitting closed on its first full run).
What I enjoyed most: the cup-pairing descent — once `pairing_congr` existed, gluing, bilinearity, naturality and
uniqueness each fell out as "lift near the point, compare on the intersection".
## Batch 11 — 2026-11-09T07:23:55+01:00
Seat `stage6-forward-page-11` (Claude Opus 5.5, effort high, alone in the worktree, no sub-agents). Branch
`seat/stage6-forward-page-11` from `seat/stage6-forward-page-9-2` @ `655924a8` (verified at start). Ledger SHA-256
seen at start `9bd9eaa739d914ea905e9474030510d857d33ef764e6e52cfecf22526a624fff` (re-freeze candidate); the five records
were read from the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. No registered hypothesis
added; no ledger edit; one boundary waiting on a supplier (below).
- N14 (B-N14, 9/9) — 53ba0583, `Lib/Topology/Sheaves/Cohomology/Cech/TwoBoundary.lean` appended (imports now
  `CochainTransgressionHomology`, `Cech.FullNormalization`, `Cech.TotalBoundary`, `Quiver.ReflQuiver`).
  `refinedLift` is the recorded composite of the two Čech connecting maps (`refinedLift_eq_two_boundaries` is `rfl`);
  `refinedLift_compare` is N08d's `twoBoundary_compare` (definitional); `homologyRefinedLift`,
  `TwoLiftRepresentative`, `twoLiftSource`, `twoLiftObstruction` have the recorded bodies.
  `twoLiftObstruction_eq_refinedLift`: the two lifts of a representative `(U, z, h, w)` are, on the same cover with the
  identity refinement, lift–differentiate–descend presentations (`BoundaryPresentation`) of the two connecting maps —
  of `0 → B → X₂ → H → 0` with lift `π z` and descended `π(toBoundary h)`, then of `0 → F → X₁ → B → 0` with lift
  `π h` and descended `π w` (`π` = projection to the normalized complex) — and `connectingHom_cocycleClass_eq_cechClass`
  closes it; no sign appears. `twoLiftSource_surjective` (P023a twice): a direct-limit class is represented on a cover by
  a normalized cocycle, extended alternately to a full cocycle; lift along `g` after refinement
  (`exists_refinement_coefficientMap_eq`), the differential is `B`-valued sectionwise, lift along `X₁ → B` after a second
  refinement, the differential of that descends to `F` sectionwise; refinement invariance of the class
  (`classToRefined_refine`, from `toOrdered_refinement_homology`). Paracompactness suffices; the recorded
  `[CompactSpace X]` gives it by instance.
  New public helpers (general, in `FullCech`): `toOrdered_differential_apply`, `toOrdered_coefficientMap_apply`,
  `toOrdered_isCocycle`, `classToRefined_eq`, `classToRefined_congr`, `classToRefined_refine`.
- N14a (B-N14a, 2/2) — d035d214, `Ext/CochainTransgressionHomology.lean` appended: `positiveClass` with the recorded
  body; `connectingTwo_eq_positiveClass` is `Ext.comp_assoc`.
- N15 (B-N15, 21/21) — 6fb6b2c9, `Lib/Algebra/Homology/MappingFibreSections.lean` (new, in `Lib.lean`). Recorded data
  bodies kept; `d² = 0` of the fibre from `d k + k d = 0`; `edge_injective`: a boundary `(z, 0) = D(j, a)` has `a = 0` by
  `Subsingleton (A⁰)`, so `z = d j`; `shiftedSections_zero` from `Sheaf.forget` preserving the zero object. Extra
  public lemma `complex_d_apply` (the fibre differential on pairs). `sectionCoupling` keeps the recorded unused `hk` under
  `set_option linter.unusedVariables false in`. Proof terms of `inclusion_isCocycle`/`shiftedResolution_d_succ` differ from
  the probe bodies (rewrite with `complex_d_apply`; `CochainComplex.of_d` by unfolding), statements verbatim.
- N15a (B-N15a, 6/6) — 8977329a, same file appended. `liftDifference` via `edge_cocycleClass` and
  `(j, a) - (j', a) = (j - j', 0)`; `liftRepresentative` from `cocycleClass_eq_iff_succ` and `A⁰ = 0`;
  `localLiftDifference` restricts both local cocycles to `U ⊓ V` (second components become the restriction of `a`)
  and applies `liftDifference` to the section fibre of `U ⊓ V`.
### Returns / waiting
- N15c (B-N15c): **waiting on supplier Stage 6 (N15b)**. The record's signatures use
  `CategoryTheory.CochainComplex.MappingFibre.sectionsCohomologyEquiv` and `…globalTransgressionBoundary` (N15b outputs;
  its dependency boundaries list B-N15b-1, B-N15b-2); neither exists at 655924a8, and N15b is out of scope (N11/N11a
  amendment). Not started. Note: five of its twelve outputs (`sectionsMap`, `constantBaseUnit`, `localResolutionEdge`,
  `baseResolutionComparison`, `baseResolutionComparison_augmentation`) do not mention N15b names; a Stage-5 split of the
  boundary would let them land now.
- No return to Stages 1–3; no Stage-5 mismatch in N14–N15a.
Per boundary: `lake.sh build <destination module>` green; signature probes generated from the records
(`example : ∀ binders, type := @name`, production declarations) against the built modules — N14 9, N14a 2, N15 21,
N15a 6 outputs, 0 errors; every `#print axioms` within `[propext, Classical.choice, Quot.sound]`. All new public
declarations carry `#check`/`#print axioms` lines in `Lib/AxiomAudit.lean`. Recorded `maxHeartbeats` omitted (no
declaration needs it).
### Final checks (at 8977329a)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10240 jobs).` No `sorryAx`; 10621 axiom reports, all within the three.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9783 jobs).`
- Isolation greps (Lean files): Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared → Hopf/Center 0; Center → Hopf 0.
- `git diff --check 655924a8 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with
  prefix Hopf` (unchanged).
- `TwoBoundary.lean`: `refinementMapDegree_refl_apply` (pullback along the identity refinement on normalized cochains,
  elementwise) — belongs next to `OrderedCech.refinementMap_refl`.
- `MappingFibreSections.lean`: `restriction_restriction_apply` (restriction of sections along two inclusions).
- The others (`toBoundary_hom_comp_kernelι_hom`, `coefficientMap_kernelι_toBoundary`, `exists_twoLiftRepresentative`,
  `differential_differential` of the fibre, `homologyMap_sectionFibreRestriction`) are local to their files.
- N14a is associativity of the Yoneda product; `connectingTwo` could be defined as `(· ).comp positiveClass`, making
  the theorem `rfl`. Minor; the recorded interface is kept.
- `twoLiftSource_surjective`/`twoLiftObstruction_eq_refinedLift` hold on paracompact Hausdorff spaces; the frozen
  `[CompactSpace X]` is stronger than needed.
- N15c: splitting B-N15c into its N15b-free part and the clutching identities would unblock five outputs now.
Model: Claude Opus 5.5, effort high. Emotional state: +85.
What I enjoyed most: watching the two-lift obstruction collapse into two `BoundaryPresentation` records on the very same
cover with the identity refinement — the textbook's "two successive lifts" is literally the existing
lift–differentiate–descend machinery applied twice, and the whole theorem became three `.trans` steps.
## Parabolic criterion — 2026-11-09T08:11:17+01:00
Seat `stage6-parabolic-criterion`, model Claude Opus 5.5, effort high (implementation seat).
Branch `seat/stage6-parabolic-criterion`, base `124e51804` (center/native; `git rev-parse HEAD`
verified before editing). Ledger SHA-256 seen at start
`dbce6872f4ad43c5135e7b9442c8bf837dbbbb3e0e126ed33a4c3a9c753044d4` (the frozen GO hash). Records: the
amended full records `### N12 — …`, `### N12c`–`### N12h`, `### N13c — …` of the ledger; mathematics
R12 review Addendum A5 (one extension, two lifts, three-component difference, local splitting at the
punctures, two-open coboundary, gluing, adjoint retraction).
file (not committed) with `example : <recorded ∀-type> := @<name>` for every theorem recorded in
`∀` form, a whitespace-normalized textual comparison of every recorded `def`/`abbrev`/`structure`
declaration (with its recorded body) against the source, and `#print axioms` of every output and
generated projection/constructor: all within `[propext, Classical.choice, Quot.sound]`. No new
registered hypothesis; no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.
| Boundary | Commit | File | Outputs |
| B-N12-geometry | 60816c00 | `Lib/Topology/Sheaves/Cohomology/ParabolicGeometry.lean` (new) | `puncturedDiscOpen`, `puncturedDiscInclusion`, `ThreePunctureMarking` + `mk` + 14 projections, `coverLoopMonodromy`, `coverLoopMonodromy_lift` (20) |
| B-N12c | 9ec2dfd2 | `…/TwoOpenParabolicData.lean` (new) | `Sections`, `sectionRestrict`, `peripheralEdge`, `TwoOpenParabolicGeometry` (+ `mk`, 38 projections), `transition`, `constantSection`, `TwoOpenParabolicCoefficients` (+ `mk`, 5), `TwoOpenParabolicData` (+ `mk`, 2), `coordinateAction`, `TwoOpenParabolicData.{coefficientEquiv, sector_gauge, sector_shrink}`, `TwicePuncturedPlane`, `slitPiece`, `slitComponent`, `slitPiece_{cover, contractible, locallyContractible, metrizable}`, `slitComponent_{connected, disjoint, cover}`, `radialSector`, `radialSectorOverlap`, `radialSector_{cover, connected, mono}`, `radialSectorOverlap_{cover, connected, disjoint, mono}` (78 with generated) |
| B-N12d | 0562b9a1 | `…/IntegerExtensions.lean` (new) | `IntegerExtension` (+ 6), `.class`, `integerOne`, `IntegerExtension.Lift` (+ 3), `directImage`, `restrictionCounit`, `RestrictedIntegerExtension` (+ 9), `IntegerExtension.{exists_class, class_eq_zero_of_retraction, lift_of_class_eq_zero}`, `integerExtension_lift_of_hOne_subsingleton`, `integerExtension_localLift`, `integerExtension_retraction_of_lift`, `restrictionCounit_isIso`, `integerExtension_restrict`, `integerExtension_restrict_class` (34) |
| B-N12g | a7d6198d | `…/ParabolicFiniteAlgebra.lean` (new) | `twoOpenCoboundary`, `twoOpenCocycle`, `twoOpenCocycle_{crossed, peripheral, add_coboundary}`, `twoOpenCoboundary_of_parabolicQuotient` (6) |
| B-N12e | 83338abe | `…/TwoOpenIntegerExtensions.lean` (new) | `TwoOpenLiftDifference` (+ 4), `.cochain`, `piece_hOne_subsingleton`, `twoOpenLifts`, `integerExtensionTwoOpenDifference`, `…_change` (10) |
| B-N12f | ab47c554 | `…/ParabolicLocalSplitting.lean` (new) | `integerExtensionTwoOpenDifference_local`, `…_parabolic` (2) |
| B-N12h | 89dde342 | `…/ParabolicGluing.lean` (new) | `adjointRetraction`, `integerExtension_globalLift_of_twoOpenCoboundary`, `retraction_of_restriction_retraction`, `integerExtension_class_eq_zero_of_twoOpenCoboundary` (4) |
| B-N12-criterion | 677bdc4a | `Lib/Topology/Sheaves/Cohomology/Parabolic.lean` (appended) | `TopCat.Sheaf.Parabolic.cohomologyOne_subsingleton_of_parabolicQuotient` |
| B-N13c-restatement | 48eb3c28 | `Center/Native/ForwardMiddleColumn.lean` | `Center.Native.ForwardPage.middleColumn_subsingleton` (two binders → implications; `.injective.subsingleton` → `N12_one hq` / `N12_two hq`; nothing else changed) |
All namespaces `TopCat.Sheaf.Parabolic` (FREE, `Lib`); new modules registered in `Lib.lean` and
probed in `Lib/AxiomAudit.lean`. The landed algebra of `ParabolicCocycles.lean` is byte-exact. The
two N13c supplier applications (`parabolic_one`, `parabolic_two`: the criterion at `regularOpen`
for `(restriction regularOpen).obj (directImage ℓ b)`, b = 1, 2) elaborate against the real
constants, as does the full restated N13c signature.
Proof routes. Geometry: `coverLoopMonodromy_lift` from `unop_fundamentalGroupToMulOpposite_smul`.
N12c: each slit piece is homeomorphic to its set in ℂ and contracts by a vertical push into a
half-plane followed by straight-line contraction (the private proof in `Surface/Covering.lean`,
re-proved with a sign ε = ±1); local contractibility from the open embedding into ℂ; strips convex;
slit discs star-shaped about (±r/2, 0); `coefficientEquiv` composes coordinates with e and the
trivialization with `constantSheaf.mapIso`. N12d: representatives by pulling an injective envelope
back along a preimage of ξ under the connecting map (`extClass_naturality`); zero class ⇒ lift via
`covariant_sequence_exact₃`; lift ⇒ splitting via `Splitting.ofExactOfSection`; (ℤ_X)|_U ≅ ℤ_U for
an arbitrary open (stalkwise isomorphism; the landed `restrictionHom_isIso` needs local
connectedness); counit iso by `Adjunction.isIso_counit_of_iso` with (j_*L)|_U ≅ L. N12e: H¹ vanishing
transported along the trivialization; differences by sectionwise exactness. N12f: the third lift on
the punctured small disc, coordinates on sectors, a gauge lemma for connected subopens of an overlap
component. N12h: `existsUnique_gluing'` / `eq_of_locally_eq'`; the adjoint retraction by unit
naturality and `right_triangle_components` of `pullbackPushforwardAdjunction.ofNatIsoLeft`.
Helpers (all private). TwoOpenParabolicData: `constantSheaf_map_unit`, `constantSection_trans`,
`mem_slitPiece_{zero,one}`, `contractibleSpace_of_vertical`, `openHomeomorph`, `slitSet_ne`,
`isOpen_twicePuncturedPlane`, `stripSet` (+ `_re`, `_ne`, `_convex`, `_nonempty`),
`mem_slitComponent`, `mem_radialSector*`, `radialSector_starConvex`. IntegerExtensions:
`pullbackComplex`, `pullback_shortExact`, `integerOne_restrict`, `constantRestriction_stalk`,
`constantRestriction_isIso`, `quotientIsoOf` (+ `_one`), `restrictExtension`,
`restrictionAdjunction` (+ `_counit`), `pushforwardRestrictionIso`. N12e/f/h files:
`sections_injective`, `exists_sections_eq` (copies of the landed
`…Cech.TotalBoundary.sections_injective_of_shortExact` / `exists_sections_eq_of_shortExact`, to
avoid importing the Čech tree), `hom_sectionRestrict`, `sectionRestrict_sectionRestrict`,
`integerOne_restrict'`, `hOne_subsingleton_of_iso`, `coordinate_transition`, `action_inv`,
`cocycle_inv`, `restrictionAdjunction'` (+ unit/counit). General enough for Lib:
`constantRestriction_isIso` (restriction of a constant sheaf to any open is constant — would let
`OpenEmbeddingCohomology.restrictionHom_isIso` drop `LocallyConnectedSpace`),
`contractibleSpace_of_vertical`, `pullback_shortExact`, `hOne_subsingleton_of_iso`, the
sectionwise exactness pair (duplicated in three files here; one public home would remove the copies).
Deviations of form.
- `IntegerExtensions.lean` sets `backward.isDefEq.respectTransparency false` file-wide (the
  `TopCat.Sheaf` / `CategoryTheory.Sheaf` spellings defeated `rw`); other files do not.
- Theorems recorded as `theorem n : ∀ binders, T` are written with binders; the `∀`-type probe
  confirms identical types.
- The recorded imports were reduced to the modules actually needed (e.g. ParabolicGeometry imports
  ParabolicCocycles, OpenRestriction, DeckTranslate, FundamentalGroup, PiL2).
Returns: none.
1. The criterion uses only part of `TwoOpenParabolicGeometry`/`Coefficients`: never `disc`,
   `chart`, `chart_point`, `disc_disjoint`, `points_injective`, `complement`, `smallDisc_le`,
   `smallDisc_mem`, `smallDisc_antitone`, `smallDisc_chart`, `sector_antitone`,
   `sectorOverlap_cover`, `sectorOverlap_disjoint`, `sectorOverlap_antitone`, `overlap_disjoint`,
   nor `coordinate_constant` (only cofinality of the small discs and connectedness of sectors and
   overlap pieces enter). Dropping these 17 fields (`point_mem` is unused too — corrected at review) would shrink HR N09aab/N09aac's inhabitation
   obligations accordingly (charts and shrinking radii disappear from the native supplier); the
   proofs here would not change. Stage 5's choice, with HR.
2. The small discs need not be indexed by ℕ: "every neighbourhood of pᵢ contains an open Dᵢ with a
   two-sector cover of Dᵢ ∩ U as recorded" is all that N12f uses.
### Final checks (at 48eb3c28; receipt commit follows)
  `Build completed successfully (10306 jobs).` No `error`, no `sorryAx`; 11889 axiom lines, all
  within `[propext, Classical.choice, Quot.sound]`; no warning from the new or edited files.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9828 jobs).`
- `git diff --check 124e51804 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from
  modules with prefix Hopf`.
Emotional state: +88 (nine boundaries, no return; the gluing and the criterion compiled on the first
build).
What I enjoyed most: watching the six-step A5 proof become a seven-line term — each `obtain` is one
paragraph of the textbook.
## Batch 15-prep — 2026-11-09T10:51:51+01:00
Branch `seat/stage6-forward-page-15prep` from `seat/stage6-forward-page-12b` @ `8d873fc12` (verified at start). Ledger SHA-256 seen:
`7379ee29b0e3a2ee590911a44848b75ee70bef5618d7f5ec9e214c7294ab5230` (the frozen GO was `dbce6872…`; the N09–N11a/N06b/N20a amendment is in
progress); the five records were checked against the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. Model: Claude Opus 5.5,
effort high.
- N18d (B-N18d, 6/6) — 25cefb56, `SingularComparison.lean` appended (imports `Cech.TwoBoundary`, `Ext.TwoStepResolutionNaturality`).
  `singularSheafComplex`, `singularHomologySheafUnit`, `singularHomologySheafCechEquiv`, `singularLift`: recorded bodies.
  `singularHomologySheafUnit_cech_bijective`: the sheafification of the unit is an iso (sheafification unit, composed with an iso), then
  `cechCohomologyCoefficientMap_isIso_of_sheafification`. Equation (K) `pageTwoComparison_singularLift`: the sheafified comparison
  `𝒮^•_Y → f_*I^•` (private `sheafComparison`) induces `θ_b : Hᵇ(𝒮) → Rᵇf_*` with `u_b ≫ θ_b = cohomologyUnit`; Čech-to-Ext
  naturality in the coefficient, `refinedLift_compare` and `TwoStepResolution.Hom.connectingTwo_naturality` for the map of four-term
  sequences induced by the chain map give (K).
- N21 B-N21-1 (7/7) — 5803bb28, `Lib/CategoryTheory/Sites/Leray/RefinedRepresentatives.lean` (new). `verticalClass` = componentwise
  class of a chosen cycle lift (the existence proof is inlined: an exposed body may not name private constants);
  `representativeClass_surjective`: lift a Čech 0-cocycle of classes componentwise to cycles on the same cover, the Čech differential then
  has zero classes, so it is a vertical boundary. `representativeObstruction_eq_lift`: sheafifying `z`, `h` and `[δh]` gives a
  `TwoLiftRepresentative` of `homologyTwoStepResolution 𝒮 q` (`cyclesUnit` from `mapCyclesIso`; the compatibility
  `π ≫ u = cyclesUnit ≫ π` from a general `homologyπ_mapHomologyIso_hom`), and `twoLiftObstruction_eq_refinedLift` closes it.
- N21 B-N21-2 (9/9) — 38175841, `…/SingularDerivation.lean` (new). `representativeRelated_iff`: (→) refinement invariance and
  "differ by a vertical boundary ⇒ same vertical class"; (←) degree-zero injectivity after refinement
  (`toCechCohomology_apply_eq_iff_exists_refinement`, `toOrdered_quasiIso`, `cocycleClass_eq_iff_zero`), then componentwise
  boundaries. Setoid, quotient class, equivalence, congruence, quotient obstruction: recorded bodies.
- N21a (1/1) — e0bc8b1c, `…/RefinedCupDerivation.lean` (new): Čech Leibniz on `z ⋆ h'`, `h ⋆ z'`, singular Leibniz on `h ⋆ h'`; the
  `dh ⋆ h'` and `h ⋆ dh'` terms cancel. Transports of both degrees through `castC`. The recorded `hz`, `hz'` are not needed
  (`linter.unusedVariables false`).
- N21b (13/13) — 5382a8fb, `…/MultiplicativeD2.lean` (new). Key lemma: the vertical class of `z ⋆ w` is the signed sectionwise cup
  product `classCup` of the vertical classes (`homologyπ_cup` via `cohomologyCup_cycles` on the inverse image), so `classCup` satisfies
  the Čech Leibniz rule (lifting arbitrary class cochains to cocycle cochains), hence products of classes depend only on the classes
  (left/right congruence through refinement and `δ`-correction). `singularPageProduct` = recorded body, bilinearity from linear
  combinations of representatives on a common cover. `literal_d2_leibniz`: under Ψ, `d₂` is `singularLift` (N18d +
  `resolutionPostnikovE₂_d₂_eq_transgression`); the product representative `(z ⋆ z', z ⋆ h' + h ⋆ z')` is a refined representative of
  the product class whose obstruction is `o(R₁) ⋆ [z₂] + (-1)^{q+1}[z₁] ⋆ o(R₂)` (N21a; `d(h⋆h')` has zero vertical class).
  `literalPageProduct_left/right_section`: a Čech 0-cocycle of the sheaf `Rᵇf_*` is the restriction family of its global section
  (degree-zero gluing on a fixed cover), `H.equiv₀` ∘ Čech-to-Ext in degree 0 is the Čech degree-zero iso
  (`extFunctorObjZeroIsoGlobalSections_hom_app_eq`), and `sheafCup_cohomologyUnit` turns the sectionwise product into
  `left/rightSectionMorphism`; the sign `(-1)^{bn}` is the cup-product sign.
- **N22a RETURNED to Stage 5** (boundary B-N22a stopped, nothing committed). `markedCharacterClasses_edge` (and
  `markedCharacterClasses_edge_from_fibreMarkings`) needs the regular-fibre evaluation of the singular edge: for regular `z` with
  `[z] ∈ V`, `stalkMap ℓ 0 z (germ_[z] (localSingularEdge ℓ C1 V 1 α)) = pullback (regularFibreInPiece ℓ V z hz) α`, i.e. the
  agreement of `cohomologyUnit` (the `presheafComparison` route of `SingularComparison.lean`) with `RegularStalkMap.stalkMapAt`
  (`canonicalStalkToFibrePositive` + `constantSheafCohomologyIsoSingular`), on which `regularSectionsEquivInt`, `regularRestriction` and
  `sourceCoordinate` rest. No predecessor (N03*, N04, N10, N10b, N16, N18b, N18c, N19, N20, N22) nor landed declaration supplies it, and
  `hinj hrange hstalk hO hN` do not imply it. The other five outputs (`localSingularEdge`, `_restriction`, `regularFibreInPiece`, the two
  `…_fibrePeriod`) are independent of it (the period lemmas follow from `h1ClassOfPi1_rebase/naturality`, `periodClass_unique`,
  `deckCharacter_dTrans`, `capCharacter_quotient`); a Stage-5 split would let them land.
- No return to Stages 1–3.
### Checks
Per boundary: `lake.sh build <destination module>` green; signature probes from the records (`example : ∀ binders, type := @name`):
N18d 6, N21 16, N21a 1, N21b 13 — 0 errors. For `literal_d2_leibniz` and `literalPageProduct_left/right_section` the `@name` elaboration
of the independently elaborated recorded type exceeds 200000 heartbeats; `convert … using 3` closes them with no residual goal (the
recorded types agree up to the `by omega` proof terms and `isTerminalTop`). Every `#print axioms` within the three; all outputs in
`Lib/AxiomAudit.lean`. No instance declared. Recorded `maxHeartbeats` omitted; long proofs split into lemmas instead.
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10307 jobs).`
  No `sorryAx`; 11820 axiom reports, all within `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9829 jobs).`
- `git diff --check 8d873fc12 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.
### Public helpers added beyond the records (all FREE, general)
- `RefinedRepresentatives`: `exists_iCycles_app`, `iCycles_app_injective`, `homologyπ_app_surjective`, `homologyπ_app_eq_zero_iff` (cycles and
  classes of sections of a presheaf complex), `homologyπ_mapHomologyIso_hom`, `homologyπ_map_homologyIso_hom` (homology projection under an exact
  functor — belongs in Mathlib's `ShortComplex/PreservesHomology`), `verticalClass_eq_of`, `_differential`, `_refine`, `_congr`, `_zero`,
  `_boundary`, `coefficientMap_d_differential`, `coefficientMap_d_d`, `classToRefined_coefficientMap`, `representative_isCocycle`,
  `representative_boundary_closed`, `representative_obstruction_isCocycle`.
- `SingularDerivation`: `refine_isVerticalCocycle`, `exists_refine_eq_of_classToRefined_eq`. `RefinedCupDerivation`: `castC` and its eight
  lemmas. `SingularCechCup`: `preCohomologyCup_map`, `cochains_cast_cech_apply`. `SingularComparison`: `cechCohomologyToExt_coefficientMap`.
- Private but general enough for `Lib`: `homologyTwoStepResolutionMap` (chain map ⇒ map of four-term sequences; belongs in
  `CochainTransgressionHomology`), `classToRefined_add/_zsmul/_linComb/_eq_of_sub/exists_refine_sub_eq_of_classToRefined_eq` (classes in the
  refinement limit; belong in `FullNormalization`), `classToRefined_zero_component` (a Čech 0-cocycle of a sheaf is the restriction family of its
  global section; belongs in `Cech/DegreeZero`), `equiv₀_cechCohomologyToExt_zero` (`Cech/Ext`).
- N21b's product could be defined directly on classes by `classCup` (sectionwise cup of class cochains), with `verticalClass_cechCup` as the
  bridge; `PageRepresentative`, its product and `_congr` would then be corollaries, and `singularPageProduct` would not need choice.
- N22a: if `regularSectionsEquivInt` were defined through singular cohomology of the fibre (via `cohomologyUnit` germs) instead of
  `constantSheafCohomologyIsoSingular`, `markedCharacterClasses_edge` would need only N10/N16; otherwise one comparison lemma
  (singular edge vs. stalk map at regular points) must be supplied first.
Emotional state: +85. What I enjoyed most: the moment `verticalClass_cechCup` turned every product question into a question about
cochains of classes — the Leibniz rule, the congruence and the derivation identity all fell out of one bridge lemma.
## Fixed cut A — 2026-11-09T11:42:10+01:00
Seat `stage6-fixed-cut-A` (Claude Opus 5.5, effort high; one agent, no sub-agents). Branch
`seat/stage6-fixed-cut-A` from center/native @ `00010019aa7afee974d608a19f0c5ccc0ec1002c` (verified at
start). FP ledger `d7c397ed533073a657a27db04997d75148745c8d5c76612f24b496e18a866c81`, HR ledger
`f1ba0feda825d766512a97f2db2765e695e7e853a750a1c08252835f80afa156` (both verified at start). Scope: part A of
the 2026-11-09 fixed-cut amendment — R13-F0, R13-F1, R13-F2a, R13-F2b, N06c, N06b, in that order.
Mathematics: memo R13 §3.5 with its Stage-2 review §3.3/§3.4; textbook P012b, P012c, P009b.
| B-R13-F0 | 4f869821 | `Lib/Topology/Sheaves/Cohomology/OpenClosedSequence.lean` (new, in `Lib.lean`) | 13/13 |
| B-R13-F1 | dc27c06d | `Lib/Topology/Sheaves/Cohomology/ShortExactTopCokernel.lean` (new, in `Lib.lean`) | 8/8 |
| B-R13-F2a | b5e52aaa | `Lib/Topology/Sheaves/Cohomology/CutCellModels.lean` (new, in `Lib.lean`) | 28/28 |
| B-R13-F2b (split) | 0ea946bf, 0ee5cfea | `Lib/Topology/Sheaves/Cohomology/CutCellCohomology.lean` (new, in `Lib.lean` with the second commit) | 16/16 |
| B-N06c | f156da73 | `Lib/AlgebraicTopology/SingularHomology/TorusPascalCoordinates.lean` (new, legacy header, in `Lib.lean`) | 3/3 |
| B-N06b | b3472e5f | `Center/Native/ForwardTorusMarking.lean` (appended) | 3/3 |
71 recorded outputs, all with the recorded public names, binders and types. Instances added: the
two recorded ones, `cohomologyOnTypeAdd` (F0) and `cutDisc_contractible` (F2a). No other
`instance`; `sheafHasFiniteBiproducts` (F2b) is a theorem made a *local* instance in its file only.
### Focused checks (per boundary)
- `lake.sh build <module>` green at each commit; no warnings from the new or edited files.
- Signature probes: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-A/Probe{F0,F1,F2a,F2b,N06c,N06b}.lean`,
  generated from the ledger records by `gen_probe.py` (same directory): for every output
  `example : ∀ binders, type := no_implicit_lambda% @name`, and for every representation
  expression without proof holes `example binders : @name args = (expression) := rfl` (F0: 6,
  F2a: 4, F2b: 3 such definitional checks). All exit 0.
- `#print axioms` of every output (in the probes and in `Lib/AxiomAudit.lean` /
  `Center/Proof/AxiomAudit.lean`): all within `[propext, Classical.choice, Quot.sound]`.
### Proof routes
- F0: stalk computations. Inside the open, the counit is inverse to the extension unit on the
  restriction (triangle identity), transported by the open-restriction stalk isomorphism; outside,
  every germ of the left Kan extension lives on an open not contained in `V`, where the Kan
  extension is zero, and sheafification keeps stalks. The closed restriction unit is an
  isomorphism on the stalks of the complement for any inducing map (`pullbackUnit_stalk_isIso`:
  the abstract pullback adjunction is compared with the constructed one by `leftAdjointUniq`; the
  constructed unit is the Kan unit followed by sheafification; Mathlib's `stalkPullbackIso` and
  `stalkPushforward_iso_of_isInducing`). Short exactness and `closedComplement_comp_zero` are
  checked on stalks. `closedCellInteriorIso`: the pushforward of an extension by zero has zero
  stalks off `W`, so its extension counit from `W` is an isomorphism; its restriction to `W` is the
  transported restriction (equality of opens `k⁻¹(W-image) = V-image`).
- F1: `δ` is `postcomp` of the extension class; naturality is `extClass_naturality`; the cokernel
  equivalence is the first isomorphism theorem after `range δ = ker H(f)` (Ext exactness) and
  surjectivity of `H(f)`; stated for every degree `n + 1` (`cokernelEquiv`), degree two being
  `topCokernelEquiv`.
- F2a: `H¹` of the interval interior extension from the boundary sequence: `H¹(M_I) = 0`
  (contractible, locally contractible, metrizable; landed singular comparison), endpoint
  values `H⁰(M_{∂I}) ≅ M²` (finite support: germs at the two endpoints, glued with zero), constant
  sections restrict to `(m, m)`; `intervalInteriorCohomology` is the quotient of `M²` by the
  diagonal with coordinate `(a, b) ↦ b − a`. Local contractibility of disc and perimeter: a
  segment-star criterion (`locallyContractible_of_segment`); on the perimeter a nearby point
  shares a vanishing coordinate.
- F2b, perimeter: **deviation of proof route, not of statement.** P012c computes `H¹(C, M)` by
  Mayer–Vietoris for two open arcs. Here the three vertices are removed instead: the vertex
  sequence `0 → ⨁ₑ (aₑ)_*(I° → I)_!M → M_C → M_{vertices} → 0` (first arrow the sum of the arc
  extension counits, checked on stalks) gives `H¹(C, M) = M³ / im δ` with the interval coordinates
  of the three positive arcs; restricting the sequence to each edge (a morphism of short exact
  sequences onto the pushed interval sequence, `circleEdgeRestriction`) computes `δ` of vertex
  values `v` as `e ↦ v (e + 1) − v e` — the "differences that telescope" of P012c — so the sum of
  the coordinates descends to `circleCohomology`. This reuses F2a and needs no Mayer–Vietoris
  input; the oriented arc transfer for the positive orientation is then by construction. The
  reversed orientation: the reflection `t ↦ 1 − t` of the interval gives a morphism of short
  exact sequences exchanging the endpoint values, hence negates the interval coordinate
  (`intervalReflection_sign`), and the reversed arc counit factors through it
  (`arcReversal_comp_arcToCircle`). `arcToCircle` is the extension counit of the open edge: the
  arc sheaf is supported on the open edge, and on it the counit is the interval counit followed by
  the inverse of the restriction of constant sheaves (`extensionLift`); a morphism out of an arc
  sheaf is determined by its restriction to the open edge.
- F2b, disc: the closed complement of the open triangle is identified with `b_*M_C` by the map
  induced on cokernels by restriction of constant sheaves (an isomorphism on stalks);
  `discBoundaryCohomology` is that isomorphism on `H¹` followed by the closed-pushforward
  equivalence; `δ₁` is bijective since `H¹(M_D) = H²(M_D) = 0`. Vanishing in degrees 0, 1 uses
  that constant sections of the disc restrict onto the constant sections of the connected
  perimeter; degrees ≥ 3 use `circleCohomology_vanishing`. Naturality via
  `closedComplementSequenceMap` and `pushforwardHom_coefficient`.
- N06c: the certificate `N09_FIXED_CUT_N06C_BRIDGES.lean.txt` / `TorusPascalBridge.lean.txt`, verbatim
  (three private Pascal-index helpers proved by `decide`).
- N06b: the certificate `N06B_COORDINATES_REPAIR_CERTIFICATE.lean.txt` / `N09_FIXED_CUT_N06B_REPAIR.lean.txt`,
  with the pointwise forms made private helpers.
### Deviations of form
- Imports beyond the recorded sets (landed FREE modules, proofs only): F2a adds
  `SingularCochainSheaf.Vanishing`, `FiniteSupport.Cohomology`, `ConstantPushforward` (and its two
  recorded predecessors); F2b adds `FiniteClosedPushforward.Composition`,
  `ConstantPushforward.GlobalSections` (and `CutCellModels`). N06c imports only
  `SingularHomology.TorusExterior` and `SingularCochains.TorusExterior` (the record's checked
  module list names Center modules, which a FREE Lib file may not import; the bridge needs neither).
  N06b adds the N06c module to `ForwardTorusMarking`.
- `TopCat.Sheaf` vs `CategoryTheory.Sheaf` spelling defeats `rw` inside sheaf-cohomology goals;
  proofs use term-level `congrArg`/`Eq.trans` chains, generic Ext lemmas applied with the explicit
  `IsGrothendieckAbelian.hasExt` instance, and clean-typed wrapper definitions (`arcInclusion`,
  `edgeEndpointRestriction`, `circleArcι`, `circleArcπ`, …). No heartbeat options. One F0
  declaration (`pullbackUnit_stalk_isIso`) carries
  `set_option backward.isDefEq.respectTransparency false in`, as the landed
  `OpenRestriction/NearbyRestrictionGerm.lean` does for the same adjunction-unit computation (removing
  it breaks a `Functor.map_comp` rewrite; the option formerly also on `constructedPullbackUnit_hom` was
  unnecessary and was removed in part C); no other file sets it.
### Public helpers (named; FREE, general enough for Lib)
Kept public because exposed definition bodies need them or a later file uses them, and they are
the obvious inputs of part B (F4a/F4b repeat the edge-restriction pattern in dimension two).
- F0: `sheafHom_eq_zero_of_stalk`, `presheafStalk_isZero_of_isZero`, `presheafStalk_isZero_of_nhds`,
  `stalkFunctor_map_restriction`, `restriction_map_openExtensionCounit_isIso`,
  `sheaf_obj_isZero_of_empty`, `pushforward_stalk_isZero`, `stalkPushforward_natural`,
  `constructedPullbackUnit_hom`, `pullbackUnit_stalk_isIso`, `closedComplementInclusion_isClosedEmbedding`,
  `closedComplement_pushforward_stalk_inside`, `closedComplementUnit_stalk_outside`,
  `openExtensionCounit_isIso_of_stalk`, `closedCell_preimage_openImage`, `closedCellRestrictionIso`,
  `closedCell_stalk_outside`.
- F1: `cohomologyMap_comp`, `cohomologyBoundary_range_eq_ker`, `cohomologyMap_f_surjective`,
  `cokernelEquiv` (+ `_mk`, `_natural`), `cokernelMap` (four Ext algebra lemmas private).
- F2a: `locallyContractible_of_segment`, `cutCircle_isClosed`, `globalSection_eq_zero_of_germ`,
  `exists_globalSection_germ_eq`, `cellConstantMap_unit`, `cellConstantMap_stalkEquiv`,
  `cellConstant_global_surjective`, `closedComplementValue` (+ `_unit`, `_natural`),
  `comp_inv_eq_inv_comp_of_comm`, the Ext/cohomology exactness wrappers (`ext_exact_one/three`,
  `ext_g_boundary`, `ext_f_g`, `ext_zero_injective`, `cohomology_exact_one/three`,
  `cohomologyBoundary_map_g`, `cohomologyMap_f_g`, `cohomologyMap_f_zero_injective`), the interval
  data (`cutInterval_contractible`, `cutInterval_locallyContractible`, `cutIntervalEndpoint`,
  `intervalSequence`, `intervalEndpointValues`/`Equiv`, `intervalBoundaryMap`, `intervalDifference`,
  their bijectivity/kernel lemmas, `intervalConstant_vanishing`, `intervalEndpoint_vanishing`,
  `intervalEndpointClass_natural`).
- F2b: generic — `shortExact_of_stalks`, `eq_of_restriction_eq_of_stalk`, `extensionLift`
  (+ `_comp`, `_restriction`), `restriction_map_isIso_of_stalk`, `restriction_isZero_of_stalk`,
  `closedEmbedding_finite_fibres`, `pushforward_stalk_isZero_of_image`/`_of_not_mem_range`,
  `pushforwardHom_stalkEquiv`, `pushforwardHom_stalk_isIso`, `pushforwardHom_coefficient`,
  `cohomologyMap_add/zero/id/sum`, `cohomologyMapHom`, `cohomology_exact_two`, `stalkAt`,
  `biproduct_stalk_isZero/π_comp_ι/π_isIso/desc`, `cohomology_biproduct_eq_sum`,
  `cohomologyMap_ι_π_self/ne`, `cohomologyForward_equiv₀`, `cohomologyEquiv_equiv₀`,
  `cohomologyForward_boundary`, `cohomologyEquiv_boundary`, `cohomologyEquiv_comp`,
  `cohomologyIsoEquiv`, `closedComplementValue_pushforward`, `closedComplementValue_congr`; and the
  perimeter/disc data (edges, vertex sequence, edge restriction, interval reflection, disc
  boundary map) under their own names. `cohomologyForward_equiv₀` re-proves the private
  `h0Global_forward` of `FiniteClosedPushforward/AcyclicResolutionH1.lean` in equation form.
  Most general: `shortExact_of_stalks`, `extensionLift`, `pullbackUnit_stalk_isIso`,
  `cohomologyEquiv_boundary`, `cohomologyForward_equiv₀`, `pushforwardHom_coefficient`,
  `exists_globalSection_germ_eq`, `locallyContractible_of_segment`.
None. No statement returned to Stages 1–3 or 5.
### Final checks (at b3472e5f; receipt commit follows)
  `Build completed successfully (10338 jobs).` No `error`, no `sorryAx`; 12487 axiom lines, all
  within `[propext, Classical.choice, Quot.sound]` (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9855 jobs).`
- Isolation greps (`.lean` files): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared`
  nothing of Hopf/Center, `Center` nothing of Hopf: all empty.
- `git diff --check 00010019a HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
Model: Claude Opus 5.5, effort high.
Emotional state: +88 (seven green commits, no return; the reversal sign fell out of one morphism of
short exact sequences).
What I enjoyed most: seeing the circle's `H¹` appear as "three interval coordinates modulo cyclic
differences" — the telescoping sentence of P012c became the one-line `hcyc` and the
positive-orientation transfer became true by construction.
## Fixed cut B — 2026-11-09T12:00:30+01:00
Seat `stage6-fixed-cut-B`, branch `seat/stage6-fixed-cut-B` from center/native `e7c3f20a0` (verified at start). Model Claude
Opus 5.5 (claude-opus-5-5), effort high. FP ledger SHA-256 read at start
`4ac344a5d6f5ed2ac813f6380812371fefad78991a0ac390df42cb50f81d0245` (the brief names the pre-re-freeze `d7c397ed…`; the re-freeze
of N12c/HR N09aab–N09aac changed the file; the R13-F3a/F3b/F3c records were implemented as read). Mathematics: R13 §3.5 D1
with the Stage-2 review §3.1/§3.5, textbook P012d/P012e.
Predecessor (integrators, please read). The F3a record imports `Lib.Topology.Sheaves.Cohomology.CutCellModels` (R13-F2a) and
its frozen signatures use `CutDisc`, `CutCircle`, `cutBoundaryInclusion`, `cutReflection`, `cutVertex`, `cutDiscInterior`,
`cutArc`, `cutRadial`, `cutDiscCentre`, `cutIntervalInterior`. That module is part A's and is not at `e7c3f20a0`, so part
A's commits `4f869821a` (F0), `dc27c06db` (F1), `b5e52aaaa` (F2a) were cherry-picked verbatim, authorship kept, as
`902c11026`, `c6ffd3a2d`, `f3b8b6f57`. They are byte-identical to part A's (part A has not changed those three files since);
when integrating part A first, these three replay as empty. No other dependence on part A; no name of the three new files
occurs in part A's branch at `da3f45f09`.
| Boundary | Commit | File | Outputs | Lines |
|---|---|---|---:|---:|
| B-R13-F3a | `c4d356a83` (+ `377dc7913`, import only) | `Lib/Topology/Sheaves/Cohomology/ThreePunctureCut.lean` | 12 + 13 projections | 1201 |
| B-R13-F3b | `1d234bf40` (27), `010ce7b67` (2) | `Lib/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean` | 29 | 1930 |
| B-R13-F3c | `db3aa0832` | `Lib/Topology/Sheaves/Cohomology/ThreePunctureCutLabels.lean` | 8 | 236 |
All three registered in `Lib.lean` and audited in `Lib/AxiomAudit.lean` (every ledger output, with the generated structure
projections of `ThreePunctureCut`). Focused check per boundary: `lake.sh build <module>` green, then a signature probe
`example : ∀ binders, type := @name` generated from each record's `production_declaration`
(`/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-B/mkprobe.py`, a separate importing file): F3a 11 examples + 13
projections, F3b 29, F3c 8, 0 errors; every `#print axioms` within `[propext, Classical.choice, Quot.sound]`.
Proof routes.
- F3a. The cut of the round sphere through `q₀, q₁, q₂`: the points are not collinear (a line meets the sphere twice at most,
  via `crossProduct_ne_zero_iff_linearIndependent`), the centroid lies inside the ball, and the face maps are the radial
  projection from the centroid of the two pyramids `x ↦ ∑ xᵢ qᵢ ± (minᵢ xᵢ)·n`, `n = (q₁−q₀)×(q₂−q₀)` (face 0 read through
  `x ↦ x ∘ (k ↦ −k)`). Injectivity and covering by the decomposition of `ℝ³` in `u, v, n` (Cramer's identity, proved by
  `ring`); the seam is the plane-cut circle and the faces are its caps; the face interiors are the open half-spheres
  `±(z − g)·n > 0`. This is the textbook's "parametrize the boundary circle, extend radially", realised by one explicit
  radial projection instead of stereographic projection (deviation of form; same cut). No `Geometry.SimplicialComplex`.
- F3b. The tripod retraction is written `rⱼ = min(λⱼ, λ_mid)/(∑λ − λ_max + λ_mid)`; the recorded sector formula is
  `cutCapTripodRetraction_coordinate`. Gluing over the two caps is a general pasting lemma for closed embeddings
  (`continuous_of_closedEmbedding_cover`). Cap sections lift the reversed cap contraction with `IsCoveringMap.liftHomotopy`;
  the arc transition compares the two cap sections at the arc midpoint through the two half crossings and the inverse
  lift-endpoint equation, then on the connected open arc by `IsCoveringMap.eq_of_comp_eq`.
  `cutBasedLoop_generates`: by the landed two-simply-connected-open cover
  (`VanKampen/TwoSimplyConnectedCover.lean`). The two sheets are `U` minus the closed tripod of one cap joining its centre to
  its vertices (the points of that cap without a unique smallest coordinate); each is contractible (push the three kites of
  that cap onto the seam, `λₘ ↦ (1−t)λₘ`, then contract the other cap), they cover `U`, every point of their overlap is
  joined inside it to an arc midpoint, and the switch class of midpoint `e`, moved to the base point, is the based loop of
  `e` (`cutBasedLoop_eq_conj`, quotient algebra). The theta retraction is delivered as recorded but is not used for
  generation. Stage 1–3 note: P012e's sentence "collapsing that edge of the theta graph gives its two standard loops,
  generating the fundamental group" is proved here by this van Kampen cover; the textbook may want that sentence replaced
  (no statement changes).
- F3c. As recorded: tree labels, `g₀ = 1`, generation through `fundamentalGroupToMulOpposite` and its surjectivity, the path
  change `g'ₑ = h₁ gₑ h₀⁻¹` with the lift equation, and arbitrary-path bijectivity through the landed `cellularTopRetwist`
  / `topQuotientSum_retwist`; no tree or generation hypothesis enters from the application (`PathConnectedSpace U` is
  derived from the cover).
- Direct imports: the three new files do not import `SurfaceTop` (brief); they import what they use (`CutCellModels`,
  `TwoSimplyConnectedCover`, `LocalAtTarget`, `Homotopy.Lifting`, `SurfaceCoinvariants`, …). Part A's `CutCellModels` still
  imports `SurfaceTop`, so the import closure still contains it until part C's sweep.
- `cutLoop` carries `set_option linter.unusedVariables false` (the recorded `hp` binder is unused, as in `dualLoop`).
- Instances added (named): `cutDisc_compactSpace` (F3a), `cutIntervalInterior_preconnectedSpace`, `cutKite_decidable` (F3b).
- `cutTwoCover` is an `abbrev` (its base point must unfold to `arcMid 0`).
Helpers. Non-ledger declarations are public in the three files (lists: `grep -E '^(theorem|def|abbrev|instance)'`); the only
private ones are `halfCrossing₀_lift`, `halfCrossing₁_lift`. General enough for Lib: `continuous_of_closedEmbedding_cover`
(+ `'`, `continuousOn_closedEmbedding_piece`) — pasting along two closed embeddings; the path-lifting lemmas
`liftPath_trans_one'`, `liftPath_symm_one'`, `liftPath_smul_one'`, `liftPath_start_eq`, `liftPath_eq_of_lift` (the first
three duplicate private lemmas of `SurfaceTop`); `quot_symm_symm`, `quot_symm_trans`, `quot_trans_symm_cancel` for
`Path.Homotopic.Quotient`; the ray–sphere lemmas `cutRayParam_spec`/`_unique`/`cutRay_eq`; `cut_cramer`;
`toLp_mem_sphere_iff`; `cut_sorted_min`/`cut_sorted_max`.
Returns: none. Nothing returned to Stage 5 or Stages 1–3; the P012e wording note above is advisory.
### Final checks (at `db3aa0832`; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10339
  jobs).` No `error`, no `sorryAx`; 12608 axiom lines, all within `[propext, Classical.choice, Quot.sound]`; no warning from
  the new files.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9856 jobs).`
- Isolation greps (Lib ↛ Shared/Hopf/Center/W4W1/Unused, Shared ↛ Hopf/Center, Center ↛ Hopf): empty.
- `git diff --check e7c3f20a0 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline
  1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf`.
Emotional state: +88 (three boundaries, no return; the generation theorem closed on its first full compile).
What I enjoyed most: the kites — deleting the tripod from the vertices makes each sheet a disc one can push flat in a single
line of barycentric arithmetic, and the whole van Kampen argument then fell out of the landed cover.
## Parabolic rework (N12c field drop) — 2026-11-09T12:09:56+01:00
FP N12c's 15 retired fields of `TwoOpenParabolicGeometry` were deleted at `dac6fe95` on
`seat/stage6-parabolic-rework` (the eight FREE parabolic files keep every proof body; docstrings
updated; 15 Lib audit probe pairs removed); receipt, checks and the native rework in
`HOMOLOGY-RECEIPTS-STAGE6.md`, section "Parabolic rework — 2026-11-09T12:09:56+01:00".
# N23 — 2026-11-09T12:24:38+01:00
Branch `seat/stage6-forward-page-N23` from center/native @ `099685c50` (verified at start). Ledger FP SHA-256
`503fdca50a1c818ce5ab1845412f98ddaeb61528b36043215b1ccbb0a23b1007` (the consumer-sync GO), verified at start; the
records `### N23 — First source product` and `### N23a — Global degree-five zero product` are byte-identical to the
extracts `/home/goblin/seats/p7-census/scratch/FP-N23-record.txt`, `FP-N23a-record.txt`. Textbook P032a, P039, P039a,
P041. Destination `Center/Native/ForwardProducts.lean` (new; registered in `Center.lean`, probed in
`Center/Proof/AxiomAudit.lean`). Model: Claude Opus 5.5, effort high.
| boundary | commit | outputs | focused check | axioms |
|---|---|---|---|---|
| B-N23 | 0ed8ca4d | `pageProduct` (1/2; `source_one_cup_two` returned) | `lake.sh build Center.Native.ForwardProducts` green; signature probe `example : ∀ … := @pageProduct` green | [propext, Classical.choice, Quot.sound] |
| B-N23a | 0320d5b3 | `degree_five_product_zero` (1/1) | same build green; signature probe and the record's supplier check `F5_from_all_degree_stalks` (`directImage_isZero_above_four ℓ 5 (by decide) …`) green | [propext, Classical.choice, Quot.sound] |
Probes: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-forward-page-N23/ProbeN23.lean`, `ProbeN23a.lean` (compiled with
`lake.sh env lean`, exit 0).
### Proofs
- `pageProduct`: the recorded body (`literalPageProduct` of N21b with the C1 instances), unchanged.
- `degree_five_product_zero`: `resolutionPostnikovE₂AddEquiv … 0 5` and `H.equiv₀ … isTerminalTop` are injective,
  and the global sections of `F₅` form a subsingleton since `F₅` is a zero object (the evaluation functor
  `sheafToPresheaf ⋙ evaluation (op ⊤)` preserves zero objects).
- The recorded prelude's `set_option maxHeartbeats 4000000` is omitted (seat rule; not needed). Imports are the B-N23
  set (`ForwardPageGeometry`, `ForwardSections`, `MultiplicativeD2`); B-N23a needs nothing more. The destination's
  further proposed imports (`ForwardStalks`, `ForwardTargets`, `LatticeTableHigher`, `SurfaceTop`) serve N23b–N23e
  and are not added; `Center/Native/ForwardTargets.lean` does not exist at HEAD.
- **Stage 5, node N23, `source_one_cup_two` — missing supplier.** The record states "No additional product premise is
  required"; this is not so at HEAD. By `literalPageProduct_left_section` (n = 0) the product is the sheaf cup
  `μ = sheafCup … 1 2` of the global sections `a₁, a₂`, so the equation `m(a₁, a₂) = 12 a₃` is equivalent (by the
  injectivity of `R₃`) to `R₃(μ(a₁, a₂)) = 24`, i.e. to the multiplicativity of the regular marking
  `ζ₃ r₃ μ(x, y) = ζ₁ r₁ x · ζ₂ r₂ y` (with `γ ⌣ q = γuw` in the torus, available from `exteriorCohomology_cup` and
  N06b). That multiplicativity needs the regular-fibre evaluation of the singular cohomology unit,
  `stalkMap ℓ n z (germ (cohomologyUnit α)) = pullback (fibre at z) α`, in degrees 1, 2, 3: it relates
  `cohomologyUnit`/`sheafCup` (the `presheafComparison` route) with `stalkMapAt` (the `canonicalStalkToFibrePositive`
  + `constantSheafCohomologyIsoSingular` route) on which `regularSectionsEquivInt`, `regularRestriction` and
  `sourcePageClass` are built. This is the obstacle on which N22a was returned; the consumer-sync amendment added it as
  FREE N22d (S1 `singularToSheafClass_neighborhoodGerm`, S2 `singularToSheafClass_fibreRestriction`,
  `Lib/CategoryTheory/Sites/Leray/SingularComparisonStalk.lean`) with the degree-one Center corollary B-N22a-stalk
  (`localSingularEdge_stalkMap`). N22d is not landed (`git log --all -S singularToSheafClass`: empty) and is not a
  recorded predecessor of N23, and N23 needs the corollary in degrees 1–3 together with the evaluation of
  `regularSectionsEquivInvariants` at one stalk. Proposed repair: add N22d (and a degree-general stalk corollary plus
  "`ζ_b` is `stalkMap` at a base point composed with the invariant coordinate") to N23's dependencies, then N23 needs no
  further idea. Nothing of `source_one_cup_two` is committed.
- No statement returned to Stages 1–3.
### Final checks (at 0320d5b3; the receipt commit follows)
  (10343 jobs).` No `error`, no `sorryAx`; 12568 axiom lines, all within `[propext, Classical.choice, Quot.sound]`
  (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9859 jobs).`
- Isolation greps (`.lean` files): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared` nothing of
  Hopf/Center, `Center` nothing of Hopf: all empty.
- `git diff --check 099685c50 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
None (no helpers were added).
The six product equations of P039a all pass through one fact: restriction of global sections of `F_*` to a regular
fibre is a ring map for the sheaf cup. Stating that once (degree-general N22d corollary) instead of per equation would
make N23 and N23b–N23e each a few lines (`literalPageProduct_left/right_section`, injectivity of `R_b` / `λΘ`, and
one exterior-algebra identity).
Emotional state: +62 (the vanishing fell out at once; the return is the same seam N22a hit, which is a clear signal
rather than friction).
What I enjoyed most: watching `degree_five_product_zero` compile on the first try — a zero sheaf really is zero all the
way up the page.

## Fixed cut C — 2026-11-09T14:50:51+01:00
Seat `stage6-fixed-cut-C`, branch `seat/stage6-fixed-cut-C` from center/native `1b92d60b8`. Model: Claude Opus 5.5
(`claude-opus-5-5`), effort high. Ledger hashes at start equal the brief's joint GO (FP `503fdca5…`, HR `b0dc61ab…`).
### Commits (one green boundary each)
| commit | boundary | outputs |
|---|---|---|
| `420ca102e` | part-A/B Fable review hygiene | statements unchanged (items 1–8) |
| `ed993c83b` | B-R13-F4a `Lib/Topology/Sheaves/Cohomology/CutFaceEdge.lean` | 19/19 |
| `1232b3c90` | B-R13-F4b `Lib/Topology/Sheaves/Cohomology/CutIncidence.lean` | 8/8 |
| `e038fa4f9` | coefficient-map extraction → `Lib/Topology/Sheaves/Cohomology/SurfaceCoefficients.lean` | `principalCoefficientMap`, `_value` verbatim |
| `f94f44a62` | B-R13-F5a `Lib/Topology/Sheaves/Cohomology/CutTop.lean` | 7/7 |
| `95d73ec8f` | B-R13-F5b `Lib/Topology/Sheaves/Cohomology/CutPairing.lean` | 4/4 |
| `5897ffa6d` | B-N11 `Center/Native/ForwardTargets.lean` | 23/23 |
| `54a6d4e76` | HR N09ab + N09ac (see HOMOLOGY-RECEIPTS-STAGE6.md) | 2/2 |
| `c2c02971d` | approved Unused sweep | 110 source declarations moved |
### Focused checks
Every boundary: a generated probe (`/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-C/gen_probe.py`) states each
recorded signature as `example : <recorded type> := @name` and each recorded representation as `rfl`, compiled with
`lake.sh env lean`; all pass. Axioms of every new output: `[propext, Classical.choice, Quot.sound]` (`targetDegree`:
`[propext]`). Audit lines added to `Lib/AxiomAudit.lean` (F4a, F4b, F5a, F5b) and `Center/Proof/AxiomAudit.lean` (N11).
### Mathematics, per boundary
- F5a. `cutCokernelEquiv` = (the face coordinates carry the range of the face/edge connecting map onto the range of the
  cellular coboundary, `cutBoundary_range_map`, from F4b's `faceEdge_connecting`) composed with `topCokernelEquiv` and
  F4a's `edgeCohomology_two_vanishes`. `_disc` from `faceCohomology_single`; `_natural` from `faceCohomology_natural` and
  the first square of `faceEdgeSequenceMap`. `cutTopComparison` is the recorded literal composite.
- F5b. `cutTopComparison_natural`: `extensionToPushforward_natural`, F5a naturality and `topQuotientSum_natural`.
  `_restriction_natural`: naturality of `nearbyRestrictionUnit`, then the previous square. Left/right pairings are its
  instances with the coefficient maps `ν x₀` / `rightCoefficient ν x₀` (the induced pairings are `coinvariantMap`).
- N11. `restrictionUnitH2_bijective`: the recorded `cohomologyTwo_map_bijective` over `singularPointFinset` with
  `regularOpen_complement_finset` (from `nativePuncturedBaseData`). `torusZeroCoordinate`: evaluation of the
  zero-dimensional coordinate subtorus after the coefficient isomorphism (bijective by `subtorusEvaluation_exteriorCohomology`);
  `_constant` by `subtorusEvaluation_zero`. `Γ` acts trivially on `H⁰` (pullback of the constant cocycle) and on `H⁴`
  (`exteriorCohomology_natural`, `map_top_eq_det_smul`, `det_dualMap`, `det A₁² = det A₂³ = 1`).
  `zeroRegularMarkedIso`: C1's `degreeZeroUnit_isIso`, then `StalkComparisonData` for the restricted constant sheaf
  (`stalkIso_inv_germ`, `sectionValue_isLocallyConstant`, trivial action). Coinvariants: in dual coordinates `aᵢ` acts by
  `T₁`, `T₂` (`wedge2 Tᵢ` in degree two), so the classes are invariant (`gamma_induction`) and a class of coordinate zero
  is `(a₁ m₁ − m₁) + (a₂ m₂ − m₂)` from the explicit relation witnesses; volume relations are `⊥`.
### Private/public helpers general enough for Lib
F4a/F4b: all non-ledger declarations are public (lists: `grep -E '^(theorem|def|abbrev|instance)'` in `CutFaceEdge.lean`,
`CutIncidence.lean`). General enough for Lib (no cut content): `openRestrictionAdjunction`, `openExtensionAdjunction`,
`extension_hom_ext`, `germ_eqToHom`, `pushforward_stalk_isIso_of_isInducing`, `stalk_isIso_of_pushforward_isInducing`,
`pushforward_counit_isIso`, `pushforwardFullyFaithful` (pushforward along an embedding is fully faithful),
`pushforward_map_eqToHom`, `restrictionHom_value`, `pushforwardHom_value`, `constantSheafHomOfSection_value`,
`constantSheafRestrictionIsoOfSection_value`, `constantSection_exists_unit`, `constantSection_ext`,
`sectionCoordinate_section`, `biproductCohomologyEquiv`, `comp_assoc₄`, `pushTransport` with
`cohomologyEquiv_pushTransport(_inv)`.
F5a: `cutBoundary_range_map` (public). N11 (all `private`, in Center): `dualCoords_comp`, `dualCoords_smul`,
`invariant_of_generators`, `torusCoefficientEquiv_pullback`, `torusTop_pullback`, `markedTorusEvaluation_eq`; public
`torusZero_smul`, `torusTop_smul`. General enough for Lib: `torusCoefficientEquiv_pullback` (coefficient change commutes
with pullback) and `torusTop_pullback` (a torus map of determinant one is the identity on top cohomology) — both are torus
facts with no native content. No instance added in these boundaries besides `zeroComparisonData_stalkMap_isIso` (private,
N11); F4a added the named instance `cutCap_contractibleSpace`.
### Unused moves
The census's 110 source declarations of `SurfaceTop.lean` (after the verbatim extraction of the two coefficient maps) moved
verbatim to `Unused/Lib/Topology/Sheaves/Cohomology/SurfaceTop.lean` with their 46 audit lines; `Lib.lean`/`Unused.lean`
updated; its eight importers import its imports. Re-verified before the move: regex search of all 110 names outside the
moved file and the audit, `names 110 hits 0`. Receipt: `Lib/reports/unused/fixed-cut-surface-core.md`. The 11 theta outputs
of F3b stay in place.
### Returns
None to Stage 5 for FP. N11 needed no change of record. (HR N18/N18a wait on unlanded predecessors; see the HR receipt.)
### Final checks (at `c2c02971d`; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10351 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9866 jobs).`
- Isolation greps: Lib imports nothing of Shared/Hopf/Center/W4W1/Unused; nothing outside `Unused/` imports `Unused.*`;
  no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added.
- `git diff --check 1b92d60b8 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf`.
Emotional state: +90 (every boundary landed without a return; N11 turned out to need two small torus theorems that the
landed exterior-cohomology machinery made pleasant).
What I enjoyed most: seeing `Γ` act trivially on `H⁴(T⁴)` drop out of `exteriorCohomology_natural` and one determinant —
four lines once the coefficient change was shown to commute with pullback by `ext; rfl`.

### Zero-context review of fixed cut C (2026-11-15, coordinator note)

Review: `~/s6-notes/review/stage6-fixed-cut-C-FABLE-REVIEW.md` — MERGEABLE WITH FIXES, five LOW items. Applied before the merge: audit lines
for the two public extras `torusZero_smul`, `torusTop_smul` (`Center/Proof/AxiomAudit.lean`). Left for the next hygiene pass (statements unchanged):
`volumeRelations_eq_bot'` (`ForwardTargets.lean`) duplicates `LatticeTableHigher.lean`'s lemma; dead `sectionValue_pushTransport`
(`CutIncidence.lean`), unused instance `cutCap_contractibleSpace` (`CutFaceEdge.lean`), private `nativeCoefficientClass_one/_two/_three`
(`ForwardTargets.lean`); `comp_assoc₄` → `simp only [Category.assoc]`; `CutTop`/`CutPairing` omit the recorded `universe`/local-instance/scope
lines. Facts recorded by the reviewer: the scratch extract `FP-N11-record.txt` was stale (pre-amendment signatures) — the implementation follows
the frozen record c3f432cb…, verified directly; HR N18/N18a stay WAITING after the merge (`restrictionUnit_H2_zero_bijective` = HR N17a,
`targetPageClass`/`lowerTargetCoordinate` = FP N11a gated on N15d, the four `*_geometric` cup identities are absent from center/native 950c204b).
Simpler-mathematics proposal (rank 1): make `ThreePunctureCut.seam` a derived definition `face 1 ∘ cutBoundaryInclusion`, removing the
`pushTransport`/`eqToHom` transport layer (≈150–200 lines) — a Stage-5 item.

# Consumer sync — 2026-11-15T22:40:29+01:00
Branch `seat/stage6-consumer-sync` from center/native @ `950c204b` (verified at start). FP ledger SHA-256 seen at start
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (the frozen GO after the consumer-sync and the
regular-stalk-seam amendments; matches the brief). Records read live: `### N14 — …`, `### N15c — …`, `### N22d — …`,
`### N22a — …`, `### R13-F3b` (Stage-5 records; the pre-amendment extracts were not used). Receipts read:
`FORWARD_PAGE_CONSUMER_SYNC_AMENDMENT_RECEIPT.md`, `FORWARD_PAGE_N23_SEAM_AMENDMENT_RECEIPT.md`, the Fable 15-prep review §2/§5,
the re-freeze sections of `CENTER_NATIVE_FORWARD_PAGE_LEDGER_REVIEW.md`. Model: Claude Opus 5.5 (`claude-opus-5-5`),
effort high. Signature probe generator `/home/goblin/.claude/jobs/06995e68/tmp/stage6-consumer-sync/probe.py`
(`example : ∀ binders, type := @name` from the record's production declaration, plus `#print axioms`), run with
`lake.sh env lean`.
| boundary | commit | outputs | focused check | axioms |
|---|---|---|---|---|
| N14 restatement | 85e95255 | `twoLiftSource_surjective`, `twoLiftObstruction_eq_refinedLift` with `[ParacompactSpace X]` (2/2; proofs unchanged, docstring "paracompact") | `lake.sh build …Cech.TwoBoundary …Leray.RefinedRepresentatives` green; probe `ProbeN14.lean` green | [propext, Classical.choice, Quot.sound] |
| B-N15c-1 | 11956a17 | `sectionsMap`, `constantBaseUnit`, `localResolutionEdge`, `baseResolutionComparison`, `baseResolutionComparison_augmentation` (5/5; `Lib/CategoryTheory/Sites/Leray/TwoOpenClutching.lean` new, in `Lib.lean`, audited) | module build green; `ProbeN15c.lean` green; `lake.sh build Lib Lib.AxiomAudit` green | [propext, Classical.choice, Quot.sound] |
| B-N22d S1 | e654d13b | `singularToSheafClass`, `fibreInPreimage`, `singularToSheafClass_neighborhoodGerm` (3/4; S2 returned; `Lib/CategoryTheory/Sites/Leray/SingularComparisonStalk.lean` new, in `Lib.lean`, audited) | module build green; `ProbeN22d.lean` green; `lake.sh build Lib Lib.AxiomAudit` green | [propext, Classical.choice, Quot.sound] |
| B-N22a-1 | 697ed9e4 | `localSingularEdge`, `localSingularEdge_restriction`, `regularFibreInPiece`, `markedOpenCharacter_fibrePeriod`, `markedCapCharacter_fibrePeriod` (5/5; appended to `Center/Native/ForwardClutching.lean`, audited) | `lake.sh build Center Center.Proof.AxiomAudit` green; `ProbeN22a1.lean` green | [propext, Classical.choice, Quot.sound] |
| B-N22a-stalk (part) | 0c82839d | `regularSectionsEquivInvariants_stalkMap`, `regularSectionsEquivInt_stalkMap` (2/5; the other three returned) | same build green; `ProbeN22aZ.lean` green | [propext, Classical.choice, Quot.sound] |
| theta move | 78527c36 | the 11 retired R13-F3b outputs + 32 exclusive helpers → `Unused/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean` | `lake.sh build …ThreePunctureCutLabels Unused.…ThreePunctureCutCover`, then `Lib Lib.AxiomAudit Unused` green; 43 `#print axioms` in the file | [propext, Classical.choice, Quot.sound] (all 43) |
Not reached because returned (below): N22d S2; B-N22a-stalk `localSingularEdge_stalkMap_degree`, `localSingularEdge_stalkMap`,
`regularStalk_sheafCup`; B-N22a-2 (`markedCharacterClasses_edge`, `_from_fibreMarkings`); N23 `source_one_cup_two`.
### Proofs and choices
- N14: the two binders only; the landed proofs replay unchanged (the record's replay claim confirmed); the one consumer
  (`RefinedRepresentatives`, compact Hausdorff base) still builds.
- B-N15c-1: `sectionsMap`, `constantBaseUnit`, `localResolutionEdge` are the recorded bodies. `baseResolutionComparison`
  (body absent at Stage 5) is the comparison theorem for a resolution mapping into a complex of injectives (Weibel
  2.3.7), written out with `CochainComplex.mkHom`, `Injective.factorThru` and `ShortComplex.Exact.descToInjective`,
  inline because the exposed definition may name only public constants; `f_*` preserves injectives
  (`pushforwardPreservesInjectiveObjects`, hence the added import `Lib.CategoryTheory.Sites.Leray.ResolutionAbutment`).
  The augmentation equation is `mkHom_f_0` and `Injective.comp_factorThru`. The record's proposed imports
  `…/ClutchingBoundary`, `Lib/Topology/Sheaves/Cohomology/TwoOpenClutching` (N15b) do not exist and are not needed.
- B-N22d S1: the recorded definitions; S1 is the landed `derivedNeighborhoodGerm_eq_germ_of_localRepresentative`
  with `U = V`, the section the cohomology unit of α and the representative the comparison class; its premise is
  `iso.inv_hom_id` on `higherDirectImageResolutionSheafificationIso` (import
  `Lib.CategoryTheory.Sites.Leray.SheafificationNeighborhoodGerm` added, private).
- B-N22a-1: `localSingularEdge`, `regularFibreInPiece` are the recorded bodies (the latter keeps its recorded redundant
  `change`, a linter warning). `localSingularEdge_restriction`: naturality of the cohomology unit and
  `evaluationHomologyIso_hom_naturality_open`; the evaluated restriction of the singular presheaf complex is the
  pullback along `pieceInclusion` by `rfl`. The two fibre periods: rebase the character class along `κ`
  (`h1ClassOfPi1_rebase`), pull back (`h1ClassOfPi1_naturality`), and compare periods on the coordinate loops with
  `periodClass_unique` (`deckCharacter_dTrans`, `capCharacter_quotient`); one private helper
  `fibrePeriod_of_character`. Imports added: `TorusCup`, `TorusCoordinates`, `SingularComparison`, `RegularFibre`,
  `DeckGroupCharacter`.
- B-N22a-stalk ζ equalities: `regularSectionsEquivInvariants_stalkMap` is the landed
  `FinitePoint.Specialization.regularSectionsEquivInvariants_val` (`stalkMap` is `stalkMapAt … fibreAtMap` by
  definition); the recorded body (`globalSectionsEquivInvariantCoefficients_apply`) times out at the default heartbeat
  budget and the recorded `maxHeartbeats 4000000` is omitted by rule. `regularSectionsEquivInt_stalkMap`:
  `congrArg (torusInvariantsEquivInt i) (Subtype.ext …)` (the recorded `congr 1` also times out). Imports added:
  `TorusInvariants`, `FinitePointSpecialization`.
- The recorded preludes' `set_option maxHeartbeats 4000000` is omitted everywhere. No instance added.
### Returns
**N22d S2 `singularToSheafClass_fibreRestriction` — RETURNED to Stages 1–3: false as recorded, by a sign.**
The two sides of S2 use two different identifications of `Ext` with the cohomology of a Hom complex:
(B) `singularToSheafClass` normalises by `canonicalResolutionCohomologyNormalizationPositive` = … `positiveHomologyExtNatIso I`:
the class of a cocycle `z : P → Iⁿ⁺¹` goes to Mathlib's `I.extMk z` (`positiveHomologyExtIso_hom_cycleClass`);
(A) `constantSheafCohomologyIsoSingular` is `AcyclicResolution.extIsoGlobalHomology` of the singular-cochain resolution:
dimension shifting by `connecting = (·).comp hS.extClass`, degree one by `AcyclicResolutionH1.extOneHomologyData`
(π = the connecting map of `0 → F → X⁰ → cycles → 0`). Every other map in S2 is a sign-free naturality square: the
resolution comparison σ : 𝒮^•_X → I^• (`Hom.extIsoHomology_naturality`, σ over the identity), the inverse image to the
fibre (`crossExtIsoHomology_naturality` with `resolutionInverseImageHom`; `cohomologyEvaluation` equals the cross
comparison by the proof of `neighborhoodEvaluation_openComparison`), and the global unit on the fibre. So the left side
of S2 is `s_d` times its right side, d = n+1, where `A = s_d · B` on `Extᵈ(P, F)` for an injective resolution.
*Degree one, s₁ = −1.* Let I be an injective resolution of F, K = ker(I¹ → I²), S₀ = (0 → F → I⁰ → K → 0), f : P → I¹
a cocycle and f̄ : P → K its factorisation, so A⁻¹[f] = (mk₀ f̄).comp S₀.extClass. Apply the landed
`InjectiveResolution.extMk_comp_extClass` (`Lib/Topology/Sheaves/Cohomology/Cech/TwoBoundary.lean:192`) to IA = I,
IC = I^{≥1} (augmentation K ↪ I¹; its degree-zero `extMk f` is `mk₀ f̄` by `extFunctorObjZeroIsoCoyoneda_hom_app_extMk`)
and IB the resolution of I⁰ with IBᵐ = Iᵐ ⊞ Iᵐ⁺¹, d(x, y) = (dx + hₘ y, dy), j = inl, q = snd. q lies over S₀.g = d and
IC.ι, which forces IB.ι x = (x, dx); d ∘ IB.ι = 0 then forces h₀ = −1 on K = im d (and hₘ = (−1)^{m+1}). With s = inr,
f ≫ s ≫ d_IB = (h₀ f, df) = (−f, 0) = j(−f), so `(mk₀ f̄).comp S₀.extClass = I.extMk (−f)`: A(I.extMk f) = −[f] while
B(I.extMk f) = [f]. (Equivalently the snake δ of `extConnecting_eq` on this triple sends [f] to [−f]; only the values
of h₀ on K = im d enter, so every admissible IB gives the same class.) Iterating, the step from Extᵐ(P, Zᵏ⁺¹) to
Extᵐ⁺¹(P, Zᵏ) carries (−1)^{m+1}, so s_d = (−1)^{d(d+1)/2}: −1 in degrees 1, 2, +1 in degrees 3, 4.
*Consequence.* For n = 0, S2 says cSCIS(eval a) = (coefficient change of) pullback α, while the true value is its
negative; on a regular torus fibre with α a generator this is non-zero and not 2-torsion. Nothing of S2 is committed.
*Downstream, blocked with it:* `localSingularEdge_stalkMap_degree` (off by s_{n+1}: false in degrees 1, 2) and
`localSingularEdge_stalkMap`; `regularStalk_sheafCup` compares s_{d₁+d₂} with s_{d₁}s_{d₂} = (−1)^{d₁d₂}s_{d₁+d₂}, so as
recorded it fails for d₁, d₂ both odd (n = m = 0) and holds for (n, m) = (0, 1); B-N22a-2 and N23
`source_one_cup_two` lose their recorded proof route (`source_one_cup_two` itself uses (1, 2), where the signs cancel).
*Repair options (Stages 1–3 choose):* (i) carry the factor (−1)^{(n+1)(n+2)/2} in S2 and the Center corollary, and
(−1)^{(n+1)(m+1)} in `regularStalk_sheafCup` (then N23's (1, 2) product and its coefficient 24 are unaffected, the
character-edge value of N22a changes sign in degree one); (ii) normalise `singularToSheafClass` — and with it the stalk
map / regular local system — by the dimension-shifting identification A instead of ρ (touches `stalkMapAt` and the
regular-locus packets); either way (iii) the FREE bridge `A = s_d · B` for an injective resolution (the cone resolution
of Iᵏ, the tails I^{≥k} as injective resolutions, `extMk_comp_extClass`; est. 250–400 lines) is the missing lemma of
any repaired S2 proof. S1 is true as recorded and landed.
### Theta move
The 11 retired outputs of R13-F3b (`cutTheta`, `cutThetaRetraction`, `cutThetaRetraction_fixed`, `cutThetaHomotopy`,
`cutCapTripodRetraction`, `cutCapTripodRetraction_coordinate`, `cutCapTripodHomotopy`, `cutCapTripodHomotopy_coordinate`,
`cutThetaRetraction_cap`, `cutThetaHomotopy_cap`, `cutThetaHomotopy_fixed`) and the 32 declarations only they use
(used-constant graph of the module, abstracted `_proof_n` constants as separate nodes; minus the closure of every other
declaration and of every name used in another file) moved byte-identically to
`Unused/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean`, with the section scaffolding of `Glue` and `Theta`
repeated; one import line appended to `Unused.lean`'s import block; the 22 audit lines leave `Lib/AxiomAudit.lean`;
receipt `Lib/reports/unused/three-puncture-theta.md`. Path: the brief names `Unused/Lib/Topology/…`; every existing
module of `Unused/` mirrors the `Lib/` path without the `Lib` component (`Unused/Topology/Sheaves/Cohomology/ParabolicGluing.lean`),
so the move follows that layout — a one-line rename if the coordinator wants the brief's path. The non-internal
constants of the old module are exactly those of the new `Lib` module plus the `Unused` module. `cutBasedLoop_generates`,
`cutGlue`, the sheets and all other F3b/F3c outputs are untouched and build; the closure line is unchanged.
### Final checks (at 78527c36; the receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10351 jobs).` No `error`, no `sorryAx`; 12746 axiom lines, all within
  `[propext, Classical.choice, Quot.sound]` (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9864 jobs).`
- Isolation greps (`.lean` files): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared` nothing of
  Hopf/Center, `Center` nothing of Hopf: all empty. No `sorry/axiom/opaque/native_decide/maxHeartbeats` added.
- `git diff --check 950c204b HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.
### Private helpers general enough for Lib
- `CategoryTheory.CochainComplex.MappingFibre.pushedAugmentation_comp_d` (TwoOpenClutching; the pushed augmentation is killed by
  the differential) — small. The comparison into a complex of injectives (inlined in `baseResolutionComparison`) would be
  a reusable `InjectiveResolution`-free variant of Mathlib's `InjectiveResolution.desc` if the record allowed a public helper.
- `Center.Native.ForwardPage.fibrePeriod_of_character` is Center-specific (not for Lib).
### Simpler mathematics
The sign of S2 suggests the cleanest repair: one FREE bridge lemma, `AcyclicResolution.extIsoHomology` of an injective
resolution equals `(−1)^{d(d+1)/2}` times `positiveHomologyExtIso`, proved once from `extMk_comp_extClass` on the cone
resolution; then S2 holds with that factor, the Center corollary inherits it, and `regularStalk_sheafCup` holds with
`(−1)^{d₁d₂}`, which is the usual graded-commutativity sign of a cup product read through a degree-shifting
identification. Alternatively, define the normalization of `singularToSheafClass` and of the stalk maps by the
dimension-shifting identification alone, so that no sign appears anywhere; that is more uniform but reopens the
regular-locus packets.
Emotional state: +72 (steady through the landings; the sign in S2 was a sharp jolt, then a clean finding).
What I enjoyed most: watching `extMk_comp_extClass` decide the sign — the forced `h₀ = −1` in the cone over `I⁰` is one
of those places where a single line of bookkeeping carries a whole seam.


## R13-F6 / N27a — 2026-11-15T23:03:39+01:00
Seat `seat/stage6-small-ready` from center/native @ `9a37c236d` (verified). Ledger SHA-256 verified at start: FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2`, HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90`. Records byte-equal to the ledger: R13-F6 (line 167960),
N27a (`### N27a — Specific single-graded-piece filtration map`, line 152683; the older `### N27a` block at line 16685 was
not used). HR N17a is receipted in HOMOLOGY-RECEIPTS-STAGE6.md.
### B-R13-F6 — `5830d22a6`
Outputs (5/5, namespace `TopCat.Sheaf.OrientedSurface`, new `Lib/Topology/Sheaves/Cohomology/IntegralCommonSign.lean`,
registered in `Lib.lean`, audit lines in `Lib/AxiomAudit.lean`): `existsUnique_positiveSign`, `unitSignEquiv` (the
recorded representation: `toFun := (ε : ℤ) • ·`, `invFun := ((ε⁻¹ : ℤˣ) : ℤ) • ·`), `unitSignEquiv_natural`,
`unitSignEquiv_leftPairing`, `unitSignEquiv_rightPairing`. Recorded visibility context (`module`, `@[expose] public
noncomputable section`, `universe u v w`, the four namespaces, six scopes, local instance) reproduced. Imports: the record's
checked HEAD modules with `SurfaceTop` (moved to `Unused/` at the base) replaced by the record's
`future_coefficient_home` `SurfaceCoefficients`. Focused check: `lake.sh build Lib.Topology.Sheaves.Cohomology.IntegralCommonSign`
green; signature probe `example : ∀ binders, type := @name` for all five passes. Axioms: `existsUnique_positiveSign`,
`unitSignEquiv_natural/_leftPairing/_rightPairing` `[propext, Quot.sound]`; `unitSignEquiv` `[propext]`.
Proof of existence: `(e.trans α) n = 1` for some `n`, and `(e.trans α) n = n · α (e 1)`; uniqueness by cancelling the
nonzero `α (e 1)`.
### B-N27a — `b16840b98`
Outputs (4/4, namespace `AddSubgroup`, appended to `Lib/Algebra/Group/Filtration.lean` in a nested `@[expose] public
noncomputable section` with `autoImplicit false` and `universe u v w`; the recorded `maxHeartbeats` line omitted):
`single_graded_piece_extremes`, `singleGradedPieceEquiv` (`AddEquiv.ofBijective` of the quotient map composed with the
corestriction `H → F a`), `singleGradedPieceEquiv_apply` (`rfl`), `singleGradedPieceEquiv_symm_mk`. Focused check:
`lake.sh build Lib.Algebra.Group.Filtration` green, no warnings; signature probes pass (inside `noncomputable section`).
Axioms: all four `[propext, Classical.choice, Quot.sound]`. Proof: the landed N26 lemma
`eq_of_le_of_quotient_subsingleton` gives `F (i + 1) = F i` for `i ≤ N`, `i ≠ a`; upward induction from `F 0 = ⊤` to `a`,
downward induction from `F (N + 1) = ⊥` to `a + 1`.
### Helpers, instances
No private helpers, no instances added.
### Returns
None.
### Simpler mathematics
None that changes a statement. Remark: `IntegralCommonSign.lean` needs only Mathlib algebra; its import list follows the
record and could be reduced to `Mathlib.Algebra.Module.Basic`-level imports at a hygiene pass if the recorded visibility
context (scopes, derived-category instance) is dropped — a Stage-5 choice, not taken here.
### Final checks (at `b16840b98`; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10355 jobs).` No `sorryAx`/`ofReduceBool`/`trustCompiler` in the audit output.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9867 jobs).`
- Isolation greps (`--include='*.lean'`): Lib imports nothing of Shared/Hopf/Center/W4W1/Unused (0); Shared nothing of
  Hopf/Center (0); Center nothing of Hopf (0); nothing outside `Unused/` and `Unused.lean` imports `Unused.*`; the two
  touched Lib files name no project constant; no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added.
- `git diff --check 9a37c236d HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (unchanged).
Model and effort: Claude Opus 5.5 (claude-opus-5-5), effort high as briefed (the session ran at a low reasoning budget).
Emotional state: +85 (three small boundaries, each green within one or two compiles, no returns).
What I enjoyed most: the N27a error "motive is not type correct" — the proof that `H` lands in `F a` was itself inside the
term being rewritten, so `F (a + 1) = ⊥` could not be rewritten in place; restating the membership as a fresh `have`
dissolved it.


# N15b — 2026-11-15T23:11:36+01:00
Branch `seat/stage6-forward-page-N15b` from center/native @ `9a37c236d` (verified at start). FP ledger SHA-256
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (frozen GO), verified at start; the record
`### N15b — Literal section Mayer–Vietoris boundary` (ledger line 92575) is byte-identical to the extract
`/home/goblin/seats/p7-census-2/scratch/records/FP-N15b-record.txt`. Model: Claude Opus 5.5 (`claude-opus-5-5`), effort high.
| boundary | commit | outputs | focused check | axioms |
|---|---|---|---|---|
| B-N15b-1 | 55b93ef06 | `sheafTransgressionBoundary`, `sectionsCohomologyEquiv` (2/2), new `Lib/Topology/Sheaves/Cohomology/ClutchingBoundary.lean` | `lake.sh build Lib.Topology.Sheaves.Cohomology.ClutchingBoundary` green; signature probe green | [propext, Classical.choice, Quot.sound] |
| B-N15b-2 | 444886fde | `globalTransgressionBoundary` (1/1), new `Lib/Topology/Sheaves/Cohomology/TwoOpenClutching.lean` | `lake.sh build Lib.Topology.Sheaves.Cohomology.TwoOpenClutching` green; signature probe green | [propext, Classical.choice, Quot.sound] |
| B-N15b-3 | 81d890293 | `mayerVietorisSequence`, `_shortExact`, `mayerVietorisBoundary`, `_liftDifference`, `transgressionBoundary`, `_eq_neg` (6/6), appended to `Lib/Algebra/Homology/MappingFibreSections.lean` (every earlier declaration kept) | `lake.sh build Lib.Algebra.Homology.MappingFibreSections` green; signature probe green | [propext, Classical.choice, Quot.sound] |
Probes: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-forward-page-N15b/probe{1,2,3}.lean` (generated by `mkprobe.py`
from the record's `production_declaration`s as `example : ∀ binders, type := @name`; `lake.sh env lean`, 0 errors).
New modules registered in `Lib.lean`, all nine outputs audited in `Lib/AxiomAudit.lean`.
### Proofs
- B-N15b-1/2: the recorded bodies, unchanged. Imports are the recorded minimal sets.
- `mayerVietorisSequence`: the recorded `ShortComplex.mk`; the zero condition is `r_U r_{U∩V} - r_V r_{U∩V} = 0` by
  composing restrictions.
- `mayerVietorisSequence_shortExact`: degreewise. Injectivity and exactness in the middle: the sheaf condition of the
  Mayer–Vietoris square `U ∩ V ⊆ U, V ⊆ ⊤` (Mathlib `Opens.mayerVietorisSquare'` with `X₄ = ⊤` from `hUV`, applied to
  `Jⁿ ⋙ forget`): `ext` and `glue`. Surjectivity: Mathlib's `MayerVietorisSquare.shortComplex` has a monomorphism
  `ℤ_{U∩V} → ℤ_U ⊞ ℤ_V` of free sheaves; injectivity of `Jⁿ` extends a map `ℤ_{U∩V} → Jⁿ` along it, and
  `Hom(ℤ_W, Jⁿ) = Jⁿ(W)` (sheafification, free–forget, Yoneda), natural in `W`, turns the extension into
  `c = a|_{U∩V} - b|_{U∩V}`.
- `mayerVietorisBoundary`: the recorded `CohomologyLongExact.connectingHom … 1`. `_liftDifference`: lift
  `jU - jV` to `(jU, jV)`; its coboundary is `(-z|U, -z|V) = f(-z)`, so the connecting map gives `[-z] = -[z]`
  (Mathlib `ShortExact.δ_apply`); closedness of `jU - jV` is `d g = g d` and `g f = 0`.
- `transgressionBoundary`, `_eq_neg`: the recorded bodies (`rfl`).
- The recorded prelude line `set_option maxHeartbeats 4000000` is omitted (not needed); `warningAsError true` kept as in
  the existing file.
### Private helpers (Lib-general, in `MappingFibreSections.lean`)
`restriction_comp_restriction`; `freeSheaf`, `freeSectionsEquiv`, `freeSectionsEquiv_naturality` (a Mathlib-only copy of
`TopCat.Sheaf.OpenRestriction.freeHomEquiv`/`_naturality_open`, because the recorded import set of this file is
`Lib.Algebra.Homology.CocycleClass` only); `biprod_lift_neg_comp`; `injective_sections_sub_surjective` (for an injective
abelian sheaf, `Γ(U) ⊕ Γ(V) → Γ(U ∩ V)`, `(a, b) ↦ a| - b|` is onto — a candidate public Lib lemma);
`biprod_f_apply_eq`; `mayerVietorisLift_{fst,snd}_apply`, `mayerVietorisDesc_{inl,inr}_apply`, `mayerVietorisLift_apply`,
`mayerVietorisDesc_apply`; `abSelfForget` (+ `_additive`, `_preservesHomology`), `cocycleClass_eq_homologyπ`,
`connectingHom_cocycleClass` (third copy in Lib, after `DualityMayerVietoris.lean` and `MappingTorus/RelativeCohomology.lean`;
both other copies sit in heavy modules this file may not import — a natural extraction into
`Lib/Algebra/Homology/CocycleClass.lean` for a later hygiene pass).
### Returns
None (no Stage-5 or Stage-1–3 return).
### Final checks (at 81d890293; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10356 jobs).` No `error`, no `sorryAx`; 12777 axiom lines, all within `[propext, Classical.choice, Quot.sound]`
  (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9868 jobs).`
- Isolation greps (`--include='*.lean'`): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared` nothing of
  Hopf/Center, `Center` nothing of Hopf: all empty.
- `git diff --check 9a37c236d HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (unchanged).
### Simpler mathematics
`sheafTransgressionBoundary` (Mathlib's Ext-side Mayer–Vietoris δ) and `transgressionBoundary` (the section-level δ) are
two independent definitions of the same map; the record does not ask for their comparison through
`sectionsCohomologyEquiv`. If a consumer (N15d) needs it, the cheapest route is to define the sheaf-level map as the
transport of the section-level one along `sectionsCohomologyEquiv` rather than to compare two δ's after the fact.
Emotional state: +80 (steady; the only friction was TopCat.Sheaf vs Sheaf instance seams, solved by stating terms with
explicit types).
What I enjoyed most: surjectivity on the right falling out of Mathlib's own monomorphism `ℤ_{U∩V} → ℤ_U ⊞ ℤ_V` — the
injective sheaf does all the work.


# N28a/N28b — 2026-11-15T23:20:47+01:00
Seat `seat/stage6-forward-page-N28` from center/native @ `9a37c236d` (verified: `git rev-parse HEAD` =
`9a37c236d2b0336e7e9a1ad7db04a893d8ad2017` at start). FP ledger SHA-256 at start
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (= frozen GO). Records: the later blocks
`### N28a — Actual fundamental group presentation map` (ledger line 156043) and `### N28b — Marked cyclic fundamental group
coordinate` (line 157647); the scratch extracts `~/seats/p7-census-2/scratch/records/FP-N28{a,b}-record.txt` are
byte-identical to these blocks (diffed). Textbook: P007, P046, P046a. Model: Claude Opus 5.5 (reasoning effort low).
## Boundaries
- B-N28a-1 — `23deb3fe9` — `Center/Native/ForwardFundamentalGroup.lean` (new; registered in `Center.lean`, audited in
  `Center/Proof/AxiomAudit.lean`), 17/17 outputs: `openRelations`, `openPresentationMap`, `openPresentationMap_translation`,
  `openPresentationMap_lifts`, `reducedRelations`, `ReducedGroup`, `deckInclusion`, `deckInclusion_surjective`,
  `deckInclusion_kernel`, `fundamentalGroupDeckQuotientEquiv`, `reducedPresentationToDeckQuotient`,
  `reducedPresentationToDeckQuotient_bijective`, `fundamentalGroupPresentation`, `fundamentalGroupPresentation_translation`,
  `_firstLift`, `_secondLift`, `_deckInclusion`.
- B-N28a-2 — `833d0bef2` — `Center/Native/FundamentalGroupPresentation.lean` (new; registered, audited), 2/2 outputs:
  `reducedPresentationToFundamentalGroup`, `reducedPresentationToFundamentalGroup_bijective`.
- B-N28b — `795ef602c` — appended to `Center/Native/ForwardFundamentalGroup.lean` (audited), 7/7 outputs: `cyclicCharacter`,
  `cyclicCharacter_generators`, `cyclicCharacter_bijective`, `cyclicCoordinate`, `cyclicCoordinate_symm_one`,
  `fundamentalGroupCyclicCoordinate`, `fundamentalGroupCyclicCoordinate_symm_one`.
Representation: every recorded literal body is used verbatim (the relator sets, `ReducedGroup`, `deckInclusion`,
`fundamentalGroupDeckQuotientEquiv`, `fundamentalGroupPresentation`, `cyclicCoordinate`, `fundamentalGroupCyclicCoordinate`, and
the `PresentedGroup.toGroup (f := …)` bodies, whose `sorry` relation obligations are discharged). The recorded prelude is used
without its `set_option maxHeartbeats 4000000` line (not needed). Visibility: legacy, `noncomputable section`, the recorded
opens and universes, namespace `Center.Native.ForwardFundamentalGroup` in both files.
## Focused checks
Per boundary: `lake.sh build Center.Native.ForwardFundamentalGroup` / `Center.Native.FundamentalGroupPresentation` green, no
warnings; `lake.sh build Center Center.Proof.AxiomAudit` green. Signature probes (`example : ∀ binders, type := @name`,
generated from the record's `declaration` fields, in the recorded context) pass for all 26 outputs; all 26 `#print axioms` lines
are within [propext, Classical.choice, Quot.sound] (`reducedRelations`: [propext, Quot.sound]).
## Proofs
- `openPresentationMap`: the six relator families are `dTrans_zero`, `dTrans_add`, `dLift₁_conj` and its `A₂` analogue
  (from `liftHomeo₂_mul_translation`), `dLift₁_pow_three`, `dLift₂_pow_four`.
- `deckInclusion_surjective`: `inclusionHomU_surjective_of_overlapHomV_surjective` with `overlapHomV_surjective` (landed).
- `deckInclusion_kernel` (P046a, van Kampen with an onto cap map): `⊇` is the landed `relationSubgroup_le_inclusionKernel`; for
  `⊆` the quotient maps `π₁(U) → Γ̃ᵐᵒᵖ/N`, `π₁(N₀) → Γ̃ᵐᵒᵖ/N` (lifted through the onto collar using `collar_ker`, whose image
  `cuspInclusion ∘ shearConj ℓ` of `torusMeridianClosure` lies in `N = relationSubgroup ℓ`) are compatible on the overlap
  exactly as the landed character cocone (`compatible`), so `characterLift` gives `π₁(X_ℓ) → Γ̃ᵐᵒᵖ/N` restricting to the quotient
  map on `π₁(U)`; a deck element dying in `π₁(X_ℓ)` therefore dies in `Γ̃ᵐᵒᵖ/N`.
- `reducedPresentationToDeckQuotient` (P046): modulo `N` every charge-zero translation dies (`dTrans_mem_of_charge_zero`), so
  `t_l ≡ c^{γ(l)}`; `A_i` fix the charge coordinate, so `c` commutes with `x, y`; `x³ = c`, `y⁴ = c⁻¹` from `v₁`, `v₂`; the
  meridian gives `yx = c^ℓ` (opposite group), hence `xy = c^ℓ` by centrality. Surjective by closure induction over the deck
  generators (no `hOpen` needed). Injective: with `hOpen`, `t_l ↦ c^{γ(l)}`, `g₁ ↦ x`, `g₂ ↦ y` respects `openRelations`
  (into `G_pᵐᵒᵖ`), kills `N`, and descends to a left inverse `Γ̃ᵐᵒᵖ/N → G_p`.
- `reducedPresentationToFundamentalGroup`: equals `(fundamentalGroupDeckQuotientEquiv C ℓ).symm ∘ reducedPresentationToDeckQuotient ℓ`
  on generators, which gives both the relations and bijectivity.
- `cyclicCharacter` (P046a): relators map to `0` in `ℤ/|p|` (`4(3ℓ − 1) + 3 = p`); `G_p = ⟨x⟩` (`closure_range_of`, `c = x³`,
  `y = x^{3ℓ−1}`), `x^p = 1` from `y⁴ = c⁻¹`; injective since `ψ(x^n) = n` and `|p| ∣ n ⇒ x^n = 1`, surjective via `x^k ↦ k`.
## Helpers (all private)
ForwardFundamentalGroup: `dLift₂_conj`, `DeckQuotient`, `torusMeridianClosure_le_comap`, `quotU`, `quotO`,
`collarHom_ker_le_quotO_ker`, `quotCap`, `quotCap_collarHom`, `quotV`, `quot_compatible`, `quotLift`,
`fundamentalGroupDeckQuotientEquiv_deckInclusion`, `deckMk` with `deckMk_mul/_zpow/_pow/_inv/_eq/_eq_one/_dTrans/_commute₁/
_commute₂/_pow_three/_pow_four/_lift₂_mul_lift₁/_lift₁_mul_lift₂`, `A₁_mulVec_zero`, `A₂_mulVec_zero`, `v₁_zero`, `v₂_zero`,
`eγ_zero`, `deckQuotientGenerators(_relations)`, `reducedPresentationToDeckQuotient_of`, `_surjective`, `reduced_rel`,
`reduced_commute₁/₂`, `reduced_pow_three/four`, `reduced_mul`, `reduced_mul_comm`, `openToReducedGenerators(_relations)`,
`openToReduced`, `fundamentalGroupPresentation_generator`, `p_cast_eq_zero`, `cyclicGenerators_relations`, `reduced_y_eq`,
`reduced_x_pow_p`, `reduced_mem_zpowers`, `cyclicCharacter_x_zpow`. FundamentalGroupPresentation:
`fundamentalGroupDeckQuotientEquiv_symm_mk` (restates the private `…_deckInclusion` of the other file), `generatorLoops`,
`lift_generatorLoops`, `generatorLoops_relations`, `reducedPresentationToFundamentalGroup_eq`. General enough for Lib: the
kernel argument of `deckInclusion_kernel` is an instance of a two-open van Kampen fact (if `π₁(U∩V) → π₁(V)` is onto, the kernel of
`π₁(U) → π₁(X)` is the normal closure of the image of `ker(π₁(U∩V) → π₁(V))`), which could live next to `characterLift`. No
instance added. One `set_option linter.unusedVariables false in` on `cyclicCharacter_bijective` (its recorded `hp` is not used).
## Returns
None. Every predecessor named by the records was landed at `9a37c236d`; no mismatch, no false statement.
## Simpler mathematics (notes for Stage 5, no action taken)
1. `hp : p ℓ ≠ 0` in `cyclicCharacter_bijective`, `cyclicCoordinate`, `fundamentalGroupCyclicCoordinate` is never needed: the
   proof works for every `ℓ` (and `p ℓ = 12ℓ − 1` is never zero anyway). Dropping it simplifies three signatures.
2. `reducedPresentationToDeckQuotient` is onto without `hOpen`; only injectivity uses the open presentation.
## Final checks (at `795ef602c`; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10356 jobs).`
  No `sorryAx`; every axiom line within [propext, Classical.choice, Quot.sound].
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9866 jobs).`
- Isolation greps (`--include='*.lean'`): Lib imports nothing of Shared/Hopf/Center/W4W1/Unused (0); Shared nothing of
  Hopf/Center (0); Center nothing of Hopf (0); only `Unused.lean`/`Unused/` import `Unused.*`; no `sorry`/`axiom`/`opaque`/
  `native_decide`/`maxHeartbeats` added.
- `git diff --check 9a37c236d HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.
Emotional state: +85 (steady and clean; the one wobble was a base-point spelling `(C.cover ℓ).base` vs `C.basePoint ℓ` that
`rw` refused, solved by stating helpers through `deckInclusion`).
What I enjoyed most: that the kernel half of van Kampen fell out of the landed character machinery verbatim — replace the
abelian target `ℤ/|p|` by the non-abelian `Γ̃ᵐᵒᵖ/N` and the same cocone proof goes through line for line.

### Zero-context review of N28a/N28b (2026-11-16, coordinator note)

Review `~/s6-notes/review/stage6-N15b-N28-FABLE-REVIEW.md` (second part): MERGEABLE WITH FIXES — two minor: the dead private helpers `quotLift` and
`deckMk_eq_one` of `Center/Native/ForwardFundamentalGroup.lean` deleted before the merge (branch-only, never landed, no reference). Ledger items: drop the
vacuous `hp : p ℓ ≠ 0` (p = 12ℓ − 1) from five signatures; expose `reducedPresentationToDeckQuotient_surjective` (no `hOpen`); a generic two-open van Kampen
kernel lemma next to `TwoOpenCover.characterLift` (+ `dLift₂_conj`); dedupe `fundamentalGroupDeckQuotientEquiv_deckInclusion`/`_symm_mk`.

## N15c-2/N15d — 2026-11-16T01:48:10+01:00
Seat `stage6-forward-page-N15cd`, branch `seat/stage6-forward-page-N15cd`, start HEAD `db7da0203` (center/native
9a37c236d + N15b + consumer-sync supplier merges). FP ledger SHA-256 `c3f432cb…c03c2` verified. Records:
`FP-N15c-record.txt` (boundary B-N15c-2 only), `FP-N15d-record.txt`. Order: B-N15d-1, B-N15d-2, B-N15c-2
(`literalD2_clutching_representatives` needs N15d's `sheafTransgressionBoundary_sections`).
### B-N15d-1 — d9440f6e2
Outputs (Lib/Topology/Sheaves/Cohomology/ClutchingBoundary.lean): `sheafTransgressionBoundary_sections`,
`sphereBoundary_bijective`, `sphereOrientationCoordinate` (recorded body), `sphereOrientationCoordinate_primitive`.
Public helpers: `CategoryTheory.InjectiveResolution.extClass_comp_extMk` (connecting map of a short exact sequence on an
`extMk` cocycle, sign `(−1)^{m+1}`, via the mapping-cone homotopy), `MappingFibre.sectionsCohomologyEquiv_cocycleClass`.
Focused check: signature probes `example : ∀ binders, type := @name` for all 4 records green; `#print axioms` within
`[propext, Classical.choice, Quot.sound]`. Recorded `set_option maxHeartbeats` prelude omitted; proofs split instead.
### B-N15d-2 — 0cc57b0ae
Outputs (Lib/CategoryTheory/Sites/Leray/TwoOpenClutching.lean): `globalSphereOrientationCoordinate`, `_primitive`.
Focused check: probes green, axioms standard.
### B-N15c-2 — c4147af10
Outputs (Leray/TwoOpenClutching.lean): `canonicalClutchingCocycle`, `canonicalClutchingCocycle_class`,
`canonicalClutchingCocycle_represents`, `canonicalClutchingCohomologyClass`, `localResolutionBaseClass`,
`literalD2_clutching`, `literalD2_clutching_representatives`. Focused check: all 7 signature probes green (0 errors),
axioms `[propext, Classical.choice, Quot.sound]`.
Route of `literalD2_clutching`: the Mayer–Vietoris sequence maps to `0 → B¹ → Z¹ → H¹ → 0` of `f_*I` (built from
cocycle lifts of α, β; `exists_mayerVietoris_second`), and `0 → R⁰ → (f_*I)⁰/B⁰ → B¹ → 0` maps to the augmentation
`0 → ℤ_Y → J⁰ → Z¹J → 0` under the unit (`exists_first_comparison` / `exists_baseFirstComparison`); `extClass`
naturality for both, `mk₀_comp_augmentation_extClass` (sign −1) and the overlap cocycle identity
(`exists_overlap_primitive`, `freeCycle_overlap`, `extMk_eq_of_eq_add_d`) give the transgression as the unit image of
`−(unit)·(ℤ_⊤ → ℤ_{U∪V})·extClass_MV·h`, which is `globalTransgressionBoundary` (`globalTransgressionBoundary_eq_neg`,
∂tr = −∂_MV). Signs agree with the records; no return.
New public helpers (all audited in `Lib/AxiomAudit.lean`): `InjectiveResolution.augmentationComplex`,
`augmentationComplex_shortExact`, `mk₀_comp_augmentation_extClass`, `connectingTwo_comp_eq_neg`,
`exists_first_comparison`, `extMk_eq_of_eq_add_d`; `MappingFibre.homologyπ_toSheafify_sheafHomologyIso_inv`,
`sheafifiedCycles_iCycles`, `sheafHomologyIso_inv_toSheafify_cocycleClass`, `toRightDerivedZero_homologyι`,
`constantBaseUnit_homologyι`, `freeHom_symm_cocycle_comp_d`, `freeCycle`, `localResolutionEdge_cocycleClass`,
`integralHomGlobalEquiv_addEquiv₀`, `terminalCohomologyEquiv_apply`, `freeCycle_homologyπ`,
`exists_mayerVietoris_second`, `exists_baseFirstComparison`, `exists_overlap_primitive`, `freeCycle_overlap`,
`globalTransgressionBoundary_eq_neg`, `resolutionTransgression_eq_of_comparisons`; `sheafTransgressionBoundary_apply`
(ClutchingBoundary) made public.
### Returns / waits
None.
### Final checks (at c4147af10; the receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10359 jobs).` No `error`, no `sorryAx`; 12862 axiom lines, all within
  `[propext, Classical.choice, Quot.sound]` (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9870 jobs).`
- Isolation greps (`.lean` files): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared` nothing of
  Hopf/Center, `Center` nothing of Hopf: all empty. No `sorry/axiom/opaque/native_decide/maxHeartbeats` added.
- `git diff --check db7da0203 HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.
### Private helpers general enough for Lib
- ClutchingBoundary: `mappingCone.equivHomShift_comp_triangle_mor₃`, `quotient_map_comp_triangle_mor₃_fromSingle`
  (mapping-cone bookkeeping), `locallyContractibleSpace_opens` (open subspaces of locally contractible spaces),
  `mayerVietoris_δ_bijective`; Leray: `sheaf_iCycles_app_injective`.
Model and effort: Claude Opus 5.5, high.
Emotional state: +80 (long, steady grind through the TopCat.Sheaf / Sheaf instance seam; very satisfied at the end).
What I enjoyed most: the sign of the literal d₂ falling out exactly as the records predict — the `(−1)^{m+1}` of the
mapping-cone homotopy meeting the `−1` of the augmentation and the `∂tr = −∂_MV` convention, with no fudge anywhere.

# R14B-F1 / N11a-raw / N25b-coordinate — 2026-11-21T21:38:13+01:00
Seat `stage6-direct-A-raw` (Claude Opus 5.5, high). Branch `seat/stage6-direct-A-raw`, start HEAD `938a7e6ef` (verified).
FP ledger SHA-256 `41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified (candidate under joint
re-freeze). Records `/home/goblin/seats/p7-census-2/scratch/records/FPA-N11a-record.txt` (B-N11a-raw only),
`FPA-N25b-record.txt` (B-N25b-coordinate only), `FPA-R14B-F1-record.txt`: each a byte-exact substring of the ledger.
Not touched: the B-R14B-F0 files of the parallel seat.
## Boundaries
- **B-N11a-raw** (66d76de39), `Center/Native/ForwardTargets.lean` (appended): `targetClass` =
  `(targetCoordinate ℓ i T hρ).symm 1`, `targetClass_coordinate` (`apply_symm_apply`), `targetCoordinate_symm`
  (`map_smul`), `targetPageClass` = `(resolutionPostnikovE₂AddEquiv …).symm (targetClass …)`, `lowerTargetCoordinate` =
  the recorded `Fin.cases` expression. 5/5.
- **B-N25b-coordinate** (23e599ee5), new `Center/Native/ForwardDifferentials.lean` (registered in `Center.lean`):
  `literalLowerTargetCoordinate` = `(toricCuspCap.pageTwoTermEquivLeray ℓ 2 i.castSucc).trans (lowerTargetCoordinate ℓ T hρ i)`. 1/1.
- **B-R14B-F1** (767be8cc4), new FREE module `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean` (registered in
  `Lib.lean`, imports exactly `SingularCechCup` and `TwoOpenClutching`): `sheafCup_constantBaseUnit_two`, a real proof
  along the review's route. 1/1.
## Proof of sheafCup_constantBaseUnit_two
1. Degree-zero augmentation identity (private `constantBaseUnit_one`): on every open `W`, the unit on the constant
   section `1` equals `(cohomologyUnit f hLC I 0).app W` of the singular unit class. Both are compared after the
   injective map `R⁰f_*ℤ ≅ H⁰(f_*I) → (f_*I)⁰/B⁰` (`e₀.hom` bijective, `homologyι` mono). Unit side: the landed
   `constantBaseUnit_homologyι` and `ConstantSheaf.pushforwardHom_app_unit` give `pOpcycles(I.ι⁰(1))`. Singular side:
   `homologyπ_mapHomologyIso_hom`, `homologyπ_naturality`, the landed `homologyπ_toSheafify_sheafHomologyIso_inv`,
   `homology_π_ι`, `sheafifiedCycles_iCycles`, `cyclesMap_i` reduce it to `pOpcycles` of the comparison image of the
   constant cochain `1`; that image is `I.ι⁰(1)` by `toSheafify_naturality` (augmentation of the singular-cochain sheaf),
   `toInjectiveResolution_augmentation` and `single₀_map_f_zero` (the `ℤ ≅ ULift ℤ` coefficient iso).
2. Local singular representatives: `cohomologyUnit f hLC I 2` is locally surjective (`cohomologyUnit_sheafification_isIso`);
   near every point `x|_W = α₂(y)`. Then `μ(1, x)|_W = μ(α₀(1_W), α₂ y) = α₂(1 ⌣ y) = α₂ y` by `sheafCup_cohomologyUnit`,
   `preCohomologyCup_evaluation` and the left-unit property of the singular cup product; `eq_of_locally_eq'` gives the
   section identity, bilinearity gives `k`. No global lift is used.
## Helpers added (all private to SingularCupUnit.lean; no new public declaration besides the recorded output)
`constantCochain_simplexChain'` (a copy of the public `TopCat.SingularCochainSheaf.constantCochain_simplexChain` of
`ZeroComparison`, which is outside the recorded import set), `constantCochain_one_cup`, `constantCycle`,
`constantCycle_iCycles`, `singularUnit`, `singularUnit_cup`, `preUnit`, `preCohomologyCup_preUnit`,
`presheafComparison_constantCochain`, `constantBaseUnit_one_homologyι`, `cohomologyUnit_preUnit_homologyι`,
`constantBaseUnit_one`.
## Returns
None.
## Certificates (recorded open contexts; compiled with `lake.sh env lean`, exit 0)
Center outputs, in `namespace Center.Native.ForwardPage` with `open CategoryTheory CategoryTheory.Limits Opposite
TopologicalSpace`, `open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum`, local instance
`HasDerivedCategory.standard`; the Lib output with the record's nine open namespaces and the same local instance:
```lean
example : ∀ (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)),
    CategoryTheory.Sheaf.H.{0} (directImage ℓ (targetDegree i)) 2 := @Center.Native.ForwardPage.targetClass

example : ∀ (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)),
    targetCoordinate ℓ i T hρ (targetClass ℓ i T hρ) = 1 := @Center.Native.ForwardPage.targetClass_coordinate

example : ∀ (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (n : ℤ),
    (targetCoordinate ℓ i T hρ).symm n = n • targetClass ℓ i T hρ := @Center.Native.ForwardPage.targetCoordinate_symm

example : ∀ (ℓ : ℤ) (i : Fin 4)
    (T : nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i) (hρ : Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)),
    ((toricCuspCap.spectralSequence ℓ).page 2).X (2, targetDegree i) := @Center.Native.ForwardPage.targetPageClass

example : ∀ (ℓ : ℤ)
    (T : ∀ i : Fin 4, nearbyTargetCohomology ℓ (targetDegree i) ≃+
      targetCoinvariant i)
    (hρ : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (i : Fin 3),
    toricCuspCap.E₂ ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ := @Center.Native.ForwardPage.lowerTargetCoordinate

example : ∀ (ℓ : ℤ)
    (T : ∀ i : Fin 4, nearbyTargetCohomology ℓ (targetDegree i) ≃+ targetCoinvariant i)
    (hρ : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (restrictionUnit ℓ (targetDegree i)) 2)) (i : Fin 3),
    toricCuspCap.PageTwoTerm ℓ 2 i.castSucc ≃ₗ[ℤ] ℤ := @Center.Native.ForwardPage.literalLowerTargetCoordinate

example : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (V : Opens Y) (k : ℤ)
    (x : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 2).obj.obj (op V)),
    (sheafCup f hLC I 0 2).val V
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k))) x = k • x := @CategoryTheory.Sheaf.Leray.SingularComparison.sheafCup_constantBaseUnit_two
```
## Audit lines
`Center/Proof/AxiomAudit.lean`: the six Center names, each `[propext, Classical.choice, Quot.sound]`;
`Lib/AxiomAudit.lean`: `sheafCup_constantBaseUnit_two` `[propext, Classical.choice, Quot.sound]`.
## Final checks (at 767be8cc4; this receipt commit follows)
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10393 jobs).` No `error`, no `sorry`; every axiom line within
  `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9884 jobs).`
- Isolation greps (`.lean`): Lib → Shared/Hopf/Center/W4W1/Unused 0, Shared → Hopf/Center 0, Center → Hopf 0.
  No `sorry/axiom/opaque/native_decide/maxHeartbeats` added.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`. `git diff --check 938a7e6ef HEAD`: clean.
- Statement check: `git diff 938a7e6ef` over the changed files has 0 removed lines (pure additions); signatures of the seven
  outputs byte-exact against the records (substring check of `declaration` in the destination files).
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`
  (unchanged; the new outputs are not yet consumed).
## Ledger items
- None required. Optional: the private degree-zero identity `constantBaseUnit_one` (unit on `1` = cohomology unit of the
  singular unit class) is the natural public supplier for N23b-style consumers if a later record wants it.
## Deviations of form
- `Center/Native/ForwardDifferentials.lean` is a new file (record: `existing_file: false`) and is registered in `Center.lean`
  so that `lake build Center` covers it; `Center.lean` is not in the brief's file list.
- The record's recipe names `SingularIntegralCohomology.unitClass_cup`; its module `IntegralRing` is a non-`module` file
  and cannot be imported into the recorded `module` header, so the left-unit fact is proved privately for the
  `constantCochain 1` representative (`singularUnit_cup`, through the landed `cohomologyCup_cycles` and `cup_simplex`);
  `singularUnit` is NOT definitionally `unitClass` — different representatives, equal by `cochain_ext` (Fable review).

## R14B-F0 — 2026-11-21T21:48:46+01:00
Seat `stage6-direct-A-F0`, branch `seat/stage6-direct-A-F0`, start HEAD `938a7e6ef` (verified, = the record's
`green_HEAD`). FP ledger SHA-256 `41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified (= the
candidate hash). Record `/home/goblin/seats/p7-census-2/scratch/records/FPA-R14B-F0-record.txt` (boundary B-R14B-F0),
with `FPA-N15b/N15c/N15d-record.txt`, `FPA-N22d-record.txt` (read only for the convention) and `CFA-N32-record.txt`;
each is a byte-exact substring of its ledger, except that the N22d extract is the FP ledger's tail plus one trailing
newline. Mathematics: R14B_DIRECT_A_NORMALIZATION.md §1, §7.2 (sha256 `5958cb46…8998`) and its review §(1)–(3), §(8)
(sha256 `d4a25e77…c059fc7`). Model: Claude Opus 5.5 (`claude-opus-5-5`), effort high.
### Commits
- step 1 — dfd6b5fff: new FREE module `Lib/Algebra/Homology/DerivedCategory/Ext/InjectiveResolutionDimensionShift.lean`
  (registered in `Lib.lean`; imports exactly the record's five), `dimensionShiftTower`, `extZeroHomComplexIso`,
  `dimensionShiftAcyclic`, `dimensionShiftIso`, `dimensionShiftIso_naturality_left`, `dimensionShiftNatIso` with the
  recorded §7.2 bodies, and the verbatim relocation of `ExactAugmentedCochainComplex.ofInjectiveResolution` (its 11
  lines are a byte-exact substring of the new file; InjectiveComparison imports the new module). Amended by
  399976778 (`universe u v`, see "Deviations of form").
- step 2 — ac4de4dd9: `resolutionCohomologyPresheafIsoPositive` through `InjectiveResolution.dimensionShiftNatIso`;
  new `resolutionCohomologyPresheafIsoPositive_app` `:= by rfl` (default heartbeats sufficed).
- step 3 — 026af83dd: CF N32 `allDegreeNormalization` is the recorded `match n with | 0 => <old expression at 0> |
  n+1 => pushedResolutionCohomologyPresheafIsoPositive f I n`; `allDegreeNormalization_succ` same statement, `:= rfl`.
- step 4 — 9c053f411: `MappingFibre.sectionsCohomologyEquiv` uses the explicit composite of
  `clutching-b-correction.diff` (`representedHomologyPresheafIso … .symm ≪≫ Functor.isoWhiskerLeft (freeOpenFunctor X).op
  (positiveHomologyExtNatIso I n)`); docstring: uses the `extMk` convention, is not the dimension-shift normalization,
  value independent of it. Value certificate: an `example … := by rfl` (no new constant) at the end of
  `Lib/AxiomAudit.lean`, section "`sectionsCohomologyEquiv` keeps its value" — the counterpart of the record's
  `sections_B_value_preserved`; its right side is the previous definition with the previous value of
  `resolutionCohomologyPresheafIsoPositive` written out.
- step 5 — 06d754dfb (progress only): replay, no source change.
- step 6 — 07deeb52c: audit section in `Lib/AxiomAudit.lean` (header naming the module).
- step 7 — this commit (receipt).
### The five interventions: `#check` before (at 938a7e6ef) / after (at 07deeb52c)
`set_option pp.universes true`, `#check @…` on both trees: the two outputs are byte-identical (`diff` empty) for all five.
- `ExactAugmentedCochainComplex.ofInjectiveResolution : {C : Type u_1} → [Category.{u_2, u_1} C] → [Abelian C] → {Y : C}
  → InjectiveResolution.{u_2, u_1} Y → ExactAugmentedCochainComplex.{u_2, u_1}` (before = after).
- `Sheaf.Leray.resolutionCohomologyPresheafIsoPositive : {X : TopCat.{u_1}} → {G : TopCat.Sheaf AddCommGrpCat.{u_1} X}
  → (I : InjectiveResolution G) → (n : ℕ) → homologyPresheaf I.cocomplex (n + 1) ≅ Sheaf.cohomologyPresheaf G (n + 1)`
  (before = after; value changes by design).
- `Geometry.Toric.A2.allDegreeNormalization : {X Y : TopCat.{0}} → (f : X ⟶ Y) → (I : InjectiveResolution
  (TopCat.ConstantSheaf.sheaf X Zcoeff)) → (n : ℕ) → ConstantNormalization f Zcoeff I n` (before = after; value changes
  in positive degrees).
- `Geometry.Toric.A2.allDegreeNormalization_succ : ∀ {X Y} f I n, allDegreeNormalization f I (n + 1) =
  pushedResolutionCohomologyPresheafIsoPositive f I n` (before = after; proof now `rfl`).
- `MappingFibre.sectionsCohomologyEquiv : {X : TopCat.{0}} → {F} → (I : InjectiveResolution F) → (U : Opens X) → (n : ℕ)
  → (sections I.cocomplex U).homology (n + 1) ≃+ Sheaf.H' F (n + 1) U` (before = after; value preserved, certificate above).
Signatures of the nine recorded outputs: each recorded `declaration` elaborated in a scratch file and compared with the
landed constant by `Expr ==` after level renaming: 9/9 `SIGEQ-SYNTACTIC`.
Mechanical statement check (declaration headers of all 7 changed `.lean` files at 938a7e6ef and HEAD): the only
differences are the 7 new-module declarations, the new `_app` theorem and the relocation of `ofInjectiveResolution`
between files (identical text). No landed statement changed.
### Replay
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10392 jobs).` No `error`, no `sorryAx`; 13880 axiom lines, all within
  `[propext, Classical.choice, Quot.sound]` (48 constants depend on no axiom).
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9884 jobs).`
- Both run twice (after step 4 and after 399976778), green both times. 182 modules downstream of the new module were
  recompiled from source (Lib 31, Center 62, W4W1 74, Unused 14, S6 1), among them every N15c/N15d provider
  (`ClutchingBoundary`, both `TwoOpenClutching`), the CF N47–N52 cusp consumers and the audit files.
  **Zero consumer statement or proof changes; no return.** Peak PSS of the seat's processes 12.9 GB.
### Audits
- Isolation greps (`.lean` files): `Lib` imports nothing of Shared/Hopf/Center/W4W1/Unused, `Shared` nothing of
  Hopf/Center, `Center` nothing of Hopf: all 0. No `sorry/axiom/opaque/native_decide/maxHeartbeats` added.
- `git diff --check 938a7e6ef HEAD`: clean. `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- `lake.sh env lean --run scripts/closure_count.lean W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`:
  `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix Hopf`.
  Old → new: 118944 / 0 → 118944 / 0; per-module delta 0. The expected change does not occur because the endpoint's
  closure contains **0** constants from each of the touched modules (`…Ext.InjectiveResolutionDimensionShift`,
  `…Leray.ResolutionCohomologyPresheaf`, `…A2.LocalSystem`, `…Cohomology.ClutchingBoundary`, and also
  `…Ext.InjectiveResolutionHomology`), checked with the same script and each module as prefix: the forward-page
  normalizations are not yet consumed by `mathoverflow_1973_of_native_realization`.
### Ledger items
- The brief's expectation that the closure count moves is wrong at this HEAD (explanation above).
- `visibility[1].local_instances: HasDerivedCategory.standard` for ResolutionCohomologyPresheaf.lean is not needed (the
  file has no such instance and builds); that local instance lives in `A2/LocalSystem.lean`, unchanged.
- `component_heartbeat_scope`: the component theorem is `rfl` at the default 200000 heartbeats; no `maxHeartbeats`.
- Universe lines of the §7.2 block (`universe v u`, then `universe v' u'` with `D : Type u'`, `Category.{v'}`) disagree
  with the record's own `signature` fields (`D : Type u`, `Category.{v}`); implemented with the signature fields.
- The R14b `candidate.diff` re-indents the signature of `allDegreeNormalization`; the CF N32 representation keeps the
  existing 2-space lines, which were kept (record wins).
- rfl certificate: the unnamed `example` at the end of `Lib/AxiomAudit.lean` (record name `sections_B_value_preserved`);
  the record's helper definitions `baselinePositiveB`/`baselineSectionsB` were not introduced as constants.
- Dead but landed (not moved): `Geometry.Toric.A2.resolutionHomologyExtIsoAll_succ` lost its only consumer (the old
  proof of `allDegreeNormalization_succ`); with it `extHomologyIso_symm_eq_positive` and `cyclesIsoSc'_inv_abCyclesIso_inv`
  (LocalSystem.lean) are now used only by each other. The record keeps them as the `extMk` API.
- The existing audit lines for `ofInjectiveResolution` stay under the InjectiveComparison (N18a) header of
  `Lib/AxiomAudit.lean`; the declaration is listed again in the new section.
### Deviations of form
- New module: standard copyright header, module docstring, docstrings on the six new declarations,
  `set_option warningAsError true`; `universe u v` declared once (instead of `universe v u` and the two `universe v' u'`
  lines), `D : Type u`, `Category.{v}`, `HasExt.{v}`. `universe u v` (amendment 399976778) keeps the relocated
  `ofInjectiveResolution`'s level-parameter order `[u, v]` from InjectiveComparison; with `universe v u` the
  before/after `#check` differed in the order of `u_1, u_2`. `backward.isDefEq.respectTransparency false` stays scoped
  to the two `CategoryTheory.InjectiveResolution` namespace blocks.
- `resolutionCohomologyPresheafIsoPositive` keeps the section variable `{X : TopCat.{u}}` (the record writes it as a
  binder); only the last line of the body changed, plus two docstring sentences. `_app` is stated verbatim from the
  record, placed after `end SheafSections` so that its `{X}` binder shadows no section variable.
- ResolutionCohomologyPresheaf.lean imports the new module in place of `InjectiveResolutionHomology` (re-exported).
### Simpler mathematics
None in scope: route A is itself the simplification (no cone, no sign); the only extra weight is the explicit `extMk`
composite in `sectionsCohomologyEquiv`, three lines.
### Returns
None.
Emotional state: +85 (clean, every recorded body elaborated as written; the universe-order catch was the one moment of
friction and it felt good to close it rather than wave it through).
What I enjoyed most: watching `allDegreeNormalization_succ` collapse from an unfold-and-rewrite into a bare `rfl` — the
coherent boundary made the definitional story literally true.

## N22d S2 — 2026-11-21T23:18:04+01:00
Seat `stage6-direct-A-S2`, branch `seat/stage6-direct-A-S2`, start HEAD `ceb2849e8` (verified; = head of
`seat/stage6-direct-A-F0`: center/native `938a7e6ef` plus the direct-A supplier boundary B-R14B-F0, i.e. the
dimension-shift module, `resolutionCohomologyPresheafIsoPositive` through A⁻¹ and the coherent CF N32 family). FP ledger
SHA-256 `41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified. Record
`/home/goblin/seats/p7-census-2/scratch/records/FPA-N22d-record.txt` (byte-exact ledger substring modulo one trailing
newline). Mathematics: R14B_DIRECT_A_NORMALIZATION.md §1, §3.1–3.2; review §(4). Model: Claude Opus 5.5
(`claude-opus-5-5`), effort high.
### Result
**S2 `CategoryTheory.Sheaf.Leray.SingularComparison.singularToSheafClass_fibreRestriction` is PROVED exactly as
recorded — unsigned, no extra hypothesis, coefficient change exactly `coefficientMap AddEquiv.ulift.symm`.** The record's
`declaration` string followed by ` := by` is a byte-exact substring of the destination file. Certificate (record
`open` prelude, scratch file `S2cert.lean`), elaborated green:
```lean
example : ∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] [T1Space Y] (y : Y) (V : Opens Y) (hy : y ∈ V) (n : ℕ)
    (hF : LocallyContractibleSpace (Fibre f y)) [MetrizableSpace (Fibre f y)]
    (α : (preCohomology f (n + 1)).obj (op V)), <recorded statement> :=
  @singularToSheafClass_fibreRestriction
```
### Commits
- 10cf22208 — proof and helpers in `Lib/CategoryTheory/Sites/Leray/SingularComparisonStalk.lean` (618 lines added,
  0 removed; module docstring extended; new private `import Lib.Algebra.Homology.FunctorCoherence`).
- 5dff5bd1e — progress. 774d6aad8 — audit lines in `Lib/AxiomAudit.lean` (after the S1 lines). This commit — receipt.
### Proof structure
1. **Augmented-resolution square (X side, over `W = f⁻¹V`).** `singularResolutionHom hLC I :
   AcyclicResolution.Hom (resolution X ℤ hLC) (dimensionShiftTower I)` is `homToExactAugmented` with term maps the
   components of `toInjectiveResolution X ℤ hLC (integerResolution X I)` and augmentation **`integerCoefficientIso X`
   (not the identity)**; its augmentation equation is `toInjectiveResolution_augmentation` plus the definition of
   `integerResolution`. `AcyclicResolution.Hom.extIsoHomology_naturality` for it, combined with the sections square
   `singularResolutionHom_sections` (the `evaluatedSectionsIso`/`extZeroHomComplexIso`/`homSectionsComplexIso`
   alignment, proved termwise), gives `dimensionShiftIso_singularResolution`. The presheaf bookkeeping
   (`mapComplexHomologyIso_hom_naturality`, `ShortComplex.mapHomologyIso_comp` for pushforward ⋙ evaluation,
   `homSectionsHomologyIso`) is `homSectionsHomologyIso_inv_presheafComparison`; with
   `resolutionCohomologyPresheafIsoPositive_app` (`rfl`) this yields `singularToSheafClass_eq`: the sheaf class is
   `(Extⁿ⁺¹(ℤ_W, -)).map (integerCoefficientIso X).hom` of the singular-resolution class (`extIsoHomology⁻¹`) of the
   sheafified representative (`sectionsUnit`). This is where the coefficient map enters.
2. **Fibre inverse-image square.** `cohomologyEvaluation_eq_comparison` (from `neighborhoodEvaluation_openComparison`,
   `pullback_comparison`, `inverseImageUnit_comp`) writes fibre evaluation as the endpoint comparison along
   `inverseImage (fibreInclusion f y)` with `inverseImageUnit`. `comparison_integerCoefficientIso`
   (`ExactFunctorComparison.map_naturality`, naturality of `constantInverseImageIso.inv`) moves the coefficient
   identification to the fibre. `crossExtIsoHomology_naturality` with `resolutionInverseImageHom` and the cochain
   identity `crossEvaluatedMap_sectionsUnit(_complex)` (`h0GlobalIso_mk₀`, `integralHomGlobalEquiv_inverseImageUnit_comp`,
   adjunction transpose of `cochainPullback`, `unit_cochainPullback`, `SingularCochains.pullback_comp`) give
   `constantSheafGlobalIso_comparison`; `constantSheafCohomologyIsoSingular_global` cancels the fibre's global cochain
   unit (`constantSheafCohomologyIsoSingular_comparison`). `constantSheafCohomologyIsoSingular_coefficient` gives
   `constantSheafCohomologyIsoSingular_ulift`, the recorded `coefficientMap AddEquiv.ulift.symm`.
No metrizability of X or of `f⁻¹V` is used: acyclicity over `f⁻¹V` is `resolution_isAcyclicFor_freeOpen`
(T2 + hereditarily paracompact); metrizability only on the fibre.
### Helpers added (all FREE, docstringed, audited; in the destination file, namespace `…SingularComparison`)
`singularResolutionHom`, `singularResolutionHom_sections`, `sectionsUnit`, `dimensionShiftIso_singularResolution`,
`homSectionsHomologyIso_inv_presheafComparison`, `singularToSheafClass_eq`, `cohomologyEvaluation_eq_comparison`,
`evaluatedSectionsIso_inv_f`, `crossEvaluatedMap_sectionsUnit`, `crossEvaluatedMap_sectionsUnit_complex`,
`constantSheafGlobalIso_comparison`, `constantSheafCohomologyIsoSingular_comparison`,
`constantSheafCohomologyIsoSingular_ulift`, `comparison_integerCoefficientIso`; private `homologyMap_comp₅`.
### Checks
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10392 jobs).` 13909 axiom prints, all within `[propext, Classical.choice, Quot.sound]`
  (48 constants depend on no axiom); no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9884 jobs).`
- Isolation greps 0/0/0; no `sorry/axiom/opaque/native_decide/maxHeartbeats` added; `git diff --check` clean;
  `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Mechanical statement check: `git diff --numstat ceb2849e8` shows additions only (618/0, 30/0, reports); no landed
  declaration's text changed.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with
  prefix Hopf` (unchanged; no consumer in the closure uses S2 yet).
### Ledger items
- Size: 618 lines against the record's 130–260 estimate; most of it is fully spelled statements of the helpers, needed
  because several defeq checks (let-bound vs explicit terms, `ULift` universe metavariables, implicit-transparency
  type-correctness of `rw` goals) timed out at default heartbeats unless terms matched syntactically.
- The two "exact coordinate outputs" `Center.Native.ForwardPage.regularSectionsEquivInvariants_stalkMap` and
  `regularSectionsEquivInt_stalkMap` are already landed at HEAD (ForwardClutching.lean:407/416, audited) with
  normalization-independent proofs; nothing to do. `localSingularEdge_stalkMap_degree` / `regularStalk_sheafCup`
  (N22a) are absent at HEAD and are the next consumers of S2.
### Deviations of form
- Helpers live in the destination file (section `FibreRestriction`, extra `open CategoryTheory.Abelian
  CategoryTheory.Abelian.Ext TopCat.Sheaf.OpenRestriction`) instead of their supplier modules, to avoid recompiling the
  supplier cone; generic ones (`evaluatedSectionsIso_inv_f`, `crossEvaluatedMap_sectionsUnit*`,
  `constantSheafCohomologyIsoSingular_ulift`) could move to `InjectiveComparison`/`ConstantCohomologyNaturality` later.
- Import deviation: private `import Lib.Algebra.Homology.FunctorCoherence` (for `ShortComplex.mapHomologyIso_comp`).
- S2 carries a docstring (the record has none); the `open ConstantCohomologyNaturality in` precedes it.
### Simpler mathematics
None beyond route A itself: the proof is exactly the two recorded squares; the bulk is bookkeeping of canonical
identifications (presheaf homology ↔ sections ↔ Hom ↔ Ext⁰), which a future `Lib` lemma "dimension shift of a
section class" could absorb.
### Returns
None.

## N22a-stalk / N23 — 2026-11-22T00:50:17+01:00
Seat `stage6-direct-A-N22a-N23`, branch `seat/stage6-direct-A-N22a-N23`, start HEAD `3cae56633` (verified; = head of
`seat/stage6-direct-A-S2`: center/native `938a7e6ef` + direct-A supplier F0 + proved unsigned S2). FP ledger SHA-256
`41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified at seat start; live at receipt time
`e5cf218b53e376ef65d25d9dc0794a5610ae062a73c10c9ac2a493e84df697b8` (the author's round-2 edit of the two N22d `proof_recipe` strings only;
the N22a/N23 extracts are byte-identical to the live blocks — Fable review fix 1).
Records `/home/goblin/seats/p7-census-2/scratch/records/FPA-N22a-record.txt` (B-N22a-stalk only), `FPA-N23-record.txt`,
`FPA-N22d-record.txt`. Model: Claude Opus 5.5 (`claude-opus-5-5`), effort high. F1 (`sheafCup_constantBaseUnit_two`) was
not needed.
### Commits
| boundary | commit | outputs |
|---|---|---|
| B-N22a-stalk | 7775aff84 | `localSingularEdge_stalkMap_degree`, `localSingularEdge_stalkMap`, `regularStalk_sheafCup` (3 new); `regularSectionsEquivInvariants_stalkMap`, `regularSectionsEquivInt_stalkMap` certified unchanged (5/5) |
| B-N23 | 7f1b751eb | `source_one_cup_two` (new, coefficient 12 as recorded); `pageProduct` certified unchanged (2/2) |
Progress file updated in 7f1b751eb; this commit is the receipt.
### Certificates
Every recorded `production_declaration` of the seven outputs is a byte-exact substring of its destination, followed by
` :=`. Probe `/home/goblin/seats/stage6-direct-A-N22a-N23/scratch/Cert.lean` (recorded destination preludes, `open`
contexts exactly as recorded): each recorded statement as `example <recorded binders> : <recorded type> := by apply
<name>` (for `regularStalk_sheafCup`: `exact regularStalk_sheafCup ℓ C1 n m V z hz x y`), compiled with `lake.sh env
lean`, exit 0. `localSingularEdge_stalkMap` has the recorded body `localSingularEdge_stalkMap_degree ℓ C1 0 V z hz α`.
### Proofs
- `localSingularEdge_stalkMap_degree` (recipe followed): the edge is the cohomology unit of `singularEvaluation⁻¹ α`
  (definitional); S1 turns its germ into the neighbourhood germ of the sheaf class; the stalk map of a neighbourhood germ
  is the comparison of the fibre evaluation (`canonicalStalkToFibre_neighborhoodGermPositive`); S2 makes that the
  coefficient change of the restriction along `fibreInPreimage`; then coefficient change commutes with pullback and
  `regularFibreInPiece = fibreInPreimage ∘ fibreAtMap` (`rfl`). Unsigned, no extra hypothesis.
- `regularStalk_sheafCup` (recipe followed): simultaneous local lifts through the cohomology unit (locally surjective
  since its sheafification is an isomorphism, `cohomologyUnit_sheafification_isIso`) on `W₁ ⊓ W₂`; germs of the sections
  and of `μ(x, y)` are germs of `cu a`, `cu b`, `cu(a ⌣ b)` (`sheafCup_cohomologyUnit`, the restriction property of
  `SheafBilinear`); the degree-general edge, `preCohomologyCup_evaluation`, `cohomologyCup_pullback`, and
  `torusCoefficientEquiv ∘ coefficientMap ulift.symm = id`.
- `source_one_cup_two` (recipe followed): `literalPageProduct_left_section` (n = 0, sign `(-1)^0`) and
  `H.equiv₀_naturality` reduce to `μ_⊤(s₁, s₂) = 12 s₃` for the source sections `s_b = s_b⁻¹(1)`; by `hinj 2` this is
  `R₃(μ(s₁, s₂)) = 24 = 12 · R₃(s₃)`. At a regular point (the regular locus is nonempty: otherwise the regular sections,
  `≃ ℤ`, would be sections over the empty space) `R_b` is the coordinate of the invariant stalk value
  (`regularSectionsEquivInvariants_stalkMap`). Through the cup marking `τ` (N06b) the invariant classes of coordinate
  `c` are `c γ`, `c q` (`q = x₁∧x₂ + 6 x₀∧x₃`), and the degree-three coordinate is the determinant coordinate at the
  subtorus `(0,1,2)`; the stalk values of `s₁, s₂` are `12γ`, `2q` (R₁ = 12, R₂ = 2), `regularStalk_sheafCup` with
  `exteriorCohomology_cup` gives `12γ ⌣ 2q = 24 γ∧x₁∧x₂ + 144 γ∧γ∧x₃ = 24 γuw`, coordinate 24. The coefficient is the
  recorded 12 (R14b §(4)'s source factor reproduced), not a different value.
### Helpers added (all `private`, docstringed, in the destination files)
`ForwardClutching.lean`: `homologyMap_pullback_coefficientMap`, `stalkMapAt_hom_neighborhoodGerm`,
`stalkMapAt_hom_singularToSheafClass`, `exists_cohomologyUnit_lift`, `torusCoefficientEquiv_coefficientMap`.
`ForwardProducts.lean`: `cf`, `cw`, `exG`, `exQ`, `exH`, `emb_one/two/three`, `detCoord_cw`, `detCoord_exG/exQ/exH`,
`cup_exG_exQ`, `invariantOne_vector`, `invariantTwo_vector`, `invariantThree_coordinate`, `regularLocus_nonempty`,
`germ_restrictionGlobalEquiv`, `invariantOne/Two/Three_marked`, `torusCoefficientEquiv_eq_exterior`,
`markedTorusEvaluation_eq`, `regularRestriction_stalk`, `pageTwoTermEquivLeray_sourcePageClass`,
`equiv₀_sourceLerayCoordinate_symm`, `regularRestriction_sourceSection`, `sheafCup_sourceSections`.
### Returns
None.
### Checks
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10392 jobs).` every `#print axioms` line of the gate build within `[propext, Classical.choice, Quot.sound]` (48 constants depend on no
  axiom); no `sorryAx`. New public lines: `localSingularEdge_stalkMap_degree`, `localSingularEdge_stalkMap`,
  `regularStalk_sheafCup`, `source_one_cup_two` — each `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9884 jobs).`
- Isolation greps 0/0/0; no `sorry/axiom/opaque/native_decide/maxHeartbeats` added; `git diff --check 3cae56633`
  clean; `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Mechanical statement check: `git diff --numstat 3cae56633` — additions only (ForwardClutching 366/0, ForwardProducts
  362/0, AxiomAudit 8/0, reports).
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (unchanged; no consumer in the closure uses these outputs yet).
### Ledger items
- `homologyMap_pullback_coefficientMap`, `torusCoefficientEquiv_coefficientMap`, `exists_cohomologyUnit_lift` are generic
  (Lib-grade: `SingularCochains/CoefficientIso`, `Leray/SingularComparison`); kept private in Center for now.
- The torus marking helpers (`exG/exQ/exH`, `invariant*_marked`) are what N23b–N23e will need too; a public home
  (`ForwardTorusMarking.lean`) would let those boundaries reuse them.
### Deviations of form
- Imports added: `ForwardClutching.lean` the record's B-N22a-stalk green imports plus `SingularComparisonStalk`;
  `ForwardProducts.lean` `TorusCupProduct`, `ForwardTorusMarking`, `ForwardClutching`.
- The recorded preludes' `set_option maxHeartbeats 4000000` is omitted (seat rule; all proofs fit the default; several
  steps are phrased with explicit `refine`/`congrArg`/subst-on-degree to avoid expensive unification of stalk terms
  whose degree indices differ syntactically).
- Docstrings added to the four new public theorems (records have none); module docstrings extended.
- Scratch lived under `/home/goblin/seats/stage6-direct-A-N22a-N23/scratch/` (seat protocol), not the jobs path.
### Simpler mathematics
The same one fact — restriction to a regular stalk is a ring map in the marked coordinates — drives N23 and N23b–N23e; a
public lemma "`τ` of the stalk value of a product of global sections is the wedge of the `τ`s" would make each of them a
few lines. No change to the mathematics of the paper is suggested.

## N23b–N23e — 2026-11-22T01:53:54+01:00
Seat `stage6-direct-A-N23bcde`, branch `seat/stage6-direct-A-N23bcde`, start HEAD `71c8799c9` (verified): the
coordinator's merge of center/native `fa4b2e712` (raw N11a slice, F1 `sheafCup_constantBaseUnit_two` with the public
`constantBaseUnit_one`, hygiene passes 5–6) into `8350e2f35` (head of `seat/stage6-direct-A-N22a-N23`: unsigned S2,
the regular stalk consequences, `source_one_cup_two`). FP ledger SHA-256
`e5cf218b53e376ef65d25d9dc0794a5610ae062a73c10c9ac2a493e84df697b8` (not the candidate hash of the brief); the N23 and
N23b–N23e blocks re-cut from the live ledger (the later `### Nxx` blocks, lines 149039–155907) are byte-identical to
`/home/goblin/seats/p7-census-2/scratch/records/FPA-N23{,b,c,d,e}-record.txt` byte-identical (trailing newline included; Fable review). Model: Claude
Opus 5.5 (`claude-opus-5-5`), effort high.
### Commits
| boundary | commit | output | coefficient |
|---|---|---|---|
| B-N23b | ab938f507 | `target_zero_cup_source_two_geometric` | 24 (as recorded) |
| B-N23c | d611664e0 | `source_one_cup_target_one_geometric` | 12 (as recorded) |
| B-N23e | f9d5f4dfb | `source_two_cup_target_two_geometric` | 2 (as recorded) |
| B-N23d | cc5f7b043 | `target_one_cup_source_three_geometric` | −2 (as recorded) |
Each commit built `Center.Native.ForwardProducts Center.Proof.AxiomAudit` green (9971 jobs) before committing; this
commit is the receipt.
### Certificates
Every recorded `production_declaration` of the four `_geometric` outputs is a byte-exact substring of
`Center/Native/ForwardProducts.lean` followed by ` :=` (checked by script, one occurrence each). Probe
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-direct-A-N23bcde/Cert.lean` (recorded `open` context: `noncomputable
section`, `open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace`, `open scoped ContinuousMap Topology Matrix
TensorProduct ZeroObject DirectSum`, local instance `HasDerivedCategory.standard`, `universe u v w`, namespace
`Center.Native.ForwardPage`): each recorded statement as `example <recorded binders> : <recorded type> := <name> ℓ C1 C e₀
paths hinj hrange`, compiled with `lake.sh env lean`, exit 0.
### Proofs and coefficients
Common route (the records' recipe): the section formula of the page product (`literalPageProduct_right_section` for
N23b/N23d, `literalPageProduct_left_section` for N23c/N23e with sign `(-1)^{b·2} = +1`) turns the product into
`H².map f` of the target class, `f` the pairing with the source section `s_b = s_b⁻¹(1)`; over `B°` that pairing covers an
equivariant coefficient map `φ` of the regular markings (`*Section_marking`, from `regularStalk_sheafCup`, and for N23b
from F1); `cutTopComparison_restriction_natural` (fixed-cut coefficient naturality) and `nativeCoinvariantMarking` turn
the target comparison of `f(t_i)` into the coefficient class of `φ`; the lattice factor of `φ` is an exterior
computation (`decide` on the determinant coordinates in the basis `γ, u, w, δ` = `x₀, x₁, x₂, x₃`). The source sections
restrict to `12γ`, `2q` (`q = uw + 6γδ`), `2γuw` (`sourceSection_invariant`, the landed invariant markings); target
coordinates are `δ`, `z_(γδ) + 6 z_(uw)` and the volume coordinate.
- N23b `t₀a₂ = 24 t₂`: near each regular point a section of `F₀ = ℤ` is a constant `k` and
  `sheafCup_constantBaseUnit_two` gives `μ(k, s₂) = k • s₂`, so `φ(m) = ⟨m⟩ • 2q`; `[2q] = 2(6 + 6·1)[γδ] = 24[γδ]`.
  The degree-zero normalisation is read through `zeroRegularMarkedIso` (`⟨1⟩ = 1`); `constantBaseUnit_one` enters only
  through F1.
- N23c `a₁t₁ = 12 t₂`: `φ(w) = 12γ ∧ w`; `12γ ∧ δ = 12γδ` (coordinate 12), `γ ∧ γ = 0`, `γu`, `γw` have coordinate 0.
- N23e `a₂t₂ = 2 t₄`: `φ(w) = 2q ∧ w`; `uw ∧ γδ = +γuwδ`, `6γδ ∧ uw = +6γuwδ` (two transpositions each), so the volume
  coordinate is `2(z_(γδ) + 6 z_(uw))`.
- N23d `t₁a₃ = −2 t₄`: `φ(w) = w ∧ 2γuw`; `δ ∧ γuw = −γuwδ` (three transpositions), the other basis vectors give 0;
  the exterior-pairing minus is retained. The Čech factor `(−1)^{bc}` is `+1` throughout.
None of the old-B values (24, −12, +2, 2) appears: the A-normalised values 24, 12, −2, 2 come out of `decide` directly.
### Helpers added (all `private`, docstringed, in the destination file)
Shared: `sheafHom_comp_apply`, `restriction_map_apply`, `regularMarkedIso_succ`, `stalkComparisonData_hom_value`,
`regularComparisonData_stalkMap`, `germ_restriction_eq`, `regular_germ_eq`, `regular_germ_eq'`,
`targetComparison_map_coordinate`, `pageProduct_coefficient`, `sourceSection_invariant`, `tlc_zero`, `tlc_two`.
N23b: `rightSectionMorphism_apply`, `zeroCup`, `zeroCup_apply`, `zeroCup_equivariant`, `zeroSection_marking`,
`zeroTwo_lattice`. N23c: `torusCoefficientEquiv_smul`, `torusCup_smul`, `leftCup`, `leftCup_apply`,
`leftCup_equivariant`, `leftSectionMorphism_apply`, `leftSection_marking`, `tlc_one`, `wedgeE`, `wedgeE_apply`,
`wedgeE_cw`, `markedTorusEvaluation_leftCup`, `expand_one`, `functional_expand_one`, `twoFunctional`,
`twoFunctional_apply`, `coefficient_leftOneOne`, `leftOneOne_lattice`. N23e: `expand_two`, `functional_expand_two`,
`tlc_four`, `fourFunctional`, `fourFunctional_apply`, `coefficient_leftTwoTwo`, `leftTwoTwo_lattice`. N23d:
`rightCup`, `rightCup_apply`, `rightCup_equivariant`, `rightSection_marking`, `markedTorusEvaluation_rightCup`,
`invariantThree_vector`, `invariantThree_marked'`, `coefficient_rightOneThree`, `rightOneThree_lattice`. None is
needed by a public statement; nothing was published. The previous seat's private helpers (`exG/exQ/exH`, `cw`,
`detCoord_*`, `invariant*_marked`, `markedTorusEvaluation_eq`, `torusCoefficientEquiv_eq_exterior`,
`germ_restrictionGlobalEquiv`, `pageTwoTermEquivLeray_sourcePageClass`, `equiv₀_sourceLerayCoordinate_symm`,
`regularRestriction_sourceSection`) are reused.
### Returns
None.
### Checks
- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: `Build completed successfully
  (10396 jobs).` every `#print axioms` line of the gate build within `[propext, Classical.choice, Quot.sound]` (subsets included), 0 `sorryAx` (48 constants depend on no
  axiom); no `sorryAx`. New lines: the four `_geometric` outputs, each `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9885 jobs).`
- Isolation greps 0/0/0; no `sorry/axiom/opaque/native_decide/maxHeartbeats` added; `python3 scripts/lib_stock_census.py
  --check`: `ratchet PASS: 38 <= baseline 1648`.
- Mechanical statement check: `git diff --numstat 71c8799c9` — additions only (ForwardProducts 949/0, AxiomAudit 12/0,
  reports); no landed statement changed.
- Closure: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944 constants, 0 from modules with prefix
  Hopf` (unchanged; no consumer in the closure uses these outputs yet).
### Ledger items
- Each record also lists three further outputs (`rightZeroTwoCoefficient`/`leftOneOneCoefficient`/
  `rightOneThreeCoefficient`/`leftTwoTwoCoefficient`, the conditional `*_cup_*` theorems with an `N09c`/`N09d`
  hypothesis, and the `*Coefficient_coordinate` theorems); per the brief only the geometric product was landed. The
  recorded representations of three of the coefficient maps contain a `(by sorry)` hole for `QuotientAddGroup.map`'s
  well-definedness, which a landing seat must fill. The consumer `firstScalarRelation_geometric` (N25) needs only the
  geometric outputs.
- `sheafHom_comp_apply`, `restriction_map_apply`, `stalkComparisonData_hom_value`, `germ_restriction_eq`,
  `leftSectionMorphism_apply`, `rightSectionMorphism_apply` are generic (Lib-grade: `OpenRestriction`,
  `PrincipalCoverLocalSystem/Comparison`, `Cohomology/SurfacePairing`); `targetComparison_map_coordinate` and
  `pageProduct_coefficient` are the reusable fixed-cut transport for any further mixed product; all kept private.
- A public value lemma for `zeroRegularMarkedIso` (`⟨m₀(s)_e⟩` = section value) would let other files avoid unfolding
  the private degree-zero comparison data (done here by `show`, definitional).
### Deviations of form
- Imports added to `ForwardProducts.lean`: `Center.Native.ForwardTargets` (the recorded signature types
  `nativeTopComparison`, `nativeH2Family`, `targetPageClass`), `Lib.Topology.Sheaves.Cohomology.CutPairing` (recorded
  proposed predecessor), `Lib.CategoryTheory.Sites.Leray.SingularCupUnit` (recorded direct-A unit supplier).
- The recorded signatures contain trailing spaces and whitespace-only lines; they are kept byte-exact, so
  `git diff --check` reports trailing whitespace on those 12 lines only.
- Docstrings added to the four public theorems (records have none); module docstring extended in the last record commit.
- Scratch under `/home/goblin/.claude/jobs/06995e68/tmp/stage6-direct-A-N23bcde/` (coordinator's instruction).
### Simpler mathematics
All four products are one theorem: "pairing with a global section whose regular stalk value is an invariant `a` acts
on the fixed-cut target coordinates by the lattice factor of `w ↦ a ∧ w`" (`pageProduct_coefficient` + the two
`*Section_marking` lemmas), plus a finite exterior computation. Recording the mixed products as that single statement
with the four numeric factors as `decide` facts would replace four records (and their conditional/coefficient-map
companions) by one; no change to the mathematics of the paper is suggested.
