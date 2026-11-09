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
