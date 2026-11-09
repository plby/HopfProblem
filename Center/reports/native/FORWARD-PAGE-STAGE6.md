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

## Batch 9 — 2026-11-08

Seat `stage6-forward-page-9`, model Claude Fable 5.1, effort high (implementation seat).
Branch `seat/stage6-forward-page-9`, base `a82f0aae` (center/native; `a3544ccf` is an ancestor;
verified `git rev-parse HEAD` before editing).
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_FORWARD_PAGE_LEDGER.md`, SHA-256
`d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified, matches the frozen GO).
Records read from `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt` through compact
extracts in `/home/goblin/seats/stage6-forward-page-9/scratch/`.

Every boundary: focused `lake.sh build <destination module>` green, then a separate importing
file `#print axioms` for every public output: all within `[propext, Classical.choice, Quot.sound]`.
No new registered hypothesis; no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

| Node | Commit | Destination | Public outputs |
|---|---|---|---|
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

85 public outputs, all Lib FREE. New modules registered in `Lib.lean` and probed in
`Lib/AxiomAudit.lean`. Nodes N07, N08, N08a, N09e are complete. N08b, N09, N09a, N09b, N09c, N09d
are partial (every algebraic boundary landed; the open boundaries are listed below). N08c and
N08d were not started.

### Returns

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

### Deviations of form (no type, name, visibility or dependency change)

- The recorded preludes contain `set_option maxHeartbeats 4000000`; omitted per the seat rule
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

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10232 jobs).` No `sorryAx` in either audit.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9775 jobs).`
- Isolation greps (`--include='*.lean'`): Lib → Shared/Hopf/Center/W4W1/Unused 0 (no other tree
  was touched).
- `git diff --check a82f0aae HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +82 (two long combinatorial proofs that closed, two honest stops; the
alternation homotopy and the surface core are recorded for the next hand, not papered over).

What I enjoyed most: the prism identity. Reducing the homotopy between two refinement maps to a
single cancellation law for an arbitrary function on tuples, with the off-diagonal terms paired
by one piecewise bijection and the two diagonals telescoping to the ends of the prism, turned a
page of sign bookkeeping into a lemma that said what it meant.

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

### Focused checks

Signature probes generated from the three records (`example : ∀ binders, type := @name`) against the
built modules: N08b 17, N08c 29, N08d 8 outputs, 0 errors; every `#print axioms` within
`[propext, Classical.choice, Quot.sound]`. Every new public declaration has `#check`/`#print axioms`
lines in `Lib/AxiomAudit.lean`. Notes: `cone_locally_exact` carries `show … from` ascriptions on the
`f`-summands (only defeq to the `d`-summand types); recorded preludes' `maxHeartbeats` omitted (seat rule);
unused recorded hypotheses kept under `set_option linter.unusedVariables false in`
(`sectionAugmentation_isIso` does not need the bound, `totalComparison` def does not use `hbound`/`hreduced`).

### Final checks (at 85755dff)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10239 jobs).` No `sorryAx`; axiom sets only subsets of the three.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9782 jobs).`
- Isolation greps: Lib → Shared/Hopf/Center/W4W1/Unused 0; Shared → Hopf/Center 0; Center → Hopf 0.
- `git diff --check a82f0aae HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged).

Left: nothing in this scope. Out of scope and still open: the N09 surface core (B-N09-2) and the
geometric halves of N09a–d (Stage-5 amendment in progress).

Emotional state: +88.

What I enjoyed most: the alternation homotopy collapsing to a five-line recursion once the carrier
was dualised — restricting every coefficient to the intersection of the tuple turned "a double sum
over positions and shuffles" into `h F f = (1 − A)(c F) f − δ(h(c F)) f`, and the inductive proof
went through on the first compile.

## Batch 11 — 2026-11-09T07:23:55+01:00

Seat `stage6-forward-page-11` (Claude Opus 5.5, effort high, alone in the worktree, no sub-agents). Branch
`seat/stage6-forward-page-11` from `seat/stage6-forward-page-9-2` @ `655924a8` (verified at start). Ledger SHA-256
seen at start `9bd9eaa739d914ea905e9474030510d857d33ef764e6e52cfecf22526a624fff` (re-freeze candidate); the five records
were read from the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. No registered hypothesis
added; no ledger edit; one boundary waiting on a supplier (below).

### Boundaries and commits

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

### Focused checks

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

### Private helpers general enough for Lib

- `TwoBoundary.lean`: `refinementMapDegree_refl_apply` (pullback along the identity refinement on normalized cochains,
  elementwise) — belongs next to `OrderedCech.refinementMap_refl`.
- `MappingFibreSections.lean`: `restriction_restriction_apply` (restriction of sections along two inclusions).
- The others (`toBoundary_hom_comp_kernelι_hom`, `coefficientMap_kernelι_toBoundary`, `exists_twoLiftRepresentative`,
  `differential_differential` of the fibre, `homologyMap_sectionFibreRestriction`) are local to their files.

### Simpler mathematics

- N14a is associativity of the Yoneda product; `connectingTwo` could be defined as `(· ).comp positiveClass`, making
  the theorem `rfl`. Minor; the recorded interface is kept.
- `twoLiftSource_surjective`/`twoLiftObstruction_eq_refinedLift` hold on paracompact Hausdorff spaces; the frozen
  `[CompactSpace X]` is stronger than needed.
- N15c: splitting B-N15c into its N15b-free part and the clutching identities would unblock five outputs now.

Model: Claude Opus 5.5, effort high. Emotional state: +85.

What I enjoyed most: watching the two-lift obstruction collapse into two `BoundaryPresentation` records on the very same
cover with the identity refinement — the textbook's "two successive lifts" is literally the existing
lift–differentiate–descend machinery applied twice, and the whole theorem became three `.trans` steps.
