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
- `git diff --check a82f0aae HEAD`: clean. `python3 scripts/lib_stock_census.py --check`:
  `ratchet PASS: 38 <= baseline 1648`.
- Closure line: `closure of Center.Native.mathoverflow_1973_of_native_realization: 118944
  constants, 0 from modules with prefix Hopf` (unchanged, as expected).

Emotional state: +85 (the all-open comparison collapsed onto landed machinery; N18a was the
satisfying one).
