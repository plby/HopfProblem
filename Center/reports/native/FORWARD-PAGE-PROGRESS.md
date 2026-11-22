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
# Forward-page Stage 6 — batch 8 progress
Branch `seat/stage6-forward-page-8`, base `a66e9181` (center/native; the handoff block names
`a3544ccf` as the branch start, the worktree was created at `a66e9181` which contains it).
Order: N04, N04a, N04b, N04c, N04d, N05, N03e, N05a, N05b (one commit per node). Destination
`Center/Native/ForwardStalks.lean` (new), plus `Center/Native/ForwardPageGeometry.lean` for the
first half of N03e. A node listed under Done without a hash is the commit that carries that line.
- N04: 7927cd07 — `Center/Native/ForwardStalks.lean` created with the 25 recorded outputs;
  registered in `Center.lean`, probed in `Center/Proof/AxiomAudit.lean`.
- N04a: de0684c4 — 14 outputs appended to `Center/Native/ForwardStalks.lean`.
- N04b: 88f39015 — `finitePullback_kernel`, `finiteSpecialization_kernel`.
- N04c: 1e50c6df — the cokernel orders.
- N04d: d64e8e9d — the common-line intersections and `finiteCommonGenerator`.
- N05: fe20345d — the cusp evaluation.
- N03e, boundary B-N03e-1: b617cf95 — `directImage_isZero_above_four` appended to
  `Center/Native/ForwardPageGeometry.lean` (import `Lib.Topology.Sheaves.StalkwiseSectionRange`).
- N03e, boundary B-N03e-2: bf97dca2 — `directImage_isZero_above_four_of_evaluation`,
  `literalFibre_isZero_of_model`.
- N05a: fb01aa3f — `cuspPullback_bijective`, `cuspSpecialization`, `cuspSpecialization_bijective`.
- N05b: c746070e — `cuspUnit_square`, `cuspMarkedUnit_square`, `cuspMarkedUnit_all_degrees`.
- final gate green (comprehensive build 10227 jobs, chain 9768 jobs, closure 118944 / 0), receipt
  section "Batch 8 — 2026-11-09" in Center/reports/native/FORWARD-PAGE-STAGE6.md
- nothing — batch 8 complete
- none so far. N05a/N05b take their cusp-fibre inputs (`Cusp_N39`, `Cusp_N50_N52`) as explicit
  binders; their records list no cusp-fibre declaration among the suppliers, so no supplier wait
  arises.
- The recorded prelude carries `set_option maxHeartbeats 4000000`; omitted per the seat rule.
- Recorded bodies are kept; `letI` becomes `have` inside theorem proofs. The glued space already
  carries the global instance `CuspCapData.t2Space`, so in `literalFibreNeighborhoodGermPositive`
  the recorded local `T2Space` instance is dead and `C1` is unreferenced; `linter.unusedVariables`
  is disabled for that declaration (and for `fibreModelPullback`, `literalFibreNeighborhoodGermZero`,
  whose recorded signatures do not use `C1`).
- Two imports beyond the recorded ones, for proofs only:
  `Lib.Topology.Sheaves.FiniteClosedPushforward.Composition` (functoriality of the closed-finite
  pullback) and `Lib.Topology.Sheaves.ConstantCohomologyNaturality` (`sectionValue_pushforwardHom`).
- N04 open proofs (Stage 5 `sorry`): `literalFibreEvaluationZero_bijective` (fibre connected by
  C1, so the unit `ℤ → ℤ(f⁻¹(y))` is bijective), `fibreModelPullback_bijective` (pullback along a
  homeomorphism has the pullback along the inverse as two-sided inverse; the identity case is the
  canonical map `A_X ⟶ (𝟙 X)_* A_X`, bijective on every open by section values),
  `literalFibreEvaluationZero_germ` (the section on `f⁻¹(U)` is `u(t)` for a locally constant `t` on
  `U` since the unit `u : ℤ_B ⟶ f_* ℤ_X` is an isomorphism; both sides are the constant class of
  `t(y)`, compared through the neighbourhood comparison in degree zero,
  `neighborhoodCohomologyEquiv_zero_eq`).
- N04a open proofs (Stage 5 `sorry`): the invariance of `markedSpecialization` (`π ∘ g⁻¹ = π`,
  so `g • π^* x = (π ∘ g⁻¹)^* x = π^* x` by functoriality of singular pullback), and
  `modelSingularEvaluationZero_bijective` (the model fibre is path connected: connected as the
  fibre, locally path connected as locally contractible; a singular `0`-cocycle is constant, its
  values at two points agreeing by the coboundary condition on the `1`-simplex of a path, so the
  constant `0`-cochains represent `H⁰_sing(S; ℤ)` faithfully — `constantClass_bijective`).
# Forward-page Stage 6 — batch 9 progress
Branch `seat/stage6-forward-page-9`, base `a82f0aae` (center/native; `a3544ccf` is an ancestor).
Ledger SHA-256 `d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at start).
Order: N07, N08, N08a, N08b, N08c, N08d, N09, N09a, N09b, N09c, N09d, N09e (one commit per node). A
node listed under Done without a hash is the commit that carries that line.
- N07: 9de57ae5 — `Lib/Topology/Sheaves/FiniteSupport/Cohomology.lean` (new),
  `Lib/Topology/Sheaves/StalkwiseSectionRange.lean` (appended)
- N08: d92515f1 — `Lib/Topology/Sheaves/Cohomology/Cech/SheafificationComparison.lean` (new),
  `Lib/Topology/Sheaves/OpenRestriction/Cohomology.lean` (appended)
- N08a: 221acfa3 — `Lib/Topology/Sheaves/Cohomology/Cech/FullRefinement.lean`, `FullNormalization.lean` (both new)
- N09e: `Lib/Topology/Sheaves/Cohomology/CoveringDimension.lean` (appended)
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
- nothing further in this batch is reachable without the two blocked inputs (the algebraic boundaries, which
  depend only on B-N07-1 and B-N09-1); N08b remainder (see Blocked)
  them N08c, N08d: all three need the chain homotopy between the
- RESOLVED 2026-11-09 by seat stage6-forward-page-9-2 (see continuation block below) for N08b, N08c,
  N08d. Original note: N08b `toOrdered_quasiIso`, `toOrderedRefinementHomotopy`, `toOrdered_refinement_homology`, and with
  identity of the full Čech complex and the alternation projector (Stacks 01FG, Godement II.5.2;
  the explicit formula is a double sum over positions and shuffles, whose verification both sources
  omit). The statements are correct; the inhabitant is a large self-contained formalisation, not a
  mismatch. `OrderedCech.refinementMap` is built from `alternatingEvaluation`, so the square with
  `toOrdered` commutes only up to exactly this homotopy.
- N09 B-N09-2 `SurfaceTop.lean`, and with it B-N09a-2, B-N09b-2, B-N09c-3, B-N09d-3: closed by
  the 2026-11-09 Stage-5 amendment "SurfaceCore adjacency as data" (frozen `fa253334…`); the
  geometric boundaries are taken over by seat `stage6-forward-page-N09-geometry`, see the block
  "N09 geometry" below for what landed and what is returned.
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

# Forward-page Stage 6 — batch 10 progress (2026-11-09T03:25:03+01:00)

Branch `seat/stage6-forward-page-10`, base `f68e5459` (center/native; `git rev-parse HEAD` verified
before editing). Ledger SHA-256 at start
`8b71c820fc89c4fab7e221f3e7b1349984d6961313de82b641bbc9ecebb670bf` (the Stage-5 amendment of
N09–N09d; not the frozen `d3bba007…`); each of the ten record extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt` was checked to occur verbatim, once,
in that ledger. Model Claude Opus 5.5, effort high.

Order: N10, N10a, N10b, N12, N12a, N12b, N13, N13a, N13b, N13c (one commit per node). A node
listed under Done without a hash is the commit that carries that line.

## Done
- N10: 1397a185 (`Center/Native/ForwardSections.lean`, new)
- N10a: a42b26b3 (same file)
- N10b: ef1bd989 (same file)
- N12, boundary B-N12-1: ee967a58 (`Lib/RepresentationTheory/ParabolicCocycles.lean`, new)
- N12a: 86acf472 (same file)
- N12b: 73e2e01f (`ParabolicCocycles.lean`; `Lib/Topology/Sheaves/Cohomology/Parabolic.lean`, new, its B-N12b-2 part)
- N13: aec291d5 (`Center/Native/ForwardMiddle.lean`, new)
- N13a: 90f022b7 (`Center/Native/LatticeTableHigher.lean`, appended)
- N13b: c35ef343 (same file)
- N13c: 29e425a6 (`Center/Native/ForwardMiddleColumn.lean`, new)
- final gate green, receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` § Batch 10

## In progress
- nothing — batch 10 complete except the returned boundary

## Next
- N12 boundary B-N12-2 after its Stage 1–3 decomposition (outside this seat)

## Blocked
- N12, boundary B-N12-2 (`TopCat.Sheaf.Parabolic.*`, `Lib/Topology/Sheaves/Cohomology/Parabolic.lean`):
  returned to Stages 1–3 — the local-system cocycle map by continuation of primitives, the
  local vanishing of `H¹(D_i, j_* L)`, the Čech gluing inverse, and an inhabitant of
  `ThreePunctureMarking` (simply connected `F₂`-cover of the regular locus) are not decomposed
  in the textbook nor landed (receipt § Batch 10, Returns). N13c does not depend on it.

## Notes
- Signature probes: every recorded `production_declaration` is restated under a fresh name in a
  scratch file and compared by `type_of% @probe = type_of% @name := rfl`.
- N10: `regularOpen_complement` and `finiteBasePoint_injective` come from
  `Center.Native.CharacterSection.{regularOpen_complement, exceptionalValues_distinct}`
  (`finiteBasePoint j = finiteValue j` by `rfl`); `nearbyGlobalCoordinate_unit` from Lib's
  `nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app`; regular stalk units are isomorphisms by
  `nearbyStalkUnit_isIso_of_mem`. Imports beyond the recorded set (landed modules):
  `Center.Native.CharacterSection`, `Lib.Topology.Sheaves.FiniteComplementExtension`,
  `Lib.Topology.Sheaves.OpenRestriction.StalkCriterion`.
- N10a: `regularRestriction_range` is the stalkwise lifting criterion for the monomorphism `ρ_b`
  (`TopCat.Presheaf.globalSection_mem_range_iff_stalkwise`, `mono_of_stalk_mono`) applied to the
  nearby section with coordinate `n`; its `hpoints` binder is not needed (kept as recorded,
  `linter.unusedVariables` off for that declaration), and likewise `N04b_N05a` in
  `nearbyIntegerGerm_mem_range`.
- N10b: `sourceCoordinate` is `AddEquiv.ofBijective` of `x ↦ R_b x / k_b` (additive and bijective by
  the divisibility of every value, from the recorded image); the recorded bodies of
  `sourceLerayCoordinate`, `sourcePageClass`, `sectionsAtZero` are used verbatim.
- N12b: crossed cocycles on `F(a₁, a₂)` with prescribed generator values are built through the
  section `FreeGroup.lift (aᵢ ↦ (vᵢ, aᵢ))` into `Multiplicative M ⋊ Π` (`generatorCocycle`), and are
  determined by those values (`cocycle_ext`, `FreeGroup.induction_on`). The normalization is
  `QuotientAddGroup.lift` of `z ↦ [z(a₁) - (S₁ - 1) m]` with a chosen primitive; helpers used inside
  exposed definitions are public (`multiplicativeAction`, `generatorLift`, `generatorCocycle`,
  `peripheralPrimitive`, `NormalizedQuotient`, `normalizationHom`, `inverseRepresentativeHom`, and
  their lemmas). Import beyond the recorded set: `Mathlib.GroupTheory.SemidirectProduct`.
  `Parabolic.lean` is created by its B-N12b-2 part; the recorded `open CategoryTheory …` /
  `open scoped ContinuousMap` of its prelude need the B-N12-2 imports and are added with them.
- N13: `fullFiniteCokernelCoordinate_value` through Lib's
  `globalSectionsEquivOfStalkwiseSkyscraperBiprod_apply` (the recorded body unfolds to it) and the
  stalk value `germ_{p_j}(Q x) = coord(x) • [g_b]`; surjectivity by the Chinese remainder
  calculation `∀ p : ℤ/3 × ℤ/4, ∃ n < 12` (`decide`). `finiteCokernelModelEquiv_generator` is
  computed pointwise (`cokernel.π_desc_apply` twice). Imports beyond the recorded set:
  `Lib.Topology.Sheaves.FiniteSupport.SkyscraperReconstruction`, `Mathlib.Data.ZMod.QuotientGroup`.
- N13c: `b = 0` from `degreeZeroUnit_isIso` and `H¹(B; ℤ) = 0` (constant-sheaf = singular
  cohomology on the locally contractible metrizable base, `uliftIntCohomology_subsingleton_of_
  projective_of_homology` with `H₀` free and `baseHomologyOne_subsingleton`); `b = 1, 2` from
  Lib's `subsingleton_hOne_iff_globalSections_surjective` on `0 → F_b → j_* L_b → Q_b → 0`, the
  recorded `N12_one`/`N12_two` with `normalizationEquiv`, and `A_b ≤ D_b` from N13a/N13b. Imports
  beyond the recorded set: `Center.Native.BaseCohomology`,
  `Lib.Topology.Sheaves.Cohomology.ShortExactDegreeOne`, `…SingularCochainSheaf.Vanishing`,
  `…SingularCochains.Vanishing`, `…SingularHomology.HomotopyInvariance`.
# N09 geometry — 2026-11-09T04:25:07+01:00
Seat `stage6-forward-page-N09-geometry` (Claude Opus 5.5, effort high), branch
`seat/stage6-forward-page-N09-geometry`, base `9fdf500c` (center/native, verified). Ledger SHA-256
`fa25333439713767eecd3989e0bc83b230470562ee3db163fa0d3b231fa3a8a8` (verified at start; records
N09–N09d read from the live ledger). Order: the reviewer's corrected 7-step worklist. Receipt:
`FORWARD-PAGE-STAGE6.md`, section "N09 geometry".
- B-N09a-1r: 824b9529 — `SurfaceCoinvariants.lean` appended: `cellularTopRetwist`,
  `cellularTopRetwist_mk`, `topQuotientSum_retwist`
- C2 landed restatement: 84e4f5dd — binder `N09_naturality` → `hξ` in `topComparison_natural`
  (41 landed certificates + 3 new rechecked after the rename)
- B-N09-2 (structure + crossings): cf1c9172 — `SurfaceTop.lean` new, registered in `Lib.lean`:
  `triangleIncidence`, `simplexCentre`, `SurfaceCore` (+ 24 generated outputs), `coreFaceCentre`,
  `coreEdgeCentre`, `dualSource`, `dualTarget`, `dualIncidence`, `dualCrossing`,
  `dualCrossing_midpoint`, `dualCrossing_halves`
- B-N09-2 (tree paths + labels): 5ec34a5c — `dualTreePaths`, `dualLoop`, `dualLabel`,
  `dualLabel_lift_endpoint` (public helpers `dualGraph`, `dualRoot`, `exists_dualParent`,
  `dualTreePathAux` appear in the exposed body of `dualTreePaths`)
- B-N09a-2: d168873f `dualLabel_path_change`; 35b7cebb `dualTreeLabel_connected`; 2cbbb5e5
  `dualTreeLabel_generates`, `geometricTopQuotientSum_bijective` (B-N09a-2 complete)
- B-N09c-3 (partial): f086c506 — `principalCoefficientMap`, `principalCoefficientMap_value`
- the returned boundaries below, after their Stage-5 decision
## Blocked (returned, see the receipt "Returns")
- B-N09-2 step 3: `relativeCellularComparison`, `orientedDiscClass`,
  `relativeCellularComparison_orientedDisc` — Stage 5: the records supply no input for the
  skeletal relative-cohomology / excision / compact-support computation and Lib/Mathlib have no
  relative sheaf cohomology; the missing FREE statements are listed in the receipt
- B-N09b-2: `geometricTopComparison` (literal body applies `relativeCellularComparison`),
  `geometricTopComparison_independent` (also needs it), `coreOrientation` — Stage 5: an
  orientation (`ManifoldOrientation.Orientation U 2`, local singular homology generators) from the
  core needs local homology of the triangulated interior, which no record or Lib supplies
- B-N09c-3 remainder: `relativeCellularComparison_natural`, `geometricTopComparison_natural`,
  `geometricTopComparison_restriction_natural`, `geometricTopComparison_leftPairing` — wait on the
  above
- B-N09d-3: `geometricTopComparison_rightPairing` — waits on the above

# Batch 13 — 2026-11-09T05:28:10+01:00

Seat `stage6-forward-page-13` (Claude Opus 5.5, effort high). Branch `seat/stage6-forward-page-13`,
base `61845e14` (center/native; verified). Ledger SHA-256
`fa25333439713767eecd3989e0bc83b230470562ee3db163fa0d3b231fa3a8a8` (verified at start). Records:
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. Order: N19, N20, N20a, N20b, N20c,
N06b (one commit per node). A node listed under Done without a hash is the commit carrying the line.

## Done
- N19: da47c0e5 (`Lib/AlgebraicTopology/SingularCochains/CapProduct/Cup.lean`, appended; 10 outputs)
- N20: 330ca0a5 (`Lib/AlgebraicTopology/SingularCochains/TorusCup.lean`, `…/CoefficientIso.lean`, new; 5 outputs)
- N20b: 7de291ad (`Lib/AlgebraicTopology/SingularCochains/TorusCupProduct.lean`, `Lib/AlgebraicTopology/SingularCohomology/Torus.lean`, new; 12 outputs)
- N20c: d786088d (`Lib/AlgebraicTopology/SingularCochains/TorusEvaluation.lean`, new; 11 outputs)
- N06b: 138c1a53, 6 of 9 outputs (`Center/Native/ForwardTorusMarking.lean`, new): torusCoefficientEquiv,
  markedExteriorCohomology, markedTorusEvaluation, markedTorusEvaluation_cup,
  markedTorusEvaluation_subtorus, markedTorusVector

## In progress
- nothing — batch 13 complete (final gate green; receipt in FORWARD-PAGE-STAGE6.md)

## Next
- N19a–c (waiting on N18b), Stage-5 decisions on the returns below

## Blocked (returned, see the receipt "Returns")
- N06b `markedTorusEvaluation_coordinates_1/_2/_3`: false as typed — the determinant
  coordinates are indexed by the Pascal enumeration of the coordinate subtori (reverse
  lexicographic), the right-hand sides by the lexicographic `coordinateH1Equiv` /
  `coordinateTorusH2Coordinates` / `coordinateTorusH3Coordinates`; formal disproof of `_1` in
  the receipt. Returned to Stage 5.
- N20a (generic finite-CW Künneth): not implemented; its only consumer N20b is proved without it
  (census rank 2). Returned for the dependency amendment / owner decision.

## Notes
- Signature probes are generated mechanically from the records' `production_declaration`
  strings (`example : ∀ binders, type := @name`) in a separate importing scratch file.
- The recorded `set_option maxHeartbeats 4000000` is omitted (seat rule).
- N20a (`Kunneth.crossProduct_bijective`, generic finite-CW Künneth, Hatcher 3.15) is not used by
  the N20b proof: N20b/N20c are obtained by transport of the landed torus ring
  (`SingularIntegralCohomology.gradedMarking`, `IntegralRing`), as in census rank 2. N20a was
  returned, not implemented (see Blocked).
# Forward-page Stage 6 — batch 9 continuation progress (2026-11-09T02:34:54+01:00)
Branch `seat/stage6-forward-page-9-2` from `seat/stage6-forward-page-9` @ `4939216e` (base `a82f0aae`).
Scope: N08b remainder, N08c, N08d. A line under Done without a hash is the commit that carries it.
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
- nothing — scope complete
- out of scope here: N09 B-N09-2 and the geometric halves of N09a–d (Stage-5 amendment)
- none in this scope
# Forward-page Stage 6 — Batch 14-prep — 2026-11-09T06:02:40+01:00
Branch `seat/stage6-forward-page-14`, base `c99b8cde` (seat/stage6-forward-page-13; verified at
start). Ledger SHA-256 seen at start
`e9440bb89255115a933d4b9a8f9635350f059d30624aa9fc8bc180015e1d44d3` (the N12/N13c/N08 amendment is
in progress); the five records were compared with the extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`: N24, N18b, N22, N22b identical; N26
differs only in the instantiated consumer contexts (the `N12_one`/`N12_two` binders of the
consumer example), not in its public signatures. Order: N24, N26, N18b, N22, N22b (one commit per
node). A node listed under Done without a hash is the commit that carries that line.
- N24: f9dca114 (`Lib/Algebra/Ring/Int/Cancellation.lean`)
- N26: 4b31dc3b (`Lib/Algebra/Homology/SpectralObject/ThreeColumn.lean`)
- N18b: 2ee791f3 (`Lib/CategoryTheory/Sites/Leray/SingularComparison.lean`)
- N22: 3c373450 (`Center/Native/ForwardClutching.lean`, new; registered in `Center.lean`,
  probed in `Center/Proof/AxiomAudit.lean`)
- N22b: 78e81a96 (same file)
- final gate green (10287 jobs; chain 9814 jobs; closure 118944 / 0), receipt section
  "Batch 14-prep" in `Center/reports/native/FORWARD-PAGE-STAGE6.md`
- nothing — batch 14-prep complete
- N19a–c, N22a, N22c and later nodes (outside this seat)
- none so far
- N26 imports additionally `Lib.Algebra.Homology.SpectralObject.FirstQuadrantTotal` and
  `…FinitePageStabilization` (landed; the finite filtration and the late-page stabilisation).
  `pageThreeZeroIsoKernel`/`pageThreeTwoIsoCokernel` elaborate, as recorded, at universe `0`
  (the `kernel`/`cokernel` instances); the two criteria are universe polymorphic and are proved
  through exactness of page two (private `pageThree_zero_isZero_iff_mono`, `…_two_isZero_iff_epi`)
  rather than through the universe-`0` isomorphisms. The iteration from page three to the stable
  page is the auxiliary `threeColumnPageThreeIsoStable.go` (`let rec`); its zero differentials are
  proved inline because the recorded `@[expose]` context forbids private helpers in a definition
  body. `hcolumns` is unused in `pageThreeZeroIsoKernel` (kept as recorded, linter off there).
- N18b: recorded bodies kept (`ForwardPageInterfaceCheck.` → `_root_.`). Imports additionally
  `…Cech.FullRefinement`, `…SingularCochainSheaf.AllOpenComparison`, `…InjectiveComparison`
  (the recorded proposed imports, now landed) and `Lib.CategoryTheory.Sites.Leray.ResolutionTransgression`
  (`pushedResolution`). The refinement squares are `FullCech.refine_coefficientMap`; the two
  quasi-isomorphisms are N17 `comparisonOnOpen_homology_isIso` and N18a
  `sectionsComparison_isIso` on `f⁻¹U`, by definitional unfolding of evaluation and pushforward.
- N22: recorded bodies kept; the open obligation of `capCharacterAdd` (the relations `e_w`, `e_δ`
  have first coordinate `0`) is `AddSubgroup.closure_le`. Imports `Center.Native.ToricClosed`,
  `…ForwardPageGeometry`, `Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup`
  (`integralCohomology`) and `…H1Character` (`h1ClassOfPi1`), as recorded.
- N22b: the record names `B-N22a` as the previous boundary of the same file; N22a is not in this
  batch and none of its outputs is used, so N22b is appended directly after N22. The four
  theorems rest on one private group lemma `sub_eq_mul_of_eqOn_ker` (two characters agreeing on
  `ker θ` and differing by `c` on `μ` with `θ μ = 1` differ by `c θ`) and the private
  `marked_overlap_hypotheses` (kernel, meridian and period from the marked data, via
  `deckCharacter_dTrans`, `capCharacter_quotient`, `deckCharacter_meridianRelator`); the
  cohomology forms use `h1ClassOfPi1_naturality`, `h1_ext_loops`, `h1ClassOfPi1_loop`.
# Forward-page Stage 6 — Batch 12b — 2026-11-09T07:03:26+01:00
Branch `seat/stage6-forward-page-12b`, base `63643ab2` (center/native; verified at start). Ledger SHA-256 seen at
start `dbce6872f4ad43c5135e7b9442c8bf837dbbbb3e0e126ed33a4c3a9c753044d4`; records taken from the extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. Order: N18c, N19a, N19b, N19c (one commit per
boundary). A line under Done without a hash is the commit that carries it.
## Done
- N18c (B-N18c, `Lib/CategoryTheory/Sites/Leray/SingularComparison.lean` appended, 8/8 outputs): 32e00628
- N19a B-N19a-1 (`Lib/CategoryTheory/Sites/Leray/SingularCechCup.lean`, new, 7/7): 404bdc97
- N19a B-N19a-2 (`Lib/CategoryTheory/Sites/Leray/SignedCechCup.lean`, new, 1/1) — N19a complete (8/8): fc6fae1e
- N19b B-N19b-1 (`SingularCechCup.lean` appended, 2/2: the Čech and singular Leibniz rules): a5b3a2b1
- N19b B-N19b-2 (`Lib/CategoryTheory/Sites/Leray/SingularCup.lean`, new, 7/7) — N19b complete (9/9): df1fe21c
- N19c B-N19c-1 (`SingularCechCup.lean` appended, 6/6 recorded outputs + public `sheafCup_existsUnique`, see Notes): 369d1c0a
- N19c B-N19c-2 (`SingularCup.lean` appended, 10/10) — N19c complete (16/16): 72214c08
- final gate run; receipt section "Batch 12b" in `Center/reports/native/FORWARD-PAGE-STAGE6.md`
## In progress
- nothing — scope complete
## Next
- coordinator: merge center/native (instance-name fix) and rerun `lake.sh build Lib … Lib.AxiomAudit …` and the chain
## Blocked
- the coordinator asked for `git merge --no-ff center/native` (the HasExt instance-name fix in TwoBoundary.lean);
  the merge was refused by the permission system in this session — the full `Lib` build needs it
## Notes
- `sheafCup` is a definition in the recorded `@[expose]` context, so its body may name only public
  declarations; it is `Classical.choose` of the one added public theorem `sheafCup_existsUnique`
  (existence and uniqueness of the pairing with equation (U), the statement of P031c/(U)). All
  other helpers are private.
# Batch 11 — 2026-11-09T06:29:28+01:00
Branch `seat/stage6-forward-page-11` from `seat/stage6-forward-page-9-2` @ `655924a8` (verified at start).
Ledger SHA-256 seen at start: `9bd9eaa739d914ea905e9474030510d857d33ef764e6e52cfecf22526a624fff`; records verified
against the extracts `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.
Scope: N14, N14a, N15, N15a, N15c (one commit per node). A line under Done without a hash is the commit
that carries it.
- N14 (B-N14, 9/9 outputs, `Cech/TwoBoundary.lean` appended): 53ba0583
- N14a (B-N14a, 2/2 outputs, `Ext/CochainTransgressionHomology.lean` appended): d035d214
- N15 (B-N15, 21/21 outputs, `Lib/Algebra/Homology/MappingFibreSections.lean` new, registered in `Lib.lean`): 6fb6b2c9
- N15a (B-N15a, 6/6 outputs, same file appended): 8977329a
- final gate green (at 8977329a), receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Batch 11"
- nothing — scope complete except N15c (blocked)
- N15c once N15b has landed (outside this seat)
- N15c: waiting on supplier Stage 6 (N15b). The record's signatures name
  `CategoryTheory.CochainComplex.MappingFibre.sectionsCohomologyEquiv` and
  `CategoryTheory.CochainComplex.MappingFibre.globalTransgressionBoundary` (N15b outputs, dependency boundaries
  B-N15b-1/B-N15b-2), which do not exist at 655924a8; N15b is out of scope (Stage-5 amendment of N11/N11a).
# Parabolic criterion — 2026-11-09T07:36:03+01:00
Branch `seat/stage6-parabolic-criterion`, base `124e5180` (center/native). Ledger
`dbce6872f4ad43c5135e7b9442c8bf837dbbbb3e0e126ed33a4c3a9c753044d4` (verified at start). Records: the
amended `### N12 — …`, `### N12c`–`### N12h`, `### N13c — …` (full records; `grep -n` in the ledger).
Mathematics: R12 review Addendum A5. Order: B-N12-geometry, B-N12c, B-N12d, B-N12g, B-N12e, B-N12f,
B-N12h, B-N12-criterion, B-N13c-restatement (one commit per boundary). A boundary listed under Done
- B-N12-geometry: 60816c00 (`Lib/Topology/Sheaves/Cohomology/ParabolicGeometry.lean`)
- B-N12c: 9ec2dfd2 (`Lib/Topology/Sheaves/Cohomology/TwoOpenParabolicData.lean`)
- B-N12d: 0562b9a1 (`Lib/Topology/Sheaves/Cohomology/IntegerExtensions.lean`)
- B-N12g: a7d6198d (`Lib/Topology/Sheaves/Cohomology/ParabolicFiniteAlgebra.lean`)
- B-N12e: 83338abe (`Lib/Topology/Sheaves/Cohomology/TwoOpenIntegerExtensions.lean`)
- B-N12f: ab47c554 (`Lib/Topology/Sheaves/Cohomology/ParabolicLocalSplitting.lean`)
- B-N12h: 89dde342 (`Lib/Topology/Sheaves/Cohomology/ParabolicGluing.lean`)
- B-N12-criterion: 677bdc4a (`Lib/Topology/Sheaves/Cohomology/Parabolic.lean`)
- B-N13c-restatement: 48eb3c28 (`Center/Native/ForwardMiddleColumn.lean`)
- comprehensive gate green; receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Parabolic criterion"
- nothing — all nine boundaries done
- HR items 10–14 (another seat)
# Batch 15-prep — 2026-11-09T08:20:41+01:00
Branch `seat/stage6-forward-page-15prep` from `seat/stage6-forward-page-12b` @ `8d873fc12` (verified at start).
Ledger SHA-256 seen at start: `7379ee29b0e3a2ee590911a44848b75ee70bef5618d7f5ec9e214c7294ab5230` (differs from the
frozen GO `dbce6872…`: N09–N11a amendment in progress); records verified against the extracts
`/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`. Scope: N18d, N21, N21a, N22a, N21b (one commit per
node). A line under Done without a hash is the commit that carries it.
- N18d (B-N18d, 6/6 outputs, `Lib/CategoryTheory/Sites/Leray/SingularComparison.lean` appended): 25cefb56
- N21 B-N21-1 (`Lib/CategoryTheory/Sites/Leray/RefinedRepresentatives.lean`, new, registered in `Lib.lean`, 7/7): 5803bb28
- N21 B-N21-2 (`Lib/CategoryTheory/Sites/Leray/SingularDerivation.lean`, new, registered, 9/9) — N21 complete (16/16); seven
  generic helpers of `RefinedRepresentatives.lean` made public for it (see receipt): 38175841
- N21a (B-N21a, `Lib/CategoryTheory/Sites/Leray/RefinedCupDerivation.lean`, new, registered, 1/1): e0bc8b1c
- N21b (B-N21b, `Lib/CategoryTheory/Sites/Leray/MultiplicativeD2.lean`, new, registered, 13/13; generic helpers of
  `RefinedRepresentatives`, `SingularDerivation`, `RefinedCupDerivation`, `SingularCechCup`, `SingularComparison` made
  public for it, see receipt)
- final gate green at 5382a8fb; receipt section "Batch 15-prep" in `Center/reports/native/FORWARD-PAGE-STAGE6.md`
- nothing — scope complete except N22a (returned)
- coordinator: review; N22a back to Stage 5 (below)
- N22a RETURNED to Stage 5 (boundary B-N22a stopped, nothing committed): `markedCharacterClasses_edge` (and hence
  `markedCharacterClasses_edge_from_fibreMarkings`) needs the regular-fibre evaluation of the singular edge, i.e. for a
  regular `z` with `[z] ∈ V` the identity `stalkMap ℓ 0 z (germ_[z] (localSingularEdge ℓ C1 V 1 α)) =
  pullback (regularFibreInPiece ℓ V z hz) α` relating `cohomologyUnit` (the `presheafComparison` route,
  `SingularComparison.lean`) with `RegularStalkMap.stalkMapAt` (the `canonicalStalkToFibrePositive` +
  `constantSheafCohomologyIsoSingular` route), on which `regularSectionsEquivInt` and hence `regularRestriction` /
  `sourceCoordinate` are built. No predecessor (N03*, N04, N10, N10b, N16, N18b, N18c, N19, N20, N22) and no landed
  declaration supplies this compatibility, and the record's hypotheses `hinj hrange hstalk hO hN` do not imply it.
# Fixed cut A — 2026-11-09T10:03:33+01:00
Branch `seat/stage6-fixed-cut-A` from center/native @ `00010019a` (verified at start). Ledger FP
`d7c397ed533073a657a27db04997d75148745c8d5c76612f24b496e18a866c81`, HR
`f1ba0feda825d766512a97f2db2765e695e7e853a750a1c08252835f80afa156` (both verified at start). Records:
`grep -n '^### R13-F0'` … `'^### R13-F2b'`, `'^### N06c'`, `'^### N06b'` in the FP ledger. Mathematics: memo R13 §3.5
with its Stage-2 review §3; textbook P012b/P012c. Order: B-R13-F0, B-R13-F1, B-R13-F2a, B-R13-F2b, N06c, N06b.
Signature probe generator: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-A/gen_probe.py`.
- B-R13-F0 (13/13 outputs, `Lib/Topology/Sheaves/Cohomology/OpenClosedSequence.lean`, registered in `Lib.lean`): 4f869821
- B-R13-F1 (8/8 outputs, `Lib/Topology/Sheaves/Cohomology/ShortExactTopCokernel.lean`, registered in `Lib.lean`): dc27c06d
- B-R13-F2a (28/28 outputs, `Lib/Topology/Sheaves/Cohomology/CutCellModels.lean`, registered in `Lib.lean`): b5e52aaa
- B-R13-F2b (16/16 outputs, `Lib/Topology/Sheaves/Cohomology/CutCellCohomology.lean`, registered in `Lib.lean`),
  in two commits: 0ea946bf (arcs and circle coordinate) and the following one (reversal sign, naturality,
  vanishing, disc)
- N06c (3/3 outputs, `Lib/AlgebraicTopology/SingularHomology/TorusPascalCoordinates.lean`, registered in `Lib.lean`)
- N06b (3/3 re-indexed outputs `markedTorusEvaluation_coordinates_1/_2/_3`, `Center/Native/ForwardTorusMarking.lean`)
- N06b commit: b3472e5f; N06c commit: f156da73; F2b second commit: 0ee5cfea
- comprehensive gate green at b3472e5f; receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Fixed cut A"
- nothing
- nothing in part A; parts B/C (F3a–F6, N11/N11a, HR adapters, Unused sweep) belong to other seats
- B-R13-F2a (28/28 outputs, `Lib/Topology/Sheaves/Cohomology/CutCellModels.lean`, registered in `Lib.lean`)
- B-R13-F2b
- N06c, N06b
# Fixed cut B — 2026-11-09T11:24:33+01:00
Branch `seat/stage6-fixed-cut-B` from center/native @ `e7c3f20a0` (verified at start). FP ledger SHA-256 at start
`4ac344a5d6f5ed2ac813f6380812371fefad78991a0ac390df42cb50f81d0245` (the brief's `d7c397ed…` is the pre-re-freeze hash; the
re-freeze of N12c/HR N09aab–N09aac changed it; the R13-F3a/F3b/F3c records were read at this hash). Records:
`grep -n '^### R13-F3'` in the FP ledger. Mathematics: memo R13 §3.5 D1 with its Stage-2 review §3.1/§3.5; textbook
P012d/P012e. Order: B-R13-F3a, B-R13-F3b, B-R13-F3c.
Predecessor: the F3a record imports `Lib.Topology.Sheaves.Cohomology.CutCellModels` (R13-F2a, part A) and its
signatures use `CutDisc`, `CutCircle`, `cutRadial`, `cutArc`, …; that module (with its imports F0/F1) is not at
`e7c3f20a0`, so part A's three commits `4f869821`, `dc27c06d`, `b5e52aaa` were cherry-picked verbatim (authorship kept)
as `902c1102`, `c6ffd3a2`, `f3b8b6f5`. Integrators: these three are part A's commits, not new work.
Signature probe generator: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-B/mkprobe.py`
(`python3 mkprobe.py R13-F3a <module>`; run with `lake.sh env lean`).
- B-R13-F3a (12/12 outputs + 13 structure projections, `Lib/Topology/Sheaves/Cohomology/ThreePunctureCut.lean`, registered in
  `Lib.lean`, audited in `Lib/AxiomAudit.lean`): c4d356a8; direct `SurfaceTop` import dropped: 377dc791
- B-R13-F3b part 1 (27/29 outputs: caps, contraction, tripod retraction and homotopy, theta retraction and homotopy, cap
  sections, loops, labels, arc sections and their transition; `Lib/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean`):
  1d234bf4
- B-R13-F3b part 2 (2/29: `cutBasedLoop`, `cutBasedLoop_generates`, by the two-simply-connected-open cover of
  `Lib/AlgebraicTopology/FundamentalGroup/VanKampen/TwoSimplyConnectedCover.lean`: the sheets `U ∖ (closed tripod of one cap
  joining its centre to its vertices)`, contracted by pushing the kites of that cap onto the seam and contracting the other
  cap): 010ce7b6
- B-R13-F3c (8/8 outputs, `Lib/Topology/Sheaves/Cohomology/ThreePunctureCutLabels.lean`; the F3b path-lifting helpers made
  public, no statement change): db3aa083
- comprehensive gate green at db3aa083; receipt `Center/reports/native/FORWARD-PAGE-STAGE6.md` "Fixed cut B"
- nothing — all three boundaries done
- F4a/F4b, F5, F6, N11 (other seats)
- nothing
# N23 — 2026-11-09T12:21:30+01:00
Branch `seat/stage6-forward-page-N23` from center/native @ `099685c50` (verified at start). Ledger FP
`503fdca50a1c818ce5ab1845412f98ddaeb61528b36043215b1ccbb0a23b1007` (the frozen consumer-sync GO; verified at start).
Records `grep -n '^### N23 — '`, `'^### N23a — '` (byte-identical to the extracts FP-N23-record.txt, FP-N23a-record.txt).
Order: N23, N23a; destination `Center/Native/ForwardProducts.lean` (new). A line under Done without a hash is the
commit that carries it.
## Done
- N23 (B-N23, 1/2 outputs: `pageProduct`; `source_one_cup_two` RETURNED, below; file registered in `Center.lean`,
  probed in `Center/Proof/AxiomAudit.lean`)
- N23 commit: 0ed8ca4d
- N23a (B-N23a, 1/1 outputs: `degree_five_product_zero`, appended to `Center/Native/ForwardProducts.lean`): 0320d5b3
- final gate green at 0320d5b3; receipt section "N23" in `Center/reports/native/FORWARD-PAGE-STAGE6.md`
## In progress
- nothing — scope complete except `source_one_cup_two` (returned)
## Next
- coordinator: review; N23 `source_one_cup_two` back to Stage 5 once N22d lands (below)
## Blocked
- N23 `source_one_cup_two` RETURNED to Stage 5: the product value needs the regular-fibre multiplicativity of the
  marking, `ζ₃ r₃ (μ(x, y)) = ζ₁ r₁ x · ζ₂ r₂ y` for the sheaf cup `μ = sheafCup` of global sections, i.e. the
  identity `stalkMap (germ (cohomologyUnit α)) = pullback (fibre) α` in degrees 1, 2, 3 (the N22d S1/S2 comparison
  and a degree-1..3 form of its B-N22a-stalk corollary). N22d is not landed and is not a recorded predecessor of N23;
  no landed declaration relates `sheafCup`/`cohomologyUnit` with `regularSectionsEquivInt`.
# Fixed cut C — 2026-11-09T12:31:56+01:00
Branch `seat/stage6-fixed-cut-C` from center/native @ `1b92d60b8` (verified at start). Ledger SHA-256 at start: FP
`503fdca50a1c818ce5ab1845412f98ddaeb61528b36043215b1ccbb0a23b1007`, HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90` (both equal the brief's joint GO). Records:
`grep -n '^### R13-F4'`, `'^### R13-F5'`, `'^### N11 — '` (FP); `'^### N09ab'`, `'^### N17'`, `'^### N18'` (HR).
Mathematics: memo R13 §3.5 D2–D6 with its Stage-2 review §3.2–§3.6; textbook P012f–P012h. Order: hygiene (part-A/B Fable
reviews §5), B-R13-F4a, B-R13-F4b, coefficient-map extraction, B-R13-F5a, B-R13-F5b, B-N11, HR N09abb, N09ab+N09ac,
N17+N18+N18a, Unused sweep. Record extractor: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-fixed-cut-C/rec.py`
(`python3 rec.py <ledger> <id>` writes `<id>.json`), `show.py <id>` prints signatures.
## Done
- hygiene (part-A Fable review items 1–5, part-B items 6–8; statements unchanged): 420ca102
- B-R13-F4a (19/19 outputs, `Lib/Topology/Sheaves/Cohomology/CutFaceEdge.lean`, registered in `Lib.lean`, audited in
  `Lib/AxiomAudit.lean`): ed993c83b
- B-R13-F4b (8/8 outputs, `Lib/Topology/Sheaves/Cohomology/CutIncidence.lean`): 1232b3c90
- coefficient-map extraction (`principalCoefficientMap`/`_value` verbatim to
  `Lib/Topology/Sheaves/Cohomology/SurfaceCoefficients.lean`; `SurfaceTop` imports it): e038fa4f9
- B-R13-F5a (7/7 outputs, `Lib/Topology/Sheaves/Cohomology/CutTop.lean`): f94f44a62
- B-R13-F5b (4/4 outputs, `Lib/Topology/Sheaves/Cohomology/CutPairing.lean`): 95d73ec8f
- B-N11 (23/23 outputs, `Center/Native/ForwardTargets.lean`, registered in `Center.lean`, audited in
  `Center/Proof/AxiomAudit.lean`): 5897ffa6d
- HR N09ab+N09ac: 54a6d4e76 (N09abb, N17: quotations, signature probes pass, no code)
- approved Unused sweep (`SurfaceTop.lean` core → `Unused/Lib/Topology/Sheaves/Cohomology/SurfaceTop.lean`,
  receipt `Lib/reports/unused/fixed-cut-surface-core.md`): c2c02971d
- receipts (FORWARD-PAGE-STAGE6.md / HOMOLOGY-RECEIPTS-STAGE6.md "Fixed cut C") and final gate: this commit
## Waiting
- HR N18, N18a: predecessors not landed (`pageProduct`, `sourceGenerator_zero`,
  `restrictionUnit_H2_zero_bijective`, `targetPageClass`, `lowerTargetCoordinate`, `Center/Native/ForwardProducts.lean`)
## Next
- nothing (seat closed; N18/N18a wait as above)
## Blocked
- nothing

# Consumer sync — 2026-11-15T22:04:13+01:00
Branch `seat/stage6-consumer-sync` from center/native @ `950c204b` (verified at start). FP ledger SHA-256 at start
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (the frozen GO; verified). Records: `grep -n '^### N14'`,
`'^### N15c'`, `'^### N22d'`, `'^### N22a'`, `'^### N23'`, `'^### R13-F3b'` (the live, post-amendment records). Brief:
`/home/goblin/seats/stage6-consumer-sync/SEAT.md`. Order: N14 restatement, B-N15c-1, B-N22d (S1, S2), B-N22a-1, B-N22a-stalk,
B-N22a-2 (+ ζ_b identification, `regularStalk_sheafCup`), N23 `source_one_cup_two`, theta move to Unused. A line under Done
without a hash is the commit that carries it. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-consumer-sync/`.
## Done
- N14 restatement (`[CompactSpace X]` → `[ParacompactSpace X]` on `twoLiftSource_surjective`,
  `twoLiftObstruction_eq_refinedLift`; proofs unchanged): 85e95255
- B-N15c-1 (5/5 outputs; `Lib/CategoryTheory/Sites/Leray/TwoOpenClutching.lean` new, registered, audited): 11956a17
- B-N22d part S1 (3/4 outputs `singularToSheafClass`, `fibreInPreimage`, `singularToSheafClass_neighborhoodGerm`;
  `Lib/CategoryTheory/Sites/Leray/SingularComparisonStalk.lean` new, registered, audited): e654d13b
- B-N22a-1 (5/5 outputs, appended to `Center/Native/ForwardClutching.lean`, audited): 697ed9e4
- B-N22a-stalk, partial (2/5: the ζ_b equalities): 0c82839d
- theta move (11 retired R13-F3b outputs + 32 exclusive helpers → `Unused/Topology/Sheaves/Cohomology/ThreePunctureCutCover.lean`;
  the brief's `Unused/Lib/…` path deviates from the established layout, which was followed): 78527c36
- final gate green at 78527c36 (closure 118944 / 0); receipt section "Consumer sync — 2026-11-15T22:40:29+01:00" in
  `Center/reports/native/FORWARD-PAGE-STAGE6.md`
## In progress
- nothing — scope complete except the returns below
## Next
- Stages 1–3: decide the repair of the S2 sign (receipt "Returns"); then B-N22d S2, B-N22a-stalk (corollaries,
  `regularStalk_sheafCup`), B-N22a-2, N23 `source_one_cup_two`
## Blocked
- N22d S2 `singularToSheafClass_fibreRestriction` RETURNED to Stages 1–3: false as recorded by the sign
  (−1)^{d(d+1)/2}, d = n+1 (−1 in degrees 1, 2): `singularToSheafClass` normalises by `positiveHomologyExtNatIso`
  (cocycle ↦ `I.extMk`), `constantSheafCohomologyIsoSingular` by dimension shifting (`Ext.comp extClass`), and the landed
  `extMk_comp_extClass` on the triple (I, cone of I⁰, I^{≥1}) gives `(mk₀ f̄).comp extClass = I.extMk (−f)`.
- consequently blocked: `localSingularEdge_stalkMap_degree`, `localSingularEdge_stalkMap` (same sign),
  `regularStalk_sheafCup` (off by (−1)^{(n+1)(m+1)}), B-N22a-2, N23 `source_one_cup_two`

# Stage 6 small ready (R13-F6, N27a) — 2026-11-15T22:50:39+01:00
Branch `seat/stage6-small-ready` from center/native @ `9a37c236d` (verified at start). Ledger SHA-256 at start: FP
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2`, HR
`b0dc61abc5cd0e9525599fe3b0f8079eade92f689759ae4f7bb0d2539b56fe90` (both equal the brief). Records:
`/home/goblin/seats/p7-census-2/scratch/records/FP-R13-F6-record.txt` (= ledger `^### R13-F6`, line 167960, byte-equal),
`FP-N27a-record.txt` (= ledger `^### N27a — Specific single-graded-piece filtration map`, line 152683, byte-equal; the
earlier heading `^### N27a` at line 16685 is a different, older block). Order: B-R13-F6, HR H14 (N17a, see
HOMOLOGY-RECEIPTS-PROGRESS.md), B-N27a. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-small-ready/`.
## Done
- B-R13-F6 (5/5 outputs, `Lib/Topology/Sheaves/Cohomology/IntegralCommonSign.lean`, registered in `Lib.lean`, audited in
  `Lib/AxiomAudit.lean`): 5830d22a6
- HR H14 (N17a): 95cd6a946 (see HOMOLOGY-RECEIPTS-PROGRESS.md)
- B-N27a (4/4 outputs, appended to `Lib/Algebra/Group/Filtration.lean` in a nested
  `@[expose] public noncomputable section`, audited in `Lib/AxiomAudit.lean`): b16840b98
- receipts (FORWARD-PAGE-STAGE6.md "R13-F6 / N27a") and the final gate (all green, closure 118944 / 0): this commit
## In progress
- nothing
## Next
- nothing (seat closed)
## Blocked
- nothing

# N15b — 2026-11-15T22:52:09+01:00
Branch `seat/stage6-forward-page-N15b` from center/native @ `9a37c236d` (verified at start). FP ledger SHA-256 at start
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (= the brief's frozen GO). Record `grep -n '^### N15b — '`
(ledger line 92575; byte-identical to the extract `FP-N15b-record.txt`). Order: B-N15b-1, B-N15b-2, B-N15b-3. Signature probe
generator: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-forward-page-N15b/mkprobe.py <names> <module>` (run with `lake.sh env lean`).
## Done
- B-N15b-1 (2/2 outputs: `sheafTransgressionBoundary`, `sectionsCohomologyEquiv`; new
  `Lib/Topology/Sheaves/Cohomology/ClutchingBoundary.lean`, registered in `Lib.lean`, audited in `Lib/AxiomAudit.lean`): 55b93ef06
- B-N15b-2 (1/1 output: `globalTransgressionBoundary`; new `Lib/Topology/Sheaves/Cohomology/TwoOpenClutching.lean`, registered
  and audited): 444886fde
- B-N15b-3 (6/6 outputs: `mayerVietorisSequence`, `_shortExact`, `mayerVietorisBoundary`, `_liftDifference`,
  `transgressionBoundary`, `_eq_neg`; appended to `Lib/Algebra/Homology/MappingFibreSections.lean`, audited): 81d890293
- comprehensive gate green at 81d890293 (closure 118944 / 0 Hopf); receipt "N15b" in `Center/reports/native/FORWARD-PAGE-STAGE6.md`
## Next
- nothing — all three boundaries done (seat closed)
## Blocked
- nothing

# N28a/N28b — 2026-11-15T23:14:08+01:00
Branch `seat/stage6-forward-page-N28` from center/native @ `9a37c236d` (verified at start). FP ledger SHA-256 at start
`c3f432cb0227aee61e190b754458b091d897ca81efb582e2f76c7651f74c03c2` (= frozen GO). Records: the later blocks
`grep -n '^### N28a — '` (line 156043) and `'^### N28b — '` (line 157647); the scratch extracts
`~/seats/p7-census-2/scratch/records/FP-N28{a,b}-record.txt` are byte-identical to them (diff checked). Order: B-N28a-1,
B-N28a-2, B-N28b. Mathematics: textbook P007, P046, P046a.
## Done
- B-N28a-1 (17/17 outputs, `Center/Native/ForwardFundamentalGroup.lean`, registered in `Center.lean`, audited in
  `Center/Proof/AxiomAudit.lean`): 23deb3fe9
- B-N28a-2 (2/2 outputs, `Center/Native/FundamentalGroupPresentation.lean`, registered and audited): 833d0bef2
- B-N28b (7/7 outputs appended to `Center/Native/ForwardFundamentalGroup.lean`, audited): 795ef602c
- receipt (FORWARD-PAGE-STAGE6.md "N28a/N28b") and the final gate (all green, closure 118944 / 0): this commit
## Next
- nothing (seat closed); coordinator review
## Blocked
- nothing

# N15c-2/N15d — 2026-11-16T00:32:31+01:00
Branch `seat/stage6-forward-page-N15cd`, start HEAD `db7da0203` (center/native 9a37c236d + N15b + consumer-sync supplier
merges; verified). FP ledger SHA-256 `c3f432cb…c03c2` verified. Records: `/home/goblin/seats/p7-census-2/scratch/records/FP-N15c-record.txt`
(B-N15c-2 only), `FP-N15d-record.txt`. Brief: `/home/goblin/seats/stage6-forward-page-N15cd/SEAT.md`. Scratch:
`/home/goblin/.claude/jobs/06995e68/tmp/stage6-forward-page-N15cd/` (probe generator `mkprobe.py`).
Order deviation: B-N15d-1 first, because `literalD2_clutching_representatives` (B-N15c-2) needs N15d's
`sheafTransgressionBoundary_sections` (the sheaf δ versus the section δ); then B-N15c-2, then B-N15d-2.
## Done
- B-N15d-1 (4/4: `sheafTransgressionBoundary_sections`, `sphereBoundary_bijective`, `sphereOrientationCoordinate`,
  `_primitive`; public helpers `InjectiveResolution.extClass_comp_extMk`, `sectionsCohomologyEquiv_cocycleClass`):
  d9440f6e2
- B-N15d-2 (2/2: `globalSphereOrientationCoordinate`, `_primitive`, appended to Leray/TwoOpenClutching.lean; needs only
  B-N15d-1, so committed before B-N15c-2): 0cc57b0ae
- B-N15c-2 (7/7: `canonicalClutchingCocycle(_class,_represents)`, `canonicalClutchingCohomologyClass`,
  `localResolutionBaseClass`, `literalD2_clutching_representatives`, `literalD2_clutching`), all in
  Leray/TwoOpenClutching.lean; Yoneda route (MV sequence → 0→B¹→Z¹→H¹→0 from the local lifts;
  0→H⁰→(f_*I)⁰/B⁰→B¹→0 → augmentation of J via γ; `mk₀_comp_augmentation_extClass`, sign −1); public helpers
  listed in the receipt; `sheafTransgressionBoundary_apply` made public: c4147af10
## In progress
- none
## Next
- none: final gate green, receipt in FORWARD-PAGE-STAGE6.md
## Blocked
- none

# R14B-F1 / N11a-raw / N25b-coordinate — 2026-11-21T21:12:38+01:00
Branch `seat/stage6-direct-A-raw`, start HEAD `938a7e6ef` (verified). FP ledger SHA-256 `41b474b5…2b8e21` verified (candidate
under joint re-freeze). Records: `/home/goblin/seats/p7-census-2/scratch/records/FPA-N11a-record.txt` (B-N11a-raw only),
`FPA-N25b-record.txt` (B-N25b-coordinate only), `FPA-R14B-F1-record.txt`; all three byte-exact substrings of the ledger.
Brief: `/home/goblin/seats/stage6-direct-A-raw/SEAT.md`. Order: B-N11a-raw, B-N25b-coordinate, B-R14B-F1.
## Done
- B-N11a-raw (5/5 outputs appended to `Center/Native/ForwardTargets.lean`, audited): 66d76de39
- B-N25b-coordinate (1/1 output, new `Center/Native/ForwardDifferentials.lean`, registered in `Center.lean`, audited):
  23e599ee5
- B-R14B-F1 (1/1 output `sheafCup_constantBaseUnit_two`, new FREE `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean`,
  registered in `Lib.lean`, audited in `Lib/AxiomAudit.lean`; real proof along the review's route, private helpers only):
  767be8cc4
- final gate green (10393 / 9884 jobs, closure 118944 / 0) and receipt (FORWARD-PAGE-STAGE6.md
  "R14B-F1 / N11a-raw / N25b-coordinate"): this commit
## In progress
- none
## Next
- none (seat closed); coordinator review
## Blocked
- none

# R14B-F0 (direct-A normalisation, boundary B-R14B-F0) — 2026-11-21T21:14:11+01:00
Branch `seat/stage6-direct-A-F0`, start HEAD `938a7e6ef` (verified). FP ledger SHA-256
`41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified (= candidate hash). Record:
`/home/goblin/seats/p7-census-2/scratch/records/FPA-R14B-F0-record.txt` (byte-exact substring of the FP ledger; the
N15b/N15c/N15d/CF-N32 extracts likewise; the N22d extract is the ledger tail plus one trailing newline). Brief:
`/home/goblin/seats/stage6-direct-A-F0/SEAT.md`. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-direct-A-F0/`.
## Done
- step 1 (new FREE module `Lib/Algebra/Homology/DerivedCategory/Ext/InjectiveResolutionDimensionShift.lean`, 7/7
  signatures syntactically equal to the record; verbatim relocation of `ofInjectiveResolution`): dfd6b5fff
- step 2 (`resolutionCohomologyPresheafIsoPositive` through A⁻¹; `resolutionCohomologyPresheafIsoPositive_app` by `rfl`
  at default heartbeats; both signatures syntactically equal to the record): ac4de4dd9
- step 3 (CF N32 `allDegreeNormalization`: literal old zero branch / positive pushed branch; `_succ` by `rfl`):
  026af83dd
- step 4 (explicit `extMk` composite in `MappingFibre.sectionsCohomologyEquiv`, docstring; value certificate: an
  `example ... := by rfl` at the end of `Lib/AxiomAudit.lean`): 9c053f411
- step 5 (full consumer replay = the build, no source change): gate `Build completed successfully (10392 jobs).`,
  chain `Build completed successfully (9884 jobs).`; 182 distinct modules recompiled over steps 1–5 (Lib 31, Center 62, W4W1 74, Unused 14, S6 1; the progress note first said 181 — Fable review fix 1), zero consumer
  statement or proof changes, no return: 06d754dfb
- step 1 amendment: `universe u v` keeps the level-parameter order of the relocated `ofInjectiveResolution`
  (before/after `#check` of all five interventions identical): 399976778; gate (10392 jobs) and chain (9884 jobs)
  re-run green after it
- step 6 (audit section in `Lib/AxiomAudit.lean`; all axiom prints within `[propext, Classical.choice, Quot.sound]`;
  isolation 0; census `ratchet PASS: 38 <= baseline 1648`; closure 118944 / 0, unchanged): 07deeb52c
- step 7 (receipt, FORWARD-PAGE-STAGE6.md "R14B-F0"): this commit
## In progress
- none
## Next
- none
## Blocked
- none

# N22d S2 (unsigned fibre restriction, boundary B-N22d) — 2026-11-21T23:06:48+01:00
Branch `seat/stage6-direct-A-S2`, start HEAD `ceb2849e8` (verified; = `seat/stage6-direct-A-F0` head: center/native
`938a7e6ef` plus the direct-A supplier boundary B-R14B-F0). FP ledger SHA-256
`41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified. Record:
`/home/goblin/seats/p7-census-2/scratch/records/FPA-N22d-record.txt` (ledger substring modulo one trailing newline).
Brief: `/home/goblin/seats/stage6-direct-A-S2/SEAT.md`. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-direct-A-S2/`.
## Done
- S2 `singularToSheafClass_fibreRestriction` proved exactly as recorded (unsigned, record signature byte-exact), with 14
  public helpers and one private lemma, all in the destination file; module green: 10cf22208
## In progress
- none
## Next
- none: gate (10392 jobs) and chain (9884 jobs) green; audit 774d6aad8; receipt "N22d S2" in FORWARD-PAGE-STAGE6.md
## Blocked
- none

# N22a-stalk / N23 (regular stalk consequences of S2; first source product) — 2026-11-22T00:47:01+01:00
Branch `seat/stage6-direct-A-N22a-N23`, start HEAD `3cae56633` (verified; = `seat/stage6-direct-A-S2` head). FP ledger
SHA-256 `41b474b592fa985e61825be782623b19456431ebcf7ee4911d399ab91b2b8e21` verified at seat start (live at receipt time `e5cf218b…`, N22d recipe strings only). Records:
`/home/goblin/seats/p7-census-2/scratch/records/FPA-N22a-record.txt` (boundary B-N22a-stalk only), `FPA-N23-record.txt`,
`FPA-N22d-record.txt`. Brief: `/home/goblin/seats/stage6-direct-A-N22a-N23/SEAT.md`. Scratch:
`/home/goblin/seats/stage6-direct-A-N22a-N23/scratch/`.
## Done
- B-N22a-stalk: `localSingularEdge_stalkMap_degree`, `localSingularEdge_stalkMap`, `regularStalk_sheafCup` proved as
  recorded (signatures byte-exact); the two landed `regularSectionsEquiv*_stalkMap` unchanged: 7775aff84
- B-N23: `source_one_cup_two` proved as recorded, coefficient 12 (`12γ ⌣ 2q = 24γuw`, `R₃(a₃) = 2`); `pageProduct`
  unchanged: 7f1b751eb
- gate (10392 jobs), chain (9884 jobs), closure 118944 / 0, census, isolation: green; receipt "N22a-stalk / N23" in
  FORWARD-PAGE-STAGE6.md: 8350e2f35
## In progress
- none
## Next
- none (B-N22a-2 is not this seat's)
## Blocked
- none

# N23b–N23e (the four geometric mixed products over a fixed cut) — 2026-11-22T01:47:02+01:00
Branch `seat/stage6-direct-A-N23bcde`, start HEAD `71c8799c9` (verified; = `8350e2f35` (head of
`seat/stage6-direct-A-N22a-N23`) with center/native `fa4b2e712` merged in by the coordinator). FP ledger SHA-256
`e5cf218b53e376ef65d25d9dc0794a5610ae062a73c10c9ac2a493e84df697b8` (differs from the candidate hash in the brief; the
N23, N23b–N23e blocks re-cut from the live ledger (later `### Nxx` blocks) are byte-identical to the extracts in
`/home/goblin/seats/p7-census-2/scratch/records/` byte-identical, trailing newline included). Brief:
`/home/goblin/seats/stage6-direct-A-N23bcde/SEAT.md`. Scratch: `/home/goblin/.claude/jobs/06995e68/tmp/stage6-direct-A-N23bcde/`.
## Done
- B-N23b: `target_zero_cup_source_two_geometric` (coefficient 24) with the shared fixed-cut infrastructure: ab938f507
- B-N23c: `source_one_cup_target_one_geometric` (coefficient 12): d611664e0
- B-N23e: `source_two_cup_target_two_geometric` (coefficient 2): f9d5f4dfb
- B-N23d: `target_one_cup_source_three_geometric` (coefficient -2): cc5f7b043
- gate (10396 jobs), chain (9885 jobs), closure 118944 / 0, census, isolation: green; receipt "N23b–N23e" in
  FORWARD-PAGE-STAGE6.md: bc21e62b6
## In progress
- none
## Next
- none
## Blocked
- none
