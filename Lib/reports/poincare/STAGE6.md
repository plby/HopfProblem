# Stage 6 receipt — Poincaré duality packet (`LIB_POINCARE_DUALITY`)

Seat `stage6-lib-poincare`, model Claude Opus 5.5 (`claude-opus-5-5`), effort: high.
Branch `seat/stage6-lib-poincare`, worktree `/home/goblin/hopf-stage6-lib-poincare`.

## Inputs verified before editing

* `git rev-parse HEAD` = `a3544ccf49db65ce1bef3a8e7f45737d5840d259` (expected `a3544ccf`): **match**.
* `sha256sum /home/goblin/s6-notes/S6-W1-W4/LIB_POINCARE_DUALITY_LEDGER.md` =
  `aa6850c2e29b7036cea54ae4a3ac4f7346cd0b34788fbcc23e9fd0833bc62d7b` (frozen GO hash): **match**.
* Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-lib-poincare/lake.sh` (cores 8–15).

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B-N05 | `f6e4a986` | `RelativeSingularHomology.mvSignChange`, `RelativeSingularHomology.mv_sign_conjugacy` (representation bodies as recorded) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Relative.MayerVietoris` → `Build completed successfully (8727 jobs)` | 2 probes ⊆ `[propext, Quot.sound]` |
| B-N15 | `4dfa04f3` | the 16 recorded outputs of `Orientation/CompactSupportMayerVietoris.lean` (`compactSupportMap`, `compactSupportMap_ofCompact`, `restrictOrientation`, `restrictOrientation_cls`, `extendCompactSupport`, `intersectionLeft/Right(_isOpenEmbedding)`, `compactSupportMVLeft/Right`, `compactSupportConnecting`, `compactSupportConnecting_ofCompact`, `compactSupport_exact_at_pair/ambient/intersection`), with helpers (open-embedding excision, `pullbackOrientation`, functoriality of extensions, the product form of the relative Mayer–Vietoris sequence, naturality of its connecting map, `compactSupportMVLeft_zero_injective`) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris` → `Build completed successfully (8784 jobs)`; ledger type certificates: 16/16 `isDefEq` OK | 106 probes ⊆ `[propext, Classical.choice, Quot.sound]` |
| B-N16 | `908b44b5` | `IsCompactSupportDuality` (recorded body, `CompactSupport.lean`), `limitDualityMap_extend` (`DualityMayerVietoris.lean`), with the general naturality `limitDualityMap_compactSupportMap` for open embeddings, `relativeCap_relativeCohomologyMap`, `relativeHomologyMap_compactClass` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.DualityMayerVietoris` → `Build completed successfully (8785 jobs)`; certificates 2/2 OK | 8 probes ⊆ the three axioms |
| B-N13 | `a628f5f9` | `faceClosedCap`, `smallRelativeHomologyClass`, `smallRelativeHomologyClass_comparison`, `smallRelativeCap`, `smallRelativeCap_apply`, `smallRelativeCap_comparison` (`CapProduct/SmallRelative.lean`) | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CapProduct.SmallRelative` → `Build completed successfully (8773 jobs)`; certificates 6/6 OK | 31 probes ⊆ the three axioms |
| B-N17 | `4113823f` | `RelativeSingularHomology.supported_sup_inter` (`Relative/Support.lean`, with `relativeHomologyClass_eq_of_sub_mem`), `intersection_boundary_support`, `intersection_fundamental_representative`, `intersection_cap_representative` (`Orientation/DualityRepresentatives.lean`) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.DualityRepresentatives Lib.AlgebraicTopology.SingularHomology.Relative.Support` → `Build completed successfully (8786 jobs)`; certificates 4/4 OK | 5 probes ⊆ the three axioms |
| B-N18 | `e829ecb2` | `PoincareDuality.duality_connecting` with the recorded sign `(-1)^(q+1)` (proved, not normalised), in `DualityMayerVietoris.lean`; helpers: the relative connecting map on representatives (`exists_connecting_representative`, via the snake lemma `connectingHom_cocycleClass'`), naturality of the union comparison (`unionComparisonCohomologyEquiv_relCohomologyMap`), small representatives by barycentric subdivision (`exists_small_relative_representative`), the chain identities `boundary_capChain_piece`, `cycleClass_capChain_coboundary` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.DualityMayerVietoris` → `Build completed successfully (8797 jobs)`; certificate 1/1 OK | 26 probes ⊆ the three axioms |
| B-N20 | `8642882d` | `euclidean_isCompactSupportDuality`, `euclidean_limitDualityMap_bijective` (`EuclideanDuality.lean`, new import `Orientation.CompactSupport` as recorded), with the cofinality lemmas `limitDualityMap_bijective_of_cofinal`, `compactSupport_subsingleton_of_cofinal` (`CompactSupport.lean`) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.EuclideanDuality Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences` → `Build completed successfully (8786 jobs)`; certificates 2/2 OK | 6 probes ⊆ the three axioms |
| B-N21 | `6d186eaa`, `86f99294`, `1d7fe76f`, `256a897a` | the 7 recorded outputs `duality_of_union`, `duality_of_increasingUnion`, `isCompactSupportDuality`, `limitDualityMap_bijective`, `isPoincareDuality`, `poincare_structure_constructor` (body `⟨h⟩`), `compactSupport_subsingleton_of_lt` (`Orientation/DualityUnions.lean`), with the transport along homeomorphisms, the empty manifold, the Opens forms, the acyclic homology-ball theorem, the chart-convex base case, open subsets of chart domains, and `isPoincareDuality_of_compactSpace`. **P-1 DISCHARGED** (`PLACEHOLDERS.md`) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions` → `Build completed successfully (8802 jobs)`; certificates 7/7 OK | 59 probes ⊆ the three axioms |
| B-N25 | `7a26e236` | `topEvaluation` (recorded body), `topEvaluation_apply`, `topEvaluation_bijective` (`Orientation/TopEvaluation.lean`); docstring of `DualityConsequences.lean` updated (P-1 inhabited) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Orientation.TopEvaluation` → `Build completed successfully (8803 jobs)`; certificates 3/3 OK | 3 probes ⊆ the three axioms |
| B-N22 | `4f336076` | `homology_finite`, `cohomology_finite` (`Orientation/FiniteGeneration.lean`), with `backFaceSpan`, `backFaceSpan_fg`, `capChain_mem_backFaceSpan`, `module_finite_of_subsingleton`: every `[c] ⌢ φ` lies in the finitely generated span of the back faces of a fixed fundamental cycle `c`; cohomology by duality, vanishing above `n` and the universal coefficient theorem | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9715 jobs)`; certificates 2/2 OK | 6 probes ⊆ the three axioms |
| B-N33 | `87546085` | `sixManifold_highHomology_of_lowHomology`, `sixManifold_middleHomology_of_lowCohomology`, `sixManifold_sphereHomology` (`Orientation/SixManifold.lean`, with `sixManifold_homology_subsingleton_of_cohomology`), `singularCohomology_subsingleton_of_integralSheaf` (`Orientation/SheafConsequences.lean`, legacy header as recorded) | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9717 jobs)`; certificates 4/4 OK | 5 probes ⊆ the three axioms |
| B-N23 | `e4675170` | `fourManifold_cohomology_free`, `fourManifold_homology_free`, `fourManifold_rank_two`, `fourManifold_cohomology_ranks` (`Orientation/FourManifold.lean`), with `cohomology_one_isTorsionFree` (every space), `fourManifold_homology_isTorsionFree`, `finrank_eq_of_addEquiv`, `fourManifold_finrank_cohomology`, `fourManifold_finrank_three`, `fourManifold_finrank_zero_four` | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9718 jobs)`; certificates 4/4 OK | 10 probes ⊆ the three axioms |
| B-N24 | `0c1e975c` | the 7 recorded outputs `intersectionPairing`, `intersectionPairing_apply`, `intersectionPairing_symmetric`, `intersectionPairingFree`, `intersectionPairingFree_mk`, `intersectionPairingFree_bijective`, `intersectionPairing_bijective` (`Orientation/UnimodularIntersection.lean`, legacy header as recorded), with duals over a principal ideal domain (torsion, reflexivity, rank of the dual, torsion kernel of a surjection onto a dual of equal rank), `intersectionPairing_eq_evaluation`, `evaluation_two_surjective` | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificates 7/7 OK | 25 probes ⊆ the three axioms |
| B-N26 | `17275b37` | `SingularCohomologyCoverTransfer.pullback_injective_of_isTorsionFree` (`SingularCochains/CoverTransfer.lean`): transfer ∘ pullback = degree | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificate 1/1 OK | 1 probe ⊆ the three axioms |
| B-N28 | `2134806c` | `translation_preserves_orientation`, `linearPath_preserves_orientation`, `orientationFromLegacy` (recorded body) (`SingularHomology/OrientedManifold.lean`), with `relativeHomologyMap_eq_of_homotopy` (homotopic restrictions and an injective connecting map) and `homeomorph_cls_of_homotopy` (isotopies of `ℝⁿ` through maps of pairs preserve every orientation) | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificates 3/3 OK | 5 probes ⊆ the three axioms |
| B-N08, B-N09 | `8555edc6` | N08: `orientation_eq_of_cls_eq` (unique lifting of the section of an orientation through `isCoveringMap_proj`), `GeneratorCover`, `generatorCoverProjection` (recorded bodies), `generatorCover_isCoveringMap` (product with the generators of `H_n(M, M ∖ K)` over a homology ball), `generatorCover_fiber_card`; helpers `Orientation.neg`, `Orientation.ext'`, `Orientation.toSection`. N09: `orientation_extending_localGenerator` (`± μ` for the orientation of a simply connected manifold). All in `Orientation/Orientation.lean`; the two boundaries share one green commit | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificates 6/6 OK | 9 probes ⊆ the three axioms |
| B-N19 | `e63e57d5` | the 7 recorded outputs `simplexBoundary` and `identitySimplexClass` (recorded bodies), `identitySimplex_boundary`, `simplexBoundary_mapsTo_std`, `simplexLocalComparison_bijective`, `identitySimplexClass_to_stdClass`, `span_identitySimplexClass` (`Orientation/SimplexGenerator.lean`), with maps between contractible spaces, compactness of `∂Δ`, and the radial projection `∂Δᵏ ≅ Sᵏ⁻¹` from the barycentre (injective and surjective by barycentric coordinates) | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificates 7/7 OK | 20 probes ⊆ the three axioms |
| B-N03, B-N04 | `9295942c` | N03: `excisionChainHomotopyEquiv` (`Relative/Excision.lean`, via the small simplices theorem for sets whose interiors cover, `excision_quasiIso_of_interior`, and projectivity of relative chains, `relativeComplex_projective`), `excisionCochainHomotopyEquiv` (`SingularCochains/Relative.lean`, by `dualHomotopyEquiv`). N04: `unionComparisonHomotopyEquiv` (`Relative/MayerVietoris.lean`, with `quotientComplex_projective`). The upgrade from quasi-isomorphism to homotopy equivalence is Mathlib's `ChainComplex.quasiIso_iff_of_projective` | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9719 jobs)`; certificates 3/3 OK | 11 probes ⊆ the three axioms |
| B-N31 | `2a65c8b9` | the 9 recorded outputs of `Algebra/Homology/FiniteCyclicTotal.lean` (new): `natTensorSigns`, `natTotal_sign` (recorded bodies), `cyclicResolutionBicomplex` (the bifunctor `Hom_G(-, -)` of Mathlib's `mapBifunctorHomologicalComplex` applied to the opposite of the periodic resolution and `A`), `cyclicResolutionTermIso` (`Iso.refl`), `cyclicResolution_horizontal`, `cyclicResolution_vertical` (`rfl`), `cyclicResolution_total_finite`, `cyclicResolution_total_free` (terms `Hom_G(ℤ[G], A^q) ≅ A^q`, total terms a finite direct sum), `exists_finite_truncation` (quotient by the terms above `N + 1`) | `lake.sh build Lib Lib.AxiomAudit` → `Build completed successfully (9720 jobs)`; certificates 9/9 OK (the bicomplex at `ModuleCat.{0} ℤ`, checked by an explicit `example`, since the generic certificate generalizes the universe of `ModuleCat ℤ`) | 30 probes ⊆ the three axioms |

Commit note (B-N21): the boundary was committed in four green steps (finite unions; increasing
unions; base case and Opens forms; chart induction and closed manifolds) so that no work could be
lost to a cut-off; each step built green with no `sorry`.

Order note (B-N20): the ledger lists B-N06 and B-N19 among the admissible predecessors of B-N20;
the proof uses neither (it uses the landed closed-ball theorem on cofinal balls), so B-N20 was
committed before them.

Import note (B-N18): `DualityMayerVietoris.lean` imports, beyond the recorded
`Orientation.DualityRepresentatives`, the landed modules `SingularHomology.CirclePaths` (the
chain-level Mayer–Vietoris connecting formula `connectingHomomorphism_twoChain`) and
`SingularSmallChains.Barycentric` (iterated subdivision). No signature or visibility of a
promised output changes; both are `Lib` modules (isolation unaffected).

Proof note (B-N23): the landed input `cohomology_isTorsionFree_of_dim_four` assumes
`PathConnectedSpace M`, which the recorded `fourManifold_cohomology_free` and
`fourManifold_homology_free` do not. The gap is closed without changing any signature by
`cohomology_one_isTorsionFree` (`H^1(X; ℤ)` is torsion-free for every space, proved on cochains),
which replaces the use of `H_0 ≅ ℤ`. `FourManifold.lean` imports, beyond the recorded
`Orientation.FiniteGeneration`, the landed `SingularCochains.Generators` (cochains from simplex
values).

Proof note (B-N28): the landed inputs `euclideanOrientation_translation` and
`euclideanOrientation_affine` concern `ℝ⁴` and its standard orientation, while the recorded
statements are for every orientation of `ℝⁿ`, `n ≥ 2`. They are proved directly: an isotopy
from the identity that carries the complement of a large ball into the complement of a smaller
one induces the restriction on `H_n(ℝⁿ, ℝⁿ ∖ K)`, because the connecting map into
`H_{n-1}(ℝⁿ ∖ K)` is injective and the restricted maps are homotopic. No signature changes.

Import note (B-N04): `Relative/MayerVietoris.lean` additionally imports the landed
`SingularCochains.Relative` (the complement section of a simplex-spanned chain submodule). No
import cycle; no signature or visibility of a promised output changes.

Import note (B-N31): `FiniteCyclicTotal.lean` uses `public import Mathlib` in place of the two
recorded Mathlib imports (it also needs `Bifunctor`, `Opposite`, `Linear.Yoneda` and the
`ModuleCat` coproduct). Inside the truncation section the instance `AddCommGroup.toIntModule`
is removed locally so that quotient modules keep their quotient module structure.

Not inhabited in this seat (no return; effort, not falsity): N02 (the carrier-controlled
small-chain homotopy equivalence needs Hatcher's per-simplex subdivision depth and the
iterated formal subdivision homotopy identities), N06 (`Ext ≅ torsion` needs the
`Hom(T, ℚ/ℤ) ≅ T` duality of finite abelian groups), N29 (the reflection mapping torus needs an
atlas, the Wang sequence computation and N06). Their only open consumers are each other.

## Returns

None so far.
