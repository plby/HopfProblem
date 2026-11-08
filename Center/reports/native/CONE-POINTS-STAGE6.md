# Stage 6 receipt — the cone-points packet

Model: Claude Fable 5.1 (high). Seat `stage6-cone-points`, worktree `/home/goblin/hopf-stage6-cone-points`,
branch `seat/stage6-cone-points`.

Verified before editing:

- `git rev-parse HEAD` = `2bef94762fe4a099892dd13b10ea7445f652c537` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CONE_POINTS_LEDGER.md` = `f9c19765d4c2642f000633a5cde74ef82b7553eb909924484d3009b4e838a82c` (the reviewed hash).
- `sha256sum CENTER_NATIVE_CONE_POINTS_TEXTBOOK.md` = `2e009a8276e78df067317bdedfa5ca6a3ef51ce85f055a3396a7fb0a370ba37d`.

Every build ran through `/home/goblin/seats/stage6-cone-points/lake.sh` (cores 16–19, no `-j`) after
`export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`. Axiom lines were
produced by `lake.sh env lean` on a scratch file printing `#print axioms` of every public output;
"within bounds" means every line is within `[propext, Classical.choice, Quot.sound]`.

## Boundaries

| Boundary | Node | Commit | Public outputs | Focused check | Axioms |
|---|---|---|---|---|---|
| B001 | N01a | `cbaa995a` | `Center.Native.FinitePoint.{order, matrix, translation, sign}` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B002 | N01b | `cbaa995a` | `Center.Native.FinitePoint.matrix_order` | same | within bounds |
| B003 | N01c | `cbaa995a` | `Center.Native.FinitePoint.matrix_translation` | same | within bounds |
| B004 | N01d | `cbaa995a` | `Center.Native.FinitePoint.matrix_det` | same | within bounds |
| B005 | N01e | `cbaa995a` | `Center.Native.FinitePoint.invariant_character` | same | within bounds |
| B006 | N01f | `de4d81f5` | `Center.Native.FinitePoint.{cyclicAction, cyclicAction_nat, cyclicMulAction, cyclicContinuous}` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B007 | N01g | `6ce448d0` | `Center.Native.FinitePoint.Space` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B008 | N01h | `6ce448d0` | `Center.Native.FinitePoint.{orbitMap, orbitMap_apply}` | same | within bounds |
| B009 | N01k | `6ce448d0` | `Center.Native.FinitePoint.translation_character` | same | within bounds |
| B010 | N02a | `928bbdc4` | `EquivariantQuotientGeometry.{finiteFreeCover, finiteFreeCover_degree}` | `lake.sh build Lib.Topology.Covering.FiniteQuotientGeometry`: `Build completed successfully (8708 jobs).` | within bounds |
| B011 | N02b | `78fc26da` | `EquivariantQuotientGeometry.{quotientAtlas, quotientAtlas_smooth, unitTorusAtlas, unitTorusSmooth}`, `SingularIntegralCohomology.torus` | `lake.sh build Lib.Topology.Covering.FiniteQuotientGeometry Lib.AlgebraicTopology.SingularCochains.IntegralRing`: `Build completed successfully (8795 jobs).` | within bounds |
| B012 | N02c | `5383de2a` | `IntegralCellularCohomology.{subspace, inclusion, relativeChains, relativeHomology, relativeMap, relativeMap_projection}`, `OrientedManifoldCohomology.{relativeRestriction, Orientation, coverLocalMap, localDegreePreserving, actionOrientation, quotientOrientation}`; **not** `localCoverMap`, `quotientOrientation_local` (return R1 below; supplied as `localCoverMapOfT1`, `quotientOrientation_localOfT1`) | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.Basic Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8811 jobs).` | within bounds |
| B013 | N03a | `427d3851` | `Center.Native.FinitePoint.cyclicAction_free` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8713 jobs).` | within bounds |
| B014 | N03b | `427d3851` | `Center.Native.FinitePoint.{orbitMap_cover, orbitMap_degree}` | same | within bounds |
| B015 | N03c | `427d3851` | `Center.Native.FinitePoint.space_compact` | same | within bounds |
| B016 | N03d | `427d3851` | `Center.Native.FinitePoint.space_connected` | same | within bounds |
| B017 | N03e | `49c7ad34` | `Center.Native.FinitePoint.Manifolds.{torusAtlas, torusSmooth, spaceAtlas, spaceSmooth, spaceSecondCountable, spaceT2}` | `lake.sh build Center.Native.FinitePointManifolds`: `Build completed successfully (8817 jobs).` | within bounds |
| B018 | N03f | — | **returned** (R2) | — | — |
| B019 | N04a | `5bce13c2` | `CyclicIntegralAlgebra.{primitiveCharacterEquiv, primitiveCharacterEquiv_symm}` | `lake.sh build Lib.RepresentationTheory.CyclicIntegralAlgebra`: `Build completed successfully (2404 jobs).` | within bounds |
| B020 | N04b | `5bce13c2` | `CyclicIntegralAlgebra.primitiveCharacterEquiv_fst` | same | within bounds |
| B021 | N04c | `5bce13c2` | `CyclicIntegralAlgebra.primitiveCharacterEquiv_snd` | same | within bounds |
| B022 | N04d | `432e7022` | `AffineCyclicQuotient.{Datum, charge, charge_apply, KernelTorus, splitting, splitting_fst, splitting_snd}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully (8800 jobs).` | within bounds |
| B023 | N04e | `e369bc67` | `SingularIntegralCohomology.{torusMap, affineTorusMap}`, `AffineCyclicQuotient.{linearPart, linearPart_apply, generator, generator_apply, splitting_generator}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient Lib.AlgebraicTopology.SingularCochains.IntegralRing`: `Build completed successfully (8800 jobs).` | within bounds |
| B024 | N04f | `7b2fdc9c` | `AffineCyclicQuotient.{orbitSetoid, QuotientSpace, projection, mappingTorusEquiv}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully (8800 jobs).` | within bounds |
| B025 | N04g | `7b2fdc9c` | `AffineCyclicQuotient.{unrolling, unrolling_apply, mappingTorusEquiv_projection, cover_square}` | same (one commit with B024: the recorded `mappingTorusEquiv` is built through the unrolling) | within bounds |
| B026 | N04h | `aea99fd7` | `SingularIntegralCohomology.{Coh, Hom, pullback, pushforward, evaluation, cup, Total, circle, character, frontFace, backFace, cupCochain}`; **not** `gradedRing`, `gradedRing_mul`, `totalPullback`, `totalPullback_of`, `circleGenerator`, `circleGenerator_period`, `cupCycle`, `cupCycle_cochain`, `cup_representative` (feasible, not done, see PROGRESS.md) nor `marking`, `marking_generator`, `gradedMarking`, `gradedMarking_product` (**returned**, R3) | `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing`: `Build completed successfully (8793 jobs).` | within bounds |
| B027 | N04i | — | blocked by R3 | — | — |
| B028 | N04j | — | blocked by R3 | — | — |
| B029 | N04k | — | blocked by R3 | — | — |
| B035 | N05f | `4acbc8a4` | `Center.Native.FinitePoint.Cohomology.{gamma, uClass, wClass, delta, alpha, beta, eta, a, theta, q, h, volume, zeta, t}` (new file `Center/Native/FinitePointCohomology.lean`) | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8809 jobs).` | within bounds |
| B036–B043 | N05g–N05n | `4acbc8a4` | `Center.Native.FinitePoint.Cohomology.{eta_three, eta_four, a_three, a_four, theta_zeta, gamma_a, gamma_theta, t_gamma}` (one commit with B035: eight one-line boundaries) | same | within bounds |
| B044, B045 (lattice part) | N06a, N06b | `90c77426` | `Center.Native.FinitePoint.Lattice.{exteriorOne, exteriorTwo}` (the cohomology outputs `basisOne`, `basisOne_apply`, `action_one`, `basisTwo`, `basisTwo_apply`, `action_two` follow in the next commit) | `lake.sh build Center.Native.FinitePointLattices`: `Build completed successfully (8716 jobs).` | within bounds (`[propext]`) |
| B046–B049 | N06c–N06f | `90c77426` | `Center.Native.FinitePoint.Lattice.{norm_1_1, norm_1_2, norm_2_1, norm_2_2}` | same | within bounds |
| B050, B051 | N06h, N06i | `90c77426` | `Center.Native.FinitePoint.Lattice.{etaKernel, kernel_exteriorOne, kernel_exteriorTwo}` | same | within bounds |
| B052–B057 | N06k, N06l, N06m, N06n, N06o, N06p | `90c77426` | `Center.Native.FinitePoint.Lattice.{range_exteriorOne_1, lambda, range_exteriorTwo_1, range_exteriorOne_2, range_exteriorTwo_2, cokernelOne, cokernelOne_mk, cokernelTwo, cokernelTwo_mk}` | same | within bounds |
| B044, B045 (cohomology part) | N06a, N06b | `73793fa1` | `Center.Native.FinitePoint.Cohomology.{basisOne, basisOne_apply, action_one, basisTwo, basisTwo_apply, action_two}` | `lake.sh build Center.Native.FinitePointLattices Center.Native.FinitePointCohomology`: `Build completed successfully (8809 jobs).` | within bounds |
| B065, B067 | N06ac, N06ad | `73793fa1` | `Center.Native.FinitePoint.Cohomology.{basisZero, basisZero_apply, action_zero, basisThree, basisThree_apply, action_three}` | same | within bounds |
| B066, B068 | N06g, N06j | `73793fa1` | `Center.Native.FinitePoint.Cohomology.{kernel_zero, kernel_three}` | same | within bounds |
| B058–B064 | N06v, N06w, N06x, N06y, N06z, N06aa, N06ab | `695c8d01` | `Center.Native.FinitePoint.Cohomology.{gammaEta_square, gammaEta_q, q_square, gamma_h, gamma_zeta, eta_h, eta_zeta}` | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8809 jobs).` | within bounds |
| B069–B073 | N06q, N06r, N06s, N06t, N06u | `10fb7958` | `Center.Native.FinitePoint.Cohomology.{actionPullback, invariants, invariants_iff, invariantBasis0, invariantBasis0_single, invariantBasis1, invariantBasis1_single, invariantBasis2, invariantBasis2_single, invariantBasis3, invariantBasis3_single, invariantBasis4, invariantBasis4_single}` | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8810 jobs).` | within bounds (all 13, and the FREE helper `orderedCup_four`) |
| B093, B094 | N09a, N09b | `2853b1e5` | `Center.Native.FinitePoint.Lattice.{etaLattice, kernel_character_pair, latticeCokernel, latticeCokernel_mk}` | `lake.sh build Center.Native.FinitePointLattices`: `Build completed successfully (8716 jobs).` | within bounds |
| B095–B097 | N09c, N09d, N09e | `dc8f3e3c` | `Center.Native.FinitePoint.MappingTori.{abelianCoordinates, abelianCoordinates_class, firstHomologyCoordinates, firstHomologyCoordinates_cover}` | `lake.sh build Center.Native.FinitePointMappingTori`: `Build completed successfully (8823 jobs).` | within bounds |
| B115 | N14b | `0ead2673` | `Center.Native.FinitePoint.Cohomology.{coverPullback, coverPullback_invariant}` | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8810 jobs).` | within bounds |
| B106–B109 | N12d, N12e, N12f, N12g | `30585482` | `SingularCohomologyCoverTransfer.{cohomologyTransfer, transfer_degree, transfer_norm, transfer_kernel_torsion}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully (8805 jobs).` | within bounds |
| B110 | N12h | `8403aa31` | `SingularCohomologyCoverTransfer.{rationalCoh, rationalPullback, rationalTransfer, rationalInvariants, rationalInvariantEquiv, rationalInvariantEquiv_val, rationalInvariantEquiv_inverse}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully (8805 jobs).` | within bounds (all 7) |
| B113 | N13c | `93b8255f` | `SingularCohomologyCoverTransfer.{degreeOneCharacter, degreeOneCharacter_loop}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully (8805 jobs).` | within bounds |
| B114 | N13d | `9122915c` | `AffineCyclicQuotient.{quotientPathConnected, torusEndpoint, torusEndpoint_lift, restriction_square}` (`restriction_square` stated through `endpointEquivOp`, see the note) | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully (8809 jobs).` | within bounds (all 4, and the helpers `latticeAddAction`, `isAddQuotientCoveringMap_torus`, `endpointCharacter`) |
| B116 | N14c | `58003cbe` | `Center.Native.FinitePoint.Cohomology.image_one` | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8823 jobs).` | within bounds (and the FREE helpers `mem_range_pullback_projection_iff`, `pullback_projection_eq`, `degreeOneCharacter_torusEndpoint`, `oppositeCharacter`; `range_coverPullback`) |
| B117 | N14d | `b206cf6b` | `Center.Native.FinitePoint.Cohomology.line_intersection_N14d` | `lake.sh build Center.Native.FinitePointCohomology`: `Build completed successfully (8823 jobs).` | within bounds |
| B209 (partial) | N24d | `d565dd69` | `CyclicCochainCone.{Complex, extendFunctor, extendComponent, extendNegative, extendHomology}` (the `CellularMappingTorus.*` outputs of N24d are not implemented: they depend on N19/N24c) | `lake.sh build Lib.Algebra.Homology.CyclicCochainCone`: `Build completed successfully (8798 jobs).` | within bounds (`Complex`: `[propext, Quot.sound]`) |
| B210 (partial) | N24e | `d565dd69` | `CyclicCochainCone.{Cycles, cycleOf, classOf, cone, coneComponent, cone_d}` (the `CellularMappingTorus.{q, q_component}` outputs are not implemented: they depend on N19/N24c) | same | within bounds |
| B228–B234 | N27a, N27b, N27c, N27d, N27e, N27f, N27g | `d565dd69` | `CyclicCochainCone.{coinvariants, kappa, includedCycle, includedCycle_val, kappa_class, invariants, rho, projectedCycle, projectedCycle_val, rho_class, kappa_injective, cone_exact, rho_surjective, splitting, splitting_apply, splitting_rightInverse, splitEquiv, splitEquiv_apply}` | same | within bounds (all 18) |
| B030 | N05a | `00eaf6c0` | `Center.Native.FinitePoint.Lattice.{coordinateMatrix, coordinateEquiv, coordinateEquiv_apply}` | `lake.sh build Center.Native.FinitePointLattices`: `Build completed successfully (8716 jobs).` | within bounds |
| B031 | N05b | `00eaf6c0` | `Center.Native.FinitePoint.Lattice.{kernelMatrix, kernelMatrix_restriction}` | same | within bounds |
| B032 | N05c | `2b0e5f8e` | `Center.Native.FinitePoint.MappingTori.{datum, kernelCoordinates, kernelCoordinates_apply, splitting, splitting_coordinates}` | `lake.sh build Center.Native.FinitePointMappingTori`: `Build completed successfully (8809 jobs).` | within bounds |
| B033 | N05d | `2b0e5f8e` | `Center.Native.FinitePoint.MappingTori.{monodromy, monodromy_apply, quotientEquiv, quotientEquiv_orbit, mappingEquiv}` | same | within bounds |
| B034 | N05e | `2b0e5f8e` | `Center.Native.FinitePoint.MappingTori.{unrolling, unrolling_real, cover_square}` | same | within bounds |
| B035–B073 | N05f–N06u | — | blocked by R3 (all consume the marked cohomology of N04h) | — | — |
| B077 | N07e | `20a520f1` | `SingularCohomologyCoverTransfer.{uctInjection, uct_exact, uct_zero, evaluation_positive}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully (8802 jobs).` | within bounds |
| B091 | N09f | `decc6ae7` | `Center.Native.FinitePoint.Lattice.kernel_witness_three` | `lake.sh build Center.Native.FinitePointLattices`: `Build completed successfully (8716 jobs).` | within bounds |
| B092 | N09g | `decc6ae7` | `Center.Native.FinitePoint.Lattice.kernel_witness_four` | same | within bounds |
| B134 | N16a | `522e1b1f` | `Center.Native.FinitePoint.Manifolds.{averaging, fixedPlane, rotatingPlane, planes_complement, planes_dimension}` | `lake.sh build Center.Native.FinitePointManifolds`: `Build completed successfully (8832 jobs).` | within bounds |
| B135 | N16b | `7dc11354` | `Center.Native.FinitePoint.Manifolds.{complexStructure, complexStructure_fixed, complexStructure_rotating}` | same | within bounds |
| B136 | N16c | `7dc11354` | `Center.Native.FinitePoint.Manifolds.complexStructure_square` | same | within bounds |
| B137 | N16d | `7dc11354` | `Center.Native.FinitePoint.Manifolds.complexStructure_commute` | same | within bounds |
| B350 | N36a | `6712fbd1` | `StabilizerNeighborhood.preciselyInvariant_exists` | `lake.sh build Lib.Topology.Covering.StabilizerNeighborhood`: `Build completed successfully (8710 jobs).` | within bounds |
| B351 | N36b | `6712fbd1` | `StabilizerNeighborhood.{Neighborhood, symmetrize, symmetrize_domain}` | same | within bounds |
| B352 | N36c | `6712fbd1` | `StabilizerNeighborhood.{neighborhoodAction, neighborhoodContinuous, baseChart, baseChart_mk, baseChart_openEmbedding, baseImage}` | same | within bounds |
| B353 | N36d | `3d070a25` | `StabilizerNeighborhood.{chart, chart_mk}` | same | within bounds |
| B354 | N36e | `3d070a25` | `StabilizerNeighborhood.chart_projection` | same | within bounds |
| B355 | N36f | `3d070a25` | `StabilizerNeighborhood.{fibreHomeomorph, fibreHomeomorph_mk}` | same | within bounds |
| B356 | N36g | `3d070a25` | `StabilizerNeighborhood.central_square` | same | within bounds |
| B382–B393 | N39a–N39l | `43442c95` | `EquivariantQuotientGeometry.{retraction, retraction_mk, inclusion, inclusion_mk, interval_quotient_open, quotientHomotopy, quotientHomotopy_mk, quotientHomotopy_zero, quotientHomotopy_one, retraction_inclusion, quotientHomotopy_fixed, quotientInclusion, quotientInclusion_mk, retraction_shrink, inclusion_shrink, homotopy_shrink}` (one commit: twelve one-declaration boundaries) | `lake.sh build Lib.Topology.Covering.FiniteQuotientGeometry`: `Build completed successfully (8708 jobs).` | within bounds |
| B394, B395, B398 | N40a, N40b, N40e | `d90c3a75` | `EquivariantQuotientGeometry.{finiteQuotient_t2, quotient_countable_basis, quotientLocalChart}` (one commit: three one-declaration boundaries) | `lake.sh build Lib.Topology.Covering.FiniteQuotientGeometry`: `Build completed successfully (8708 jobs).` | within bounds |
| B399 | N40f | `3d1839c8` | `EquivariantQuotientGeometry.quotient_locallyContractible` | same | within bounds |
| B396 | N40c | `3957d23c` | `EquivariantQuotientGeometry.{averagedMetric, averagedMetric_dist, averagedMetric_topology}` | same | within bounds |
| B397 | N40d | `c74254ef` | `EquivariantQuotientGeometry.{orbitMetric, orbitMetric_dist, orbitMetric_topology}` | same | within bounds |
| B364–B369 | N38a, N38d, N38e, N38f, N38n, N38o | `2adf1111` | `Center.Native.FinitePoint.Charts.{point, point_values, action_faithful, action_isometry, action_smooth, action_orientation, closed_projection_square, closed_t2, base_t2, generator_fixed}` (one commit: six short boundaries) | `lake.sh build Center.Native.FinitePointCharts`: `Build completed successfully` | within bounds |
| B371–B372 | N38b, N38c | `05677093` | `Center.Native.FinitePoint.Charts.{factor, factor_nat, stabilizerEquiv, stabilizerEquiv_val, torusAction_factor}` | same | within bounds |
| B373–B375 | N38g, N38h, N38i | `19788823` | `Center.Native.FinitePoint.Charts.{Radius, disc, basePoint, baseDisc, baseDisc_center, radius_cofinal, discAction, discAction_val, discContinuous, ChartSource, Neighborhood, chart, chart_mk, chart_projection}` | same | within bounds |
| B376–B381 | N38j, N01i, N01j, N38k, N38l, N38m | `0a7a3f8c` | `Center.Native.FinitePoint.Charts.{Fibre, centralSubset, centralFibreHomeo, centralFibreHomeo_val, fibreHomeo, fibreHomeo_orbit, fibreInclusion, centralInclusion, centralInclusion_mk, central_square, baseDisc_mono, shrink, chartShrink, shrinking_square, chartShrink_mk, punctured_regular}` | same | within bounds |
| B370 | N38p | `32f2b26c` | `StabilizerNeighborhood.centralizer_inl` | `lake.sh build Lib.Topology.Covering.StabilizerNeighborhood`: `Build completed successfully` | within bounds |
| B400, B402, B404–B413 | N41a, N41c, N41e–N41n | `d4360163` | `Center.Native.FinitePoint.Charts.{retraction, retraction_chart, retraction_shrink, neighborhoodAtlas, fibreAtlas, neighborhood_t2, fibre_t2, neighborhood_secondCountable, fibre_secondCountable, neighborhood_metrizable, fibre_metrizable, neighborhood_locallyContractible, fibre_locallyContractible}` (one commit: twelve short boundaries; B401 N41b and B403 N41d need the hyperbolic radial contraction of N37e–g) | `lake.sh build Center.Native.FinitePointCharts`: `Build completed successfully` | within bounds |
| B435–B442 | N46a–N46h minus N46h | `326c1ef8` | `EquivariantQuotientGeometry.{centralSlice, slice, slice_apply, retraction_slice, retraction_centralSlice, centralSlice_homotopy, centralSliceCohomologyIso, centralSliceCohomologyIso_hom, slice_cohomology, slice_shrink}` (B435–B441; B442 N46h needs N43d) | `lake.sh build Lib.Topology.Covering.FiniteQuotientGeometry`: `Build completed successfully` | within bounds |
| B433 | N45d | `db7d9472` | `Center.Native.FinitePoint.Charts.canonicalFibreHomeo` | `lake.sh build Center.Native.FinitePointCharts`: `Build completed successfully` | within bounds |
| B361, B363 | N37e, N37g | `a0180db0` | `StabilizerNeighborhood.{hyperbolicExp, hyperbolicExp_zero, hyperbolicExp_formula, hyperbolicExp_distance, radialContraction, radial_zero, radial_one, radial_center, radial_shrinks}` | `lake.sh build Lib.Topology.Covering.StabilizerNeighborhood`: `Build completed successfully` | within bounds |
| B401, B403 | N41b, N41d | `8a77adaa` | `Center.Native.FinitePoint.Charts.{contraction, contraction_zero, contraction_one, contraction_fixed, retraction_inclusion, contraction_chart, contraction_shrink}` | `lake.sh build Center.Native.FinitePointCharts`: `Build completed successfully` | within bounds |
| B082–B083 | N08a, N08b | `f5fa6a89` | `AffineCyclicQuotient.{Relations, Pi, translate, liftGenerator, deckAction, deckAction_translate, deckAction_generator}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully` | within bounds |
| B084–B085 | N08c, N08d | `ee6813e7` | `AffineCyclicQuotient.{normalForm_exists, normalForm_unique}` | same | within bounds |
| B089–B090 | N08h, N08i | `dac88793` | `SingularCohomologyCoverTransfer.{firstHurewicz, firstHurewicz_loop, abelianPi1Map, firstHurewicz_natural}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully` | within bounds |
| B088 | N08g | `107cacd8` | `AffineCyclicQuotient.{LatticeCokernel, AbelianPresentation, abelianClass, abelianEquiv, abelianEquiv_translate, abelianEquiv_generator}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully` | within bounds |
| B111–B112 | N13a, N13b | `682f19b3` | `AffineCyclicQuotient.{characterRestriction, characterRestriction_apply, characterRestriction_range}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully` | within bounds |
| B235–B236 | N28a, N28b | `84384cde` | `Center.Native.FinitePoint.Lattice.{cubeBasisMatrix, cubeBasisMatrix_det, cubeBasisMatrix_conjugacy}` | `lake.sh build Center.Native.FinitePointLattices`: `Build completed successfully` | within bounds |
| B237 | N29a | `17e29ee4` | `Center.Native.FinitePoint.Polyhedron.{parityLattice, latticeEquiv, latticeEquiv_apply, latticeEquiv_symm}` | `lake.sh build Center.Native.FinitePointPolyhedron`: `Build completed successfully` | within bounds |
| B141 | N17 | `71385d7c` | `CyclicIntegralAlgebra.{matrix_index, gram_det, mixed_gram_det, scaled_perfect_index, scaled_perfect_mixed_index, pairing_obstructs, odd_square_obstructs, index_two_line, matrix_range_representation}` | `lake.sh build Lib.RepresentationTheory.CyclicIntegralAlgebra`: `Build completed successfully (2404 jobs).` | within bounds |

Representation helpers (not public outputs, same file): `order_pos`, `generatorMap`, `generatorMap_iterate`,
`generatorMap_iterate_order`, `continuous_generatorMap`, `generator`, `generator_apply`,
`generator_pow_apply`, `generator_pow_order` (B006); `latticeTranslation`, `unitTorusMk`,
`continuous_unitTorusMk`, `isOpenMap_unitTorusMk`, `unitTorusMk_surjective`, `unitCircle_coe_eq_iff`,
`unitTorusMk_eq_iff`, `unitTorusCover` (B011); `restrict`, `restrict_inclusion` (B012, Basic.lean);
`chainFunctor`, `relativeChainsIso`, `relativeHomologyEquiv` and its naturality, the sheet section
(`sheetMap`, `sheetInclusionMap`, `sheetLocalMap`, `sheetLocalMap_eq`, `sheetLocalMap_homeomorph`, …),
`coverSheet`, `localCoverMapAt`, `localCoverMapAt_apply`, `localCoverMapOfT1`, `restriction_relativeHomologyMap`,
`orbitMorphism`, `quotientLocalGenerator`, `quotientLocalGenerator_eq`, `quotientOrientation_localOfT1`
(B012, OrientedManifold.lean).

Implementation notes:
- B012: `relativeChains` is declared `abbrev` (same constant, type and body as the recorded `def`): the
  rewriting of composites through the cokernel projection needs it reducible.
- B012: `quotientAtlas` carries `@[instance_reducible]` (Lean's lint for class-valued definitions); same
  signature. Likewise `averagedMetric` (B396) and `orbitMetric` (B397); both are built as
  `MetricSpace.replaceTopology` of a core metric, so `averagedMetric_topology` and `orbitMetric_topology`
  hold by `rfl`.
- B394–B399 helpers (same file): `exists_disjoint_invariant_nhds`; `averagedDist` with `_self`, `_comm`,
  `_triangle`, `_nonneg`, `_smul`, `_eq_zero`, `_continuous`, `dist_le_averagedDist`, `averagedMetricCore`,
  `averagedMetricCore_topology`, `averagedMetric_smul`; `orbitDist` with `orbitDist_le`, `exists_orbitDist_eq`,
  `le_orbitDist`, `_nonneg`, `_self`, `_smul_left`, `_smul_right`, `_comm`, `_triangle`, `_eq_zero`,
  `_lt_iff`, `orbitQuotientDist`, `orbitQuotientDist_mk`, `orbitMetricCore`, `orbitMetricCore_topology`.
- B012: `OrientedManifold.lean` does not yet import `Lib.AlgebraicTopology.CellularCohomology.FreeAction`
  (recorded in its final import list; the file is created by N10h/B102). The import will be added
  when that file exists.
- B364: `Center/Native/FinitePointCharts.lean` imports `Center.Native.FinitePointQuotients` in place of the
  recorded `Center.Native.FinitePointCohomology` (blocked by R2/R3; the file does not exist). The
  carrier of `baseDisc i r` is `(↑) '' (baseMk '' disc)` (equal to the recorded image of the composite).
  The chart (N38h) is built directly from `closedLocalTriv` of RegularFibre.lean rather than through
  `StabilizerNeighborhood.chart`. `action_smooth` uses the real-analytic structure
  `IsManifold 𝓘(ℝ, ℂ) ω ℍ` declared as an instance in the file (`upperHalfPlane_isManifold_real`).
  Helpers (same file): `point_zero_coe`, `point_one_coe`, `action_induction`, `contMDiff_real_of_complex`,
  `sl_smul_eq_gl_smul`, `mfderiv_eq_fderiv_ofComplex`, `det_fderiv_sl_smul`, `det_comp_pos`,
  `base_locallyCompact`, `gen`, `gen_pow_order`, `gen_smul_point`, `factor_apply`, `factor_ofAdd_one`,
  `factor_mem_stabilizer`, `gen_pow_ne_one`, `c₁_gt_one`, `t₁_sq`, `factor_injective`,
  `point_zero_mem_closedTile`, `point_one_mem_closedTile`, `gen_pow_inv`, `exists_pow_of_mem_stabilizer`,
  `factor_surjective_stabilizer`, `cyclicAction_ofAdd_one`, `torusAction_gen_pow`, `mem_disc_iff`,
  `point_mem_disc`, `mem_baseDisc`, `continuous_baseCoe`, `factor_smul_mem_disc`, `sourceMk`,
  `exists_of_closedLocalTriv_eq`, `closedLocalTriv_disc_smul`, `chartMap` (+ `_mk`, `_continuous`,
  `_injective`, `_isOpenMap`, `_range`, `_isOpenEmbedding`), `mem_stabilizer_of_smul_mem_disc`, `chart_val`,
  `exists_factor_smul_of_baseMk_eq`, `mem_centralSubset_of_chart_mem`, `chart_centralSubset_mem`,
  `fibreAt_point_mem_fibre`, `fibreAt_point_cyclicAction`, `fibreMap` (+ `_orbit`, `_continuous`,
  `_injective`, `_surjective`), `disc_mono`, `gen_pow_smul_eq_self`.
- B400–B413: `FinitePointCharts.lean` additionally imports `Center.Native.FinitePointManifolds`,
  `Lib.Geometry.Manifold.ChartedSpace.LocallyContractible`, `Lib.Analysis.Normed.LocallyContractible`.
  Helpers: `torusAtlas'`, `modelLinearEquiv`, `modelEquiv`, `modelProdAtlas`, `sourceAtlas`,
  `source_free`, `chartSourceAtlas`, `chartSource_secondCountable`, `metrizableSpace_of_metricSpace`,
  `chartSource_metrizable`, `space_metrizable`, `source_locallyContractible`,
  `torus_locallyContractible`, `chartSource_locallyContractible`, `space_locallyContractible`,
  `locallyContractible_of_homeomorph`.
- B435–B441 helpers (FiniteQuotientGeometry.lean): `contractionHomotopy`, `centralSliceHomotopyEquiv`,
  `centralSliceCohomologyIso_inv`.
- B361/B363: `StabilizerNeighborhood.lean` additionally imports `Mathlib.Analysis.SpecialFunctions.Artanh`.
  Helpers: `discCoord`, `norm_discCoord`, `norm_discCoord_lt_one`, `discCoord_zero`, `tanh_nonneg_of_nonneg`,
  `norm_discCoord_of_pos`, `continuous_tanh`, `continuous_discCoord`, `invDiscCoord`, `invDiscCoord_zero`,
  `norm_invDiscCoord`, `discCoord_invDiscCoord`, `invDiscCoord_discCoord`, `continuousOn_artanh`,
  `continuousOn_invDiscCoord`, `cayley`, `cayleyInv`, `coe_eq_re_add_im`, `one_sub_ne_zero_of_norm_lt_one`,
  `cayley_zero`, `cayley_im`, `cayley_im_pos`, `cayley_sub_coe`, `norm_cayley_sub_coe`,
  `cayleyInv_denom_ne_zero`, `norm_cayleyInv_lt_one`, `cayley_cayleyInv`, `cayleyInv_cayley`,
  `continuous_cayley_comp`, `continuous_cayleyInv_coe`, `hyperbolicExp_coe`, `hyperbolicExp_symm_apply`,
  `radialContraction_apply`, `hyperbolicExp_symm_self`.
- B401/B403: the equivariance of the radial contraction is proved for the Möbius action
  (`StabilizerNeighborhood.radialContraction_sl_smul`, with `slDenom`, `sl_smul_coe`, `sl_det`,
  `slDenom_ne_zero`, `sl_sub_sl`, `rotationFactor`, `slDenom_conj`, `norm_rotationFactor`, `sl_smul_conj`,
  `cayleyInv_sl_smul`, `invDiscCoord_mul_of_norm_eq_one`, `hyperbolicExp_symm_sl_smul`,
  `hyperbolicExp_sl_smul`, commit `b1240deb`), not through the general N37f. Helpers in
  FinitePointCharts.lean: `ell`, `gen_pow_smul`, `factor_smul_eq`, `ell_pow_smul_point`, `discContraction`
  (+ `_val`, `_equivariant`, `_zero`, `_one`, `_center`), `discCenter`, `discCenter_fixed`,
  `sourceContraction`, `contraction_apply`, `chart_inclusion_val`, `exists_central_of_mem_fibre`.
- B082–B085 helpers (AffineQuotient.lean): `translate_mul`, `translate_zero`, `translate_neg`,
  `liftGenerator_conj`, `liftGenerator_pow_m`, `liftGenerator_mul_translate`,
  `liftGenerator_pow_mul_translate`, `realMatrix` (+ `_pow`, `_pow_m`, `_mulVec_cast`), `translationHomeo`
  (+ `_apply`), `continuous_realMatrix_mulVec`, `affineShift`, `realMatrix_mulVec_affineShift`,
  `realMatrix_pow_mulVec_affineShift`, `affineHomeo` (+ `_apply`, `_symm_apply`, `_pow_apply`),
  `deckGenerator`, `deckGenerator_relations`, `translate_mul_liftGenerator_pow`, `liftGenerator_pow_eq`,
  `normalForm_mul`, `cyclicCharacter` (+ `_translate`, `_liftGenerator`), `translate_injective`.
- B237: `Center/Native/FinitePointPolyhedron.lean` created with the single import
  `Center.Native.FinitePointLattices`; the recorded `Lib.Geometry.Convex.PolytopeRadial` does not exist
  (it is created by a later node). Helper: `mem_parityLattice_iff`.
- B088 helpers (AffineQuotient.lean): `abelianClass_add`, `abelianClass_smul`, `abelianClass_eq`,
  `abelianClass_mulVec`, `abelianClass_v`, `abelianGenerator_relations`, `toAbelianPresentation`
  (+ `_translate`, `_liftGenerator`, `_normalForm`), `translate_zpow`, `translateAb` (+ `_apply`, `_mulVec`),
  `cokernelAb`, `pairAb` (+ `_apply`, `_apply'`), `span_le_ker_pairAb`, `exists_normalForm_zpow`.
- B089–B090 helpers: `abelianPi1Map_loopClass`, `pushforward_eq_inducedHomology`.
- B370: the proof lives in the new file `Lib/GroupTheory/FreeProduct/Centralizer.lean`
  (`Monoid.CoprodI.{NeWord.toWord_eq_of_prod_eq, NeWord.toList_eq_of_prod_eq, NeWord.fst_eq_of_prod_eq,
  NeWord.head_eq_of_prod_eq, NeWord.replaceHead_last, NeWord.mulHead_last, NeWord.exists_prod_mul_of,
  NeWord.fst_eq_of_commute, NeWord.mul_head_ne_one_of_commute, exists_eq_of_of_commute, centralizer_of}`,
  `Monoid.Coprod.{Factor, toCoprodI, ofCoprodI, toCoprodI_inl, toCoprodI_inr, ofCoprodI_of_false,
  ofCoprodI_of_true, ofCoprodI_comp_toCoprodI, toCoprodI_comp_ofCoprodI, equivCoprodI,
  equivCoprodI_apply, equivCoprodI_symm_apply, centralizer_inl}`), imported by
  `Lib/Topology/Covering/StabilizerNeighborhood.lean` (one import added to the recorded list);
  `StabilizerNeighborhood.centralizer_inl` is the recorded wrapper.
- B014: `Center/Native/FinitePointQuotients.lean` imports `Lib.Topology.Covering.FiniteQuotientGeometry`
  (not in its recorded import list, but N03b's recorded dependency `finiteFreeCover` lives there; no
  signature or visibility changes, isolation respected).
- B017: `Center/Native/FinitePointManifolds.lean` imported `Center.Native.FinitePointQuotients` until
  B032 created the recorded `Center.Native.FinitePointMappingTori` (switched in `2d05133e`). Helpers: `affineCap_unitTorusMk`,
  `contMDiff_affineCap`, `contMDiff_cyclicAction` (Center) and `latticeTranslation_contMDiff`,
  `contMDiff_unitTorusMk`, `unitTorus_contMDiff_of_comp`, `unitTorus_contMDiff_of_lift` (Lib).

- B023: `Lib/Topology/MappingTorus/AffineQuotient.lean` imported `Lib.AlgebraicTopology.SingularCochains.IntegralRing`
  until B077 created the recorded `CoverTransfer` (switched in `50b2c5ff`). Helpers in
  AffineQuotient.lean: `charge_continuous`, `character_eq_sum`, `charge_smul_vector`, `charge_v_smul`,
  `charge_torusMap`, `sign_mul_self`, `sign_smul_sign_smul`, `mem_kernelTorus`, `splitting_symm_apply`,
  `torusMap_mem_ker`, `torusMap_pow_apply`, `torusMap_one_apply`, `charge_torusMap_pow`, `shift`,
  `linearPart_pow_apply`, `linearPart_zpow_m`, `unrollingReal`, `circleMk`, `unrolling_shift`,
  `toMappingTorus`, `ofCylinder`, `ofCylinder_deck`, `ofMappingTorus`, and the section
  `MappingTorus.conj`/`conjugate` (commit `2da4ff53`); in IntegralRing.lean: `torusMap_apply`,
  `torusMap_coe`, `torusMap_add`, `torusMap_sub`, `affineTorusMap_apply`.
- B019: `CyclicIntegralAlgebra.lean` was first written with the legacy header; the recorded `module`
  header (`public import`, `@[expose] public section`) is in place since `32ded8f7`.
- B134–B137: helpers in FinitePointManifolds.lean: `realLin`, `realLin_pow_order`, `order_eq_succ`,
  `sum_pow_succ`, `realLin_mul_sum`, `realLin_mul_averaging`, `sum_mul_realLin`, `averaging_mul_realLin`,
  `averaging_mul_realLin_pow`, `averaging_idem`, `mem_fixedPlane_iff`, `fixedPlane_eq_span`,
  `fixedPlane_generators_linearIndependent`, `rotatingQuarter` (+ `_apply`, `_zero_apply`, `_one_apply`,
  `_mem`, `_sq_zero`, `_sq_one`), `realLin_mem_rotatingPlane`, `rotatingStructure` (+ `_val`, `_sq`),
  `fixedStructure` (+ `_zero`, `_one`, `_sq`), `planesEquiv`, `complexStructure_apply_fixed`,
  `complexStructure_apply_rotating`, `complexStructure_apply`, `rotating_three`, `rotating_four`,
  `realLin_one_add_injective`.
- B350–B356: helpers in StabilizerNeighborhood.lean: `neighborhoodAction_smul_val`, `baseChart_injective`,
  `baseChart_isOpenMap`, `chartMap` (+ `_mk`, `_continuous`, `_injective`, `_image`, `_isOpenMap`,
  `_isOpenEmbedding`, `_range`), `fibreMap` (+ `_mk`, `_mem_fibre`, `_injective`, `_surjective`,
  `_image_eq`, `_subtype_image`).
- B026: helpers in IntegralRing.lean: `cochainFunctional` (+ `_apply`, `_zero`, `_add`, `_sub`),
  `cochain_ext`, `isClosedFunctional_cochainFunctional`, `cocycleEvaluation` (+ `_cycleClass`,
  `_coboundary`), `evaluation_cocycleClass`. B077: `singularChains_free` instance,
  `evaluation_toAddMonoidHom_ker`, `chains_d_zero_zero`, `zeroCycle`, `zeroClass`, `zeroClass_boundary`.
- B030: `Center/Native/FinitePointLattices.lean` imports `Lib.RepresentationTheory.CyclicIntegralAlgebra`
  (N05a's recorded dependency `primitiveCharacterEquiv`, absent from the recorded import list).
- B032: `Center/Native/FinitePointMappingTori.lean` imports `Center.Native.FinitePointLattices` in place of
  the recorded `Center.Native.FinitePointCohomology` (N05f, blocked by R3).

## Continuation: seat `stage6-cone-points-2`

Model: Claude Opus 5.5 (effort high). Worktree `/home/goblin/hopf-stage6-cone-points-2`, branch
`seat/stage6-cone-points-2`, from `center/native@75930f3b` (the first seat's 117 boundaries merged).

Verified before editing:

- `git rev-parse HEAD` = `75930f3bca77786819d804379750543b72308c51` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CONE_POINTS_LEDGER.md` = `f9c19765d4c2642f000633a5cde74ef82b7553eb909924484d3009b4e838a82c` (the reviewed hash).

Builds through `/home/goblin/seats/stage6-cone-points-2/lake.sh` (cores 16–19, no `-j`) with the git
environment triple exported; axiom lines from `lake.sh env lean` on a scratch file under
`/home/goblin/seats/stage6-cone-points-2/scratch/` printing `#print axioms` of every public output.
Scope: the nodes the first seat listed as "not implemented, not returned", in ledger order; the 261
nodes of the R2/R3 closure (`deps2.py N03f N04h`) are not touched.

| Boundary | Node | Commit | Public outputs | Focused check | Axioms |
|---|---|---|---|---|---|
| B074 | N07a | `ba123a7a` | `SingularIntegralCohomology.{cap, cap_cup_evaluation}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing`: `Build completed successfully (8793 jobs).` | within bounds |
| B075 | N07b | `a14a1819` | `OrientedManifoldCohomology.{absoluteRestriction, fundamentalClass, fundamentalClass_local, fundamentalClass_unique}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8811 jobs).` | within bounds |
| B078 | N07g | `3ac79d13` | `OrientedManifoldCohomology.cover_fundamentalClass` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8811 jobs).` | within bounds |
| B079 | N07h | `92563c50` | `OrientedManifoldCohomology.cover_pairing` | same (`8811 jobs`) | within bounds |
| B080 | N07i | `086bbf29` | **partial**: `IntegralCellularCohomology.FiniteCWType` (the recorded constructor); `OrientedManifoldCohomology.smooth_finiteCWType` returned (R4) | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.Basic Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8811 jobs).` | (a definition of a `Prop`) |
| B076 | N07c | — | not implemented: blocked on register P-1 (unconditional Poincaré duality; Lib has only `PoincareDuality.IsPoincareDuality`). Not a return. | — | — |
| B081 | N03g | — | not implemented: `torus_fundamentalClass` names `torusOrientation` (N03f, returned R2) and `space_finiteCWType` needs `smooth_finiteCWType` (R4) or the explicit cells (N29h–i). Blocked. | — | — |
| B086 | N08e | `10d02748` | `AffineCyclicQuotient.{universalProjection, Deck, deckEquiv, deckEquiv_val}` | `lake.sh build Lib.Topology.MappingTorus.AffineQuotient`: `Build completed successfully (8806 jobs).` | within bounds |
| B087 | N08f | `8c8a9137` | **returned (R5)**; supplied in corrected form as `AffineCyclicQuotient.{endpointEquivOp, endpointEquivOp_lift}` (`≃* (Pi D)ᵐᵒᵖ`, lift lemma through `.unop`) | same (`8806 jobs`) | within bounds |
| B101 | N10f | `9208e54d` | `IntegralCellularCohomology.cellularEuler` (recorded constructor) | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.Basic`: `Build completed successfully (8794 jobs).` | within bounds |
| B102 | N10h | `8801a79d` | `FreeCellularAction.{liftedCW, lifted_cell_count, liftedFinite, lifted_euler}` | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.FreeAction Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8812 jobs).` | within bounds |
| B103 | N12a | `2bc09fb1` | `SingularCohomologyCoverTransfer.{SimplexLift, simplexLift_card}` | `lake.sh build Lib.AlgebraicTopology.SingularCochains.CoverTransfer`: `Build completed successfully (8802 jobs).` | within bounds |
| B104 | N12b | `2bc09fb1` | `SingularCohomologyCoverTransfer.{simplexLift_face, simplexLift_face_val}` | same | within bounds |
| B105 | N12c | `2bc09fb1` | `SingularCohomologyCoverTransfer.{chainTransfer, chainTransfer_simplex}` | same | within bounds |
| B119, B125–B131 | N15b, N15h, N15i, N15o, N15p, N15j, N15k, N15l | — | returned (R6); N15p additionally needs mod-two Poincaré duality (the mod-two analogue of register P-1) | — | — |
| B183 | N21a | `95c32215` | `CellularResolution.{leftFunctions, rightFunctions, leftCoordinates, rightCoordinates, leftAction, rightAction, inversion, inversion_apply}` | `lake.sh build Lib.RepresentationTheory.Homological.CellularResolution`: `Build completed successfully (8797 jobs).` | within bounds |
| B184 | N21b | `95c32215` | `CellularResolution.{forgotten, evaluationIso, evaluationIso_apply, evaluationIso_inverse}` | same | within bounds |
| B185 | N21c | `95c32215` | `CellularResolution.forgotten_projective` | same | within bounds |
| B186 | N21d | `95c32215` | `CellularResolution.{augmentationScalar, augmentationSection, augmentationSection_rightInverse, augmentedKernel, kernelSection, kernelSection_rightInverse}` | same | within bounds |
| B187 | N21e | `95c32215` | `CellularResolution.coinduced_acyclic` | same | within bounds |
| B188 | N21f | `95c32215` | `CellularResolution.{zeroHomology, augmentationHom, augmentationHom_apply}` | same | within bounds |
| B190 | N22a | `05606c86` | `CellularResolution.{doubleComplex, doubleRow}` | `lake.sh build Lib.RepresentationTheory.Homological.CellularResolution`: `Build completed successfully (8797 jobs).` | within bounds |
| B191 | N22b | `05606c86` | `CellularResolution.{total, totalCoordinates}` | same | within bounds |
| B192 | N22c | `05606c86` | `CellularResolution.{component, component_coordinates, total_d}` | same | within bounds |
| B012 (completion, re-frozen ledger) | N02c | `a341e450` | `OrientedManifoldCohomology.{localCoverMap, quotientOrientation_local}` with the amended `[T2Space _]` signatures (`localCoverMap` is the recorded constructor `localCoverMapOfT1 n p hp x`; `quotientOrientation_local` from `quotientOrientation_localOfT1`; the `…OfT1` declarations stay, the recorded constructor uses `localCoverMapOfT1`) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8812 jobs).` | within bounds |
| B018a | N03fa | `07ed13ac` (with `1ce8cdb7`, `66ff1075`) | `OrientedManifoldCohomology.{Euclidean4, euclideanCoordinates, euclideanCoordinates_apply, homeomorphLocalMap, coordinateVertex, coordinateFaceVector, coordinateRadialFace, coordinateRadialFace_apply, coordinateSphereCycle, coordinateSphereCycle_closed, coordinateSphereGenerator, coordinateSphereMarking, coordinateSphereMarking_apply, euclideanRadial, euclideanRadial_apply, euclideanPsi, euclideanPsi_apply, euclideanLocalGenerator, euclideanLocalGenerator_normalization}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018b | N03fb | `498229ae` | `OrientedManifoldCohomology.{euclideanBall, euclideanBallBoundary, euclideanBallBoundary_apply, euclideanBallClass, euclideanBallClass_boundary}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018c | N03fc | `00682d2a` | `OrientedManifoldCohomology.{euclideanOrientation, euclideanOrientation_local}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018d | N03fd | `affdb790` | `OrientedManifoldCohomology.euclideanOrientation_translation` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018e, B018f | N03fe, N03ff | `da2501a1` | `OrientedManifoldCohomology.{coveringLocalEquiv, coveringLocalEquiv_sheet, coveringLocalEquiv_naturality}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018g, B018h | N03fg, N03fh | `01423a63` | `OrientedManifoldCohomology.{coveringOrientation, coveringOrientation_local}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018i–B018l | N03fi–N03fl | `7bd7c183` | `OrientedManifoldCohomology.{positiveSphereAction, euclideanPsi_linear, affineHomeomorph, affineHomeomorph_apply, affineRecentered, affineRecentered_nonzero, affineRecenteredHomotopy, affineRecenteredHomotopy_apply, euclideanOrientation_affine}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018m–B018o | N03fm–N03fo | `c4510310` | `OrientedManifoldCohomology.{integerTranslations, integerTranslations_apply, euclideanTorusProjection, euclideanTorusCover, euclideanTorusSurjective, euclideanTorusDeck, euclideanTorusOrbit, torusOrientation, torusOrientation_local}` | `lake.sh build Lib.AlgebraicTopology.SingularHomology.OrientedManifold`: `Build completed successfully (8913 jobs).` | within bounds |
| B018p–B018r, B018, B018s | N03fp–N03fr, N03f, N03fs | `2a757800` | `Center.Native.FinitePoint.Manifolds.{orientationOrderNeZero, affineLinearLift, affineLinearLift_apply, affineLinearLift_det, affineLift, generatorHomeomorph, affineLift_square, generator_preserves_orientation, cyclicAction_preserves_orientation, cyclicAction_orientation, torusOrientation, spaceOrientation, cover_orientation, spaceOrientation_local}` | `lake.sh build Center.Native.FinitePointManifolds`: `Build completed successfully`; importer `Center.Native.FinitePointCharts`: `Build completed successfully (9190 jobs).` | within bounds (`orientationOrderNeZero`: `[propext]`) |
| B197–B203 | N23a–N23g | `1e4817c8` | `CyclicIntegralAlgebra.{periodicResolution, periodicResolution_complex, periodicHomIso, periodic_d, norm_apply, cyclic_coefficient_recurrence, norm_generator_powers, norm_matrix}` | `lake.sh build Lib.RepresentationTheory.CyclicIntegralAlgebra`: `Build completed successfully` | within bounds |
| B204 | N23h | `80945406` | `CellularResolution.{cyclicComponent, cyclicComponent_periodic, cyclicTotal_d}` | `lake.sh build Lib.RepresentationTheory.Homological.CellularResolution`: `Build completed successfully (8797 jobs).` | within bounds |
| B205, B211–B219 | N25a, N25d, N25j, N25b, N25c, N25e–N25i | `9e7076f9` | `SubdividedCircleChains.{subdivided, vertices, edges, above_one, boundary_edge, H, H_vertex, oneVertex, vertex, edge, oneVertex_d, oneVertex_above, J, J_vertex, J_edge, K, K_vertex, K_edge, KJ, homotopy, homotopy_zero_one, homotopy_other, tensorHomotopy, dualJ_vertex, dualJ_edge}` | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.SubdividedCircle`: `Build completed successfully (1604 jobs).` | within bounds (`oneVertex`, `vertex`, `edge`, `oneVertex_d`, `oneVertex_above`: `[propext, Quot.sound]`) |
| B238–B241 | N29b–N29e | `747e15e4` | `Center.Native.FinitePoint.Polyhedron.{ambient, latticePoint, polyhedron, voronoi, nearest_point, translate, tiling_cover, tiling_interiors, face_translation}` | `lake.sh build Center.Native.FinitePointPolyhedron`: `Build completed successfully (8717 jobs).` | within bounds |
| B242, B243 | N29f, N29g | `61d5f75a` | `Center.Native.FinitePoint.Polyhedron.{vertexRepresentative, normalize, normalize_translate, lexLE, leastVertex, leastVertex_spec, normalize_formula, vertexLabels, edgeLabels, faceLabels, faceOrbitLabels, orbit_exhaustion, faceOrbitLabels_card}` | `lake.sh build Center.Native.FinitePointPolyhedron`: `Build completed successfully (8717 jobs).` | within bounds (`lexLE`: none; `vertexLabels`, `edgeLabels`: `[propext]`) |
| B244 | N29j | `d2d86144` | `PolytopeRadial.{polytope, radius, radialHomeomorph, radialHomeomorph_zero, radialHomeomorph_ray, unitBallHomeomorph, unitBallHomeomorph_value}` | `lake.sh build Lib.Geometry.Convex.PolytopeRadial`: `Build completed successfully` | within bounds |
| B329 | N34b | `5b08fb37` | `PolyhedralCellSubdivision.{Region, regionCube, regionCube_distinguished, regionCube_other}` | `lake.sh build Lib.AlgebraicTopology.CellularCohomology.PolyhedralSubdivision`: `Build completed successfully (8915 jobs).` | within bounds |

### Implementation notes (continuation)

- B074 helpers (IntegralRing.lean): `boundary_capChain_of_cycle`, `boundary_capChain_of_closed`,
  `boundary_capChain_coboundary`, `capChain_cycle`, `capCycleMap` (+ `_val`),
  `cycleClass_capCycleMap_boundary`, `capCocycleHom` (+ `_cycleClass`, `_add`, `_coboundary`),
  `capCohomology` (+ `_cocycleClass`), `cap_of_le`, `cast_capCohomology`. `cap X r n` is
  `capCohomology X r (n - r) n` for `r ≤ n` and `0` for `r > n`.
- B075 (OrientedManifold.lean): all dimensions are proved, as the record asks. The proof of
  `ManifoldOrientation.LocalToGlobal.of_isCompact` (Lib, `2 ≤ n`) uses its hypothesis only for the
  vanishing of local homology above `n`; the four steps are re-proved here with that vanishing as
  the input (`localToGlobal_of_isChartConvex`, `_list`, `localToGlobal_of_isCompact_subset`,
  `localToGlobal_of_isCompact`, `localToGlobal_empty`) — the existing Lib file is unchanged. The
  vanishing (`LocalVanishing`, `localVanishing_of_charted`, `euclidean_localVanishing`) is the
  existing `localHomologyEuclidean_subsingleton` for `n ≥ 2`, the empty punctured space for `n = 0`,
  and for `n = 1` the clopen splitting of the punctured line (`homology_subsingleton_of_isClopen`,
  `complSingletonTraceHomeomorph`, `convex_homology_subsingleton`,
  `euclideanOne_punctured_homology_subsingleton`). Other helpers: `relativeHomologyEquiv_absoluteRestriction`,
  `euclideanChartedSpace` (charts composed with `EuclideanSpace.equiv`), `orientationClass`,
  `isGenerator_orientationClass`, `isLocallyConsistent_orientationClass`.
  `absoluteRestriction` is the recorded constructor verbatim.
- B078 helpers (OrientedManifold.lean, section `CoverDegree`): `restriction_relativeHomologyMap_apply`,
  `restriction_fundamentalClass`, `relativeHomologyEquivOfEmpty_nsmul`, `eq_of_restriction_eq`, `finite_fiber`,
  `coverSheet_mapsTo_compl_fiber`, `fiberClass`, `pointRestriction_fiberClass_self`,
  `pointRestriction_fiberClass_ne`, `relativeHomologyMap_fiberClass`, `sheetLocalMap_orientationClass`.
  Proof: over `y` the fibre `F` is finite; `[X]|_(X, X ∖ F)` equals the sum of the local generators carried
  through the sheets (Lemma 3.27 for the compact `F`, `localToGlobal_of_isCompact`), each mapping to the
  local generator at `y`.
- B079 helpers (IntegralRing.lean, section `Naturality`): `pullback_cocycleClass`, `pushforward_cycleClass`,
  `evaluation_pullback` (`⟨f^*a, z⟩ = ⟨a, f_*z⟩`), `cup_pullback` (`f^*a ∪ f^*b = f^*(a ∪ b)`).
- The textbook file at the recorded path has changed since the freeze (its SHA-256 is now
  `f9a759c1…`, Stage 1–3 work on R2/R3); this seat works against the frozen ledger only.
- B086 helpers (AffineQuotient.lean): `universalProjection_apply`, `torusCoe_eq_iff`, `generator_torusCoe`,
  `generator_zpow_torusCoe`, `deckAction_liftGenerator_zpow`, `universalProjection_eq_iff` (the fibres are the
  `Π`-orbits), `realCharge` (+ `_add`, `_smul`, `_cast`, `_realMatrix`, `_realMatrix_pow`, `_affineShift`,
  `_deckAction`), `abs_realCharge_sub_le`, `eq_one_of_small_displacement`, the instance `deckMulAction`
  (`Π` acts on `ℝⁿ` through `deckAction`), `smul_eq_deckAction`, `isQuotientCoveringMap_universalProjection`
  (Mathlib `IsQuotientCoveringMap`), `deckAction_mem_deck`, `deckHom`, `deckHom_bijective` (surjectivity by
  uniqueness of lifts, `IsCoveringMap.eq_of_comp_eq`). `universalProjection` and the carrier of `Deck` are the
  recorded constructors; the three subgroup obligations recorded as `sorry` in the temporary constructor are proved.
- B102: `Lib/AlgebraicTopology/CellularCohomology/FreeAction.lean` created with the imports
  `Lib.Topology.Covering.FiniteQuotientGeometry`, `Lib.AlgebraicTopology.CellularCohomology.Basic` in place of the
  recorded `Lib.RepresentationTheory.Homological.CellularResolution` (created by N21a–N21f, later in the order;
  `cellularEuler` lives in Basic). `OrientedManifold.lean` now imports `FreeAction` as recorded (the first seat's
  deviation for B012 is resolved). Helpers: `Disk`, `disk_simplyConnected`, `disk_locallyPathConnected`,
  `diskCenter`, `cellMap`, `Fiber`, `liftAt` (+ `_spec`), `lift` (+ `_center`, `_lifts`), `eq_lift`,
  `exists_lift_eq`, `lift_injective`, `liftFun` (+ `_of_mem`, `_lifts`), `liftedMap` (+ `_apply`,
  `_continuousOn`, `_continuousOn_symm`, `_pairwiseDisjoint`, `_mapsTo`, `_union`), `mem_liftedMap_image`,
  `fiber_finite`, `cellX_finite`, `cellX_eventually_isEmpty`. The structure is built with Mathlib's
  `CWComplex.mkFinite` (lifting criterion for the simply connected disk,
  `IsCoveringMap.existsUnique_continuousMap_lifts`).
- B103–B105 helpers (CoverTransfer.lean): instances `simplex_simplyConnected`, `simplex_locallyPathConnected`
  (the standard simplex is convex), `simplexLift_apply`, `simplexLiftEquivFiber` (+ `_apply`; lifts ≃ any fibre,
  by `IsCoveringMap.existsUnique_continuousMap_lifts`), `simplexLift_finite`, `chainTransferDegree`
  (+ `_simplex`, `_comm`). `SimplexLift` is the recorded constructor.
- The ledger file at the recorded path was rewritten at 16:19 by a Stage 5 amendment round (candidate SHA-256
  `eb598e20…`, R1/R2 amendment, "independent review and a new freeze are still required"); its receipt states
  that all other 454 old records are byte-identical to the frozen ledger. This seat continues on the frozen
  records only (B076 onward all byte-identical) and does not touch the candidate N03fa–N03fs.
- B183–B188: new file `Lib/RepresentationTheory/Homological/CellularResolution.lean` with the recorded imports and
  the recorded header lines `open CategoryTheory.Limits` and `attribute [local instance 2000] Rep.hV2`. Helpers:
  `toLinearZ` (+ `_apply`; an additive map as a `ℤ`-linear map for arbitrary `ℤ`-module structures — needed because
  the module structure `Rep.hV2` of a representation is not definitionally the canonical `AddCommGroup.toIntModule`),
  `leftRep`, `rightRep`, `inversionEquiv`, `coinducedMap`, `evalEquiv`, `augmentationScalar_apply`,
  `augmentationScalar_surjective`, `augmentationScalar_d`, `augmentationScalar_smul`, `augmentationPoint`,
  `augmentationScalar_point`, `augmentationScalar_section`, `mem_augmentedKernel_zero`, `mem_augmentedKernel_succ`,
  `d_mem_augmentedKernel`, `exists_d_eq` (exactness of the resolution over `ℤ`), `dToKernel` (+ `_val`, `_surjective`),
  `retractionZero` (+ `_apply`), `retractionSucc` (+ `_apply`), `exists_section`, `sectionData` (the sections and
  retractions by induction: each kernel is a direct summand of a projective `ℤ`-module), `kernelRetraction`
  (+ `_apply`), `forgotten_dual_exactAt`, `augmentationAdd`, `augmentationHom_d`, `value_mem_invariants`,
  `eq_augmentationHom`, `mem_ker_d_zero`, `cyclesZeroEquiv`. `forgotten`, `augmentationScalar`, `augmentedKernel`
  are the recorded constructors.
- B190–B192 helpers (CellularResolution.lean, section `Double`): `postcompose`, `componentAux` (+ `_add`,
  `_smul`, `_totalDiff`, `_zero_eq`), `totalDiff` (+ `_add`, `_smul`, `_totalDiff`), `totalDiffLinear`.
  `total` is `CochainComplex.of` on `Totⁿ = Π_{p ≤ n} Hom_G(P_p, E^{n-p})`; `totalCoordinates` is the identity.
- **Re-freeze (coordinator, 2026-10-20 ~16:40):** the amended ledger at the recorded path is frozen again (GO) with
  SHA-256 `eb598e20b4c227db19e556c7077b90561cde2325acc641d8755006957438f5be` at HEAD `75930f3b` (review appended to
  `CENTER_NATIVE_CONE_POINTS_LEDGER_REVIEW.md`); the previous frozen ledger was
  `f9c19765d4c2642f000633a5cde74ef82b7553eb909924484d3009b4e838a82c`. Verified with `sha256sum`. R1 is resolved by the
  amended N02c (implemented, `a341e450`); R2 is resolved by the new nodes N03fa–N03fs (B018a–B018s) preceding N03f; R3
  (N04h) remains open. Recomputed closure with `deps2.py N04h` against the new ledger (the script's class table now
  reads the whole file): 260 blocked, 215 free; newly free are exactly N03fa–N03fs and N03f.
- B018a (N03fa): the generator property of the coordinate cycle `σ` (needed for `coordinateSphereMarking` to be an
  equivalence) is proved in the new FREE file `Lib/AlgebraicTopology/SingularHomology/Orientation/SimplexGenerator.lean`
  (`66ff1075`): `SimplexGenerator.span_stdClass` — the standard affine `k`-simplex generates `H_k(ℝᵏ, ℝᵏ ∖ b)` at its
  barycentre, by induction on `k` (connecting map, radial retraction, restriction to a point of the sphere, the
  radial chart of the zeroth face hyperplane; in dimension one through path components). This replaces the
  textbook's appeal to the simplicial–singular comparison (Hatcher 2.27), which is not in Lib. The general
  local-to-global section of B075 moved verbatim to the new file `Orientation/AllDimensions.lean` (`1ce8cdb7`), with
  the added `absoluteRestriction_injective_all`. OrientedManifold.lean imports `AllDimensions`, `SimplexGenerator` and
  the recorded `LinearSphereAction`. Helpers of N03fa: `vertexAffine` (+ `_bary`, `_stdMap_face`, `_ne`),
  `vertexAffinePunctured`, `sphereFaceMap` (+ `_bijective`), `coordinateSphereCycle_eq`,
  `coordinateSphereGenerator_eq`, `span_coordinateSphereGenerator`,
  `toSpanSingleton_coordinateSphereGenerator_bijective`, `coordinatesPunctured`, `euclideanRadial_bijective`.
- B018b (N03fb): the ball class is the preimage of `∂_*(σ)` under the connecting isomorphism of `(ℝ⁴, ℝ⁴ ∖ U)`; compatibility at `y ∈ U` by naturality of the connecting map and the straight-line homotopy `u ↦ ((1-t)(c-y) + R u)/‖·‖` from the radial projection at `y` composed with the boundary sphere to the identity. Helpers: `mem_euclideanBall`, `ballConnectingEquiv`, `ball_compl_subset`, `ballVector_ne`, `ballVector_continuous`, `ballSphereHomotopy`, `ballSphere_identity`, `ballClass_compatible`.
- B018c (N03fc): recorded constructor verbatim. B018d (N03fd): helper `euclideanPsi_translation` (`Ψ_{x+a} ∘ τ_a = Ψ_x`, by naturality of the connecting map and the pointwise identity of the radial projections).
- B018e/B018f (N03fe, N03ff): helpers `sheetLocalMap_naturality` (the sheet local map commutes with `F`, `H` when `p ∘ F = H ∘ p`, using the sheet `F(V)`) and `localCoverMapAt_heq` (the local map does not depend on the name of the target point, as heterogeneous equality); the `cast` is eliminated via `cast_eq_iff_heq`.
- B018g/B018h (N03fg, N03fh): the local generator at `y` is taken through the lift `(hs y).choose`; helpers `localCoverMapAt_deck` (deck invariance of the sheet local map), `localCoverMapAt_generator` (independence of the lift, all integers), `coveringLocalGenerator`, `coveringLocalGenerator_eq`; the compatible classes are built as in the finite-quotient descent (closed neighbourhood in a sheet, excision). Regularity of `X` comes from the charted structure.
- B018i–B018l (N03fi–N03fl): N03fk uses the recorded constructors. The affine local degree is proved directly at every point: helpers `normalize_smul_of_pos`, `euclideanPsi_homeomorph` (the `Ψ`-square for a homeomorphism whose radial projections are related by a sphere map) and `euclideanPsi_of_linear_difference` (`F z - F x = A (z - x)` gives the square with the normalized sphere map of `A`); `euclideanPsi_linear` and `euclideanOrientation_affine` are its instances, the latter combined with `positiveSphereAction`. The recentred homotopy N03fk is therefore not consumed. Unused-variable linter disabled locally on the recorded `affineRecenteredHomotopy` signature.
- B018m–B018o (N03fm–N03fo): recorded constructors for `euclideanTorusProjection` and `torusOrientation`; the `sorry` placeholder of the recorded `torusOrientation` constructor (the invariance obligation) is discharged by `fun _ x => euclideanOrientation_translation _ x 1` (N03fd). `euclideanTorusCover` is `(unitTorusCover 4).isCoveringMap`; the lattice action instance `latticeTranslation` is made a local instance in the section.
- B018p–B018s, B018 (N03fp–N03fs, N03f): recorded constructors for `orientationOrderNeZero`, `affineLift`, `generatorHomeomorph`, `torusOrientation`, `spaceOrientation`. `affineLinearLift` is `Matrix.toLinearEquiv'` of the real matrix (invertible since its determinant is `1`, helper `realMatrix_det`). Helpers: `generatorHomeomorph_apply` (from `cyclicAction_nat` and `generatorMap_iterate`), `relativeHomologyEquiv_homeomorphLocalMap`, `homeomorphLocalMap_mul`, `homeomorphLocalMap_one`, `cast_linearMap_apply`, `eq_of_cast_eq` (elimination of the transport in O1), `cyclicAction_pow`, `generatorPow_preserves_orientation`. `cover_orientation` is `quotientOrientation_localOfT1`; `spaceOrientation_local` is `quotientOrientation_local` extended to all integers by linearity.
- B197–B204 (N23a–N23h): recorded constructors for N23a–N23d. Helpers `sum_generator_powers` (sums over a finite cyclic group as sums over `gʲ`, `j < |G|`) and `toMatrix_pow`. N23h: `cyclicComponent` is built through `toLinearZ` from the additive evaluation `periodicEval` (the `ℤ`-module structures on `Hom` from linearity and from the additive group differ syntactically); helpers `periodicEval`, `periodicEval_d` (the cochain-isomorphism square of `periodicHomIso`), `periodicEval_comp`.
- B205, B211–B219 (N25): new file `Lib/AlgebraicTopology/CellularCohomology/SubdividedCircle.lean`. Import deviation: the recorded import `Lib.Algebra.Homology.CyclicCochainCone` does not exist yet (it is created by N24d, blocked by R3) and N25 uses nothing from it; the file imports `Mathlib.Algebra.Homology.Monoidal`, `Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic` (recorded) and `Mathlib.Algebra.Homology.BifunctorHomotopy`, `Mathlib.Algebra.Category.ModuleCat.Colimits` (for `HasTensor`), `Mathlib.LinearAlgebra.Finsupp.LinearCombination`. The preamble line `open AlgebraicTopology` is dropped (no namespace of that name is in scope without the missing import). Construction: `ChainComplex.of` on `chainGroup`/`oneGroup` with coordinates `Fin m → ℤ`, maps by `Fintype.linearCombination`; helpers `next`, `next_val`, `next_bijective`, `boundaryMap`, `homotopyMap`, `subdivisionMap`, `retractionVertex`, `retractionEdge`, `retractionMap`, `homotopyHom`, `sum_lt_succ`, `boundary_homotopy_vertex` (telescoping), `sum_lt_all`. `tensorHomotopy` is Mathlib's `mapBifunctorMapHomotopy₁` composed with the two functoriality equalities.
- B238–B241 (N29b–N29e): recorded constructors for `ambient`, `latticePoint`, `polyhedron`, `translate`. `voronoi` (⇒) by a five-way classification of each coordinate's contribution `a² - 2ax` (`coordinate_cases`) and the parity of `Σaⱼ`; (⇐) from the twelve short vectors. `nearest_point` by finiteness of the lattice vectors at most `‖x‖` from `x`. `tiling_interiors`: equality of the two distances at an interior point is perturbed along the difference vector. `face_translation` holds for every lattice vector (the shortness hypothesis is not needed; unused-variable linter disabled on the recorded signature). Helpers `latticePoint_apply`, `latticePoint_add`, `latticePoint_neg`, `latticePoint_sub`, `latticePoint_eq_zero`, `norm_sq_three`, `norm_le_sub_iff`, `coordinate_cases`, `polyhedron_nearest`.
- B242, B243 (N29f, N29g): recorded constructors for `vertexRepresentative`, `lexLE`, `vertexLabels`, `edgeLabels`, `faceLabels`. `leastVertex` is the `min'` in `Lex (Fin 3 → ℤ)`, `normalize V` the recorded formula for nonempty `V` and `∅` otherwise. `faceOrbitLabels k` (no recorded constructor; the recorded API names are only `ite`, `Finset.image`, literals) is the list of P029 for `k ≤ 2`, the normalized vertex set `topLabel` of the rhombic dodecahedron for `k = 3` and `∅` above; `faceOrbitLabels_card` by `decide`. Helpers `vertexRepresentative_translate`, `lexLE_iff`, `toLex_add_monotone`, `leastVertex_translate`, `topLabel`.
- B244 (N29j): new file `Lib/Geometry/Convex/PolytopeRadial.lean` with the recorded imports. Recorded constructors for `polytope`, `radius`. `radialHomeomorph` is `z ↦ b + (‖z‖ / γ(L z)) • L z` with `γ = maxⱼ λⱼ/aⱼ` (equal to `b + t r(ω) L ω` on `z = t ω`), inverse `y ↦ (γ(y - b)/‖y - b‖) • L⁻¹(y - b)` through `LinearIsometry.equivRange`; continuity at the centre by the bound `‖h(z) - b‖ ≤ R ‖z‖` from boundedness (no compactness argument). `unitBallHomeomorph` is `x ↦ (‖x‖_∞/‖x‖₂) • x` with inverse `y ↦ (‖y‖₂/‖y‖_∞) • y`. Helpers `gaugeFn`, `le_gaugeFn`, `gaugeFn_smul`, `gaugeFn_zero`, `continuous_gaugeFn`, `gaugeFn_le_one_iff`, `le_mul_gaugeFn`, `mem_polytope_of`, `gaugeFn_pos`, `radialFun`, `radialFun_mem`, `radial_direction_mem`, `continuous_radialFun`, `radialW`, `radialInv`, `L_equivRange_symm`, `norm_equivRange_symm`, `L_radialW`, `norm_radialW`, `continuous_radialW`, `norm_radialInv`, `continuous_radialInv`, `ballFun`, `ballInv` and their norm, continuity and inverse lemmas.
- B329 (N34b): new file `Lib/AlgebraicTopology/CellularCohomology/PolyhedralSubdivision.lean` with the recorded imports, containing only N34b (its typed inputs are empty; N34a, which would also create the file, is not implemented). `regionCube` is `x ↦ Fin.insertNth v (1 + Σx)⁻¹ (xⱼ / (1 + Σx))` with inverse `xⱼ = λ_{v.succAbove j} / λ_v`; helpers `cubePoint`, `cube_sum_pos`, `cubePoint_mem`, `region_pos`, `cubeCoordinates`, `cubeCoordinates_sum`. N34a (the face-flag triangulation of an arbitrary finite polyhedral CW complex) and N34c, N34d (consuming its `Polyhedral`, `refinedSpace`, `identityHomeo`) are not implemented.

### State at hand-off (continuation)

- Implemented in this continuation after the re-freeze: the whole R2 packet B018a–B018s and B018 (N03fa–N03fs,
  N03f), B197–B204 (N23a–N23h), B205 and B211–B219 (N25), B238–B244 (N29b–N29g, N29j), B329 (N34b).
- Free by typed inputs but not implemented (all large): B142 (N19a, cellular chain groups of a general CW complex);
  B266 (N29h, characteristic maps: frames, centres in the relative interior and H-descriptions of the 18 face-orbit
  polytopes) and B267 (N29i, the CW structure on `ℝ³/L`); B328, B330, B331 (N34a, the face-flag triangulation of an
  arbitrary finite polyhedral CW complex, and N34c, N34d which consume its `Polyhedral`/`refinedSpace`); B357–B360,
  B362 (N37a–N37d, N37f: the derivative of a hyperbolic isometry fixing `p` is a rotation, and rigidity of isometries
  with identity derivative); B414–B429 (N42–N44, pullback of Ext-defined sheaf cohomology along arbitrary continuous
  maps) and their consumers B430–B432, B434, B442 (N45a–c, N45e, N46h).
- Returned: R4 (N07i), R5 (N08f), R6 (N15b, N15h–l, N15o, N15p); R1 and R2 resolved by the re-freeze; R3 (N04h)
  remains open and blocks 260 nodes. Blocked on register P-1: B076 (N07c). Blocked by R4: B081 (N03g).

## Returns

- **R1 (to Stage 5), node N02c, outputs `OrientedManifoldCohomology.localCoverMap` and
  `OrientedManifoldCohomology.quotientOrientation_local`.** The recorded signature
  `def localCoverMap (n : ℕ) {X Y : TopCat.{0}} (p : X ⟶ Y) (hp : IsCoveringMap p) (x : X) :
  relativeHomology X ({x}ᶜ) n ≃ₗ[ℤ] relativeHomology Y ({p x}ᶜ) n` has no separation hypothesis on `X`, `Y`.
  The only available construction (the textbook's: excision onto a sheet `V ∋ x`, then the map induced by
  `p|V`) needs `{x}` closed, i.e. `[T1Space X]` (and `[T1Space Y]` for the inverse), since excision in the
  form `H_n(V, V ∖ x) ≅ H_n(X, X ∖ x)` requires `X ∖ {x}` open; for arbitrary spaces I see no isomorphism to
  construct. Every recorded consumer of `localCoverMap` (`coverLocalMap`, `quotientOrientation_local`, N03f)
  has `[T2Space _]` on both spaces (the orbit space of a finite group acting on a Hausdorff manifold is
  Hausdorff, `t2Space_orbitQuotient`). Proposed correction: add `[T2Space X] [T2Space Y]` (or `[T1Space _]`)
  to `localCoverMap`; `quotientOrientation_local` then elaborates unchanged. Both are implemented in exactly
  that form as `localCoverMapOfT1` and `quotientOrientation_localOfT1` (commit `5383de2a`); after the
  correction they are renames. The other twelve outputs of N02c are implemented.
- **R2 (to Stages 1–3), node N03f (`torusOrientation`, `spaceOrientation`, `cover_orientation`), boundary
  B018.** The textbook (P003) says only "`Sᵢ` is ... oriented ..., with the orientation for which `πᵢ`
  preserves orientation", with `det Aᵢ = 1` (N01d) as the input. To inhabit `torusOrientation :
  Orientation (torus 4) 4` (local generators `ℤ ≃ H₄(T⁴, T⁴ ∖ x)` with compatible classes near every
  point) and to descend it (`spaceOrientation := quotientOrientation …`) one needs, in that order:
  (a) an orientation of `ℝ⁴` in the sense of N02c's `Orientation` (the library has only
  `ManifoldOrientation.isOrientable_of_simplyConnectedSpace`, an existence statement in a different
  presentation, and `localHomologyEuclideanEquiv` for `EuclideanSpace`); (b) its invariance under the
  translations by `ℤ⁴` and its descent along the covering `ℝ⁴ → T⁴` (the descent along an infinite deck
  group is a variant of `quotientOrientation`, which this packet records only for finite groups);
  (c) `actionOrientation (ZMod mᵢ) 4 (torus 4) _ torusOrientation`: the affine generator
  `x ↦ Aᵢ x + vᵢ/mᵢ` preserves the local generators because `det Aᵢ = 1` — the local degree of an
  affine map of positive determinant is `+1` (the library's `LinearSphereAction.homology_eq_sign_smul`
  is the sphere-homology form; its transfer to local homology of pairs and the homotopy invariance of
  relative homology for the straight-line homotopy are absent). None of (a)–(c) is in the textbook or
  in a listed standard theorem; each is a genuine mathematical step (estimate: one to two seat-weeks
  together). Proposed textbook addition: a paragraph "P003a — the orientation of `T⁴`" deriving (a)–(c),
  with Stage 5 nodes for the Euclidean orientation, its descent along `ℝ⁴ → T⁴`, and the local degree
  of determinant-one affine maps. N03e is implemented; the direct consumers of N03f are N11a and N16k.
- **R3 (to Stages 1–3), node N04h (`SingularIntegralCohomology.marking`, `gradedMarking`, `gradedRing`, …),
  boundary B026.** The node asks for the integral cohomology ring of the torus `Tⁿ` for every `n` as a
  graded ring isomorphic to the exterior algebra `∧*(ℤⁿ)` on the coordinate characters (Hatcher,
  Theorem 3.16), with the cup product as a `DirectSum.GRing` structure on `⨁ Hʳ(X)` for every space, the
  marking natural in degree one, and the cochain-level representative of the cup product. The textbook
  (P005, lines 125–127) gives one paragraph: "One proof uses the product cell structure ... all
  differentials vanish, the coordinate characters generate, their squares vanish, and interchanging two
  factors changes the sign". Nothing of this is available: Lib has the homology of `Tⁿ` in degree one
  (`coordinateH1`) and, for `n = 4`, degrees two and three through the Pontryagin product
  (`TorusExterior.lean`), the cup product on cohomology (`SingularCapProduct.cupProduct`) with no
  computation on any space, and no cellular cup product or Künneth theorem. The statement is a standard
  theorem but a separate development of several seat-weeks (the pairing of cup products with Pontryagin
  products of coordinate loops, or cellular cup products on the product cell structure, in all degrees,
  plus associativity/graded commutativity for the ring structure). Proposed: a FREE sub-packet "the
  cohomology ring of the torus" with its own Stages 1–5; its consumers are N04i–N04k, N05f–N06u, N09a–e,
  N11*, N14*, N16h–k, N18*, N28*, N31–N35*, N47–N48 (137 nodes with N03f's closure).
- **R4 (to Stages 1–3; alternatively a Stage 5 re-typing), node N07i, output
  `OrientedManifoldCohomology.smooth_finiteCWType`, boundary B080.** The recorded `FiniteCWType`
  (implemented verbatim) asks for a homotopy equivalence from a Hausdorff space with a finite *classical*
  CW structure (`Topology.CWComplex`, Whitehead: the boundary of every cell lies in finitely many cells of
  lower dimension). What Lib proves for a compact smooth manifold is `MorseCells.built_of_compact_smooth_manifold :
  FiniteCells.Built (finrank ℝ E) M` (Milnor, *Morse Theory*, Theorem 3.5): `M` is homotopy equivalent to a space
  obtained by attaching disks of dimension `≤ d` along *arbitrary* maps of their boundary spheres, in the order of
  the critical values. Passing to a classical CW complex needs the cellular approximation theorem (Hatcher,
  Theorem 4.8) and the homotopy invariance of attaching maps (Hatcher, Proposition 0.18), or a triangulation
  theorem (Cairns–Whitehead); none of these is in Lib, Mathlib or the textbook (P009 cites the finite-CW-type
  theorem as a standard input and offers "the explicit cells below" as the alternative). Proposed: either a
  Stage 5 re-typing `FiniteCWType M := ∃ d, FiniteCells.Built d M` (then `smooth_finiteCWType` is the Lib
  theorem; the consumers N07d, N07f, N10a–e, N10i need only finite generation and cellular bounds of
  homology), or route the consumers for `Sᵢ` through the explicit cells (N29h–i) and drop the general node.
  `FiniteCWType` itself is implemented (commit `086bbf29`).
- **R5 (to Stage 5), node N08f, outputs `AffineCyclicQuotient.endpointEquiv`, `endpointEquiv_lift`,
  boundary B087.** The recorded `endpointEquiv : FundamentalGroup (QuotientSpace D) (universalProjection D 0) ≃* Pi D`
  together with `endpointEquiv_lift` (the image of `[p]` carries `0` to the endpoint of the lift of `p`) cannot be
  inhabited for a general datum: since `Π` acts freely, `endpointEquiv_lift` determines the map as the endpoint map
  `e`, and with Mathlib's multiplication of `FundamentalGroup` (`FundamentalGroup.mul_def : p * q = q.trans p`,
  i.e. `q` first) one has `e (p * q) = e q * e p` (`IsCoveringMap.monodromy_trans_apply`: the lift of `q.trans p`
  ends at `e q • (lift of p).end`). So `e` is an anti-isomorphism and a `MulEquiv` exists with this lift property
  only if `Π` is commutative, which fails as soon as `A ≠ 1` (`G t_λ G⁻¹ = t_{Aλ}`). The textbook's
  "left-loop-first concatenation" is the opposite of Mathlib's convention. Proposed correction: type it as
  `FundamentalGroup (QuotientSpace D) (universalProjection D 0) ≃* (Pi D)ᵐᵒᵖ` (Mathlib's
  `IsQuotientCoveringMap.fundamentalGroupEquiv`) with `deckAction D (endpointEquiv D [p]).unop 0 = x`; implemented in
  exactly that form as `endpointEquivOp`, `endpointEquivOp_lift` (commit `8c8a9137`). Consumers: N09d, N13d.
- **R6 (to Stages 1–3), nodes N15b, N15h, N15i, N15o, N15p, N15j, N15k, N15l (boundaries B119, B125–B131):
  the characteristic-class part of the manifold route (P015, P015a).** The outputs ask for the genuine universal
  Stiefel–Whitney classes `universalW r j ∈ H^j(BO(r); ℤ/2)` of the recorded Grassmannian model with classifying maps
  of vector bundles over paracompact spaces (N15b), the Steenrod squares on mod-two singular cohomology (N15h) with
  `Sq^k x = x²` (N15i), the mod-two fundamental class (N15o) and mod-two Poincaré duality (N15p), the Wu classes
  (N15j), the Wu formula `w = Sq(v)` for the tangent bundle (N15k) and `w₂ = v₂` (N15l). None of this exists in Lib or
  Mathlib: there are no characteristic classes, no cup-`i` products or Steenrod squares, Lib's relative and local
  homology is integral only (the mod-two fundamental class would need the whole local-to-global machinery with `ℤ/2`
  coefficients), and Poincaré duality is only the conditional register P-1. The definitions cannot be supplied by
  placeholders, since N15k/N15l constrain them. The textbook cites these as standard (Milnor–Stasheff, Theorem 11.14,
  Problem 14-B) and says itself (P047) that the cellular route P020–P031 "avoids duality, intersection forms,
  transfer, Chern classes, Stiefel–Whitney classes, and the Wu formula". Proposed: drop the manifold-route evenness
  argument (N15*, N16j–k, and the duality-based nodes N07c, N07f, N10a–e) from the Challenge and take the cellular route
  for the corresponding conclusions, or open a separate FREE packet "mod-two cohomology operations and Wu's formula"
  (several seat-weeks). The consumers are N15m, N15n, N16j, N16k.

## Final check lines

Run at head `2a9dd34c` (all code commits up to and including `17e29ee4`; later commits touch only the receipt and PROGRESS.md) through the guarded wrapper:
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9761 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9518 jobs).`
  (`Solution.lean:61:0: 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]`)
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit`: `Build completed successfully (9741 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`
- Isolation greps on `*.lean` (Lib importing Shared/Hopf/Center/W4W1; Shared importing Hopf/Center; Center
  importing Hopf): all `0`. `Hopf/` untouched. No `sorry`, `axiom`, `opaque`, `native_decide` in the touched files.
- `git diff --check` clean before every commit.

Continuation, run at head `01c22042` (all code commits of the continuation; the following commit touches only this receipt):
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9777 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9532 jobs).`
  (`Solution.lean:61:0: 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]`)
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit`: `Build completed successfully (9755 jobs).`
- Packet modules outside the default roots (`Center.Native.FinitePoint{Quotients,Manifolds,Lattices,MappingTori,Charts,Polyhedron}`,
  `Lib.AlgebraicTopology.CellularCohomology.{SubdividedCircle,PolyhedralSubdivision,FreeAction}`,
  `Lib.RepresentationTheory.Homological.CellularResolution`, `Lib.Topology.MappingTorus.AffineQuotient`,
  `Lib.AlgebraicTopology.SingularCochains.CoverTransfer`): `Build completed successfully (9195 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`
- Isolation greps: no `Lib` file imports `Shared`/`Hopf`/`Center`/`W4W1`; `Hopf/` untouched; no `sorry`, `axiom`,
  `opaque`, `native_decide` in touched `.lean` files.

Root registration, commit `33b4fdcb` ("chore(root): register the cone-points packet modules in Lib.lean and Center.lean"):
16 Lib modules appended to `Lib.lean`, 6 `Center.Native.FinitePoint*` modules appended to `Center.lean`
(in creation order, after the existing imports). With them registered:
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9799 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9548 jobs).`
- Isolation greps (Lib → Shared/Hopf/Center/W4W1, Shared → Hopf/Center, Center → Hopf, including the root files): all `0`.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`

## Continuation: seat `stage6-cone-points-3`

Model: Claude Fable 5.1 (effort high). Worktree `/home/goblin/hopf-stage6-cone-points-3`, branch
`seat/stage6-cone-points-3`, from `center/native@09bb1345` (the torus-ring packet TR001–TR025 merged).

Verified before editing:

- `git rev-parse HEAD` = `09bb1345d1dbdc6b631ebf36414073bb8606a2da` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CONE_POINTS_LEDGER.md` = `eb598e20b4c227db19e556c7077b90561cde2325acc641d8755006957438f5be` (the re-frozen reviewed hash).

Builds through `/home/goblin/seats/stage6-cone-points-3/lake.sh` (cores 8–11, no `-j`) with the git
environment triple exported; axiom lines from `lake.sh env lean` on scratch files under
`/home/goblin/seats/stage6-cone-points-3/scratch/` printing `#print axioms` of every public output.

| Boundary | Node | Commit | Public outputs | Focused check | Axioms |
|---|---|---|---|---|---|
| B026 (completion, R3 discharged) | N04h | (this receipt's commit; no new code) | `SingularIntegralCohomology.{cupCycle, cupCycle_cochain, cup_representative, gradedRing, gradedRing_mul, totalPullback, totalPullback_of, circleGenerator, circleGenerator_period}` (IntegralRing.lean, TR002/TR004/TR011) and `SingularIntegralCohomology.{marking, marking_generator, gradedMarking, gradedMarking_product}` (TorusExterior.lean, TR018) — the torus-ring packet declared the 13 outputs under exactly the recorded names, in the recorded namespace, with the recorded signatures; nothing is redefined | consumer probe `scratch/n04h_check.lean` (`lake.sh env lean`, exit 0): every one of the 25 N04h outputs elaborates against its recorded type by fully qualified name, importing `TorusExterior` and `LatticeTorus` | within bounds (all 13) |
| B027 | N04i | (same; no new code) | `SingularIntegralCohomology.marking_natural` (TorusExterior.lean, TR020) | same probe, exit 0 | within bounds |
| B028 | N04j | (same; no new code) | `SingularIntegralCohomology.marking_affine` (LatticeTorus.lean, TR021) | same probe, exit 0 | within bounds |
| B029 | N04k | (same; no new code) | `SingularIntegralCohomology.{coordinateSubtorus, coordinateClass, marked_period}` (TorusExterior.lean, TR009/TR018) | same probe, exit 0 | within bounds |

### Implementation notes (third seat)

- B026–B029: destination deviation — the recorded destination of all 25 N04h outputs and of N04i–N04k is
  `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`; the torus-ring packet placed `marking`,
  `marking_generator`, `gradedMarking`, `gradedMarking_product`, `marking_natural`, `coordinateSubtorus`,
  `coordinateClass`, `marked_period` in `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean` and
  `marking_affine` in `Lib/AlgebraicTopology/SingularCochains/LatticeTorus.lean` (both import IntegralRing).
  A consumer of these outputs therefore imports `Lib.AlgebraicTopology.SingularCochains.TorusExterior`
  (and `LatticeTorus` for `marking_affine`) in addition to the recorded `IntegralRing`; every such
  import is recorded per boundary below. Names, namespaces, signatures and visibility are the recorded ones.
- B029: the recorded context declares `Classical.propDecidable` as a local instance, so a consumer that
  states `marked_period` verbatim sees `if I = J` decided by `Classical.propDecidable`, while the
  implementation decides it by `FunLike.toDecidableEq`; the two statements differ only by a
  `Subsingleton (Decidable _)` instance and `convert marked_period I J` (or `rw [marked_period]; congr`)
  closes the gap (checked in the probe). Not a material mismatch.
- B035–B043: `Center/Native/FinitePointCohomology.lean` imports `Lib.AlgebraicTopology.SingularCochains.TorusExterior`
  in addition to the two recorded imports (the anticommutation and the squares of degree-one classes,
  `characterClass_sq`, `characterClass_anticomm`, live there). Recorded constructors verbatim for all fourteen
  N05f outputs. Helpers: `gamma_eq`, `uClass_eq`, `wClass_eq`, `delta_eq` (the four classes are character
  classes), `cup_gamma_gamma`, `cup_uClass_uClass`, `cup_wClass_wClass`, `cup_delta_delta`, `cup_uClass_gamma`,
  `cup_wClass_gamma`, `cup_wClass_uClass`, `cup_assoc_cast` (associativity as a heterogeneous equality, without
  the transport along `p + q + r = p + (q + r)`), `cup_gamma_cup_gamma`. The relations are proved by expanding
  the cup products bilinearly, rewriting with the anticommutation rules and closing with `module`.
- B044–B057 (lattice part): recorded constructors verbatim for `exteriorOne`, `exteriorTwo`, `etaKernel`, `lambda`.
  The norm identities are decided (`decide`); the kernels and images by solving the integer linear systems
  coordinatewise (`omega`); the cokernels are `Submodule.quotEquivOfEq` composed with
  `LinearMap.quotKerEquivOfSurjective`, so `cokernelOne_mk`, `cokernelTwo_mk` are `rfl`. Helpers:
  `lambda_apply`, `range_exteriorOne`, `range_exteriorTwo` (the two images for both cone points at once),
  `lambda_surjective`.
- B044, B045, B065–B068 (cohomology part): `basisOne` is `Pi.basisFun` transported through `characterClassEquiv 3`;
  `basisTwo`, `basisZero`, `basisThree` are `coordinateCohomologyBasis 3 r` reindexed through the explicit tuple
  enumerations `planeIndex` (`{0,1}, {0,2}, {1,2}`, decided by `planeIndex_val`), `pointIndex`, `cubeIndex`
  (`cubeIndex_val`). The matrices of the pullback are computed as periods: the entry `(I', J)` is the determinant
  of the minor `Bᵢ(J a, I' b)` (`determinant_period`, `orderedCup_natural`), decided by `decide`; in degree one
  through `characterClass_natural`. Four FREE helpers appended to `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`:
  `coordinateCohomologyBasis_repr` (the coordinates in the coordinate basis are the periods on the coordinate
  sub-torus classes), `orderedCup_zero`, `orderedCup_two`, `orderedCup_three` (short ordered cups as cup products).
  `kernel_three` is `kernel_zero` (identical statements).
- B058–B064: every nested cup product of the four coordinate classes is brought to the sorted right-nested
  normal form by the local tactic `cup_normal` (the associativity instances `cup_assoc_111`, `_112`, `_121`,
  `_211` from `cup_assoc_cast`, bilinearity, and the anticommutation and square rules `cup_swap_12`,
  `cup_sq_12`, `cup_swap_13`, `cup_sq_13` instantiated for the ordered pairs of `γ < u < w < δ`:
  `cup_<y>_<x>`, `cup_<y>_<x>_12`, `cup_<y>_<x>_13`, `cup_<g>_<g>_12`, `cup_<g>_<g>_13`); the remaining
  coefficient identity is closed by `module`.
- B069–B073: `actionPullback` and `invariants` are the recorded constructors verbatim. The pullback along
  `ρᵢ([k])` is the pullback along the linear map `Aᵢᵏ` (`cyclicAction_ofHom`, `pullback_affine`), so
  `invariants i r` is the fixed module of `pullback (torusMap (matrix i)) r` (`mem_invariants_iff`; `invariants_iff`
  by `actionPullback_one`, `actionPullback_mul` and induction on the exponent). The matrices of `Aᵢ^*` on the
  coordinate bases `basisTwo4`, `basisThree4`, `basisFour4`, `basisZero4` of `H*(T⁴)` (reindexed
  `coordinateCohomologyBasis 4 r`) are the minors of `Aᵢ`, decided through `determinant_period` as for `T³`
  (`actionTwo4`, `actionThree4`, `actionFour4`, `actionZero4`); the degree-one action through `characterClass_four`
  (`pullback_gamma`, `pullback_uClass`, `pullback_wClass`, `pullback_delta`). The fixed-point systems are solved
  by `omega` (`invariants_one`, `invariants_two`, `invariants_three`; degrees 0 and 4 are trivial), the generators
  are invariant (`*_mem`) and independent (`*_independent`, by coordinates in the coordinate bases), and the
  recorded equivalences are `pairEquiv` / `singleEquiv` (`LinearEquiv.ofBijective` of the span map). One FREE
  helper appended to TorusExterior.lean: `orderedCup_four`. The file imports
  `Lib.AlgebraicTopology.SingularCochains.LatticeTorus` in addition (for `pullback_affine`; deviation).
  This boundary was left in flight by the cut-off agent of this seat and finished by its continuation
  (five proof repairs in the independence lemmas and the `*_single` equations; no change of statements).
- B093, B094: `etaLattice` is the recorded constructor verbatim; `kernel_character_pair` by the explicit integer
  witnesses `![0, x₃, x₁ + x₃, 0]` (order three) and `![0, -x₁ - x₃, x₃, 0]` (order four) of P010 and a
  coordinatewise computation for the reverse inclusion; `latticeCokernel` is `Submodule.quotEquivOfEq` composed
  with `LinearMap.quotKerEquivOfSurjective` of `(γ, ηᵢ)` (helpers `etaLattice_apply`, `characterPair_surjective`),
  so `latticeCokernel_mk` is `rfl`.
- B095–B097: `FinitePointMappingTori.lean` now imports the recorded `Center.Native.FinitePointCohomology` (the
  earlier deviation to `FinitePointLattices` is resolved) and, beyond the recorded list,
  `Lib.AlgebraicTopology.SingularCochains.CoverTransfer` (`firstHurewicz`, N08h) and
  `Lib.AlgebraicTopology.FundamentalGroup.HomotopyEquiv` (bijectivity of `π₁` of a homotopy equivalence);
  both deviations recorded here. `abelianCoordinates` is `LinearEquiv.ofBijective` of the lift of
  `([λ], k) ↦ (σᵢ mᵢ γ(λ) + k, ηᵢ(λ))` to the presentation (helpers `etaLattice_translation`, `range_datum_eq`,
  `cokernelPair`, `presentationPair`, `span_le_ker_presentationPair`, `presentationCoordinates`,
  `abelianClass_eq_zero`, `abelianClass_relation`); injectivity by writing `(λ, k)` as a multiple of the relation
  plus a class in `(Aᵢ - 1)Λ`. `firstHomologyCoordinates` is the inverse Hurewicz isomorphism at the base point
  `[0]` (`basePoint`, `space_pathConnected`), the homeomorphism `quotientEquiv` on `π₁` (`pi1Equiv`), the
  anti-isomorphism `endpointEquivOp` (R5) followed by `(MulEquiv.inv' Π).symm` and inversion on the abelianization
  (`deckAbelianization`, with `deckAbelianization_loop`: the class of a loop goes to the deck element carrying `0`
  to the endpoint of its lift), the presentation `abelianEquiv` (N08g) and `abelianCoordinates`. The square
  `firstHomologyCoordinates_cover` is computed on the period loop of `λ`, whose lift is the straight segment
  (`endpointEquivOp_lift`); the deck element is `t_λ` by the freeness of the deck action, the new FREE helper
  `AffineCyclicQuotient.deckAction_zero_injective` appended to `Lib/Topology/MappingTorus/AffineQuotient.lean`.
- B115: `coverPullback` is the recorded constructor verbatim; the invariance is `pullback_comp` and the equation
  `ρᵢ(c) ≫ πᵢ = πᵢ` of continuous maps (`orbitMap_cyclicAction`, `Quotient.sound`).
- B106–B109: `cohomologyTransfer` is the recorded constructor verbatim. The degree identity is the chain-level
  identity `p_# ∘ transfer = m` (`inducedChain_chainTransferDegree`: the `m` lifts of a simplex all map back to it),
  dualized and passed to cohomology (`chainTransfer_comp_chainMap`, `homologyMap_dualMap_nsmul_apply`); the norm
  identity is the chain-level identity `transfer ∘ p_# = ∑_g g_#` for a principal covering (`liftEquivGroup`: the lifts
  of `p ∘ σ` are the translates `g • σ`, by the cancellation and transitivity of `IsQuotientCoveringMap`;
  `chainTransferDegree_inducedChain`, `chainMap_comp_chainTransfer`, `homologyMap_dualMap_sum_apply`). Helpers:
  `chainMap`, `pullback_eq_homologyMap`, `chainMap_f`, `dualComplexFunctor_additive`, `dualMap_add`, `dualMap_zero`,
  `sum_f_apply`. `transfer_kernel_torsion` is the degree identity applied to a class in the kernel.
- B110: the four recorded constructors (`rationalCoh`, `rationalPullback`, `rationalTransfer`, `rationalInvariants`)
  verbatim. The five dual-complex helpers of B106–B109 (`dualComplexFunctor_additive`, `dualMap_add`, `dualMap_zero`,
  `homologyMap_dualMap_nsmul_apply`, `homologyMap_dualMap_sum_apply`) are now stated over an arbitrary coefficient
  group `A : AddCommGrpCat` (the integral statements are the instance `A = ℤ`; no consumer changed). The degree and
  norm identities with rational coefficients (`rationalTransfer_pullback`, `rationalPullback_transfer`) are the
  same chain-level identities dualized over `ℚ`. Multiplication by a positive integer is bijective on rational
  cohomology (`rationalCoh_nsmul_surjective`, `rationalCoh_nsmul_eq_zero`, `rationalCoh_zsmul_eq_zero`): a cocycle or
  a coboundary is divided cochainwise by `m` through `rationalSmul` (scalar multiplication on rational cochains,
  commuting with `d`: `rationalSmul_d`), and the classes are compared through `cocycleClass_eq_zero_iff_zero` /
  `cocycleClass_eq_zero_iff_succ`. The pullback lands in the invariants (`rationalPullback_smul_pullback`,
  `rationalPullback_mem_invariants`, `rationalPullbackInvariants`); it is injective by the degree identity and
  torsion-freeness, and onto because for an invariant class `x` the norm identity gives `π^* tr x = |G| x`, while
  `m · tr x = |G| · tr x` forces `m = |G|` whenever `tr x ≠ 0` (`rationalPullbackInvariants_bijective`; the
  recorded signature carries `m` and `G` independently, so the equality of the degree with the order of the group is
  derived, not assumed). `rationalInvariantEquiv` is `AddEquiv.ofBijective`, `rationalInvariantEquiv_val` is `rfl`,
  `rationalInvariantEquiv_inverse` is the degree identity applied to the inverse image. Left in flight by the cut-off
  agent of this seat (one rewrite step short) and finished by its continuation (Claude Fable 5.1).
- B113: `H₀` of a path-connected space is free (instance `connected_homology_zero_free`, from
  `SingularHomology.connectedHomologyZeroEquiv`), so `evaluationSuccEquiv X 0 : H¹(X) ≃ Hom(H₁(X), ℤ)` applies;
  `degreeOneCharacter` composes it with the Hurewicz isomorphism `firstHurewicz` (N08h) and the abelianization
  (`classCharacter`: the character `a ↦ ofAdd ⟨c, Hur [a]⟩`; `characterFunctional`: the functional
  `z ↦ (Abelianization.lift φ) (Hur⁻¹ z)`, with `characterFunctional_hurewicz`). The loop equation is `firstHurewicz_loop`.
- B114: `quotientPathConnected` is the quotient of the path-connected torus. `torusEndpoint` is Mathlib's
  `IsAddQuotientCoveringMap.fundamentalGroupEquiv` of the covering `ℝⁿ → Tⁿ` by the translation action of `ℤⁿ`
  (`latticeAddAction`, a section-local instance; `isAddQuotientCoveringMap_torus`: translates of a ball of radius
  `1/2` meet it only trivially), composed with `opMulEquiv.symm` (the deck group is commutative); `torusEndpoint_lift`
  by the uniqueness of path lifts, as `endpointEquivOp_lift`. The recorded `restriction_square` names the returned
  `endpointEquiv` (R5); it is stated with the supplied anti-isomorphism `endpointEquivOp` through
  `endpointCharacter D χ : Π →* ℤ`, `g ↦ χ (endpointEquivOp⁻¹ (op g))` (a homomorphism because the target is
  commutative) in place of `χ.comp (endpointEquiv D).symm.toMonoidHom`; the two sides are otherwise verbatim. The
  square is computed on the loop of `Tⁿ` projecting the straight segment from `0` to `a`: its class is
  `torusEndpoint⁻¹ (ofAdd a)` (`torusEndpoint_lift`), its image in `T/⟨g⟩` has endpoint `t_a` (`endpointEquivOp_lift`,
  `deckAction_translate`, `deckAction_zero_injective`), and both characters are evaluations on the loop classes
  (`degreeOneCharacter_loop`, `evaluation_natural`, `inducedHomology_loopHomologyClass`).
- B116: **dependency deviation (ledger file cycle).** The ledger places `image_one` (N14c) in `FinitePointCohomology.lean`
  with imports `IntegralRing`, `FinitePointLattices`, but N14c depends on N05c (`datum`, in `FinitePointMappingTori.lean`)
  and N13d, and the ledger records `FinitePointMappingTori.lean` as importing `FinitePointCohomology.lean` (its nodes
  N09c–e list N05f among their predecessors). Every Cohomology node depends on N05c through N05f, so the recorded
  file graph is cyclic. The implemented `FinitePointMappingTori.lean` names nothing of `FinitePointCohomology.lean`;
  its import is replaced by `Center.Native.FinitePointLattices` (the first seat's original import), and
  `FinitePointCohomology.lean` now imports `Center.Native.FinitePointMappingTori`. No node signature, name, namespace or
  visibility changed; both modules and all their importers build. For the coordinator: a ledger amendment of the two
  import lists would make the record match.
  `AffineQuotient.lean` additionally imports `Lib.AlgebraicTopology.SingularCochains.TorusExterior` (for `torusH1`,
  `characterClass`, `torusCoh_one_ext`; deviation). FREE helpers there: `degreeOneCharacter_torusEndpoint` (the character
  of a torus class on the endpoint class of `a` is its period on `ℓ_a`: `torusEndpoint_lift` on the segment loop
  `coordinatePeriodLoop`), `latticeVector` (coefficients of a lattice functional, `latticeVector_dot`),
  `pullback_projection_eq` (`π^* c` is the character class of the restriction of the character of `c`; by
  `torusCoh_one_ext` and `restriction_square`), `oppositeCharacter` (a character of `Π` as a character of `π₁(T/⟨g⟩)`,
  inverse to `endpointCharacter`), `mem_range_pullback_projection_iff` (`x ∈ im π^*` iff `x` is the character class of a
  lattice functional `ξ` with `ξ ∘ A = ξ` and `m ∣ ξ v`; by `characterRestriction_range` (N13b) and the bijectivity of
  `degreeOneCharacter`). In Center: `orbitMap_eq_projection` (`πᵢ = projection ≫ quotientEquiv⁻¹`),
  `pullback_quotientEquiv_surjective`, `range_coverPullback`; the arithmetic `evaluation_gamma_torusH1`,
  `evaluation_eta_torusH1`, `etaLattice_mulVec` (from `kernel_character_pair`), `characterClass_latticeVector_invariant`,
  `eta_eq_latticeVector`; then `image_one`: `⊆` by `invariants_one` (N06r) and `mᵢ ∣ ξ(vᵢ) = a σᵢ` (η annihilates
  `vᵢ`), `⊇` by the functionals `mᵢ γ` and `ηᵢ`.
- B117: by `image_one`; a class `a (mᵢγ) + b ηᵢ` on the line `ℤγ` has `b = 0` by its period on the second coordinate
  loop (`evaluation_gamma_torusH1`, `evaluation_eta_torusH1`: the period of `ηᵢ` there is `2` resp. `1`).
- B209/B210 (partial), B228–B234: the new FREE file `Lib/Algebra/Homology/CyclicCochainCone.lean` (recorded destination;
  registered in `Lib.lean`) holds the algebraic outputs of N24d/N24e — the ledger attaches them to the two
  mapping-torus nodes, but they name nothing topological — and the whole of N27. `Complex`, `Cycles`, `classOf`,
  `coinvariants`, `invariants` are the recorded constructors verbatim; `cycleOf` is the same cycle with a direct proof.
  `extendFunctor` is Mathlib's `ComplexShape.embeddingUpNat.extendFunctor` (`extendXIso`, `isZero_extend_X`,
  `extendHomologyIso`). The cone is defined on pairs, `(a, b) ↦ (d a, (G - 1) a - d b)`, with the `(G - 1) a` term
  transported along `i = j - 1` by `transport` (`XIsoOfEq`, with `transport_d`, `d_transport`, `transport_f`,
  `transport_eq_cast`); `cone_d` is the recorded `cast` form. Elementwise interface for ℤ-indexed complexes:
  `mem_cycles_iff`, `classOf_surjective`, `classOf_eq_zero_iff` (through `shortCycleClass_eq_zero_iff` and
  `CochainComplex.prev`), `classOf_eq_iff`, `descend`/`descendLift` (descent of a map on cycles killing coboundaries,
  `descend_classOf`), `mapCycle`, `homologyMap_classOf`; `cone_d_pair`, `cone_cycle_iff`. Then `kappa` (lift of
  `[b] ↦ [(0, b)]` to the coinvariants: `(0, (G - 1) z) = d (z, 0)`), `rho` (`[(a, b)] ↦ [a]`, invariant since
  `(G - 1) a = d b`), `kappa_injective` (`(0, z) = d (a', b)` gives `[z] = (G - 1)[a']`), `cone_exact` (a cycle `(a, b)`
  with `[a] = 0`, `a = d a'`, differs from `(0, b - (G - 1) a')` by `d (-a', 0)`), `rho_surjective` (`(G - 1) z = d b`
  gives the cycle `(z, b)`), `splitting` (`Finsupp.liftAddHom` of `t ↦ t • [c_j]` after `w.repr`;
  `splitting_rightInverse` by `linearCombination_repr`), `splitEquiv` (`AddEquiv.ofBijective` of `κ ⊕ s`).
  The two `Normal` instances are `AddSubgroup.normal_of_isAddCommutative`.
- N15a, N15c, N15d, N15e, N15f (B118, B120–B123; the classifying space `BU r`, the universal Chern class, classifying
  maps of complex vector bundles over paracompact spaces, `c₁` of tensor powers, determinants, duals, trivial bundles):
  **not implemented, no return.** Every consumer of these nodes (N15g, N15m, N15n, N16e–k, N18a–h, N35g–j) is already
  blocked by the R6 return (`python3 todo.py --blocked N15a` in the seat scratch gives exactly the R6-blocked set plus
  N15a/c–f themselves); the textbook (P047) carries the parity statement by the cellular route, which avoids them. They
  are left for the coordinator's decision together with R6; each of them is far larger than one boundary (N15a alone is
  the classifying-space theory of complex vector bundles).
- N37a–d, N37f (B357–B360, B362; the derivative representation `H →* SO(2)` of a group of smooth hyperbolic isometries
  fixing `p`, its faithfulness, rotation form, freeness off the centre, equivariance of the radial contraction):
  **not implemented, no return** — the statements are true. The recorded `derivativeRotation` lands in the *Euclidean*
  `SO(2)` (matrix in the basis `(1, i)`), which is correct because the hyperbolic metric at `p` is a scalar multiple of
  the Euclidean one: Mathlib's `UpperHalfPlane.dist_eq` gives, for an isometry `h` fixing `p`, the exact identity
  `|p - h w|² / im (h w) = |p - w|² / im w`, whose first-order term at `w = p` is `|D_p h v| = |v|`. Faithfulness
  (N37b) additionally needs that an isometry with identity differential at `p` is the identity, i.e. uniqueness of
  geodesics in `ℍ` and the naturality `h ∘ exp_p = exp_p ∘ D_p h` of the exponential map of N37e under metric
  isometries; neither is in Lib or Mathlib. This is the obstacle the second seat recorded; it is a missing FREE
  library (several boundaries), not a false statement. Their ledger consumers N38b–m, N01i–j and N41a–n were
  implemented by the first seat without them (B364–B381, B400–B413), so no live consumer remains.
- N19a (B142) and its closure (173 nodes: N19b–i, N07d, N07f, N10a/b/g/i, N11, N14a, N16h–k, N18, N20, N21g, N22d–g,
  N24a–c and the topological halves of N24d/e, N26, N28c–w, N30–N33, N35a–f/k–n, N47, N48): **the open gateway of the
  packet.** N19a is Hatcher, Lemma 2.34: `H_k(Xⁿ, Xⁿ⁻¹)` is free on the `n`-cells for `k = n` and zero otherwise, the
  generator of a cell being the image of the generator of `H_n(Dⁿ, Sⁿ⁻¹)` under its characteristic map. A route
  with the tools already in Lib: retract `A := Xⁿ⁻¹ ∪ (open cells minus their centres)` onto `Xⁿ⁻¹` (relative
  homotopy invariance), excise the closed `Xⁿ⁻¹` from the open `A` (`Relative/Excision.lean` has the open-cover
  form `excisionEquiv`, with `U = A`, `V = Xⁿ ∖ Xⁿ⁻¹`), decompose the disjoint union of open cells
  (`SingularHomology/Coproduct.lean`), and compute `H_n(Dⁿ°, Dⁿ° ∖ 0)` by local homology (`Orientation/LocalHomology.lean`,
  `EuclideanDuality.lean`). It is a multi-week library, far beyond one boundary; nothing else of the remaining packet
  can proceed without it (the other open items N29h–i, N34a/c/d, N42–N44 are large constructions of the same scale).

### Standard checks of the third seat (Claude Fable 5.1, effort high), run at head `4a354ee9` (the following commit touches only this receipt and PROGRESS.md)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (9806 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9554 jobs).`
  (`warning: Challenge.lean:42:8: declaration uses sorry` is the frozen endpoint statement `mathoverflow_1973`
  itself, unchanged since `cc698c96`; not touched by this seat.)
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit`: `Build completed successfully (9777 jobs).`
- `lake.sh build Lib` (root, with the new `Lib.Algebra.Homology.CyclicCochainCone` registered): `Build completed successfully (9498 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`
- Isolation greps on `*.lean` including the root files (Lib → Shared/Hopf/Center/W4W1, Shared → Hopf/Center,
  Center → Hopf): `0`, `0`, `0`. `git diff --stat 09bb1345 HEAD -- Hopf`: empty. No `sorry`, `axiom`, `opaque`,
  `native_decide` in the files touched by this seat (`Lib/Algebra/Homology/CyclicCochainCone.lean`,
  `Lib/AlgebraicTopology/SingularCochains/CoverTransfer.lean`, `Lib/AlgebraicTopology/SingularCochains/TorusExterior.lean`,
  `Lib/Topology/MappingTorus/AffineQuotient.lean`, `Center/Native/FinitePointCohomology.lean`,
  `Center/Native/FinitePointLattices.lean`, `Center/Native/FinitePointMappingTori.lean`, `Lib.lean`).
- Every `#print axioms` line of every public output of this seat is within `[propext, Classical.choice, Quot.sound]`
  (scratch outputs `ax_n05.out` … `ax_n27.out` in the seat directory).

## Continuation: seat `stage6-cone-sheaf-naturality` (2026-11-08)

Model: Claude Opus 5.5 (effort high). Worktree `/home/goblin/hopf-stage6-cone-sheaf-naturality`, branch
`seat/stage6-cone-sheaf-naturality`, from `center/native@a3544ccf`.

Verified before editing:

- `git rev-parse HEAD` = `a3544ccf49db65ce1bef3a8e7f45737d5840d259` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CONE_POINTS_LEDGER.md` = `eb598e20b4c227db19e556c7077b90561cde2325acc641d8755006957438f5be` (the frozen hash).

Builds through `/home/goblin/seats/stage6-cone-sheaf-naturality/lake.sh` with the git environment triple
exported. Per boundary: `lake.sh build Lib.Topology.Sheaves.ConstantCohomologyNaturality` (resp.
`…EquivariantSliceComparison`), `#print axioms` of every new public output, and a signature probe generated
from the seventeen verbatim record extracts (`/home/goblin/seats/p7-census/scratch/CP-*-record.txt`): in the
recorded `open`/namespace context, `example : ∀ <recorded binders>, <recorded type> := @<name>` for every
output, cumulatively over all boundaries done so far (`lake.sh env lean`, exit 0 at every boundary).

| Node | Commit | Public outputs | Focused check | Axioms |
|---|---|---|---|---|
| N42a | `9dc157c2` | `constantCohomology`, `pullback` | build ✔, probe ✔ | within bounds |
| N42b | `d52159b2` | `pullback_comp`, `pullback_id` | build ✔, probe ✔ | within bounds |
| N42c | `c4b37e6b` | `zeroSections`, `pullback_zero` | build ✔, probe ✔ | within bounds |
| N42d | `bea928d7` | `preimageInclusion`, `intrinsicPresheaf`, `intrinsicPresheaf_obj`, `derivedStalkIso`, `nativeDerivedStalkIsoPositive`, `nativeDerivedStalkIsoPositive_eq` | build ✔, probe ✔ | within bounds |
| N42e | `e4bb9582` | `zeroNeighborhoodGerm`, `derivedStalkIso_zero_germ` | build ✔, probe ✔ | within bounds |
| N42f | `2df8d8df` | `fibreIntoPreimage`, `fibreIntoPreimage_val`, `neighborhoodEvaluation` | build ✔, probe ✔ | within bounds |
| N42g | `a29b72fa` | `neighborhoodEvaluation_restrict` | build ✔, probe ✔ | within bounds |
| N42h | `4163912b` | `evaluationData`, `canonicalEvaluation` | build ✔, probe ✔ | within bounds |
| N42i | `c09a93e0` | `canonicalEvaluation_zero` | build ✔, probe ✔ | within bounds |
| N42j | `76bfd512` | `canonicalEvaluation_positive`, `pullback_finiteClosed` | build ✔, probe ✔ | within bounds |
| N43a | `0f219f2f` | `positiveComparison` | build ✔, probe ✔ | within bounds |
| N43b | `87c51ed4` | `locallyConstantCocycle`, `locallyConstantCocycle_value`, `zeroComparison`, `zeroComparison_value` | build ✔, probe ✔ | within bounds |
| N43c | `215ddb17` | `comparison`, `comparison_zero`, `comparison_succ` | build ✔, probe ✔ | within bounds |
| N43d | `ec9f3e64` | `comparison_naturality` | build ✔, probe ✔ | within bounds |
| N43e | `b145feff` | `coefficientMap`, `coefficientMap_apply`, `comparison_coefficient` | build ✔, probe ✔ | within bounds |
| N44 | `c7092d52` | `cofinalEvaluation_isIso`, `positiveCofinal_isIso` | build ✔, probe ✔ | within bounds |
| N46h | `c999299c` | `EquivariantSliceComparison.{centralSheafIso, centralSheafIso_hom, sheaf_slice_comparison}` | build ✔, probe ✔ | within bounds |

All names are in namespace `ConstantCohomologyNaturality` (file `Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean`,
`module`, the five recorded `public import`s, `@[expose] public section`) except N46h (file
`Lib/Topology/Sheaves/EquivariantSliceComparison.lean`, legacy header, the two recorded imports). Both files are
registered in `Lib.lean` and every output is probed in `Lib/AxiomAudit.lean`. No import deviation, no new
registered hypothesis, no `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`.

### Implementation notes

- N42a–b: `f^*` is the Ext comparison along the exact inverse image `TopCat.Sheaf.pullback` (left exact as
  a sheafified Kan extension along the representably flat `Opens.map f`, right exact as a left adjoint),
  precomposed with `ℤ_X ≅ f⁻¹ℤ_Y` and postcomposed with `f⁻¹A_Y ≅ A_X`; the identification `B_X ≅ f⁻¹B_Y` is
  `leftAdjointUniq` of the constant-sheaf adjunction and the composite `const_Y ⋙ f⁻¹ ⊣ f_* ⋙ Γ_Y = Γ_X`.
  Functoriality: `(g ∘ f)⁻¹ ≅ f⁻¹ ∘ g⁻¹` and `(𝟙)⁻¹ ≅ 𝟭` by adjoint uniqueness, the coherence of the constant
  identifications checked on global sections through the units; two abstract Ext lemmas
  (`comparison_comp_comparison`, `comparison_id`) on top of `Ext.ExactFunctorComparison`.
- N42c: global sections of `A_X` are the locally constant functions (`globalSectionsEquiv`, surjectivity by gluing
  constant sections on the fibres); the adjoint transpose of `f⁻¹A_Y ≅ A_X` is `pushforwardHom` (L1), which
  gives `pullback_zero`.
- N42d: the presheaf iso `sourceCohomologyPresheaf ≅ intrinsicPresheaf` is the Ext comparison along inverse
  image to an open subspace (`openComparison`); bijective because `j⁻¹ ≅ (-)|_V` (both left adjoint to `j_*`,
  the restriction adjunction built from `IsOpenMap.adjunction`), natural by the composition law of the
  canonical maps `ℤ_T ⟶ g⁻¹(ℤ_V^X)` (`inverseImageUnit`, `unitSection`). `derivedStalkIso` in degree zero is
  `R⁰f_* = f_*` (`rightDerivedZeroIsoSelf`) followed by `H'⁰ = sections` and the same presheaf iso, and does not
  use the resolution `I`; in positive degree it is `canonicalDerivedStalkIsoPositive` followed by the presheaf
  iso. `zeroNeighborhoodGerm` is the germ followed by the inverse stalk comparison.
- N42j: `pullback_finiteClosed` and the fibre identity behind `canonicalEvaluation_positive` both follow from
  one adjunction lemma (`comparison_adjunction`): the pushforward comparison of the inverse-image comparison
  is postcomposition with the adjoint transpose.
- N43b: direct construction: value cocycle of a locally constant function (cocycle since a 1-simplex is
  connected); every 0-cocycle is constant along paths and, on a (classically) locally contractible space,
  locally constant. `zeroComparison` is a second degree-zero comparison beside the landed
  `TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingularZero` (in the import closure, via
  `Pullback/FiniteClosedPositive.lean`); the record's `zeroComparison_value` is `rfl` for the direct
  construction; their equality is an open follow-up lemma (no equality lemma yet; queued in
  `Center/Native/ConePoints/PROGRESS.md`).
- N43d: degree zero by `pullback_zero` and singular pullback of value cocycles. Positive degree by
  `constantSheafCohomologyIsoSingular_naturality_of_global`, whose hypothesis is a *cross* naturality of the
  acyclic-resolution comparison: Ext comparison along `f⁻¹` followed by a map `f⁻¹𝒮_Y ⟶ 𝒮_X` of resolutions
  (the transposes of `cochainPullback`); the image resolution need not be acyclic, so the cross versions of
  the dimension shift and of the degree-one step are proved (`crossShiftIso_naturality`,
  `crossExtOneIso_naturality`, `crossExtIsoHomology_naturality`, `homToExactAugmented`).
- N43e: coefficient postcomposition on cochains, presheaves, sheaves and augmentations; same-category
  `Hom.extIsoGlobalHomology_naturality` for the induced map of resolutions; degree zero pointwise.
- N46h: `centralSheafIso` is comparison ≫ `centralSliceCohomologyIso` ≫ comparison⁻¹ (binder `hF` unused
  there, kept as recorded with the unused-variables linter off for that declaration); both theorems by
  `comparison_naturality` and `slice_cohomology`.
- The six drifted N46a/b/N36f/N39* records were not consumed (N46h uses only `centralSlice`, `slice`,
  `centralSliceCohomologyIso`, `slice_cohomology` at HEAD).

### Simpler mathematics

The positive-degree naturality (N43d) would shorten if `Ext.ExactFunctorComparison` and the indexed
acyclic-resolution comparison were stated once in the cross form (exact functor followed by a map of
resolutions out of the image): the existing same-category and exact-functor naturalities are its special
cases, and the finite-closed proof in `Pullback/FiniteClosedPositive.lean` becomes a corollary of
`pullback_finiteClosed` and `comparison_naturality`. Not done here (it would edit landed files outside scope).

Parallel constructions kept (input for a later consolidation seat):

- `inverseImageRestrictionIso` ∥ `TopCat.Sheaf.OpenRestriction.pullbackRestrictionIso`
  (`Lib/Topology/Sheaves/OpenRestriction/StalkUnit.lean`) — kept because the recorded imports cannot reach the
  landed one.
- `pathSimplex` / `edgeFace` ∥ `AlgebraicTopology.Hurewicz.pathSimplex` / `simplexFace`
  (`Lib/AlgebraicTopology/Hurewicz/SimplexPaths.lean`) — kept because the recorded imports cannot reach the
  landed ones.
- `valueCochain` ∥ `TopCat.SingularCochainSheaf.zeroCochainOfFunction`
  (`Lib/Topology/Sheaves/SingularCochainSheaf/DegreeZeroFunctions.lean`) — an in-closure overlap; to be merged by
  the consolidation seat.

### Returns

None. No mismatch with the frozen records; no statement found false.

### Final check lines (seat `stage6-cone-sheaf-naturality`)

- `lake.sh build Lib Lib.AxiomAudit` — exit 0, `Build completed successfully (9710 jobs).`; every `#print axioms`
  line within `[propext, Classical.choice, Quot.sound]` (7281 full, 217 `[propext, Quot.sound]`, 45 `[propext]`,
  5 `[Quot.sound]`, 43 none; 0 `sorryAx`).
- `lake.sh build Shared Center Center.Proof.AxiomAudit W4W1` — exit 0, `Build completed successfully (10072 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9765 jobs).`
- Isolation greps (`--include='*.lean'`): nothing in `Lib/` imports Shared/Hopf/Center/W4W1/Unused; nothing in
  `Shared/` imports Hopf/Center; nothing in `Center/` imports Hopf — all empty.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- `git diff --check a3544ccf HEAD` — clean.

### Review fixes (zero-context review `stage6-cone-sheaf-naturality-FABLE-REVIEW.md` §5, 2026-11-08)

Model: Claude Opus 5.5 (effort low). Three minor fixes, one commit each, on top of `c0242c33`:

- `539f5e02` — deleted the dead public helpers `restrictionAdjunction_unit_app` and
  `unit_globalSections_transpose` (with its `set_option … in`) from
  `Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean`: introduced on this branch, referenced nowhere in
  `Lib/ Shared/ Center/ W4W1/ Unused/`, never probed in `Lib/AxiomAudit.lean` (so no probe removed).
  Output count: the 40 recorded public outputs (37 in `ConstantCohomologyNaturality`, 3 in
  `EquivariantSliceComparison`) are unchanged — the two deleted declarations were unrecorded extras, not
  outputs; the module's public declarations shrink by two. Focused check
  `lake.sh build Lib.Topology.Sheaves.ConstantCohomologyNaturality Lib.AxiomAudit` — exit 0; the 40 `#print axioms`
  lines of the outputs are byte-identical to `c0242c33` (all `[propext, Classical.choice, Quot.sound]`).
- `a0c95163` — `zeroComparison` beside `constantSheafCohomologyIsoSingularZero` noted (N43b bullet); equality
  lemma queued in PROGRESS.
- `e686797e` — parallel constructions listed under "Simpler mathematics".

Final check lines after the fixes:

- `lake.sh build Lib Lib.AxiomAudit` — exit 0, `Build completed successfully (9710 jobs).`; axiom tally unchanged
  (7281 full, 217 `[propext, Quot.sound]`, 45 `[propext]`, 5 `[Quot.sound]`, 43 none; 0 `sorryAx`).
- Isolation greps — all empty. `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- `git diff --check a3544ccf HEAD` — clean.
