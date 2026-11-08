# Cone-points packet — progress (seat `stage6-cone-points`, branch `seat/stage6-cone-points`)

Base: `center/native@2bef9476`. Receipt: `Center/reports/native/CONE-POINTS-STAGE6.md` (per-boundary
table, commits, check lines, returns with reasons, implementation notes).
Ledger: `~/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_LEDGER.md` (SHA-256 `f9c19765…`), 456
boundaries in the order of its section 3 (`B001 N01a … B456 N48e`; the boundary list is in section 4
and in the interface receipt). Read one ChallengeNode record at a time (`### <node id> —` heading;
fields signature / visibility / imports / dependencies / representation / destination).

## How to resume
1. `git log --oneline` on this branch: every commit is one green boundary group (focused check passed,
   axioms within `[propext, Classical.choice, Quot.sound]`).
2. The next boundary to implement is listed under "Next" below; implement it in the destination file
   named by its ledger record (files created so far are listed under "Files").
3. Nodes listed under "Blocked" depend (through "Accepted predecessors" or "Exact earlier typed inputs")
   on a returned node; `scratch/deps2.py <ids>` in the seat directory `/home/goblin/seats/stage6-cone-points`
   computes the closure (`python3 deps2.py N03f N04h`).

## Done (boundary, node, commit)
- B001–B005 (N01a–N01e) `cbaa995a`; B006 (N01f) `de4d81f5`; B007–B009 (N01g, N01h, N01k) `6ce448d0`
  — `Center/Native/FinitePointQuotients.lean`.
- B010 (N02a) `928bbdc4`; B011 (N02b) `78fc26da` — `Lib/Topology/Covering/FiniteQuotientGeometry.lean`,
  `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` (`torus`).
- B012 (N02c) `5383de2a` — `Lib/AlgebraicTopology/CellularCohomology/Basic.lean`,
  `Lib/AlgebraicTopology/SingularHomology/OrientedManifold.lean`; 12 of 14 outputs (return R1 for
  `localCoverMap`, `quotientOrientation_local`; supplied as `localCoverMapOfT1`, `quotientOrientation_localOfT1`).
- B013–B016 (N03a–N03d) `427d3851` — FinitePointQuotients.lean.
- B017 (N03e) `49c7ad34` — `Center/Native/FinitePointManifolds.lean` (import switched in `2d05133e`).
- B019–B021 (N04a–N04c) `5bce13c2` — `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`.
- B022 (N04d) `432e7022`; B023 (N04e) `e369bc67`; B024–B025 (N04f–N04g) `7b2fdc9c` —
  `Lib/Topology/MappingTorus/AffineQuotient.lean` (+ `MappingTorus.conjugate`, `2da4ff53`; import
  switched to CoverTransfer in `50b2c5ff`).
- B026 (N04h) `aea99fd7` — **partial**: `Coh`, `Hom`, `pullback`, `pushforward`, `evaluation`, `cup`,
  `Total`, `circle`, `character`, `frontFace`, `backFace`, `cupCochain` in IntegralRing.lean. Not done:
  `gradedRing`, `gradedRing_mul`, `totalPullback`, `totalPullback_of` (need associativity and unit of
  the cup product on cohomology — provable at the chain level, not in Lib), `circleGenerator`,
  `circleGenerator_period` (the generator of `H¹(S¹)` dual to the positive loop, through `uct_zero`/UCT
  and `coordinateH1`), `cupCycle`, `cupCycle_cochain`, `cup_representative` (relate the categorical
  `cycles`/`homologyπ` of the cochain complex to `CochainCocycle.cocycleClass` and `cupProduct_cocycleClass`),
  and `marking`, `marking_generator`, `gradedMarking`, `gradedMarking_product` (return R3).
- B030–B031 (N05a–N05b) `00eaf6c0` — `Center/Native/FinitePointLattices.lean`.
- B032–B034 (N05c–N05e) `2b0e5f8e` — `Center/Native/FinitePointMappingTori.lean`.
- B077 (N07e) `20a520f1` — `Lib/AlgebraicTopology/SingularCochains/CoverTransfer.lean` (UCT sequence,
  `uct_zero`, `evaluation_positive`).
- B091–B092 (N09f–N09g) `decc6ae7` — FinitePointLattices.lean (`kernel_witness_three/four`).
- B134 (N16a) `522e1b1f`; B135–B137 (N16b–N16d) `7dc11354` — FinitePointManifolds.lean (averaging
  projector, fixed/rotating planes, the complex structure `J`, `J² = -1`, `J` commutes with `Aᵢ`).
- B141 (N17) `71385d7c` — CyclicIntegralAlgebra.lean (module header fixed in `32ded8f7`).
- B350–B352 (N36a–N36c) `6712fbd1`; B353–B356 (N36d–N36g) `3d070a25` —
  `Lib/Topology/Covering/StabilizerNeighborhood.lean` (precisely invariant neighbourhoods, the
  chart `(U × F)/H ≃ π⁻¹(U/H)`, the central fibre `F/H`).
- B382–B393 (N39a–N39l) `43442c95` — FiniteQuotientGeometry.lean (equivariant contractions descend
  to the diagonal quotient, shrinking squares).
- B394, B395, B398 (N40a, N40b, N40e) `d90c3a75`; B399 (N40f) `3d1839c8`; B396 (N40c) `3957d23c`;
  B397 (N40d) `c74254ef` — FiniteQuotientGeometry.lean (Hausdorff, countable basis, averaged metric,
  orbit metric, quotient chart, local contractibility of finite orbit quotients). N40 complete.
- B364–B369 (N38a, d, e, f, n, o) `2adf1111`; B371–B372 (N38b–c) `05677093`; B373–B375 (N38g–i)
  `19788823`; B376–B381 (N38j, N01i, N01j, N38k, N38l, N38m) `0a7a3f8c` —
  `Center/Native/FinitePointCharts.lean` (base points, stabilisers, precisely invariant discs, charts,
  central fibres, shrinking); B370 (N38p) `32f2b26c` — `Lib/GroupTheory/FreeProduct/Centralizer.lean` +
  wrapper in StabilizerNeighborhood.lean. N38 complete.
- B400, B402, B404–B413 (N41a, N41c, N41e–n) `d4360163` — FinitePointCharts.lean (retraction, charts,
  separation, countability, metrizability, local contractibility of the tube and the fibre).
- B082–B083 (N08a–b) `f5fa6a89`; B084–B085 (N08c–d) `ee6813e7` — AffineQuotient.lean (presented group
  `Π`, deck action on `ℝⁿ`, normal forms); B089–B090 (N08h–i) `dac88793` — CoverTransfer.lean (Hurewicz
  isomorphism and naturality); B111–B112 (N13a–b) `682f19b3` — AffineQuotient.lean (characters of `Π`);
  B235–B236 (N28a–b) `84384cde` — FinitePointLattices.lean; B237 (N29a) `17e29ee4` —
  `Center/Native/FinitePointPolyhedron.lean` (created); B088 (N08g) `107cacd8` — AffineQuotient.lean (abelianization of `Π`).
- B435–B441 (N46a–N46g) `326c1ef8` — FiniteQuotientGeometry.lean (slices, central-slice homotopy and
  cohomology isomorphism); B361, B363 (N37e, N37g) `a0180db0` — StabilizerNeighborhood.lean
  (hyperbolic exponential map, radial contraction; Möbius equivariance `b1240deb`); B401, B403
  (N41b, N41d) `8a77adaa` — FinitePointCharts.lean (contraction of the tube). N41 complete; B433 (N45d) `db7d9472` — FinitePointCharts.lean.

## Done by the continuation seat `stage6-cone-points-2` (Claude Opus 5.5; branch `seat/stage6-cone-points-2`, base `center/native@75930f3b`)
- B074 (N07a) `ba123a7a` — IntegralRing.lean (cap product on homology, `cap_cup_evaluation`).
- B075 (N07b) `a14a1819` — OrientedManifold.lean (fundamental class in every dimension).
- B078 (N07g) `3ac79d13`, B079 (N07h) `92563c50` — OrientedManifold.lean (`p_*[X] = m[Y]`, cup pairing of a
  covering; naturality of evaluation and cup in IntegralRing.lean).
- B080 (N07i) `086bbf29` — **partial**: `FiniteCWType` in CellularCohomology/Basic.lean; `smooth_finiteCWType`
  returned (R4).
- B086 (N08e) `10d02748` — AffineQuotient.lean (`ℝⁿ → T/⟨g⟩` is a quotient covering map; deck group `≃* Π`).
- B087 (N08f) `8c8a9137` — **returned (R5)**, supplied as `endpointEquivOp`/`endpointEquivOp_lift` (`≃* (Pi D)ᵐᵒᵖ`).
- B101 (N10f) `9208e54d` — CellularCohomology/Basic.lean (`cellularEuler`).
- B102 (N10h) `8801a79d` — new `Lib/AlgebraicTopology/CellularCohomology/FreeAction.lean` (lifted CW structure,
  `χ(X) = m χ(Y)`).
- B103–B105 (N12a–c) `2bc09fb1` — CoverTransfer.lean (lifts of simplices, face bijection, chain transfer).
- R6 recorded for N15b, N15h–l, N15o, N15p (characteristic classes, Steenrod squares, Wu formula).
- B183–B188 (N21a–f) `95c32215` — new `Lib/RepresentationTheory/Homological/CellularResolution.lean`.
- B190–B192 (N22a–c) `05606c86` — CellularResolution.lean (Hom double complex, signed total complex).
- B012 completion (amended N02c, R1 resolved) `a341e450` — `localCoverMap`, `quotientOrientation_local`.
- B018a (N03fa) `07ed13ac` — OrientedManifold.lean (coordinate generator of `H₃(S³)`, local generators of `ℝ⁴`), with
  the new Lib files `Orientation/AllDimensions.lean` (`1ce8cdb7`) and `Orientation/SimplexGenerator.lean` (`66ff1075`).
- B018b (N03fb) `498229ae` — OrientedManifold.lean (compatible class on each Euclidean ball, boundary equation).
- B018c (N03fc) `00682d2a`, B018d (N03fd) `affdb790` — OrientedManifold.lean (orientation of `ℝ⁴`, translation invariance).
- B018e, B018f (N03fe, N03ff) `da2501a1` — OrientedManifold.lean (local map of a covering, sheet formula, naturality O1).
- B018g, B018h (N03fg, N03fh) `01423a63` — OrientedManifold.lean (descent along a covering with a transitive deck group, local formula O3).
- B018i–B018l (N03fi–N03fl) `7bd7c183` — OrientedManifold.lean (positive determinant on sphere homology, the `Ψ`-square, affine family, positive affine local degree).
- B018m–B018o (N03fm–N03fo) `c4510310` — OrientedManifold.lean (lattice covering of `T⁴`, the torus orientation, equation O7).
- B018p–B018r, B018, B018s (N03fp–N03fr, N03f, N03fs) `2a757800` — FinitePointManifolds.lean (affine lift square O8, invariance O9, finite-action invariance, the actual orientations, O10). The R2 packet is complete.
- B197–B203 (N23a–N23g) `1e4817c8` — CyclicIntegralAlgebra.lean (periodic resolution, Hom identification, differentials, norm formulas, integral recurrence); B204 (N23h) `80945406` — CellularResolution.lean (cyclic components of the total complex).
- B205, B211–B219 (N25a, N25d, N25j, N25b, N25c, N25e–N25i) `9e7076f9` — new `Lib/AlgebraicTopology/CellularCohomology/SubdividedCircle.lean` (subdivided and one-vertex circle, `J`, `K`, `KJ = 1`, the homotopy, its tensor extension, dual formulas).
- B238–B241 (N29b–N29e) `747e15e4`, B242–B243 (N29f, N29g) `61d5f75a` — FinitePointPolyhedron.lean (Voronoi cell, nearest point, tiling, face translations, normalization, cell labels).
- B244 (N29j) `d2d86144` — new `Lib/Geometry/Convex/PolytopeRadial.lean` (radial homeomorphism of bounded polytopes, unit-ball homeomorphism).
- B329 (N34b) `5b08fb37` — new `Lib/AlgebraicTopology/CellularCohomology/PolyhedralSubdivision.lean` (distinguished-vertex regions as cubes).

## Done by the continuation seat `stage6-cone-points-3` (Claude Fable 5.1; branch `seat/stage6-cone-points-3`, base `center/native@09bb1345`, torus-ring packet merged)
- B026 completion, B027, B028, B029 (N04h, N04i, N04j, N04k) — no new code: the torus-ring packet supplies all 25 N04h
  outputs and N04i–N04k under the recorded names (IntegralRing.lean, TorusExterior.lean, LatticeTorus.lean); verified
  by the consumer probe `seats/stage6-cone-points-3/scratch/n04h_check.lean`. R3 is discharged. Consumers import
  `Lib.AlgebraicTopology.SingularCochains.TorusExterior` (deviation recorded in the receipt).
- B035–B043 (N05f–N05n) `4acbc8a4` — new `Center/Native/FinitePointCohomology.lean` (marked classes of `T⁴`, cup relations).
- B046–B057 (N06c–N06f, N06h, N06i, N06k–N06p) and the lattice halves of B044, B045 (N06a, N06b: `exteriorOne`,
  `exteriorTwo`) `90c77426` — FinitePointLattices.lean (exterior action matrices, norms, kernels, images, cokernels).

## Returned (full reasons in the receipt, section "Returns")
- R1 (Stage 5): N02c `localCoverMap`, `quotientOrientation_local` — missing `[T2Space X] [T2Space Y]`.
- R2 (Stages 1–3): N03f (B018) — the orientation of `T⁴` and its invariance under `gᵢ`; resolved by the re-freeze (N03fa–N03fs), implemented.
- R3 (Stages 1–3): N04h (B026) marking part — the cohomology ring of the torus (Hatcher 3.16); **discharged** by the
  FREE torus-ring packet (`Lib/reports/torus-ring/TORUS-RING-STAGE6.md`), verified by the third seat.
- R4 (Stages 1–3 or Stage 5 re-typing): N07i `smooth_finiteCWType` — classical finite CW structure needs
  cellular approximation / triangulation; Lib has the Morse cell construction `FiniteCells.Built`.
- Blocked on register P-1 (not returned): B076 (N07c, unconditional Poincaré duality).
- Blocked by R4: B081 (N03g: consumes `smooth_finiteCWType`; `torusOrientation` now exists).
- R5 (Stage 5): N08f `endpointEquiv` — with Mathlib's `FundamentalGroup` multiplication the endpoint map is an
  anti-isomorphism; corrected form `≃* (Pi D)ᵐᵒᵖ` implemented as `endpointEquivOp`.
- R6 (Stages 1–3): N15b, N15h, N15i, N15o, N15p, N15j, N15k, N15l — characteristic classes, Steenrod squares,
  mod-two duality and Wu formula (manifold route); textbook P047: the cellular route avoids them.

## Not implemented, not returned (feasible, in ledger order; the next seat can take them)
- B142 (N19a: cellular chain groups of a general CW complex, Hatcher Lemma 2.34 — deferred, large), N29h (characteristic maps of the face orbits), N29i (the CW structure on `ℝ³/L` — large),
  B328, B330, B331 (N34a, N34c, N34d: the face-flag triangulation of a finite polyhedral CW complex and its consumers — large), B357–B360, B362 (N37a–d, N37f: need the infinitesimal rigidity of hyperbolic
  isometries — the differential of a metric isometry fixing `p` is a rotation, an isometry with
  identity differential is the identity — absent from Lib/Mathlib, likely a return),
  B414–B429 (N42–N44: pullback of Ext-defined sheaf cohomology along arbitrary continuous maps
  and the derived stalk comparison in `Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean` —
  Lib has the finite-closed case only (`ConstantCohomologyPullback.lean`); large), B430–B432, B434
  (N45a–c, N45e: depend on N42/N43), B442 (N46h: depends on N43d).
- The 260 nodes formerly blocked by R3 are open since the third seat (list: `python3 deps2.py N04h` in the seat scratch,
  file `newly_free.txt`); the third seat works through them in ledger order.

- B044, B045 (cohomology halves), B065–B068 (N06a, N06b, N06ac, N06g, N06ad, N06j) `73793fa1` — FinitePointCohomology.lean
  (coordinate bases of `H*(T³)`, matrices of the exterior action); four FREE helpers appended to Lib TorusExterior.lean.

- B058–B064 (N06v–N06ab) `695c8d01` — FinitePointCohomology.lean (the marked pairing coefficients, by the
  normal form of nested cup products, tactic `cup_normal`).

- B069–B073 (N06q–N06u) `10fb7958` — FinitePointCohomology.lean (the cyclic action on `H*(T⁴)`, its matrices in the
  coordinate bases, the invariant bases `1`, `(γ, ηᵢ)`, `(γ ∪ ηᵢ, q)`, `(h, ζᵢ)`, `vol`); FREE helper `orderedCup_four`
  in TorusExterior.lean. Left in flight by the cut-off agent, finished by the continuation (same seat, Claude Fable 5.1).

- B093, B094 (N09a, N09b) `2853b1e5` — FinitePointLattices.lean (`etaLattice`, `ker (γ, ηᵢ) = im (Aᵢ - I)`, the cokernel
  `Λ/(Aᵢ - I)Λ ≃ ℤ²`).

- B095–B097 (N09c–N09e) `dc8f3e3c` — FinitePointMappingTori.lean (`abelianCoordinates`, `firstHomologyCoordinates`,
  the covering/Hurewicz square); FREE helper `deckAction_zero_injective` in AffineQuotient.lean. The file now
  imports FinitePointCohomology (recorded), CoverTransfer and FundamentalGroup/HomotopyEquiv (deviations recorded).

- B115 (N14b) `0ead2673` — FinitePointCohomology.lean (`coverPullback`, invariance under the cyclic action).

- B106–B109 (N12d–N12g) `30585482` — CoverTransfer.lean (the cohomology transfer, the degree and norm identities,
  the torsion kernel).

- B110 (N12h) `8403aa31` — CoverTransfer.lean (rational cohomology, rational pullback and transfer, the invariants,
  `p^* : Hʳ(Y;ℚ) ≃+ Hʳ(X;ℚ)^G` with `m · inverse = transfer`). The dual-complex helpers of B106–B109 are now stated
  over an arbitrary coefficient group. Left in flight by the cut-off agent, finished by the continuation (Claude Fable 5.1).

- B113 (N13c) `93b8255f` — CoverTransfer.lean (`degreeOneCharacter : H¹(X; ℤ) ≃+ Hom(π₁(X, x), ℤ)` for path-connected
  `X`, through `evaluationSuccEquiv` and the Hurewicz isomorphism; `H₀` of a path-connected space is free).

- B114 (N13d) `9122915c` — AffineQuotient.lean (`π₁(Tⁿ, 0) ≃ ℤⁿ` by the endpoint of the lift, the restriction
  square `restriction_square` stated through `endpointEquivOp`/`endpointCharacter` since `endpointEquiv` is returned (R5)).

- B116 (N14c) `58003cbe` — FinitePointCohomology.lean (`image_one`: `im πᵢ^* = ℤ(mᵢγ) ⊕ ℤηᵢ` on `H¹`); FREE dictionary
  in AffineQuotient.lean (`mem_range_pullback_projection_iff`). **Import changes** (ledger file cycle, see the receipt):
  FinitePointMappingTori imports FinitePointLattices (not FinitePointCohomology); FinitePointCohomology imports
  FinitePointMappingTori; AffineQuotient imports TorusExterior.

- B117 (N14d) `b206cf6b` — FinitePointCohomology.lean (`line_intersection_N14d`: `im πᵢ^* ∩ ℤγ = ℤ(mᵢγ)`).

- B209/B210 (partial: the `CyclicCochainCone` outputs of N24d/N24e), B228–B234 (N27a–g) `d565dd69` — new
  `Lib/Algebra/Homology/CyclicCochainCone.lean` (ℤ-extension, cycles and classes, the cone of `G - 1`, the exact
  sequence `coker ↪ Hⁿ(cone) ↠ ker` and its splitting), registered in `Lib.lean`.
- N15a, N15c–f: not implemented, no return — all consumers are already blocked by R6 (receipt note).

- N37a–d, N37f: not implemented, no return (true statements; the missing FREE library is geodesic uniqueness in `ℍ`
  and the naturality of the exponential map under isometries; their consumers N38/N41 are already implemented).

## In progress (third seat)
- Nothing in flight. The standard checks were run at `4a354ee9` (receipt, last section); the third seat stopped there.

## Next
- **N19a (B142) is the gateway**: 173 remaining nodes (N19b–i, N20, N21g, N22d–g, N24, N26, N28c–w, N30–N33, N35,
  N47, N48, …) depend on the cellular chain complex of a CW complex (Hatcher 2.34). The receipt sketches a route with
  the Lib tools (relative homotopy invariance, closed excision from `excisionEquiv`, `Coproduct.lean`, local homology).
  Plan it as its own packet; it is a multi-week library.
- Independent large items: N29h, N29i (CW structure of `ℝ³/L` from the Voronoi tiling), N34a/c/d (face-flag
  triangulation), N42–N44 (sheaf-cohomology pullback along arbitrary continuous maps; N45a–c/e, N46h follow).
- Blocked/deferred, not returned: N07c (P-1), N03g (R4 consumer), N07i (R4), N15a/c–f and the R6 chain (manifold
  route; textbook P047 avoids it), N37a–d/f (see above).
- The `CellularMappingTorus` halves of N24d/N24e (`mappingTorusT2`, `mappingTorusCW`, `E`, `G`, `G_hom`, `qComponent`,
  `q`, `q_component`) wait for N19d and N24c.

## Files created by this packet so far
- `Center/Native/FinitePointQuotients.lean`, `FinitePointManifolds.lean`, `FinitePointLattices.lean`,
  `FinitePointMappingTori.lean`, `FinitePointCharts.lean`, `FinitePointPolyhedron.lean`; `Center/Native/ConePoints/PROGRESS.md`;
  `Center/reports/native/CONE-POINTS-STAGE6.md`.
- `Lib/GroupTheory/FreeProduct/Centralizer.lean`; `Lib/Algebra/Homology/CyclicCochainCone.lean` (third seat);
- `Lib/Topology/Covering/FiniteQuotientGeometry.lean`, `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean`,
  `Lib/AlgebraicTopology/SingularCochains/CoverTransfer.lean`, `Lib/AlgebraicTopology/CellularCohomology/Basic.lean`,
  `Lib/AlgebraicTopology/SingularHomology/OrientedManifold.lean`, `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean`,
  `Lib/Topology/MappingTorus/AffineQuotient.lean`.
- Import deviations from the recorded lists (all noted in the receipt): FinitePointQuotients imports
  FiniteQuotientGeometry; FinitePointLattices imports CyclicIntegralAlgebra; FinitePointMappingTori
  imports FinitePointLattices instead of FinitePointCohomology (the recorded file graph is cyclic; FinitePointCohomology
  imports FinitePointMappingTori since B116); OrientedManifold does not yet
  import CellularCohomology/FreeAction (created by N10h); FinitePointCharts imports FinitePointQuotients,
  FinitePointManifolds, ChartedSpace/LocallyContractible, Normed/LocallyContractible instead of the
  blocked FinitePointCohomology; StabilizerNeighborhood imports FreeProduct/Centralizer and
  SpecialFunctions/Artanh; FinitePointPolyhedron imports only FinitePointLattices (PolytopeRadial does
  not exist yet).

## Continuation: seat `stage6-cone-sheaf-naturality` (Claude Opus 5.5; branch `seat/stage6-cone-sheaf-naturality`, base `center/native@a3544ccf`)
Scope: the seventeen FREE sheaf suppliers N42a–j, N43a–e, N44, N46h, in ledger order, one commit each.
Destination `Lib/Topology/Sheaves/ConstantCohomologyNaturality.lean` (N42a–N44) and
`Lib/Topology/Sheaves/EquivariantSliceComparison.lean` (N46h); both registered in `Lib.lean`, probed in
`Lib/AxiomAudit.lean`. Construction: `f^*` is the Ext comparison along the exact inverse-image functor
`TopCat.Sheaf.pullback` with the adjoint-uniqueness identification `B_X ≅ f⁻¹B_Y`.
Focused check: `lake.sh build Lib.Topology.Sheaves.ConstantCohomologyNaturality` + `#print axioms`.

### Done
- N42a — `constantCohomology`, `pullback` (commit `9dc157c2`).
- N42b — `pullback_comp`, `pullback_id` (commit `d52159b2`).
- N42c — `zeroSections`, `pullback_zero` (commit `c4b37e6b`).
- N42d — `preimageInclusion`, `intrinsicPresheaf`, `intrinsicPresheaf_obj`, `derivedStalkIso`, `nativeDerivedStalkIsoPositive`, `nativeDerivedStalkIsoPositive_eq` (commit `bea928d7`).
- N42e — `zeroNeighborhoodGerm`, `derivedStalkIso_zero_germ` (commit `e4bb9582`).
- N42f — `fibreIntoPreimage`, `fibreIntoPreimage_val`, `neighborhoodEvaluation` (commit `2df8d8df`).
- N42g — `neighborhoodEvaluation_restrict` (commit `a29b72fa`).
- N42h — `evaluationData`, `canonicalEvaluation` (commit `4163912b`).
- N42i — `canonicalEvaluation_zero` (commit `c09a93e0`).
- N42j — `canonicalEvaluation_positive`, `pullback_finiteClosed` (commit `76bfd512`).
- N43a — `positiveComparison` (commit `0f219f2f`).
- N43b — `locallyConstantCocycle`, `locallyConstantCocycle_value`, `zeroComparison`, `zeroComparison_value` (commit `87c51ed4`).
- N43c — `comparison`, `comparison_zero`, `comparison_succ` (commit `215ddb17`).
- N43d — `comparison_naturality` (commit `ec9f3e64`).
- N43e — `coefficientMap`, `coefficientMap_apply`, `comparison_coefficient` (commit `b145feff`).
- N44 — `cofinalEvaluation_isIso`, `positiveCofinal_isIso` (commit `c7092d52`).
- N46h — `centralSheafIso`, `centralSheafIso_hom`, `sheaf_slice_comparison` (commit `c999299c`).

### Next
- Nothing: all seventeen boundaries done, final gates green, receipt appended to `Center/reports/native/CONE-POINTS-STAGE6.md`.
  The consumers N45a–c/e, N47a–h, N48a–f and the S1 Wang nodes can now be implemented on these outputs.
- Queued (review fix 2): the equality lemma `zeroComparison = constantSheafCohomologyIsoSingularZero` (up to the
  evident identifications). `zeroComparison` is a second degree-zero comparison beside the landed
  `TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingularZero`; the record's `zeroComparison_value` is `rfl`
  for the direct construction; their equality is an open follow-up lemma.

### Review fixes (2026-11-08)
- Review §5 fixes 1–3 applied (`539f5e02`, `a0c95163`, `e686797e`); `lake.sh build Lib Lib.AxiomAudit` green; 40 recorded outputs and their axioms unchanged.

### Blocked / returned
- none so far.
