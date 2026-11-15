# K11 Stage 6 receipt — the conifold edge of the marked native center

Seat `stage6-algebra-K11`. Model: Claude Opus 5.5, effort high.
Branch `seat/stage6-algebra-K11`, base `83efa811` (= `center/native`), verified before editing.
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CONIFOLD_EDGE_LEDGER.md`, SHA-256
`5bd80ca636326dde0e40827195d2fb94e6e104fa355afbd0d8ef02621b1e2c68` (verified 2026-11-09T00:4x+01:00).

Signature contract: the exact transcript
`/home/goblin/seats/align-algebra-K11-2/scratch/restoration-n32l/ConifoldEdge_InterfaceCheck_SOURCE.md`
(and its two component transcripts). Every boundary is checked by a generated comparison file that
re-elaborates the transcript declarations of that boundary in an isolated namespace and ascribes each
production constant to the transcript type (`#check (@prod : type_of% @transcript)`); all
comparisons pass for every boundary listed below.

## Boundaries

### B01 — N01a–N01j → `Lib/Geometry/Complex/LocalInverse.lean` (FREE)

Outputs (11): `ComplexGeometry.finiteTaylorOrder`, `localHolomorphicInverse`,
`holomorphicImplicitGraph`, `rouchClosedDisc`, `regularPatchZeroSet`, `holomorphicConstantRank`,
`oneVariableInjectiveDerivative`, `injectiveDerivativeEqualDimensions`, `localBiholomorphicInstance`,
`inverseActualImage`, `restrictComplexAtlas`.

Focused check: `lake.sh build Lib.Geometry.Complex.LocalInverse` — `Build completed successfully`.
Signature comparison: 11/11 pass. `#print axioms` of all 11: `[propext, Classical.choice, Quot.sound]`.
Module registered in `Lib.lean`; probes appended to `Lib/AxiomAudit.lean`.

Proof-route notes (same statements, proofs as in P004a–P004c with these elementary choices):
* N01a: the Taylor expansion on balls is obtained from the one-variable Cauchy theory along complex
  lines (`taylor_expansion_ball`); the zero-derivative set is clopen in the connected domain.
* N01d: the argument principle is proved by induction on the zero count (each zero split off by the
  slope function), and the integer count is continuous along `F + t (G - F)`.
* N01e: at a zero of minimal order `m` a partial derivative `g` of order `m - 1` with a nonzero first
  derivative vanishes on the zero set (this replaces the linear change of coordinates of P004b);
  the transversal line through the point is not contained in the zero set, so Rouché (N01d) on the
  parallel discs gives the zero on every graph point.
* N01g: the first nonzero Taylor term of order `m ≥ 2` is, after a holomorphic coordinate change,
  `w ↦ wᵐ` (a holomorphic `m`-th root of the unit factor), which is not injective. N01d is not used.
* N01h: the textbook induction (a nonzero differential is a coordinate; the slices are injective in
  one dimension less) gives "critical ⇒ zero differential". If the Jacobian vanishes on a ball the
  map is then constant there (mean value inequality) — this replaces the constant-rank argument; in
  dimension one N01g is used; otherwise the regular patch N01e of the Jacobian zero set is a
  positive-dimensional slab on which the map is constant. N01f is proved as stated but not consumed
  by N01h.

### B02 — N02a–N02h → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (33, including the generated `TwoConeData` constructor and projections): the second ray
basis and its dual basis, the transition and the two-chart complex threefold, the two character
charts, `TwoConeData`, `commonFaceEquality`, the two-cone subfan and its isomorphism with the
two-chart carrier, the ambient open embedding.

Focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` — `Build completed
successfully`. Signature comparison: 25 typed comparisons + 1 structure (textual) pass.
`#print axioms` of all 33 outputs: `[propext, Classical.choice, Quot.sound]`.

Proof-route notes: the character charts are compositions of the coordinate homeomorphism of the
full cone of the displayed ray basis with the identity face embeddings between cones with equal
real cones; the common-face equality is proved through the edge cone `⟨e₁, e₂⟩`, which is a face
of both cones, and the gluing relation of the toric space; the two-chart carrier is identified with
the subfan space by the holomorphic gluing theorem of `Lib.Geometry.Complex.Gluing`.

### B03 — N03a–N03f → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs delivered (36 of 39): `O(-1)` and `O(-1) ⊕ O(-1)` with their atlases and charts, the
identification of the two-chart threefold with `O(-1) ⊕ O(-1)`, the zero section and its
compactness, `NormalFiber`, `normalQuotientMap` (+ north/south chart formulas), the section normal
bundle (`SectionNormalFiber`, `SectionNormalTotal`, `SectionTangentTotal`, the two topologies,
`normalProjection`, `sectionNormalAtlas`), `originalNormalAtlas`, `originalNormalTotalMap`,
`originalNormalIso`, `transportedSection`, `transportedNormalMap`, `transportedNormalAtlas`,
`transportedNormalIso`, `transportedNormalMap_derivative`.
The remaining three (`sectionTangentAtlas`, `sectionTangentAtlas_spec`,
`normalProjection_submersion`) were first returned (see Returns) and are now delivered, completion
of 2026-11-15, with the record text plus the instance binder `[FiniteDimensional ℂ E]` placed first
among the declaration's own binders (elaborated order `{E} [NormedAddCommGroup E] [NormedSpace ℂ E]
{M} [TopologicalSpace M] [FiniteDimensional ℂ E] (a) …`), as the zero-context review's fix F1
states; the Stage-5 amendment adding that binder is authored in parallel. All 39 outputs of B03
are now present.

Focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` — `Build completed
successfully`; `lake.sh build Lib.AxiomAudit` — `Build completed successfully`. Signature
comparison: 31 comparisons generated, all pass except the three returned names (unknown
identifiers); a deliberately altered `transportedNormalMap_derivative` is rejected. `#print axioms`
of the 36 outputs: `[propext, Classical.choice, Quot.sound]`.

Proof-route notes: `sectionNormalAtlas` is built directly from normal charts — around `s l`, a chart
of `M` and a frame completing the tangent direction of the curve give the chart
`(l', [w]) ↦ (z(l'), ρ(l')w)` of the normal total space, where `ρ(l')` is the projection to the
complementary coordinates along the curve direction; the transitions are holomorphic because the
chart transition derivative is (finite-dimensional, so `C¹ ⇒ C^∞`). The normal bundle isomorphisms
come from one general statement (`normalBundle_biholomorphic`): a fibrewise linear map that is the
differential of a holomorphic `ℂ²×ℂ²`-valued map near the curve and is bijective onto
`L ⊕ L` is a biholomorphism of the normal total space onto `O(-1) ⊕ O(-1)`; holomorphy of the
inverse comes from the injectivity theorem of B01 (`bijective_mfderiv_of_injective`, which needs
neither Hausdorffness nor second countability). The transported case uses the differential of the
open embedding along the zero section and the local inverses of the embedding.

Completion (2026-11-15), the three N03f outputs. Proof route (textbook P004d/P028a):
- `sectionTangentAtlas`: tangent charts `tangentChart l₀ : (l', v) ↦ (z(l'), dφ v)` on
  `s*TM`, with `z = chartAt ℂ l₀` and `dφ` the fibre coordinate of the tangent bundle chart of `M`
  at `s l₀`, on the open set where `l'` lies in the chart of `ℙ¹` and `s l'` in the chart of `M`.
  The transition between the charts at `l₀` and `l₁` is
  `(z, w) ↦ (z₁(z₀⁻¹ z), D(φ₁ ∘ φ₀⁻¹)(φ₀ s z₀⁻¹ z) w)`; it is holomorphic because the derivative of
  a holomorphic chart transition of `M` is holomorphic (`C¹ ⇒ C^∞` in finite dimension,
  `fderiv_chart_transition_contDiffOn`). This is the only use of `[FiniteDimensional ℂ E]`.
- `sectionTangentAtlas_spec`: the base point is `z⁻¹` of the first chart coordinate and the fibre
  coordinate is the second one, so `Subtype.val` is holomorphic into `ℙ¹ × TM`
  (`Bundle.contMDiffAt_totalSpace`). Its differential is injective because the tangent chart
  factors as `Φ ∘ Subtype.val` with `Φ (l', v) = (z(l'), dφ v)` differentiable, and the chart has
  injective differential (left inverse: the inverse chart).
- `normalProjection_submersion`: in the tangent chart and the normal chart at the same `l₀` the
  projection reads `(z, w) ↦ (z, P(z)(Λ w))` (`normalProjectionRep`; `Λ` the frame, `P(z)` the
  projection along the curve direction), which is holomorphic. Surjectivity of the differential
  comes from a holomorphic local section `σ = T⁻¹ ∘ G ∘ N` through the given point, with
  `G y = (y₀, w₀ + Λ⁻¹(0, tail y − P(y₀)(Λ w₀)))` and `π ∘ σ = id` on the normal chart, so
  `dπ ∘ dσ = id`.

Completion focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` — `Build
completed successfully (8827 jobs)`; `lake.sh build Lib.AxiomAudit` — `Build completed
successfully (9724 jobs)`. Signature probes in the production namespace,
`example : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type} [TopologicalSpace M]
[FiniteDimensional ℂ E] (a : Atlas E M) … , <record type> := @name`, for the three names with the
record types verbatim: all pass. `#print axioms`: `sectionTangentAtlas`, `sectionTangentAtlas_spec`,
`normalProjection_submersion` each depend on `[propext, Classical.choice, Quot.sound]`.

### B04 — N04a–N04m → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (92, including generated structure constructors and projections): the reduced sheaf of a
subset of a normed space (`sectionRing`, `presheaf`, `sheaf`), the stalk comparison with the
ambient stalk modulo the vanishing ideal, evaluation of germs and local reduced stalks, zero
models, evaluated spaces, maps and isomorphisms, holomorphic maps and pullbacks of subsets, the
manifold sheaf comparison and transport of evaluated spaces, reduced analytic spaces, smooth points
and `smoothTangent`, the node and its reducedness, the column incidence variety (closedness, its
reduced structure as a subset of `Mat × ℙ¹`, its two charts and their isomorphisms, the atlas and
its identification with the two-chart threefold, the sheaf comparison, the holomorphic projection).

Focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` — `Build completed
successfully`; `lake.sh build Lib.AxiomAudit` — `Build completed successfully`. Signature
comparison: 70 typed comparisons + 4 structures (textual) pass; an altered `smoothTangent` is
rejected. `#print axioms` of the 92 outputs: `[propext, Classical.choice, Quot.sound]`.

Proof-route notes:
* The sheaf property of locally extendible functions is the sheaf property of a local predicate
  (`TopCat.subpresheafToTypes.isSheaf`) after forgetting to types.
* Isomorphisms of evaluated spaces are built from homeomorphisms and ring isomorphisms of sections
  (`EvaluatedIso.ofSections`); for spaces whose sections are functions (`FunctionModel`: subsets,
  manifolds, restrictions) it suffices that composition with the homeomorphism matches sections
  in both directions (`EvaluatedIso.ofModels`, and `EvaluatedMap.ofModels` for morphisms, the local
  condition coming from "a germ is a unit iff its value is nonzero"). Compatibility of the inverse
  with evaluation is automatic (`EvaluatedIso.ofHom`).
* `smoothTangent`: the parametrization is read off from the coordinate sections pulled back along
  the inverse isomorphism; a holomorphic left inverse near `x` comes from the coordinate sections of
  `Ω` pulled back along the isomorphism, which gives injectivity of `dφ` and the curve statement by
  the chain rule.
* `Mat` carries the Frobenius norm of the header; its topology agrees with the matrix topology only
  up to unfolding, so the chart computations on `Mat × ℙ¹` use a local instance `matSelfCharted`
  and the identity `𝓘(ℂ, Mat × ℂ) = 𝓘(ℂ, Mat).prod 𝓘(ℂ, ℂ)` (`holOn_ambient_iff`).
* `columnAtlas` is the two-chart structure transported along the homeomorphism
  `TwoChartSpace ≃ ColumnIncidence` glued from the two charts (`columnHomeo`).

### B05 — N05a–N05e → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (11): `columnZero`, `zeroFibreHomeomorph`, `columnZero_holomorphic`,
`columnZeroReducedIso`, `columnProjection_surjective`, `columnProjection_proper`, `nodePuncture`,
`columnPuncture`, `puncturedColumnInverse`, `puncturedColumnIso`, `columnComplexSmallness`.

Focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` and
`lake.sh build Lib.AxiomAudit` — `Build completed successfully`. Signature comparison: 11/11 pass.
`#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 11.

Proof-route notes: properness is the closed embedding into `Node × ℙ¹` followed by the projection
with compact fibre `ℙ¹`; off the zero fibre the line of a matrix is the line of any nonzero column
(`lineOfMat`), and near a matrix with a nonzero entry `(i, k)` the inverse of the resolution is one
of the two charts composed with the rational map `A ↦ (ratio, row entries)`, which gives the local
holomorphic extensions (`node_localExtension`); the normal rank is `3 - 1` because the differential
of the zero section is injective and the comparison with the two-chart threefold is biholomorphic.

### B06 — N06a–N06g → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (13): `quadraticSubstitution`, `quadraticSubstitutionInv`, `quadraticLinearEquiv`,
`determinantSubstitution`, `quadraticHypersurface`, `quadraticReducedIso`, `smoothNodeAwayZero`,
`puncturedNodeAtlas`, `puncturedNodeSheaf`, `nodeZeroNotSmooth`, `nodeSingularLocus`,
`reducedOrdinaryNodePointed`, `reducedOrdinaryNodeGerm`.

Focused check: `lake.sh build Lib.Geometry.Complex.Conifold.LocalModel` and
`lake.sh build Lib.AxiomAudit` — `Build completed successfully`. Signature comparison: 13/13 pass.
`#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 13.

Proof-route notes: isomorphisms of evaluated spaces are composed, inverted and restricted to open
sets (`EvaluatedIso.trans`, `.symm`, `.restrictModels`), so smoothness transfers along them
(`smooth_of_iso`). Near a nonzero matrix with a nonzero entry the node is the graph-type chart
`ℂ³ → Mat` of the resolution (`nodeChartIso`). At `0` the quadric is not smooth: by
`smoothTangent` the tangent space would contain the four null vectors `(1, ±i, 0, 0)`,
`(0, 0, 1, ±i)`, hence be all of `ℂ⁴`, and the parametrization would then cover a neighbourhood
of `0` by the inverse function theorem, while `(ε, 0, 0, 0)` is not on the quadric.

### B07 — N07a–N07e → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (6): `nodeHeight`, `nodeHeightHol`, `nodeHeight_otherProduct`, `northHeight`,
`southHeight`, `toricHeightSquare`. Focused check and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 6/6 pass. `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 6.

Proof-route note: `toricHeightSquare` is checked on the two charts of the two-chart threefold,
where the toric height is the height character evaluated by the monomial charts (exponents
`⟨e_last, eᵢ⟩ = 1`, and `1 + 1 - 1` for the third ray of the second cone).

### B08 — N08a–N08h → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (29): the row incidence variety with `rowAtlas`, `rowNorth`, `rowSouth`, `rowCharts`,
`rowProjection`, `rowProjectionHol`, `rowTotalSpaceComparison`, the row zero fibre
(`rowZero`, `rowZeroFibreHomeomorph`, `rowZero_holomorphic`, `rowZeroReducedIso`),
`rowProjection_properSurjective`, `rowPuncture`, `puncturedRowInverse`, `puncturedRowIso`,
`rowComplexSmallness`; `ProjectiveThree`, `projectiveThreeChart`, `projectiveThreeAtlas`,
`projectiveThreeAtlas_spec`, `projectiveQuadricSet`, `ProjectiveQuadric`,
`projectiveQuadricEvaluated`, `lineProductAtlas`, `projectiveMatrix`, `segre`, `segreIso`,
`segreInverse_ordered`. Focused check and `Lib.AxiomAudit` build: `Build completed successfully`.
Signature comparison: 26/26 pass. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for
all 29.

Proof-route notes: the row structure is the column structure transported by transposition
(`rowColumnHomeo`), so its charts, zero fibre and smallness follow from the column ones; the
punctured row isomorphism uses the column local extensions composed with transposition.
Projective three-space gets the four affine charts with rational transitions (`coverAtlas`). The
Segre map is a continuous bijection from the compact `ℙ¹ × ℙ¹` onto the Hausdorff quadric; near a
point with a nonzero entry `(i, k)` its inverse is `[v] ↦ ([column k], [row i])`, holomorphic in
the affine chart of that entry, which gives the holomorphic extensions of the sections.

### B09 — N09a–N09e → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (7): `puncturedFlop`, `puncturedFlopHol`, `flopOverIdentity`,
`noContinuousFlopExtension`, `basedTranspose`, `basedTranspose_biholomorphic`,
`transposeProjectionSquare`. Focused check and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 7/7 pass. `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 7.

Proof-route note: along `t ↦ (t l mᵀ, l)` the flop is `(t l mᵀ, m)`, so a continuous extension
would send the zero-fibre point over `l` to the zero-fibre point over every `m`.

### B10 — N10a–N10f → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (24, including the `RealAtlas` structure, constructor and fields): `lineProjector`,
`RankOneProjector`, `hermitianProjector`, `hermitianProjector_formula`, `projectorLine`,
`projectorLine_coordinates`, `RealAtlas`, `projectorRealAtlas`, `projectorNorth`,
`projectorSouth`, `projectorAtlas_coordinates`, `projectorLine_smooth`, `projectorDiffeomorph`,
`hermitianIncidence_iff`, `HermitianIncidence`, `hermitianIncidenceAtlas`, `hermitianNorth`,
`hermitianSouth`, `hermitianIncidence_coordinates`, `hermitianIncidenceDiffeomorph`,
`hermitianProjectionSquare`. Focused check and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 19 typed comparisons + 1 structure pass. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 24.

Proof-route notes: two Hermitian idempotents with the same image are equal (`QP = P`, `PQ = Q`,
`P = P* = (QP)* = PQ = Q`), which identifies rank-one projectors with lines. The projector space
gets the two charts `P ↦ P₁₀/P₀₀`, `P ↦ P₀₁/P₁₁` with transition `z ↦ z⁻¹`; the immersion property
of the entries follows from the chart coordinate being a quotient of two entries. Holomorphic
maps are real smooth (`contMDiffAt_real_of_complex`, `isManifold_real_of_complex`), and the
Hermitian incidence structure is the column structure transported along
`(A, L) ↦ (A, P_L)` (`transport_real_smooth`).

### B11 — N11a–N11g → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (41): `outer`, `hermitianNorm`, `outer_frobeniusNorm`, `RModel`, `Link`, `linkAtlas`,
`linkInclusion`, `link_regularLevel`, `UnitVector`, `oppositeWeightSetoid`, `SpinorQuotient`,
`spinorQuotientAtlas`, `PositiveSlice`, `positiveSliceAtlas`, `sliceInclusion`, `sliceOpen`,
`sliceDiffeomorph`, `sliceCover`, `positiveSliceSmoothCoordinates`, `normalizedFactor`,
`linkFactorization`, `qi`, `qj`, `leftQuaternion`, `rightQuaternion`, `ImaginaryUnit`,
`QuaternionUnit`, `imaginaryUnitAtlas`, `quaternionUnitAtlas`, `sphereProductAtlas`,
`sphereTwoCoordinateHomeomorph`, `sphereThreeCoordinateHomeomorph`, `quaternionSphereAtlases_spec`,
`quaternionLink`, `quaternionLink_spec`, `hopfLiftPlus`, `hopfLiftMinus`, `quaternionPair`,
`quaternionLinkInverse`, `quaternionLinkInverse_spec`, `linkSphereProduct`. Focused check and
`Lib.AxiomAudit` build: `Build completed successfully`. Signature comparison: 34 typed
comparisons pass; the seven abbreviation bodies and the explicit bodies of `oppositeWeightSetoid`,
`sliceInclusion`, `sliceOpen` and `linkInclusion` checked by `rfl`. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 41.

Proof-route notes: the Mathlib unit spheres carry the primary smooth structures, transported to
the imaginary and unit quaternions; `S² × S³` is changed to the model `ℝ⁵` along a linear
equivalence (`realModelChange`). `[s, l] ↦ (u i u⁻¹, u v)` is well defined because
`u(ts) = u·t`, `v(t⁻¹l) = t⁻¹·v`, injective because a quaternion commuting with `i` is complex, and
surjective by the Hopf lifts `(1 - x i)/|1 - x i|` (`(1 - x i) i = x (1 - x i)` as `x² = -1`) and
`j · lift(j⁻¹ x j)`; compact to Hausdorff gives the homeomorphism, and the quotient and the link
get the transported structures. The factorization is inverted on the link by
`A ↦ (u i u⁻¹, u · v(row/Aᵢⱼ))` with `u` the quaternion of the `j`-th column, a rational function
of the entries; this left inverse, the column charts `(s₁/s₀, s₀l₀, s₀l₁)` of the node and the
immersion of the spheres give smoothness and injectivity of the differential of the link
inclusion. The kernel of `d‖A‖²` is five-dimensional because the radial curve `eᵗA` has
`‖eᵗA‖² = e²ᵗ`, and the range is contained in it because `‖A‖² = 1` on the link.

### B12 — N12a–N12f → `Lib/Geometry/Complex/Conifold/LocalModel.lean` (FREE)

Outputs (25): `Incidence`, `incidenceTopology`, `incidenceAtlas`, `incidenceProjection`,
`incidenceLine`, `incidenceNorm`, `scaleIncidence`, `incidenceInverse`, `nodeBall`, `openDisc`,
`openDiscAtlas`, `closedDisc`, `discBoundary`, `closedDiscCharts`, `discBoundaryAtlas`,
`tautologicalIncidenceHomeomorph`, `closedDisc_structure`, `closedDisc_compact`, `boundaryLink`,
`radialAnnulus`, `radialCollar`, `nodeAnnulus`, `annularProjectionIso`, `properMetricShrinking`,
`exists_closedBall_preimage_subset`. Focused check and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 24 typed comparisons pass (`Incidence` is a body-only
abbreviation, copied verbatim). `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 25.

Proof-route notes: the boundary sphere bundle carries the link structure transported along
`x ↦ r⁻¹ π(x)`. Smoothness into a resolution is checked on maps of the form `s lᵀ` with `s, l`
smooth and nonvanishing, through the column charts (and the transposed column charts for the
row resolution); smoothness into the link is checked through the rational retraction of B11 and
the unit spheres. The radial collar is `(p, t) ↦ (1 + t/r) p` with inverse
`y ↦ ((r/‖y‖) y, ‖y‖ - r)`. The closed disc bundle is a manifold with boundary through half-space
parametrizations: incidence charts with the first coordinate exponentiated in the interior, and
`(-t, ψ)` composed with the inverse collar near the boundary; transition maps are composites of
smooth maps on open subsets of `ℝ⁶`, and a parametrization sends a point to the boundary hyperplane
exactly when the point is a limit of points outside the disc. The annular isomorphism of reduced
spaces repeats the punctured comparison of B05/B08 on the annulus.

### B13 — N13 → `Lib/Topology/Covering/CompactOrbitNeighborhood.lean` (FREE, new module registered in `Lib.lean`)

Output (1): `exists_compactOrbitNeighborhood`. Focused check and `Lib.AxiomAudit` build: `Build
completed successfully`. Signature comparison: 1/1 pass. `#print axioms`: `[propext,
Classical.choice, Quot.sound]`.

Proof-route note: a compact neighbourhood `L` of `K` meets only finitely many of its translates;
for those `g ≠ 1` separate `K` from `gK` by open sets `U_g`, `V_g` and take
`W = int L ∩ ⋂ (U_g ∩ g⁻¹V_g)`.

### B14 — N14a–N14c → `Lib/Topology/Covering/CompactOrbitNeighborhood.lean` and new `Lib/Geometry/Complex/CompactOrbitSheet.lean` (FREE, registered in `Lib.lean`)

Outputs (3): `orbitMap_saturation`, `orbitMap_isOpen`, `ComplexGeometry.compactOrbitSheet_biholomorphic`.
Focused check and `Lib.AxiomAudit` build: `Build completed successfully`. Signature comparison: 3/3
pass. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 3.

Proof-route note: on `W` the holomorphic orbit map is injective because two points of one orbit
in `W` differ by an element `g` with `gW ∩ W ≠ ∅`, hence `g = 1`; B01's
`inverseActualImage` (injective holomorphic maps in equal dimensions are biholomorphisms onto their
open images) finishes.

### B15 — N15a–N15g → new `Lib/Geometry/Complex/Toric/OrbitStrata.lean` (FREE, registered in `Lib.lean`)

Outputs (15): `FanCone`, `coneOfIndex`, `coneOfIndex_injective`, `orbitLabel`, `zeroCoordinateFace`,
`orbitLabel_descends`, `orbitLabel_chart`, `orbitStratum`, `torusScale`, `torusScale_chart`,
`orbitStratum_singleOrbit`, `orbitStratum_closure`, `commonEdge`, `commonEdgeClosure`,
`orbitClosures_intersect`. Focused check and `Lib.AxiomAudit` build: `Build completed successfully`.
Signature comparison: 14 typed comparisons pass (`FanCone` is a body-only abbreviation, copied
verbatim). `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 15.

Proof-route notes: the vanishing face has the basis-free description
`{v ∈ σ | ⟨m, v⟩ = 0 whenever p(m) ≠ 0}`, which restriction to a face preserves because the face
character is a unit there and clears every character of the face (`faceCharacter_clear`); the
face is the cone of a reindexed basis, hence a fan cone. A point with label `C` lies in the chart
of `C` with all ray coordinates zero, and the torus element with coordinates `∏ᵣ uᵣ^{⟨eⱼ*, bᵣ⟩}`
carries the base point to it. Labels can only shrink near a point (open nonvanishing conditions),
which closes `{y | C ⊆ label y}`; conversely the points with the coordinates of the rays of `D` off
`C` set to `ε` converge to a point of the stratum of `D`. For the two-cone data the stratum of the
common edge `⟨e₁, e₂⟩` is the punctured zero section, and its closure is the compact zero section in
the Hausdorff toric space.

### B16 — N16 → new `Center/Native/Complex/ConifoldEdge.lean` (CHARGED, registered in `Center.lean`)

Outputs (5): `Center.Native.Complex.ConifoldEdge.signedAction`, `correctedAction_hypotheses`,
`signedAction_units`, `signedAction_label`, `signedAction_original`. Focused check and
`Center.Proof.AxiomAudit` build (probe import added): `Build completed successfully`. Signature
comparison: 5/5 pass. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 5.

Proof-route note: `T_m` is the filled toric action of `-m` by definition (`rfl`); its inverse is
`T_{-m}` by the action laws; finite returns are the proper discontinuity of the C5 filling pulled
back along `m ↦ -m`, and freeness is its cancellation property. The unit formula is
`cuspUnit` at `-m` with `mulVec_neg`.

### B17 — N17a–N17c → `Lib/Geometry/Complex/Toric/OrbitStrata.lean` (FREE)

Outputs (3): `ComplexGeometry.correctedChartAction_zero_iff`, `correctedAction_label`,
`correctedAction_orbitClosure`. Focused check and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 3/3 pass. `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 3.

Proof-route note: the corrected chart action multiplies the sheared character by units, so it
vanishes exactly where the sheared character does; the shear pullback maps the characters of the
image cone onto those of the source cone (its inverse is the shear by `-ℓ`), so the basis-free
vanishing face is carried by the real shear; orbit closures are `{y | C ⊆ label y}` by B15.

### B18 — N18a–N18e → `Center/Native/Complex/ConifoldEdge.lean` (CHARGED)

Outputs (11): `nativeTwoConeData`, `nativeTwoConeData_basis`, `nativeTwoConeMap`,
`nativeTwoConeMap_spec`, `nativeDiagonalCone`, `nativeDiagonalCurve`, `nativeDiagonalCurve_zero`,
`nativeDiagonalCurve_height`, `nativeDiagonal_noCommonCone`, `nativeDiagonal_translate`,
`nativeDiagonal_disjoint` (namespace `Center.Native.Complex.ConifoldEdge`). Focused check and
`Center.Proof.AxiomAudit` build: `Build completed successfully`. Signature comparison: 11/11 pass
(the transcript's `ConifoldEdgeInterfaceCheck.` mirror namespaces in `open` lines read as the
production namespaces). `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 11.

Proof-route notes: the two cones are the up and down triangles at the origin; their common edge is
the diagonal cone at `0`, so B15's `commonEdgeClosure` gives the zero section. A height-one lattice
point of a native triangle cone is one of its three vertices (the barycentric coordinates are
integers), and each triangle has a single pair of vertices on an antidiagonal, which separates the
diagonal cones. The shear by `-m` moves height-one points by `-B₀ m`, so B17's
`correctedAction_orbitClosure` gives the translation, and B15's `orbitClosures_intersect` the
disjointness.

### B19 — N19a–N19f → `Center/Native/Complex/ConifoldEdge.lean` (CHARGED)

Outputs (24): `NativeTube`, `nativeIncidenceMap`, `FillingSheet` (structure and fields),
`fillingSheet`, `sheetDomain`, `sheetRadius`, `fillingQuotient`, `sheetLift`, `fillingImage`,
`fillingSheetIso`, `fillingNeighborhoodMap`, `fillingNeighborhoodMap_spec`, `sheetClosedImage`,
`sheetClosedImage_compact`, `smallerDisc_in_sheet`, `fillingTwoChartDomain`, `fillingTwoChartMap`,
`fillingNormalIso`, `fillingNeighborhood_height`. Focused check and `Center.Proof.AxiomAudit`
build: `Build completed successfully`. Signature comparison: 18 typed comparisons and the
`FillingSheet` structure pass. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 24.

Proof-route notes: the sheet is B13's neighbourhood of the compact zero section (disjoint from its
translates by B18) cut down to the open image of the column resolution. The sheet map to the
filling is injective because two points of an orbit in the sheet differ by the identity, so it is a
bijective holomorphic map in equal dimensions and B01's local biholomorphism theorem with
`diffeomorphOfBijective` makes it a biholomorphism; the sheet radius comes from B12's proper
shrinking along the projection to the node; the height formula is B07's `toricHeightSquare`; the
normal bundle is B03's `transportedNormalIso`.

### B20 — N20a–N20d → `Center/Native/Complex/ConifoldEdge.lean` (CHARGED)

Outputs (10): `selectedCapMap`, `capImage`, `selectedCapIso`, `selectedCapMap_equations`,
`capSheetDomain`, `capSheetRadius`, `capSheetMap`, `capSheetMap_spec`, `capNeighborhoodMap`,
`selectedRestrictionSquare`. Focused check and `Center.Proof.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 10/10 pass. `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 10.

Proof-route note: the selected cap map is the chosen open holomorphic embedding of the restricted
comparison; onto its image it is bijective with bijective differential (B01, T2-free), hence a
biholomorphism by `diffeomorphOfBijective`. The zero fibre of the column resolution has filling
height `0`, so proper shrinking gives a disc bundle inside the cap part of the sheet.

### B21 — N21a–N21c → `Center/Native/Complex/ConifoldEdge.lean` (CHARGED)

Outputs (8): `fixedCarrierAtlas`, `nativeSheetMap`, `nativeSheetMap_spec`, `nativeNeighborhoodMap`,
`nativeClosedImage_compact`, `nativeProjectionSquare`, `markedCuspCoordinate`, `nativeChartRadius`.
Focused check and `Center.Proof.AxiomAudit` build: `Build completed successfully`. Signature
comparison: 8/8 pass. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 8.

Proof-route note: the sheet map is `β ∘ capSheetMap`, an open holomorphic embedding since `β` is an
open embedding and a local biholomorphism. The center projection on `β` is the cap projection,
which is the attachment projection through the selected cap. For any native attachment the marked
cusp coordinate of its projection is the filling height wherever that height is smaller than
`exp (-2πY)`: at height `0` both sides are the cusp, and otherwise the point is the image of a
horoball representative `z` with `1/δ < Im ζ`, whose height is `e(z)` and whose projection is
`[z]`, so `Im ζ > Y` and the marked coordinate is `e(z)`. Continuity of `a₀₀ a₁₁` at `0` gives the
radius.

### B22 — N22a–N22g → new `Lib/Geometry/Complex/Conifold/Contraction.lean` (FREE)

Outputs (27): `Neighborhood` (structure and its 8 fields), `Neighborhood.section`,
`Neighborhood.curve`, `Neighborhood.collapseRel`, `Collapse`, `collapse`, `collapsedPoint`,
`collapse_equations`, `collapse_closed`, `collapse_hausdorff`, `exterior`, `collapseExterior`,
`exteriorHomeomorph`, `exteriorHomeomorph_value`, `nodeChartDomain`, `collapseNodeChart`,
`collapseNodeChart_value`, `collapseTransition`, `collapse_secondCountable`. Registered in
`Lib.lean`. `Lib` and `Lib.AxiomAudit` build: `Build completed successfully`. Signature comparison:
16 of 18 typed comparisons and the `Neighborhood` structure pass; `exterior` and
`collapseExterior` carry the section's `[T2Space M]` (returned, see Returns). `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 27.

Proof-route note: the curve is compact (image of `ℙ¹`), hence closed in Hausdorff `M`; the
preimage of the image of a set disjoint from the curve, or containing it, is the set, which gives
the closed map, the Hausdorff separation (compact curve against a point by
`SeparatedNhds.of_isCompact_isCompact`) and the open exterior homeomorphism. The node chart is the
comparison of two quotient maps with the same fibres from the disc bundle: the contraction on the
saturated open set `range j`, and the resolution, which is proper (`columnProjection_proper`
restricted to the node ball) hence closed and quotient; the fibres agree by
`incidence_eq_of_projection` off the zero section. Second countability by the two-set open cover.

### B23 — N23a–N23i → `Lib/Geometry/Complex/Conifold/Contraction.lean` (FREE)

Outputs (35): `collapseNodeOpen`, `collapseExteriorOpen`, `collapseSectionRing`,
`collapseRestriction`, `collapsePresheaf`, `collapsePresheaf_isSheaf`, `collapseSectionValue`,
`collapseEvaluation`, `collapseEvaluation_germ`, `collapseEvaluated`, `collapseNodeIso`,
`collapseNodeIso_base`, `collapseExteriorIso`, `collapseExteriorIso_base`,
`collapse_reducedAnalytic`, `collapseHolomorphic`, `collapseHolomorphic_base`, `collapse_proper`,
`collapse_singular`, `AlternativeCollapse` (structure, constructor and 13 fields),
`collapseUniqueIso`, `collapse_compact`. `Lib` and `Lib.AxiomAudit` build: `Build completed
successfully`. Signature comparison: 19 of 22 typed comparisons and the `AlternativeCollapse`
structure pass; `collapseExteriorOpen`, `collapsePresheaf` and `collapseEvaluated` carry the
section's `[T2Space M]` (returned with B22/N22d, see Returns). `#print axioms`: `[propext,
Classical.choice, Quot.sound]` for all 35.

Proof-route notes: the sheaf condition is unique gluing of the node and exterior parts separately
(locally extendible and holomorphic functions are local). Germs are evaluated by a colimit cocone of
values; a germ with nonzero value is a unit because its section is nonvanishing on a smaller open set
(through the node chart near the curve, through `M` elsewhere), which gives local stalks and the
holomorphic contraction (`EvaluatedMap.ofModels`). The two charts are `EvaluatedIso.ofModels` with
the function model of the contraction: on the node part a node section extends to the exterior part
through the biholomorphism of the disc bundle onto its image (B01's local inverse in equal
dimension), and on the exterior part a holomorphic function gives the node part through
`node_localExtension` off the zero fibre. Reducedness and the singular locus use generic restriction
tools proved here (restriction of restrictions, restriction of subsets, transfer of smoothness and of
zero models along restriction and isomorphisms, charts of a complex manifold); the collapsed point is
not smooth because the node is not smooth at `0` (`nodeZeroNotSmooth`). Uniqueness: two quotient
maps with the same fibres give the homeomorphism; sections of a reduced space are determined by their
values (local isomorphisms to zero models and invertibility of the section maps of an isomorphism),
the section correspondence is built through the given node and exterior isomorphisms and glued with
the sheaf condition of the target, and an isomorphism between spaces whose sections are functions is
determined by its map of points.

### B24 — N24a–N24g → `Lib/Geometry/Complex/Conifold/Contraction.lean` (FREE)

Outputs (42): `Radii` (structure, constructor and 7 fields), `Neighborhood.openImage`,
`Neighborhood.closedImage`, `compactExterior`, `annularExterior`, `compactExteriorCharts`,
`compactExterior_manifold`, `compactExterior_compact`, `exteriorCollar`, `exteriorCollarCharts`,
`exteriorCollar_spec`, `attachingImage`, `attachingMap`, `attachingIso`, `attachingIso_base`,
`annularLeft`, `annularRight`, `AnnularFilling`, `annularInl`, `annularInr`,
`originalReconstruction`, `originalAnnularAtlas`, `originalReconstruction_spec`, `annularNodeLeft`,
`annularNodeRight`, `AnnularNode`, `annularNodeInl`, `annularNodeInr`, `nodeReconstruction`,
`annularNodeEvaluated`, `nodeReconstructionIso`, `nodeReconstruction_spec`, `annularCollapse`,
`annularCollapse_square`. `Lib.Geometry.Complex.Conifold.Contraction` build: `Build completed
successfully`. Signature comparison: 28 of 32 typed comparisons and the `Radii` structure pass;
`annularExterior`, `compactExteriorCharts`, `attachingImage` and `annularNodeEvaluated` carry the
section's `[T2Space M]` (returned with N22d/N23a, see Returns). `#print axioms`: `[propext,
Classical.choice, Quot.sound]` for all 42. New import: `Lib.Geometry.Complex.Transport` (FREE).

Proof-route notes: the compact exterior carries B12's `halfCharts`: off the closed disc bundle of
radius `r` a chart of `M` followed by `exp` in the first coordinate, and at the boundary an outward
radial collar of the disc bundle (B12's collar parametrization with the opposite sign and half-width
`min (r/2) ((ε-r)/2)`), transported to `M` through the biholomorphism of the disc bundle onto its
image (`Neighborhood.halfTransport`). Smoothness of maps into a set with half-space charts reduces to
smoothness of their composite with the inclusion (`halfCharts_contMDiffAt_of_val`). The gluings are
homeomorphisms by `glueHomeomorph`; the original atlas on the filling is `CuspFilling.pullbackAtlas`; the
attaching isomorphism composes B12's `annularColumnIso` with `manifoldOpensIso` of the disc bundle.

### B25 — N25a–N25f → `Lib/Geometry/Complex/Conifold/Contraction.lean` (FREE)

Outputs (18): `puncturedRowDisc`, `oppositeAttach`, `oppositeInclude`, `oppositeGraph_closed`,
`Opposite`, `oppositeInl`, `oppositeInr`, `oppositeAtlas`, `opposite_structure`, `oppositeCollapse`,
`oppositeCollapseHolomorphic`, `oppositeCollapse_spec`, `oppositeCollapse_proper`,
`opposite_compact`, `oppositeReconstruction`, `oppositeAnnularAtlas`, `annularOppositeCollapse`,
`oppositeReconstruction_spec`. `Lib.Geometry.Complex.Conifold.Contraction` build: `Build completed
successfully`. Signature comparison: 17/17 pass. `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 18.

Proof-route notes: the graph of the attaching map is closed: off the zero section of the row disc
bundle by continuity, and near it because the attaching map sends small row points to small column
points, which lie in a neighbourhood of the curve separated from any exterior point (properness of
the column resolution, `exists_closedBall_preimage_subset`). The gluing uses
`ComplexManifold.glueAtlas` with the row charts composed with a linear identification `ℂ³ ≅ E`
(`rowDiscAtlas`); the transition is the punctured flop of LocalModel, holomorphic in both directions
because the map of points of an isomorphism of reduced manifold spaces is holomorphic
(`evaluatedIso_base_hol`: it pulls back chart coordinates). The holomorphic map to the contracted
space is `EvaluatedMap.ofModels`, checked on the two pieces through the local biholomorphisms of the
gluing; properness is local on the target (`IsOpenCover.isClosedMap_iff_restrictPreimage`: the row
resolution over the node part, the exterior homeomorphism elsewhere) with compact fibres (the zero
section over the collapsed point, single points elsewhere).

### B26 — N26a–N26g, N26j → `Lib/Geometry/Complex/Conifold/Contraction.lean` (FREE)

Outputs (78): the base data (`BaseData` and its fields, `collapsedBase`, `collapsedBase_local`,
`collapsedBase_square`, `oppositeBase`, `annularOppositeBase`, `oppositeBase_spec`), the
identifications of neighbourhoods (`NeighborhoodEquiv` and its fields, `attaching_natural`,
`collapseNaturality`, `collapseNaturality_spec`, `oppositeNaturality`, `annularNaturality`,
`oppositeNaturality_spec`, `base_naturality`), and the change and shrinking of radii
(`changeRadii` … `shrinkNode_pieces`, 46 declarations). `Lib.Geometry.Complex.Conifold.Contraction`
build: `Build completed successfully`. Signature comparison: 55 comparisons and 2 structures, 54
pass as generated. The remaining one, `shrinkNodeBallInclusion`, fails only because the generator
replaces the transcript's `def` body with `sorry`, so `hK` drops out of the generated signature.
The transcript `def` elaborated with its own body (`scratch/check/B26nb.lean`) matches the production
constant. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 78.

Proof-route notes:

- An identification of neighbourhoods preserves the curve: column points over `0` go to column
  points over `0` because the node automorphism fixes `0`. It therefore descends to a homeomorphism
  of the contracted spaces.
- Sections pull back on both pieces:
  - On the node part, by the evaluated isomorphism of the node (`model_hom`).
  - On the exterior part, by composing with the biholomorphism.
  - On the overlap, the compatibilities match through `column_square`.
- `EvaluatedIso.ofModels` then gives `collapseNaturality`. Its uniqueness is `evaluatedIso_ext`.
- The flops are identified on the two pieces:
  - On the exterior, by the biholomorphism.
  - On the row disc bundle, by the row identification.
  - The attaching maps agree by `column_lift`.
- Holomorphy comes from `holomorphic_glue_iff`. The inverse is the forward map of `V.symm`.
- Restricting a neighbourhood to a smaller radius leaves the section, the curve and the relation
  unchanged definitionally, so the contracted spaces are the same type.
- The isomorphism of contracted spaces (`shrinkCollapseIso`) extends a node section of the smaller
  ball to the larger ball:
  - Outside radius `ε`, by the exterior function through the column lift.
  - Local extendibility there comes from `node_localExtension`.
- The inverse of `shrinkOpposite` is holomorphic on the row disc bundle by a local argument on two
  open pieces:
  - Below `ε`, it is the row inclusion.
  - Off the zero section, it is the exterior inclusion composed with the attaching map, through the
    punctured flop.
  - Each piece uses `contMDiffAt_of_comp_isLocalDiffeomorphAt` with `open_inclusion`.

### B27 — N27a–N27e → `Center/Native/Complex/ConifoldEdge.lean` (CHARGED)

Outputs (29): `selectedComparison` … `nativeBase_square` (N27a, N27aa, N27b, N27c, N27ca, N27d,
N27e). `Center.Native.Complex.ConifoldEdge` now also imports
`Lib.Geometry.Complex.Conifold.Contraction`, as the ledger's import list prescribes. Build:
`Build completed successfully`. Signature comparison: 24/24 pass. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 29 (probes in `Center/Proof/AxiomAudit.lean`).

Proof-route notes: the selected local analytic data are definitionally the data of the selected
comparison, so the cap sheet map of B21 restricted to the open disc bundle of the chart radius is
the neighbourhood map. It is an open embedding and holomorphic because the inclusion of the disc
bundle into the cap sheet domain is. The rest instantiates B22–B26:
- the normal bundle is `transportedNormalIso` (B03) through the two-chart comparison;
- the contraction, the reconstructions and the flop come from Contraction;
- the flop's map to the contracted space is `EvaluatedMap.ofModels`, through the flop
  reconstruction;
- the base is the marked cusp coordinate. Its biholomorphy comes from the two `HolOn` clauses of
  `compactBase_compatibility`. Its node-height clause comes from `nativeChartRadius`.

### B28F — N28fa–N28fc → new `Lib/LinearAlgebra/TensorProduct/RightComplexification.lean` (FREE)

Outputs (18): `Carrier` … `basis_tmul` (N28fa), `dualExtension`, `dualExtension_tmul`,
`dualExtension_basis` (N28fb), `tensorEvaluation`, `tensorEvaluation_value`,
`tensorEvaluation_matrixUnit`, `matrix_coordinates` (N28fc). The module header is
`module` / `public import` / `@[expose] public section`, as the ledger prescribes, and it is
registered in `Lib.lean`. Build: `Build completed successfully`. Signature comparison: 17/17 pass
(the abbrev `Carrier` has no separate type). `#print axioms`: `[propext, Classical.choice,
Quot.sound]` for all 18.

Proof-route notes: the complex structure is transported along `TensorProduct.comm`, so `toLeft` is
linear by `apply_symm_apply`. The coordinates are those of `Basis.baseChange`
(`baseChange_repr_tmul`). The dual extension is `IsBaseChange.toDualBaseChange` for the left base
change `TensorProduct.isBaseChange`, conjugated by `toLeft`. A local instance
`TensorProduct.instModule` avoids the `ℤ`-module diamond with `AddCommGroup.toIntModule`.
`matrix_coordinates` is `LinearMap.toMatrix_mulVec_repr`.

### B28 — N28 → new `Center/Native/Complex/ConifoldCenter.lean` (CHARGED)

Outputs (3): `nativeCore_matrices`, `nativeCore_operators`, `nativeCore_orientation`, registered in
`Center.lean`. Build: `Build completed successfully`. Signature comparison: 3/3 pass.
`#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 3.

Proof-route notes: this reuses the landed core of `ProjectorExchangeCore`: `native_matrices`,
`native_pair_matrices`, the fields of `nativePair`, `native_peripheral_sign` and
`orientationV_sign`. The only new identity, `n² = 0`, is checked on the matrix through
`toMatrixAlgEquiv`.

### B29 — N29a–N29k → `Center/Native/Complex/ConifoldCenter.lean` (CHARGED)

Outputs (58): the complexified core `CoreSpinor` … `coreIntegral_discrete`. `ConifoldCenter`
imports `Lib.LinearAlgebra.TensorProduct.RightComplexification` (ledger import list). Build:
`Build completed successfully`. Signature comparison: 52/52 pass. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 58.

Proof-route notes:
- The coordinates, extended basis, dual extension and tensor evaluation specialize B28F at
  `basisV`. The north and south tensor formulas expand by bilinearity into matrix units.
- The core node, line and column resolution are homeomorphic to the node, `ℙ¹` and the column
  resolution:
  - the matrix map is an isometry for the induced norm;
  - the projective map of the coordinate isomorphism is continuous for both quotient topologies;
  - ranges and lines correspond through `Submodule.map_le_map_iff_of_injective`.
- `coreColumnAtlas` is the pulled-back atlas, so `coreIncidenceIso` is biholomorphic by transport.
- The decorated neighbourhood map is the native neighbourhood map composed with this
  identification. Its height square is the node-height clause of `nativeChartRadius`.
- The Hilbert–Schmidt norm is `Matrix.frobenius_norm_def`.
- The integral lattice is the image of `v ↦ v ⊗ 1`. It is discrete because distinct points differ
  by at least `1` in an integral coordinate. It spans the real plane over `ℝ` by its real
  coordinates.

### B30 — N30 → new `Lib/Geometry/Complex/Conifold/Transport.lean` (FREE)

Outputs (5): `idDiagonalExchange`, `idDiagonalExchange_expansion`, `idDiagonalExchange_coordinates`,
`det_idDiagonalExchange`, `endomorphism_idDiagonalExchange`, registered in `Lib.lean`. Build:
`Build completed successfully`. Signature comparison: 5/5 pass. `#print axioms`: within
`[propext, Classical.choice, Quot.sound]` for all 5.

Proof-route notes: entrywise computation (`fin_cases`, `field_simp`, `ring`) and
`Matrix.det_fin_two_of`. Uniqueness of the coordinates of an endomorphism is the coordinate
statement applied to its matrix.

### B31 — N31a–N31f → `Lib/Geometry/Complex/Conifold/Transport.lean` (FREE)

Outputs (12): `horizontalRayBasis` … `peripheralFiniteGeneratorChanges`. Build:
`Build completed successfully`. Signature comparison: 12/12 pass. `#print axioms`: within
`[propext, Classical.choice, Quot.sound]` for all 12.

Proof-route notes:
- The horizontal ray basis is the standard basis mapped by an explicit unimodular automorphism.
- The torus action in the first character chart is checked on characters through the monomial
  formula of `firstCharacterChart_spec`. The exponents are the dot products with the rays, and
  `zpow` splits only on the nonzero torus coordinates.
- Translation by a lattice automorphism maps characters through the transpose
  (`dotProduct_characterPullback`). The cone conditions transfer because the rays of one cone lie
  in the real cone of the other, and characters are nonnegative on the real cone.
- The remaining three nodes are matrix computations.

### B32 — N32a–N32t → new `Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Operations.lean` (FREE) and `Lib/Geometry/Complex/Conifold/Transport.lean` (FREE)

Outputs (67): N32a–N32n and N32t (`associatedSheaf` … `tensorEndSheafIso_value`,
`evaluationAtFiberLift` … `associatedLoopTransport_value`, 55) in `Operations`, registered in
`Lib.lean`; N32o–N32s (`tensorEvaluation` … `segreTransport`, 12) in `Transport`. Build:
`Build completed successfully`. Signature comparison: 65 `type_of%` comparisons pass, and the two
body-only abbreviations `associatedSheaf` and `RightComplex` match the transcript text verbatim.
`#print axioms`: within `[propext, Classical.choice, Quot.sound]` for all 67.

Check notes:
- Five transcript definitions (`representationSheaf`, `complexTensorPresheaf`,
  `complexTensorSheaf`, `tensorEndSheafIso`, `tensorEndSheafIso_value`) have the body `sorry` in
  the generated check file, so Lean drops the unused section variables `p hp`. The check file
  mentions `p hp` in these bodies, and then all five pass. This is the same generator effect as
  B26's `shrinkNodeBallInclusion`.
- `tensorEndSheafIso` takes `[Module.Free ℂ S] [Module.Finite ℂ S]` before `ρ`, as in the transcript.

Proof-route notes:
- Each local-system sheaf is the sheaf of equivariant locally constant functions on the cover.
  - Every comparison map into such a sheaf is built from an explicit stalk map. Through the
    stalk-comparison criterion, it is an isomorphism once the stalk maps are bijective.
  - Stalk maps are equivariant and locally constant on tensors by `TensorProduct.induction_on`.
  - Surjectivity uses the stalk evaluation.
  - Injectivity uses a local section of the covering map. There, an equivariant section is
    constant, so a germ that vanishes at one lift vanishes on a neighbourhood.
- The ℤ-module structure of a sheaf section group is the canonical one. Tensor maps go through the
  additive homomorphisms promoted to ℤ-linear maps (`map_intCast_smul`).
- The quotient isomorphism compares the cokernel stalkwise with `M ⧸ A`.
- The loop transport is evaluation at a lift composed with the deck translation.
- The Segre and quadric transports in `Transport` are entrywise computations with
  `LinearMap.toMatrix'`.

### B33 — N33a–N33i → `Center/Native/Complex/ConifoldCenter.lean` (CHARGED)

Outputs (27): `nativeCoreRepresentation` … `nativeRowTransport_value`. `ConifoldCenter` now
imports `Lib.Topology.Sheaves.PrincipalCoverLocalSystem.Operations` (FREE). Build:
`Build completed successfully`. Signature comparison: 24/24 `type_of%` comparisons pass. The three
body-only abbreviations `nativeCoreSheaf`, `nativeRowSheaf` and `nativeComplexRowSheaf` match the
transcript text verbatim. `#print axioms`: `[propext, Classical.choice, Quot.sound]` for all 27.

Proof-route notes:
- The core representation is `actionV` read as linear automorphisms. The `V₀` action is the
  matrix action restricted to `V₀`, and `ℤγ` is invariant by `gammaLine_invariant`.
- `qV` is equivariant by `actionV_quotient`.
- The quotient isomorphism is `associatedQuotientIso` followed by the coefficient isomorphism for
  the identity `V₀/ℤγ ≃ U_V`, which is equivariant on representatives. The square follows from
  `associatedQuotientIso_square` and the section values.
- The reference, transport and row statements specialize B32 (`evaluationAtFiberLift`,
  `associatedLoopTransport_value`, `dualScalarSheafIso_value`).
- The four generator values are the columns of `native_matrices`.

### B34 — N34a–N34j → `Center/Native/Complex/ConifoldCenter.lean` (CHARGED)

Outputs (27): `nativeIntegralComparison` … `nativePairing_square`. `ConifoldCenter` now imports
`Lib.Geometry.Complex.Conifold.Transport` (FREE, for `idDiagonalExchange`). Build:
`Build completed successfully`. Signature comparison: 26/26 `type_of%` comparisons pass, and the
body-only abbreviation `nativeComplexSheaf` matches the transcript text verbatim. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 27.

Proof-route notes:
- The comparisons are identities. Their stalk maps are identities by `Functor.map_id`.
- The values of `P` and `n` on `ū, w̄` come from `native_pair_matrices`, so `P x = x₀ ū` and
  `n x = x₁ ū`. This gives the four ranges and kernels.
- The two quotients are torsion-free because each line is the kernel of a coordinate functional to
  `ℤ`.
- `coreCoordinateMap` is the linear isomorphism `q ↦ [[q₀+q₁, q₂-q₃], [q₂+q₃, q₀-q₁]]` (inverse from
  `idDiagonalExchange_coordinates`), followed by `coreMatrix.symm`.
  - The operator formula is checked after applying `coreMatrix`, which is multiplicative.
  - The determinant is `det_idDiagonalExchange`.

### B35 — N35a–N35e → `Lib/Geometry/Complex/Conifold/Transport.lean` (FREE)

Outputs (7): `no_fixedExchange_allLines`, `integralMatrixFamily_constant`,
`imaginaryLine_integralIntersection`, `exchangeLinearEquiv`, `exchangeColumnInvolution`,
`exchangeColumnInvolution_spec`, `exchangeDoesNotExtendFlop`. Build:
`Build completed successfully`. Signature comparison: 7/7 pass. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 7.

Proof-route notes:
- No exchange fixes all lines. Write `F = [[a,b],[c,d]]`.
  - The lines `[1:0]` and `[0:1]` force `a = d = 0`.
  - The line `[1:1]` forces `b² = -1`.
  - The line `[1:i]` then gives `i/2 = -i/2`.
  - The proof uses the explicit projectors `v v*/|v|²`, not `Submodule.starProjection`.
- Integral matrix families are constant by `PreconnectedSpace.constant`, since `ℤ^{m×n}` is
  discrete.
- An integral point `(a, b)` of `ℂ(1, i)` has `b = ia`, so `a = Im b = 0`.
- The exchange involution is the column transport of `F`.
  - It is involutive because the matrix of `F` squares to `1`, and because
    `Projectivization.map` of `F` is involutive.
- The flop does not extend. Take the curves `t ↦ ([[t,0],[0,0]], [1:0])` and
  `t ↦ ([[0,t],[0,0]], [1:0])` in the column resolution.
  - They meet at `t = 0`.
  - Off `t = 0` their flop images have the row lines `[1:0]` and `[0:1]` (`lineOfMat_unique`).
  - So a continuous extension would give `[1:0] = [0:1]` by `tendsto_nhds_unique` in the
    Hausdorff line.
  - The involution `F` plays no role in this statement.

### B36 — N36a–N36b → `Center/Native/Complex/ConifoldCenter.lean` (CHARGED)

Outputs: the structure `NativeConifoldCertificate` (69 fields; with `mk` and the projections, 71
names) and `nativeConifoldCertificate`. One FREE helper is appended to
`Lib/Geometry/Complex/Conifold/Contraction.lean`:
`collapse_ordinaryNode`, with its lemma `collapseNodeChart_collapsedPoint`. It states that at the
collapsed point the contracted space is pointed-germ isomorphic to the quadric
`∑ yᵢ² = 0` at `0`. Build: `Build completed successfully`. `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all 72 Center names and both Lib helpers.

Signature comparison:
- The generator compares structures only as text. The production structure replaces the
  transcript's `by sorry` membership proofs with real proofs, so the text differs. The structure
  was therefore compared semantically instead:
  - The transcript structure was elaborated as `NativeConifoldCertificate_tc`.
  - Both `fun c => ⟨c.f₁, …, c.f₆₉⟩` maps were checked, production to transcript and back.
    Both elaborate, so the parameters agree and all 69 field types are definitionally equal.
  - The field names and their order agree.
- `nativeConifoldCertificate`: 1/1 `type_of%` comparison passes.

Proof-route notes:
- Each field is the corresponding earlier output (B16–B35) specialized to `nativeNeighborhood`
  and `nativeRadii`.
- The ordinary node is the one new argument. Compose:
  - the node-chart isomorphism `collapseNodeIso` (collapse near the curve ≅ node ball);
  - the inverse of the restriction of `quadraticReducedIso` to the node ball.
  - The collapsed point goes to the node `0` (`nodeChart_symm_exists`), and the node `0` to the
    quadric point `0`.

## Unreferenced helpers deleted (completion 2026-11-15, review fix F7)

The zero-context review (§2.5) lists 45 declarations of this branch that nothing references. None
is a recorded output (no name occurs in the ledger) and none exists on `center/native`, so they are
deleted rather than moved to `Unused/`. Each was checked: absent from the ledger, its only
occurrence in the repository was its own declaration, and after the deletion the name occurs
nowhere and `lake.sh build Lib.AxiomAudit Center.Native.Complex.ConifoldEdge
Center.Native.Complex.ConifoldCenter` is green (`Build completed successfully (9853 jobs)`).
Deleted (44):
- `Center/Native/Complex/ConifoldEdge.lean` (2): `diagFirst`, `diagSecond`.
- `Lib/Geometry/Complex/Conifold/Contraction.lean` (14): `alternativeHomeo_collapse`, `glueHomeomorph_apply`, `manifoldOpensIso_base`, `Neighborhood.discIso_apply`, `oppositeColumn_val`, `originalReconstruction_inl`, `originalReconstruction_inr`, `puncturedRowDisc_le`, `restrictRestrictIso_base`, `shrinkOpposite_inl`, `shrinkOpposite_inr`, `subsetRestrictIso_base`, `symm_collapseHomeo`, `symm_exteriorMap`.
- `Lib/Geometry/Complex/Conifold/LocalModel.lean` (23): `columnNorth_eq_homeo`, `columnSouth_eq_homeo`, `contDiffAt_complex_mk`, `EvaluatedIso.ofSections_base`, `EvaluatedIso.restrictModels_base`, `EvaluatedIso.symm_base`, `EvaluatedIso.trans_base`, `linearSubsetIso_base`, `linearSubsetIso_inv_base`, `lineTcc_inv`, `normalLift_mk`, `parametrization_isOpenEmbedding`, `quaternionPair_val`, `rowNorth_eq`, `rowSouth_eq`, `segreHomeo_apply`, `sumNorthChart_apply`, `sumSouthChart_apply`, `tangentCoordChange_eq_fderiv`, `tautologicalNorthChart_symm`, `tautologicalSouthChart_symm`, `tautSumFibre_north`, `tautSumFibre_south`.
- `Lib/Geometry/Complex/LocalInverse.lean` (1): `finSplitCLE_symm_apply_fst`.
- `Lib/Geometry/Complex/Toric/OrbitStrata.lean` (1): `torusScaleMap_chart`.
- `Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Operations.lean` (3): `coefficientIso_value`, `localConst_eval`, `tensorAddHom_tmul`.

Kept (1): `finSnocCLE_apply` (`Lib/Geometry/Complex/LocalInverse.lean`) is a `@[simp]` lemma that a
`simp` call in the same file uses (the build fails at `LocalInverse.lean:1157` without it), so it
is referenced after all. Two `omit [T2Space M] in` lines that preceded `puncturedRowDisc_le` and
`oppositeColumn_val` went with them.

## Zero-context review 2026-11-15

Review `/home/goblin/s6-notes/review/stage6-algebra-K11-FABLE-REVIEW.md` of the branch at
`69fbd16d7` (verdict: mergeable with fixes). Dispositions (dated 2026-11-15T23:40:43+01:00):

| Fix | Disposition |
|---|---|
| F1 — the three N03f outputs absent | Delivered with `[FiniteDimensional ℂ E]` first among the own binders, commit 8d83bbb8e (B03 section). The Stage-5 amendment adding the binder to the record is in progress. |
| F2 — `[T2Space M]` cascade over N22a–N26j | Stage 5 amendment in progress (re-elaboration of the region with the instance inclusion explicit). Production is unchanged; it is the reference text. |
| F3 — PROGRESS cites `e119442b` for B03 | Fixed: the on-branch B03 commit is `2cda6a998`. |
| F4 — final checks only in PROGRESS | The "Final checks" section below. |
| F5 — `Contraction.lean` imports `Lib.Geometry.Complex.Transport`, not in the record's `imports:` | Stage 5 amendment in progress. |
| F6 — `collapse_ordinaryNode`, `collapseNodeChart_collapsedPoint` unrecorded | Stage 5 amendment in progress (register them as FREE outputs). |
| F7 — 45 unreferenced helpers | 44 deleted, `finSnocCLE_apply` kept because a `simp` call uses it; commit fcbd55b3b (list in the previous section). |
| F8 — two anonymous instances | Named `twoChartOverlap_nonempty`, `unitVector_compactSpace`; no other anonymous `instance` in the files this branch adds or changes; commit 151304402. |
| F9 — `LocalModel.lean` size | Later consolidation (split along B02–B04 / B05–B09 / B10–B12, general tools to `Lib/Topology` and `Lib/Geometry/Manifold`). |
| F10 — "B32 argument-order deviation" | There is none: `tensorEndSheafIso` takes `[Module.Free ℂ S] [Module.Finite ℂ S]` before `ρ` exactly as the record N32n. This receipt and PROGRESS never claimed a deviation (the B32 note says "as in the transcript"); the phrase came from a summary outside the branch and is not repeated here. |
| F11 — vacuous `(F) (hF : F * F = 1)` in `exchangeDoesNotExtendFlop` | Stage 5 amendment in progress (record N35e). |

## Final checks

First run 2026-11-09 at `69fbd16d7` (recorded then in PROGRESS): gate and chain green, `git diff
--check` clean, census `ratchet PASS`, isolation greps clean, native circuit 118944 constants / 0
Hopf, certificate 96296 / 0 Hopf / 0 Shared.Proof.LCP / 0 Unused.

Run after the completion, 2026-11-15T23:44:58+01:00, on the code of `66a75a702` (the receipt commit changes no Lean
file); all commands through `/home/goblin/seats/stage6-algebra-K11/lake.sh`:
- Gate `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10240 jobs)`. Axiom probes: no `sorryAx`, every
  `#print axioms` line within `[propext, Classical.choice, Quot.sound]`.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9780
  jobs)`.
- Isolation (`--include='*.lean'`): `Lib/` imports nothing of `Shared`/`Hopf`/`Center`/`W4W1`/`Unused`,
  `Shared/` nothing of `Hopf`/`Center`, `Center/` nothing of `Hopf` or `W4W1` — all three greps empty.
  No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` in the lines the branch adds.
- `git diff --check 83efa811 HEAD`: clean.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Signature probes of the three new outputs (`example : ∀ binders, type := @name`, record types
  with `[FiniteDimensional ℂ E]`): pass; `#print axioms` of each: `[propext, Classical.choice,
  Quot.sound]`.
- Closure lines (`lake.sh env lean --run scripts/closure_count.lean …`):
  - `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization Hopf`: 118944
    constants, 0 from modules with prefix Hopf (unchanged).
  - `Center.Native.Complex.ConifoldCenter Center.Native.Complex.ConifoldEdge.nativeConifoldCertificate Hopf`:
    96296 constants, 0 from Hopf.
  - same with prefix `Shared.Proof.LCP`: 96296 constants, 0 from Shared.Proof.LCP.
  - same with prefix `Unused`: 96296 constants, 0 from Unused.
  The certificate closure is unchanged: the deleted helpers and the three new N03f outputs are not
  in it.

Completion seat: Claude Opus 5.5, effort low (fresh agent, 2026-11-15).

## Signature comparison method

From B02 on (and re-run for B01) the comparison file states, inside the production namespaces,
`example : ∀ binders, type := @name` for every transcript theorem/definition, and compares
structure declarations textually; a deliberately altered statement is rejected (sanity check).
Declarations stated under a transcript `variable` block are re-elaborated verbatim as
`name_tc … := sorry` (in the scratch comparison file only) and compared by
`example : type_of% @name_tc := @name`, so the variable inclusion rule is the same on both sides.

## Returns

* **B03 / N03f → Stage 5** (type/API mismatch; delivered 2026-11-15 with the binder, see B03):
  `sectionTangentAtlas`, `sectionTangentAtlas_spec`, `normalProjection_submersion`. They are stated for an arbitrary complex normed space `E`
  (no `[FiniteDimensional ℂ E]`, no completeness). An atlas on the pulled-back tangent bundle
  `s*TM` needs `C¹` (holomorphic) dependence of the chart transition derivatives on the base point;
  for a `C¹` atlas this is available from `C¹ ⇒ C^∞` only in finite dimension, and for incomplete `E`
  the statement can fail. Requested change: add `[FiniteDimensional ℂ E]` (or the hypothesis
  `Module.finrank ℂ E = 3`, as in `sectionNormalAtlas`) to the three declarations. Every use in the
  packet has `finrank E = 3`, and no other output of the packet consumes them: `sectionNormalAtlas`
  and the normal isomorphisms are delivered without them.
* **B22 / N22d → Stage 5** (type/API mismatch): `exterior`, `collapseExterior`. The section
  variable line of N22d contains `[T2Space M]`, but the transcript bodies (`by sorry`) do not use it,
  so Lean drops it from these two definitions: the elaborated signatures are for arbitrary `M`.
  There the openness obligations `IsOpen K.curveᶜ` and `IsOpen {z | z ≠ collapsedPoint K}` are
  false: gluing two copies of a disc bundle along the complement of one point `z` of the zero
  section is a non-Hausdorff complex threefold, the first copy is a `Neighborhood`, and the second
  copy of `z` lies in the closure of the curve but not on it. The delivered definitions keep the
  source text verbatim and therefore depend on the section's `[T2Space M]`; every consumer in the
  packet (`exteriorHomeomorph`, `collapseTransition`, the collapse sheaf and the opposite gluing)
  is stated with `[T2Space M]` in scope and elaborates unchanged. Requested change: record
  `[T2Space M]` in the frozen signatures of `exterior` and `collapseExterior`.
* **B23 / N23a → Stage 5** (type/API mismatch, same cause): `collapseExteriorOpen`,
  `collapsePresheaf`, `collapseEvaluated`. The N23a section line contains `[T2Space M]`; the
  transcript bodies do not use it, so the elaborated signatures lack it. `collapseExteriorOpen K U`
  has carrier `{x | x ∉ K.curve ∧ collapse K x ∈ U}`, open only when the curve is closed (false in
  the non-Hausdorff example above, for `U` the whole space), and `collapsePresheaf` and
  `collapseEvaluated` are built on it. Delivered verbatim with the section's `[T2Space M]`; all other
  N23 signatures, which mention these constants in their types, compare equal. Requested change:
  record `[T2Space M]` in the three frozen signatures.
* **B24 / N24a, N24d, N24f → Stage 5** (same cause): `annularExterior` (carrier `(K.closedImage a)ᶜ`,
  open only when the image of the compact closed disc bundle is closed), `compactExteriorCharts`
  (without separation the compact exterior can have isolated points, so no half-space charts),
  `attachingImage` (built on `annularExterior`) and `annularNodeEvaluated` (built on
  `collapseEvaluated`). Delivered verbatim with the section's `[T2Space M]`.
