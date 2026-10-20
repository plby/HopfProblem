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
  signature.
- B012: `OrientedManifold.lean` does not yet import `Lib.AlgebraicTopology.CellularCohomology.FreeAction`
  (recorded in its final import list; the file is created by N10h/B102). The import will be added
  when that file exists.
- B014: `Center/Native/FinitePointQuotients.lean` imports `Lib.Topology.Covering.FiniteQuotientGeometry`
  (not in its recorded import list, but N03b's recorded dependency `finiteFreeCover` lives there; no
  signature or visibility changes, isolation respected).
- B017: `Center/Native/FinitePointManifolds.lean` imports `Center.Native.FinitePointQuotients` in place
  of the recorded `Center.Native.FinitePointMappingTori` (created by N05c/B032, which imports
  FinitePointQuotients); switched when that file exists. Helpers: `affineCap_unitTorusMk`,
  `contMDiff_affineCap`, `contMDiff_cyclicAction` (Center) and `latticeTranslation_contMDiff`,
  `contMDiff_unitTorusMk`, `unitTorus_contMDiff_of_comp`, `unitTorus_contMDiff_of_lift` (Lib).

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

## Final check lines

(pending)
