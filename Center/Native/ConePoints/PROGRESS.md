# Cone-points packet — progress (seat `stage6-cone-points`, branch `seat/stage6-cone-points`)

Base: `center/native@2bef9476`. Receipt: `Center/reports/native/CONE-POINTS-STAGE6.md`.
Ledger: `~/s6-notes/S6-W1-W4/CENTER_NATIVE_CONE_POINTS_LEDGER.md` (SHA-256 `f9c19765…`), 456 boundaries
in the order of its section 3; implement in that order, one boundary at a time.

## Done
- B001–B005 (N01a–N01e), `cbaa995a`: `Center/Native/FinitePointQuotients.lean` — the fixed data of the
  two cone points and their four arithmetic verifications.
- B006 (N01f), `de4d81f5`: the cyclic action `ρᵢ : ℤ/mᵢ →* Homeo(T⁴)` and the induced continuous
  `MulAction`.
- B007–B009 (N01g, N01h, N01k), `6ce448d0`: the orbit space `Space i`, the orbit map, `γ(vᵢ) = σᵢ`.
- B010 (N02a), `928bbdc4`: `Lib/Topology/Covering/FiniteQuotientGeometry.lean` — a free action of a finite
  group on a Hausdorff space is a quotient covering with `|G|`-point fibres.
- B011 (N02b), `78fc26da`: the transported atlas and its smoothness; the unit torus `(ℝ/ℤ)ⁿ` as the
  quotient of `ℝⁿ` by `ℤⁿ` with its atlas and (analytic) manifold structure;
  `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` with `SingularIntegralCohomology.torus`.
- B012 (N02c), `5383de2a`: `Lib/AlgebraicTopology/CellularCohomology/Basic.lean` (relative chains as a
  cokernel) and `Lib/AlgebraicTopology/SingularHomology/OrientedManifold.lean` (comparison with the
  quotient presentation, orientations, the local map of a covering through a sheet, descent of an
  invariant orientation to the orbit space). Twelve of fourteen outputs; `localCoverMap` and
  `quotientOrientation_local` returned to Stage 5 (R1 in the receipt: missing `[T2Space _]`), supplied
  as `localCoverMapOfT1`, `quotientOrientation_localOfT1`.

- B013–B016 (N03a–N03d), `427d3851`: freeness of the actions, the orbit maps are principal
  `Cᵢ`-coverings with `mᵢ`-point fibres, `Sᵢ` compact and connected.
- B017 (N03e), `49c7ad34`: `Center/Native/FinitePointManifolds.lean` — `T⁴` and `Sᵢ` as analytic
  manifolds (atlases transported along the coverings), `Sᵢ` second countable and Hausdorff.

- B019–B021 (N04a–N04c), `5bce13c2`: `Lib/RepresentationTheory/CyclicIntegralAlgebra.lean` — the
  integral splitting `M ≃ ℤ × ker γ` along a primitive character.
- B022–B025 (N04d–N04g), `432e7022`, `e369bc67`, `7b2fdc9c`: `Lib/Topology/MappingTorus/AffineQuotient.lean`
  — the torus coordinates of an affine cyclic action, the generator as a shift, the quotient as the
  mapping torus of the linear part, the unrolling; `MappingTorus.conjugate` (`2da4ff53`).
- B030–B031 (N05a–N05b), `00eaf6c0`: `Center/Native/FinitePointLattices.lean`.
- B032–B034 (N05c–N05e), `2b0e5f8e`: `Center/Native/FinitePointMappingTori.lean` — `Sᵢ ≃ M_{Bᵢ}`.

## In progress
- B074 (N07a): `Lib/...` cap product map (reading).

## Next
- B074–B081 (N07a–N07i, N03g), B082–B090 (N08a–N08i), then the rest of the 319 boundaries independent
  of R2/R3 in ledger order.

## Blocked
- R1: `localCoverMap`, `quotientOrientation_local` (N02c) await the Stage 5 correction; boundaries whose
  statements mention them are blocked, boundaries that only use `coverLocalMap`/`localDegreePreserving`
  are not.
- R2: N03f (B018, the orientation of `T⁴` and of `Sᵢ`) returned to Stages 1–3 (missing textbook step:
  the orientation of `T⁴` and its invariance under the determinant-one affine generator); consumers
  N11a (B155), N16k (B166) and their descendants are blocked.
- R3: N04h (B026, the cohomology ring of the torus as the exterior algebra, Hatcher 3.16) returned to
  Stages 1–3: a separate FREE development. Blocked with R2: 137 nodes (B026–B029, B035–B073, N09a–e,
  N11*, N14*, N16h–k, N18*, N28h–u, N31c,i–k, N32*, N33b–t, N35*, N47*, N48*); the list is in
  `scratch/deps.py` of the seat directory and in the receipt.
