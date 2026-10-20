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

## In progress
- B013 (N03a): `Center.Native.FinitePoint.cyclicAction_free`.

## Next
- B014–B018 (N03b–N03f), then the rest in ledger order.

## Blocked
- R1: `localCoverMap`, `quotientOrientation_local` (N02c) await the Stage 5 correction; boundaries whose
  statements mention them are blocked, boundaries that only use `coverLocalMap`/`localDegreePreserving`
  are not.
