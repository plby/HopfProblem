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

## In progress
- B010 (N02a): `Lib/Topology/Covering/FiniteQuotientGeometry.lean`, `EquivariantQuotientGeometry.finiteFreeCover`.

## Next
- B011–B018 (N02b, N02c, N03a–N03f), then the rest in ledger order.

## Blocked
- None.
