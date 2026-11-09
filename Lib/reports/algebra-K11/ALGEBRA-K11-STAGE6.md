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

## Returns

None so far.
