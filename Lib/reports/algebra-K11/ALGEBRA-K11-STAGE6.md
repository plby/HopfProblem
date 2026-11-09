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

## Signature comparison method

From B02 on (and re-run for B01) the comparison file states, inside the production namespaces,
`example : ∀ binders, type := @name` for every transcript theorem/definition, and compares
structure declarations textually; a deliberately altered statement is rejected (sanity check).

## Returns

None so far.
