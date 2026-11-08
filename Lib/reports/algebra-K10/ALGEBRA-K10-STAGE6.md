# K10 Stage 6 receipt — the native center as a functor of the marked integral assembly datum

Model: Claude Opus 5.5 (Anthropic), seat `stage6-algebra-K10`. Effort: high.
Started 2026-11-09T00:10:37+01:00 (`date -Is`).

## Inputs verified before editing

- Branch `seat/stage6-algebra-K10`, start HEAD `a66e91818e774e0afe6a5d7efaf982806a403020` (= `center/native`).
- Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_REALIZATION_FUNCTOR_LEDGER.md`, SHA-256
  `67ad7772d79630e090765b4eea8cf7713b4dcfd2ffac1f60cf72f5502e45bacf` (matches the frozen GO).
- Textbook `CENTER_NATIVE_REALIZATION_FUNCTOR_TEXTBOOK.md` (SHA-256 recorded in the ledger).

## Method

Each production file starts from the ledger's destination interface source (§3 "Exact tested
sources"); every signature, namespace, visibility and binder list is kept verbatim and only the
`sorry` bodies are replaced. A script (`sigcheck.py`, scratch) confirms for each destination that
every declaration header of the ledger source occurs verbatim (whitespace-normalised) in the
production file. Proof-only helpers are `private`. Reused suppliers are `#check`ed per boundary in
`SUPPLIER-CHECKS.md`.

## Boundaries

### B01 — N01–N05 (affine quotient, two-stage quotient, smooth naturality)

Files: `Lib/Topology/Covering/AffineRealization.lean` (new), `Lib/Topology/Covering/AffineSmoothNaturality.lean`
(new), `Lib/Topology/Covering/OrbitComparison.lean` (existing; all earlier declarations kept, two
declarations appended). Registered in `Lib.lean`; 40 public outputs probed in `Lib/AxiomAudit.lean`.

- Signatures: 18 + 15 + 2 ledger declaration headers occur verbatim (0 mismatches).
- Focused check: `lake.sh build Lib.Topology.Covering.AffineRealization Lib.Topology.Covering.AffineSmoothNaturality Lib.Topology.Covering.OrbitComparison` — `Build completed successfully`.
- Axioms: all 40 public outputs `[propext, Classical.choice, Quot.sound]`.
- Suppliers: 34/34 resolve.
- Import note: the ledger's production header of `AffineRealization.lean` lists
  `Classification` and `StabilizerNeighborhood`; the proofs additionally import the FREE supplier
  roots the N02 record names for its proof (`Lib.Topology.Covering.FreeProductDiagonal`, for
  `FreeProductDiagonal.quotient_cover`) and two Lib manifold helpers
  (`Lib.Geometry.Manifold.LocalDiffeomorph`, `Lib.Geometry.Manifold.ContMDiff.Descent`). All are
  FREE Lib modules; no project constant enters, and no signature changes. The existing
  `OrbitComparison.lean` gains `import Mathlib.Analysis.Complex.Basic` exactly as its ledger
  header lists.
- Mathematics: P004 (N01) is the character argument; P005–P006 (N02) uses the landed free-product
  torsion theorem through `FreeProductDiagonal.quotient_cover` and separates orbits by excluding the
  finitely many group elements moving a compact neighbourhood of one base image to meet one of the
  other (the manifold `X` itself need not be locally compact); P007 (N03) is the two-stage
  comparison by equality of fibres of two quotient maps; P009 (N05) via equivariant homeomorphisms;
  the smooth part (N05 smooth) uses basis coordinates on `ℝ ⊗ K`, discreteness of the lattice
  (finitely many lattice points in a compact set), freeness and proper discontinuity of the deck
  group on `S × (ℝ ⊗ K)` (P007), and quotient charts.

## Returns

None so far.
