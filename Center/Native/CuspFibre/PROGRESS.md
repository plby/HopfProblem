# Cusp fibre

Stage 6 of the frozen cusp-fibre Challenge (ledger hash `74151c72…`, 52 boundaries B01–B52,
receipt `Center/reports/native/CUSP-FIBRE-STAGE6.md`). The earlier conditional modules of this
directory (`Invariants`, `BranchRows`, `Divisor`, `Topology`, `Specialization`, `Stalk`) are
unchanged; the registers CF1 and CF2 in `PLACEHOLDERS.md` stay open until N46 and N39 are proved.

## Done
- `3e550d8b`, `e7c3f06e`: the conditional modules (see git history).
- B01 (N01): `Lib/Geometry/Toric/A2/Model.lean` — the glued toric threefold `Y`, its height,
  the translation action, the cap, the central fibre, the dense torus, the sector marking and
  the homology/cohomology abbreviations; 56 outputs, focused build green, axioms standard.

- B02 (N02): `Center/Native/CuspFibre/Geometry.lean` — the native threefold, cap, central
  fibre and divisor identified with the model; the model hypotheses from the native construction.

- B03 (N03): `Lib/Geometry/Toric/A2/Marking.lean` — sector trivializations of the cap over a
  sector, the circuit relation `J_{r,s+1} ∘ M₀ = J_{r,s}`, the monodromy homotopy.

- B04 (N04): `Center/Native/CuspFibre/Geometry.lean` — the native collar is the model sector
  marking composed with the affine isotopy.

- B05 (N05): `Lib/Geometry/Toric/A2/LocalTopology.lean` — the deck action as a covering, normal
  crossings of the height along `W`, Hausdorff/second-countable/metrizable cap, local
  contractibility of `W` and the tubes.

- B06 (N06): `native_local_topology` in `Center/Native/CuspFibre/Geometry.lean`.

- B23 (N23): `Lib/Topology/Homotopy/LocalCollapse/Retraction.lean` — compatible retractions
  of small tubes onto a zero set from local collapses.

- B22 (N22): `Lib/Topology/Homotopy/NormalCrossingCollapse.lean` — the local collapse of a
  normal crossing.

- B24 (N24): `Lib/Geometry/Toric/A2/Retraction.lean` — the Clemens retraction of the cap.
- B25 (N25): `nativeRetraction` in `Center/Native/CuspFibre/Geometry.lean`.

- B41 (N41): `Lib/Topology/Compactification/OnePoint/EndBasis.lean` — cofinal end
  neighbourhoods of a one-point compactification and the radial disc homeomorphism.

- B43 (N43): `Lib/Topology/Gluing/CompletePreimage.lean` — the complete preimage under an open
  gluing is the cap part.

- B40 (N40): `native_base_inputs` in `Center/Native/CuspFibre/Geometry.lean`.

## In progress
- B42 (N42): established native open-gluing hypotheses.

## Next
- The CF1 chain in dependency order: B44, B45, B46; then B32, B47,
  B48; then the deferred B07 and the homology half (B08–B21, B26–B31, B33–B39), then B49–B52.

## Deferred
- B07 (N07) is deferred for size (41 outputs: blowup atlas, analytic manifold structures,
  holomorphic embeddings); no obstacle found. Everything depending on it waits.

## Blocked
- None yet. Returns to Stage 5 or Stage 1–3, if any, are listed in the receipt.
