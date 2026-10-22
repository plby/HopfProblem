# CF2 collapse formula — Stage 6 progress

Model: Claude Opus 5.5 (effort: high). Branch `seat/stage6-cf2-collapse-formula` from
`center/native` @ `05eeac1d5a0ab8077aa819de467176f308cffcf5`.
Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CF2_COLLAPSE_FORMULA_LEDGER.md`,
sha256 `5ae7d7149f9ff5293038823edc70e2f1fdea1e1df7e155497c4973822051e03b` (verified).
The ChallengeNode records parse from ledger §2 (`### N..` + fenced JSON); signatures are the
`signature` field, copied verbatim without the `sorry` bodies.

## Done

| Boundary | Node | Commit | Notes |
|---|---|---|---|
| CF2-01 | N01 | — (retained) | recorded names elaborate with recorded types (imports of the record) |
| CF2-02 | N02 | — (retained) | as above |
| CF2-03 | N03 | `d9df05ba` | `Center/Native/CuspFibre/CollapseCoordinates.lean` |
| CF2-04 | N04 | `999546d3` | `Lib/AlgebraicTopology/SingularHomology/Relative/Disconnected.lean` (module) |
| CF2-05 | N05 | `f95529cb` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` (legacy); 30 outputs, types compared with the ledger block (all match); extra import `Lib.AlgebraicTopology.SingularHomology.Relative.Support` (FREE Lib, relative-cycle classes) |
| CF2-06 | N06 | `2c2ea0a8` | `Lib/AlgebraicTopology/SingularHomology/GraphCylinder.lean` (legacy); 4 outputs, types match the ledger; extra import `Relative.Support`; `mixed_cycle` does not use `hgraph`, `hvertex`, `hsphere`, `hdistinct` (frozen statement kept; `linter.unusedVariables` silenced for it) |
| CF2-07 | N07 | `2b4a4bca` | `Center/Native/CuspFibre/CollapseSeparation.lean`; 7 outputs, types match; helper `pair_discrete` |
| CF2-08 | N08 | `157825a5` | `Center/Native/CuspFibre/CollapseEdges.lean`; 18 outputs, types match; helpers for the side ratio, the torus action on the first three boundary curves and edge injectivity |
| CF2-09 | N09 | `e5591856` | `Center/Native/CuspFibre/CollapsePeriods.lean`; 9 outputs, types match |
| CF2-10 | N10 | `3028f310` | `Center/Native/CuspFibre/MixedCollapse.lean`; 12 outputs, types match; `projectiveLineClass_eq_positiveClass` is `rfl` as recorded |
| CF2-11 | N11 | `269c7ed4` | `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean`; 21 outputs, types match; extra import `Lib.AlgebraicTopology.Hurewicz.PrismOperator.TwoTriangles` (FREE Lib) |
| CF2-13 | N13 | — (retained) | recorded names elaborate with recorded types |

## In progress

CF2-12 (N12).

## Next

N12, N14, N15 in this order.

## Plan for N12 (not yet started in Lean)

* `hexagonIntoPlane` continuity: `continuous_lam` (as in `continuous_baseCoord`, N08).
* `polygonChain_plane_boundary`: `polygonChain_boundary` (A2) + `edge_side` (sides avoid 0).
* `polygonChain_positive_local` (the orientation computation): (L1) for `κ ∈ H₂(ℝ², Σ)` the
  restrictions to `(ℝ², ℝ² ∖ y)`, `y ∉ Σ`, agree with `planeLocalClass y` along paths in
  `ℝ² ∖ Σ` (radial homotopy argument of N11 `boundaryDirection_homotopic`, generalized);
  (L2) two chains whose boundaries differ by the boundary of a chain supported in `Σ` have the
  same relative class at `y ∉ Σ` (`H₂(ℝ²) = 0`); compare at a point `y₁ = L(bary)` inside the
  cone over side 3 (right side, `det (1,0),(1,1) = 1 > 0`) with the affine triangle
  `(0, (1,0), (1,1))`, then move to `0` with (L1).  The boundary of the polygon chain runs
  counterclockwise (sign pattern `(-1)^(k+1)`, checked against the N08 table).
* `polygonChain_base_local`: baseHexagon = π ∘ G⁻¹ ∘ hexagonIntoPlane, G⁻¹ linear with det 1/3;
  excision/sheet argument as in N11 `productTorusTopClass_local` (unique preimage of `π 0` in the
  hexagon: `two_le_hexGauge_hexInt`).
* `polygonChain_baseClass`: `torus_local_injective` + `productTorusTopClass_local 0`.
* `baseSection_baseHexagon`: `baseIncl_eq`, `collapse_polar`.
* `baseSection_topClass_eq_polygonClass`, `baseClass_coordinates`: `polygonCycle`,
  `crossProductTriangle_point_right`, `fibreHomologyCoordinates`.

## Tooling (scratch, not committed)

`/home/goblin/.claude/jobs/06995e68/tmp/cf2/`: `parse.py` (ledger records → `Nxx.json`,
`Nxx.sig.lean`), `cmp.py NODE MODULE…` (elaborates the ledger block in namespace
`CF2InterfaceCheck` and compares every output's `#check` type with the real declaration),
`ax.sh MODULE NAMES…` (`#print axioms`), `lk.sh` (the seat wrapper with env and taskset).

## Blocked

none.
