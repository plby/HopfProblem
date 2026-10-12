# Item 19 — the quadrilateral is a fundamental domain; the compact core: P3c proved (round 7)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `d2f4e912`.

## What was built

`Center/Native/Covering.lean` (new, fully proved): the closed quadrilateral `closedTile` (inside both
large closed discs, outside both small open discs; interior `pingRegion`), closed in `ℍ`.
`dist_lt_dist_iff`: `dist z p < dist z q ↔ |z-p|² im q < |z-q|² im p` (from Mathlib's `cosh_dist`).
The base point `2i` and its four neighbours `a₂·2i = (-3+4i)/5`, `a₂⁻¹·2i = (3+4i)/5`,
`a₁·2i = ((75+43√2) + (104+64√2)i)/41`, `a₁⁻¹·2i` (its mirror image), with the four bisector
inequalities: inside the small circle at `1`, `a₂⁻¹·2i` is closer than `2i` (and the three
analogues) — the four sides of the quadrilateral are exactly the perpendicular bisectors
(`dist_lt_of_small_one`, `dist_lt_of_small_neg_one`, `dist_lt_of_large_neg`, `dist_lt_of_large_pos`;
the last two are polynomial identities modulo `√2² = 2`, verified by `nlinarith`).
`exists_min_dist_orbit`: by proper discontinuity an orbit point of `2i` at minimal distance from a
given `z` exists.  **`exists_baseAction_mem_closedTile`**: every point of `ℍ` is moved into the
quadrilateral by some element of `Γ` — the Dirichlet argument: `z' = g₀⁻¹ z` minimises the distance
to the orbit; outside the quadrilateral a generator would bring `2i` strictly closer.  Together with
`disjoint_smul_pingRegion` (`BaseDiscrete.lean`), the quadrilateral is a fundamental domain, without
Poincaré's polygon theorem.

`Center/Native/CompactCore.lean` (new, fully proved): `coe_cuspCoord : w = -1/(z - c₁)`,
`im_cuspCoord`, `im_cuspCoord_a₂_cube` (the horoball at `-c₁`: `a₂⁻¹` carries it to the horoball at
`c₁` of the same size, `im w = im z / |z + c₁|²`).  `mem_horoball_of_im_lt`: for `R ≥ 1/2`, a point of
the quadrilateral with `im z < 1/(6R)` lies in `B_{2R}` or is carried into it by `a₂⁻¹` (near the cusp
`c₁` the quadrilateral has `|x - c₁| ≤ y²`).  `coreTile ε = {z ∈ closedTile | ε ≤ im z}` is compact
(closed and bounded in the proper space `ℍ`).  `exists_deck_lift`: every element of `Γ` is the base
element of a deck transformation.  **`isCompact_core`** (P3c): for `R ≥ 1/2` the complement in `X°`
of the image of `B_{2R}` is closed and contained in the image of `coreTile (1/(6R)) × [0,1]⁴`.

`CuspData` loses the field `isCompact_core`; `CuspData.toCuspCapData` derives it.  P3 = P3b.

## Old and new forms

Old: `CuspData.isCompact_core` assumed (P3c, "compactness of the truncated fundamental domain, the
covering half of Poincaré's theorem, weeks").  New: proved for every `R ≥ 1/2`; the covering half of
the fundamental domain is the Dirichlet argument, one afternoon rather than the local-finiteness
plan (A)–(C) recorded in `PROGRESS.md` at `d2f4e912`.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9603 jobs)`;
205 probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `99273 constants, 0 from modules with prefix Hopf`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
