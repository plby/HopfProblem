# Item 20 — `ℍ/Γ ∪ {cusp} ≃ S²`: the compactified base is the two-sphere (round 8)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `4973bfc8`.

## What was built

`Center/Native/TileBoundary.lean` (new, fully proved) — the third part of "the quadrilateral is a
fundamental domain": **the boundary identifications**.  `reflect : z ↦ -z̄` (the reflection `σ` in
the imaginary axis).  Each side pairing coincides with `σ` on its side: `a₂ z = σ z` on
`|z - 1| = √2` (`(z+1)/(1-z) = -z̄ ⟺ |z-1|² = 2`), `a₂⁻¹ z = σ z` on `|z + 1| = √2`, `a₁ z = σ z` on
`|z - c₁| = 2c₁`, `a₁⁻¹ z = σ z` on `|z + c₁| = 2c₁` (`ell₂_smul_eq_reflect`, …; the closed forms
`ell₁ z = c₁(z + 3c₁)/(c₁ - z)`, `ell₁² z = c₁(z - 3c₁)/(z + c₁)`).  Circle equivalences: how each
generator moves the four circles (`two_le_normSq_ell₂_add_one_iff`: `|a₂ z + 1| ≥ √2 ⟺ |z - 1| ≤ √2`,
and nine more; `a₁` carries the left half-plane onto the large disc at `c₁`,
`a₁⁻¹` the right half-plane onto the large disc at `-c₁`).  Tangencies: a small and a large circle
are never tight together on `ℍ` (`strict_small_of_tight_large_neg`, …), the two small circles meet
only at `i`, the two large ones only on the axis.  `closedTile_subset_closure_pingRegion`: the
quadrilateral is the closure of its interior (near a tight small circle shift up, near a tight
large circle shift down).  Local coverings: along an open side the tile and one adjacent translate
cover a neighbourhood (`eventually_cover_side_one`, …), around `i` the four translates `a₂^k · tile`,
around `t₁ i` the three translates `a₁^k · tile` (`eventually_cover_vertex_four`, `_three`; the case
analysis uses `|z + c₁|² - |z - c₁|² = 4c₁ re z`).  `inv_mem_of_smul_mem_closedTile`: if translates
`s · tile` with property `P s` cover a neighbourhood of `z ∈ tile` and `g z ∈ tile`, then `P g⁻¹`
(an open set meeting the closure of a tile meets its interior, and interiors of distinct translates
are disjoint).  **`smul_eq_reflect_of_mem_closedTile`**: `z, g z ∈ tile ⟹ g = 1 ∨ (z ∉ interior ∧ g z = σ z)`.

`Center/Native/BasePlane.lean` (new, fully proved) — the explicit chart of the half-quadrilateral
`Q₊ = tile ∩ {re ≥ 0}` onto the closed upper half-plane: in the horocyclic coordinate
`w = -1/(z - c₁)` the sides through `c₁` are the lines `re w = stripLeft = 1/(4c₁)`,
`re w = stripRight = √2/4` and the axis is the arc `im w = arc (re w) = √(re w / c₁ - re w²)`
(`two_le_normSq_sub_one_iff_re_cuspCoord_le`, `re_nonneg_iff_arc_le`, `re_eq_zero_iff_arc_eq`);
straightening `strip w = (re w, im w - arc (re w))` and rescaling `stripAngle = π/(stripRight - stripLeft) · (strip - stripLeft)`
carry `Q₊` onto the closed half-strip `[0, π] × [0, ∞)` (`mem_halfTile_iff_stripAngle`,
`exists_stripAngle_eq`), and `chart = -cos ∘ stripAngle` maps the half-strip bijectively onto the
closed upper half-plane (`neg_cos_injOn_halfStrip` from `cos_eq_cos_iff`; `exists_halfStrip_neg_cos_eq`
from `cos_surjective`, reducing modulo `2π`, by parity and by conjugation), with the three sides going
to the real line (`chart_im_eq_zero_iff`) and `‖chart z‖ ≥ sinh (im ξ) ≥ im ξ`.  Deep in the cusp the
height `im ξ` is large (`stripAngle_im_large`, from the horoball inequality `horoball_key` of
`CompactCore.lean`).  `plane z = chart z` for `re z ≥ 0`, `conj (chart (σ z))` for `re z ≤ 0`:
continuous on `ℍ` (`continuous_plane`; on the axis the chart is real), onto `ℂ` from the quadrilateral
(`exists_plane_eq`), injective on the quadrilateral modulo `σ` on the boundary
(`eq_or_reflect_of_plane_eq`), `plane (σ z) = plane z` at boundary points (`plane_reflect`), and
`‖plane z‖ > M` for `im z < ε(M)` (`norm_plane_large`).

`Center/Native/BaseSphere.lean` (new, fully proved): `orbitPlane z = plane (g z)` for a chosen `g`
moving `z` into the quadrilateral; well defined and `Γ`-invariant by the boundary identifications
(`orbitPlane_smul`); continuous — near a point of the quadrilateral finitely many translates cover a
neighbourhood (`exists_finset_eventually_cover`) and on each `orbitPlane = plane ∘ s⁻¹`
(`continuousAt_orbitPlane_of_cover`).  It descends to `orbitPlaneQuot : ℍ/Γ → ℂ`, continuous,
injective (two representatives with the same plane coordinate are equal or mirror images on the
boundary, hence in the same orbit), surjective, and proper (the preimage of a bounded set lies in the
image of the compact core `coreTile ε`).  Hence **`baseOrbifoldHomeomorphPlane : ℍ/Γ ≃ₜ ℂ`**,
**`compactBaseHomeomorphOnePoint : CompactBase ≃ₜ OnePoint ℂ`** (the cusp point to `∞`) and
**`compactBaseHomeomorphSphere : CompactBase ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`**
(Mathlib's `onePointEquivSphereOfFinrankEq`).

## Old and new forms

Old: the identification `ℍ/Γ ∪ {cusp} ≃ S²` was part of the mathematical content of P9 (register,
"the fundamental domain: `ℍ/Γ` is a plane").  New: proved.  The planned route (T1)–(T3) of
`PROGRESS.md@4973bfc8` was followed, with two shortcuts: the quotient map `Q̂ → OnePoint (ℍ/Γ)` of
(T2) is not needed — the plane map is defined on all of `ℍ`, its `Γ`-invariant version is continuous
by the same local tilings that give the boundary identifications, and properness replaces the
compactification argument; and (T3) uses no disc model — the half-quadrilateral goes to the closed
half-plane by `-cos` of a straightened horocyclic coordinate, and the sphere is `OnePoint ℂ`.  Two
days rather than the estimated week.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9606 jobs)`;
223 probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `99274 constants, 0 from modules with prefix Hopf`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
