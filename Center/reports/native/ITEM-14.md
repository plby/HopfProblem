# Item 14 — the gluing lemma: the topology of `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` (P3′ discharged)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `58f43756`.

## A flaw in the previous placeholder, found while proving P3′

The old `CuspCapData` asked for a **compact** cap `N₀` with an open collar `MT(g₀) × (0,1) → N₀`,
and P3′ asked the glued space `X° ∪ N₀` to be Hausdorff.  These are jointly unsatisfiable: a
sequence `cuspEnd (m, t_n)` with `t_n → 1` converges in `X°` to a point on the boundary horocycle
(outside the cusp end), while the same points `collar (s_ℓ m, t_n)` accumulate in the compact cap at
a point outside the collar; the two limits are distinct in the gluing, so it is not Hausdorff.  (In
the paper the cap is attached along its boundary, i.e. the collar is a neighbourhood of `∂N₀` in
`N₀`; the gluing along an **open** overlap needs the open cap `N₀ ∖ ∂N₀`.)  Had the register been left
as it was, `Placeholders` would have had no inhabitant, with P3a true.  Corrected form below.

## What was built

`Center/Native/OpenGluing.lean` (new, generic, fully proved — a candidate for `Lib/`): for two open
embeddings `e : A → X`, `f : A → Y`, the glued space `Glue e f = (X ⊕ Y)/(inl (e q) ~ inr (f q))`:

* `Glue.mk_eq_mk_iff`: the generated equivalence relation is `a = b ∨ (a ~ b) ∨ (b ~ a)`
  (`Glue.eqv_equivalence`, by injectivity of `e`, `f`);
* `Glue.preimage_mk_image_inl/inr` (the saturations), `Glue.isOpenMap_mk`, `isOpenMap_inl/inr`,
  `isOpenEmbedding_inl/inr`;
* `Glue.t2Space`: Hausdorff when `X`, `Y` are and `Glue.Separated e f` holds (a point of `X` outside
  the overlap and a point of `Y` outside the overlap have neighbourhoods whose traces on the overlap
  are disjoint; this condition is also necessary);
* `Glue.secondCountableTopology` (open quotient of `X ⊕ Y`), `Glue.compactSpace` (from compact
  complements `(e '' S)ᶜ`, `(f '' T)ᶜ` with `S ∩ T = ∅`), `Glue.compl_range_inl`,
  `Glue.isCompact_compl_range_inl`.

`Center/Native/CuspShear.lean`: `cuspShearHomeo ℓ : MT(g₀) ≃ₜ MT(g₀)` (inverse the shear by `-ℓ`).
`Center/Native/CuspEnd.lean`: `cuspEnd_image_inner_le` (the closed inner half `t ≤ 1/2` is the
image of the closed horoball `{im w ≥ 2R}`).

`Center/Native/ClosedCenterGluing.lean` (rewritten): `CuspCapData` now has the **open** cap and the two
closedness conditions (`isClosed_inner`: the inner half `t ≤ 1/2` of the cusp end is closed in `X°`;
`isClosed_outer`: the outer half `t ≥ 1/2` of the collar is closed in the cap) and the two compact
pieces (`isCompact_core`, `isCompact_innerCap`).  `Glued ℓ := Glue cuspEnd (collar ∘ s_ℓ)`.  **Proved**:
`Glued.compactSpace`, `separated` (from the two closed halves; no injectivity needed),
`t2Space (H : OpenCenterHypotheses)` (so from P2′), `Glued.secondCountableTopology`
(`OpenCenter` is second countable as an open quotient of `ℍ × ℝ⁴`), `inclusion_isOpenEmbedding`,
`isCompact_compl_range_inclusion`.  `GluingHypotheses` (P3′) is gone;
`toClosedCenter (H : OpenCenterHypotheses) (S : SmoothZero)`.  `CuspData` (P3) gains `isClosed_inner`
(P3a′: the image of the closed horoball `{im w ≥ 2R}` is closed in `X°`) and the cap fields above.
`Placeholders` loses `gluing`; `Placeholders.closed` uses `P.openCenter`.

## Old and new forms

Old: P3′ = `GluingHypotheses` (Hausdorff, second countable, open embedding, compact complement
assumed), with a compact cap.  New: all four proved from `CuspCapData`; the cap is open with a closed
outer collar and compact inner cap; the cusp end has a closed inner half.  In horoball terms the new
hypothesis P3a′ (`IsClosed (openCenterMk '' {im w ≥ 2R})`) says the saturation `⋃_{γ∈Γ} γ B̄_{2R}`
is closed in `ℍ` — it follows from P3a and P2′: distinct cosets give disjoint horoballs `γ B_R`, a
point of `γ B̄_{2R}` is at hyperbolic distance `≥ log 2` from the complement of `γ B_R`, so a
convergent sequence from infinitely many distinct horoballs is impossible, and finitely many cosets
reduce to the closed horoball itself (Mathlib has the hyperbolic metric and
`im_le_im_mul_exp_dist`; this derivation is not yet formalised).

## Build incident (recorded for the operator)

During this item a `lake build` was run once with an incomplete git environment
(`GIT_CONFIG_COUNT=1` without key/value); git failed inside Lake's dependency check, Lake discarded
and re-cloned the shared `.lake/packages/mathlib` checkout (03:40) and started compiling Mathlib
from source.  The build was stopped (own process group), the canonical oleans were restored with
`lake exe cache get!` (toolchain `bin` on `PATH`, the pinned revision `db584cd6`), and the project
rebuilt: 24 modules recompiled, the rest replayed.  No repository content was touched.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9596 jobs)`;
171 probes, all `[propext, Classical.choice, Quot.sound]` or fewer, no `sorryAx`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
Isolation greps (`import Shared|Hopf|Center|W4W1` in `Lib/*.lean`, `import Hopf|Center` in `Shared`,
`import Hopf` in `Center`): empty.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `88852 constants, 0 from modules with prefix Hopf`.
