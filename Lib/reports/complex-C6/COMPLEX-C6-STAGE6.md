# C6 Stage 6 receipt — the analytic center on the fixed carrier

Model: Claude Opus 5.5 (claude-opus-5-5). Effort: high (seat brief).

- Branch `seat/stage6-complex-C6`, start head `75971594d0c71d9e7ab147e9003997bebbdb5311`
  (verified with `git rev-parse HEAD` before editing).
- Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_ANALYTIC_CENTER_LEDGER.md`,
  `sha256sum` = `713d1d2653f99e91360f8b3d6d231334182a24e821cfab81953b5ecc7f37bef0` (equals the reviewed hash).
- Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-complex-C6/lake.sh` only.

## Actual supplier signatures

Method and verbatim output: `SUPPLIER-SIGNATURES.md` beside this file. 587 supplier names of the 22
records' `dependencies` fields checked at the head: 587 = 568 resolve + 17 C5-tail supplier waits + 2
tokens that are not declarations (`W4W1.NativeCircuit`, a module; `a176d42d…`, a commit hash). Every implemented boundary's exact
signature elaborates against them (the focused check of the boundary).

Missing at the head — all owned by the C5 tail (`seat/stage6-complex-C5-5`, no commits beyond
75971594 when checked), hence SUPPLIER WAITS under ruling (a):
`Center.Native.Complex.CuspFilling.NativeAttachment` (and its fields `.filling`, `.map`, `.projection`,
`.radius`), `Center.Native.Complex.CuspFilling.NativeFilledComparison` (and `.annulus`, `.attachment`,
`.comparison`), `Center.Native.Complex.CuspFilling.commonHeightCollarRadius`,
`Center.Native.Complex.CuspFilling.commonHeightRadius`,
`Center.Native.Complex.CuspFilling.commonHeightRadius_inv_limit`,
`Center.Native.Complex.CuspFilling.commonHeightScalar_exists`,
`Center.Native.Complex.CuspFilling.nativeEndOpen`,
`Center.Native.Complex.CuspFilling.native_attachment_exists`,
`Center.Native.Complex.CuspFilling.native_filled_comparison_exists`,
`Center.Native.Complex.CuspFilling.native_regluing`.

Finding at the head (not a C6 return): in `Center.lean` the six imports
`Center.Native.Complex.{CuspTopology,NaturalCusp,CuspIntegralPlane,CuspBase,ClosedCuspEnd,CuspObstruction}`
stand inside the module docstring (lines 214–219 at 75971594), so `import Center` does not contain
`compactBaseAtlas`, `naturalCapAtlas`, …; the modules themselves build. C6 modules import them
directly; this seat does not edit those lines. (Fixed by the review fixes, commit 21380c8c.)

## Boundaries

### C6-N01 — `Center/Native/Complex/FixedCarrierTopology.lean`

Outputs `Center.Native.Complex.FixedCarrier.E₃`, `Center.Native.Complex.FixedCarrier.native_topology_projection`;
signatures as recorded. Import `Center.Native.ClosedCenterData` only. The record's context line
`open ComplexGeometry` is omitted: that namespace does not exist in the recorded import closure (an
`open` of it is an error), and no recorded type uses it. Focused check
`lake.sh build Center.Native.Complex.FixedCarrierTopology Center.Proof.AxiomAudit`: exit 0;
`#print axioms` of both outputs within `[propext, Classical.choice, Quot.sound]`.

### C6-N02 — adopted (receipt only)

All 21 outputs landed by C1 at the head (`Lib/Analysis/Calculus/ContDiff/ComplexBasic.lean`,
`Lib/Geometry/Complex/Atlas.lean`, `Lib/Geometry/Complex/Real.lean`). The record's source snapshots of
`ComplexBasic.lean` and `Real.lean` equal the head files byte for byte; `Atlas.lean` differs only by a
later proof refactor (the helper `contMDiffAt_of_localDiffeo_comp` and one shortened proof body). The
declaration header of each of the 21 outputs (binders and type up to `:=`, whitespace-normalized)
is identical in snapshot and head. Already probed in `Lib/AxiomAudit.lean`, except
`ComplexManifold.contMDiff_real_of_holomorphic`, probed with C6-N04.

### C6-N03 — adopted (receipt only)

All 13 outputs landed by C1 in `Lib/Topology/Gluing/OpenEmbedding.lean`; the declaration header of each
is identical to the record's snapshot. The head file is longer than that snapshot: C1's later
comparison of two gluings (already at 75971594, not a C6 change) added `import Mathlib.Data.Real.Basic` and
the appended section "Maps between gluings" (+232 lines: `Glue.compatibleHomeomorph`,
`emptyGlueHomeomorph`, `reparamHomeomorph`, `capMap`, `compareAlong` and their lemmas), outside the 13
outputs and not touching them. `Glue.exists_rep`, `Glue.lift`, `Glue.lift_inl`, `Glue.lift_inr`,
`ComplexManifold.glue_inl_eq_inr_iff` were not yet probed; probes appended with C6-N04.

### C6-N04 — `Lib/Topology/Gluing/OpenEmbedding.lean` (append)

Output `Topology.restrict_openEmbedding_cover`, signature as recorded. Import added:
`Mathlib.Geometry.Manifold.ChartedSpace` (§1 production import clarification); the shared
`Manifold`/`ContDiff` opens are omitted as that clarification states. The binder `hi` is part of the
recorded signature but not needed by the proof (`set_option linter.unusedVariables false in`, scoped
to the declaration). Focused check `lake.sh build Lib.Topology.Gluing.OpenEmbedding`: exit 0;
`#print axioms`: `[propext, Classical.choice, Quot.sound]`.

### C6-N06 — `Lib/Geometry/Complex/Atlas.lean` (append)

Outputs `ComplexManifold.twoCoverCharts`, `twoOpenEmbeddingCoverAtlas`, `twoOpenEmbeddingCoverAtlas_atlas`,
`twoCover_mixed_transition`, `twoOpenEmbeddingCover_isManifold`, `twoOpenEmbeddingCover_unique`,
`holomorphic_iff_two_parameterizations`, `holomorphic_descend_two_parameterizations`; signatures and
section contexts as recorded (sections `TwoCover`, `Locality`; the fourth universe `z` is declared in
each section). The record names `Lib/Geometry/Complex/Gluing.lean` as a second destination for the
optional presentation; no recorded output lives there (the presentation reuses `glueDiffeomorph`
downstream), so that file is unchanged. Representation: `twoOpenEmbeddingCoverAtlas` is
`coverAtlas (twoCoverCharts …)` with the covering proof the private `twoCoverCharts_cover`
(`@[instance_reducible]`, as `openEmbeddingCoverAtlas`); the atlas equation is `rfl`. Private helpers:
`mixed_transition_contDiffOn`, `isLocalDiffeomorph_of_lift` (the local-diffeomorphism argument of
`openEmbeddingCover_isManifold` for one embedding of a cover atlas), `twoCover_transitions`,
`contMDiff_id_of_two_parameterizations`. As in the elaborated record, the theorem
`twoOpenEmbeddingCoverAtlas_atlas` carries the section instance `[NormedSpace ℂ E]` (unused-section-variable
linter warning, kept to match the recorded binders). Focused check `lake.sh build Lib.Geometry.Complex.Atlas`:
exit 0; `#print axioms` of all 8 outputs: `[propext, Classical.choice, Quot.sound]`.

### C6-N12 — `Lib/Topology/MappingTorus/Basic.lean` (append, modern module)

Outputs `MappingTorus.homeomorphOfPositiveGenerator`, `MappingTorus.homeomorphOfPositiveGenerator_spec`;
signatures as recorded, inside the file's `@[expose] public section`. Private helpers
`symm_zpow_neg`, `positiveGenerator_rel`, `positiveGenerator_fwd`, `positiveGenerator_bwd` (used only in
proof fields). Focused check `lake.sh build Lib.Topology.MappingTorus.Basic`: exit 0; `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for both.

### C6-N13 — `Lib/Topology/MappingTorus/CovariantTranslation.lean` (new, modern module)

Outputs `MappingTorus.covariantAffineHomeomorph`, `MappingTorus.covariantTranslation`,
`MappingTorus.covariantTranslation_spec`; signatures and section variables as recorded; header
`module` / `public import Lib.Topology.MappingTorus.Basic` / `@[expose] public section`. The
deck-invariance of the translation is a `have` inside the body of `covariantTranslation` (a private
lemma would serve equally; an exposed body may name a private lemma). The record lists the N12 outputs as allowed inputs; the
construction does not need them (it descends directly through `mk × id`, using
`IsOpenQuotientMap.prodMap` and `IsOpenQuotientMap.continuous_comp_iff` as recorded). As in the
elaborated record, `covariantTranslation_spec` carries the unused section instance
`[IsTopologicalAddGroup V]` (linter warning). Registered in `Lib.lean`. Focused check
`lake.sh build Lib.Topology.MappingTorus.CovariantTranslation`: exit 0; `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for all three.

### C6-N14 — `Lib/Geometry/Complex/Cusp/FrameResidual.lean` (new, modern module)

Outputs `ComplexManifold.squareZero_negativePolynomial`, `ComplexManifold.covariantFrameResidual`;
signatures as recorded. The record's import field is empty; the file has `public import Mathlib`,
as the ledger's C6ModernFree provider does. Continuity of the inverse frames is
`contDiffAt_map_inverse` (Mathlib) at each `P(s, z)`. Registered in `Lib.lean`. Focused check
`lake.sh build Lib.Geometry.Complex.Cusp.FrameResidual`: exit 0; `#print axioms`:
`[propext, Classical.choice, Quot.sound]` for both.

### C6-N20 — `Lib/Geometry/Complex/RadialObstruction.lean` (new, modern module)

Outputs `ComplexManifold.flatRadial`, `flatRadial_hasFDerivAt`, `flatRadialDisc`, `flatRadialDisc_spec`,
`no_localDiffeomorph_of_rank`; signatures and the `Rank` section as recorded; header `module` /
`public import Mathlib` (record import field empty, as N14) / `@[expose] public section`. Private:
`norm_flatRadial` (`‖flatRadial c t‖ = exp (-c/‖t‖)` for `t ≠ 0`; private since the review fixes —
an exposed body may name a private lemma), `contDiffOn_flatRadial`, `contDiffOn_flatRadial_inv`. Flatness at `0` from
`e^{x} ≥ x²/2`; the rank theorem from `mfderiv_comp`, `Filter.EventuallyEq.mfderiv_eq` and the
differential of a local diffeomorphism as a linear equivalence. As in the elaborated record, the rank
theorem carries the unused section instances of the `Rank` variable block (linter warning). Registered
in `Lib.lean`. Focused check `lake.sh build Lib.Geometry.Complex.RadialObstruction`: exit 0;
`#print axioms` of all 5 outputs: `[propext, Classical.choice, Quot.sound]`.

### C6-N07 — `Lib/Geometry/Complex/LogarithmicBound.lean` (new, modern) + `Center/Native/Complex/MarkedPeriods.lean` (new, legacy)

Outputs `ComplexManifold.uniform_logarithmic_bound` and the 19 FixedCarrier outputs (`MarkedPeriod` with
constructor and 10 fields, `constructedMarkedPeriod`, `constructedMarkedPeriod_input`, `marked_common_radius`,
`marked_frame_nondegenerate`, `marked_frame_covariance`, `constructedMarkedPeriod_frame`, `selectedParameter`,
`selectedParameter_admissible`); signatures as recorded. Representation: `constructedMarkedPeriod c hc` has
input `constructedPeriodInput c hc`, radius `(nativeCuspPeriodData c hc).radius`, correction
`nativeCuspCorrection c`, frame `nativeLogPeriodMap c` (both identification theorems are `⟨rfl, rfl⟩`);
its kernel field is the third clause of the C4 `nativeCusp_four_clauses`. `marked_common_radius` applies
the FREE bound to `q ↦ realMatrixOperator (Im C(q))` with `K = 4π`, `ε = 1/4` (both estimates from one
radius, since `|2πa| ≤ 4π` on `[-2, 2]`). Nondegeneracy from C4's `CuspPeriodData.nondegenerate` and
the C3 `normalized_inverse`/`normalized_inverse_left`; covariance from `nativeLogPeriod_shift`.
Imports beyond the record's field (supplier modules): `Center.Native.Complex.CuspInput`,
`Lib.Geometry.Complex.PeriodChart`. Private helper `realMatrixOperator_smul`. Registered in `Lib.lean`
and `Center.lean`, probed in both audits. Focused check `lake.sh build Center.Native.Complex.MarkedPeriods
Center.Proof.AxiomAudit` (and `Lib.Geometry.Complex.LogarithmicBound`): exit 0; `#print axioms` of all
20 outputs within `[propext, Classical.choice, Quot.sound]`.

### C6-N08 — `Center/Native/Complex/PeriodicFan.lean` (new, legacy)

Outputs `signedNativePeriodicFan`, `signedNativePeriodicFan_spec`; signatures as recorded (the record's
repeated `abbrev E₃` is the N01 declaration, imported). Representation: fan `nativeSmoothFan`, height
`nativeFanHeightOne`, block `-B₀`, shears `nativeFanShears.permutation ∘ invMonoidHom` (the shears of
`-B₀` with label `m` are those of `B₀` with label `-m`). The four triangulation facts are proved here:
height-one slices cover `ℝ²` (floor coordinates, up/down triangle), are locally finite (a slice meeting the
unit ball about `x` belongs to a triangle with corner within distance 2 of `x`), every cone is a face of the
full triangle cone (face relation from the fan's `intersections` and `injective` fields; dimension three from
three independent rays, determinant `±1`), and finitely many cones modulo translation (the 16 faces at the
origin; shear image of a face cone computed on rays). Hausdorff/second countable from
`toricFan_hausdorff_secondCountable`; surjectivity of `-B₀` from `nativeFan_translation_full`. The C4
helper lemmas on native ray cones are private to `Fan.lean`/`NaturalCusp.lean` and could not be reused;
the arguments here are self-contained. Imports beyond the record's field: `Center.Native.Complex.Fan`,
`Lib.Geometry.Complex.Cusp.PeriodicFan`. All helpers private. Focused check `lake.sh build
Center.Native.Complex.PeriodicFan Center.Proof.AxiomAudit`: exit 0; `#print axioms` of both outputs:
`[propext, Classical.choice, Quot.sound]`.

### C6-N09 — `Center/Native/Complex/MarkedOpenCenter.lean` (new, legacy)

Outputs `markedOpenAtlas` (literally `constructedOpenAtlas c hc`), `markedOpenAtlas_eq` (`rfl`),
`markedOpen_projection` (C3 `open_projection_holomorphic` at `constructedPeriodInput c hc`). The record's
C4 finite-point suppliers are not needed for these three statements. Import added:
`Center.Native.Complex.PeriodOpenCenter`. Focused check `lake.sh build Center.Native.Complex.MarkedOpenCenter
Center.Proof.AxiomAudit`: exit 0; `#print axioms` of all three: `[propext, Classical.choice, Quot.sound]`.

### C6-N05 — `Center/Native/Complex/RestrictedCover.lean` (new, legacy)

Outputs `smallCap`, `smallOverlap`, `smallEnd`, `smallCollar`, `smallInclusion`, `smallCover`; signatures
and representations as recorded (the open-set proofs are `isOpen_lt`, the small-collar membership is
N01's height equation). The cover is `Topology.restrict_openEmbedding_cover` (N04) applied with
`U = smallCap δ`; mixed equality, punctured image and projection come from N01. The hypothesis
`hδone` is part of the recorded signature but not needed (scoped `linter.unusedVariables` off).
Focused check `lake.sh build Center.Native.Complex.RestrictedCover Center.Proof.AxiomAudit`: exit 0;
`#print axioms` of all 6: `[propext, Classical.choice, Quot.sound]`.

### C6-N10 — `Center/Native/Complex/MarkedCompactBase.lean` (new, legacy)

Outputs `markedCompactBaseAtlas` (literally `CuspFilling.compactBaseAtlas`), `marked_compact_inclusion`
(second clause of C5 `compactBase_compatibility`), `markedCompactBase_unique`; signatures as recorded.
Proof of uniqueness: the given cusp chart and the compact base's cusp chart agree near the cusp (a point
of small chart value other than the cusp is `baseMk z` deep in the cusp, via `nativeCuspHomeomorph`);
hence the sphere coordinate `compactBaseSphere` is holomorphic for `c` — at the cusp through the two
charts, elsewhere through the coarse base, the local inverse of the inclusion being holomorphic by the C3
`liftGerm_curve_inverse` (an injective holomorphic map of curves has holomorphic inverse) — its inverse is
holomorphic by the same theorem, and `transport_unique` (N02) identifies `c` with the transported
structure, which is the compact base atlas. The recorded hypothesis `hqi` is then not needed (scoped
`linter.unusedVariables` off). The record's dependency `ComplexManifold.coverAtlas_unique` is not used;
`transport_unique` (an N02 output) replaces it. Private helper `cusp_charts_agree`. Imports added:
`Center.Native.Complex.CuspBase`, `Lib.Geometry.Complex.Surface.BranchedCover`. Focused check
`lake.sh build Center.Native.Complex.MarkedCompactBase Center.Proof.AxiomAudit`: exit 0; `#print axioms`
of all three: `[propext, Classical.choice, Quot.sound]`.

## Returns and supplier waits

No Stage-5 or Stage-1–3 return. Supplier waits under ruling (a), all on the C5 tail
(`seat/stage6-complex-C5-5`; when last checked it had two commits beyond 75971594, neither supplying
these names), names in `Center.Native.Complex.CuspFilling`:

- C6-N11: `NativeFilledComparison`, `NativeFilledComparison.attachment`, `NativeAttachment`,
  `native_filled_comparison_exists`, `native_attachment_exists`.
- C6-N15: `NativeFilledComparison` (`.annulus`, `.attachment`, `.comparison`), `NativeAttachment`
  (`.filling`, `.map`, `.radius`), `commonHeightCollarRadius`, `nativeEndOpen`,
  `native_filled_comparison_exists`; and C6-N11.
- C6-N16: the N15 names and `NativeAttachment.projection`, `commonHeightRadius`,
  `commonHeightRadius_inv_limit`, `commonHeightScalar_exists`, `native_regluing`; and N11, N15.
- C6-N17: `NativeFilledComparison`; and N11, N16.
- C6-N18, C6-N19, C6-N22: through N16/N17 (no direct missing supplier).
- C6-N21 (one boundary, including its two FREE factors): `NativeFilledComparison`, `.attachment`,
  `NativeAttachment.filling`, `.radius`, `nativeEndOpen`; and N11, N15–N18.

## Final check (head after the N10 commit)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: exit 0,
  `Build completed successfully (10186 jobs)`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: exit 0, `Build completed successfully (9761 jobs)`.
- Audits: `#print axioms` lines `Lib/AxiomAudit.lean` 7477, `Center/Proof/AxiomAudit.lean` 2247; every
  reported list is a subset of `[propext, Classical.choice, Quot.sound]` (none outside).
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center, `Center` → Hopf): 0, 0, 0.
- `git diff --check 75971594 HEAD`: clean. No `sorry`/`axiom`/`opaque`/`native_decide` in changed files.
- Closure (`scripts/closure_count.lean`) of `Center.Native.mathoverflow_1973_of_native`: **103200
  constants, 0 `Shared.Proof.LCP`, 0 `Hopf`** — unchanged (no C6 module is in its closure; the appended Lib
  declarations are not used by it). N19 is not implemented, so there is no closure of the native
  realization yet.

## For the ledger

- No unrecorded public helper: N20's `norm_flatRadial` is private (an exposed body may name a private
  lemma; the earlier claim to the contrary was wrong). N13's deck-invariance proof is a `have` inside
  the body of `covariantTranslation`.
- Unused recorded binders, kept for the signatures: N04 `hi`, N05 `hδone`, N10 `hqi` (redundant: an
  injective holomorphic map of curves has holomorphic inverse, C3 `liftGerm_curve_inverse`).
- Context lines that do not elaborate in the recorded import closure: N01 `open ComplexGeometry` (omitted).
  Record import fields list only C6 modules; the supplier modules actually imported are named per
  boundary above. N14/N20 import `Mathlib` (record field empty).
- Dependencies named but not needed: N09 C4 finite-point suppliers; N10 `coverAtlas_unique`
  (`transport_unique` used); N13 N12 outputs.
- Head defect outside C6: `Center.lean` had six C5 imports inside its module docstring (see top);
  fixed in 21380c8c.
- Lib candidate (FREE-first): N08's private `dimension_eq_three` (a smooth cone of ℝ³ containing three
  linearly independent vectors has dimension three) is generic `SmoothCone` mathematics; it could move to
  `Lib/Geometry/Complex/Toric/CountableFan.lean` as `SmoothCone.dimension_eq_of_linearIndependent` (for
  `SmoothCone n`). Not moved here.
- Simplifications proposed by the review (§6, ranked; no decision taken, nothing applied):
  1. drop the N09/N10 renaming layer — `markedOpenAtlas`, `markedOpenAtlas_eq`, `markedOpen_projection`,
     `markedCompactBaseAtlas`, `marked_compact_inclusion` are `rfl`-aliases of C3/C4/C5 names (−50 lines,
     −5 names; consumers re-quote the C3/C4/C5 names);
  2. drop the `MarkedPeriod` structure of N07 — 13 of its 20 names are `rfl`-aliases of C3 objects
     (−45 lines; six downstream records re-quoted);
  3. drop the three redundant binders N04 `hi`, N05 `hδone`, N10 `hqi` (strict strengthenings);
  4. FREE-first antidiagonal periodic fan for N08 in `Lib` (net size ≈ 0; touches frozen C4).
- Two-cover local-diffeomorphism lemma (N06, private `isLocalDiffeomorph_of_lift`): it repeats the
  argument inside C1's `openEmbeddingCover_isManifold`, which is not reusable as stated (other chart
  family and index type); hoisting it public and re-proving C1's theorem from it is a ledger decision.

## For the owner

The native complex structure on the fixed carrier is assembled up to the C5 tail: the carrier
topology, the restricted cover, the two-cover atlas theorem, the constructed marked periods with one
common radius, the native periodic fan, the constructed open center and the unique complex compactified
base are proved, all without the old analytic construction. The remaining eight boundaries (attachment,
signed annulus, restricted comparison, analytic-center data, atlas, the native `AnalyticRealization`,
obstructions, sphere application) wait only for the C5 filled-comparison package.

## Review fixes 2026-10-29 (partial packet)

Review `/home/goblin/s6-notes/review/stage6-complex-C6-FABLE-REVIEW.md` (MERGEABLE WITH FIXES). Fix seat:
Claude Opus 5.5, effort high (low reasoning budget per call). No public statement of a recorded output
changed.

- F1 done (21380c8c): the six C5 imports moved from the `Center.lean` docstring into the import block.
  `lake.sh build Center` exit 0 (9759 jobs); scratch `import Center` resolves
  `CuspFilling.naturalCapAtlas`, `native_topological_inputs`, `nativeConeIndex`,
  `nilpotent_integral_and_scalar_kernels`, `compactBaseAtlas`, `compact_closed_native_end`,
  `naturalPuncturedCap`; no cycle.
- F2 done (1cf5fb43): `ComplexManifold.norm_flatRadial` private; N13/N20/"For the ledger" corrected.
- F3 done (a845214b): census 587 = 568 + 17 + 2 (also in `SUPPLIER-SIGNATURES.md`); "(and the helper)"
  removed; the +232-line "Maps between gluings" section of the N03 file disclosed.
- F4 skipped (52b550db, reason in `PROGRESS.md`): C1's `openEmbeddingCover_isManifold` is stated for the
  `Sigma`-indexed `openEmbeddingCoverAtlas` of one universe-homogeneous family, N06 for the `P ⊕ Q`-indexed
  `coverAtlas (twoCoverCharts …)`; not a pure reuse. Ledger item.
- F5 and §6 recorded under "For the ledger" (22047514); nothing applied.

Final checks after the fixes: `lake.sh build Lib Shared Center Unused Lib.AxiomAudit
Center.Proof.AxiomAudit W4W1` exit 0 (10186 jobs); chain `Solution S6Shortcuts S6 Challenge` exit 0
(9761 jobs); 9865 `depends on axioms` lines, every one within `[propext, Classical.choice, Quot.sound]`;
census `ratchet PASS: 38 <= baseline 1648`; isolation 0/0/0; `git diff --check 75971594 HEAD` clean;
closure of `Center.Native.mathoverflow_1973_of_native`: 103200 constants, 0 `Hopf`, 0 `Shared.Proof.LCP`
(unchanged).

Model: Claude Opus 5.5; effort high.
