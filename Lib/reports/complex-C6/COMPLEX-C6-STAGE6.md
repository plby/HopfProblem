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
Retired 2026-11-02: the block is now `Unused/Topology/MappingTorus/PositiveGenerator.lean` (section
"Dead-annulus archive packet — 2026-11-02" below).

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
Retired 2026-11-02: the file is now `Unused/Topology/MappingTorus/CovariantTranslation.lean` (section
"Dead-annulus archive packet — 2026-11-02" below).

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

## Resumed 2026-10-29 (second seat: N11, N15–N19, N21, N22)

Model: Claude Opus 5.5 (claude-opus-5-5). Effort: high (seat brief).

- Branch `seat/stage6-complex-C6-2`, start head `ebaca7bc` (center/native with the C6 partial packet
  and the C5 tail landed), verified with `git rev-parse HEAD` before editing.
- Frozen ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_ANALYTIC_CENTER_LEDGER.md`, `sha256sum` =
  `6695e763042372ff07948f2ca148fbcd5f3f3693d5fc79c811f7e7179d04b0d0` (equals the hash of the brief);
  textbook `482464df…` (verified).
- Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-complex-C6-2/lake.sh` only.

### Supplier census at `ebaca7bc`

Same method as `SUPPLIER-SIGNATURES.md` (names re-extracted from the current ledger's `dependencies`
fields: identical name sets per record). 587 names: 585 resolve, 2 are not declarations. The 568
types recorded at 75971594 are unchanged byte for byte; the 17 former C5-tail waits resolve with the
types appended verbatim to `SUPPLIER-SIGNATURES.md` (section "Re-run at ebaca7bc"). They match the
ledger's quoted C5 contexts (`NativeAttachment`, `NativeFilledComparison`, `nativeEndOpen`,
`commonHeightRadius`, `commonHeightCollarRadius`, `commonHeightRadius_inv_limit`,
`commonHeightScalar_exists`, `native_regluing`, `native_attachment_exists`,
`native_filled_comparison_exists`). No supplier wait remains.

### Boundaries (one commit each; `git log --oneline ebaca7bc..HEAD`)

- C6-N11 `a81c39dd` — `Center/Native/Complex/MarkedAttachment.lean` (new, legacy): `initialComparison`,
  `initialAttachment`, `initialAttachment_eq`, literally as recorded.
- C6-N15 `8fed1e78` (simplified in `0de03f08`) — `Center/Native/Complex/SignedAnnulus.lean` (new, legacy): the 12 recorded outputs.
  `nativeConventionBridge` is N12's `homeomorphOfPositiveGenerator` with the recorded quotient map; the
  deck relation (`(x, s) ~ (g₀ⁿ x, s + n)`) from the powers of `glueHomeo`. `directAnnularIsotopy` is
  N13's `covariantTranslation` for `π = toTorus`, `A = nativePeripheralLinear` (= `M₀` on `ℝ⁴`),
  `L = intAct M₀` and the section `-E = δ`, conjugated by `nativeConventionBridge` to the boundary
  annulus (N13's affine map `L + π c₀` is definitionally `nativeAffineHomeomorph`).
  `signedResidual_covariance` is C5's `nativeBoundaryDelta_defect`; at `u = 1` the
  translation is C5's `nativeBoundaryComparison_identity`. `initialDiscrepancy` is the discrepancy
  `Ξ_r`: the end coordinates of `map⁻¹ (comparison (initialCollar (x, r)))`, with inverse the collar
  coordinates of `comparison⁻¹ (map (initialEnd (x, r)))`; radius and circle coordinate are kept
  because both heights are `F(r) e^{2πiθ}`. Its annulus identity is C5's `native_zero_framing`. This
  is the construction of the private `psi` of C5's `CompletedCuspComparison.lean`, restated in the
  ledger's names (the C5 lemmas are private there; the helpers here are private). Imports beyond the
  record: `Center.Native.Complex.CuspFraming` (`native_zero_framing`), `Lib.Topology.Gluing.EndIsotopy`
  (`IsotopyOver`). Since the N21 commit `cuspEnd_boundaryMk` is public (consumer N21).
- C6-N16 `c6985627` — `Center/Native/Complex/RestrictedComparison.lean` (new, legacy): the structure
  (24 names), `RestrictedComparisonSpec`, `restrictedComparison_exists`. The exterior correction:
  `extend_end_isotopy` on `initialEnd` with the closed truncations of `compact_closed_native_end`
  gives `Kx = Ξ_r` for `r ≤ b''`; C5's `commonHeightScalar_exists (m₀/2) m₀` (`m₀ = min b'' 1/2`) and
  `native_regluing` give `Kr`; `K = Kx ∘ Kr`. With `b' = m₀/2` and `δ = F(b'/2)`: `D.radius = δ`,
  `-2π/log δ = b'/2` exactly, `K '' range (smallEnd δ) = range (smallEnd (b'/2))`, support radius
  `max d m₀`. The cap is `{‖q‖ < δ}` in the filling with the restriction of the filling atlas after
  the model change `ℂ³ ≅ ℓ²(3)` (`EuclideanSpace.equiv`, as C5's private `fillingModel`); `H` is the
  comparison restricted to `smallCap δ`; `G` is the attachment restricted to `U`, onto the punctured
  cap, biholomorphic by the attachment's `holomorphic` field and the open-subset lemmas of N02.
  Imports beyond the record: `Center.Native.Complex.ClosedCuspEnd`. Since the N21 commit
  `shearedCollar_zero` is public (consumer N21).
- C6-N17 `2767a8c4` — `Center/Native/Complex/AnalyticCenterData.lean` (new, legacy): the 8 outputs;
  the parameterizations from N01/N05 and the field `attachment`, for arbitrary data.
- C6-N18 `6b4cc9a7` — `Center/Native/Complex/FixedCarrierAtlas.lean` (new, legacy): the 13 outputs.
  `manifold`/`localDiffeomorph` from N06's `twoOpenEmbeddingCover_isManifold`, `atlas_unique` from
  `twoOpenEmbeddingCover_unique`, `projection_holomorphic` from `holomorphic_iff_two_parameterizations`,
  `projection_nonconstant` from two end points of different radius (`baseCuspEnd_injective`),
  `quotientDiffeomorph` from `glueDiffeomorph` (the overlap biholomorphism is `G`). `atlas` and
  `constructedAtlas` carry `set_option warn.classDefReducibility false in` (ChartedSpace-valued
  definitions; the record has no `@[instance_reducible]`).
- C6-N19 `6186a2c0` — `Center/Native/Complex/NativeRealization.lean` (new, legacy): the 6 outputs,
  literally as recorded (`rfl` proofs as recorded).
- C6-N22 `305f738a` — `Center/Native/Complex/SphereApplication.lean` (new, legacy): the 3 outputs and the
  recorded `example`, literal applications of `Center.Native.mathoverflow_1973_of_native`. Committed
  before N21: N22 depends only on N19 and N21 has no consumer.
- C6-N21 `feb17c29` — `Center/Native/Complex/SmoothObstruction.lean` (new, legacy) and the FREE factors
  appended to `Lib/Geometry/Complex/Real.lean` (`smooth_identity_iff_on_two_parameterizations`, section
  `SmoothCover`, with a private general-model lemma for maps out of the target of a local
  diffeomorphism) and `Lib/Geometry/Complex/Atlas.lean` (`holomorphic_of_local_sections`, section
  `LocalSections`). Charged outputs: `native_smooth_criterion` (FREE criterion with the induced real
  structures; holomorphic local diffeomorphisms are real smooth ones); `literal_collar_not_holomorphic`
  (along the holomorphic section `w ↦ [(z(w), 0)]`, `cuspParameter (z(w)) = w`, the cap height of the
  identification is `(1/Im w) e^{2πi Re w}`; multiplied by `e^{-2πiw}` it is real and nonconstant,
  so by `AnalyticOnNhd.eq_const_of_im_eq_const` it is not holomorphic); `native_height_smooth` (the
  native real charts of the cap are the natural cap charts, and the height is holomorphic there);
  `native_height_rank_obstruction` and `native_stratum_comparison_obstruction` (N20's
  `no_localDiffeomorph_of_rank`; `nativeRadialBaseChange (1/2) = flatRadial (2π)`; for the latter a
  point of the filling divisor with surjective height differential is obtained from a normal-crossing
  chart by perturbing the coordinates so that exactly one vanishes);
  `native_literal_height_not_holomorphic` (the same analytic lemma). Imports beyond the record:
  `Center.Native.Complex.SignedAnnulus`, `Center.Native.Complex.CuspScope`. Nothing was retired: no
  proof of nonsmoothness of the constructed restricted comparison existed.

Every new module is registered in `Center.lean` and probed in `Center/Proof/AxiomAudit.lean`; the two
FREE theorems are probed in `Lib/AxiomAudit.lean`. Focused check of each boundary: `lake.sh build
<module>` exit 0, no warning in the new modules; `#print axioms` of every output (and of the two public
helpers) within `[propext, Classical.choice, Quot.sound]`.

### Returns and waits

None. No Stage-5 return, no Stage-1–3 return, no supplier wait.

### Closure lines (`scripts/closure_count.lean`)

At the final head (each line: total constants, constants from `Hopf`, from `Shared.Proof.LCP`):

- **`Center.Native.Complex.FixedCarrier.nativeAnalyticRealization` (N19): 85739 / 0 / 0** (0 from
  `Shared` at all).
- **`mathoverflow_1973_of_native_homology` applied to it** (closure of
  `{Center.Native.mathoverflow_1973_of_native_homology, nativeAnalyticRealization}`, the proof term of
  `mathoverflow_1973_of_native_homology H nativeAnalyticRealization`): **108648 / 0 / 0**.
- **`mathoverflow_1973_of_native` applied to it** (`nativeSphere`, N22): **118959 / 0 / 0**.
- `Center.Native.mathoverflow_1973_of_native`: 103200 / 0 / 0 — unchanged (no C6 module is in its
  closure).

### Final gate

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`: exit 0,
  `Build completed successfully (10215 jobs)`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: exit 0, `Build completed successfully (9764 jobs)`.
- Audits: `#print axioms` outputs `Lib/AxiomAudit.lean` 7527, `Center/Proof/AxiomAudit.lean` 2410; every
  list is a subset of `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, nothing outside).
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`Lib` → Shared/Hopf/Center/W4W1, `Shared` → Hopf/Center, `Center` → Hopf): 0, 0, 0.
  File filter: `grep -rlE '^import (Shared|Hopf|Center|W4W1)' --include='*.lean' Lib` (and likewise for
  the other two). Without `--include='*.lean'` the `Lib` grep finds 12 files, all archived probe logs
  (`.txt`/`.md`) under `Lib/docs` and `Lib/reports`, not sources.
- `git diff --check ebaca7bc HEAD`: clean. No `sorry`/`axiom`/`opaque`/`native_decide` in the changed
  files.
- After the gate one simplification (commit `0de03f08`): the second bridge of N15 removed (the affine
  form is definitionally the affine cusp map); the gate above and the closure lines were re-run after it.

### For the ledger

- Unrecorded public helpers (consumer N21): `Center.Native.Complex.FixedCarrier.cuspEnd_boundaryMk`
  (N15 file) and `Center.Native.Complex.FixedCarrier.shearedCollar_zero` (N16 file).
  Since the review fixes also `Center.Native.Complex.FixedCarrier.toCollar` and
  `Center.Native.Complex.FixedCarrier.toCollar_isOpenEmbedding` (N15 file; consumers N15 and N16, whose
  private duplicate was deleted). C5's private copy in `CompletedCuspComparison.lean:37–45` is left
  (C5 frozen; owner item).
- Duplication with C5: N15's private discrepancy helpers restate the private construction of `psi` in
  C5's `CompletedCuspComparison.lean` (the C5 declarations are private, so not reusable); N16's
  private `fillingModel`/`fillingAtlas` restate C5's private ones in `CuspAttachment.lean`. Hoisting
  them to public C5 outputs would remove roughly 250 lines here.
- Unused recorded binders: N15 `signedResidual_covariance` `hc`; N21 FREE
  `smooth_identity_iff_on_two_parameterizations` `hc`, `hd`; N21 `native_stratum_comparison_obstruction`
  does not need its strata hypothesis (the filling's own normal-crossing charts suffice).
- `holomorphic_of_local_sections` and `native_height_rank_obstruction` are not consumed by the other
  N21 proofs (`literal_collar_not_holomorphic` uses a global holomorphic section; the stratum theorem
  applies N20 directly because the filling model is `Fin 3 → ℂ`, not `E₃`).
- Imports beyond the record fields: N15 `CuspFraming`, `EndIsotopy`; N16 `ClosedCuspEnd`; N21
  `SignedAnnulus`, `CuspScope`.
- N15's record names N14's outputs (`Lib.Geometry.Complex.Cusp.FrameResidual`) as dependencies, but
  the construction uses N13 (`covariantTranslation`) only; the import is removed. Strike N14 from N15's
  import and dependency fields at the next C6 amendment.

- Dates: the sections of this file dated 2026-10-29 ("Review fixes 2026-10-29 (partial packet)" and
  "Resumed 2026-10-29") were executed on 2026-10-28 by the system clock (the last commit of the second
  seat, `e2bbb429`, is dated 2026-10-28 22:54 +0100).
- N14 (`Lib.Geometry.Complex.Cusp.FrameResidual`: `ComplexManifold.squareZero_negativePolynomial`,
  `ComplexManifold.covariantFrameResidual`) has no consumer anywhere in the tree after this packet
  (reviewer's finding, confirmed): `grep -rn "FrameResidual\|covariantFrameResidual\|squareZero_negativePolynomial"
  --include='*.lean' Lib Shared Center W4W1 Unused Hopf *.lean`, outside the module itself, prints only

  ```
  Lib/AxiomAudit.lean:17080:#check @ComplexManifold.squareZero_negativePolynomial
  Lib/AxiomAudit.lean:17081:#print axioms ComplexManifold.squareZero_negativePolynomial
  Lib/AxiomAudit.lean:17082:#check @ComplexManifold.covariantFrameResidual
  Lib/AxiomAudit.lean:17083:#print axioms ComplexManifold.covariantFrameResidual
  Lib.lean:984:import Lib.Geometry.Complex.Cusp.FrameResidual
  ```

  i.e. the audit probes and the `Lib` umbrella import. A dead-but-proved FREE module: `Unused/`
  candidate for the next C6 amendment (not moved here).

### Review fixes 2026-10-28

Fixes from the zero-context review `/home/goblin/s6-notes/review/stage6-complex-C6-2-FABLE-REVIEW.md`
(verdict MERGEABLE WITH FIXES; review dated 2026-10-28, fixes executed 2026-11-01 by the system clock).
Fix seat: Claude Opus 5.5.

1. F1 (`97204f08`): `import Lib.Geometry.Complex.Cusp.FrameResidual` removed from `SignedAnnulus.lean`;
   ledger line on N15's N14 dependency added above.
2. F2 (`d705d252`): `toCollar` / `toCollar_isOpenEmbedding` public in `SignedAnnulus.lean` (one
   docstring each), the private duplicate in `RestrictedComparison.lean` deleted; both probed in
   `Center/Proof/AxiomAudit.lean` and listed under "For the ledger". C5's copy in
   `CompletedCuspComparison.lean:37–45` untouched (owner item).
3. F3 (`c7329805`): `contMDiffAt_of_comp_localDiffeo` (`Lib/Geometry/Complex/Real.lean`, private, same
   statement) now proved from Mathlib's `IsLocalDiffeomorphAt.localInverse_left_inv`,
   `localInverse_mem_target`, `localInverse_contMDiffAt` and `localInverse_eventuallyEq_right`
   (−15/+5 lines); green on the first focused build.
4. F4 (this commit): isolation-grep filter, date note and the N14 no-consumer finding above.

Checks after the fixes: `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit
W4W1` exit 0 (10215 jobs); chain `Solution S6Shortcuts S6 Challenge` exit 0 (9764 jobs), the only
`sorry` is the sanctioned `Challenge.lean:42:8`; every `depends on axioms` list in the gate log (10101)
within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`; census `ratchet PASS: 38 <= baseline
1648`; isolation (`--include='*.lean'`) 0/0/0; `git diff --check ebaca7bc HEAD` clean.

Closure lines (`scripts/closure_count.lean`; total / `Hopf` / `Shared.Proof.LCP`):

- `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`: **85736 / 0 / 0** (was 85739);
- `Center.Native.Complex.FixedCarrier.nativeSphere`: **118956 / 0 / 0** (was 118959);
- `Center.Native.mathoverflow_1973_of_native`: 103200 / 0 / 0 (unchanged).

The −3 in the first two is F2: the deleted private `toCollar`, its auxiliary `toCollar._proof_1` and
`toCollar_isOpenEmbedding` of `RestrictedComparison.lean` (the shared public pair of `SignedAnnulus.lean`
was already in the closure). F3 changes neither line (`Real.lean`'s lemma is used only by N21, which is
in neither closure).

### For the owner

The complex structure on the native closed center is now constructed natively and on the fixed
carrier itself: `nativeAnalyticRealization : AnalyticRealization closedCenter` is the atlas carried by
the open center with its constructed period atlas and a small corrected cap, glued along the
common-height attachment after an exterior correction of the open center, with the holomorphic new
center projection; its proof closure contains no declaration of `Shared.Proof.LCP` or `Hopf` (and no
`Shared` declaration at all), and the six-sphere application `nativeSphere` has the same property.

## Simplification packet 2 — 2026-11-01 (C, F)

Seat: Claude Opus 5.5, effort high; branch `seat/stage6-complex-simplification-2` from `43734e97`
(check-center48 PASS). Items C (two steps) and F of the executable Stage-6 order (rows 5–6) of
`COMPLEX_C5_C6_SIMPLIFICATION_AMENDMENT_RECEIPT.md`; items A, D, E belong to the concurrent first seat
and are not touched here. Contracts verified before editing (SHA-256):
C5 ledger `393075f3815e7d32ecf0c36e78679170c36b6c8f747b355414e384ef6171b777`,
C6 ledger `8dc76059d1fb18767e1ce8e61d9c891aa25b8bf9491ff00917937209ff0b2330`; both GO sections
"Re-freeze of the 2026-11-01 simplification amendment" read.

### Boundaries (`git log --oneline 43734e97..HEAD`)

- `75874269` refactor(W4W1): the native endpoint applies the native realization — C step 1.
  `W4W1/NativeCircuit.lean`: import `Center.Native.Complex.NativeRealization` instead of
  `Center.Native.Complex.CuspAnalyticRealization`; body of
  `mathoverflow_1973_of_native_realization (P : Placeholders)` is now
  `mathoverflow_1973_of_native P Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`
  (was `… (Classical.choice Center.Native.Complex.CuspFilling.native_analytic_realization)`); statement
  byte-identical; both docstring mentions name the N19 realization constructed on `X₀` by its
  two-cover atlas. `Center/Native/Complex/CuspCompactness.lean`: its only import retargeted to
  `Center.Native.Complex.CompletedCuspComparison`. `Center/Native/PLACEHOLDERS.md`: the P11 row's
  status cell and the `AnalyticRealization` (P11) Inhabitation cell replaced by the receipt's exact
  wording (block-quote markers dropped, lines joined into one table cell); in the final 2026-11-01
  coordinator paragraph the undecided-retirement sentence is removed and the receipt's exact
  replacement text follows as its own paragraph (it begins with its own "Coordinator (2026-11-01,
  simplification amendment)" prefix). The dated 2026-10-30 paragraph is unchanged.
  Focused build: `W4W1`, `CuspCompactness`, `CuspAlgebraicDimension`, `SphereApplication` green.
- `ca07f431` chore(Unused): archive the pullback analytic realization — C step 2.
  `git diff -M --summary`: `rename {Center/Native/Complex => Unused/Geometry/Complex/Surface}/CuspAnalyticRealization.lean (100%)`
  (52 lines, byte-identical, names and namespace unchanged). `Center.lean` and
  `Center/Proof/AxiomAudit.lean` lose their import of it; the audit section header and its four lines
  (`native_analytic_realization`, `native_transported_projection_holomorphic`, `#check`/`#print
  axioms` each) leave `Center/Proof/AxiomAudit.lean`; `Unused.lean` gains the import, a module bullet and
  the four lines. Before the move the only importers were `Center.lean`, `Center/Proof/AxiomAudit.lean`,
  `W4W1/NativeCircuit.lean` and `CuspCompactness.lean` (the last two retargeted in step 1);
  `grep -rn --include='*.lean' CuspAnalyticRealization` now hits only `Unused.lean`.
  Focused build: the moved module, `Unused`, `Center`, `Center.Proof.AxiomAudit` green.
- `1bb79e34` chore(Unused): archive the frame residual lemmas — F.
  `rename {Lib => Unused}/Geometry/Complex/Cusp/FrameResidual.lean (100%)` (80 lines, byte-identical).
  Consumer grep before the move, `grep -rn --include='*.lean' 'FrameResidual\|squareZero_negativePolynomial\|covariantFrameResidual'`:
  only `Lib.lean:984` (root import), `Lib/AxiomAudit.lean:17080–17083` (the four probes) and the
  file itself — no consumer, as the receipt states. `Lib.lean` loses the import, `Lib/AxiomAudit.lean`
  the section header and the four lines; `Unused.lean` gains the import, a module bullet and the four
  lines. Focused build: the moved module, `Lib`, `Lib.AxiomAudit`, `Unused` green.

`Unused.lean` edits are append-only (one import line after the last import, one bullet at the end
of the module list, the probes at the end of the file) for the coordinator's merge with seat 1.

### Final gate (head `1bb79e34`)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10217 jobs).` 10183 `depends on axioms` lines, each within
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9764 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation (`--include='*.lean'`): `Lib` → `Shared|Hopf|Center|W4W1` 0; `Shared` → `Hopf|Center` 0;
  `Center` → `Hopf` 0; nothing outside `Unused/` and `Unused.lean` imports `Unused`.
- `git diff --check 43734e97 HEAD`: clean. No `sorry`/`axiom`/`native_decide`/`maxHeartbeats` in the
  touched files; no edits under `Hopf/` or `Shared/`.

### Closure lines (`scripts/closure_count.lean`; total / `Hopf` / `Shared.Proof.LCP`)

- `Center.Native.mathoverflow_1973_of_native`: **103200 / 0 / 0** (unchanged).
- `Center.Native.mathoverflow_1973_of_native_realization`: **118956 / 0 / 0** (118861 before, through
  N31; now equal to `nativeSphere`, which it coincides with up to the wrapper name).
- `Center.Native.Complex.FixedCarrier.nativeSphere`: **118956 / 0 / 0** (unchanged).

### Open

Nothing for this packet. `Center/reports/native/P11-RECEIPT.md` and the C5 receipt carry a
cross-reference line to this section.
## Simplification packet 1 — 2026-11-01 (A, D, E)
Seat: Claude Opus 5.5, effort high; branch `seat/stage6-complex-simplification-1` from `43734e97`.
Contracts (hashes verified before editing): C5 ledger `393075f3815e7d32ecf0c36e78679170c36b6c8f747b355414e384ef6171b777`,
C6 ledger `8dc76059d1fb18767e1ce8e61d9c891aa25b8bf9491ff00917937209ff0b2330`, K5 ledger
`47ee57f6c1d01e2b6d7d290cc1ef67b9002fe52da75fcb4bd92931dddba35456`; GO sections "Re-freeze of the
2026-11-01 simplification amendment"; author receipt `COMPLEX_C5_C6_SIMPLIFICATION_AMENDMENT_RECEIPT.md`
(A, D, E, "Executable Stage-6 packet order"). Items B (not applied by the amendment), C and F (second seat)
are not in this packet. No sign, block, correction or fan convention changed; both fans and all K5 casts stay.
### Boundaries
| Item | Commit | Subject |
|---|---|---|
| A | `2c9c0c1b` | refactor(Center): publish the C5 discrepancy and model helpers, reuse the public crossing lemmas and one fan-generic dense-torus lemma |
| D | `44430fac` | refactor: drop seven unused hypotheses from six cover, base, residual and smooth criteria |
| E | `1ede38be` | refactor(Center): the signed-annulus discrepancy is the completed-comparison discrepancy |
Review fixes 2026-11-02 (Fable review `stage6-complex-simplification-1-FABLE-REVIEW.md` §6): `3cb57e8a`
(dead `import Center.Native.Complex.CuspFraming` dropped from `SignedAnnulus.lean`) and the commit
carrying this note (the K5 `change` wording above and in `ALGEBRA-K5-STAGE6.md`). Provenance, no change:
the K5 ledger hash `47ee57f6…` cited above is the GO hash at authoring time; the file now hashes
`88716f41de0252226d140dccd7a4aad601eabf7f153196496a25e8a59d12e4a2` after a later record-only amendment.
Focused checks per boundary: the touched modules, then `lake.sh build Center Center.Proof.AxiomAudit`
(D also `Lib`), exit 0, no new warning in a touched file; every `#print axioms` within
### A — visibility, crossing reuse, fan-generic dense lemma
- `private` removed, statements and bodies verbatim, one-line docstring added where missing (six):
  `CompletedCuspComparison.lean` — `toCollar`, `toCollar_isOpenEmbedding`, `shearedCollar_zero`,
  `cuspEnd_boundaryMk`, `height_map`, `psi`, `continuous_psi`, `continuous_psi_symm`, `psi_over`,
  `endR_psi`, `psi_annulus`, `psi_isotopy`; `CuspAttachment.lean` — `fillingModel`,
  `attachmentFillingAtlas` (all in `Center.Native.Complex.CuspFilling`). `endR_psi` still mentions the
  private `endR`/`endPoint`, as recorded.
- `nativeFanHomeomorph_dense` (`FilledCuspComparison.lean`) is public with the recorded signature
  `(P : PeriodicFan 2 NativeFanIndex) (hP : P.fan = nativeSmoothFan) (ρ : ℝ) (t : ToricOpen 2 ρ) :
  nativeFanHomeomorph (cast (congrArg ToricFanSpace hP) (denseTorusPoint P ρ t).val) = torusMk ![…]`,
  proof of scratch `FanGeneric.lean`. C5 calls it as `nativeFanHomeomorph_dense nativePeriodicFan rfl ρ t`
  (one local `have` at the call site); K5 (`SmoothFillingGauge.lean`, `nativeFilledComparison_collar`) as
  `nativeFanHomeomorph_dense nativePeriodicFan nativePeriodicFan_fan` (its signed fan); the preceding
  `change` (which erased the `cast` by K-reduction for the cast-free private lemma) is removed because
  the generic lemma's left side carries the cast.
- `FilledCuspComparison.lean` imports `Lib.Geometry.Complex.Cusp.BlockSignReindex`; the calls at the
  former lines 584/596 use `BlockSignReindex.crossingAt_restricted_iff`/`crossingAt_bihol_iff` with the
  same arguments.
- Private duplicates deleted: C5 `crossingAt_of_bihol`, `crossingAt_bihol_iff`, `crossingAt_restricted_iff`
  (the first was dead after the replacement; the Lib file has its own private twin), C5's old private
  `nativeFanHomeomorph_dense` (replaced by the public generic one), K5's private `nativeFanHomeomorph_dense`.
- Audit: 15 `#check`/`#print axioms` pairs added to `Center/Proof/AxiomAudit.lean` (N16: 2, N22: 1, N28: 12).
### D — seven binder drops in six declarations
Each new signature is textually (whitespace-normalised) equal to the "New" block of the amended C6
ledger and the receipt (script check, all six `True`). Old → new:
| Node / declaration | Removed binder | Call sites changed |
|---|---|---|
| N04 `Topology.restrict_openEmbedding_cover` (`Lib/Topology/Gluing/OpenEmbedding.lean`) | `(hi : IsOpenEmbedding i)` | `RestrictedCover.lean` (`_ _ hinc hcap hcov` → `_ _ hcap hcov`) |
| N05 `FixedCarrier.smallCover` (`RestrictedCover.lean`) | `(hδone : δ < 1)` | `AnalyticCenterData.lean` (1), `RestrictedComparison.lean` (3) |
| N10 `markedCompactBase_unique` (`MarkedCompactBase.lean`) | `(hqi : HolOn complexCharts c.charts q.symm q.target)` | none |
| N15 `FixedCarrier.signedResidual_covariance` (`SignedAnnulus.lean`) | `(hc : AdmissibleConstant c)` | `SignedAnnulus.lean` `residualSection_covariant` |
| N21 FREE `ComplexManifold.smooth_identity_iff_on_two_parameterizations` (`Lib/Geometry/Complex/Real.lean`) | `(hc : letI := c; IsManifold 𝓘(ℝ,E) ∞ X)`, `(hd : letI := d; IsManifold 𝓘(ℝ,F) ∞ X)` | `SmoothObstruction.lean` (`hc closedCenter.isManifold` removed, and the 4-line local proof of `hc`) |
| N21 `native_stratum_comparison_obstruction` (`SmoothObstruction.lean`) | the crossing-order premise `(∀ x k, CrossingAt … ↔ CrossingAt …) →` | none; `intro F hrad _ hsm` → `intro F hrad hsm` |
Full old/new blocks: the receipt, section "D — G1 evidence". The `set_option linter.unusedVariables
false in` before N04, N05, N10, N15 and N21-FREE is no longer needed and removed (the
`unusedSectionVars` option of N21-FREE stays: the inherited P/Q manifold instances are kept). With
`hc` gone from N15, the private `residualSection_covariant` no longer includes `hc` (its two private
callers updated). No drop failed; no Stage-5 return.
### E — N15 via C5 `psi`, N16 via C5 model/atlas
- `SignedAnnulus.lean` imports `Center.Native.Complex.CompletedCuspComparison` (acyclic: the C5 module
  imports no C6 module). `initialDiscrepancy C := fun r => CuspFilling.psi C (show Radius
  C.attachment.radius from r)`. `initialDiscrepancy_spec` uses `continuous_psi`, `continuous_psi_symm`,
  `psi_over`, `endR_psi` (read at the defeq type `initialEnd C (Ξ_r x, r) = (map.symm ⟨comparison
  (initialCollar C (x, r)), _⟩).val`) and `psi_annulus`; `initialDiscrepancy_boundary` uses `psi_annulus`.
  No coercion helper.
- Public wrappers kept with unchanged types: `FixedCarrier.toCollar`, `toCollar_isOpenEmbedding`,
  `cuspEnd_boundaryMk` (bodies now the C5 lemmas), `FixedCarrier.shearedCollar_zero`
  (`RestrictedComparison.lean`, body `CuspFilling.shearedCollar_zero q`).
- N16: private `fillingModel` deleted (the C5 public one is used); private `fillingAtlas C :=
  attachmentFillingAtlas C.attachment` kept as the short alias the ledger allows.
- Private duplicates deleted from `SignedAnnulus.lean`: `mtProj_eq_of_capHeight`, `height_map`,
  `continuous_commonHeightCollarRadius`, `continuous_initialEnd`, `continuous_initialCollar`,
  `initialCollar_ne`, `endPoint`, `continuous_endPoint`, `endPoint_mem`, `endParam`,
  `continuous_endParam`, `cuspEnd_endParam`, `endParam_spec`, `endPoint_eq`, `backPoint`,
  `continuous_backPoint`, `height_backPoint`, `backPoint_mem`, `backParam`, `continuous_backParam`,
  `collar_backParam`, `backParam_snd`, `back_left`, `back_right`, `psi`, `continuous_psi`,
  `continuous_psi_symm`, `initialEnd_psi`, `annular_cuspEnd`, `psi_annulus`.
- All 19 public declarations of `SignedAnnulus.lean`/`RestrictedComparison.lean`: `#check` output
  (`pp.fullNames`, `pp.universes`, `pp.proofs`) byte-identical before and after E.
### Line counts (before `43734e97` → after)
| File | Before | After |
|---|---:|---:|
| `Center/Native/Complex/SignedAnnulus.lean` | 712 | 432 |
| `Center/Native/Complex/RestrictedComparison.lean` | 647 | 630 |
| `Center/Native/Complex/FilledCuspComparison.lean` | 739 | 657 |
| `Center/Native/Complex/CompletedCuspComparison.lean` | 629 | 636 |
| `Center/Native/Complex/CuspAttachment.lean` | 1833 | 1833 |
| `Center/Native/Algebra/SmoothFillingGauge.lean` | 6856 | 6832 |
| `Center/Native/Complex/SmoothObstruction.lean` | 519 | 511 |
| `Center/Native/Complex/MarkedCompactBase.lean` | 168 | 166 |
| `Center/Native/Complex/RestrictedCover.lean` | 110 | 109 |
| `Center/Native/Complex/AnalyticCenterData.lean` | 95 | 95 |
| `Lib/Topology/Gluing/OpenEmbedding.lean` | 816 | 815 |
| `Lib/Geometry/Complex/Real.lean` | 784 | 782 |
| `Center/Proof/AxiomAudit.lean` | 5807 | 5837 |
Lean total (all `.lean` files): 117 insertions, 497 deletions (−380 net; −410 without the 30 audit
lines). Per item (net Lean lines): A −99 in source plus 30 audit lines, D −16, E −295.
### Final gate (at the E head; the docs commit changes no Lean file)
  `Build completed successfully (10217 jobs)`; 10192 `depends on axioms` lists, all within
  `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
- Chain `lake.sh build Solution S6Shortcuts S6 Challenge`: exit 0 (9765 jobs); the only `sorry` is the
  sanctioned `Challenge.lean:42:8`; `Mathoverflow1973.mathoverflow_1973` axioms `[propext,
  Classical.choice, Quot.sound]`.
- Isolation (`--include='*.lean'`): `Lib` → Shared/Hopf/Center/W4W1 0; `Shared` → Hopf/Center 0;
  `Center` → Hopf 0. No edit under `Hopf/` or `Shared/`.
- `git diff --check 43734e97 HEAD`: clean. No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added.
### Closure lines (total / `Hopf` / `Shared.Proof.LCP`), before → after
Before: the `43734e97` sources rebuilt in this worktree; both lists dumped name by name.
- `Center.Native.mathoverflow_1973_of_native`: 103200 / 0 / 0 → **103200 / 0 / 0** (identical set).
- `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`: 85736 / 0 / 0 → **85748 / 0 / 0** (+12).
- `Center.Native.Complex.FixedCarrier.nativeSphere`: 118956 / 0 / 0 → **118968 / 0 / 0** (+12, the same 60
  in / 48 out as the line above).
- `Center.Native.Algebra.SmoothFillingGauge.exact_native_smooth_receipt`: 77079 / 0 / 0 → **77079 / 0 / 0**
  (K5's private `nativeFanHomeomorph_dense` out, the public C5 one in).
The +12, constant by constant:
- E, discrepancy: 41 out of `SignedAnnulus` (the 39 private constants of the deleted construction with
  their `_proof_i`/`eq_1`, plus `FixedCarrier.cuspEnd_boundaryMk` and `FixedCarrier.toCollar._proof_1`,
  now reached only through the wrappers' C5 bodies); 51 in from `CompletedCuspComparison` — the same
  construction (`psi` + 4 `_proof_i`, `continuous_psi(_symm)`, `psi_over`, `endR_psi`, `psi_annulus`,
  `height_map`, `cuspEnd_boundaryMk`, `mtProj_eq_of_capHeight`, `continuous_commonHeightCollarRadius`,
  `capPoint`/`_proof_1`/`_proof_2`/`capPoint_ne`/`continuous_capPoint`, `endPoint`/`eq_1`/`_mem`/`_eq`,
  `continuous_endPoint`, `endParam`/`_proof_1`/`_spec`, `continuous_endParam`, `cuspEnd_endParam`,
  `backPoint`/`_proof_1`/`eq_1`/`_mem`, `continuous_backPoint`, `height_backPoint`,
  `backParam`/`_proof_1`/`_snd`, `continuous_backParam`, `collar_backParam`, `back_left`, `back_right`,
  `annular_cuspEnd`) plus the C5 factorisation through `endR`/`endR.eq_1`/`endR_isOpenEmbedding`,
  `toCollar`/`_proof_1`, `toCollar_isOpenEmbedding`, and `cuspShear_zero`/`shearedCollar_zero` (the body
  of the RestrictedComparison wrapper). Net +10.
- E, model: out the private C6 `fillingModel`, `fillingModel._proof_1`; in C5 `fillingModel`,
  `fillingModel._proof_1`, `attachmentFillingAtlas`. Net +1.
- A, crossing: out the three private C5 crossing lemmas; in `BlockSignReindex.crossingAt_bihol_iff`,
  `crossingAt_restricted_iff` and its private `crossingAt_of_bihol`. Net 0.
- A, dense: out the private C5 `nativeFanHomeomorph_dense`; in the public generic one and
  `PeriodicFan.rec`, `PeriodicFan.casesOn` (its `rcases` on the fan). Net +2.
- D: out `AnalyticCenterData.less_one` (no longer passed to `smallCover`). Net −1.
### Simpler mathematics
Nothing new from this packet beyond the reviewers' ranked proposals (direct annular descent for
N12/N13/N15, then atlas/period alias removal), which are separate amendments. After E the C6 N15 file
is a thin layer over C5 N28: the remaining duplication is `RestrictedComparison`'s exterior correction
reading `Ψ` back on the end, which the direct-descent proposal would also absorb.

## Retirement packet — 2026-11-02 (N22, N15 layer, N28 visibility)

Seat: Claude Opus 5.5, effort high; branch `seat/stage6-complex-retirement` from `b918e4ed`
(check-center51 PASS). Contracts verified before editing (SHA-256): C6 ledger
`64f335982f5a2bf846836358651088069ae8484c1b0451654fbd17cb4b622dda` (GO section "Final GO 2026-11-02 —
post-packet amendment after corrections 1–2" of the ledger review), C5 ledger
`0d76f2182d5e61404ab97403e4b6cac7672133df2420cd5c931ddf4f928ac98f`. Worklist: author receipt
`COMPLEX_C6_POST_PACKETS_AMENDMENT_RECEIPT.md` §§3–4 and the reviewer's Stage-6 order (§5 of
"Re-freeze of the 2026-11-02 post-packet amendment"). No sign, block, correction, collar or endpoint
convention changed; no edit under `Hopf/` or `Shared/`; nothing deleted except the originals of the
moved declarations (and the one private helper of N16 the record removes).

### Boundaries (`git log --oneline b918e4ed..HEAD`)

- `c317a96b` chore(Unused): archive the six-sphere wrappers of the native realization — item 1 (N22).
  `git diff -M --summary`: `rename {Center => Unused/Center}/Native/Complex/SphereApplication.lean (100%)`
  (62 lines, byte-identical, namespace `Center.Native.Complex.FixedCarrier` unchanged).
  `Center.lean:232` and `Center/Proof/AxiomAudit.lean:230` lose `import
  Center.Native.Complex.SphereApplication`; the N22 audit heading and its six lines
  (`nativeSphereOfData`, `nativeSphereOfConstructed`, `nativeSphere`) leave the Center audit and
  are appended to `Unused.lean` with the import and a module bullet. The `Unused` rules paragraph
  gains "(a whole file moved here keeps its imports)", since the archive keeps its
  `import W4W1.NativeCircuit`. `grep -rn --include='*.lean' '^import W4W1' Center/`: **0**.
  `Center/Native/PLACEHOLDERS.md`: the four replacements of receipt §3 verbatim (P11 status cell:
  endpoint sentence and "was moved verbatim to Unused at `3cd693da`"; `AnalyticRealization`
  inhabitation cell; final clause of the 2026-11-01 coordinator paragraph); the register names only
  `Center.Native.mathoverflow_1973_of_native_realization` on N19 (`grep -c nativeSphere`: 0); the
  2026-10-30 paragraph is unchanged. Focused build: the moved module, `Center`,
  `Center.Proof.AxiomAudit`, `Unused`, `W4W1` green.
- `bb959630` refactor(Center): publish the native end over small radii and its collar point — item 2
  (C5 N28). `private` removed from `endR`, `endR_isOpenEmbedding`, `capPoint`, `capPoint_ne` in
  `CompletedCuspComparison.lean`; statements and proofs unchanged; one-line docstrings added to the
  two theorems (the two defs had one). `endPoint` stays private. Four audit pairs added to the C5-N28
  section of the Center audit. Focused build: `Center`, `Center.Proof.AxiomAudit`, `Unused`, `W4W1`.
- `d6b4717d` refactor(Center): the restricted comparison consumes the completed-comparison
  discrepancy — item 3 (N16/N21). The compiled prototype `RestrictedCandidate.lean` of the author
  seat, applied with the real import and with the `CuspFilling.` prefixes dropped inside
  `section Construction` (where `Center.Native.Complex.CuspFilling` is open) and five long lines
  wrapped. Imports: N16 `SignedAnnulus` → `MarkedAttachment` + `CompletedCuspComparison`; N21 drops
  `SignedAnnulus`. Call-site table (C5 = `Center.Native.Complex.CuspFilling`):

  | Site (HEAD `b918e4ed` lines) | Before | After |
  |---|---|---|
  | RestrictedComparison:94 (`RestrictedComparisonSpec` body) | `initialEnd C (initialDiscrepancy C r x,r)` | `C5.endR C.attachment.less_one (C5.psi C r x,r)` — `rfl`-equal (author/reviewer whole-spec probe) |
  | :104–107 | private `initialEnd_isOpenEmbedding` | removed; `C5.endR_isOpenEmbedding` |
  | :115, :123, :129, :197 | `initialEnd` / `initialDiscrepancy` | `endR C.attachment.less_one` / `psi C` |
  | :140–141 | `initialDiscrepancy_boundary`, `initialDiscrepancy_spec` | `psi_isotopy`, `continuous_psi`, `continuous_psi_symm`, `psi_over` |
  | :144–147 | bridge-circle base, `initialEnd`, private embedding, discrepancy | `mtProj`, `continuous_mtProj`, `endR`, `endR_isOpenEmbedding`, `psi` |
  | :134, :159–162, :179, :277, :293 | C6 `toCollar` (wrapper) | C5 `toCollar` (same text, resolves to C5) |
  | :244–253 (`norm_height_map`) | `_spec` inverse-discrepancy detour | `height_map`, `ToricCap.norm_capHeight_collar` |
  | :258, :270 | `initialEnd` | `endR C.attachment.less_one` |
  | :325, :330 | `initialDiscrepancy` and inverse | `psi C`, `(psi C r).symm` |
  | :564–571 (`attachment_small`) | `initialEnd`/`initialDiscrepancy`, `_spec` | `endR_psi`, `capPoint`, `capPoint_ne`, `Homeomorph.apply_symm_apply` |
  | SmoothObstruction:296 | C6 `cuspEnd_boundaryMk` | `Center.Native.Complex.CuspFilling.cuspEnd_boundaryMk` |
  | SmoothObstruction:306 | `shearedCollar_zero` (N16) | unchanged |

  Public N16/N21 (and N17/N18) types: a `pp.all` listing of every public constant of
  `RestrictedComparison`, `SmoothObstruction`, `SignedAnnulus`, `AnalyticCenterData`,
  `FixedCarrierAtlas` before and after is identical except the generated
  `toCollar.congr_simp`, which now belongs to `CuspFilling.toCollar`; a header comparison of the
  sources shows only private headers changed (`exterior_correction`, `exterior_spec`,
  `norm_height_map`, `nativeEnd_point`). Focused build: `Center`, `Center.Proof.AxiomAudit`,
  `Unused`, `W4W1` green.
- `20bca6c1` chore(Unused): archive the initial discrepancy of a common-height comparison — item 4
  (eight N15 names). `SignedAnnulus.lean` lines 300–428 (`initialEnd`, `initialCollar`,
  `section Discrepancy` with `toCollar`, `toCollar_isOpenEmbedding`, `cuspEnd_boundaryMk`, then
  `initialDiscrepancy`, `initialDiscrepancy_spec`, `initialDiscrepancy_boundary`) moved verbatim to
  the new `Unused/Center/Native/Complex/InitialDiscrepancy.lean` (imports
  `Center.Native.Complex.SignedAnnulus`, `Center.Native.Complex.CompletedCuspComparison`), preceded
  by a verbatim copy of the private `base_nativeConventionBridge` (lines 113–120; the active copy
  stays for `directAnnularIsotopy_spec`). `diff` of the old lines 300–428 against archive lines
  37–165: empty; against the author's `InitialDiscrepancyArchive.lean` body: empty. The second
  paragraph of the `SignedAnnulus` module docstring (it described `Ξ_r`) moves to the archive's
  docstring; `SignedAnnulus` imports are the recorded four, unchanged. The sixteen audit lines of
  the eight names leave the Center audit (ten in the N15 section, six in the N21 section) and are
  appended to `Unused.lean` with the import and a module bullet. The seven remaining N15 outputs
  (`nativeAffineHomeomorph`, `nativeConventionBridge`, `nativeConventionBridge_mk`,
  `signedResidual`, `signedResidual_covariance`, `directAnnularIsotopy`, `directAnnularIsotopy_spec`)
  keep their `pp.all` types. `grep -rnw --include='*.lean'` for the eight names: only the archive and
  its `Unused.lean` probes. Focused build: `Center`, `Center.Proof.AxiomAudit`, `Unused`, `W4W1`.

### Line counts (`b918e4ed` → head)

| File | Before | After |
|---|---:|---:|
| `Center/Native/Complex/SignedAnnulus.lean` | 431 | 295 |
| `Center/Native/Complex/RestrictedComparison.lean` | 630 | 635 |
| `Center/Native/Complex/SmoothObstruction.lean` | 511 | 510 |
| `Center/Native/Complex/CompletedCuspComparison.lean` | 636 | 638 |
| `Center/Native/Complex/SphereApplication.lean` | 62 | — |
| `Unused/Center/Native/Complex/SphereApplication.lean` | — | 62 |
| `Unused/Center/Native/Complex/InitialDiscrepancy.lean` | — | 168 |
| `Center.lean` / `Center/Proof/AxiomAudit.lean` / `Unused.lean` | 245 / 5831 / 219 | 244 / 5815 / 259 |

Active `Center/Native/Complex` lines in the five touched modules: 2270 → 2078 (**−192**; the
prototype's −130 plus N22's −62: `SignedAnnulus` −136 = 129 moved + the 7-line docstring
paragraph; `RestrictedComparison` +5 from wrapping; `CompletedCuspComparison` +2 docstrings).

### Final gate (head `20bca6c1`; the docs commit changes no Lean file)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10218 jobs).`; with `Shared.Proof.AxiomAudit` 10327
  `depends on axioms` lines, each within `[propext, Classical.choice, Quot.sound]`; no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9764 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation (`--include='*.lean'`): `Lib` → `Shared|Hopf|Center|W4W1` 0; `Shared` → `Hopf|Center` 0;
  `Center` → `Hopf` 0; `Center` → `W4W1` **0**; nothing outside `Unused/`, `Unused.lean` imports `Unused`.
- `git diff --check b918e4ed HEAD`: clean.

### Closure lines (`scripts/closure_count.lean`; total / `Hopf` / `Shared.Proof.LCP`)

- `Center.Native.mathoverflow_1973_of_native`: **103200 / 0 / 0** (unchanged).
- `Center.Native.mathoverflow_1973_of_native_realization`: **118940 / 0 / 0** (118968 before).
- `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`: **85721 / 0 / 0** (85748 before;
  0 `Shared` at all).

The before counts were reproduced by compiling the `b918e4ed` versions of `SignedAnnulus` and
`RestrictedComparison` with unchanged copies of `AnalyticCenterData`, `FixedCarrierAtlas`,
`NativeRealization` and `W4W1.NativeCircuit` as scratch modules over the current tree (118968 and
85748), and the two closures were compared constant by constant. Both lose the same 98 constants:
all 45 of `SignedAnnulus` (the eight moved names and, now, the seven remaining N15 outputs with
their auxiliaries), 21 of `Lib.Topology.MappingTorus.Basic` (`homeomorphOfPositiveGenerator`,
`base`, …), 13 of `Lib.Topology.MappingTorus.CovariantTranslation`, 13 of
`ContinuousAddEquiv`, 5 other Mathlib constants and the private `initialEnd_isOpenEmbedding`. They
gain 70 (realization) / 71 (N19): `psi_isotopy` and the C5 route behind it — 15 of
`Center.Native.Complex.BoundaryClass` (`nativeBoundaryComparison_isotopy`,
`nativeMappingTorusHomeomorph`, …), 30 of `Lib.Topology.MappingTorus.TranslationDefect`
(`translation_family_isotopy`, …), 5 of `Center.Native.Complex.Geometry` (`nativeFullLattice`),
`continuous_mtProj`, `RestrictedComparisonSpec._proof_3` and 17 Mathlib lattice/basis constants
(N19 one more, `Mathlib.LinearAlgebra.StdBasis`, already in the realization closure by another
route). Net −28 / −27.

### Observation (not acted on)

After this packet no active declaration uses `Center/Native/Complex/SignedAnnulus.lean` (its seven
outputs are consumed only by the archive), nor, through it, the N12/N13 suppliers
`MappingTorus.homeomorphOfPositiveGenerator(_spec)` and `MappingTorus.covariantTranslation(_spec)`:
none is in any endpoint closure. The frozen record keeps the seven N15 outputs and N12/N13 active,
so they stay; retiring them is a ledger decision.

### Open

Nothing for this packet. For the coordinator: the successor of `check-center51/check.sh` must
replace the two `nativeSphere` closure invocations (module `Center.Native.Complex.SphereApplication`
no longer exists in `Center`) by `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native_realization`
or drop them as duplicates (receipt §3). `Center/reports/native/P11-RECEIPT.md` and the C5 receipt
carry a cross-reference to this section.

## Dead-annulus archive packet — 2026-11-02

Seat: Claude Opus 5.5, effort high; branch `seat/stage6-complex-dead-annulus` from `1cc2df9e`
(check-center52 PASS). Contracts verified before editing (SHA-256): C6 ledger
`cfb3cbebd7914c9542588af0b62e0ddf495d061a56e2ebf45e27bf06815c4e5e` (GO section "Re-freeze of the
2026-11-02 dead-annulus amendment" of the ledger review; N12, N13, N15 RETIRED), C5 ledger
`ccd4510e68d5ee267fa4ce61f6f37662a0ee68391e56566f4e83d639ab2e274a`. Worklist: the reviewer's ordered
Stage-6 list (§4 of that section) and the author receipt `COMPLEX_C6_DEAD_ANNULUS_AMENDMENT_RECEIPT.md`
§§2–4. Nothing deleted: every declaration moved verbatim; no public statement changed; no edit under
`Hopf/`, `Shared/`, `W4W1/`.

Baselines at `1cc2df9e` (match the frozen records): `Center/Native/Complex/SignedAnnulus.lean` 295
lines, SHA-256 `44b8ef9f…c312e`; `Lib/Topology/MappingTorus/CovariantTranslation.lean` 171 lines,
`8552059a…369d1c`; `Lib/Topology/MappingTorus/Basic.lean` lines 672–767 (96 lines: the section
docstring "Mapping tori presented by a positive generator", `namespace MappingTorus`, `universe u v`,
the private `symm_zpow_neg`, `positiveGenerator_rel`, `positiveGenerator_fwd`,
`positiveGenerator_bwd`, `homeomorphOfPositiveGenerator` at 711, `homeomorphOfPositiveGenerator_spec`
at 749, `end MappingTorus` at 767), `0bc9f0b4…291eb30`. Fresh consumer grep
(`git grep -n -w <name> -- '*.lean'`, the twelve retired outputs): no consumer outside SignedAnnulus,
the archived InitialDiscrepancy and the audits — no new external consumer.

### Boundaries (`git log --oneline 1cc2df9e..HEAD`)

Items 1–5 of the brief (reviewer steps 2–6) are one coupled boundary: removing the N12 block breaks
the active SignedAnnulus and the two audits until all three moves and the registrations agree.

- `948b501b` chore(Unused): archive the positive-generator presentation, the covariant translations
  and the signed annular comparison — items 1–5. `git diff -M --summary 1cc2df9e HEAD`:

  ```text
  rename {Center => Unused/Center}/Native/Complex/SignedAnnulus.lean (99%)
  rename {Lib => Unused}/Topology/MappingTorus/CovariantTranslation.lean (100%)
  create mode 100644 Unused/Topology/MappingTorus/PositiveGenerator.lean
  ```

  1. N12: `Basic.lean` lines 672–767 moved to `Unused/Topology/MappingTorus/PositiveGenerator.lean`
     (archive lines 30–125) after the original copyright header, `module`,
     `public import Lib.Topology.MappingTorus.Basic`, a module docstring, `@[expose] public section`,
     `open Set Function Filter Manifold Topology`, `open scoped ContinuousMap`,
     `noncomputable section` (Basic's own context, lines 30–36). `tail -n 96` of the archive `cmp`
     the saved block: identical, SHA-256 `0bc9f0b4…291eb30`. Basic keeps lines 1–670 byte-identical
     (`head -n 670` of the old file `cmp` the new one); line 671 — the blank separator before the
     moved block — also goes, otherwise Basic ends in a blank line and `git diff --check` fails.
     `Lib.lean:230` (`import Lib.Topology.MappingTorus.Basic`) unchanged.
  2. N13: 100 % rename, SHA-256 unchanged `8552059a…369d1c`; it keeps its
     `public import Lib.Topology.MappingTorus.Basic` (it calls nothing of N12). `Lib.lean:983`
     `import Lib.Topology.MappingTorus.CovariantTranslation` removed.
  3. N15: whole-file move; the only edit is the import block,

     ```diff
     -import Lib.Topology.MappingTorus.CovariantTranslation
     +import Unused.Topology.MappingTorus.CovariantTranslation
     +import Unused.Topology.MappingTorus.PositiveGenerator
     ```

     (the old file with line 7 deleted `cmp` the archive with lines 7–8 deleted: identical; the
     `MarkedAttachment`, `EndIsotopy`, `CompletedCuspComparison` imports stay). The
     `PositiveGenerator` import is needed: N13's Basic import no longer supplies the N12 names.
     `Center.lean:227` and `Center/Proof/AxiomAudit.lean:225` (`import
     Center.Native.Complex.SignedAnnulus`) removed.
  4. `Unused/Center/Native/Complex/InitialDiscrepancy.lean:6`: `import
     Center.Native.Complex.SignedAnnulus` → `import Unused.Center.Native.Complex.SignedAnnulus`;
     line 7 and every body unchanged.
  5. `Unused.lean`: imports of `PositiveGenerator`, `CovariantTranslation`, `SignedAnnulus` added
     (before `InitialDiscrepancy`); three module bullets added and the InitialDiscrepancy bullet
     names its archived supplier. `Lib/AxiomAudit.lean` lines 17067–17078 (headings C6-N12, C6-N13;
     five check/axiom pairs) and `Center/Proof/AxiomAudit.lean` lines 5680–5694 at `1cc2df9e`
     (heading C6-N15; seven pairs) appended to `Unused.lean` (lines 280–291 and 292–306, each `cmp`
     the old lines: identical). The rules paragraph is unchanged (Unused modules importing Unused
     modules have precedent, e.g. `PositiveOrder`, `Shear`).

  Focused builds (guarded wrapper, sequential): `Lib.Topology.MappingTorus.Basic
  Unused.Topology.MappingTorus.PositiveGenerator Unused.Topology.MappingTorus.CovariantTranslation
  Unused.Center.Native.Complex.SignedAnnulus Unused.Center.Native.Complex.InitialDiscrepancy`:
  `Build completed successfully (9163 jobs).`; then the roots and audits (below).
- `70b8d717` docs(reports): drop a duplicated line of the C6 progress file — item 6
  (`Lib/reports/complex-C6/PROGRESS.md:131`, the second of two consecutive `- Blocked: nothing.`).
- This receipt, with cross-references under C6-N12/C6-N13 above, in the C5 receipt and the two
  PROGRESS files — item 7.

### Line counts (`1cc2df9e` → head)

| File | Before | After |
|---|---:|---:|
| `Lib/Topology/MappingTorus/Basic.lean` | 767 | 670 |
| `Lib/Topology/MappingTorus/CovariantTranslation.lean` | 171 | — |
| `Center/Native/Complex/SignedAnnulus.lean` | 295 | — |
| `Unused/Topology/MappingTorus/PositiveGenerator.lean` | — | 125 (29 header + 96 moved) |
| `Unused/Topology/MappingTorus/CovariantTranslation.lean` | — | 171 |
| `Unused/Center/Native/Complex/SignedAnnulus.lean` | — | 296 |
| `Unused/Center/Native/Complex/InitialDiscrepancy.lean` | 168 | 168 |
| `Lib.lean` / `Center.lean` | 1001 / 244 | 1000 / 243 |
| `Lib/AxiomAudit.lean` / `Center/Proof/AxiomAudit.lean` | 17276 / 5815 | 17264 / 5799 |
| `Unused.lean` | 259 | 306 |
| `Lib/reports/complex-C6/PROGRESS.md` | 131 | 130 (before this receipt's update) |

Active mathematical source leaving `Lib`/`Center`: 96 + 171 + 295 = **562 lines** (plus Basic's
blank separator), all in `Unused`; 24 audit lines and 3 headings moved; 3 root/audit imports removed.

### Final gate (head `70b8d717`; the docs commit changes no Lean file)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10219 jobs).`; 10202 `depends on axioms` reports, each within
  `[propext, Classical.choice, Quot.sound]` (parsed across wrapped lines); no `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9763 jobs).`
  (9764 before: `S6` imports `Lib`, which no longer contains `CovariantTranslation`).
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation (`--include='*.lean'`): `Lib` → `Shared|Hopf|Center|W4W1` 0; `Shared` → `Hopf|Center` 0;
  `Center` → `Hopf` 0; `Center` → `W4W1` **0**; files outside `Unused/`, `Unused.lean` importing
  `Unused`: 0; references to the old module paths outside `Unused`: 0; old source paths absent.
- No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added; `git diff --check 1cc2df9e HEAD`:
  clean.

### Closure lines (`scripts/closure_count.lean`; total / `Hopf` / `Shared.Proof.LCP` / `Unused`)

- `Center.Native.mathoverflow_1973_of_native`: **103200 / 0 / 0 / 0** (unchanged).
- `Center.Native.mathoverflow_1973_of_native_realization`: **118940 / 0 / 0 / 0** — unchanged, as an
  archive move must leave it (no retired constant was in the closure; 25 constants of `Basic`,
  none from its moved block).
- `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`: **85721 / 0 / 0 / 0** (unchanged).

### Open

Nothing for this packet. The owner items carried by the amendment (direct annular descent, all-+1
chart signs, homology-only endpoint, one fan) are untouched.

## Puncture-compatibility packet — 2026-11-09

Seat `seat/stage6-complex-C5-C6-puncture` (Claude Opus 5.5, effort high) from `a3544ccf`. Contracts
verified before editing (SHA-256): C6 ledger
`3e818bed34ce97db60c3f5b716f5f800c33036c98b0903e58cad971cdb5a0bdf` (record N11), C5 ledger
`fc226c86b6dabb074216e3573645f6bfe739a4119f55c379230edfa74909365f` (record N22); `git rev-parse HEAD`
= `a3544ccf49db65ce1bef3a8e7f45737d5840d259`. Worklist: §5 of
`~/s6-notes/S6-W1-W4/COMPLEX_C5_C6_PUNCTURE_AMENDMENT_RECEIPT.md`, in order. Boundary 1 (C5 N22,
`3582aadb`) is receipted in `Lib/reports/complex-C5/COMPLEX-C5-STAGE6.md`, section of the same name.
No edit under `Hopf/`, `Shared/`, `W4W1/`, `Lib/` (Lean); no ledger edit; no registered hypothesis.

### Boundary 2 — C6 N11 (`21933f81`)

- `Center/Native/Complex/MarkedAttachment.lean`: `initialPunctureComparison` is the one choice
  `Classical.choice (native_filled_comparison_puncture_exists c hc)`; `initialComparison c hc :=
  (initialPunctureComparison c hc).val`; `initialComparison_punctureCompatible :=
  (initialPunctureComparison c hc).property`. `initialAttachment` and `initialAttachment_eq` are
  byte-unchanged. The weak `native_filled_comparison_exists` is no longer consumed here.
- Forgetful equation `initialComparison c hc = (initialPunctureComparison c hc).val := rfl` checked as
  an `example` in `Center/Proof/AxiomAudit.lean` (C6-N11 block) and in a separate importer.
- Audit: pairs for `initialPunctureComparison` and `initialComparison_punctureCompatible` added to the
  C6-N11 block.
- Focused check: `lake.sh build Center.Native.Complex.MarkedAttachment` — `Build completed
  successfully (9154 jobs).`
- `#check` agrees with the record's five certificates (`initialPunctureComparison : (c : ℂ) → (hc :
  AdmissibleConstant c) → { D // D.attachment.filling.PunctureCompatible }`; the other four as
  recorded, the three old ones with their old types).
- Axioms: all five outputs `[propext, Classical.choice, Quot.sound]`.

### Boundary 3 — consumer rebuild (no source change; this receipt commit)

Fresh census `git grep -n -w initialComparison -- '*.lean'` agrees with the amendment receipt §4:
`MarkedAttachment.lean` (provider, `initialAttachment`, `initialAttachment_eq`, and now
`initialComparison_punctureCompatible`), `AnalyticCenterData.lean:40,46,47`
(`constructedAnalyticCenterData`, `constructedAnalyticCenterData_atlases`), the audit. The rebuilt
consumers keep their public types with no edit: `RestrictedComparisonSpec`, `restrictedComparison_exists`,
`comparisonAnalyticCenterData`, `comparisonAnalyticCenterData_spec` (RestrictedComparison),
`constructedAnalyticCenterData`, `constructedAnalyticCenterData_atlases`, `selectedAnalyticCenterData`
(AnalyticCenterData), `constructedAnalyticRealization`, `nativeAnalyticRealization`
(NativeRealization). `lake.sh build Center.Native.Complex.RestrictedComparison
Center.Native.Complex.AnalyticCenterData Center.Native.Complex.NativeRealization` — `Build completed
successfully (9164 jobs).` (rebuilt `CuspFraming`, `CompletedCuspComparison`, `RestrictedComparison`,
`AnalyticCenterData`, `FixedCarrierAtlas`, `NativeRealization`). K9 N15 `datumComparison` is not
landed at this head; nothing to recheck.

### Final checks (head `21933f81`; the receipt commit changes no Lean file)

- `lake.sh build Lib Shared Center Unused Lib.AxiomAudit Center.Proof.AxiomAudit W4W1`:
  `Build completed successfully (10219 jobs).`; 10206 `depends on axioms` reports (10202 + the four
  new probes), each within `[propext, Classical.choice, Quot.sound]` (parsed across wrapped lines); no
  `sorryAx`.
- `lake.sh build Solution S6Shortcuts S6 Challenge`: `Build completed successfully (9763 jobs).`
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Isolation (`--include='*.lean'`): `Lib` → `Shared|Hopf|Center|W4W1` 0; `Shared` → `Hopf|Center` 0;
  `Center` → `Hopf` 0; `Center` → `W4W1` 0; `Unused` imported only inside `Unused/` and `Unused.lean`.
- No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added; `git diff --check a3544ccf HEAD`
  clean.

### Closure lines (`scripts/closure_count.lean` from `W4W1.NativeCircuit`; total / `Hopf` / `Shared.Proof.LCP` / `Unused`)

- `Center.Native.mathoverflow_1973_of_native_realization`: **118944 / 0 / 0 / 0** (118940 before).
- `Center.Native.Complex.FixedCarrier.nativeAnalyticRealization`: **85725 / 0 / 0 / 0** (85721 before).

The +4 is exact: the full closures were dumped at HEAD and, after temporarily restoring the four
`a3544ccf` sources and rebuilding `W4W1.NativeCircuit`, at the old sources (then restored and
rebuilt); the set difference, identical for both roots, is
`+ C5CorrectedFilling.PunctureCompatible`, `+ PunctureCompatible._proof_1`, `+ PunctureCompatible._proof_2`,
`+ C5CorrectedFilling.quotient` (the projection, first used by the predicate),
`+ native_filled_comparison_puncture_exists`, `+ initialPunctureComparison`,
`− native_filled_comparison_exists`, `− native_filled_comparison_at_radius` (the selection no longer
goes through the weak existence). The selection changes a value, not a type.

### Open

Nothing for this packet. K10 removability, the derived biholomorphisms and gluing evaluation consume
`initialComparison_punctureCompatible` in later packets.
