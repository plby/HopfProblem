# C2 — Stage 6 receipt: holomorphic torus families

Models: Claude Opus 5.5, effort high (this seat for C2-N05 … C2-N30; N01–N04 by the earlier seat
agent recorded in `PROGRESS.md`). Date: 2026-10-22.

Worktree `/home/goblin/hopf-stage6-complex-C2`, branch `seat/stage6-complex-C2`. Base: merge-base
with `center/native` = `a176d42d`; head at the start of this seat's run `8a153814` (C2-N04);
head at the end of the packet `210c9578` (C2-N30). Ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_LEDGER.md`, SHA-256
`c3d07f34e188868c2c6021ecfe19f7f2875b6814cdcf5d3b855757d78b4f8604` (frozen). Toolchain Lean
v4.33.0, Lake 5, through `/home/goblin/seats/stage6-complex-C2/lake.sh` with `taskset -c 0-7`.
Proof notes per boundary: `PROGRESS.md` (Done section) next to this file.

## Boundaries

Focused-check and axiom lines re-run on the final head (`#print axioms` of every public output
listed in the boundary's probe file).

### C2-N01 — `Lib.Geometry.Complex.PeriodBasics`

- commit: `60a9fc67`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodBasics` → `Build completed successfully (8707 jobs).`
- axioms (12 names): 12 axioms: [propext, Classical.choice, Quot.sound]

### C2-N02 — `Lib.Geometry.Complex.PeriodPlane`

- commit: `d9be6461`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodPlane` → `Build completed successfully (8708 jobs).`
- axioms (25 names): 25 axioms: [propext, Classical.choice, Quot.sound]

### C2-N03 — `Lib.Geometry.Complex.PeriodFrame`

- commit: `5248b9d6`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodFrame` → `Build completed successfully (8709 jobs).`
- axioms (25 names): 25 axioms: [propext, Classical.choice, Quot.sound]

### C2-N04 — `Lib.Geometry.Complex.PeriodChart`

- commit: `8a153814`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodChart` → `Build completed successfully (8710 jobs).`
- axioms (19 names): 19 axioms: [propext, Classical.choice, Quot.sound]

### C2-N05 — `Lib.Geometry.Complex.PeriodFamily`

- commit: `bca99016`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodFamily` → `Build completed successfully (8711 jobs).`
- axioms (10 names): 10 axioms: [propext, Classical.choice, Quot.sound]

### C2-N06 — `Lib.Geometry.Complex.PeriodFamily`

- commit: `04afab04`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodFamily` → `Build completed successfully (8711 jobs).`
- axioms (3 names): 3 axioms: [propext, Classical.choice, Quot.sound]

### C2-N07 — `Lib.Geometry.Complex.PeriodQuotient`

- commit: `dbd564b6`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodQuotient` → `Build completed successfully (8713 jobs).`
- axioms (6 names): 6 axioms: [propext, Classical.choice, Quot.sound]

### C2-N08 — `Lib.Geometry.Complex.TorusFamily`

- commit: `6d6b86d0`
- focused check: `lake.sh build Lib.Geometry.Complex.TorusFamily` → `Build completed successfully (8718 jobs).`
- axioms (14 names): 13 axioms: [propext, Classical.choice, Quot.sound];       1 axioms: [propext]

### C2-N09 — `Lib.Geometry.Complex.Examples.Shear`

- commit: `321ee0ff`
- focused check: `lake.sh build Lib.Geometry.Complex.Examples.Shear` → `Build completed successfully (8713 jobs).`
- axioms (4 names): 4 axioms: [propext, Classical.choice, Quot.sound]

### C2-N10 — `Lib.Geometry.Complex.LinearCovariance`

- commit: `f27d0ecb`
- focused check: `lake.sh build Lib.Geometry.Complex.LinearCovariance` → `Build completed successfully (8712 jobs).`
- axioms (5 names): 5 axioms: [propext, Classical.choice, Quot.sound]

### C2-N11 — `Lib.Geometry.Complex.AffineSection`

- commit: `0aa4c7b7`
- focused check: `lake.sh build Lib.Geometry.Complex.AffineSection` → `Build completed successfully (8712 jobs).`
- axioms (5 names): 5 axioms: [propext, Classical.choice, Quot.sound]

### C2-N12 — `Lib.Geometry.Complex.AffineMap`

- commit: `b7a239bf`
- focused check: `lake.sh build Lib.Geometry.Complex.AffineMap` → `Build completed successfully (8721 jobs).`
- axioms (4 names): 4 axioms: [propext, Classical.choice, Quot.sound]

### C2-N13 — `Lib.Geometry.Complex.AffineAction`

- commit: `700a6683`
- focused check: `lake.sh build Lib.Geometry.Complex.AffineAction` → `Build completed successfully (8722 jobs).`
- axioms (22 names): 22 axioms: [propext, Classical.choice, Quot.sound]

### C2-N14 — `Lib.Geometry.Complex.TorusQuotient`

- commit: `f8b52874`
- focused check: `lake.sh build Lib.Geometry.Complex.TorusQuotient` → `Build completed successfully (8723 jobs).`
- axioms (2 names): 2 axioms: [propext, Classical.choice, Quot.sound]

### C2-N15 — `Lib.Topology.Covering.DiagonalQuotient`

- commit: `9450243f`
- focused check: `lake.sh build Lib.Topology.Covering.DiagonalQuotient` → `Build completed successfully (8706 jobs).`
- axioms (4 names): 2 axioms: [propext, Classical.choice, Quot.sound];       2 axioms: [propext, Quot.sound]

### C2-N16 — `Lib.Geometry.Complex.Surface.RotationChart`

- commit: `365f8370`
- focused check: `lake.sh build Lib.Geometry.Complex.Surface.RotationChart` → `Build completed successfully (8715 jobs).`
- axioms (26 names): 26 axioms: [propext, Classical.choice, Quot.sound]

### C2-N17 — `Lib.Geometry.Complex.Surface.Quotient`

- commit: `56531ce3`
- focused check: `lake.sh build Lib.Geometry.Complex.Surface.Quotient` → `Build completed successfully (8716 jobs).`
- axioms (9 names): 9 axioms: [propext, Classical.choice, Quot.sound]

### C2-N18 — `Lib.Geometry.Complex.Surface.PeriodProjection`

- commit: `42ba8167`
- focused check: `lake.sh build Lib.Geometry.Complex.Surface.PeriodProjection` → `Build completed successfully (8732 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]

### C2-N19 — `Lib.Geometry.Complex.AffineTorsor`

- commit: `0efb915d`
- focused check: `lake.sh build Lib.Geometry.Complex.AffineTorsor` → `Build completed successfully (8725 jobs).`
- axioms (26 names): 26 axioms: [propext, Classical.choice, Quot.sound]

### C2-N20 — `Lib.Geometry.Complex.TorsorSection`

- commit: `d6ec274e`
- focused check: `lake.sh build Lib.Geometry.Complex.TorsorSection` → `Build completed successfully (8726 jobs).`
- axioms (8 names): 8 axioms: [propext, Classical.choice, Quot.sound]

### C2-N21 — `Lib.Geometry.Complex.Examples.NontrivialTorsor`

- commit: `62cbd819`
- focused check: `lake.sh build Lib.Geometry.Complex.Examples.NontrivialTorsor` → `Build completed successfully (8727 jobs).`
- axioms (14 names): 14 axioms: [propext, Classical.choice, Quot.sound]

### C2-N22 — `Lib.Geometry.Complex.BaseChange`

- commit: `748b36d9`
- focused check: `lake.sh build Lib.Geometry.Complex.BaseChange` → `Build completed successfully (8723 jobs).`
- axioms (11 names): 11 axioms: [propext, Classical.choice, Quot.sound]

### C2-N23 — `Lib.Geometry.Complex.FlatBundle`

- commit: `824eb926`
- focused check: `lake.sh build Lib.Geometry.Complex.FlatBundle` → `Build completed successfully (8724 jobs).`
- axioms (20 names): 20 axioms: [propext, Classical.choice, Quot.sound]

### C2-N24 — `Lib.Geometry.Complex.AffineDifferential`

- commit: `ea042a44`
- focused check: `lake.sh build Lib.Geometry.Complex.AffineDifferential` → `Build completed successfully (8713 jobs).`
- axioms (8 names): 8 axioms: [propext, Classical.choice, Quot.sound]

### C2-N25 — `Lib.Geometry.Complex.PeriodPlane.Alternating`

- commit: `c352f9b9`
- focused check: `lake.sh build Lib.Geometry.Complex.PeriodPlane.Alternating` → `Build completed successfully (8711 jobs).`
- axioms (18 names): 18 axioms: [propext, Classical.choice, Quot.sound]

### C2-N26 — `Lib.Geometry.Complex.MatrixInput`

- commit: `b0c9275a`
- focused check: `lake.sh build Lib.Geometry.Complex.MatrixInput` → `Build completed successfully (8739 jobs).`
- axioms (12 names): 12 axioms: [propext, Classical.choice, Quot.sound]

### C2-N27 — `Center.Native.Complex.PeriodInput`

- commit: `8bf274e8`
- focused check: `lake.sh build Center.Native.Complex.PeriodInput` → `Build completed successfully (9036 jobs).`
- axioms (12 names): 12 axioms: [propext, Classical.choice, Quot.sound]

### C2-N28 — `Center.Native.Complex.PeriodFamily`

- commit: `96b495ed`
- focused check: `lake.sh build Center.Native.Complex.PeriodFamily` → `Build completed successfully (9037 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]

### C2-N29 — `Center.Native.Complex.AttachingInput`

- commit: `ebc8a791`
- focused check: `lake.sh build Center.Native.Complex.AttachingInput` → `Build completed successfully (9038 jobs).`
- axioms (7 names): 7 axioms: [propext, Classical.choice, Quot.sound]

### C2-N30 — `Lib.Geometry.Complex.DiscreteFamily`

- commit: `210c9578`
- focused check: `lake.sh build Lib.Geometry.Complex.DiscreteFamily` → `Build completed successfully (8719 jobs).`
- axioms (6 names): 6 axioms: [propext, Classical.choice, Quot.sound]

Notes: N08 has one output depending on `[propext]` only and N15 two on `[propext, Quot.sound]`;
all within the allowed set. N26: 12 of 13 recorded outputs (see Returns).

## Returns

- RETURN Stage 5 — C2-N26 `ComplexGeometry.matrix_input_equivalence`. The recorded
  `∃ D : QuotientMatrixInput (F := F) a R, …` leaves the universe of `QuotientMatrixInput.Index`
  unconstrained; Lean generalizes it to a fresh universe parameter, so the elaborated statement
  asks for matrix input indexed in every universe, including universes below that of `B` (only
  `[TopologicalSpace B]` in the section). The frame construction gives an index in `Type uB`
  (`ULift B`: domains and matrices of `frameAt P b`, `Q.kernel`, bijectivity from
  `frameRealEquiv`); this proof elaborated except for the universe. Proposed fix:
  `∃ D : QuotientMatrixInput.{uB} (F := F) a R, …` (or `.{max u uB}`). No recorded consumer.
- No other returns; no supplier waits (C1 suppliers present at the base).

## Standard checks (final head)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9873 jobs).`;
  audit `#print axioms` lines: 503 × `[propext, Classical.choice, Quot.sound]`, 8 × `[propext, Quot.sound]`,
  2 × `[propext]`, 0 `sorryAx`.
- chain `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9611 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps (`.lean` files): `Lib/` importing Shared/Hopf/Center/W4W1: none; `Shared/` importing
  Hopf/Center: none; `Center/` importing Hopf: none. The new FREE files name no project constant.

## Native-only closure

- `lake.sh env lean --run scripts/closure_count.lean Center.Native.Complex.AttachingInput Center.Native.Complex.closedRealization Shared.Proof.LCP`
  → `closure of Center.Native.Complex.closedRealization: 53580 constants, 0 from modules with prefix Shared.Proof.LCP`
- same with prefix `Hopf` → `… 53580 constants, 0 from modules with prefix Hopf`

## Review fixes (2026-10-22)

Model: Claude Opus 5.5 (fresh fix agent). Review:
`/home/goblin/s6-notes/review/stage6-complex-C2-FABLE-REVIEW.md` (final, 24 findings), verdict
MERGEABLE WITH FIXES; §5 lists 1, 3, 4, 5, 7, 9, 10 (the three FREE helpers out of the CHARGED
file), 23 as required before merge. Base for `git diff --check`: `8fff3645`. Ledger unchanged
(SHA-256 `c3d07f34…b8604` re-verified); no recorded signature, destination, visibility or import
line changed. Lean commit: `53466a45`.

- Finding 1 (N09). `shearAtlas` (Lib/Geometry/Complex/Examples/Shear.lean:98) is the transport
  along `conjugateShear.symm`, so its chart is `conjugateShear` = P019's `F`. In
  `shearAtlas_counterexample` (:123) `hDf : Hol shearAtlas self conjugateShear` and
  `hDs : Hol self shearAtlas conjugateShear.symm` (:134–135) swapped roles; clauses (1)–(4) are
  proved through `F` resp. `F⁻¹` with the `conj` signs flipped (fibre inclusion via
  `w ↦ (z, w + z̄)`, translation as `F⁻¹ ∘ τ_t ∘ F`, the constant section gives `z ↦ (z, z̄)`).
  Clause (5) unchanged; it now describes this structure. Module docstring corrected (:12–17).
  Recorded types of `conjugateShear`, `conjugateShear_apply`, `shearAtlas`,
  `shearAtlas_counterexample` unchanged (probe diff empty).
- Finding 3. No Lean change: `orbitProjection_mk`, `orbit_fibre_homeomorph`
  (Lib/Geometry/Complex/Surface/PeriodProjection.lean) and `base_coordinate_change`
  (Lib/Geometry/Complex/BaseChange.lean) keep the more general statements; filed as a Stage-5
  return (drop the unused binders from the three records).
- Finding 4 (N24). `omit fdE fdV fdW fdF in` on `smooth_continuous` (AffineDifferential.lean:64)
  and `affineTranslation` (:71). Elaborated types now equal the ledger's sorry-bodied block
  (checked by elaborating the ledger N24 block against `Lib.Geometry.Complex.AffineSection`):
  `affineTranslation` without `[FiniteDimensional ℂ E] [FiniteDimensional ℝ V]`,
  `translatedTensor` without `[FiniteDimensional ℂ E]`. These two are the only changes in the
  probe diff.
- Finding 5 (N08/N30). `fibreTranslation` and `fibre_isQuotientCoveringMap` moved verbatim from
  TorusFamily.lean to Lib/Geometry/Complex/PeriodQuotient.lean:155/:168 (imported by
  TorusFamily and DiscreteFamily; no import line changed). `discreteTranslation` /
  `discrete_isQuotientCoveringMap` deleted (not recorded N30 outputs); `discreteAtlas` (:87) and
  `discrete_projection` (:96) of DiscreteFamily.lean use `fibreTranslation D` and
  `fibre_isQuotientCoveringMap D (AddSubgroup.isAddQuotientCoveringMap_of_comm D …)`. Types of all
  six N30 outputs unchanged.
- Finding 7. Deleted: `fibreChart_apply` (PeriodFamily.lean), `frameRealMap_eq`
  (PeriodChart.lean), `quotientHomeomorph_mk`, `quotientHomeomorph_symm_mk` (TorusFamily.lean),
  `fibreLinear_apply` (AffineTorsor.lean), `square_smul_def` (Examples/NontrivialTorsor.lean). None
  was probed or referenced.
- Finding 9. Trailing blank lines removed from Center/Proof/AxiomAudit.lean;
  `git diff --check 8fff3645 HEAD` → no output.
- Finding 10 (the §5 part). `hol_modelChange` → Lib/Geometry/Complex/PeriodQuotient.lean:57 (first
  C2 file importing both `PeriodBasics` and C1's `Atlas`/`modelChange`); `hol_real_at`,
  `hol_real` → Lib/Geometry/Complex/PeriodFamily.lean:107/:123 (next to
  `contDiffAt_chartRep_of_contMDiffAt_hol`). Statements and proofs verbatim; full names now
  `ComplexGeometry.*` instead of `Center.Native.Complex.*` (they were not probed); call sites in
  Center/Native/Complex/PeriodFamily.lean resolve through `open ComplexGeometry`. The CHARGED file
  only lost content. Not done: the other general helpers of finding 10 (FlatBundle's submersion
  lemmas and `bundle_isProperMap`, AffineTorsor's `torus_t2_locallyCompact`/`slice_*`/`holComp`,
  PeriodProjection's `transition_differentiableAt`/`not_isSubmersionAt_of_hasFDerivAt_zero`):
  §5 does not require them; moving them to Lib/Geometry/Manifold or Lib/Topology would add import
  lines to the recorded N18/N19/N23 destinations, and the submersion lemmas use the N03 helper
  `mem_maximalAtlas_of_contMDiffOn`, so they belong with finding 6's import amendment.
- Finding 23. Docstring of `squareShift_mem` (Examples/NontrivialTorsor.lean:205) now states
  lattice membership; `square_smul_def` deleted (finding 7).

Stage-5 returns filed with the merge (no Lean change here): findings 2, 3, 6, 8, 12, 13, 15, 18,
19, 20, 22, and the N09 clause-(5) anchoring (state clause (5) through the atlas, e.g. `mfderiv` of
`id` between `shearAtlas` and the product structure). Findings 11, 21 are post-merge cleanup.

Verification. Every name probed in Lib/AxiomAudit.lean and Center/Proof/AxiomAudit.lean for this
packet (325 + 26 `#check @…` with `pp.universes`/`pp.piBinderTypes`) elaborated before and after
the fixes; the outputs differ only in the two N24 definitions above.

Standard checks on `53466a45`:

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9873 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9611 jobs).`;
  the only `sorry` warning is the sanctioned `Challenge.lean:42:8`.
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` →
  `Build completed successfully (9836 jobs).`; every `#print axioms` line within
  `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`.
- `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
- isolation greps: `Lib/` importing Shared/Hopf/Center/W4W1: 0 files; `Shared/` importing
  Hopf/Center: 0; `Center/` importing Hopf: 0. No `sorry`/`axiom`/`opaque`/`native_decide` in
  the changed files.
- closure: `closure of Center.Native.Complex.closedRealization: 53580 constants, 0 from modules with prefix Shared.Proof.LCP`;
  same with prefix `Hopf` → `… 53580 constants, 0 from modules with prefix Hopf`.
