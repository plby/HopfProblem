# C2 exchange (amended LIB_HOLOMORPHIC_TORUS_FAMILIES): progress

Seat `exchange-complex-C2`, branch `seat/exchange-complex-C2`, base `center/native @ 991a9365`.
Frozen amended ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_TORUS_FAMILIES_LEDGER.md`
(SHA-256 `bcd4463a40dd24bb434f5d1d88dddf861407d7deded212995793c470d4d6466b`, verified at start).
Plan: ledger §5, boundaries A → B → C → D → E; retirement list §3; consumer census
`LIB_HOLOMORPHIC_TORUS_FAMILIES_AMENDMENT_CONSUMERS.md`; decomposition §3–§5 for proof recipes.

How to resume: read this file; build only through
`/home/goblin/seats/exchange-complex-C2/lake.sh` with the git env triple exported (helper
`/home/goblin/seats/exchange-complex-C2/scratch/b.sh <log> <modules…>` writes
`scratch/<log>.log` ending in `EXIT n`; always run it with `< /dev/null`). The C2 closure check is
`b.sh X Center.Native.Complex.AttachingInput Lib.Geometry.Complex.DiscreteFamily
Lib.Geometry.Complex.PeriodPlane.Alternating Lib.Geometry.Complex.AffineDifferential
Lib.Geometry.Complex.FlatBundle Lib.Geometry.Complex.Examples.NontrivialTorsor
Lib.Geometry.Complex.Surface.PeriodProjection Lib.Geometry.Complex.Examples.Shear
Lib.Geometry.Complex.MatrixInput`, plus `Unused Lib.AxiomAudit`.

Archive convention: retired declarations go verbatim, with their section/variable context, to
`Unused/Geometry/Complex/<same relative file>.lean` (ordinary imports of the Lib module, plus
other `Unused.Geometry.Complex.*` modules when an archived declaration uses another archived
one), registered in `Unused.lean`, with `#print axioms` lines at the end of the file (the
`cube3` pattern). Their `Lib/AxiomAudit.lean` probes are removed. Replaced proof fragments /
old representation blocks that cannot compile against the new primitive are kept verbatim as
`/- … -/` source text in the same Unused file, with a line saying where they came from (the
ledger §3 allows archive text that does not compile).

## Done

- Boundary A (common calculus and supplier reuse) — commit: see `git log` "(C2 exchange A)".
  `PeriodBasics` imports `Lib.Geometry.Complex.Atlas`/`Real`; `holomorphic_real_smooth` now
  assumes `ContDiff ℂ 1 f`; `contDiffAt_chartRep_of_contMDiffAt_hol` moved verbatim from
  `PeriodFamily` to `PeriodBasics`; new `holomorphic_inverse_chart` (proof of the old
  `holomorphic_local_inverse`). All uses of the eleven duplicates redirected to
  `ComplexManifold.{mem_contDiffGroupoid_iff, contMDiffAt_of_chartRep, contDiffOn_chartRep,
  real_contMDiffAt_of_chartRep, real_contDiffOn_chartRep, induced_real_isManifold,
  transport_biholomorph}` / N01 helpers; inline inverse chart of `rotationChart_exists`
  replaced by `holomorphic_inverse_chart` (old fragment kept as text in
  `Unused/Geometry/Complex/Surface/RotationChart.lean`). Archived (12):
  `continuous_fderiv_of_differentiable` (Unused PeriodBasics), `mem_contDiffGroupoid_iff_contDiffOn`
  (Unused PeriodFrame), `contMDiffAt_real_of_chartRep` (Unused PeriodChart),
  `contMDiffAt_hol_of_chartRep`, `contDiffOn_hol_chartRep`, `atlas_real_isManifold`,
  `real_chartRep_contDiffAt` (Unused PeriodFamily), `lift_openEmbedding_homeomorph_apply`,
  `transport_hol` (Unused Examples/Shear), `holomorphic_local_inverse`,
  `surface_contMDiffAt_of_chartRep`, `surface_chartRep_of_contMDiffAt` (Unused Surface/Quotient).
  Checks: C2 closure `EXIT 0`; `Unused Lib.AxiomAudit` `EXIT 0`, all new/archived axiom lines
  within [propext, Classical.choice, Quot.sound].

- Boundary B (quotient primitive) — commit: see `git log` "(C2 exchange B)".
  `real_bijective_kernel_period` (PeriodPlane; proof = old `ker_transverse` + `ker_finrank`);
  `HolomorphicPeriodFamily.localFrame` → `localQuotient`; `frameAt`/`mem_frameAt_domain`
  chosen directly from `localQuotient` (moved before `frameChange`); new
  `injective_frame_localQuotient` (old `quotientFrame_exists` construction, `hd` instead of
  `P.finrank_eq`); `kernel_holomorphic` with `U = ⊤`; `QuotientMatrixInput`,
  `ofQuotientMatrices`, `ofQuotientMatrices_kernel` moved to PeriodFrame (new body via
  `real_bijective_kernel_period`); `fibreAtlas_id_hol`, `period_choice_independent` moved to
  PeriodFamily (explicit `a R` kept; `holComp`/`contDiffOn_complex_of_real` replaced by an
  explicit `@ContMDiff.comp` and a constant-derivative argument, since those helpers live in
  later files); `vectorAtlas_unique` lost `hp`; `normalized_frame_exists` takes
  `frameAt P b₀`; `pair` (rank by the injective doubled subtype map, quotient by
  `L × L`); `pullbackFamily` composes quotient matrices. MatrixInput is now an import facade.
  Archived compiling: `graphPlane`, `graphPlane_mem`, `graphPlane_unique`, `period_graph_open`
  (Unused PeriodPlane), `HolomorphicPeriodFamily.finrank_eq` (Unused PeriodFrame),
  `ker_transverse`, `ker_finrank`, `kernel_localFrame` (Unused MatrixInput). Archived as text
  (use the old field): `quotientFrame_exists`, `pair_localFrame`, old structure, old
  `frameAt`, old bodies of `kernel_holomorphic`, `normalized_frame_exists`,
  `ofQuotientMatrices`, `pair`, `pullbackFamily`.
  Checks: C2 closure `EXIT 0`; `Unused Lib.AxiomAudit Center.Native.Complex.ClosedCenter
  Center.Proof.AxiomAudit` `EXIT 0`, axiom lines within [propext, Classical.choice, Quot.sound].

- Boundary C (literal fibre quotient) — commit: see `git log` "(C2 exchange C)".
  `fibre_translation_holomorphic`, literal `fibreTorusAtlas` (quotientAtlas of `fibreAtlas P b`
  under `Λ`-translations, ledger body), `fibreTorusAtlas_quotient` (rfl),
  `fibreTorus_cover_holomorphic`, `HolomorphicPeriodFamily.pair_plane` (rfl). Torus section
  (`torusAtlas` … `lattice_chart_transition`) and `frameLattice`/`frameLattice_discrete` lost
  `[T2Space B] [SecondCountableTopology B] [IsZLattice ℝ Λ]`; `torus_projection`,
  `torus_fibres`, `fibre_uniformization` keep their full signatures. `fibre_uniformization`
  reproved by covering descent (quotient equivalence of `χ = L_b`, lifts `χ`, `χ⁻¹`
  holomorphic in the fibre chart via the frame change); `torus_fibres`: inclusion by
  `quotient_hol_iff`, group laws through the uniformization at `frameAt P b` (so the
  uniformization section now precedes `torus_projection`; recorded proof-route note: the
  decomposition suggests the product covering for the sum — the uniformization route uses
  only N08 outputs). `fibre_affine_hol` reproved by descent (`fibreLinear` + constant in the
  fibre charts). `torusAffine_hol`, `affine_torus_holomorphic`, `affine_torus_biholomorphic`
  lost base separation and `IsZLattice` binders. Archived compiling: `map_discreteTopology`,
  `quotientHomeomorph`, `_add`, `_neg` (Unused TorusFamily); as text: old `fibreTorusAtlas`,
  old proofs of `torus_fibres`, `fibre_uniformization` (Unused TorusFamily),
  `fibre_affine_hol` (Unused AffineTorsor). Checks: C2 closure + ClosedCenter `EXIT 0`;
  `Unused Lib.AxiomAudit Center.Proof.AxiomAudit` `EXIT 0`.

- Boundary D (binder cleanup, anchored geometry) — commit: see `git log` "(C2 exchange D)".
  Interface corrections found by the §2 check: `frameAt` and `HolomorphicPeriodFamily.pair`
  restated with their recorded explicit binders (all four finite-dimensionality instances; a
  definition does not pick up `include`d variables). Separation binders removed from the
  sections of `periodChart_transition`/`normalized_frame_exists`, `fibreJ_smooth`,
  `constant_section_coordinates`, `affineSection_frame_independent`, `pullbackFamily(_plane)`,
  the fibre-product section (also `[IsZLattice ℝ Λ]`); `ContinuousConstSMul` premises removed
  from `properlyDiscontinuous_of_compact_preimage`; `omit fdE fdF` on the four complexify
  lemmas and `omit fdW fdF` on the two affineTranslation lemmas (call sites without
  `(E := E) (F := F)` / `(W := W) (F := F)`). Shear clause (5) now uses `mfderiv id` between
  the standard and shear structures (proof: both differentials are the constant real-linear
  maps `S`, `T`, via `unfold mfderiv` and `simp only [mdifferentiableAt_iff]`, then the old
  computation). New: `pairsAtlas_fst_hol`, `pairsAtlas_snd_hol` (affine_hol_iff with the
  projection and the zero section, descended twice), `descendedFibre_inclusion_hol`,
  `affineSelfPairs_fst_hol`, `affineSelfPairs_snd_hol`, `pullbackTorusHomeomorph_mk`,
  `pullbackTorus_biholomorphic` (the old `torus_base_change` statement and proof),
  new `torus_base_change` (descent of `vector_base_change`, now placed before it),
  `pullbackTotal_fst_hol`, `pullbackTotal_snd_hol`, `pullbackTotal_chart` (chart
  `h⁻¹ ≫ l ≫ periodChart` of the pulled-back frame; maximal-atlas membership by
  `mem_maximalAtlas_of_contMDiffOn`). Archived as text: old `torus_base_change`
  (Unused BaseChange), old `shearAtlas_counterexample` (Unused Examples/Shear).
  Checks: C2 closure + ClosedCenter `EXIT 0`; `Unused Lib.AxiomAudit Center.Proof.AxiomAudit`
  `EXIT 0`; §2 interface check: all D items match (only E items and the harness artifact
  `base_coordinate_change` left — its production type equals the recorded `∀`-type; the
  harness adds the section's included instances to a `∀`-form statement).

- Boundary E (alternating bridge, native closure, final checks) — commit `3d89cc88` plus the
  receipt commit. Interface re-run: 278/279 equal, the 279th (`base_coordinate_change`) a
  harness artefact checked separately. All standing checks green; receipt section
  "Exchange 2026-10-23" in `COMPLEX-C2-STAGE6.md`.

## Next

Nothing: all five boundaries done. Coordinator merge and the C3–C6 supplier refresh remain.

## RETURNs

None.

## Review fixes (2026-10-23)

Fixes from the independent review `exchange-complex-C2-FABLE-REVIEW.md` (MERGEABLE WITH FIXES),
one commit per item, in this order:

1. Finding 1 — AxiomAudit probes for ten Lib §2 outputs — done (`lake.sh build Lib.AxiomAudit` EXIT 0;
   nine `[propext, Classical.choice, Quot.sound]`, `fibreTranslation` `[propext, Quot.sound]`)
2. Finding 2 — stale phrase in the `vectorAtlas_unique` docstring — done (now "with holomorphic fibre
   inclusions and constant sections"; `lake.sh build Lib.Geometry.Complex.PeriodFamily` green)
3. Finding 7 — archived declaration names in the Unused Shear header — done (`lake.sh build Unused` green)
4. Finding 3 — archived `shearAtlas_counterexample` text made verbatim to 991a9365 — done (comment-text block,
   not compiled; now byte-identical to `991a9365:Lib/Geometry/Complex/Examples/Shear.lean` lines
   121–196, i.e. the `transport_hol` proof; `lake.sh build Unused` green)
5. Finding 5 — receipt archive table: old `torus_base_change` text redundant — done
6. Receipt "Review fixes" paragraph; this section marked complete — done

State: complete.
