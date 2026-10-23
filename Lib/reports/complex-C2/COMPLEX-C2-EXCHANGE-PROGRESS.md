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

## Next

- Boundary B (quotient primitive). Plan notes:
  * `real_bijective_kernel_period` in PeriodPlane (P036 pointwise algebra; old `ker_transverse`
    / `ker_finrank` in MatrixInput contain the mathematics).
  * `HolomorphicPeriodFamily.localFrame` → `localQuotient` (ledger N03 signature).
  * `injective_frame_localQuotient`: the old `quotientFrame_exists` proof (PeriodFrame) is the
    construction, with `hd` replacing `P.finrank_eq`, kernel = range M z.
  * `frameAt`/`mem_frameAt_domain` direct from localQuotient; `kernel_holomorphic` with U = B;
    `pair`, `pullbackFamily`; move `QuotientMatrixInput`/`ofQuotientMatrices(_kernel)` to
    PeriodFrame, `fibreAtlas_id_hol`/`period_choice_independent` to PeriodFamily;
    `normalized_frame_exists` uses `frameAt P b₀`; `vectorAtlas_unique` loses `hp`.
  * Archive: graphPlane ×4, finrank_eq, quotientFrame_exists, kernel_localFrame, ker_transverse,
    ker_finrank, pair_localFrame; old bodies of kernel_holomorphic, normalized_frame_exists,
    pullbackFamily, ofQuotientMatrices as text.

## RETURNs

None so far.
