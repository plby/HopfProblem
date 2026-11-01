# P11 — the analytic realization of the native zero center (seat `p11`, branch `seat/p11`)

Base: `center/native@1892542b`.  Measure: `scripts/closure_count.lean <Module> <constant> Hopf`
(constants in the transitive closure of the proof term that live in a module with prefix `Hopf`).

## Reference points (`center/native@1892542b`)

| constant | `Hopf.*` in closure |
|---|---|
| `Mathoverflow1973.mathoverflow_1973` (old proof) | 15,248 |
| `SixSphereComplexAtlas.threefoldHomeomorph` (old W1) | 14,852 |
| `SpecialPeriods.Threefold.space_isManifold` (old complex atlas) | 4,999 |
| `Center.Native.mathoverflow_1973_of_native` | 0 |

## Stage 0 — `W4W1/LegacyAnalyticRealization.lean`

`legacyAnalyticRealization (P : Placeholders) : AnalyticRealization P.closed`: the complex atlas
`CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold` of `CenterFamily.CenterSpace 0`
(model `ℂ × ComplexPlane₂`), transported along
`homeomorph P : CenterFamily.CenterSpace 0 ≃ₜ P.closed.Space 0`
(`CenterNativeComplexAtlas.homeomorph.trans (Classical.choice (native_w1_zero P)).symm`) by
`ManifoldAtlasTransport`, and rewritten on `EuclideanSpace ℂ (Fin 3)` by
`SpecialPeriods.Threefold.ModelChange` with `CenterNativeComplexAtlas.modelEquiv`.
`mathoverflow_1973_of_legacyRealization P := mathoverflow_1973_of_native P (legacyAnalyticRealization P)`.

| constant (module `W4W1.LegacyAnalyticRealization`) | total | `Hopf.*` | by module |
|---|---|---|---|
| `legacyAnalyticRealization` | 149,828 | 14,697 | BoundaryTopology 3,002; IntegralHomology 2,486; CuspFilling 2,300; PeriodConstruction 2,126; Specialization 1,416; LocalModels 1,408; AnalyticFillings 1,316; GlobalAssembly 491; FiniteCore 100; PresentedGroup.CentralTwist 31; Shortcuts 9; SectorRoots 5; TriangleNormalization 4; Hurewicz 3 |
| `mathoverflow_1973_of_legacyRealization` | 149,832 | 14,697 | the same |
| `CenterNativeComplexAtlas.homeomorph` (legacy W1 at zero) | 147,016 | 14,697 | the same |
| `CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold` (the complex atlas) | 91,518 | 5,078 | PeriodConstruction 2,116; AnalyticFillings 1,249; LocalModels 1,126; GlobalAssembly 355; Specialization 177; FiniteCore 20; BoundaryTopology 17; Shortcuts 9; SectorRoots 5; TriangleNormalization 4 |
| `CenterNativeComplexAtlas.modelEquiv` | 14,071 | 11 | AnalyticFillings 9; LocalModels 2 |

Reading: the closure of the inhabitant is the closure of the legacy `W1` homeomorphism (the
complex atlas is contained in it).  Stage 1 (the direct identification
`P.closed.Space 0 ≃ₜ CenterFamily.CenterSpace 0`) removes the legacy `W1`; what remains is then the
complex atlas (5,078) plus the cost of the identification.

Checks at the stage-0 commit: `lake build W4W1 W4W1.AxiomAudit` → `Build completed successfully (9649 jobs)`,
2,633 probes, every one within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

## Stage 1 — the identification without the sphere

`Lib/Topology/Gluing/OpenEmbedding.lean` gains the universal property of the gluing: `Glue.lift`,
`Glue.lift_injective`, `Glue.lift_surjective`, `Glue.continuous_lift`, `Glue.homeomorphOfLift`
(a continuous bijective lift from a compact gluing to a Hausdorff space is a homeomorphism).

`W4W1/LegacyZeroIdentification.lean`: `ZeroIdentification` (register P11a `openCenter`, P11b `cap`,
the agreement along the cusp end, the cover and the meeting condition);
`ZeroIdentification.homeomorph : toricCuspCap.Glued 0 ≃ₜ CenterFamily.CenterSpace 0` by the lift;
`ZeroIdentification.analyticRealization I P : AnalyticRealization P.closed`;
`ZeroIdentification.mathoverflow_1973 I P`.

| constant (module `W4W1.LegacyZeroIdentification`) | total | `Hopf.*` | by module |
|---|---|---|---|
| `ZeroIdentification` (the structure) | 93,175 | 4,959 | PeriodConstruction 2,116; AnalyticFillings 1,204; LocalModels 1,074; GlobalAssembly 333; Specialization 177; FiniteCore 20; BoundaryTopology 17; Shortcuts 9; SectorRoots 5; TriangleNormalization 4 |
| `ZeroIdentification.homeomorph` | 93,318 | 4,973 | PeriodConstruction 2,116; AnalyticFillings 1,213; LocalModels 1,075; GlobalAssembly 336; Specialization 178; FiniteCore 20; BoundaryTopology 17; Shortcuts 9; SectorRoots 5; TriangleNormalization 4 |
| `ZeroIdentification.analyticRealization` | 108,718 | 5,091 | PeriodConstruction 2,116; AnalyticFillings 1,258; LocalModels 1,126; GlobalAssembly 358; Specialization 178; FiniteCore 20; BoundaryTopology 17; Shortcuts 9; SectorRoots 5; TriangleNormalization 4 |
| `ZeroIdentification.mathoverflow_1973` | 132,164 | 5,091 | the same |

Reading: the legacy `W1` is gone from the conditional result; 4,959 of the 5,091 constants are the
*definition* of the old zero threefold (`CenterFamily.CenterSpace 0`: the base cover, the three kinds
of local pieces and their transitions), which the statement of the register itself needs; the
complex atlas adds 132.  Stage 2 therefore moves the definition of the old threefold together with
its atlas.

The first identification node is proved: `W4W1/CenterNativeBaseBridge.lean`,
`compactBaseHomeomorph : CompactBase ≃ₜ TriangleCompactifiedOrbitSpace` (cusp point to cusp point),
from `baseHomeomorph : BaseOrbifold ≃ₜ TriangleOrbitSpace`, induced by `z ↦ conjugator • z` with
`conjugator = (1/s)·[[0, -2w], [1, w]] ∈ SL(2, ℝ)`, `w = 1 + √2`, `s = √(2w)`:
`conjugator * ell₁ = generatorOneSL⁻¹ * conjugator`, `conjugator * ell₂ = -generatorTwoSL⁻¹ * conjugator`
(`conjugator_mul_ell₁`, `conjugator_mul_ell₂`), so the native action composed with the conjugator is
the old action of the flipped element (`conjugatedRep_eq`, `flip : Γ →* Γ` inverting both generators;
`Γ` and `SpecialPeriods.TriangleGroup` are the same free product `ℤ/3 * ℤ/4`).
Closure of `compactBaseHomeomorph`: 31,962 constants, 39 `Hopf.*` (all `PeriodConstruction`: the old
generators, their action and the orbit space).

Open identification pieces (registered, P11a/P11b): the open center against the old period family
plus elliptic fillings; the toric cap against the old analytic cusp filling.  Estimates in
`PLACEHOLDERS.md` (three to four and three to five seat-weeks).

Checks at the stage-1 commits: `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1 W4W1.AxiomAudit Lib.AxiomAudit`
→ `Build completed successfully (9726 jobs)`, 7,096 probes all within `[propext, Classical.choice, Quot.sound]`,
no `sorryAx`; then `lake build W4W1 W4W1.AxiomAudit` → `9651 jobs`; census `ratchet PASS: 38 <= baseline 1648`;
isolation greps empty.

## Moves (stage 2)

Method: the declaration-level closure of `ZeroIdentification.analyticRealization` restricted to
`Hopf.*` (4,124 parent declarations; `scripts/closure_decls.lean` and a per-declaration dependency
table), split per module with lean-agent-ide's `split_module` (every declaration unit either stays
or moves, context duplicated), the moved part to `Shared/Proof/` because the old proof uses all of
it and the native theorem the closure part; the kept part imports the moved part.  Declarations the
term closure does not see but the moved source names (`rfl` simp lemmas used by `simp`, coercion
and other instances) were forced along; they are listed per move in the receipts
`Center/reports/native/p11/<module>.json` (one JSON object per unit with its sha256).
Classification by history: every declaration of these ten modules predates the center work (the
modules were split from the monolithic `Solution.lean` at `e48fddef`, 2026-08-29, and every later
commit on them is a `Lib` extraction), so nothing goes to `Center/Proof/`.

| commit | from | to | units moved / kept |
|---|---|---|---|
| `f2dbe7d7` | `Hopf/Proof/FiniteCore.lean` | `Shared/Proof/LatticeMatrices.lean` | 17 / 60 |
| `46474a8a` | `Hopf/Proof/Shortcuts.lean` (whole) | `Shared/Proof/Shortcuts.lean` | 5 / 0 |
| `a95a5442` | `Hopf/Proof/LCP/LocalModels.lean` | `Shared/Proof/LCP/LocalModels.lean` | 790 / 206 |
| `6f48597f`, `ff27c175` | `Hopf/Proof/LCP/Specialization.lean` | `Shared/Proof/LCP/EllipticPeriods.lean` | 151 / 924 |
| `6e1e2781`, `15bbf6d0` | `Hopf/Proof/LCP/PeriodConstruction.lean` | `Shared/Proof/LCP/PeriodConstruction.lean` | 1761 / 9 |
| `8c30a66e` | `Hopf/Proof/Analysis/Complex/RiemannMapping/SectorRoots.lean` (whole) | `Shared/Proof/Analysis/Complex/RiemannMapping/CornerRoots.lean` | 5 / 0 |
| `8c30a66e` | `.../TriangleNormalization.lean` (whole) | `.../DiscTriangle.lean` | 4 / 0 |
| `0a46e627` | `Hopf/Proof/LCP/AnalyticFillings.lean` | `Shared/Proof/LCP/AnalyticFillings.lean` | 1013 / 53 |
| `4e767a9c` | `Hopf/Proof/LCP/GlobalAssembly.lean` | `Shared/Proof/LCP/GlobalAssembly.lean` | 286 / 110 |
| `fbf17585` | `Hopf/Proof/LCP/BoundaryTopology.lean` | `Shared/Proof/LCP/CuspSpecialData.lean` | 7 / 2180 |

Import rerouting in `Hopf/Proof`: `LocalModels` imports `Shared.Proof.Shortcuts` and keeps the
remainder of `FiniteCore` in the chain; `AnalyticFillings` imports the two corner modules from
`Shared`; every split module imports its moved part.  Nothing else in `Hopf/Proof` changed.

## Closure after the moves (stage 2, head `d7041733`)

| constant | total | `Hopf.*` |
|---|---|---|
| `W4W1.LegacyZeroIdentification.ZeroIdentification.analyticRealization` (conditional, before stage 3) | 108,718 | 1 (`Elliptic.discPower.congr_simp`, an auto-generated congruence lemma registered in the kept `Specialization`; not content) |
| `W4W1.CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold` | 91,518 | 1 (the same) |
| `W4W1.LegacyAnalyticRealization.legacyAnalyticRealization` (unconditional, through the six-sphere) | 149,836 | 9,589: BoundaryTopology 2,985; IntegralHomology 2,486; CuspFilling 2,300; Specialization 1,239; LocalModels 273; GlobalAssembly 128; FiniteCore 81; AnalyticFillings 56; CentralTwist 31; PeriodConstruction 7; Hurewicz 3 |
| `Mathoverflow1973.mathoverflow_1973` (old proof) | 127,068 | 9,752 (was 15,248) |
| `compactBaseHomeomorph` | 31,962 | 0 (was 39) |

## Stage 3 — the realization stated in `Center/Native/`

`Center/Native/AnalyticRealization.lean`: `closedCenter : ClosedCenter` (`P.closed = closedCenter` by
`rfl`), `LegacyThreefold := SpecialPeriods.Threefold.gluingData.Space` with `legacyThreefoldChartedSpace`
and `legacyThreefold_isManifold` (the holomorphic transitions `gluingData_transition_holomorphic` through
`Lib`'s `isManifold_of_contMDiffOn_transition`), `modelEquiv`, the register `ZeroIdentification`,
`ZeroIdentification.homeomorph : closedCenter.Space 0 ≃ₜ LegacyThreefold`,
`ZeroIdentification.analyticRealization I : AnalyticRealization closedCenter`.
`W4W1/NativeCircuit.lean`: `mathoverflow_1973_of_identification P I`.

| constant | total | `Hopf.*` |
|---|---|---|
| `Center.Native.ZeroIdentification` | 93,104 | 0 |
| `Center.Native.legacyThreefold_isManifold` | 91,231 | 0 |
| `Center.Native.ZeroIdentification.analyticRealization` | 93,801 | 0 |
| `Center.Native.mathoverflow_1973_of_identification` | 131,913 | 0 |
| `Center.Native.mathoverflow_1973_of_native` | 108,600 | 0 |
| `Center.Native.BaseAgreement.compactBaseHomeomorph` | 31,962 | 0 |

## Agreement theorems (stage 3)

- `Center/Native/BaseAgreement.lean` (moved from `W4W1/CenterNativeBaseBridge.lean`, imports now
  `Shared.Proof.LCP.PeriodConstruction`): `conjugator_mul_ell₁`, `conjugator_mul_ell₂`,
  `conjugatedRep_eq`, `baseHomeomorph : BaseOrbifold ≃ₜ TriangleOrbitSpace`,
  `compactBaseHomeomorph : CompactBase ≃ₜ TriangleCompactifiedOrbitSpace`, `compactBaseHomeomorph_cuspPoint`.
- `Center/Native/LatticeAgreement.lean`: `T₁_eq_legacy`, `T₂_eq_legacy`, `T₀_eq_legacy`, `A₁_eq_legacy`,
  `A₂_eq_legacy`, `M₀_eq_legacy`, `ε_eq_legacy`, `ε'_eq_legacy`, `B₀_eq_legacy` (by `decide`),
  `γ_eq_legacy` (`rfl`): the native lattice data are the old threefold's lattice matrices.
- No retirement: the old triangle group and lattice matrices are used by the definition of the old
  threefold in `Shared/`, which may not import `Center/`.

## Open identification pieces (stage 1)

P11a (`ZeroIdentification.openCenter`), P11b (`ZeroIdentification.cap`); see stage 1 above and
`Center/Native/PLACEHOLDERS.md`.

## Checks at the head (`f0488d50` and the receipt commit)

`lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9733 jobs)`,
411 probes within `[propext, Classical.choice, Quot.sound]`, no `sorryAx`;
`lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9490 jobs)`;
`lake build Lib.AxiomAudit Shared.Proof.AxiomAudit Unused W4W1.AxiomAudit S6.AxiomAudit` →
`Build completed successfully (9716 jobs)`, 6,886 probes within the three axioms, no `sorryAx`;
census `ratchet PASS: 38 <= baseline 1648`; isolation greps (`Lib` imports nothing of
`Shared/Hopf/Center/W4W1`, `Shared` nothing of `Hopf/Center/W4W1`, `Center` nothing of `Hopf/W4W1`) empty;
no `sorry`, `axiom`, `opaque`, `native_decide` in any file touched.

## Open items

- P11a, P11b (registered, `PLACEHOLDERS.md`): the two embeddings of `ZeroIdentification`.
- The unconditional inhabitant through the six-sphere keeps the legacy `W1` (9,589 `Hopf.*`).
- The old proof's `Hopf/Proof/LCP/{LocalModels,Specialization,PeriodConstruction,AnalyticFillings,
  GlobalAssembly,BoundaryTopology}.lean` and `FiniteCore.lean` are now the remainders (they import
  the moved parts); `Hopf/Proof/Shortcuts.lean` and the two corner modules are gone from `Hopf/`.
  `Hopf.Proof.LCP.CuspFilling` is untouched (0 of it in the closure).
- The tooling of the moves (the dependency table over `getUsedConstantsAsSet`, the driver around
  lean-agent-ide's `split_module.py`, the iteration forcing `rfl` simp lemmas and instances) lives
  in the seat directory `/home/goblin/seats/p11/scratch/` and is not in the repository.

## Seat notes

- The brief's wrapper pinned the build to cores `20-27` on a 20-core host; the coordinator
  corrected the pin to `0-7` before any build ran.

## 2026-11-01 (simplification packet 2)

`mathoverflow_1973_of_native_realization` now applies the canonical inhabitant
`Center.Native.Complex.FixedCarrier.nativeAnalyticRealization` (C6 N19; closure 118956 / 0 `Hopf` / 0
`Shared.Proof.LCP`); C5 N31 moved verbatim to `Unused/`. See
`Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Simplification packet 2 — 2026-11-01 (C, F)".

## 2026-11-02 (retirement packet)

C6 N22 `SphereApplication` (the `nativeSphere` wrappers) moved verbatim to
`Unused/Center/Native/Complex/`; the P11 register names only the W4W1 endpoint
`Center.Native.mathoverflow_1973_of_native_realization` on N19 (closure 118940 / 0 `Hopf` / 0
`Shared.Proof.LCP`); `Center/` imports nothing of `W4W1`. See
`Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Retirement packet — 2026-11-02 (N22, N15 layer, N28
visibility)".
