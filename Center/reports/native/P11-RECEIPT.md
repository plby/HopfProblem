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

none yet.

## Agreement theorems (stage 3)

none yet.

## Open identification pieces (stage 1)

P11a (`ZeroIdentification.openCenter`), P11b (`ZeroIdentification.cap`); see stage 1 above and
`Center/Native/PLACEHOLDERS.md`.

## Seat notes

- The brief's wrapper pinned the build to cores `20-27` on a 20-core host; the coordinator
  corrected the pin to `0-7` before any build ran.
