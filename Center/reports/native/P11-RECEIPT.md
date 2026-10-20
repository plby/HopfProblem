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

## Moves (stage 2)

none yet.

## Agreement theorems (stage 3)

none yet.

## Open identification pieces (stage 1)

not yet analysed.

## Seat notes

- The brief's wrapper pinned the build to cores `20-27` on a 20-core host; the coordinator
  corrected the pin to `0-7` before any build ran.
