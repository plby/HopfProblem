# CF2 collapse formula — Stage 6 receipt

Branch `seat/stage6-cf2-collapse-formula` from `center/native` @
`05eeac1d5a0ab8077aa819de467176f308cffcf5`. Frozen ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_CF2_COLLAPSE_FORMULA_LEDGER.md`, sha256
`5ae7d7149f9ff5293038823edc70e2f1fdea1e1df7e155497c4973822051e03b`. The hash was verified at the
start and is unchanged at the end. Toolchain: Lean v4.33.0. Every Lake call went through
`/home/goblin/seats/stage6-cf2-collapse-formula/lake.sh`, under `taskset -c 0-7` and the
`safe.directory` environment.

The ledger's 44 `Geometry.Toric.A2` inputs are consumed as recorded (ruling (f)). Each boundary
was checked in the same way:

- the module was built;
- every recorded output was elaborated in the ledger block (namespace `CF2InterfaceCheck`) and its
  `#check` type compared with the real declaration;
- every output was probed with `#print axioms`.

Every new module is registered in `Lib.lean` / `Center.lean` and probed in `Lib/AxiomAudit.lean`
or `Center/Proof/AxiomAudit.lean`. All registrations are append-only.

## Boundaries

| Boundary | Node | Commit | File | Outputs | Types | Axioms |
|---|---|---|---|---|---|---|
| CF2-01 | N01 | retained | — | recorded names | elaborate as recorded | within the allowed set |
| CF2-02 | N02 | retained | — | recorded names | elaborate as recorded | within the allowed set |
| CF2-03 | N03 | `d9df05ba` | `Center/Native/CuspFibre/CollapseCoordinates.lean` | 1 | match | `[propext, Classical.choice, Quot.sound]` |
| CF2-04 | N04 | `999546d3` | `Lib/AlgebraicTopology/SingularHomology/Relative/Disconnected.lean` (module) | 3 | all match | `[propext, Classical.choice, Quot.sound]` |
| CF2-05 | N05 | `f95529cb` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` | 30 | all match | 30 × `[propext, Classical.choice, Quot.sound]` |
| CF2-06 | N06 | `2c2ea0a8` | `Lib/AlgebraicTopology/SingularHomology/GraphCylinder.lean` | 4 | all match | 4 × same |
| CF2-07 | N07 | `2b4a4bca` | `Center/Native/CuspFibre/CollapseSeparation.lean` | 7 | all match | 7 × same |
| CF2-08 | N08 | `157825a5` | `Center/Native/CuspFibre/CollapseEdges.lean` | 18 | all match | 18 × same |
| CF2-09 | N09 | `e5591856` | `Center/Native/CuspFibre/CollapsePeriods.lean` | 9 | all match | 9 × same |
| CF2-10 | N10 | `3028f310` | `Center/Native/CuspFibre/MixedCollapse.lean` | 12 | all match | 12 × same |
| CF2-11 | N11 | `269c7ed4` | `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean` | 21 | all match | 21 × same |
| CF2-12 | N12 | `b75bb65e` | `Center/Native/CuspFibre/PolygonClass.lean` | 9 | all match | 9 × same |
| CF2-13 | N13 | retained | — | recorded names | elaborate as recorded | within the allowed set |
| CF2-14 | N14 | `3a6c866f` | `Center/Native/CuspFibre/CollapseFormula.lean` | 1 | match | 1 × same |
| CF2-15 | N15 | `a7622efe` | `Center/Native/CuspFibre/IntegralSpecialization.lean` | 7 | all match | 7 × same |

Each focused check was `lake.sh build <module>`, which ended with `Build completed successfully`.
The progress record (`CF2-PROGRESS.md`) was also committed, in `31c658a5` and together with the
later boundaries.

## Proof notes

- **N05:** `polarMap_degree` uses the radial chart with `squareMap ∘ radialPoint = polarMap 1`,
  the boundary-circle homeomorphism and arctan lifts of the edges.
- **N11:** two local classes are computed.
  - `positiveSquareClass_local` compares at `(2/3, 1/3)` with the sheared standard simplex (the
    two-triangle decomposition of the square), then applies radial-homotopy constancy.
  - `productTorusTopClass_local` uses a translated square, homotopy to the identity, and
    excision to the open square and the half-box sheet.
- **N12, plane class:** `polygonChain_positive_local` is a comparison with the fan of the hexagon
  (the six signed triangles `0, start_k, end_k`).
  - The τ-parametrized sides are homotopic to the linear sides in the punctured plane.
  - `H₂(ℝ²) = 0` then identifies the two classes at `0`.
  - At `(2/3, 1/3)` only the fan triangle of side 3 contributes, and it is the sheared standard
    simplex.
  - The class moves to `0` along a segment that avoids the hexagon boundary.
- **N12, base class:**
  - `polygonChain_base_local` writes `q_H = π ∘ G⁻¹ ∘ (X, Y)`, where `det G⁻¹ = 1/3`. The helper
    `torusLocal_of_lift` (the excision and sheet step of N11, for a lift to the plane) then
    applies, with uniqueness of the preimage of `π 0` from `two_le_hexGauge_hexInt`.
  - `polygonChain_baseClass` follows from `torus_local_injective` and
    `productTorusTopClass_local 0`.
- **N14:** `collapseMatrix_formula` decomposes `a` along the six coordinate classes:
  - the base and angular tori (N10);
  - the four mixed cycles (N10 `mixedCycle_collapse`);
  - `baseClass_coordinates` (N12) and `angular_two_killed` (N13).
- **N15:** the formula is transported along `nativeFibreEquiv` by functoriality. The first
  homology is projective by `fibreHomology_projective` transported along the same equivalence.

## Deviations (none changes a recorded statement)

- **Extra imports** beyond the ledger's lists, all to existing modules:
  - `Lib.AlgebraicTopology.SingularHomology.Relative.Support` (N05, N06; relative-cycle classes);
  - `Lib.AlgebraicTopology.Hurewicz.PrismOperator.TwoTriangles` (N11);
  - `Center.Native.CuspFibre.Geometry` (N12).
- **`hexagonIntoPlane` (N12):** the recorded definition carries no `[ModelHypotheses]`. Its
  continuity proof therefore uses the theorem `Center.Native.CuspFibre.nativeModelHypotheses`, for
  `continuous_lam`. The statement and the value are exactly as recorded.
- **N06 `mixed_cycle`:** the proof does not use `hgraph`, `hvertex`, `hsphere` or `hdistinct`. The
  frozen statement is kept and `linter.unusedVariables` is silenced for it.
- **N14 location:** written into `Center/Native/CuspFibre/CollapseFormula.lean` under the section
  comment `CF2 N14 — the collapse matrix formula`, with self-contained imports. The concurrent S3
  seat creates the same file, and its N17 hypothesis `CollapseFormula` is not defined here.
  Integration has to concatenate the two files.
- **Helpers:** public helper declarations were added in the CHARGED and FREE files, for example
  `torusLocal_of_lift`, `hexagonFan`, `baseLinear` and `torusH2_decomposition`. No recorded
  declaration was renamed or removed.

## Returns and waits

None. No node returned to Stage 5 or Stages 1–3, and no supplier wait.

## Standard checks (head `a7622efe` plus this receipt, sequential through `lake.sh`, 2026-10-22)

- Ledger hash at the end: `5ae7d7149f9ff5293038823edc70e2f1fdea1e1df7e155497c4973822051e03b` (unchanged).
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9900 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0,
  `Build completed successfully (9626 jobs).` (`Mathoverflow1973.mathoverflow_1973` depends on
  axioms `[propext, Classical.choice, Quot.sound]`; the only `sorry` warning is the sanctioned one
  in `Challenge.lean`, untouched.)
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit` — exit 0,
  `Build completed successfully (9870 jobs).`
- Audit re-elaboration (`lake.sh env lean <file>`): `Lib/AxiomAudit.lean` 5153 axiom lines,
  `Center/Proof/AxiomAudit.lean` 712, `W4W1/AxiomAudit.lean` 2657; exit 0, no errors,
  `sorryAx` 0 in each; the union of all reported axioms is `{propext, Classical.choice, Quot.sound}`.
- `python3 scripts/lib_stock_census.py --check` — exit 0, `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`--include='*.lean'`, `^import`): `Lib/` imports nothing of
  Shared/Hopf/Center/W4W1; `Shared/` nothing of Hopf/Center; `Center/` nothing of Hopf — all 0.
- Closure checks (`lake.sh env lean --run scripts/closure_count.lean Center.Native.CuspFibre.IntegralSpecialization Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates <prefix>`):
  - prefix `Shared.Proof.LCP` → `closure of Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates: 62447 constants, 0 from modules with prefix Shared.Proof.LCP`;
  - prefix `Hopf` → `62447 constants, 0 from modules with prefix Hopf`.
- No `sorry` / `axiom` / `opaque` / `native_decide` in any `.lean` file changed since `05eeac1d`
  (16 files). `Hopf/Proof`, `Shared/Proof`, `Challenge.lean` untouched
  (`git diff 05eeac1d..HEAD --stat -- Hopf/Proof Shared/Proof Challenge.lean` empty);
  `git diff --check` clean.

## Review fixes (2026-10-23, Claude Fable 5.1, effort high)

Findings of `/home/goblin/s6-notes/review/stage6-cf2-collapse-formula-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES). No recorded signature changed. F1 (three clashes with S3 in
`IntegralSpecialization.lean`) is left to integration as the review prescribes; §6 awaits the
owner.

- **F2 (done).** `Center/Native/CuspFibre/MixedCollapse.lean` no longer re-declares
  `Geometry.Toric.A2.baseMatrix` / `angularMatrix`; it imports
  `Lib.Geometry.Toric.A2.HomologySurjectivity` (extra import, recorded here) and rewrites with the
  landed `torusMatrixMap_baseMatrix` / `torusMatrixMap_angularMatrix` in place of the deleted
  local `baseIncl_eq_torusMatrixMap` / `angularIncl_eq_torusMatrixMap`. No file outside
  `MixedCollapse.lean` referred to the local copies (grep over `Lib/`, `Center/` and the S3
  worktree). `lake.sh build Center.Native.CuspFibre.IntegralSpecialization`: green.
- **F3 (recorded; Stage-5 amendment candidate, no change here).** N06 `mixed_cycle`
  (`Lib/AlgebraicTopology/SingularHomology/GraphCylinder.lean`) is proved from strictly fewer
  hypotheses than its frozen statement carries. Used by the proof: `ha` (the base chain is a
  cycle), `hstrip` (the edge formula `f (edge e t, y) = sphere e (polarMap 1 (t, θ_e y))`, which
  yields the equality of maps `f ∘ (edge e × id) = sphere e ∘ polarMap (θ_e v)` through
  `torusCharacter_loop` and `polarMap_eq_comp`), `hzero`/`hinfty` (the poles of every `sphere e`
  lie in `V`, so each pushed cylinder is a relative cycle mod `V`), `[DiscreteTopology V]` (only
  to supply `TotallyDisconnectedSpace V` to N04 `absoluteRelativeTwoEquiv`), and `polarMap_degree`
  through `sphere_cylinder_class`. Inert: `hgraph : IsFiniteGraph …`, `hvertex`, `hsphere`
  (embedding), `hdistinct`, `[Finite V]`, and the vertex indexing `vertex : Fin n → Γ`,
  `source`, `target` (edges may be `Path (src e) (tgt e)` for arbitrary `src tgt : E → Γ`). The
  review's sub-reviewer re-elaborated the proof with all of these deleted: no errors, no
  warnings; the `set_option linter.unusedVariables false in` before the theorem is the symptom.
  The frozen statement is kept here unchanged (it is true; it is weaker than what is proved).
  Proposed amendment of textbook P017 and of ledger N06: "Γ any space, V totally disconnected,
  `f = S_e ∘ Φ₁ ∘ (id × θ_e)` on each edge × T, poles of `S_e` in V"; then `IsFiniteGraph` and the
  `set_option` go.
  - *For the ledger.* Recorded outputs that exist only to feed the inert hypotheses (kept, as
    ledger outputs): N07 `doubleSphere_inclusion_embedding`, `doubleSphere_inclusion_poles_ne`
    (`CollapseSeparation.lean`); N08 `collapseBaseLift_formula`, `coordinateProjection_eq_iff`,
    `collapseBaseEdge_eq`, `collapseGraph_vertices_ne`, `collapseGraph_isFiniteGraph`
    (`CollapseEdges.lean`); N10 `collapseGraphCollapse_vertex` (`MixedCollapse.lean`); the Lib
    predicate `IsFiniteGraph` (N06). They become `Unused/` candidates once the amendment lands.
- **F5 (duplicates of Lib/Mathlib lemmas), one commit per file.**
  - `MixedCollapse.lean`: the local `torusMatrixMap_add` is deleted in favour of
    `PeriodTorusHigherHomology.torusMatrixMap_add` (`Torus.lean`); the alias
    `singularHomologyMap_torusMatrixMap_coordinateH1` is deleted, its rewrite sites use
    `singularHomologyMap_one` followed by `PeriodTorusHigherHomology.coordinateH1_matrix_natural`
    (the original is stated with `inducedHomology`).

## Final state

- **Branch head:** `seat/stage6-cf2-collapse-formula`, head after the receipt commit.
- **Boundaries:** N05–N12, N14 and N15 were implemented in this seat, in 10 boundary commits.
  N03/N04 come from the earlier run, and N01, N02 and N13 are retained.
- **Repository rules:**
  - nothing was pushed or merged;
  - `SEAT.md` is not committed;
  - scratch files live only under `/home/goblin/.claude/jobs/06995e68/tmp/cf2/`.
- **Agent:** Claude Opus 5.5, effort high (N12–N15 and the final checks in this run; N05–N11 in
  the preceding context of the same seat).
