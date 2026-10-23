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

## Integration and review fixes (2026-10-23, integration seat, Claude Opus 5.5, effort high)

Brief `/home/goblin/seats/briefs/integrate-stage6-cf2.md`. Ledger sha256 re-verified
(`5ae7d714…51e03b`).

### Step 1 + 2: merge of center/native `991a9365` and F1 (one combined commit)

Merge (not rebase) of `center/native` @ `991a9365` (the S3 inward-push packet with its review fixes)
into the packet head `1c42e9df`; merge base `05eeac1d`. The merge and F1 are one commit because the
merged tree does not compile without F1 (S3's and CF2's `nativeDegreeTwoCollapse`,
`nativeDegreeTwoCollapse_map`, `nativeDegreeTwoCollapse_coordinates` clash).

- `Center.lean`, `Center/Proof/AxiomAudit.lean`, `Lib/AxiomAudit.lean`: append-only on both sides;
  resolved as "ours, then theirs without the non-blank lines already in ours" (drops the duplicate
  `import Center.Native.CuspFibre.CollapseFormula` and the duplicate audit lines of the three
  shared names). `Lib.lean` merged cleanly.
- `Center/Native/CuspFibre/CollapseFormula.lean` (add/add): one header, union of imports, S3's N17
  section `## The collapse formula hypothesis and its reductions` first, then CF2's section
  `## CF2 N14 — the collapse matrix formula`; the module docstring describes both.
- `Center/Native/CuspFibre/IntegralSpecialization.lean` (add/add): one header, union of imports,
  S3's section `## The integral specialization` first, then CF2's section
  `## CF2 N15 — the native degree-two collapse`.
- **F1.** CF2's three unconditional declarations are kept. S3's three `hCF2` versions are moved
  verbatim to `Unused/Center/Native/CuspFibre/IntegralSpecialization.lean` (registered in
  `Unused.lean`; `#print axioms` at the end of the file, as `Unused` does); the only change is the
  enclosing namespace `Center.Native.CuspFibre.OfCollapseFormula`, forced by the unconditional
  declarations of the same names. The `Unused` rules (`Unused.lean`, `Unused/README.md`) now allow a
  module of `Unused` to import the `Center` module its declarations came from.
  Archive list: `Center.Native.CuspFibre.OfCollapseFormula.nativeDegreeTwoCollapse`,
  `….nativeDegreeTwoCollapse_map`, `….nativeDegreeTwoCollapse_coordinates` (axioms: propext,
  Classical.choice, Quot.sound).
- **Discharge of `hCF2`.** Every S3 consumer that took `hCF2 : CollapseFormula` (or
  `NativeCollapseFormula`) only passed it on; the binder is dropped and the formula is supplied by
  CF2's `Geometry.Toric.A2.collapseMatrix_formula`, which inhabits the literal definition of
  `CollapseFormula` (used directly at the two `rw` sites: `DegreeTwoSpecialization`
  `collapse_pullback_coordinate`, `CupSections` `cupCollapseHomologySection_rightInverse`; the native
  ones get it through `letI := nativeModelHypotheses` already in their bodies). Names are kept.
  This seat implements the CF2 ledger §1 "Exact amended consumer inputs" (Inward N17, N18, N22–N25,
  Cusp N39) ahead of the Astra ledger amendment of the S3 ledger. `Geometry.Toric.A2.CollapseFormula`
  and `Center.Native.CuspFibre.NativeCollapseFormula` stay as definitions (the latter is used by the
  `Unused` versions); docstrings saying "under/assume the collapse formula" now say "by".

Discharged hypotheses (public declarations; in each, old = new with the binder):

| Declaration | old | new |
|---|---|---|
| `Geometry.Toric.A2.collapse_pullback_two` | `[ModelHypotheses] (hCF2 : CollapseFormula) (a : Hco W 2) : …` | `[ModelHypotheses] (a : Hco W 2) : …` |
| `Geometry.Toric.A2.collapse_pullback_two_range` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.collapse_pullback_two_inverse` | `[ModelHypotheses] (hCF2 : CollapseFormula) (x : Invariants 2) : …` | `[ModelHypotheses] (x : Invariants 2) : …` |
| `Geometry.Toric.A2.degreeTwoClassC_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.degreeTwoClassD_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupAC_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupBD_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupDC_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.higher_pullback_bijective` | `[ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) (hb : b=3 ∨ b=4) : …` | `[ModelHypotheses] (b : Fin 5) (hb : b=3 ∨ b=4) : …` |
| `Geometry.Toric.A2.cupHomologySectionThree_rightInverse` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupHomologySectionFour_rightInverse` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupHomologyThree_basis` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupHomologyFour_basis` | `[ModelHypotheses] (hCF2 : CollapseFormula) : …` | `[ModelHypotheses] : …` |
| `Geometry.Toric.A2.cupCollapseHomologySection_rightInverse` | `[ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) : …` | `[ModelHypotheses] (b : Fin 5) : …` |
| `Geometry.Toric.A2.specializationIso` | `[ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) : Hco W b.val ≃+ Invariants b` | `[ModelHypotheses] (b : Fin 5) : Hco W b.val ≃+ Invariants b` |
| `Geometry.Toric.A2.specializationIso_eq_pullback` | `[ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) (a : Hco W b.val) : (specializationIso hCF2 b a).val = …` | `[ModelHypotheses] (b : Fin 5) (a : Hco W b.val) : (specializationIso b a).val = …` |
| `Geometry.Toric.A2.specialization_dual_matrix` | `[ModelHypotheses] (hCF2 : CollapseFormula) (a : Hco W 2) : (specializationIso hCF2 2 a).val = …` | `[ModelHypotheses] (a : Hco W 2) : (specializationIso 2 a).val = …` |
| `Center.Native.CuspFibre.nativeSpecialization` | `(hCF2 : NativeCollapseFormula) (b : Fin 5) : Cohomology b.val ≃+ Invariants b` | `(b : Fin 5) : Cohomology b.val ≃+ Invariants b` |
| `Center.Native.CuspFibre.nativeSpecialization_pullback` | `(hCF2 : NativeCollapseFormula) (b : Fin 5) (a : Cohomology b.val) : (nativeSpecialization hCF2 b a).val = …` | `(b : Fin 5) (a : Cohomology b.val) : (nativeSpecialization b a).val = …` |

Private helpers with the same binder dropped: `collapse_pullback_coordinate`, `pullback_formula`,
`pullback_inverse` (DegreeTwoSpecialization); `hpull_C`, `hpull_D` (CupSpecialization);
`pairing_three`, `pairing_four`, `section_three`, `section_four` (CupSections);
`specialization_bijective` (IntegralSpecialization). The rest of each statement (`…`) is unchanged
byte for byte.

Build: `lake.sh build Center.Native.CuspFibre.IntegralSpecialization
Unused.Center.Native.CuspFibre.IntegralSpecialization` green (9267 jobs); `lake.sh build Center
Center.Proof.AxiomAudit` green (9562 jobs), every probe within [propext, Classical.choice,
Quot.sound], no `sorryAx`.

### Step 3: the remaining review fixes

No recorded signature (name, statement, file) changes; the recorded outputs are the 122 names of
ledger §3.

- **F5, `CollapseSeparation.lean`.** The helper `pair_discrete` is deleted: a two-point subspace of
  a Hausdorff space is discrete by instance search (Mathlib `Finite.instDiscreteTopology` with the
  `Finite` instance of a finite `insert`); `doubleEndpoints_discrete` and `fibreEndpoints_discrete`
  are `inferInstance`.
- **F5, `ProjectiveLineCylinder.lean` (N05), relative-class lemmas.** The verbatim copies
  `pairConnecting_relativeHomologyClass'` and `relativeHomologyClass_congr'` are deleted; the file
  imports `Lib.AlgebraicTopology.SingularHomology.Orientation.SimplexGenerator` (FREE Lib) and uses
  the originals `SimplexGenerator.pairConnecting_relativeHomologyClass` /
  `SimplexGenerator.relativeHomologyClass_congr`. Deviation from the researched plan (move the
  originals to `Relative/Support.lean`): that would rename two stock Lib declarations used by other
  lanes and add a `public import` of `CircleProduct` to a widely imported `module` file; the
  direct import removes the duplicates without either.
- **F5, contractibility instances.** New FREE module `Lib/Topology/Homotopy/UnitIntervalContractible.lean`
  (`module`, imports only Mathlib; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`) with
  `unitInterval.contractibleSpace` and `unitInterval.pi_contractibleSpace (ι)`. Deleted copies:
  `ProjectiveLineCylinder.contractibleSpace_unitInterval`, `ProjectiveLineCylinder.contractibleSpace_square`,
  `OrientedPolygon.contractibleSpace_square`, and the stock `unitInterval_contractibleSpace` of
  `SingularCochains/RelativeCup.lean`; the three files import the new module. No instance was used
  by name. (The merged audit files also get the missing blank line before S3's first section.)
- **F5, `singularHomologyMap_comp_apply'`.** The general functoriality lemma parked in the
  projective-line file (`SingularHomology.ProjectiveLineCylinder.singularHomologyMap_comp_apply'`,
  `g (f x) = (g ∘ f) x`) is deleted; `SingularHomology.singularHomologyMap_comp_apply`
  (`(g ∘ f) x = g (f x)`, the Mathlib orientation) now sits beside `singularHomologyMap_comp` in
  `Lib/AlgebraicTopology/SingularHomology/HomotopyInvariance.lean`. The rewrite sites in
  ProjectiveLineCylinder, GraphCylinder, MixedCollapse, CollapseFormula (CF2 N14) and
  IntegralSpecialization (CF2 N15) are flipped accordingly. `lake.sh build Lib Center` green.
- **F4, N05 over the landed ℙ¹.** `ProjectiveLineCylinder.lean` imports
  `Lib.Geometry.Toric.A2.ProjectiveLineHomology` directly (FREE Lib; no cycle). Recorded outputs keep
  their names and statements; their bodies are now the landed declarations: `lineTopology :=
  topologyCP 1`, `squareVector_ne_zero := Geometry.Toric.A2.squareVector_ne_zero`, `squareMap :=
  squareProjectiveLine`, `squareMap_cycle := squareProjectiveLine_cycle`, `positiveClass :=
  projectiveLineClass` (docstring names the P011 witness `lineDegree_projectiveLineClass`);
  `squareMap_boundary` is `squareProjectiveLine_boundary`, `mk_eq_mk_iff_minor` is derived from
  `projMk_eq_projMk_iff`. Deleted duplicate helpers: `continuous_mk` (→ `continuous_projMk`),
  `continuous_squareVector`, `squareGenLoop`, `squareMap_chain_eq_squareChain`,
  `abs_two_mul_sub_one` (→ `abs_two_mul_sub_one_le`) and the whole Hausdorff section
  (`hermitianCoordinates`, `normSq_add_pos`, `hermitianCoordinates_smul`, `lineCoordinates(_mk)`,
  `continuous_lineCoordinates`, `lineCoordinates_injective`, `t2Space_line`; `T2Space Line` is now
  the landed `t2Space_CP`). Not done (would change a recorded statement): stating `polarMap_degree`
  against `lineDegree`. `lake.sh build Lib Center` green.
- **F6, `CollapseEdges.lean` (N08).** Moved verbatim (names unchanged, namespace
  `Geometry.Toric.A2`) to `Lib/Geometry/Toric/A2/PolarSurface.lean`, new section "The sides
  `[t : 1 - t]` of the positive hexagon": `sidePoint`, `lineRatio_sidePoint`,
  `torusAct_curveNorthPt`, `torusAct_curveSouthPt_zero`, `sideRatio`, `sideRatio_denom_pos`,
  `sideRatio_nonneg`, `sideRatio_le_one`, `sideRatio_pos`, `sideRatio_lt_one`,
  `sideRatio_injective`. `coordinateProjection_eq_iff` moved to
  `Lib/AlgebraicTopology/SingularHomology/TorusCoordinates.lean` as
  `PeriodTorusHigherHomology.coordinateProjection_eq_iff`, generalised from `Fin 2` to `Fin n`. No new
  imports. Kept in the CHARGED file: the recorded `collapseCharacterRow`, `collapseCharacter`,
  `collapseCharacter_row` (recorded file), and `torusPhase_boundaryCharacter`,
  `torusAct_curveMap_sidePoint` (they name the recorded `collapseCharacter`). `lake.sh build Lib
  Center` green.
- **F6, `CollapsePeriods.lean` (N09).** `sum_thetaCharacter` moved verbatim to
  `Lib/Geometry/Toric/A2/GraphWinding.lean` (beside `thetaCharacter`, same name); `projection_trans`
  moved to `Lib/AlgebraicTopology/SingularHomology/TorusCoordinates.lean` as
  `PeriodTorusHigherHomology.coordinateProjection_trans`, generalised from `TB`/`Fin 2` to
  `ProductTorus n`. No new imports. `lake.sh build Lib Center` green.
- **F6, `MixedCollapse.lean` (N10).** The FREE source-coordinate lemmas `coordinates_product11_basis`,
  `productF_eq_addition`, `productF_crossProduct`, `coordinates_product11` moved verbatim (names
  unchanged) to the new Lib file `Lib/Geometry/Toric/A2/MixedCycleCoordinates.lean` (imports
  `Lib.Geometry.Toric.A2.HomologySurjectivity`, `Lib.AlgebraicTopology.SingularHomology.TorusExterior`,
  `Lib.AlgebraicTopology.SingularHomology.CrossProduct.Naturality`; registered in `Lib.lean`, probed
  in `Lib/AxiomAudit.lean`); `MixedCollapse.lean` imports it. Not `MixedCycles.lean` as the review
  suggests: `HomologySurjectivity` (home of `baseMatrix`) imports `MixedCycles`, so that would be an
  import cycle. Kept in the CHARGED file (recorded outputs, recorded file):
  `projectiveLineClass_eq_positiveClass`, `productF_crossProduct_mixedCycle`,
  `baseIncl_topClass_coordinates`, `angularIncl_topClass_coordinates`. For the same reason the N14
  helper `torusH2_decomposition` (`CollapseFormula.lean`) stays: it uses the two recorded
  `…_topClass_coordinates`. `lake.sh build Lib Center` green.
- **F6 (+ F5 rest), `PolygonClass.lean` (N12).** Moved verbatim:
  - to `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean` (N11's file, namespace
    `SingularHomology.OrientedPolygon`, new last section): `planeHomology_two_subsingleton`,
    `planeRelativeClass_eq`, `directionFrom`, `radial_pairConnecting_restriction`,
    `planeRelativeClass_move`, `segSimplex`, `fanSimplex`, `simplex_one_zero`, `fanSimplex_boundary`,
    `inducedChain_punctured_mem`, `torusLocal_of_lift` (PolygonClass opens that namespace, so the
    consumers are unchanged; `simplex_one_zero` here rather than in `SimplexGenerator.lean` to avoid
    a deep rebuild for a two-line lemma);
  - to the new Lib file `Lib/Geometry/Toric/A2/PlanarHexagon.lean` (namespace `Geometry.Toric.A2`,
    names unchanged; imports `…SingularHomology.OrientedPolygon`, `Lib.Geometry.Toric.A2.PolarSurface`,
    `Lib.Geometry.Toric.A2.Collapse`; registered in `Lib.lean`, probed in `Lib/AxiomAudit.lean`): the
    planar hexagon — `planePoint` (+ `_zero/_one/_add/_smul`), `sideStart`, `sideEnd`,
    `sideLine_ne_zero`, `sideLine`, `ratioPath`, `unitSegment`, `sideTau`, `sideLin`,
    `inducedChain_sideLin`, `sideTau_sideLin_class`, `fanTriangle`, `hexagonFan` (+ `_boundary`,
    `_boundary_eq`, `_boundary_mem`), `segSimplex_apply`, `hexagonBoundary`,
    `hexagonFan_boundary_hexagonBoundary`, `shrinkPath(_avoids)`, `fanTriangle_avoids`,
    `fanTriangle_three`, `hexagonFan_local_shearPoint`, `hexagonFan_local`, `baseLinear`
    (+ `_apply_zero/_apply_one/_det`), `onSide_ne_zero`;
  - the dead helper `stdSimplexHomeomorphUnitInterval_coe` to
    `Unused/Center/Native/CuspFibre/PolygonClass.lean` (imports Lib only).
  PolygonClass keeps the recorded block and the CHARGED helpers (`hexagonIntoPlane_apply`,
  `hexagonEdge_eq_collapseSide`, `hexagonIntoPlane_edge`, `inducedChain_sideTau`,
  `polygonChain_plane_boundary_eq`, `baseHexagon_edge_opposite`, `hexagonToBase*`, `hexCentre*`,
  `polygonChain_boundary_centre`). F5 items not done: `baseLinear` is not re-defined from
  `hexLinInv` (different types — a `Plane ≃L[ℝ] Plane` against a map of `ℝ × ℝ`; their agreement is
  `hexagonToBase_apply`); the recorded `productTorusTopClass_local` keeps its own proof (not
  re-derived from `torusLocal_of_lift`); `injOn_halfBox` keeps its proof. `lake.sh build Lib Center
  Unused` green.
- **F7, unrecorded public surface.** 157 unrecorded public declarations of the packet's files that
  no other module (in the import closure of a user, across Lib/Center/Shared/W4W1/Unused/S6/Hopf)
  names are now `private` (no instance was touched; recorded outputs and S3's declarations were
  excluded):
  - `Center/Native/CuspFibre/CollapseEdges.lean` (8): `continuous_baseCoord`, `collapseSide_val`, `collapseBaseLift_apply`, `torusPhase_boundaryCharacter`, `torusAct_curveMap_sidePoint`, `collapseBaseLift_formula`, `collapseBaseEdge_eq`, `collapseGraph_vertices_ne`.
  - `Center/Native/CuspFibre/CollapsePeriods.lean` (9): `basePath`, `simplexChain_collapseBaseEdge`, `basePath'`, `boundary_simplexChain_collapseBaseEdge`, `liftPath`, `liftPath_projection`, `edgeDifference_class`, `edgeDifference_cycle`, `pathChain_collapseGraphEdge`.
  - `Center/Native/CuspFibre/MixedCollapse.lean` (1): `doubleSphere_poles`.
  - `Center/Native/CuspFibre/PolygonClass.lean` (15): `hexagonIntoPlane_apply`, `hexagonEdge_eq_collapseSide`, `hexagonIntoPlane_edge`, `inducedChain_sideTau`, `polygonChain_plane_boundary_eq`, `baseHexagon_edge_opposite`, `hexagonToBase`, `hexagonToBase_apply`, `baseHexagon_eq_comp`, `hexCentre`, `hexagonCoords_hexCentre`, `eq_hexCentre`, `hexagonToBase_hexCentre`, `hexagonToBase_unique`, `polygonChain_boundary_centre`.
  - `Center/Native/CuspFibre/CollapseFormula.lean` (1): `torusH2_decomposition`.
  - `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` (96): `continuous_polarVector`, `squareMap_apply`, `mk_eq_mk_iff_minor`, `squareMap_boundary`, `inducedChain_mem_supported_of_range`, `cylinderChain_boundary`, `circleToTorusOne`, `torusOneToCircle`, `torusOneToCircle_comp_circleToTorusOne`, `circleToTorusOne_comp_torusOneToCircle`, `coordinateCircleMap_circleClass`, `circle_homology_one_eq_smul`, `circleMul`, `circleMul_circleClass`, `cylinder_homology_two_subsingleton`, `bottomCircle`, `topCircle`, `cycleClass_loop_sub`, `pairConnecting_cylinderClass`, `cylinderBoundary_homology_decompose`, `circleSupNorm`, `continuous_circleSupNorm`, `circleSupNorm_pos`, `circleSupNorm_le_one`, `radialDenom`, `radialDenom_pos`, `radialRadius`, `radialRadius_nonneg`, `radialRadius_mul_le`, `continuous_radialRadius`, `radial_coordinate_mem`, `radialPoint`, `radialPoint_zero`, `radialPoint_one`, `squareMap_comp_radialPoint`, `toCircle_re`, `toCircle_im`, `radialPoint_one_of`, `radialPoint_one_mem_boundary`, `boundaryCircleMap`, `boundaryCircleMap_injective`, `boundaryCircleMap_surjective`, `boundaryCircleHomeo`, `boundaryCircleHomeo_apply`, `realToCircle`, `circlePath`, `circlePath_trans`, `circlePath_symm`, `pathClass_circlePath`, `edgeAngle`, `continuous_edgeAngle`, `edgeAngle_zero`, `edgeAngle_one`, `bottomLift`, `rightLift`, `topLift`, `leftLift`, `two_pi_mul_edgeAngle`, `radialPoint_lift`, `max_abs_one_left`, `max_abs_neg_one_left`, `max_abs_one_right`, `max_abs_neg_one_right`, `eq_squareCoordinates_of`, `radialPoint_bottomLift`, `radialPoint_rightLift`, `radialPoint_topLift`, `radialPoint_leftLift`, `sidePath`, `inducedChain_sidePath`, `boundaryLoop`, `sideChain`, `inducedChain_sideChain`, `sideChain_cycle`, `boundaryAngle`, `boundaryAngle_boundaryCircleMap`, `boundaryAngle_sidePath`, `turnLift`, `pathClass_turn`, `sideChain_class`, `squareCentre`, `radialPoint_zero_left`, `cappedCylinderChain`, `cappedCylinderChain_boundary`, `cappedCylinderChain_boundary_mem`, `fundamentalSquareChain_boundary_mem`, `cappedCylinder_eq_square`, `polarMap_one_degree`, `cylinderMul`, `cylinderMul_boundary`, `cylinderMul_cylinderClass`, `torusCharacter_coordinateProjection`, `toCircle_surjective`, `polarMap_one_surjective`, `isQuotientMap_polarMap_one`, `torusCharacter_surjective`.
  - `Lib/AlgebraicTopology/SingularHomology/GraphCylinder.lean` (5): `relativeHomologyClass_sum`, `pathChain_eq_inducedChain`, `relativeHomologyClass_eq_of_eq`, `crossProductEdge_pathChain`, `sphere_cylinder_class`.
  - `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean` (22): `linearAt`, `linearAt_punctured`, `linearAt_stdClass`, `shearPoint_interior`, `sqIntoPlane_apply`, `positiveSquareClass_local_shearPoint`, `boundaryDirection`, `interior_segment`, `boundaryDirection_homotopic`, `radial_pairConnecting_square`, `radial_pairConnecting_planeLocalClass`, `squareTorus_chain`, `squareTorus_cycle`, `productTorusTopClass_eq_square`, `squareCentre`, `squareCentre_interior`, `openSquare`, `isOpen_openSquare`, `squareCentre_mem`, `isOpen_halfBox`, `mem_halfBox`, `injOn_halfBox`.
  Unrecorded declarations that stay public, with the reason:

  | Declaration(s) | File | Reason |
  |---|---|---|
  | `polarMap_apply`, `polarMap_zero_left`, `polarMap_one_left`, `polarMap_eq_comp`, `torusCharacter_apply` | ProjectiveLineCylinder (N05) | used by CF2 N08/N10 (`CollapseEdges`, `MixedCollapse`) |
  | `cylinderChain_boundary_mem`, `circleClass`, `cylinderClass_eq` | ProjectiveLineCylinder (N05) | used by N06 `GraphCylinder` |
  | `shearPlane` (+ `_apply_zero/_one`, `_det`), `shearPoint` (+ `_zero/_one`), `planeLocalClass_bary` | OrientedPolygon (N11) | used by `PlanarHexagon` |
  | `planeTorusProjection_apply`, `planeLocalClass_affine_eq`, `halfBox` | OrientedPolygon (N11) | used by N12 `PolygonClass` |
  | the declarations moved to Lib in F5/F6 (`UnitIntervalContractible`, `singularHomologyMap_comp_apply`, the PolarSurface side section, `coordinateProjection_eq_iff`, `coordinateProjection_trans`, `sum_thetaCharacter`, `MixedCycleCoordinates`, the OrientedPolygon section "Moving local classes of plane chains; affine simplices", `PlanarHexagon`) | Lib | library API: the point of F6 is to export them |
  | instances (`lineTopology` is recorded) | — | not touched |
  | `circleToTorusOne`, `torusOneToCircle`, `circleSupNorm`, `boundaryCircleMap`, `boundaryCircleHomeo`, `mk_eq_mk_iff_minor`, `squareMap_boundary` | ProjectiveLineCylinder (N05) | public again in the integration review fixes (2026-10-23, below): named by the declarations archived in `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean`, which a legacy file cannot reach through `import all`; `circleToTorusOne_comp_torusOneToCircle`, `circleSupNorm_le_one`, `boundaryCircleHomeo_apply`, `toCircle_surjective` of the list above moved there |
- **F10.** `instance poles_totallyDisconnectedSpace : TotallyDisconnectedSpace poles` after the
  recorded `poles` (N05); `#synth TotallyDisconnectedSpace ↥poles` now succeeds, so
  `absoluteRelativeTwoEquiv poles` applies off the shelf. `lake.sh build Lib Center` green.
- **F12 (not changed).** The vacuous `∃ h, …` over a cycle condition in `collapseBaseEdge_g`,
  `collapseBaseEdge_u` (N09) and `polygonChain_baseClass` (N12, the retained Cusp N12 contract) is in
  recorded statements; dropping it would change a recorded signature. Ledger-amendment candidate:
  state them with the witness (`edgeDifference_cycle`, resp. `polygonChain_base_cycle`).
- **F13 (not changed).** `SingularHomology.OrientedPolygon.squareBoundary` is a recorded N11 output, so
  it is not renamed. Risk recorded: `Geometry.Toric.A2.squareBoundary`
  (`Lib/AlgebraicTopology/SingularHomology/DiscProduct.lean`) has a different type, and a file that
  opens both namespaces must qualify the name (PolygonClass does not use either unqualified).
- **F8 (note).** Recorded outputs off the proof path (witnesses of textbook literals, kept as ledger
  outputs): `collapseStrip`, `collapseStrip_boundary`, `collapseStrip_relative`, `doubleSphere_poles`
  (N10), `collapse_edge_loop`, `collapseBaseLift_marking` (N08), `doubleLocus_t2`,
  `doubleSphere_range_t2`, `doubleEndpoints_discrete`, `sphereEndpoints_discrete` (N07),
  `polarMap_one_eq_iff`, `twoPoleQuotientHomeo(_mk)`, `characterQuotientHomeo(_mk)`,
  `torusCharacter_primitive_kernel`, `cylinderClass_generates` (N05), `polygon_relative_class`,
  `polygon_quotient_class` (N11), `collapseMatrix_eq_native`, `nativeDegreeTwoCollapse_map`,
  `nativeDegreeTwoCollapse_coordinates` (N15, interface witnesses). Ledger note proposed: "witness,
  not on path". N12 was not rewritten to call `polygon_quotient_class` (proof refactor of a recorded
  output, left for the ledger amendment). The dead unrecorded helpers are now `private` (F7) or in
  `Unused/` (`stdSimplexHomeomorphUnitInterval_coe`).
- **F9 (note).** `cylinderClass_generates : Submodule.span ℤ {cylinderClass} = ⊤` is weaker than
  textbook P014 ("κ generates H₂ ≅ ℤ"); nothing downstream needs more (`polarMap_degree` is an
  equation). Ledger-amendment candidate: add `cylinderClass_ne_zero` (κ has infinite order).
- **F11 (note).** `hexagonIntoPlane` (N12) uses `nativeModelHypotheses` inside its continuity proof;
  `ModelHypotheses` is a `Prop`-class, so the value is model-independent and equal to the recorded
  body, but the signature reads model-free while the proof term mentions the native model.
  Ledger-amendment candidate: give it `[ModelHypotheses]` and use `continuous_lam` (whose own
  `[ModelHypotheses]` is unneeded).

### Step 4: standard checks (2026-10-23, after `a46b7cce`, sequential through `lake.sh`)

- Ledger hash: `5ae7d7149f9ff5293038823edc70e2f1fdea1e1df7e155497c4973822051e03b` (unchanged).
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9917 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0,
  `Build completed successfully (9634 jobs).`; `Mathoverflow1973.mathoverflow_1973` depends on
  `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit Unused` — exit 0,
  `Build completed successfully (9907 jobs).` Over these and `Center.Proof.AxiomAudit`: 8875 axiom
  reports, union `{propext, Classical.choice, Quot.sound}`, `sorryAx` 0, no errors.
- `#print axioms` of the 122 recorded CF2 outputs and of the 19 discharged S3 consumers
  (`import Center`, `import Lib`; 141 lines): 140 × `[propext, Classical.choice, Quot.sound]`,
  1 × `[propext]`; no errors.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`^import`): `Lib/` → Shared/Hopf/Center/W4W1: 0 files; `Shared/` → Hopf/Center: 0;
  `Center/` → Hopf: 0. (`Center/` → `Shared.Proof.LCP`: the two pre-existing files
  `Center/Native/BaseAgreement.lean`, `Center/Native/AnalyticRealization.lean`, untouched; the
  closure lines below are the binding check.)
- Closure lines (`lake.sh env lean --run scripts/closure_count.lean <module> <constant> <prefix>`):
  - `Center.Native.CuspFibre.nativeDegreeTwoCollapse_coordinates`: 63019 constants, 0 from
    `Shared.Proof.LCP`, 0 from `Hopf`;
  - `Center.Native.CuspFibre.nativeSpecialization`: 65317 constants, 0 from `Shared.Proof.LCP`,
    0 from `Hopf`;
  - `Center.Native.mathoverflow_1973_of_native` (module `W4W1.NativeCircuit`): 103200 constants,
    0 from `Shared.Proof.LCP`, 0 from `Hopf`.
- No `sorry` / `axiom` / `opaque` / `native_decide` in the `.lean` files changed since `05eeac1d`;
  `Hopf/Proof`, `Shared/Proof`, `Challenge.lean` untouched since `1c42e9df`; `git diff --check` clean.
- Agent: Claude Opus 5.5 (`claude-opus-5-5`), effort high. Nothing pushed or merged into
  center/native; `SEAT.md` uncommitted.

### Integration review fixes (2026-10-23)

Fix seat, Claude Opus 5.5 (`claude-opus-5-5`), effort low; brief
`/home/goblin/seats/briefs/fix-integrate-stage6-cf2.md`; review
`/home/goblin/s6-notes/review/integrate-stage6-cf2-FABLE-REVIEW.md` §6 F1, F2 (F3–F9 and §7 go to the
owner/ledger, not done here). Commits: progress section `be58616d`, F1 `27cebc56`, F2 `307bf1d3`,
this receipt the next commit.

Coordinator ruling for F2, verbatim:

> The Unused rule is read strictly: EVERY declaration that existed at `1c42e9df` in the packet's files and
> has no copy at head — the review's F2 list: the eight-declaration Hausdorff section (`hermitianCoordinates`,
> `hermitianCoordinates_smul`, `normSq_add_pos`, `lineCoordinates`, `lineCoordinates_mk`,
> `continuous_lineCoordinates`, `lineCoordinates_injective`, `t2Space_line`), `continuous_squareVector`,
> `squareGenLoop`, `squareMap_chain_eq_squareChain`, and the exact duplicates `continuous_mk`,
> `abs_two_mul_sub_one`, `pair_discrete`, `contractibleSpace_unitInterval`, `contractibleSpace_square`,
> `unitInterval_contractibleSpace`, `pairConnecting_relativeHomologyClass'`, `relativeHomologyClass_congr'`,
> `singularHomologyMap_comp_apply'` — is restored VERBATIM (statement, proof, docstring, attributes; at most a
> visibility modifier or an enclosing namespace to avoid a clash) into the `Unused/` tree. Nothing proved is
> deleted, duplicates included; whether exact duplicates may later be dropped is the owner's decision, not
> this seat's. Take each text from `git show 1c42e9df:<file>` (re-check with the review's §6 F2 list and your
> own name-set diff of `1c42e9df` against head that nothing is missed).

- **F1.** The four dead private helpers of `ProjectiveLineCylinder.lean` moved to the new
  `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean` (legacy file,
  `import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder`, in-file `#print axioms`,
  registered in `Unused.lean`), with their visibility at `1c42e9df` (public). The private
  definitions they name lose `private`: `circleToTorusOne`, `torusOneToCircle`, `circleSupNorm`,
  `boundaryCircleHomeo`, and also `boundaryCircleMap` (named in the statement of
  `boundaryCircleHomeo_apply`; not in the brief's list). See the F7 table above.
- **F2.** Name-set diff (declaration name plus the first line of its signature) of the packet's
  `.lean` files at `1c42e9df`, and of every file changed in `991a9365..HEAD`, against the whole tree
  at head: the review's 21 names plus two more deleted in F6 without a verbatim copy —
  `Geometry.Toric.A2.coordinateProjection_eq_iff` (`CollapseEdges`, the `n = 2` case of the landed
  `PeriodTorusHigherHomology.coordinateProjection_eq_iff`) and `Geometry.Toric.A2.projection_trans`
  (`CollapsePeriods`). The other hits of the diff are S3 consumers whose `hCF2` binder was
  discharged in step 1+2 under the same name (statement changes recorded there, not deletions).
  All 23 are restored from `git show 1c42e9df:<file>` byte-for-byte, in an `Unused/` file mirroring
  the source path, in the source namespace with the source `open`s; no name clashed, so no
  sub-namespace was needed. The text compiles unchanged against head; two private helpers of
  `ProjectiveLineCylinder.lean` that it names lose `private`: `mk_eq_mk_iff_minor` (named by
  `lineCoordinates_injective`) and `squareMap_boundary` (named by `squareGenLoop`). The
  `Unused/Center/…` modules import their source Center module, as the rule allows.

  Archive table (all 27 declarations of this fix; origin line at `1c42e9df`):

  | Declaration | Origin | Unused file:line | Item |
  |---|---|---|---|
  | `circleToTorusOne_comp_torusOneToCircle` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:324` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:38` | F1 |
  | `circleSupNorm_le_one` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:555` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:46` | F1 |
  | `boundaryCircleHomeo_apply` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:787` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:52` | F1 |
  | `toCircle_surjective` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1506` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:54` | F1 |
  | `continuous_mk` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:90` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:66` | F2, exact duplicate of a landed declaration |
  | `continuous_squareVector` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:151` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:71` | F2 |
  | `squareGenLoop` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:219` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:80` | F2 |
  | `squareMap_chain_eq_squareChain` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:222` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:83` | F2 |
  | `singularHomologyMap_comp_apply'` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:300` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:91` | F2, exact duplicate of a landed declaration |
  | `contractibleSpace_unitInterval` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:380` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:97` | F2, exact duplicate of a landed declaration |
  | `pairConnecting_relativeHomologyClass'` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:391` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:101` | F2, exact duplicate of a landed declaration |
  | `abs_two_mul_sub_one` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:862` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:110` | F2, exact duplicate of a landed declaration |
  | `contractibleSpace_square` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1071` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:113` | F2, exact duplicate of a landed declaration |
  | `relativeHomologyClass_congr'` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1098` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:127` | F2, exact duplicate of a landed declaration |
  | `hermitianCoordinates` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1329` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:137` | F2, Hausdorff section |
  | `normSq_add_pos` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1333` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:141` | F2, Hausdorff section |
  | `hermitianCoordinates_smul` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1347` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:155` | F2, Hausdorff section |
  | `lineCoordinates` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1363` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:171` | F2, Hausdorff section |
  | `lineCoordinates_mk` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1368` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:176` | F2, Hausdorff section |
  | `continuous_lineCoordinates` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1371` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:179` | F2, Hausdorff section |
  | `lineCoordinates_injective` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1388` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:196` | F2, Hausdorff section |
  | `t2Space_line` | `Lib/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:1459` | `Unused/AlgebraicTopology/SingularHomology/ProjectiveLineCylinder.lean:267` | F2, Hausdorff section |
  | `contractibleSpace_square` | `Lib/AlgebraicTopology/SingularHomology/OrientedPolygon.lean:159` | `Unused/AlgebraicTopology/SingularHomology/OrientedPolygon.lean:25` | F2, exact duplicate of a landed declaration |
  | `unitInterval_contractibleSpace` | `Lib/AlgebraicTopology/SingularCochains/RelativeCup.lean:412` | `Unused/AlgebraicTopology/SingularCochains/RelativeCup.lean:24` | F2, exact duplicate of a landed declaration |
  | `pair_discrete` | `Center/Native/CuspFibre/CollapseSeparation.lean:33` | `Unused/Center/Native/CuspFibre/CollapseSeparation.lean:25` | F2, exact duplicate of a landed declaration |
  | `coordinateProjection_eq_iff` | `Center/Native/CuspFibre/CollapseEdges.lean:281` | `Unused/Center/Native/CuspFibre/CollapseEdges.lean:26` | F2, own name-set diff |
  | `projection_trans` | `Center/Native/CuspFibre/CollapsePeriods.lean:83` | `Unused/Center/Native/CuspFibre/CollapsePeriods.lean:24` | F2, own name-set diff |

- `Unused/README.md`: the nonexistent `lake build Unused.AxiomAudit` replaced by "in-file
  `#print axioms` lines" (review F7).
- Checks: `lake.sh build Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder Unused` green
  after each item; `lake.sh build Lib Center Unused` — exit 0, `Build completed successfully (9737
  jobs).`; `#print axioms` of all 27 archived declarations `[propext, Classical.choice,
  Quot.sound]`; `grep -rln '^import Unused'` → `Unused.lean` only; `git diff --check 991a9365 HEAD`
  clean.

## Cleanup moves (2026-10-23)

Stage-6 seat, Claude Opus 5.5 (`claude-opus-5-5`), effort high; brief
`/home/goblin/seats/briefs/move-inward-push-cf2.md`; spec: the frozen 2026-10-23 amendments of the
S3 ledger `CENTER_NATIVE_CUSP_INWARD_PUSH_LEDGER.md` (SHA-256 `8b19f4ee…a929`) and the CF2 ledger
`CENTER_NATIVE_CF2_COLLAPSE_FORMULA_LEDGER.md` (SHA-256 `7805b51e…83ea`), both re-verified at start
and end, and the amendment receipt `/home/goblin/s6-notes/S6-W1-W4/INWARD_PUSH_CF2_AMENDMENT_RECEIPT.md`.
Branch `seat/move-inward-push-cf2` from center/native `2943a052`. Commits: progress `97eb9531`,
imports `c64f49f1`, N08 `ccc927a6`, N10 `2eec1497`, Unused CollapseFormula `e72b47c3`, Unused
NativeCollapseFormula `00e2bf7f`, this receipt the next commit. Every moved declaration is
byte-identical (statement, proof, docstring, attributes, visibility); a multiset check of the
removed against the added `.lean` lines of `git diff 2943a052 HEAD` leaves only the dropped imports,
the module docstrings and section headings rewritten to the new contents, and the `#check` lines of
the four retired probes (Unused keeps in-file `#print axioms` only).

### 1. Dropped imports (S3 N16, N17, N18, N22)

| Module | Removed import |
|---|---|
| `Center/Native/CuspFibre/LowDegrees.lean` | `Center.Native.CuspFibre.BoundaryLift`, `Center.Native.CuspFibre.PositiveGeometry` |
| `Center/Native/CuspFibre/CollapseFormula.lean` | `Center.Native.CuspFibre.BoundaryLift` |
| `Center/Native/CuspFibre/DegreeTwoSpecialization.lean` | `Lib.LinearAlgebra.FreeModule.SplitSurjection` |
| `Center/Native/CuspFibre/CupSpecialization.lean` | `Lib.RingTheory.GradedAlgebra.Surjectivity` |

Five lines (the brief says four; it lists five, as the receipt's table). The four modules, `Center`,
`Center.Proof.AxiomAudit` and `W4W1` build.

### 2. Destination moves (CF2 N08, N10) — the ledger's "Pending Stage-6 move" is done

| Declaration (`Geometry.Toric.A2.`) | Old (at `2943a052`) | New |
|---|---|---|
| `collapseCharacterRow` | `Center/Native/CuspFibre/CollapseEdges.lean:37` | `Lib/Geometry/Toric/A2/GraphWinding.lean:52` |
| `collapseCharacter` | `CollapseEdges.lean:40` | `GraphWinding.lean:55` |
| `collapseCharacter_row` | `CollapseEdges.lean:42` | `GraphWinding.lean:57` |
| `projectiveLineClass_eq_positiveClass` | `Center/Native/CuspFibre/MixedCollapse.lean:42` | `Lib/Geometry/Toric/A2/MixedCycleCoordinates.lean:116` |
| `productF_crossProduct_mixedCycle` | `MixedCollapse.lean:81` | `MixedCycleCoordinates.lean:118` |
| `baseIncl_topClass_coordinates` | `MixedCollapse.lean:166` | `MixedCycleCoordinates.lean:133` |
| `angularIncl_topClass_coordinates` | `MixedCollapse.lean:187` | `MixedCycleCoordinates.lean:154` |

- No proof body uses a Center-only helper; no helper moved. Each destination gets one Lib import,
  `Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder` (for `torusCharacter`,
  resp. `positiveClass`), and the moved block sits in a section opening
  `SingularHomology.ProjectiveLineCylinder`, as at the source. Cycle check: neither
  `ProjectiveLineCylinder` nor anything it imports imports `GraphWinding` or
  `MixedCycleCoordinates`; `MixedCycleCoordinates` already imports `MixedCycles`, `Surface` and
  `GraphWinding` transitively. The Lib destinations import nothing of Shared/Hopf/Center/W4W1; the
  Center sources already imported them (`CollapseEdges` → `GraphWinding`, `MixedCollapse` →
  `MixedCycleCoordinates`). Consumers (`CollapseEdges`, `MixedCollapse`, `CollapseFormula`)
  unchanged.
- Module docstrings of `GraphWinding`, `MixedCycleCoordinates` and `MixedCollapse` name the moved
  results.
- Probes: the 7 `#check`/`#print axioms` pairs moved from `Center/Proof/AxiomAudit.lean` to two new
  sections at the end of `Lib/AxiomAudit.lean` ("… (CF2 N08)", "… (CF2 N10)").

### 3. S3 RETIRED-candidates → Unused

Consumer grep re-run before each move (`rg -w --glob '*.lean'` over `Lib Center Shared W4W1 S6
Unused Hopf` and the root files; also repo-wide): outside `Center/Native/CuspFibre/CollapseFormula.lean`
the only hits were the audit probes, and for `NativeCollapseFormula` the three `OfCollapseFormula`
archives in `Unused/Center/Native/CuspFibre/IntegralSpecialization.lean` and the probe. The
component is closed; every candidate moved.

| Declaration | Old (at `2943a052`) | New |
|---|---|---|
| `Geometry.Toric.A2.inwardPolygonClass` | `Center/Native/CuspFibre/CollapseFormula.lean:40` | `Unused/Center/Native/CuspFibre/CollapseFormula.lean:32` |
| `Geometry.Toric.A2.collapseFormula_iff_columns` | `CollapseFormula.lean:53` | `Unused/…/CollapseFormula.lean:39` |
| private `fibreHomologyCoordinates_polygon` | `:71` | `:57` |
| private `fibreHomologyCoordinates_sum_double` | `:86` | `:72` |
| private `angularProjection` | `:95` | `:81` |
| private `angularDiagonal` | `:97` | `:83` |
| private `torusMatrixMap_angularDiagonal` | `:99` | `:85` |
| private `collapse_angular_column` | `:105` | `:91` |
| private `mixedCycle_single` | `:128` | `:114` |
| `Geometry.Toric.A2.collapseFormula_iff_mixed_base` | `:138` | `:124` |
| `Center.Native.CuspFibre.NativeCollapseFormula` | `Center/Native/CuspFibre/IntegralSpecialization.lean:390` | `Unused/Center/Native/CuspFibre/IntegralSpecialization.lean:32` |

- `Geometry.Toric.A2.CollapseFormula` stays in `Center/Native/CuspFibre/CollapseFormula.lean`
  (CF2 N14 proves it); that file's module docstring and first heading now describe only the
  hypothesis.
- The new module `Unused/Center/Native/CuspFibre/CollapseFormula.lean` imports only
  `Center.Native.CuspFibre.CollapseFormula` (the module the declarations came from) and repeats the
  source's `open`s; the private helpers stay private. `NativeCollapseFormula` sits in the existing
  `Unused/…/IntegralSpecialization.lean` above the three declarations that consume it. Both modules
  are registered/described in `Unused.lean`.
- Probes: the 4 pairs leave `Center/Proof/AxiomAudit.lean`; in-file `#print axioms` lines for the
  three public names of the new module and for `NativeCollapseFormula`.

### Environment diff (tasks 2 and 3)

Probe (scratch `Probe.lean`/`ProbeU.lean`): for each moved name, the defining module, privacy,
`collectAxioms`, the pretty-printed type and its expression hash, importing the Center source
modules (and, for the second file, the two Unused modules). Before = `2943a052` + step 1; after =
`00e2bf7f`. Without the Unused imports, all 11 retired names are ABSENT; `CollapseFormula` is
unchanged in `Center.Native.CuspFibre.CollapseFormula`. With them:

```text
collapseCharacterRow                   CollapseEdges -> Lib…GraphWinding          axioms [propext] same, type same
collapseCharacter                      CollapseEdges -> Lib…GraphWinding          std3 same, type same
collapseCharacter_row                  CollapseEdges -> Lib…GraphWinding          std3 same, type same
projectiveLineClass_eq_positiveClass   MixedCollapse -> Lib…MixedCycleCoordinates std3 same, type same
productF_crossProduct_mixedCycle       MixedCollapse -> Lib…MixedCycleCoordinates std3 same, type same
baseIncl_topClass_coordinates          MixedCollapse -> Lib…MixedCycleCoordinates std3 same, type same
angularIncl_topClass_coordinates       MixedCollapse -> Lib…MixedCycleCoordinates std3 same, type same
inwardPolygonClass                     CollapseFormula -> Unused…CollapseFormula  std3 same, type same
collapseFormula_iff_columns            CollapseFormula -> Unused…CollapseFormula  std3 same, type same
collapseFormula_iff_mixed_base         CollapseFormula -> Unused…CollapseFormula  std3 same, type same
fibreHomologyCoordinates_polygon (p)   CollapseFormula -> Unused…CollapseFormula  std3 same, type same
fibreHomologyCoordinates_sum_double (p) CollapseFormula -> Unused…CollapseFormula std3 same, type same
angularProjection (p)                  CollapseFormula -> Unused…CollapseFormula  std3 same, type same
angularDiagonal (p)                    CollapseFormula -> Unused…CollapseFormula  [propext, Quot.sound] same, type same
torusMatrixMap_angularDiagonal (p)     CollapseFormula -> Unused…CollapseFormula  std3 same, type text same*
collapse_angular_column (p)            CollapseFormula -> Unused…CollapseFormula  std3 same, type same
mixedCycle_single (p)                  CollapseFormula -> Unused…CollapseFormula  std3 same, type same
NativeCollapseFormula                  IntegralSpecialization -> Unused…IntegralSpecialization std3 same, type same
```

std3 = `[propext, Classical.choice, Quot.sound]`; (p) = private before and after. `*` the expression
hash differs only because the type names the private constants `angularDiagonal`,
`angularProjection`, whose internal names carry the module name; the printed type is identical.

### Standard checks (after `00e2bf7f`, sequential through `lake.sh`)

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1` — exit 0,
  `Build completed successfully (9917 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge` — exit 0, `Build completed successfully (9634 jobs).`;
  only `sorry` warning `Challenge.lean:42:8`; `Mathoverflow1973.mathoverflow_1973` depends on
  `[propext, Classical.choice, Quot.sound]`.
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit S6.AxiomAudit W4W1.AxiomAudit
  Center.Proof.AxiomAudit Unused` — exit 0, `Build completed successfully (9945 jobs).`; 8950 axiom
  reports + 35 axiom-free, union `{propext, Classical.choice, Quot.sound}`, no `sorryAx`.
- `python3 scripts/lib_stock_census.py --check` — `ratchet PASS: 38 <= baseline 1648`.
- Isolation greps (`^import`, `.lean`): Lib → Shared/Hopf/Center/W4W1: 0; Shared → Hopf/Center: 0;
  Center → Hopf: 0; nothing outside `Unused` imports `Unused`.
- Closure lines (`lake.sh env lean --run scripts/closure_count.lean …`):
  - `W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native`: 103200 constants, 0 from
    `Shared.Proof.LCP`, 0 from `Hopf`;
  - `Center.Native.CuspFibre.IntegralSpecialization Center.Native.CuspFibre.nativeSpecialization`:
    65317 constants, 0 / 0.
- No `sorry`/`axiom`/`opaque`/`native_decide` added; `Hopf/`, `Shared/Proof/`, `Challenge.lean`
  untouched; `git diff --check 2943a052 HEAD` clean; both ledger hashes unchanged at end.
- Nothing pushed or merged; `SEAT.md` uncommitted. Not moved: nothing.
