# Promotion of the native-center seats' generic material into `Lib/` (owner's decision (a))

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, worktree `/home/goblin/hopf-center`,
base `876972c3`, head of this receipt in `Center/Native/PROGRESS.md`.  Mechanical pass: declarations verbatim
(`git mv` for wholly generic files, cut-and-paste for blocks), names unchanged except where a `Center.Native`
prefix would be wrong in `Lib` (listed per row), importers rerouted, probes moved to `Lib/AxiomAudit.lean`.

## Promoted

| candidate (receipt) | from | `Lib` module | kind | names | commit |
|---|---|---|---|---|---|
| free-product torsion theorem (ITEM-10) | `Center/Native/FreeProductTorsion.lean` | `Lib/GroupTheory/FreeProduct/Torsion.lean` | file move | unchanged (`Monoid.CoprodI.*`) | `af8bb391` |
| gluing lemma (ITEM-14) | `Center/Native/OpenGluing.lean` | `Lib/Topology/Gluing/OpenEmbedding.lean` | file move | `Center.Native.Glue` → `Glue`, `Center.Native.GlueRel` → `GlueRel` (69 declarations incl. the instance) | `63c2746e` |
| smooth gluing (ITEM-25) | `Center/Native/Smooth/Gluing.lean` | `Lib/Geometry/Manifold/Gluing/OpenEmbedding.lean` | file move | `Center.Native.Glue.*` → `Glue.*`; `Center.Native.contDiffOn_chart_trans`, `contDiffAt_chart_of_contMDiffAt` → root | `475955d3` |
| covering naturality (ITEM-23) | `Center/Native/CoveringNaturality.lean` | `Lib/Topology/Covering/Naturality.lean` | file move | unchanged (`IsQuotientCoveringMap.*`) | `d3d69375` |
| quotient manifold over any field (ITEM-25) | `Center/Native/Smooth/QuotientManifold.lean` (deleted) | `Lib/Topology/Covering/Quotient.lean` | generalised | the six `CoveringQuotient.{contMDiffOn_lift, contDiffOn_transition, isManifold, contMDiff_project, contMDiff_of_comp, contMDiffOn_of_comp}` now take `{𝕜} [NontriviallyNormedField 𝕜]` for `ℂ` (proofs unchanged); `Center.Native.QuotientManifold.contMDiffOn_of_comp_of_image` → `CoveringQuotient.contMDiffOn_of_comp_of_image`; the six Center copies deleted | `636b476b` |
| Morse pieces + Morse cancellation (ITEM-1, owner's word) | `Shared/Proof/Geometry/Manifold/Morse/{12 files}`, `Shared/Proof/Recognition/MorseCancellation.lean` | `Lib/Geometry/Manifold/Morse/Recognition/{same relative paths, MorseCancellation}.lean` | file moves (13) | unchanged | `062900d6` |
| `properlyDiscontinuousSMul_of_free_open` (ITEM-17) | `Center/Native/BaseDiscrete.lean` | `Lib/Topology/MetricSpace/ProperlyDiscontinuous.lean` (new) | block move | `Center.Native.` dropped | `a74cb4d1` |
| `dist_lt_dist_iff` (ITEM-19) | `Center/Native/Covering.lean` | `Lib/Geometry/Hyperbolic/UpperHalfPlaneDist.lean` (new) | block move | `Center.Native.dist_lt_dist_iff` → `UpperHalfPlane.dist_lt_dist_iff` | `db3cca35` |
| `FundamentalGroup.mapOfEq` transport lemmas (ITEM-23) | `Center/Native/CuspEndFundamentalGroup.lean`, `ClosedCenterFundamentalGroup.lean` | `Lib/AlgebraicTopology/FundamentalGroup/MapOfEq.lean` (new) | block move | unchanged (`_root_`-declared): `mulEquivOfHomeomorph`, `_apply`, `mapOfEq_comp`, `mapOfEq_congr`, `mapOfEq_mapOfEq_eq`, `map_eq_mapOfEq`, `mapOfEq_id`, `mapOfEq_symm_mapOfEq`, `mapOfEq_homeomorph_surjective`, `Path.Homotopic.Quotient.map_id'` | `97827e44` |
| `MonoidHom.ofOp`, `Subgroup.unop_normal` (ITEM-23) | `Center/Native/ClosedCenterFundamentalGroup.lean` | `Lib/Algebra/Group/Opposite.lean` (new) | block move | unchanged | `97827e44` |
| Hurewicz `H₁ = 0` (ITEM-23) | `Center/Native/ClosedCenter.lean` | `Lib/AlgebraicTopology/SingularHomology/SimplyConnectedFirstHomology.lean` (new) | block move | `Center.Native.SingularMayerVietoris.…` → `SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected` | `454cb843` |
| `isOpen_prod_discrete_iff`, `isClosed_prod_discrete_iff` (CAP-1) | `Center/Native/ToricCap/Threefold.lean` | `Lib/Topology/ProdDiscrete.lean` (new) | block move | `Center.Native.ToricCap.` dropped | `97cac95e` |
| `glueHomeo_zpow_invariant` (CAP-1) | `Center/Native/ToricCap/Collar.lean` | `Lib/Topology/Homeomorph/ZpowInvariant.lean` (new) | generalised | `Center.Native.ToricCap.glueHomeo_zpow_invariant` → `Homeomorph.zpow_invariant` (`glueHomeo : T⁴ × ℝ ≃ₜ T⁴ × ℝ` became `g : X ≃ₜ X`; the proof text is the same with `g` for `glueHomeo`); consumer `collar` calls `glueHomeo.zpow_invariant` | `97cac95e` |
| `exp_eq_exp_real_imag` (CAP-1) | `Center/Native/ToricCap/CollarParam.lean` | `Lib/Analysis/SpecialFunctions/ComplexExpInjective.lean` (new) | block move | `Center.Native.ToricCap.` → `Complex.` | `97cac95e` |
| `contDiffAt_zpow_complex` (ITEM-25) | `Center/Native/Smooth/ToricCap.lean` | `Lib/Analysis/Calculus/ContDiff/ComplexBasic.lean` (new) | block move | `Center.Native.ToricCap.` dropped (statement kept over `ℂ`: the field generalisation would change the instance context, not a renaming) | `fc649150` |
| `contDiff_ofReal_comp` (ITEM-25) | `Center/Native/Smooth/Overlap.lean` | same module | block move | `Center.Native.ToricCap.` dropped | `fc649150` |
| Möbius block `mobius`, `coe_sl_smul`, `mobius_denom_ne_zero`, `contDiffOn_mobius` (ITEM-25) + `mobius_im_pos` (its companion in `Overlap.lean`) | `Center/Native/Smooth/OpenCenter.lean`, `Overlap.lean` | `Lib/Geometry/Hyperbolic/MobiusSmooth.lean` (new) | block move | `Center.Native.` / `Center.Native.ToricCap.` → `UpperHalfPlane.` (a root `mobius` would be wrong in `Lib`); the three consumers `open UpperHalfPlane (…)` those five names | `fc649150` |

Namespace rule applied: a name declared inside `namespace Center.Native…` loses that prefix; where the object has a
Mathlib home (`ℍ`, `Complex.exp`, `Homeomorph`) the lemma takes that namespace.  `_root_`-declared names are unchanged.

Text edits outside declarations (all listed): import lines; `open UpperHalfPlane (…)` lines in the three Möbius
consumers; the module docstrings' closing "candidate for `Lib`" paragraphs replaced by a one-line provenance note;
a provenance note above the module docstring of each moved Morse file; in `MorseCancellation.lean` the 32
references `PeriodTorusHigherHomology.X` (aliases of the retired `Shared.Proof.LibShims` shim, which `Lib` cannot
import) now read `SingularHomology.X`, the constants they always denoted (the proof terms are unchanged — see the
envdiff: the module's declarations are 1-to-1 module moves with equal type hashes); `noncomputable section` in the
two new modules whose Center source had it at file level; three signature lines of `Quotient.lean` re-wrapped to
120 columns.  Docstrings of the Morse pieces still say "proof-specific, not registered in `Lib.lean`": the note
above each says that this predates the promotion (the owner's word overrides the round-7 grading; the `Lib`
README's charter "no `Fin 6`/`Fin 7` datum" is now contradicted by this tree — flagged, not resolved).

## Left behind (with reasons)

| candidate | where | reason |
|---|---|---|
| `inv_mem_of_smul_mem_closedTile` (ITEM-20) | `Center/Native/TileBoundary.lean` | stated for `Γ`, `closedTile`, `pingRegion`; the generic form needs new hypotheses (`ContinuousConstSMul`, the closure/disjointness facts as arguments) — not a strict renaming |
| the `PageInputs` abutment argument (ITEM-21) | `Center/Native/LowerPage.lean` | stated for the Leray page of `projection ℓ : X_ℓ → ℍ/Γ ∪ {cusp}`; its generic content is already `Lib`'s `NatLowerEdge` lemmas; a generic restatement over an abstract spectral sequence would be a new statement |
| `continuous_if_le` (ITEM-20) | — | Mathlib's lemma (`Mathlib/Topology/Order/OrderClosed.lean`), only used |
| singleton-chart criteria `contMDiff_into_total_iff`, `contMDiffAt_into_total_iff`, `contMDiff_of_total` (ITEM-25) | `Center/Native/Smooth/OpenCenter.lean` | stated for `totalChart : Total 4 → ModelSpace`; "could be stated for any `IsOpenEmbedding.singletonChartedSpace`" is a restatement |
| `CoveringQuotient.localInverse_holomorphic`, `project_isLocalDiffeomorph` | `Lib/Topology/Covering/Quotient.lean` | not candidates (never restated in Center); left over `ℂ`, they consume the generalised six without change |
| the Boolean coordinate motions, `coordPath` (CAP-1) | `Center/Native/ToricCap/SimplyConnected.lean` | the receipt itself calls them local |
| `Shared/Proof/Recognition/SixSphere.lean`, `SphereTopology.lean`, `SingularHomology.lean`, `LibShims.lean` | `Shared/Proof/` | not in the candidate list (the `Fin 7` endgame and the shim); they consume the promoted Morse tree |

## Importers

Rerouted import lines per commit: `af8bb391` 5, `63c2746e` 8, `475955d3` 6, `d3d69375` 6, `636b476b` 7,
`062900d6` 166 (22 `Hopf/` files, 6 `Shared/` files, 2 of the moved files, `Shared.lean`, `Lib.lean`,
the two audits), `a74cb4d1` 3, `db3cca35` 3, `97827e44` 7, `454cb843` 5, `97cac95e` 9, `fc649150` 6
(each count = added + removed `import` lines in the commit).  Consumer-text edits beyond imports: the
`QuotientManifold.` → `CoveringQuotient.` references in `Smooth/{OpenCenter, ToricCap, Overlap, OverlapInverse}.lean`
(7 sites), `glueHomeo.zpow_invariant` (1 site), the `open UpperHalfPlane (…)` lines (3), `open _root_.Glue` in
`Smooth/Gluing.lean` for the one intermediate commit before its own move.

Probes: 21 pairs moved from `Center/Proof/AxiomAudit.lean` (322 remain), 194 pairs (13 sections) moved from
`Shared/Proof/AxiomAudit.lean` (93 remain), 27 pairs added for the block moves; `Lib/AxiomAudit.lean` now has
4001 `#print axioms`.

## Check lines (head `fc649150` + this receipt)

* `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9697 jobs)`;
  322 Center probes, all within `[propext, Classical.choice, Quot.sound]`, `sorryAx` 0.
* `lake build Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9478 jobs)`;
  `Mathoverflow1973.mathoverflow_1973` depends on `[propext, Classical.choice, Quot.sound]`.
* `lake build Lib.AxiomAudit Shared.Proof.AxiomAudit Unused` → `Build completed successfully (9443 jobs)`;
  4136 probes printed, none outside the standard three, `sorryAx` 0.
* `closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` →
  `108422 constants, 0 from modules with prefix Hopf`.
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.
* Isolation greps (`Lib` ↛ `Shared|Hopf|Center|W4W1`; `Shared` ↛ `Hopf|Center`; `Center` ↛ `Hopf`) → empty;
  no `sorry`/`axiom`/`opaque`/`native_decide` in the promoted modules or `Center/Native`.
* Every commit was built green before the next unit was applied (the per-commit builds of
  `Lib Shared Center Center.Proof.AxiomAudit W4W1 Lib.AxiomAudit`, plus `Shared.Proof.AxiomAudit Unused` for the Morse
  unit; the Hopf chain was built after `636b476b` and `062900d6`, the two commits that touch modules it imports).
* All builds through the guarded wrapper (`lake.sh`, git env triple, `taskset -c 0-11`); the shared package
  checkout was never touched.

## envdiff (`~/lean-agent-ide/tools`; dumps of `876972c3` and of the head, roots `Solution Lib Shared Center W4W1 Unused S6 S6Shortcuts`, after-dump under the rename map `rename_map.txt` of 140 names)

`envdiff.py dump_base.jsonl dump_after.jsonl --accept Center.Native.ToricCap.glueHomeo_zpow_invariant` (the accept
names the base name, which the rename map assigns to `Homeomorph.zpow_invariant`; `envdiff.txt`, `envdiff.json`
in the seat's scratch directory):

* `constants before 47659 after 47651`; `lost 84 added 76 of which source declarations: 6 0`; `names with changed
  type 76 of which source: 76`; `ambiguous module changes: 0`; the tool's verdict is `FAIL`, for exactly the items
  the task asked for:
  * **lost 6 (deliberate)**: `Center.Native.QuotientManifold.{contMDiffOn_lift, contDiffOn_transition, isManifold,
    contMDiff_project, contMDiff_of_comp, contMDiffOn_of_comp}` — the restated copies, deleted; their statements
    now live in the generalised `CoveringQuotient.*` of `Lib/Topology/Covering/Quotient.lean`;
  * **added 0**;
  * **changed type 76**: `Center.Native.ToricCap.glueHomeo_zpow_invariant` (= `Homeomorph.zpow_invariant` under the
    map) — the generalisation, ACCEPTED; 75 filed by the tool as PROOF-NAMING (same `uses` set), of which **6 are the
    field generalisation** of `CoveringQuotient.{contMDiffOn_lift, contDiffOn_transition, isManifold, contMDiff_project,
    contMDiff_of_comp, contMDiffOn_of_comp}` (`ℂ` → `𝕜`; the heuristic cannot see it because Mathlib constants are not
    in `uses` — the known weakness of the PROOF-NAMING rule) and 69 are `_proof_n` renumberings in the Center modules a
    block was cut from (`TileBoundary` 18, `Threefold` 13, `CuspStabilizer` 10, `CollarParam` 9, `BasePlane` 5,
    `BaseDiscrete` 3, `Collar` 3, `Covering` 2, `CompactCore` 2, `Action` 2, `InnerCap` 1) plus the moved
    `properlyDiscontinuousSMul_of_free_open` itself (1; text verbatim, same `uses`);
  * **module moves (source declarations, 1-to-1)**: 29 pairs `old module -> new module` = exactly the moves of the
    table — `FreeProductTorsion → …FreeProduct.Torsion` 16, `OpenGluing → …Gluing.OpenEmbedding` 37,
    `Smooth.Gluing → …Manifold.Gluing.OpenEmbedding` 38, `CoveringNaturality → …Covering.Naturality` 3,
    `Smooth.QuotientManifold → …Covering.Quotient` 1 (`contMDiffOn_of_comp_of_image`), the 13 Morse modules
    (10 + 52 + 27 + 4 + 5 + 2 + 2 + 7 + 6 + 16 + 1 + 2 + 60 = 194), and the block moves
    (`ClosedCenter → …SimplyConnectedFirstHomology` 1, `ClosedCenterFundamentalGroup → …Opposite` 3 and
    `→ …MapOfEq` 6, `CuspEndFundamentalGroup → …MapOfEq` 4, `Covering → …UpperHalfPlaneDist` 1,
    `Smooth.OpenCenter → …MobiusSmooth` 4, `Smooth.Overlap → …MobiusSmooth` 1 and `→ …ContDiff.ComplexBasic` 1,
    `Smooth.ToricCap → …ContDiff.ComplexBasic` 1, `ToricCap.CollarParam → …ComplexExpInjective` 1,
    `ToricCap.Threefold → …ProdDiscrete` 2); `auxiliary constants that changed module: 263`.
* Name changes (all under the rename map of 140 entries, old → new, justification in the table): the `Glue` family
  (`Center.Native.` dropped, 2 files), the two chart lemmas of `Smooth/Gluing`, `contMDiffOn_of_comp_of_image`
  (→ `CoveringQuotient.`), and the 15 block-moved names (prefix dropped or Mathlib namespace).
