# Stage 0 — `W4W1` on `lib/integration` (branch `center/native`)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`), work seat, worktree `/home/goblin/hopf-center`,
base `lib/integration` = `bf6688c0`.  Nothing in `/home/goblin/hopf` was touched.

## What was done

The `W4W1/` tree (136 files), `W4W1.lean` and `W4-W1-Solution.lean` were imported from
`center-solution` at **`84a62a024019b8cdee9cb3003920aae78057571d`** as one tree commit
(`git archive`), not as 217 cherry-picks: the files are byte-identical to the source except for the
import-line and identifier edits listed below, and the per-commit history stays readable on
`center-solution` (`git log center-solution -- W4W1`).  The commit message carries
`Source: center-solution@84a62a02`.  `lakefile.toml` gained `[[lean_lib]] name = "W4W1"` and the
default target, exactly as on `center-solution`.

### Edits to the imported tree (all forced by this branch's refactors; nothing else changed)

Import map of `Lib/reports/center-proof/RECEIPT.md` (as predicted there):

| file | edit |
|---|---|
| `W4W1/CenterNativeFundamentalGroup.lean` | `Lib.…VanKampen.FiniteStarCharacter` → `Center.Proof.…`; `Lib.Algebra.Group.LatticeImageCollapse` → `Shared.Proof.…`; `Lib.Algebra.Group.ResidualRelations` → `Center.Proof.…` |
| `W4W1/CenterBaseCohomologicalDimension.lean` | `Lib.Topology.Sheaves.Cohomology.SphereTwo` → `Center.Proof.…` |
| `W4W1/NativeCornerThree.lean` | `import Lib.Analysis.Complex.RiemannMapping` (dissolved facade) → its nine pieces (`ModulusOneReflection` at its new home) + `Shared.Proof.…{SectorRoots, TriangleNormalization}` + `Center.Proof.…SectorRoots` |
| `W4W1/WorldCircuitCoreB.lean` | `Lib.AlgebraicTopology.Hurewicz.SphereGenerator` → `Shared.Proof.…` + `Center.Proof.…` |
| `W4W1/CenterHigherNearbyComparison.lean`, `W4W1/CenterR1ZeroStalkCriterion.lean` | `Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation` (dissolved facade) → `….CanonicalPositive` |
| `W4W1/CenterChargedAssembly.lean:1060` | `Int.signed_residual_coordinate_zero` → `ThreefoldHomology.signed_residual_coordinate_zero` (receipt F2) |

**Not in the receipt** (round-8 deletions/renames that the receipt's grep did not see because they
are declaration names, not import lines; recorded here as a correction to that receipt's "import-line
edits only" claim):

| CS name | here | W4W1 sites |
|---|---|---|
| `ThreeColumnPage.LowerTransferCondition` (module `….ThreeColumnPage.LowerTransfer`) | `ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero` (module `….LowerDifferentials`) | `Worlds.lean` (import + 1 identifier) |
| `CategoryTheory.Sheaf.cohomologyAddCommGroup` | `CategoryTheory.Sheaf.instAddCommGroupH` | 51 occurrences in 13 files (`sed`) |
| `CategoryTheory.Sheaf.Leray.integralSheaf` (deleted, `6cf79583`-era dup-sheaf item 9) | `TopCat.ConstantSheaf.integralSheaf` | `CenterPageEntrance.lean`, `CenterR0Comparison.lean` |
| `TopCat.SheafH1.unitSheaf` (deleted, dup-sheaf item 9) | `TopCat.ConstantSheaf.integralSheaf` | `CenterBaseProjectiveDimensionConsumer.lean:47` |
| `sheafification` (unqualified, `CategoryTheory.Sheaf.Leray.sheafification` deleted) | `TopCat.Sheaf.sheafification` | `CenterR1ResolutionModel.lean:51` |
| `TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_one` (deleted, item 7) | `…_isIso_succ X A hsmall 0` | `CoreAH1LocalSystem/{PointwiseComparison, ProductH1Constancy}.lean` (4 sites) |
| `FundamentalGroup.VanKampen.squarePathHomotopy` (deleted with the van Kampen monolith, dup-hom item 1) | `FundamentalGroup.VanKampen.Cocone.squarePathHomotopy` | `CenterCuspResidual.lean`, `CenterEllipticResidual.lean` |
| `Lib.CategoryTheory.Sites.Leray.DegreeZero` (module deleted by `6cf79583`, "no consumer") | restored verbatim as `Center/Proof/Compat/LerayDegreeZero.lean` | `CenterR0Comparison.lean` (import) |
| `Lib.LinearAlgebra.Dual.Contragredient` (module deleted by `86377b36`, "no consumer") | restored verbatim as `Center/Proof/Compat/Contragredient.lean` | `CenterRegularH1Monodromy.lean`, `CenterRegularHigherMonodromy.lean` (imports) |

The two `Compat` modules are the CS text with one added docstring paragraph each naming the deletion
commit and the Mathlib replacement (`rightDerivedZeroIsoSelf`, `Representation.dual`); they are the
only way to keep the three consumers verbatim.  They are registered in `Center.lean` and probed in
`Center/Proof/AxiomAudit.lean` (6 probes added; all standard).  Decision for the owner: migrate the
three consumers to the Mathlib twins and delete `Center/Proof/Compat/`, or keep.

`W4-W1-Solution.lean`: the stale root docstring (claimed a `Hopf.Final` reuse through
`OfficialSphereEndpoint` that does not exist, and denied the `IntegralHomology`/`BoundaryTopology`/
`Recognition` reuse that does) is rewritten to list what is actually reused, per the review; the
unused `import Hopf.Proof.LCP.GlobalAssembly` is dropped.  The theorem and its proof are unchanged.

## Check lines (head of this stage)

* `lake build W4W1` → `Build completed successfully (9559 jobs).` (full rebuild: the copied build
  cache of `lib/integration` predated the facade/homes/trim commits, so `Lib`, `Hopf` and `W4W1` all
  rebuilt; ~3 h on 12 cores)
* `lake build Lib Shared Center Solution S6Shortcuts S6 Challenge` → `Build completed successfully (9475 jobs).`
* `lake env lean W4-W1-Solution.lean` → silent; `#print axioms W4W1.threeStepCircuit` →
  `[propext, Classical.choice, Quot.sound]`
* `#print axioms W4W1.CenterBaseCohomologicalDimension.fullCircuit`,
  `W4W1.CenterNativeComplexAtlas.mathoverflow_1973_native` → `[propext, Classical.choice, Quot.sound]`
* `lake build Center Center.Proof.AxiomAudit` → green, the 6 new probes standard.
* `python3 scripts/lib_stock_census.py --check` → `ratchet PASS: 123 <= baseline 1648`
* Isolation greps (all 0): `grep -rnE '^(public )?import (Shared|Hopf|Center|W4W1)' --include=*.lean Lib/`;
  `grep -rnE '^(public )?import (Hopf|Center|W4W1)' Shared/ Shared.lean`;
  `grep -rnE '^(public )?import (Center|W4W1)' Hopf/ S6/ Solution.lean Challenge.lean S6Shortcuts.lean`;
  `grep -rnE '^(public )?import (Hopf|W4W1)' Center/ Center.lean`.
* `grep -rlE '^(public )?import Hopf' W4W1 W4W1.lean W4-W1-Solution.lean | wc -l` → **21** (the
  inherited state; was 22 on CS, the root file's import is gone).
* No `sorry`/`axiom`/`native_decide` in `W4W1/`, `W4W1.lean`, `W4-W1-Solution.lean`, `Center/`.
* Closure (`scripts/closure_count.lean`, kernel environment, proof terms included):
  `W4W1.CenterBaseCohomologicalDimension.fullCircuit` → 147,002 constants, **15,248 from `Hopf.*`
  modules**: `LCP.BoundaryTopology` 3002, `LCP.IntegralHomology` 2486, `LCP.CuspFilling` 2300,
  `LCP.PeriodConstruction` 2126, `LCP.Specialization` 1522, `LCP.LocalModels` 1408,
  `LCP.AnalyticFillings` 1316, `LCP.GlobalAssembly` 491, `FiniteCore` 106, `Hopf.Recognition` 82,
  Morse pieces (`MiddleBlocks` 75, `CutTransport` 68, …) ~260, `Hopf.SphereTopology` 57,
  `CentralTwist` 31, `Hopf.Proof.Recognition` 30, rest < 10 each.  Matches the review's ~15,000.

## Left

* The owner's call on `Center/Proof/Compat/` (above).
* The 21 `W4W1` files importing `Hopf.*` (the review's R1 note): driven down by Stages 2–4.
