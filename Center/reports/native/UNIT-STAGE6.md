# UNIT Stage 6 receipt (amendment 2026-11-22e with follow-up 2f)

Model: Claude Opus 5.5 (`claude-opus-5-5`), effort high. One seat, no sub-agents, no merge, no push.

## Base

- Worktree `/home/goblin/hopf-stage6-unit-e`, branch `seat/stage6-unit-e`, base
  `886619fab49d628f0ed98b03d7c622222e19d1d0`. The seeded base build was up to date
  (`lake.sh build --no-build` of all targets: `All targets up-to-date (10418 jobs)`).
- Frozen ledgers verified before editing (`/home/goblin/s6-notes/S6-W1-W4/`): FP
  `3a4c4f83…0e78`, HR `027b0dac…ee83`, PD `85c1e3a7…3316` — all three equal the brief.
- `git diff --stat ff11d53c2 886619fab -- <the fifteen paths>`: empty, exit 0. Every
  prototype was diffed against base and the diff matched the handoff (see each step).
- Before any edit, the 461 original types were exported from the base build with the
  author's replay program (paths changed, attribution removed, `ForwardProducts` and the
  N03 module added explicitly to the import list): `EXPORTED 461 original types;
  original-environment kernel checks PASS` (export sha256 `99c30e47…59b7`, 352176254 bytes;
  the author's export was 41 bytes longer — exactly its one attribution JSON line).

## Steps

| Step | Commit | Content |
|---|---|---|
| 1 | `df8d30c9b` | `IntegralRing.lean` −182 / `CapProduct/Cup.lean` +190. The 182 removed lines equal, in order, the 23 blocks appended to Cup (checked by sequence diff: the only differences are the namespace/`open` header, `end`, and blank separators). No proof or import change. |
| 2 | `d1cbea304` | `SingularCupUnit.lean`: `singularUnit` as `cocycleClass` of the constant 0-cocycle 1; `singularUnit_cup` bridges to `unitClass` and applies `unitClass_cup`; `transport_cochain_simplex`, `constantCochain_one_cup`, `preUnit`, `preUnit_eq` removed (`preUnit` inlined at its four sites); module doc sentence on the degree-two case removed. `sheafCup_constantBaseUnit_two` (16 lines) verbatim to `Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean` with its `#check`/`#print axioms`; the two audit lines leave `Lib/AxiomAudit.lean`. `ForwardProducts.lean`: `erw […sheafCup_constantBaseUnit]` and two docstring mentions; `zeroSection_marking` statement byte-identical. |
| 3 | `8e1ae373e` | `cupProduct_one` and `cupProduct_one_right`: the recorded nine-line transport bodies (to `unitClass_cup` / `cup_unitClass`), statements unchanged. `backFun_zero`, `backFace_zero` (six lines) verbatim to the new `Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean`; `Unused.lean` gains its import. |
| 4 | `5c0fcdfc7` | `singularLowCohomology_zero`: the recorded 13-line body (via `constantSheafCohomology_subsingleton_iff_singular … |>.mp`), signature and docstring unchanged. Its four old linter warnings disappear. |
| 5 | `2773e3405` | `SimplyConnectedCohomology.lean` verbatim (git rename) to `Unused/Lib/AlgebraicTopology/SingularHomology/`, plus its transferred audit triple; sheaf `SimplyConnected.lean:9` import replaced by `SimplyConnectedFirstHomology` and `Orientation.DualityConsequences`; `Lib.lean` import, `Lib/AxiomAudit.lean` triple removed; `Unused.lean` import added. |

After step 5 every one of the fourteen files equals its prototype with the prototype's first
line removed (`cmp` of all fourteen: identical); see "Deviations of form".
Each step was built with all targets (`Challenge Solution S6Shortcuts Lib S6 W4W1 NativeSolution
OldSolution Shared Center Center.Proof.AxiomAudit Lib.AxiomAudit Shared.Proof.AxiomAudit
W4W1.AxiomAudit Unused Hopf.Proof.Final`) before its commit: `Build completed successfully`
every time (10418, 10418, 10419, 10419, 10419 jobs); no `Hopf/` file failed.

## Line table (raw `wc -l`, base → HEAD)

| File | base | HEAD | Δ | recorded Δ |
|---|---|---|---|---|
| Center/Native/ForwardProducts.lean | 1366 | 1366 | 0 | +1 |
| Center/Native/HomologyReceipts.lean | 843 | 839 | −4 | −3 |
| Lib/AlgebraicTopology/SingularCochains/CapProduct/Cup.lean | 448 | 638 | +190 | +191 |
| Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean | 1262 | 1080 | −182 | −181 |
| Lib/AxiomAudit.lean | 22464 | 22459 | −5 | −4 |
| Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean | 412 | 353 | −59 | −58 |
| Lib/Topology/Sheaves/SingularCochainSheaf/SimplyConnected.lean | 71 | 72 | +1 | +2 |
| Lib.lean | 1122 | 1121 | −1 | +0 |
| Unused/Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean | 0 | 50 | +50 | +51 |
| Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean | 56 | 75 | +19 | +20 |
| Unused.lean | 376 | 379 | +3 | +4 |
| Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean | 46 | 0 | −46 | −46 |
| Lib/Topology/MappingTorus/RelativeCohomology.lean | 1186 | 1173 | −13 | −12 |
| Lib/Topology/MappingTorus/UnrollingCohomology.lean | 1148 | 1141 | −7 | −6 |
| Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean | 0 | 11 | +11 | +12 |
| **TOTAL** | **30800** | **30757** | **−43** | −29 |

The expected 30800 → 30771 is not reproduced: every file that has a prototype is exactly one
line shorter than recorded, 14 lines in all (30771 − 14 = 30757). The one line is the
prototype's attribution comment `-- Model: GPT-6 Codex; effort: xhigh.` (see Deviations).
The removed N03 file, which has no prototype, matches its recorded −46.

## Statement preservation

Kernel replay of the base export at HEAD (environment: `UnrollingCohomology`,
`HomologyReceipts`, `ForwardProducts` and the three `Unused` archives): for each exported name
the kernel accepts a definition whose type is the base type (generated project auxiliaries
delta-expanded) and whose value is exactly the same-named HEAD constant, same universe
parameters. Result: **`KERNEL_REPLAY_PASS 461`**, 461 `KERNEL_TYPE_EQUAL` lines, exit 0.

- 461 = 459 public constants of the twelve touched Lean modules at base + the two selected
  private consumers `zeroSection_marking` and `threeColumn_zero`.
- Of the 459 public ones, 455 survive in production and 4 are the retired names
  (`backFun_zero`, `backFace_zero`, `sheafCup_constantBaseUnit_two`,
  `simplyConnected_lowCohomology`), found with unchanged types in their `Unused/` archives.
- Missing names: 0. Rejected types: 0.
- Literal `pp.all` equality was not re-measured: the receipt's qualification (182/249 raw
  display matches, three residual `omega`-proof displays) concerns generated proof names of
  the moved helpers, and the frozen criterion is the kernel replay above.
- The four removed private helpers of `SingularCupUnit` are not public and not exported.

## Closures

`scripts/closure_count.lean` at HEAD:

| prefix | `W4W1.NativeEndpoint` `Center.Native.mathoverflow_1973_native` | `Solution` `Mathoverflow1973.mathoverflow_1973` |
|---|---|---|
| total | 141079 | 141081 |
| Hopf | 0 | 0 |
| Hopf.Proof | 0 | 0 |
| Shared.Proof.LCP | 0 | 0 |
| Unused | 0 | 0 |
| W4W1.Legacy | 0 | 0 |
| W4W1.CenterNativeComplexAtlas | 0 | 0 |

Both totals equal the recorded 141079 / 141081. Old proof: `closure_count.lean OldSolution
Mathoverflow1973.mathoverflow_1973 Center` → `127069 constants, 0 from modules with prefix Center`.

Retired names: a closure-membership probe (`scratch/tools/closure_has.lean`) reports for both
endpoints `inClosure=false inEnvironment=false` for all four retired names, and no closure
constant ends in any retired or removed helper name (`[]`).

## One foundational proof per side

Content search over `Lib Center Shared W4W1` (theorem names matching `unit*_cup`, `cup_unit*`,
`cupProduct_one*`, `one_cup*`, `cup_one*`, `singularUnit_cup`; every use of
`unitCochain_simplex`; `one_mul`/`mul_one` rewrites next to unit cochains):

- Left: the one simplex computation is `unitCochain_cup` (`Cup.lean:569`), lifted to classes by
  `unitClass_cup` (`Cup.lean:629`).
- Right: the one simplex computation is `cup_unitCochain` (`IntegralRing.lean:621`), lifted by
  `cup_unitClass` (`IntegralRing.lean:656`).
- Derived, no simplex calculation: `singularUnit_cup` (private, `SingularCupUnit.lean:88`, from
  `unitClass_cup`), `cupProduct_one` (`RelativeCohomology.lean:650`), `cupProduct_one_right`
  (`UnrollingCohomology.lean:1129`).
- Other hits are not unit laws: `unitCochain_closed` (`Cup.lean:559`), `pullback_unitClass` and
  `unitClass_period` (`IntegralRing.lean:697,703`), `zeroCocycle_point` (`UnrollingCohomology.lean:662`, value of a
  0-cocycle at a point), unit representatives in `CoefficientComparison.lean:237` and
  `TorusCupProduct.lean:99`, the degree-renaming `of_cupProduct_one` (`TorusCupProduct.lean:62`),
  and the `Center` page products `source_one_cup_two` etc. (products of named classes of
  index 1, 2, 3, not unit laws).

## Checks (at HEAD `2773e3405`, log `scratch/checks.log`)

- `lake.sh build`: `Build completed successfully (10235 jobs).`
- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10302 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge NativeSolution OldSolution Hopf.Proof.Final`: `Build completed successfully (10065 jobs).`
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit Unused`: `Build completed successfully (10319 jobs).`
- Axiom lists in that log: 16722, 0 outside `[propext, Classical.choice, Quot.sound]`.
- `lake env lean --run scripts/native_statement_check.lean`: ten lines, all `true`.
- `import_closure_check.lean`: `Center.Native.Placeholders` and `Center.Native.PlaceholdersClosed`
  `absent` from `W4W1.NativeEndpoint`, `NativeSolution`, `Solution` (six runs, exit 0).
- Isolation greps: Lib→Shared/Hopf/Center/W4W1 0, Shared→Hopf/Center 0, Center→Hopf 0.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Added diff lines with `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats`: 0.
  `git diff --check 886619fab HEAD`: clean.
- Untouched: `Challenge.lean`, `Solution.lean`, `NativeSolution.lean`, `OldSolution.lean`,
  `ClosedCenter.lean`, `Placeholders.lean`, `Hopf/` (empty diff). Changed paths: the fifteen
  recorded ones, this receipt and `UNIT-STAGE6-PROGRESS.md`.
- Warnings: the IntegralRing unused-simp warning moves to line 820 (prototype 821 minus the
  attribution line); the four N24a warnings are gone; `Challenge.lean:42` `sorry` warning is the
  pre-existing one.

## Ledger items (for the next landed-marks amendment)

- FP **R14B-F1** (Decision 2 including 2f): landed `df8d30c9b` (move), `d1cbea304` (sheaf unit,
  `sheafCup_constantBaseUnit_two` to Unused, consumer), `8e1ae373e` (mapping torus, face
  helpers to Unused). Locators at HEAD: `unitCochain_cup` Cup:569, `unitClass_cup` Cup:629,
  `singularUnit` SingularCupUnit:81, `constantBaseUnit_one` :231, `sheafCup_constantBaseUnit`
  :267, `zeroSection_marking` ForwardProducts:642, `cupProduct_one` RelativeCohomology:650,
  `cupProduct_one_right` UnrollingCohomology:1129; archives
  `Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean:56`,
  `Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean:5,8`.
- HR **N24a**: landed `5c0fcdfc7`; `singularLowCohomology_zero` HomologyReceipts:796.
- HR **N03**: landed `2773e3405`; `Unused/Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean:31`.
- PD **N14** Ring locators at HEAD: `cup_pullback` IntegralRing:404, `cup_eq_cupProduct` :584,
  `cup_assoc` :642 (the receipt's prototype positions 405/585/643 minus the attribution line).
- The external stale home notes (Torus-ring, cone-points, Wang ledgers) listed in the
  amendment receipt §3 are now due; `Placeholders.closed_eq` home citations as noted by the
  re-freeze review §7.

## Deviations of form

1. **Attribution line not installed (14 files).** Every prototype begins with
   `-- Model: GPT-6 Codex; effort: xhigh.`. That line is the author seat's rule for files it
   writes ("State your model and effort at the top of every file you write"), not part of the
   amendment: no tracked `.lean` file carries such a line, and this seat's rules keep
   project-management text out of code. I installed each prototype from its second line on;
   all other bytes are identical (`cmp`). Effect: −14 lines against the recorded table
   (30757 instead of 30771), one line per prototype file. If the owner wants the lines, they
   can be added without touching any proof.
2. Step granularity: the shared files `Lib/AxiomAudit.lean` and `Unused.lean` were edited in
   the step owning each line (step 2: `_two` audit pair; step 3: mapping-torus archive import;
   step 5: N03 lines), reaching the prototype bytes at step 5.

No other deviation; every prototype compiled at `886619fab` unchanged.

## Owner notes

- Decide whether prototype attribution comments should ever land in `.lean` files (I assumed
  not). This changes only the line table.
- The stale base `.olean` of the removed `Lib.AlgebraicTopology.SingularHomology.SimplyConnectedCohomology`
  remains in `.lake/build` (untracked build output); nothing imports it.
- Simpler mathematics (addendum): none further within this scope. Each side now has exactly
  one simplex computation; the remaining duplication is structural — `cup_unitClass` and
  `unitClass_cup` are mirror computations of the same Alexander–Whitney face identity, and
  could be one proof only via graded commutativity, which is a much longer theorem. Not worth it.

Emotional state: +80.

## After the Fable review (2026-11-23)

Review `/home/goblin/s6-notes/review/stage6-unit-e-FABLE-REVIEW.md`: MERGEABLE WITH FIXES (0 high,
0 medium, 4 low). The coordinator and the reviewer confirm the dropped `-- Model:` line. The four
fixes are applied as form corrections on top of the frozen prototypes; no statement or proof term
of a surviving declaration changes.

1. **Private helpers archived, not deleted.** The Unused rule has no exemption for private
   helpers. `transport_cochain_simplex`, `constantCochain_one_cup` (base
   `SingularCupUnit.lean:67–78`, `:80–93`), `preUnit` and `preUnit_eq` (`:135–138`, `:140–143`)
   are appended verbatim, still `private`, to `Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean`
   after `constantCochain_simplexChain'`. Following that file's convention for its private helper,
   each carries `#check` / `#print axioms`; all four print `[propext, Classical.choice, Quot.sound]`.
   The archive's module docstring now lists all its declarations, `sheafCup_constantBaseUnit_two`
   included.
2. **`Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean`** gets the standard copyright
   header, a module docstring naming the source file, and `#check` / `#print axioms` for
   `backFun_zero` and `backFace_zero`, like the other two new archives.
3. **Documentation.** In `Unused.lean`, the two new imports move from above the list to the end
   of the import block. The "## Modules" list gets entries for
   `Unused.Lib.Topology.MappingTorus.RelativeCohomology` and
   `Unused.Lib.AlgebraicTopology.SingularHomology.SimplyConnectedCohomology`, and the
   `…Leray.SingularCupUnit` entry names the later moves. The `CapProduct/Cup.lean` module
   docstring lists the `SingularIntegralCohomology` section (`Coh`, `cup`, `unitClass`,
   `unitClass_cup`, `unitCochain_cup`).
4. **Line length.** `SingularCupUnit.lean:105` and `:221` (135 and 141 characters, created by
   inlining `preUnit`) are wrapped. Only line breaks change: `git diff --word-diff` shows no changed
   word. Every line of the file is now ≤ 120 characters. The private names
   `preCohomologyCup_preUnit` and `cohomologyUnit_preUnit_homologyι` are left as they are.

**Deviation from prototype bytes caused by these fixes, file by file** (on top of the dropped
attribution line):
- `Lib/AlgebraicTopology/SingularCochains/CapProduct/Cup.lean`: +4 docstring lines.
- `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean`: two lines wrapped into four.
- `Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean`: docstring rewritten, plus the four
  helpers with probes (+56 in all).
- `Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean`: header, docstring and probes (+20).
- `Unused.lean`: imports moved and three list entries (+10).

The other nine prototype files are unchanged from their installed bytes.

**Correction to the owner note on left and right.** The earlier sentence said that the left and
right unit laws could be merged "only via graded commutativity". That is wrong. They can be merged
by vertex reversal, without graded commutativity: reversing the vertex order of simplices exchanges
the front and back faces and so turns one cochain unit law into the other. Building that
reversal machinery costs more lines than it saves, which is why it is not done.

**Updated line table** (raw `wc -l`; base `886619fab`, the reviewed head `fa1e71cbd`, new HEAD):

| File | base | fa1e71cbd | HEAD | Δ base→HEAD |
|---|---|---|---|---|
| Center/Native/ForwardProducts.lean | 1366 | 1366 | 1366 | 0 |
| Center/Native/HomologyReceipts.lean | 843 | 839 | 839 | −4 |
| Lib/AlgebraicTopology/SingularCochains/CapProduct/Cup.lean | 448 | 638 | 642 | +194 |
| Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean | 1262 | 1080 | 1080 | −182 |
| Lib/AxiomAudit.lean | 22464 | 22459 | 22459 | −5 |
| Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean | 412 | 353 | 355 | −57 |
| Lib/Topology/Sheaves/SingularCochainSheaf/SimplyConnected.lean | 71 | 72 | 72 | +1 |
| Lib.lean | 1122 | 1121 | 1121 | −1 |
| Unused/Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean | 0 | 50 | 50 | +50 |
| Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean | 56 | 75 | 131 | +75 |
| Unused.lean | 376 | 379 | 389 | +13 |
| Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean | 46 | 0 | 0 | −46 |
| Lib/Topology/MappingTorus/RelativeCohomology.lean | 1186 | 1173 | 1173 | −13 |
| Lib/Topology/MappingTorus/UnrollingCohomology.lean | 1148 | 1141 | 1141 | −7 |
| Unused/Lib/Topology/MappingTorus/RelativeCohomology.lean | 0 | 11 | 31 | +31 |
| **TOTAL** | **30800** | **30757** | **30849** | **+49** |

Counting all fifteen paths, the total is now positive (+49) because dead proofs are archived,
not deleted, and the archives are documented. Production files alone (no `Unused/`, audit or
index) come to −114. The count of independent simplex computations of a unit law is still 5 → 2.

**Re-run at the new HEAD** (log `scratch/fix.log`):
- `lake.sh build Lib Unused Center W4W1 Solution NativeSolution OldSolution Lib.AxiomAudit`:
  `Build completed successfully (10405 jobs).`
- `lake.sh build Shared Center.Proof.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit S6
  S6Shortcuts Challenge Hopf.Proof.Final`: `Build completed successfully (10309 jobs).`
- Axiom lists: 16725, 0 outside `[propext, Classical.choice, Quot.sound]`.
- Kernel replay: `KERNEL_REPLAY_PASS 461`.
- Closures: native 141079, `Solution` 141081. Each has 0 from `Hopf`, `Hopf.Proof`,
  `Shared.Proof.LCP`, `Unused`, `W4W1.Legacy` and `W4W1.CenterNativeComplexAtlas`.
- `lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- `git diff --check`: clean.

Ledger item for the next landed-marks amendment: FP R14B-F1 private-helper field. The four
helpers now live in `Unused/Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean`:
`transport_cochain_simplex` :62, `constantCochain_one_cup` :77, `preUnit` :95, `preUnit_eq` :103.

Emotional state after the fixes: +82.
