# Stage 6 — `Solution.lean` proves the statement by the native proof

Base: `cf77cde5d65f6f68733950b85c0386499ea1fdaf` (center/native), branch `seat/stage6-solution-native`.
Seat: Claude Opus 5.5, high effort.

## Commits

| step | commit | content |
|---|---|---|
| 1 | `dc574f914` | `lakefile.toml`: `NativeSolution` in `defaultTargets` |
| 2 | `895d5022b` | `Solution.lean`: `import Hopf.Proof.Final` → `import NativeSolution` |
| 5 | `ad900e3aa` | `scripts/native_statement_check.lean`: also certifies `Solution` |
| 6 | (this commit) | register entry, this receipt, progress file |

Steps 3 and 4 are reports (below); they change no file.

## Diff of `Solution.lean` and `lakefile.toml` (against the base)

```diff
--- a/Solution.lean
+++ b/Solution.lean
@@ -56,7 +56,7 @@ Authors: Sebastian Kumar
 Copyright 2025 The Formal Conjectures Authors.
 -/
 
-import Hopf.Proof.Final
+import NativeSolution
 
 #print axioms Mathoverflow1973.mathoverflow_1973
 -- 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]
--- a/lakefile.toml
+++ b/lakefile.toml
@@ -1,6 +1,6 @@
 name = "HopfProblem"
 version = "0.1.0"
-defaultTargets = ["Challenge", "Solution", "S6Shortcuts", "Lib", "S6", "W4W1"]
+defaultTargets = ["Challenge", "Solution", "S6Shortcuts", "Lib", "S6", "W4W1", "NativeSolution"]
```

- `lake-manifest.json` sha256 `1b3760d57c800b69ae13e8f044c7fa8a53673dceeeb2348d14e9e605ff2d14b8`
  before step 1, after step 1, and after all checks (byte-identical).
- `Solution.lean` lines 1–57 (the header comment) sha256
  `4f207871ad2205971a64b040c50561797baad2c77caa7ed7907887fdceb4f54c` before and after: every byte kept.
  The `#print axioms` line and its expected comment are kept; the `#print` now reports at
  `Solution.lean:61:0` as before.

## Step 2 — consumers of `Solution` and the chosen form

Chosen form: **`import NativeSolution`** (the preferred form, mirroring the old file: one import and the
`#print axioms`).

Consumers found (`git grep` for `Solution`, `Challenge`, `Hopf.Proof.Final` over Lean, TOML, JSON,
scripts, shell files; there is no CI directory):

| consumer | what it needs | after the switch |
|---|---|---|
| `comparator/config.json` (`solution_module: "Solution"`, `theorem_names: ["Mathoverflow1973.mathoverflow_1973"]`) | Comparator runs `lake build Solution` and `lean4export Solution -- <names>`: the theorem must be **in the environment** of module `Solution`, not declared in the file itself (the old setup already declared it in `Hopf.Proof.Final`) | satisfied: the constant is the one declared in `NativeSolution`; statement certified equal to `Challenge`'s below |
| `lakefile.toml` (`defaultTargets`, `[[lean_lib]] Solution`, `[[require]] Comparator`) | builds `Solution` | unchanged except step 1 |
| `S6`, `S6Shortcuts` | do not import `Solution` | no effect |
| `Lib` (`scripts/lib_stock_census.py`, `scripts/lib_lint.py`) | forbid `Lib` importing `Solution` | no effect (still 0) |
| audits (`Lib.AxiomAudit`, `Shared.Proof.AxiomAudit`, `W4W1.AxiomAudit`, `Center.Proof.AxiomAudit`) | none imports `Solution` | no effect; the docstring of `Center/Proof/AxiomAudit.lean:265` ("`Solution.lean` probes the old proof's final theorem") is now stale — not edited (outside this seat's files) |
| modules importing both `Solution` and `Hopf.Proof.Final` | would see two declarations of `Mathoverflow1973.mathoverflow_1973` | **none** among built files. `Hopf.Proof.Final` was imported only by `Solution.lean`. Two historical probe transcripts import `Solution` (`Lib/docs/logs/C/C13-integrated-consumer-audit.lean.txt`, `Lib/docs/logs/C/C16_NamesProbe.lean.txt`); they are `.txt` logs, not built, and their old-proof names (e.g. `Mathoverflow1973.threefoldHomotopyEquiv`) are no longer reachable from `Solution` — they record history only |
| `scripts/split_solution.py`, `SPLIT_MANIFEST.json`, `PROVENANCE.md` | pin the hash of the *original* monolithic `Solution.lean` and refuse to run on a non-baseline file | historical tool of the move-only split; unaffected in function (it already refuses the post-split file) |
| `README.md:16` | an online type-check link to upstream `plby/HopfProblem`'s `Solution.lean` | points to the upstream repository, unaffected |

No consumer needs the theorem declared in `Solution.lean` itself, so the second form
(`import W4W1.NativeEndpoint` plus the copied statement) is not used. Importing `Challenge` and
`Solution` into one environment is impossible (same name declared twice), so the certificate imports
them separately (as the existing script did for `NativeSolution`).

## Step 3 — the old proof stays green and reachable

- `lake build Hopf.Proof.Final`: `Build completed successfully (9159 jobs)`; also inside the check
  `lake build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final` (10068 jobs). `Hopf/`
  not edited.
- Import-graph reachability (`import` lines, scratch script): the default targets
  (`Challenge Solution S6Shortcuts Lib S6 W4W1 NativeSolution`) reach **16 of the 17** modules of
  `Hopf/Proof` — all through `W4W1` (`W4W1/Center*.lean` import `Hopf.Proof.LCP.*`,
  `Hopf.Proof.Recognition` and the rest transitively) — but **not `Hopf.Proof.Final`**: it was
  imported only by `Solution.lean`. The same holds for the standard checks
  (`Lib Shared Center Center.Proof.AxiomAudit W4W1`, `Solution S6Shortcuts S6 Challenge`, the audits).
- So after the switch **no default target and no standard check reaches `Hopf.Proof.Final`**.
  Proposed one-line change (not made): the gate's chain becomes
  `lake build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final`
  (the check line of this brief). A lakefile alternative needs two lines (Lake's `defaultTargets`
  names targets, not modules, and `[[lean_lib]] Hopf` has no root module `Hopf.lean`):
  `roots = ["Hopf.Proof.Final"]` under `[[lean_lib]] name = "Hopf"` and `"Hopf"` in `defaultTargets`.
  Recommended: the gate line.
- **Correction (2026-11-22, after the Fable review):** the lakefile alternative above is wrong. Setting
  `roots = ["Hopf.Proof.Final"]` on the `Hopf` library would make Lake stop resolving every other
  `Hopf.*` module. The reviewer's proposal, an **owner decision, not applied**: a root of its own,
  `OldSolution.lean` (three lines: `import Hopf.Proof.Final`, `#print axioms
  Mathoverflow1973.mathoverflow_1973`, the expected-output comment), a `[[lean_lib]] name = "OldSolution"`
  entry, and `"OldSolution"` in `defaultTargets`; it would also restore an axiom probe for the old
  final theorem, which no file in the tree has after the switch. Recommended now: the gate line.

## Step 4 — attribution evidence (native closure of `Solution`'s `Mathoverflow1973.mathoverflow_1973`)

Closure: **141091 constants**. Prefix totals:

| prefix | constants |
|---|---|
| `Mathlib` | 99601 |
| `Lib` | 26477 |
| `Init` | 7875 |
| `Center` | 6808 |
| `Batteries` | 209 |
| `Shared` = `Shared.Proof` | 95 (`SphereTopology` 57, `Recognition.SixSphere` 30, `AlgebraicTopology.Hurewicz.DegreeSix` 5, `SingularHomology` 2, `AlgebraicTopology.Hurewicz.SphereGenerator` 1) |
| `W4W1` | 13 (`NativeCircuit` 7, `CarrierCircuit` 5, `NativeEndpoint` 1) |
| `Std` 7, `Aesop` 3, `Lean` 1 | |
| `NativeSolution` | 2 (`unitSphere`, `mathoverflow_1973`) |
| `Solution` | 0 |
| `Hopf`, `Hopf.Proof`, `Shared.Proof.LCP`, `Unused`, `W4W1.Legacy`, `W4W1.CenterNativeComplexAtlas` | **0** |

For comparison, the old closure (`Hopf.Proof.Final`'s theorem): 127069 constants — `Mathlib` 91568,
`Lib` 12378, `Shared.Proof` 5255 (of which `Shared.Proof.LCP` 5076), `Hopf` 9752 (`Hopf.Proof` 9735),
`Center` 0, `W4W1` 0. The two closures share 103662 constants; 37429 are native-only, 23407 old-only.

Method: a copy of `scripts/closure_count.lean` in the seat scratch that also writes `module<TAB>constant`
for the whole closure; the upstream carriers were located by `git grep -l` for `Kudryashov`,
`Sebastian Kumar`, `Formal Conjectures`, `33505`, `28246`, by provenance docstrings, and by the
provenance commit messages of the Lib moves (`685fd91af`, `f09e30484`, `a06fd193f`, `34ff4856d`).

| upstream source | repo modules carrying it | constants in native closure | status |
|---|---|---|---|
| Kudryashov, Mathlib PR 33505 (`RiemannMapping.lean`, `UnitDisc/Shift.lean`): Riemann mapping, Hurwitz, analytic factorization, normal families, unit-disc automorphisms | `Lib.Analysis.Complex.RiemannMapping.Steps` (64: `Complex.UnitDisc.shift*` — the `UnitDisc/Shift` material, Hurwitz `Complex.eqOn_const_or_injOn_of_tendstoLocallyUniformlyOn`, `Complex.eqOn_zero_or_forall_ne_zero_of_tendstoLocallyUniformlyOn`, analytic factorization `AnalyticOnNhd.exists_finset_eq_prod_smul_nonzero`, `Complex.circleIntegral_logDeriv_eq_finsum_analyticOrderNatAdd`); `Lib.Analysis.Complex.RiemannMapping.Existence` (28: normal-family compactness `RiemannMapping.isCompact_closure_of_bounded_holomorphic`, equicontinuity, `exists_maximal_normalizedMap`, `exists_bijOn_unitBall_deriv_ne_zero_map_eq_zero`, `riemannMap`) | **92** | **still applies** (same counts as in the old closure: 64, 29) |
| Mathlib v4.33.0 `RiemannMapping.lean` preliminary lemmas | `Lib.Analysis.Complex.RiemannMapping.Steps` (`Complex.exists_map_unitDisc_injOn_deriv_ne_zero₀`, `Complex.exist_map_unitDisc_injOn_deriv_ne_zero_norm_deriv_gt`, `…_preserves_nonzero`, `Complex.exists_mapsTo_unitBall_injOn_deriv_ne_zero`, `Complex.exists_injective_not_dense_image_deriv_ne_zero`; its docstring: two duplicate private Mathlib lemmas, decision Q6) | included in the 64 above | **still applies** |
| Kumar, Mathlib PR 28246 (`SimplyConnectedSphere.lean`, `VanKampen.lean`, `Path.lean`, `PartialEquiv.lean`) | `Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Basic` (110), `.PathValue` (115), `.Pushout` (11) — explicit Kumar notice; `Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere` (19: `EuclideanSphere.simplyConnectedSpace` and its lemmas); `Lib.Topology.Homotopy.LoopSubdivision` (18: the `Path`/`PartialEquiv` partition and loop lemmas, moved from `Hopf/SingularHomology` by `f09e30484`) | **273** (236 + 19 + 18) | **still applies** (old closure: 107 + 115 + 11 + 19 + 18 = 270). Built on it without notice: `VanKampen.TwoSimplyConnectedCover` 33, `.Surjectivity` 5, `.Character` 3 (project-written) |
| Formal Conjectures statement (`FormalConjectures/Mathoverflow/1973.lean`) | `NativeSolution` (notice present; `unitSphere`, `mathoverflow_1973`); `Challenge.lean` is the reference statement (not in the closure) | **2** | **still applies** |
| blanket copy of the full old header (move-only split of `plby/HopfProblem`; content is that project's own six-dimensional recognition, not the upstream material above) | `Lib.Geometry.Manifold.Morse.Recognition.MorseCancellation` 82, `Shared.Proof.SphereTopology` 57, `Shared.Proof.Recognition.SixSphere` 30, `Shared.Proof.SingularHomology` 2 (`homeomorphic_sixSphere_of_homotopySixSphere` and its Morse cancellation) | 171 | on the proof path; the notice is carried by the blanket copy, not by the content |
| same blanket header | every `Hopf.*` and `Hopf.Proof.*` module, `Shared.Proof.LCP.*`, `Shared.Proof.LatticeMatrices` | **0** | **no longer on the proof path (still in the repository)** |
| old-only Riemann-mapping pieces | `Shared.Proof.Analysis.Complex.RiemannMapping.{CornerRoots, DiscTriangle, SectorRoots, TriangleNormalization}`, `Lib…RiemannMapping.PrincipalRoot` | 0 (old: 5, 4, 26, 16, 20) | no longer on the proof path (still in the repository) |

Finding for the owner: `Lib/Analysis/Complex/RiemannMapping/Steps.lean`, `Existence.lean`,
`Lib/AlgebraicTopology/FundamentalGroupoid/SimplyConnectedSphere.lean` and
`Lib/Topology/Homotopy/LoopSubdivision.lean` carry the upstream material (by their declarations and the
provenance commit messages) but their file headers say only `Copyright (c) 2026 Fabian Franz` (the Lib
moves replaced the blanket header by the Lib header, "Named edits: Lib Mathlib header"). The Kumar
notice survives in-file only in `VanKampen/{Basic,PathValue,Pushout}`; the Kudryashov notice survives
in-file in no module of the native closure except through the blanket copies. The `Solution.lean`
header therefore remains the place where these attributions are carried for the native proof — and
they all still apply. Restoring the in-file notices in those four Lib files is a separate owner
decision (not done here).

### Proposed header (for the owner to accept or edit; not applied)

Only the second and third paragraphs change; everything from "The statement of the final result …"
to the end (Formal Conjectures, Kudryashov, v4.33.0, Kumar, the licence paragraph and all copyright
notices) stays byte-identical, because each of those sources is still on the native proof path.

```
/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

This file is a formalization of the claim that the six-sphere admits a complex
manifold structure compatible with its standard topology.

The proof is the native center construction of [OWNER: title and link of the
paper the native proof follows], building on "A compact complex threefold
fibred by tori over the projective line, and the six-sphere"
(https://alpo.ge/s6.pdf), originally shared by Levent Alpöge on X:
https://x.com/__alpoge__/status/2091639597193368014
The six-dimensional recognition theorem and parts of the library it uses come
from the earlier formalization https://github.com/plby/HopfProblem, of which
this repository is a reorganization; that formalization's own proof is kept,
unchanged, in Hopf/Proof.

The Lean code in this formalization is written by [OWNER: e.g. "AI models
(Codex and Claude) under the direction of Fabian Franz"].

The statement of the final result is adapted from the Formal Conjectures
… (unchanged from here to the end)
-/
```

**Remark (2026-11-22, after the Fable review; still not applied):** "that formalization's own proof is
kept, unchanged, in Hopf/Proof" is imprecise — the old final theorem's closure spans `Hopf` 9752,
`Shared.Proof` 5255 and `Lib` 12378 constants. The reviewer's wording: "that formalization's own proof is
kept, with its proof terms unchanged, as `Hopf/Proof/Final.lean` and the modules it imports
(`Hopf/Proof`, `Shared/Proof`, `Lib`)."

## Step 5 — certificates

`scripts/native_statement_check.lean` extended (sibling not needed): it imports `Challenge`,
`NativeSolution` and `Solution` as three separate environments.

```
$ lake env lean --run scripts/native_statement_check.lean
statement of mathoverflow_1973, Challenge = NativeSolution: true
type of unitSphere, Challenge = NativeSolution: true
value of unitSphere, Challenge = NativeSolution: true
Challenge statement with unitSphere unfolded = type of Center.Native.mathoverflow_1973_native: true
statement of mathoverflow_1973, Challenge = Solution: true
type of unitSphere, Challenge = Solution: true
value of unitSphere, Challenge = Solution: true
mathoverflow_1973 of Solution is declared in NativeSolution: true
proof of mathoverflow_1973, Solution = NativeSolution: true
exit 0
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 Hopf
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Hopf
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 Hopf.Proof
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Hopf.Proof
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 Shared.Proof.LCP
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Shared.Proof.LCP
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 Unused
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix Unused
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 W4W1.Legacy
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix W4W1.Legacy
$ lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 W4W1.CenterNativeComplexAtlas
closure of Mathoverflow1973.mathoverflow_1973: 141091 constants, 0 from modules with prefix W4W1.CenterNativeComplexAtlas
```

`#print axioms` (build output):
```
info: Solution.lean:61:0: 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]
info: NativeSolution.lean:43:0: 'Mathoverflow1973.mathoverflow_1973' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Correction (2026-11-22, after the Fable review):** the ninth line above compared `none == none`
(`ConstantInfo.value?` of a theorem is `none` unless `allowOpaque := true`). Fixed in `cb430e7f7`; the
script now prints ten lines, all `true`, exit 0:
```
statement of mathoverflow_1973, Challenge = NativeSolution: true
type of unitSphere, Challenge = NativeSolution: true
value of unitSphere, Challenge = NativeSolution: true
Challenge statement with unitSphere unfolded = type of Center.Native.mathoverflow_1973_native: true
statement of mathoverflow_1973, Challenge = Solution: true
type of unitSphere, Challenge = Solution: true
value of unitSphere, Challenge = Solution: true
mathoverflow_1973 of Solution is declared in NativeSolution: true
mathoverflow_1973 of Solution is a theorem without universe parameters: true
proof of mathoverflow_1973, Solution = NativeSolution: true
```
Ledger: "10 checks" in place of "9 checks". The stale prose of owner note 3 is fixed in `2a9322905`
(`Center/Proof/AxiomAudit.lean:265`) and `214b18aff` (`Shared/Proof/AxiomAudit.lean:37`).

Gate lines to add (after `lake build Challenge NativeSolution Solution`):
```
lake build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final
lake env lean --run scripts/native_statement_check.lean            # 9 lines, all true, exit 0
for p in Hopf Hopf.Proof Shared.Proof.LCP Unused W4W1.Legacy W4W1.CenterNativeComplexAtlas; do
  lake env lean --run scripts/closure_count.lean Solution Mathoverflow1973.mathoverflow_1973 $p
done                                                               # each: 141091 constants, 0 from …
```

## Checks

- `lake build` (default targets): `Build completed successfully (10231 jobs)`; `Challenge.lean:42:8`
  `sorry` warning only; the Lake wrapper reported no change of the shared package checkout; manifest
  hash unchanged. (Step 1 alone, before the switch: 10232 jobs — `Hopf.Proof.Final` left the default
  closure in step 2.)
- `lake build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10301 jobs)`.
- `lake build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final`:
  `Build completed successfully (10068 jobs)`.
- `lake build Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit Unused`:
  `Build completed successfully (10315 jobs)`.
- Axioms: every `#print axioms` output parsed (3494 probes in the first audit build, 13222 in the
  second): union `{propext, Classical.choice, Quot.sound}`; no `sorryAx`.
- Isolation greps: `Lib` → `Shared|Hopf|Center|W4W1`: 0; `Shared` → `Hopf|Center`: 0; `Center` → `Hopf`: 0.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- Forbidden tokens: the only `sorry` is `Challenge.lean` (token at line 46, the warning at 42:8). Two
  pre-existing `opaque` *definitions with values* (`W4W1/CenterR1ZeroCompactLift.lean:124`
  `productChartLiftData`, `W4W1/FreeCoverLift.lean:42` `freeCoverLiftConstruction`) exist at the base,
  are not stand-ins, and are in neither closure; untouched.

## Ledger items (for the HR ledger's H28 record)

- `Solution`'s `Mathoverflow1973.mathoverflow_1973` is the native theorem (`NativeSolution`, proved by
  `Center.Native.mathoverflow_1973_native`); closure 141091, 0 from `Hopf`/`Hopf.Proof`/`Shared.Proof.LCP`/
  `Unused`/`W4W1.Legacy`/`W4W1.CenterNativeComplexAtlas`; axioms the standard three.
- Statement certified expression-equal to `Challenge.lean`'s (and `unitSphere` equal) by
  `scripts/native_statement_check.lean` (9 checks).
- `NativeSolution` is a default target; manifest unchanged.
- The old proof is built only by an explicit `lake build Hopf.Proof.Final` (16 of 17 `Hopf/Proof`
  modules are still reached through `W4W1`).
- Upstream attributions of the header all still apply to the native closure (Kudryashov 92 constants,
  Kumar 273, Formal Conjectures 2).

## Deviations of form

- None in `Solution.lean` (preferred form). The certificate extends the existing script rather than
  adding a sibling. The progress file is `Center/reports/native/SOLUTION-NATIVE-PROGRESS.md` (next to
  the receipt, following the `*-PROGRESS.md` convention there).

## Owner notes

1. Header: all upstream notices remain applicable; the proposed header changes only the "mathematical
   content is drawn from …" and the "majority … written by Codex" paragraphs, with two `[OWNER: …]`
   slots (which paper the native proof follows; who wrote the code).
2. Four Lib files carry Kudryashov/Kumar material under a header naming only Fabian Franz (see step 4);
   restoring in-file notices there is a separate decision.
3. Stale prose (not edited, outside the named files): `Center/Proof/AxiomAudit.lean:265` says
   `Solution.lean` probes the old proof's final theorem.
4. Decide whether the old proof stays gated: recommended gate line in step 3.
