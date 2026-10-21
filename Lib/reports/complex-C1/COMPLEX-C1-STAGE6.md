# C1 — Stage 6 receipt: holomorphic gluing and quotients

Model: Claude Fable 5.1 (seat `stage6-complex-C1`, effort high). Date: 2026-10-21.

Worktree `/home/goblin/hopf-stage6-complex-C1`, branch `seat/stage6-complex-C1`.
Verified before editing: `git rev-parse HEAD` = `e001c3bc3c0f79efe420eb34105b1d1ea4754775`
(the brief's head); `sha256sum` of the ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_HOLOMORPHIC_GLUING_AND_QUOTIENTS_LEDGER.md` =
`29a4ef999a2f4152e4d1e5486a120680e9ef30ae989135f4d5b7199cdc5f61ce` (the reviewed hash).
Toolchain Lean v4.33.0, Lake 5, through `/home/goblin/seats/stage6-complex-C1/lake.sh` only.

## Boundaries

### C1-N01 — `Lib/Analysis/Calculus/ContDiff/ComplexBasic.lean`

- outputs: `ComplexManifold.holomorphic_id`, `ComplexManifold.holomorphic_comp`,
  `ComplexManifold.holomorphic_local`, `ComplexManifold.contDiffOn_infty_of_one` (signatures as
  recorded; legacy header, `noncomputable section`, namespace `ComplexManifold`).
- focused check: `lake.sh build Lib.Analysis.Calculus.ContDiff.ComplexBasic` →
  `Build completed successfully (8706 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`; the three helper lemmas
  likewise.
- note on the proof of `contDiffOn_infty_of_one` (textbook P004): the recorded dependency
  `DifferentiableOn.analyticOnNhd` is the one-variable Cauchy theorem (`f : ℂ → F`) and does not
  apply to `f : E → F`; the ledger's §1 records the promotion as a new theorem. The formal proof
  uses P004's ingredients in the derivative form: `fderiv_apply_eq_circleIntegral` (the
  one-variable Cauchy formula for the derivative along the complex line `x + t v`, from
  `DifferentiableOn.deriv_eq_smul_circleIntegral`), `contDiffOn_one_fderiv_apply`
  (differentiation under the circle integral, `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  so every directional derivative of a `C^1` map is `C^1`), and `contDiffOn_succ_of_one`
  (induction on the order via `contDiffOn_succ_iff_fderiv_of_isOpen` and `contDiffOn_clm_apply`,
  which needs `FiniteDimensional ℂ E`). No power-series expansion is formalized; the conclusion
  `ContDiffOn ℂ ∞ f s` is exactly the recorded statement. Suggested Stage-1 addendum to P004: the
  sentence "equivalently, the derivative form of the one-variable formula shows that every
  directional derivative of a `C^1` map is again `C^1`, and induction gives all orders".
- commit: `fb5f5453`.

### C1-N02 — `Lib/Geometry/Complex/Atlas.lean` (new module)

- outputs: `ComplexManifold.maxAtlas`, `ComplexManifold.crossCompatible`,
  `ComplexManifold.maxAtlas_eq_iff`, `ComplexManifold.identity_structomorph_iff` (signatures as
  recorded; legacy header). Module registered in `Lib.lean`, probes in `Lib/AxiomAudit.lean`.
- focused check: `lake.sh build Lib.Geometry.Complex.Atlas` → `Build completed successfully (8708 jobs).`
- axioms: all four outputs `[propext, Classical.choice, Quot.sound]`.
- commit: see the git log (`feat(Lib): … (C1-N02)`).

## Returns

- none so far.

## Standard checks

- pending (run before the final message).
