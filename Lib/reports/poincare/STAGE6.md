# Stage 6 receipt — Poincaré duality packet (`LIB_POINCARE_DUALITY`)

Seat `stage6-lib-poincare`, model Claude Opus 5.5 (`claude-opus-5-5`), effort: high.
Branch `seat/stage6-lib-poincare`, worktree `/home/goblin/hopf-stage6-lib-poincare`.

## Inputs verified before editing

* `git rev-parse HEAD` = `a3544ccf49db65ce1bef3a8e7f45737d5840d259` (expected `a3544ccf`): **match**.
* `sha256sum /home/goblin/s6-notes/S6-W1-W4/LIB_POINCARE_DUALITY_LEDGER.md` =
  `aa6850c2e29b7036cea54ae4a3ac4f7346cd0b34788fbcc23e9fd0833bc62d7b` (frozen GO hash): **match**.
* Toolchain Lean v4.33.0 through `/home/goblin/seats/stage6-lib-poincare/lake.sh` (cores 8–15).

## Boundaries

| Boundary | Commit | Outputs | Focused check | Axioms |
|---|---|---|---|---|
| B-N05 | (this commit) | `RelativeSingularHomology.mvSignChange`, `RelativeSingularHomology.mv_sign_conjugacy` (representation bodies as recorded) | `lake.sh build Lib.AlgebraicTopology.SingularHomology.Relative.MayerVietoris` → `Build completed successfully (8727 jobs)` | 2 probes ⊆ `[propext, Quot.sound]` |

## Returns

None so far.
