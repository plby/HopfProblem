# Cusp fibre — Stage 6 receipt

Seat `stage6-cusp-fibre`, worktree `/home/goblin/hopf-stage6-cusp-fibre`, branch
`seat/stage6-cusp-fibre` from `center/native`.

## Preconditions

- `git rev-parse HEAD` before editing: `2bef94762fe4a099892dd13b10ea7445f652c537` (equals the
  handoff head).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_LEDGER.md`:
  `74151c7237587528aa633966adfba9e13713596082b989e8f5e07aa6d833b118` (equals the reviewed hash).
- `sha256sum CENTER_NATIVE_CUSP_FIBRE_TEXTBOOK.md`:
  `c773ab0a748adb29fae4aafab3dfe4ed982fadd89db2130e976626509cbac7fb` (equals the handoff hash).
- Toolchain: Lean v4.33.0 through `/home/goblin/seats/stage6-cusp-fibre/lake.sh`.

## Boundaries

### B01 — N01, the standard marked A₂ model

- File: `Lib/Geometry/Toric/A2/Model.lean` (new, legacy header, namespace `Geometry.Toric.A2`),
  imported from `Lib.lean`.
- Outputs: the 56 public declarations of N01 (`L` … `Hpull`), with the recorded signatures.
  Inhabited: `height`, `deck`, `deck_chart`, `capRel`, `q`, `torusPoint`, `torusPoint_character`,
  `sectorMark`, `sectorMark_lift`, `marking_deck_displacement`. The choice made where the
  ledger leaves a body open: `torusPoint u = chart (0,0,true) ![u 2/(u 0 u 1), u 0, u 1]`;
  `sectorMark` descends the lifted marking `ℝ⁴ → Cap` along the covering `ℝ⁴ → F`
  (`coordinateProjection 4`, a quotient map), the integral shift `β` acting by the deck
  translation `(−β₁, β₀)`.
- Focused check: `lake.sh build Lib.Geometry.Toric.A2.Model` — exit 0, no warnings in the module.
- Axioms: `#print axioms` of all 56 outputs, each within `[propext, Classical.choice, Quot.sound]`
  (consumer probe importing the module, 56 lines, all standard).
- Commit: see below.
