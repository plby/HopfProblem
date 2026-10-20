# Torus cohomology ring — Stage 6 receipt

Model: Claude Opus 5.5. Seat `stage6-torus-ring`, branch `seat/stage6-torus-ring`.

## Verified inputs

- Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_TORUS_COHOMOLOGY_RING_LEDGER.md`:
  `sha256sum` = `f033d07a2d6af83d417afef8e6306e3aff135518fc11f7b4c04434e024f7dc2d`
  (equals the reviewed hash).
- Starting HEAD: `git rev-parse HEAD` = `75930f3bca77786819d804379750543b72308c51` (equals the
  recorded head of `center/native`).

Every boundary's signatures are copied verbatim from ledger §2; new declarations are placed in
a reopened `namespace SingularIntegralCohomology` carrying exactly the recorded
`open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains` context, legacy
header, no `public`/`private` modifiers.

## Boundaries

### TR001 / N01 — singular objects and evaluation

- File: `Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean` (extended; added import
  `Lib.AlgebraicTopology.SingularCochains.Vanishing` for the point computation).
- Outputs: `evaluation_natural`, `evaluation_eq_localUCT`, `pullback_homotopy`, `pullback_id`,
  `pullback_comp`, `pointCohSucc_subsingleton`, `pushforward_eq_singularHomologyMap` (proposed);
  `Coh`, `Hom`, `pullback`, `pushforward`, `evaluation` (reused, unchanged). Helper lemmas:
  `pullback_cocycleClass`, `pushforward_cycleClass`.
- Focused check: `lake.sh build Lib.AlgebraicTopology.SingularCochains.IntegralRing` —
  `Build completed successfully (8796 jobs).`
- Axioms: all 12 outputs `[propext, Classical.choice, Quot.sound]`.
