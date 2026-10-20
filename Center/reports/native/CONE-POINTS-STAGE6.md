# Stage 6 receipt — the cone-points packet

Model: Claude Fable 5.1 (high). Seat `stage6-cone-points`, worktree `/home/goblin/hopf-stage6-cone-points`,
branch `seat/stage6-cone-points`.

Verified before editing:

- `git rev-parse HEAD` = `2bef94762fe4a099892dd13b10ea7445f652c537` (the recorded branch head).
- `sha256sum CENTER_NATIVE_CONE_POINTS_LEDGER.md` = `f9c19765d4c2642f000633a5cde74ef82b7553eb909924484d3009b4e838a82c` (the reviewed hash).
- `sha256sum CENTER_NATIVE_CONE_POINTS_TEXTBOOK.md` = `2e009a8276e78df067317bdedfa5ca6a3ef51ce85f055a3396a7fb0a370ba37d`.

Every build ran through `/home/goblin/seats/stage6-cone-points/lake.sh` (cores 16–19, no `-j`) after
`export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=safe.directory GIT_CONFIG_VALUE_0='*'`. Axiom lines were
produced by `lake.sh env lean` on a scratch file printing `#print axioms` of every public output;
"within bounds" means every line is within `[propext, Classical.choice, Quot.sound]`.

## Boundaries

| Boundary | Node | Commit | Public outputs | Focused check | Axioms |
|---|---|---|---|---|---|
| B001 | N01a | `cbaa995a` | `Center.Native.FinitePoint.{order, matrix, translation, sign}` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B002 | N01b | `cbaa995a` | `Center.Native.FinitePoint.matrix_order` | same | within bounds |
| B003 | N01c | `cbaa995a` | `Center.Native.FinitePoint.matrix_translation` | same | within bounds |
| B004 | N01d | `cbaa995a` | `Center.Native.FinitePoint.matrix_det` | same | within bounds |
| B005 | N01e | `cbaa995a` | `Center.Native.FinitePoint.invariant_character` | same | within bounds |
| B006 | N01f | `de4d81f5` | `Center.Native.FinitePoint.{cyclicAction, cyclicAction_nat, cyclicMulAction, cyclicContinuous}` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B007 | N01g | `6ce448d0` | `Center.Native.FinitePoint.Space` | `lake.sh build Center.Native.FinitePointQuotients`: `Build completed successfully (8711 jobs).` | within bounds |
| B008 | N01h | `6ce448d0` | `Center.Native.FinitePoint.{orbitMap, orbitMap_apply}` | same | within bounds |
| B009 | N01k | `6ce448d0` | `Center.Native.FinitePoint.translation_character` | same | within bounds |

Representation helpers (not public outputs, same file): `order_pos`, `generatorMap`, `generatorMap_iterate`,
`generatorMap_iterate_order`, `continuous_generatorMap`, `generator`, `generator_apply`,
`generator_pow_apply`, `generator_pow_order` (B006).

## Returns

None so far.

## Final check lines

(pending)
