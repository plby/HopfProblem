# C4 Stage 6 progress (seat/stage6-complex-C4, from 729e943e)

Receipt: `COMPLEX-C4-STAGE6.md`. Supplier check done before B01 (909/909 resolve; no waits).
Node check tool: re-elaborate the node's ledger blocks with outputs renamed `X_q` and compare types
with the production constants (see receipt, "Boundary check method").

## Done
- C4-N01 (FiniteMarking: nativeTorusAction, nativeTorusAction_formula, marking) — 7b612c4e
- C4-N02 (Lib/Geometry/Complex/TorusFamily.lean: marked_family)
- C4-N03 (Lib/Geometry/Complex/AffineMap.lean: constant_affine)

## Next
- C4-N04 Lib/Geometry/Complex/FiniteQuotient.lean (finiteAtlas, finiteAtlas_cover, finiteAtlas_unique)

## Blocked / waiting
- none
