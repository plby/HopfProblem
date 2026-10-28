# C4 Stage 6 progress (seat/stage6-complex-C4, from 729e943e)

Receipt: `COMPLEX-C4-STAGE6.md`. Supplier check done before B01 (909/909 resolve; no waits).
Node check tool: re-elaborate the node's ledger blocks with outputs renamed `X_q` and compare types
with the production constants (see receipt, "Boundary check method").

## Done
- C4-N01 (FiniteMarking: nativeTorusAction, nativeTorusAction_formula, marking) — 7b612c4e
- C4-N02 (Lib/Geometry/Complex/TorusFamily.lean: marked_family)
- C4-N03 (Lib/Geometry/Complex/AffineMap.lean: constant_affine)
- C4-N04 (Lib/Geometry/Complex/FiniteQuotient.lean: finiteAtlas, finiteAtlas_cover, finiteAtlas_unique (the recorded type of finiteAtlas carries the section instances [T2Space M] [SecondCountableTopology M] twice; reproduced, overlapping-instance linter warning))
- C4-N05 (Lib/Geometry/Complex/ProperQuotient.lean: properAtlas, properAtlas_cover, properAtlas_descent (recorded properAtlas type carries [T2Space M] [SecondCountableTopology M] twice; reproduced))

## Next
- C4-N06 Lib/Geometry/Complex/FiniteAffine.lean (AffineData and 9 more)

## Blocked / waiting
- none
