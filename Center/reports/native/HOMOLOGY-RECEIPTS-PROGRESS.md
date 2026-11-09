# Homology receipts Stage 6 — progress

Branch `seat/stage6-homology-receipts`, base `83efa81164fdc91a848c6bd41be0b10e0bdbfc8a` (center/native,
verified at start). Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md`,
SHA-256 `8890f1156a24d1ad23da5f63c4a40d7c35ed7f6ae630fe76f0cd3191c320c3e2` (verified at start,
2026-11-09T00:44+01:00). Signature skeletons: `/home/goblin/seats/align-homology-receipts-2/scratch/*_InterfaceCheck.lean.txt`.
Worklist: ledger §3 (boundaries H01…H27 in the §3 `order`). A boundary listed under Done without a
hash is the commit that carries that line.

## Done
- H01 (N01, `Center/Native/HomologyTopology.lean`): 427db512
- H02 (N01a, same file; helper `isConnected_fibre_zero`): 48c4e73d
- H03 (N03, `Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean`, `Lib/Topology/Sheaves/SingularCochainSheaf/SimplyConnected.lean`): 941a49b1
- H04 (N04, `Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean`): 2912991d
- H05 (N05, `Lib/Algebra/Homology/DerivedCategory/KInjectiveCohomology.lean`, `Lib/CategoryTheory/Sites/Leray/ResolutionAbutment.lean`): b5788cde
- H06 (N06, `Lib/Algebra/Homology/SpectralSequence/UnitFirstDifferential.lean`): 0be68316
- H07 (N07, `Lib/Algebra/Homology/SpectralSequence/ThreeColumnProducts.lean`): de1747e9
- H08 (N08, `Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean`): d0b6332a
- H09-N09aa (N09aa, `Center/Native/HomologyApplication.lean`): 15b3026f
- H09-N09aba (N09aba; helpers `basePoint_zero_ne_one`, `cuspPoint_notMem_regularOpen`, `basePoint_notMem_regularOpen`)
- H09-N09ad (N09ad)
- H09-N09ae (N09ae)
- H09-N09af (N09af)
- H09-N09ag (N09ag)
- H09-N09ah (N09ah)
- H09-N09aha (N09aha)
- H09-N09aj (N09aj)
- H09-N09ak (N09ak)
- H09-N09al (N09al)
- H09-N09ala (N09ala)
- H09-N09alb (N09alb)
- H09-N09an (N09an)
- H09-N09aq (N09aq)
- H09-N09as (N09as, `Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Comparison.lean`)
- H19 (N22, `Center/Native/HomologyReceipts.lean`)
- H23 (N24, `Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean`)
- H25 (N24b)

## In progress
- (all ready boundaries done; remaining boundaries wait on suppliers)

## Next
- H03 … in §3 order, skipping supplier waits

## Blocked (supplier waits)
- (computed at start; to be listed per boundary)

## Notes
- 2026-11-09: merged center/native @ 1640da61 (Poincaré duality packet, `PoincareDuality.isPoincareDuality`
  landed) into this branch as 70d734b3; `lake build Lib Center` green after the merge. New base for
  supplier checks: 1640da61.
- The recorded preludes carry `set_option maxHeartbeats 4000000`; the seat rules forbid
  `maxHeartbeats` in committed files, so it is omitted.
