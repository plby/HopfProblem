# Forward-page Stage 6 — batch 1 progress

Branch `seat/stage6-forward-page-1`, base `a3544ccf` (center/native). Ledger
`/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_FORWARD_PAGE_LEDGER.md`, SHA-256
`d3bba007cdf4fad2473eaff268a5af0dfa5cad164e95497f0e194a2608f1f855` (verified at start).
Records: `/home/goblin/seats/p7-census/scratch/FP-<node>-record.txt`.

Order: N01, N02, N03, N03a, N03b, N03c, N03d, N06, N06a (one commit per node). A node listed
under Done without a hash is the commit that carries that line.

## Done
- N01 — Lib/Topology/Homotopy/Translation.lean (new), Lib/Topology/Sheaves/StalkwiseSectionRange.lean (appended), Lib/GroupTheory/Characters/Integral.lean (new): 4158dbde
- N02 — Lib/Topology/Connected/Preimage.lean (new): 7a1040ef
- N03 — Center/Native/ForwardPageGeometry.lean (new): 34bc5fd2
- N03a — pieces, inclusions, projection (ForwardPageGeometry): 35f020ad
- N03b — based squares, cap lattice, marked group values (ForwardPageGeometry): 02426461
- N03c — inverseImage_pathConnected (ForwardPageGeometry): 7f7b7c36
- N03d — degree-zero unit and its invertibility (ForwardPageGeometry): 88342def
- N06 — invariant and coinvariant coordinates (LatticeTableHigher): 928a1973
- N06a — volume coinvariants (LatticeTableHigher)

## In progress
- final gate (full builds, chain, closure line) and receipt FORWARD-PAGE-STAGE6.md

## Next
- none in this batch

## Blocked
- none

## Notes
- The recorded preludes carry `set_option maxHeartbeats 4000000`; the seat rules forbid
  `maxHeartbeats` in committed files, so it is omitted (no declaration needs it).
- `Topology.isConnected_preimage_of_closed_connectedFibres` does not use continuity; the binder is
  kept as recorded, with `linter.unusedVariables` disabled for that declaration only.
- N03d: the stalk statement is derived from the sheaf-level isomorphism, which is proved by
  `TopCat.ConstantSheaf.pushforwardHom_isIso` (connected open basis with connected inverse
  images, `inverseImage_pathConnected`) on the base, locally connected as `S²`; the recorded
  body of `degreeZeroUnit_isIso` is kept, with `have` in place of `letI`.
- N06: `LatticeTableHigher.lean` has no `noncomputable section`, so the two quotient
  equivalences are declared `noncomputable def` (types and names as recorded).
