# Homology receipts Stage 6 — progress

Branch `seat/stage6-homology-receipts`, base `83efa81164fdc91a848c6bd41be0b10e0bdbfc8a` (center/native,
verified at start); center/native @ `1640da61` (Poincaré duality packet) merged in as `70d734b3`.
Ledger `/home/goblin/s6-notes/S6-W1-W4/CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md`, SHA-256
`8890f1156a24d1ad23da5f63c4a40d7c35ed7f6ae630fe76f0cd3191c320c3e2` (verified at start,
2026-11-09T00:44+01:00). Signature skeletons (with `sorry`, never committed):
`/home/goblin/seats/align-homology-receipts-2/scratch/*_InterfaceCheck.lean.txt`.
Worklist: ledger §3, boundaries in the §3 `order`; one commit per boundary.

## Done (boundary, node, commit, file)
- H01 (N01): 427db512 — Center/Native/HomologyTopology.lean
- H02 (N01a): 48c4e73d — Center/Native/HomologyTopology.lean (helper `isConnected_fibre_zero`)
- H03 (N03): 941a49b1 — Lib/AlgebraicTopology/SingularHomology/SimplyConnectedCohomology.lean, Lib/Topology/Sheaves/SingularCochainSheaf/SimplyConnected.lean
- H04 (N04): 2912991d — Lib/Algebra/Homology/SpectralObject/FirstQuadrantTotal.lean
- H05 (N05): b5788cde — Lib/Algebra/Homology/DerivedCategory/KInjectiveCohomology.lean, Lib/CategoryTheory/Sites/Leray/ResolutionAbutment.lean
- H06 (N06): 0be68316 — Lib/Algebra/Homology/SpectralSequence/UnitFirstDifferential.lean (Theorem A)
- H07 (N07): de1747e9 — Lib/Algebra/Homology/SpectralSequence/ThreeColumnProducts.lean (Theorem B)
- H08 (N08): d0b6332a — Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean (Theorem C)
- H09-N09aa (N09aa): 15b3026f — Center/Native/HomologyApplication.lean
- H09-N09aba (N09aba): 3a18e9fb — same (helpers `basePoint_zero_ne_one`, `cuspPoint_notMem_regularOpen`, `basePoint_notMem_regularOpen`)
- H09-N09ad (N09ad): 4353523b — same
- H09-N09ae (N09ae): 8354b10d — same
- H09-N09af (N09af): 323e1408 — same
- H09-N09ag (N09ag): 6d39613b — same
- H09-N09ah (N09ah): d9401f11 — same
- H09-N09aha (N09aha): bf330fe1 — same
- H09-N09aj (N09aj): ee040c6e — same
- H09-N09ak (N09ak): dcedbbca — same; Lib/Geometry/Complex/Surface/Covering.lean: `prependAction` made public, new wrapper `RiemannSurface.isQuotientCoveringMap_pathCoverProjection`
- H09-N09al (N09al): 0dd73413 — same
- H09-N09ala (N09ala): af7ea33c — same
- H09-N09alb (N09alb): da18575d — same
- H09-N09an (N09an): e40e6867 — same
- H09-N09aq (N09aq): 40f33ec4 — same
- H09-N09as (N09as): 3dd2c075 — Lib/Topology/Sheaves/PrincipalCoverLocalSystem/Comparison.lean
- H19 (N22): 55ec14f7 — Center/Native/HomologyReceipts.lean
- H23 (N24): 2621da18 — Lib/AlgebraicTopology/SingularHomology/Orientation/DualityConsequences.lean
- H25 (N24b): 186b458f — Center/Native/HomologyReceipts.lean

## In progress
- nothing; every boundary whose suppliers are on this branch is committed.

## Next (for a continuation seat)
- As suppliers land on center/native: merge center/native into this branch (`git merge --no-ff`),
  rebuild, then continue in §3 order with the first waiting boundary below (H09-N09abb once
  FP N09 lands; H09-N09ai/ao once FP N12 lands; …). The fragments of
  `Center/Native/HomologyApplication.lean` and `Center/Native/HomologyReceipts.lean` are plain
  sections appended per node; the skeleton files above give the recorded signatures.
- H26 (N25) and H27 (N26, the final `closedCenter_homologyReceipts`) come last; then add the
  Placeholders-free endpoint wrapper and run the closure counts (brief).

## Blocked (supplier waits; supplier boundaries not on this branch)
Missing supplier boundaries: forward-page FP N03e, N04, N04a, N05a, N09, N09b, N09c, N09d, N10, N10a,
N10b, N11, N11a, N12, N21b, N23, N23a, N23b, N23c, N23d, N23e, N25b; cusp-fibre CF N48, N52.
Per boundary ("waiting on supplier Stage 6 (<packet> <node>)"):
- H09-N09abb: direct supplier waits FP:N09; blocked predecessors —; all waits FP:N09
- H09-N09ab: direct supplier waits FP:N09; blocked predecessors H09-N09abb; all waits FP:N09
- H09-N09ac: direct supplier waits FP:N09; blocked predecessors H09-N09ab; all waits FP:N09
- H09-N09ai: direct supplier waits FP:N12; blocked predecessors —; all waits FP:N12
- H09-N09ao: direct supplier waits FP:N12; blocked predecessors —; all waits FP:N12
- H09-N09ap: direct supplier waits FP:N12; blocked predecessors H09-N09ao; all waits FP:N12
- H09-N09ar: direct supplier waits —; blocked predecessors H09-N09ai; all waits FP:N12
- H09-N09at: direct supplier waits —; blocked predecessors H09-N09ar; all waits FP:N12
- H09-N09au: direct supplier waits —; blocked predecessors H09-N09at; all waits FP:N12
- H09-N09av: direct supplier waits —; blocked predecessors H09-N09at; all waits FP:N12
- H09-N09aw: direct supplier waits —; blocked predecessors H09-N09ao; all waits FP:N12
- H09-N09ax: direct supplier waits FP:N12; blocked predecessors H09-N09ai, H09-N09ao, H09-N09ap, H09-N09at, H09-N09av, H09-N09aw; all waits FP:N12
- H09-N09ay: direct supplier waits FP:N12; blocked predecessors H09-N09ao, H09-N09at, H09-N09au, H09-N09av, H09-N09ax; all waits FP:N12
- H09-N09az: direct supplier waits FP:N12; blocked predecessors H09-N09ao, H09-N09ap, H09-N09at, H09-N09ax; all waits FP:N12
- H09-N09aaa: direct supplier waits FP:N12; blocked predecessors H09-N09ai, H09-N09ao, H09-N09ap, H09-N09ar, H09-N09at, H09-N09aw; all waits FP:N12
- H10: direct supplier waits FP:N04, FP:N10; blocked predecessors H09-N09at, H09-N09ay; all waits FP:N04, FP:N10, FP:N12
- H11: direct supplier waits CF:N48, CF:N52, FP:N04, FP:N10; blocked predecessors H09-N09at, H09-N09ay; all waits CF:N48, CF:N52, FP:N04, FP:N10, FP:N12
- H12: direct supplier waits —; blocked predecessors H10, H11; all waits CF:N48, CF:N52, FP:N04, FP:N10, FP:N12
- H13: direct supplier waits FP:N10, FP:N10b; blocked predecessors H10, H11; all waits CF:N48, CF:N52, FP:N04, FP:N10, FP:N10b, FP:N12
- H14: direct supplier waits FP:N04, FP:N11; blocked predecessors H10, H11, H12; all waits CF:N48, CF:N52, FP:N04, FP:N10, FP:N11, FP:N12
- H16: direct supplier waits —; blocked predecessors H09-N09aaa, H09-N09ap, H09-N09at, H09-N09az, H10, H11, H12; all waits CF:N48, CF:N52, FP:N04, FP:N10, FP:N12
- H15: direct supplier waits FP:N11, FP:N11a, FP:N23; blocked predecessors H09-N09ab, H09-N09ac, H09-N09at, H09-N09av, H12, H13, H14; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23
- H17: direct supplier waits FP:N23; blocked predecessors H09-N09at, H09-N09av; all waits FP:N12, FP:N23
- H18: direct supplier waits FP:N23; blocked predecessors H12, H13, H15, H17; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23
- H20: direct supplier waits FP:N10b, FP:N25b; blocked predecessors H12, H13, H14, H15, H16, H17, H18; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23, FP:N25b
- H24: direct supplier waits —; blocked predecessors H20; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23, FP:N25b
- H26: direct supplier waits —; blocked predecessors H24; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23, FP:N25b
- H27: direct supplier waits —; blocked predecessors H26; all waits CF:N48, CF:N52, FP:N04, FP:N09, FP:N10, FP:N10b, FP:N11, FP:N11a, FP:N12, FP:N23, FP:N25b

No boundary was returned to Stage 5 or Stages 1–3.

## Notes
- The recorded preludes carry `set_option maxHeartbeats 4000000`; the seat rules forbid
  `maxHeartbeats` in committed files, so it is omitted (no declaration needs it).
- Universe-parameter order is part of the certificate: where a file's `universe` line differs
  from the recorded `universe u v w uF uG`, the new declarations sit in a reopened namespace with
  the recorded universe line (N05 in KInjectiveCohomology.lean, N09as in Comparison.lean).
- Type certificates were compared with `#check` (pp.universes, pp.proofs) against every recorded
  `destination_type_certificate`, modulo auxiliary `_proof_N` names and `Bool.true`/`true`.
- N09aba: `set_option linter.unusedVariables false in` for the recorded subtype binder `s`.
- N09aj, N24b: the class-valued definitions carry `@[instance_reducible]` (Lean's reducibility
  warning); N09aq likewise.
- N09ak needed the path-cover principal-covering theorem, private in
  `Lib/Geometry/Complex/Surface/Covering.lean`; `prependAction` was made public and a public
  wrapper `RiemannSurface.isQuotientCoveringMap_pathCoverProjection` added (no proof term changed).
