# K2 Stage 6 progress (projector–exchange core, N01–N37)

Resume from this file and `ALGEBRA-K2-STAGE6.md`.  Contract: ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_PROJECTOR_EXCHANGE_CORE_LEDGER.md` (SHA-256 16f34c35…), §2
records and §3 boundary table.  Elaborated signature skeletons (with `sorry`) of every node are in
`/home/goblin/seats/align-algebra-K2/scratch/revision-probes/ProjectorExchange_<File>_InterfaceCheck.lean`
(production profile, identical signatures); the per-boundary helpers used by this seat are in
`/home/goblin/.claude/jobs/06995e68/tmp/algebra-K2/` (`sigcheck.py N..`, `axcheck.sh Module names..`,
`audit_append.sh [-h Module] names..`).

## Done

| Boundary | Nodes | Commit |
|---|---|---|
| B01 | N01 | B01 commit |
| B02 | N02 | B02 commit (`feat(Lib): complementary idempotents of a projector–exchange pair`) |
| B03 | N03 | B03 commit (`feat(Lib): the exchange isomorphism of a projector–exchange pair`) |
| B04 | N04 | B04 commit (`feat(Lib): intertwiners and the commutant of a projector–exchange pair`) |
| B05 | N05 | B05 commit (`feat(Lib): matrix units of a projector–exchange pair`) |
| B06 | N06 | B06 commit (`feat(Lib): the universal algebra of a projector–exchange pair is M₂(R)`) |
| B07 | N07 | B07 commit (`feat(Lib): the matrix representation of a projector–exchange pair`) |
| B08 | N08 | B08 commit (`feat(Lib): kernel and image of the matrix representation of a pair`) |
| B09 | N09 | B09 commit (`feat(Lib): integral summands of a projector–exchange pair`) |
| B10 | N10 | B10 commit (`feat(Lib): the rank-two integral exchange basis`) |
| B11 | N11 | B11 commit (`feat(Lib): triangle operators of a projector–exchange pair`) |
| B12 | N12 | B12 commit (`feat(Lib): polynomial identities and units of the triangle operators`) |
| B13 | N13 | B13 commit (`feat(Lib): integer powers of the peripheral unipotent`) |
| B14 | N14 | B14 commit (`feat(Lib): exact finite orders of the triangle operators in rank two`) |
| B15 | N15 | B15 commit (`feat(Lib): infinite peripheral order and the framed nilpotent`) |
| B16 | N16 | B16 commit (`feat(Lib): triangles and framed triangles`) |
| B17 | N17 | B17 commit (`feat(Lib): the framed basis of a triangle and the recovery sign`) |
| B18 | N18 | B18 commit (`feat(Lib): recovering a projector–exchange pair from a framed triangle`) |
| B19 | N19 | B19 commit (`feat(Lib): rational invariants of a triangle on a rank-two lattice`) |
| B20 | N20 | B20 commit (`feat(Lib): the primitive kernel of a triangle and basis completion`) |
| B21 | N21 | B21 commit (`feat(Lib): every triangle on a rank-two lattice is framed`) |
| B22 | N22 | B22 commit (`feat(Lib): the natural correspondence between pairs and triangles in rank two`) |
| B23 | N23 | B23 commit (`feat(Lib): integral conjugacy of projector–exchange pairs`) |
| B24 | N24 | B24 commit (`feat(Lib): intertwiners of projector–exchange pairs in rank two`) |
| B25 | N25 | B25 commit (`feat(Lib): orientation signs and oriented conjugacy of pairs`) |
| B26 | N26 | B26 commit (`feat(Lib): both orientation classes of pairs occur`) |
| B27 | N27 | B27 commit (`feat(Lib): the triangle representation of the free product of orders three and four`) |
| B28 | N28 | B28 commit (`feat(Lib): the triangle representation has image SL₂(ℤ)`) |
| B29 | N29 | B29 commit (`feat(Lib): a nontrivial word in the kernel of every triangle representation`) |
| B30 | N30 | B30 commit (`feat(Lib): rank restrictions for the nilpotent of a pair`) |
| B31 | N31 | B31 commit (`feat(Lib): the universal square of the exchange element`) |
| B32 | N32 | B32 commit (`feat(Lib): exclusion of conjugates by a vector with 2 v ≠ 0`) |
| B33 | N33 | B33 commit (`feat(Lib): eigenvector obstruction and scalar extension`) |
| B34 | N34 | B34 commit (`feat(Lib): even-rank examples and the trivial-summand obstruction`) |
| B35 | N35 | B35 commit (`feat(Lib): the characteristic-two collapse of the triangle orders`) |

## Next

B36 (N36, N37): `orderOnlyG`, `orderOnlyJ`, `local_orders_counterexample`, `counterexample_eigenvalues`, appended to `Lib/Algebra/ProjectorExchange/Obstruction.lean`; N37 is the manifest (no declaration).

## Blocked / returns

None.
