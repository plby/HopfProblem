# K1 Stage 6 — progress

Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md`
(SHA-256 `ee2061ea…4365`, verified), base `center/native` @ `304a1391`.
Receipt: `Lib/reports/algebra-K1/ALGEBRA-K1-STAGE6.md` (per-boundary entries, supplier signatures).

## Done
- B01 (N01–N05) `Lib/Algebra/MarkedLatticeExtensions/Basic.lean` — `9e341e40`.
- B02 (N06–N08) `Lib/Algebra/MarkedLatticeExtensions/Gauge.lean` — `9919fc8a`.
- B03 (N09–N12) `Lib/Algebra/MarkedLatticeExtensions/Normalization.lean` — `ef90736c`.
- B04 (N13–N15) `Lib/RepresentationTheory/CyclicFreeProduct.lean` — `9b6de8e6`.
- B05 (N16–N20) `Lib/GroupTheory/AffineLatticeExtension/Basic.lean` — `58e0500d`.
- B06 (N21–N25) `Lib/GroupTheory/AffineLatticeExtension/Classification.lean` — `ce746688`.
- B07 (N26–N29) `Lib/Algebra/MarkedLatticeExtensions/Quotients.lean` — `43ba6075`.
- B08 (N30–N34) `Lib/LinearAlgebra/SquareZero/Quotient.lean` — `dbffef43`.
- B09 (N35–N40) `Lib/LinearAlgebra/ExteriorPower/VolumeDuality.lean` — `8002b0e2`.
- B10 (N41) `Lib/RepresentationTheory/MarkedExtensionCohomology.lean` — `11e8090f`.
- B11 (N42–N43) `Center/Native/Algebra/MarkedExtension.lean` — `825cced0`.
- B12 (N44–N45) `Center/Native/Algebra/AffineDeckComparison.lean` — `f7b5af3a`.
- B13 (N46) `Center/Native/Algebra/ExteriorForm.lean` — `f5cb6715`.
- B14 (N47) `Center/Native/Algebra/SquareZeroQuotient.lean` — `824ab09e`.

## Next
- none: all fourteen boundaries and all eleven review-fix items done; checks recorded in the receipt ("Review fixes"). Remaining: the coordinator's merge and the owner/ledger decisions listed there (M3, M4 remainder, unused hypotheses, §6 simplifications).

## Review fixes (2026-10-24) — complete
Task list from the zero-context review `~/s6-notes/review/stage6-algebra-K1-FABLE-REVIEW.md`
(MERGEABLE WITH FIXES), in this order; one commit per item.
1. H1 trailing whitespace (Quotients.lean, Classification.lean) — done
2. H2 `open CategoryTheory Topology` → `open CategoryTheory` (Quotients.lean) — done (`Topology` scope unused)
3. H4 + M8 linter residue and template context noise — done (no-op `change`, unreachable `ring`, `simpa`, binder `b` of `topMul_ιMulti_two`, unused simp args, `letI`/`haveI`, `ext x`; one header block per file; remaining warnings are the recorded unused hypotheses only)
4. M1 `extract_congr` → Lib/Algebra/MarkedLatticeExtensions/Basic.lean — done (now `MarkedLatticeExtension.extract_congr`)
5. M6 wrong-file helpers moved to their natural files — done (89f1a723, b935ca44, ea825df8, 976aa60a, c918eaf4; `ofFn_*`, `homeomorphToPerm` stay, `raw_mark_counterexample` is a recorded output)
6. M7 proof-only helpers of Classification.lean made `private` — done (8bf533f9; 30 private, the rest listed in the receipt)
7. H3 four dead `rfl` lemmas → `Unused/` (or kept if recorded) — done (none recorded; moved to Unused/Algebra/MarkedLatticeExtensions/Quotients.lean and Unused/Center/Native/Algebra/AffineDeckComparison.lean)
8. M4 (deletion part) `wedge_ιMulti_two` replaced by `topMul_ιMulti_two` — done
9. M2 + M9 docstrings (`nativeKernelAction`, ExteriorForm pullback remark) — done
10. M5 receipt: N46 suppliers `map_top_eq_det_smul`, `volumeEquiv` — done
11. Receipt paragraphs M3, M4 remainder, unused hypotheses, consumer notes C1–C5 — done

## Blocked / returns
- none.

## How to resume
Per boundary: extract the node `signature` blocks from ledger §2, copy them verbatim (namespace,
universe and variable lines per node), supply proofs, register the module in `Lib.lean`
(resp. `Center.lean`), append `#check @`/`#print axioms` probes of the §3 output list to
`Lib/AxiomAudit.lean` (resp. `Center/Proof/AxiomAudit.lean`), `lake.sh build <module>`,
`#print axioms` of all outputs, commit, update this file and the receipt.
Scratch tools (not committed) in `/home/goblin/.claude/jobs/06995e68/tmp/algebra-K1/`: `sig/Nxx.lean`
(extracted signatures), `out_Bxx.txt` (§3 output lists), `check_sig.py Nxx,… file` (containment
check), `register.py Bxx module lib|center`, `axcheck.sh Bxx`, `finish.py`, `commit.sh`.

## Amendment packet 2026-10-26

Ledger `/home/goblin/s6-notes/S6-W1-W4/LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md` SHA-256
`8239aa08e4eeacd0bc3cd773e645d124c86b4f16c7503ae328f24c9417f541e4` (verified; textbook `bea125f8…`,
decomposition `6e7c65de…` verified), base `center/native` @ `dda1dd64`, branch
`seat/stage6-algebra-K1-amend`. Packet: amendment receipt §"Stage-6 re-implementation list"
(N04, N08, N12–N14, N16, N20–N22, N24, N29–N40, N46–N47), one commit per affected boundary.
Baseline `pp.all` dump of the K1 modules at `dda1dd64`: scratch `algebra-K1-amend/dump.base`.

### Done
- B01 (N04 `reconstruct_lattice` without `P`) — `ea288121`.
- B02 (N08 `fixed_ends_iso_iff` without `hR`; `hR` derived from `action_comm`; consumer `undecorated_classification`) — `09528674`.
- B03 (N12 `signed_character_unique` without `hchi`, `primitive_invariant_characters` without `hinv`) — `ea8ee69a`.
- B04 (N13 `norm` := additive view of `CyclicIntegralAlgebra.powerNorm`; N14 `finite_presentation_criterion` without `hm`, `cyclic_hom_ext` without `[NeZero n]` via integer powers; consumer `norm_change`) — `510b6d8a`.
- B05 (N16 `latticeInclusion_injective` without `[Module.Finite ℤ K]`, `realMap_tmul`/`realEquiv_tmul` → `Unused/GroupTheory/AffineLatticeExtension/Basic.lean` (no consumers; audit probes dropped); N20 `norm_change` without lattice instances) — `9b0c806a`.
- B06 (N21 fixed subgroup/norm maps without lattice instances, `extensionClassEquiv`/`_power` without `hpow`; N22 `MulEquiv.cast (M := CyclicFreeProduct)` in `deckMap` and helpers, `cyclicCongr` + 4 lemmas → Unused; N25 consumer `deck_torsion_free` (proof only) cancels by `smul_eq_zero`, so the N24-listed helper `nsmul_eq_zero_of_free` → Unused; module `Unused/GroupTheory/AffineLatticeExtension/Classification.lean`) — `9fc2002f`.
- B07 (N29 `characterKernelTranslations` without `hinv`; normality an explicit theorem installed by `letI` in the central quotient statements; unrecorded helpers `mk_translation_eq`, `centralGenerators` lose their unused `hinv`) — `e87b6d9f`.
- B08 (N30–N34: square-zero inclusions, kernel-quotient maps and equivalences without `hD`; factorization without the two invertibility conjuncts; `AddSubmonoid.NSMulSaturated` replaces `Saturated` (→ `Unused/LinearAlgebra/SquareZero/Quotient.lean`, audit probe dropped); block coordinates without `hD`/`hexact`; character inclusion without `h`, exactness without `hD`). The N47 consumer update (`squareZero_character_exact` without `hD`) lands in this commit so that it is green; B14 needs no further change — `558cba1c`.
- B09 (N35–N39: `exteriorForm`, `negVolume` and their lemmas without the finite-free witness, `exterior_generator_sign` without `hK`; N40: `bivectorMatrix` S(q), alternation, C(q)S(q) = S(q)C(q) = −Pf(q)·I, integral invariance by cancellation, rational corollary; general-rank `scaledInverse_alternating`/`scaledInverseDualForm*` without `hdiag`/`hdet`; N36/N37 `volumeEquiv`, `map_top_eq_det_smul` recorded as landed; audit probes for the 9 newly recorded Lib outputs; N46 consumer `exteriorForm 2 nativeVolume`) — `097289f5`.
- B13 (N46: `native_pfaffian`, `nativeQLambda_eq_bivectorMatrix` by `decide`; rational conjunct from `bivectorMatrix_scaled_inverse` at c = 6; homology invariance from `bivectorMatrix_invariant` and `homologyRep_transpose_mul_cohomologyRep`; Center audit probes for the two new outputs) — `f830e721`.
- B09 follow-up: `alternatingMatrix_diag` became dead (the scaled inverse no longer takes `hdiag`) → `Unused/LinearAlgebra/ExteriorPower/VolumeDuality.lean` — `e385be99`.
- Comprehensive gate at `e385be99`: green (receipt §"Amendment packet 2026-10-26", "Final checks" and "Closure lines"); before/after `pp.all` dump: no unaffected node changed.

### Next
- none: all affected boundaries done, gate green, receipt appended. Remaining: review and the
  coordinator's merge.

### Blocked
- none.

## Review fixes (amendment packet) 2026-10-26 — complete

Brief `/home/goblin/seats/briefs/fix-stage6-algebra-K1-amend.md`; review
`/home/goblin/s6-notes/review/stage6-algebra-K1-amend-FABLE-REVIEW.md` (MERGEABLE WITH FIXES). Start
head `0762cabc`. One commit per item, in order. Scratch:
`/home/goblin/.claude/jobs/06995e68/tmp/fix-K1-amend/`.

- [done] 1. L1 — formatting residue of the `hpow` deletion in `Classification.lean` (lone ` :`, blank binder line). — `60c7d506`.
- [done] 2. L2 — `#print axioms MarkedLatticeExtension.nsmul_eq_zero_of_free` in the Unused Classification module. — `aa630aea`.
- [done] 3. M1 (receipt half) — `deck_torsion_free` attributed to N25; +8 of the `native_squareZero_character_exact` closure explained; ledger N24/§6 note. — `f2a51b64`.
- [done] 4. L3 — six unrecorded public helpers of `Quotients.lean` made `private` (after a consumer grep). — `31de7ad7`.
- [done] 5. L4 — polish `norm_apply`, `norm_gauge`, first conjunct of `squareZero_integral_criterion` (only if green first try). — `6d903312` (all three green first try).
- [done] 6. L5 — private `cast_cyclicGenerator` by `subst` replacing the `cast_heq` detour (only if green first try). — `9997f2c0`.
- [done] 7. Receipt "Review fixes 2026-10-26 (amendment packet)" section; final gate.

All seven items done; final gate green (receipt §"Review fixes 2026-10-26 (amendment packet)").
Next: coordinator's merge; ledger/owner items (M1 ledger half, M2, L6, L7, §6) are not this seat's.

## Amendment packet 2 2026-10-27

Brief `/home/goblin/seats/briefs/stage6-algebra-K1-amend-2.md`. Ledger
`/home/goblin/s6-notes/S6-W1-W4/LIB_MARKED_LATTICE_EXTENSIONS_LEDGER.md` SHA-256
`f45b007b7035f171dfe502d9390e8bc728c7889b690f9ac56e40dce5ba646e8e` (verified; textbook `6394eb56…`,
decomposition `076fe83b…` verified; GO = review §"Final GO 2026-10-27"). Base `center/native` @
`736d89df`, branch `seat/stage6-algebra-K1-amend-2`. Packet: amendment receipt
`ALGEBRA_K1_SIMPLIFY_2_AMENDMENT_RECEIPT.md` §"Stage-6 re-implementation / revalidation list":
N04 move to Unused; N29 `CentralQuotient` abbrev + `instGroupCentralQuotient`, four restated
statements, no normality installation; N33 three block contracts without
`[Module.Free ℤ K] [Module.Finite ℤ K]`; N30–N32, N34, N47 re-elaborate only.
Scratch `/home/goblin/.claude/jobs/06995e68/tmp/algebra-K1-amend-2/`: `mkdump.py` (environment
dump generator: `python3 mkdump.py X.lean /abs/out.txt` then `lake.sh env lean X.lean`),
`dump-base.txt` (pp.all dump at `736d89df`), `axcheck.py <build log>`, `QuotientsTry.lean` (N29 draft).

### Done
- B01 (N04 `reconstruct_lattice` → `Unused/Algebra/MarkedLatticeExtensions/Basic.lean` verbatim,
  registered in `Unused.lean`, audit probe moved to the Unused module) — see git log
  ("Move the unused lattice property of the reconstructed total group to Unused").

- B07 (N29: `CentralQuotient` abbrev and `instGroupCentralQuotient` as recorded; the four central
  statements over `CentralQuotient D gamma hinv` without `letI`; the six normality installations
  of the proofs replaced by the private projection hom `centralMk` (`map_one'`/`map_mul'` by `rfl`),
  `centralMk_apply`, `centralMk_eq_one_iff` (via `QuotientGroup.eq`), and the normality proof passed
  explicitly as `nN` to `QuotientGroup.lift` for `rightHom`; private `centralGenerators` takes `hinv`
  and lands in `CentralQuotient`; audit probes for the two new outputs appended) — see git log
  ("State the central quotient of the deck group as a quotient group abbreviation").

- B08 (N33: `squareZeroBlockEquiv`, `squareZeroBlockEquiv_apply`, `squareZero_block` without
  `[Module.Free ℤ K] [Module.Finite ℤ K]`; proofs unchanged, green first try; N30–N32, N34
  re-elaborated, 36/36 signatures, 36/36 axiom lists within the three) — see git log ("State the block
  coordinates of a square-zero endomorphism without lattice instances").

- B14 (N47: no contract change; rebuilt green after B08, 8/8 signatures and axioms; optional polish
  green first try: kernel conjunct of `native_squareZero_character_exact` is
  `Submodule.ker_liftQ _ _ _`) — see git log ("Read off the kernel of the native square-zero character
  from the kernel of a quotient lift").

### Next
- comprehensive gate (brief), closure lines, receipt section "Amendment packet 2 2026-10-27".

### Blocked
- none.
