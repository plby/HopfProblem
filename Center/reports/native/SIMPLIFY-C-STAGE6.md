# SIMPLIFY-C Stage 6 receipt (2026-11-22c simplifications)

Model: Claude Opus 5.5 (`claude-opus-5-5`), effort high. One seat, no sub-agents.

## Base

- Worktree `/home/goblin/hopf-stage6-simplify-c`, branch `seat/stage6-simplify-c`, base
  `86b5ee0911a56ad215eaa0c62d1bdb225f5907b1` (cf77cde5d plus the `Solution.lean` native switch).
- Ledgers verified before editing: FP `CENTER_NATIVE_FORWARD_PAGE_LEDGER.md` sha256
  `944071dba78501212f497e5bfc1a30018c244e3ddb61b9ee01214b5bdd0373c6`; HR
  `CENTER_NATIVE_HOMOLOGY_RECEIPTS_LEDGER.md` sha256
  `45f734ebad803cf9dbc1fbb6cf1cead23ff8c28d5f1c7274a98e9c000c250ac4`.
- Manifest: `SIMPLIFY_2026-11-22c_AMENDMENT_RECEIPT.md` (decision 2, 3, 4 handoffs; decision 1 is 0 Lean lines),
  HR N17a, N18 (first active), N18a, N23; FP R14B-F1.

## Step 1 — alias retirements (HR N17a, N18a, N18, N23) — commit `2f4f74370477958508bd9bb749c8f75452328740`

Retired (moved verbatim, statement/proof/docstring unchanged, to `Unused/Center/Native/HomologyReceipts.lean`):

- `Unused/Center/Native/HomologyReceipts.lean:34` `theorem restrictionUnit_H2_zero_bijective : ∀ i : Fin 4, Function.Bijective (CategoryTheory.Sheaf.H.map (ForwardPage.restrictionUnit 0 (ForwardPage.targetDegree i)) 2)`
- `Unused/Center/Native/HomologyReceipts.lean:39` `def nearbyTargets_zero : ∀ i : Fin 4, ForwardPage.nearbyTargetCohomology 0 (ForwardPage.targetDegree i) ≃+ ForwardPage.targetCoinvariant i`

What I did and why: the brief's step 1 says pure `rfl` aliases recorded RETIRED do not move to `Unused/` *if* the handoff and
ruling (g) say so; both say the opposite (HR N17a/N18a `axis6_handoff_2026_11_22c`: "move the alias declaration verbatim …
to Unused/Center/Native/HomologyReceipts.lean"; ruling (g) point 2: "moves it verbatim to `Unused/` (never deletes it)"),
so they were moved. The Unused file carries the two `rfl` identifications as `example`s and the audit probes; `Unused.lean`
imports it and lists it. Their `Center/Proof/AxiomAudit.lean` probes (N17a, N18a sections) are removed.

Use sites (all in `Center/Native/HomologyReceipts.lean`): 28 tokens `restrictionUnit_H2_zero_bijective` →
`(ForwardPage.nativeH2Family 0)`, 26 tokens `nearbyTargets_zero` → `commonOrientationTargets_zero` (bodies of
`targetCoordinates_zero` :468 and `targetGenerator_zero` :474, the three private `literalLowerTargetCoordinate_*_apply`,
private `lowerD₂_coordinate`, `commonUnit_exists_zero` :726, `commonUnit_zero_spec` :765). No other byte changed apart
from removing the two declarations with their namespace blocks.

Evidence: the recorded N18 and N23 `production_declaration` strings of `commonOrientationTargets_zero`,
`targetCoordinates_zero`, `targetGenerator_zero`, `mixedProductIdentities_zero`, `commonUnit_exists_zero`, `commonUnit_zero`,
`commonUnit_zero_spec`, `lowerDifferentials_zero_bijective`, `lowSheafCohomology_zero` occur byte-for-byte in the file
(python substring check). Separate importing probe `seats/stage6-simplify-c/scratch/HRProbe.lean` (sha256 `aac592b6…`,
exit 0): the two N18 value equalities `targetCoordinates_zero i = ForwardPage.targetCoordinate 0 i
(commonOrientationTargets_zero i) ((ForwardPage.nativeH2Family 0) i) := rfl` and the same for `targetGenerator_zero`, and
the two amended N23 statements typed as recorded and inhabited by `commonUnit_exists_zero` / `commonUnit_zero_spec`.
`Unused/Center/Native/HomologyReceipts.lean`: `example : restrictionUnit_H2_zero_bijective = ForwardPage.nativeH2Family 0
:= rfl`, `example : nearbyTargets_zero = commonOrientationTargets_zero := rfl`, both axiom lists `[propext,
Classical.choice, Quot.sound]`.

## Step 2 — one public unit (FP R14B-F1) — commit `f4058c3d8b71b43f9909c6c00b8f46e00aa6deb2`

Whole-tree grep (`git grep -w constantCycle|preUnit`, incl. `W4W1`, `Unused`, audits, excluding the declaring module):
only `Lib/AxiomAudit.lean:22416–22421` (the four audit lines), which the receipt lists. No other hit; Markdown reports only.

- `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean:110` `def singularUnit (Z : Type) [TopologicalSpace Z] :
  AlgebraicTopology.SingularCochains.integralCohomology Z 0` — public, body the recorded `exposed_public_body` (byte check
  true): the representative cycle inlined.
- `:96` `constantCycle` — now `private def` (statement and body unchanged).
- `:136` `preUnit` — now `private def` (statement and body unchanged).
- `:274` `theorem constantBaseUnit_one … = (cohomologyUnit f hLC I 0).app (op W) ((singularEvaluation f W 0).symm
  (singularUnit ((Opens.map f).obj W)))` — exactly the recorded amended signature (byte check true); proof unchanged.
- added `:141` `private theorem preUnit_eq … : preUnit f W = (singularEvaluation f W 0).symm (singularUnit ((Opens.map
  f).obj W)) := rfl` (the recorded comparison lemma; used to rewrite back into the private helper's form).
- `Lib/AxiomAudit.lean`: the `constantCycle` and `preUnit` probe pairs removed.

Definitional-equality evidence, separate importing (non-module) probe `scratch/UnitProbe.lean` (sha256 `2b4231c8…`, exit 0):
`example : singularUnit Z = homologyπ 0 (abCyclesIso.inv ⟨constantCochain Z ℤ 1, …⟩) := rfl` (the old public value);
the amended comparison statement typed and proved by `constantBaseUnit_one f hLC I W`; `#guard_msgs` confirms
`constantCycle` and `preUnit` are unknown identifiers to an importer. The module compiles under `@[expose] public section`,
so no exposed body or public type names a private declaration.

## Step 3 — all-degree unit theorem (FP R14B-F1) — commits `2933056d5b7d92088b0aed9ce5203a812a98465f`, `aed45c55ce31e02b84cc4af9c3bc062c30629bf7`

New public output, `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean:310`, recorded `production_declaration` byte-for-byte:

```lean
theorem sheafCup_constantBaseUnit {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (n : ℕ) (V : Opens Y) (k : ℤ)
    (x : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) n).obj.obj (op V)) :
    (sheafCup f hLC I 0 n).val V
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k))) x = (Nat.zero_add n).symm ▸ (k • x)
```

Generalized private helpers, all three recorded strings occur byte-for-byte: `constantCochain_one_cup` (:81),
`singularUnit_cup` (:118), `preCohomologyCup_preUnit` (:146).

Proof, step for step the recorded sketch: (1) `constantCochain_one_cup`: `cochain_ext` in degree `0 + n`, `cup_simplex`,
the front value `1`, the back face `σ ∘ (i ↦ 0 + i)` equal to `σ` read as an `n`-simplex by `Fin.ext (Nat.zero_add _)`;
(2) `singularUnit_cup`: lift `y` to a cycle `v`, `cohomologyCup_cycles` with `w := (Nat.zero_add n).symm ▸ v`;
`preCohomologyCup_preUnit`: injectivity of `singularEvaluation f W (0 + n)`; (3) `constantBaseUnit_one`; (4) local
surjectivity of `cohomologyUnit f hLC I n`, `sheafCup_cohomologyUnit`; (5) `eq_of_locally_eq'`; `map_zsmul` for `k`.

Lean bookkeeping lemmas (no new mathematics; the transport the record calls "explicit … and analogous transports"):
- `:61` `private theorem transport_natural {F G : ℕ → Type*} (g : ∀ m, F m → G m) {a b : ℕ} (h : a = b) (x : F a) :
  g b (h ▸ x) = h ▸ g a x` (`subst h; rfl`), used for `iCycles`, `homologyπ`, `singularEvaluation`, `cohomologyUnit`, the
  sheaf restriction and `k • ·`;
- `:69` `private theorem transport_cochain_simplex … : (h ▸ v) (simplexChain Z b σ) = v (simplexChain Z a (σ.comp
  (simplexMap (fun i : Fin (a + 1) => ⟨i.val, h ▸ i.isLt⟩))))` (`subst h`, `simplexMap_id`).

`sheafCup_constantBaseUnit_two` (:398): statement byte-identical to the recorded one (and to HEAD); proof now the
one-line specialisation `sheafCup_constantBaseUnit f hLC I 2 V k x` (the transport at `2` is definitional); the old
degree-two proof body is deleted. The probe re-checks the unchanged degree-two type against
`sheafCup_constantBaseUnit f hLC I 2 V k x`. `ForwardProducts` (:717 `erw [… sheafCup_constantBaseUnit_two]`) builds
unchanged. Commit `aed45c55c` drops the auxiliary `singularUnit_eq` `rfl` lemma introduced in step 2 by passing
`constantCycle Z` to `cohomologyCup_cycles` directly.

## Step 4 — audits

`Lib/AxiomAudit.lean:22413–22421` (R14B-F1 block): `sheafCup_constantBaseUnit` (new), `sheafCup_constantBaseUnit_two`,
`singularUnit`, `constantBaseUnit_one`; each `[propext, Classical.choice, Quot.sound]`.

## Line counts (base `86b5ee091` → HEAD)

| File | before | after | net |
|---|---|---|---|
| `Lib/CategoryTheory/Sites/Leray/SingularCupUnit.lean` | 346 | 412 | +66 |
| `Center/Native/HomologyReceipts.lean` | 865 | 845 | −20 |
| `Unused/Center/Native/HomologyReceipts.lean` | 0 | 50 | +50 |
| `Unused.lean` | 370 | 376 | +6 |
| `Lib/AxiomAudit.lean` | 22466 | 22464 | −2 |
| `Center/Proof/AxiomAudit.lean` | 7985 | 7979 | −6 |

Production (`Lib` + `Center` Lean, excluding audits and `Unused`): **+46 net** (+66 / −20). With audits: +38. With the
`Unused` archive: +94. Honest reading: this is not a net line reduction. The live tree loses two aliases and two public
helper names, and the degree-two proof body (≈60 lines) is replaced by the all-degree proof (≈75 lines) plus a 15-line
retained degree-two statement with a 1-line proof; the transport bookkeeping (`transport_natural`,
`transport_cochain_simplex`, ≈20 lines) and the longer recorded statements account for the rest. The receipt's
5–15 net estimate for decisions 3+4 is exceeded by ≈50 lines; what is gained is the theorem in every degree.

## Checks

- `lake.sh build Lib Shared Center Center.Proof.AxiomAudit W4W1`: `Build completed successfully (10301 jobs).`
- `lake.sh build Solution S6Shortcuts S6 Challenge NativeSolution Hopf.Proof.Final`: `Build completed successfully (10068 jobs).`
- `lake.sh build Lib.AxiomAudit Shared.Proof.AxiomAudit W4W1.AxiomAudit Unused`: `Build completed successfully (10316 jobs).`
- Axiom lists parsed from the three logs: 3492 + 13223 + 2 lists, 0 outside `[propext, Classical.choice, Quot.sound]`.
- `lake env lean --run scripts/native_statement_check.lean`: ten lines, all `true`.
- `scripts/closure_count.lean W4W1.NativeEndpoint Center.Native.mathoverflow_1973_native <P>`:
  `141098 constants, 0 from modules with prefix Hopf` / `… Shared.Proof.LCP` / `… Unused`.
  Total moved 141089 → **141098 (+9)**: the closure reaches `sheafCup_constantBaseUnit_two`, whose proof now passes
  through `sheafCup_constantBaseUnit`, `transport_natural`, `transport_cochain_simplex`, `preUnit_eq` (+4), and the inlined
  exposed body of `singularUnit` carries its own five auxiliary proofs `singularUnit._proof_1…5` (+5) beside those of
  the private `constantCycle` (listed from the closure restricted to the module, `scratch/closure_mod.out`).
- Isolation greps: Lib→Shared/Hopf/Center/W4W1 0, Shared→Hopf/Center 0, Center→Hopf 0.
- `python3 scripts/lib_stock_census.py --check`: `ratchet PASS: 38 <= baseline 1648`.
- No `sorry`/`axiom`/`opaque`/`native_decide`/`maxHeartbeats` added (grep of the added diff lines: 0).
- Untouched: `Challenge.lean`, `Solution.lean`, `NativeSolution.lean`, `lakefile.toml`, `ClosedCenter.lean`,
  `Placeholders.lean`, `W4W1/NativeCircuit.lean`, `W4W1/NativeEndpoint.lean`, `Center/Native/ClosedCenterData.lean`,
  `Center/Native/PLACEHOLDERS.md`; six products, three-column theorem, `closedCenter_homologyReceipts`: no changed line.

## Ledger items (for the next landed-marks amendment)

- HR N17a: `restrictionUnit_H2_zero_bijective` moved to Unused at `2f4f74370477958508bd9bb749c8f75452328740`.
- HR N18a: `nearbyTargets_zero` moved to Unused at `2f4f74370477958508bd9bb749c8f75452328740`.
- HR N18: `targetCoordinates_zero`, `targetGenerator_zero` bodies landed as recorded at `2f4f74370477958508bd9bb749c8f75452328740`.
- HR N23: `commonUnit_exists_zero`, `commonUnit_zero_spec` amended statements landed at `2f4f74370477958508bd9bb749c8f75452328740`.
- FP R14B-F1 (unit): `constantCycle`, `preUnit` private, `singularUnit` inlined body, amended `constantBaseUnit_one` at
  `f4058c3d8b71b43f9909c6c00b8f46e00aa6deb2`.
- FP R14B-F1 / B-R14B-F1 (all-degree): `sheafCup_constantBaseUnit` PROVED/LANDED, three helpers generalised, degree-two
  theorem as specialisation at `2933056d5b7d92088b0aed9ce5203a812a98465f`; `singularUnit_eq` dropped at
  `aed45c55ce31e02b84cc4af9c3bc062c30629bf7`. The record's `comparison_lemmas[0]` (`singularUnit Z = homologyπ 0
  (constantCycle Z)`, rfl) is used inline, not as a named lemma; `comparison_lemmas[1]` landed as private `preUnit_eq`.
- File sha256 at HEAD: `SingularCupUnit.lean` `75ce0a46855df32d0051bacff09d158dbf2d6f5a2443e7adc52647c8541b9ddc`,
  `Center/Native/HomologyReceipts.lean` `d26f651ea0d90e108dab9c88c04886ec5559503d0e6a7ce9cf145098fb6a5419`,
  `Unused/Center/Native/HomologyReceipts.lean` `3bbf3891dd62d7c6e94c1fcbc51b13daab135898cf3ccc785740d0f9309d432e`.

- Review notes (2026-11-22): `SingularCupUnit.lean:112` is 173 columns: the recorded `exposed_public_body` byte for
  byte, so a ledger item, not a fix. `transport_cochain_simplex` duplicates `SingularIntegralCohomology.cast_cochain_simplex`
  (`Lib/AlgebraicTopology/SingularCochains/IntegralRing.lean:663`), which sits behind a module boundary. The all-degree
  unit laws `unitCochain_cup` (`IntegralRing.lean:733`) and `unitClass_cup` (`:828`) already exist there.

## Deviations of form

- Two private transport lemmas (`transport_natural`, `transport_cochain_simplex`) and one private `rfl` lemma
  (`preUnit_eq`, the record's comparison lemma) not named as outputs; all definitional bookkeeping.
- The two retired aliases moved to `Unused/` (per handoff and ruling (g)) rather than being deleted.
- The `/-! ### The zero-framing restriction units on H² -/` section heading moved with `restrictionUnit_H2_zero_bijective`.
- Module docstring of `SingularCupUnit` updated to describe all degrees.

## Returned

Nothing. Every recorded signature elaborated and was proved as stated.

## Correction 2026-11-22 (after review `s6-notes/review/stage6-simplify-c-FABLE-REVIEW.md`, F1)

The explanation of the closure change under "Checks" (the `+9` sentence) is wrong: it counts five new
`singularUnit._proof_*` and puts all nine constants in `SingularCupUnit`. Verified by a full closure dump of
`Center.Native.mathoverflow_1973_native` at base `86b5ee091` and at HEAD (`scratch/closure_all.lean`; dumps
`scratch/closure_base.txt` sha256 `cefcdbd2…0182b`, 141089 lines, `scratch/closure_head.txt` sha256 `4aa7bc44…3117`, 141098
lines; HEAD rebuilt afterwards). The diff gives exactly the reviewer's breakdown:

- `Lib.CategoryTheory.Sites.Leray.SingularCupUnit` **+8**: in `sheafCup_constantBaseUnit`, private `transport_natural`,
  `transport_cochain_simplex`, `preUnit_eq` (4 named) and `singularUnit._proof_2…5` (4; `singularUnit._proof_1` was already
  in the closure), which duplicate `constantCycle._proof_1…4`. The eight constants `constantCycle`, `constantCycle._proof_1…4`,
  `preUnit`, `preUnit._proof_1`, `preUnit.eq_1` only change name to their `_private…` forms (count-neutral).
- `Center.Native.HomologyReceipts` **+1**: in `targetCoordinates_zero._proof_1…5` (5); out the alias theorem
  `restrictionUnit_H2_zero_bijective` and three private `targetGeneratorCoordinate._proof_1…3` (4).

Total +9, 141089 → 141098; nothing different from the reviewer's count.
