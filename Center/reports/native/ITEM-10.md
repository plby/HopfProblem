# Item 10 — torsion in free products; P1′ follows from P2′

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `1c6438a4`.

`Center/Native/FreeProductTorsion.lean` (generic, `Monoid.CoprodI` of any family of groups, all
proved): `NeWord.length`; `NeWord.prod_ne_one` (uniqueness of reduced words); `NeWord.iterate`
and **`not_isOfFinOrder_prod`** (a word from `i` to `j ≠ i` has infinite order: its powers are the
concatenated words); `prod_eq_head_mul`, `prod_eq_of_head_of_length_eq_one`, `eq_of_length_eq_one`;
`exists_head_decomp` / `exists_last_decomp` (a word is one letter or `head * rest` with `rest`
starting in another factor, built from the list through `of_word`); `length_inv`;
**`exists_conj_of_isOfFinOrder`** (cyclic reduction by strong induction on the length: conjugating
`x m y` by `x` gives `m (y x)`, shorter or of infinite order); **`eq_one_or_exists_conj_of_isOfFinOrder`**:
an element of finite order of `CoprodI G` is `1` or `u * of x * u⁻¹`.  Not in Mathlib; a candidate for `Lib/`.

`Center/Native/BaseFixedPoint.lean`: `Γ ≅ CoprodI CyclicFactor` (`toCoprodI`, `ofCoprodI`, both
compositions the identity); `eq_one_or_conj_of_isOfFinOrder` on `Γ` (the conjugate letter is `a₁^k`,
`0<k<3`, or `a₂^k`, `0<k<4`); `isOfFinOrder_of_fixed`: under proper discontinuity an element fixing a
point has finite order (the stabiliser `{γ | γ{h} ∩ {h} ≠ ∅}` is finite, pigeonhole on the powers);
**`baseFixedPointConjugate_of_properlyDiscontinuous`**: P1′ follows from P2′;
`LatticeData.openCenterHypotheses_of_baseDiscreteness`: freeness and proper discontinuity of the deck
action of every rank from P2′ alone.  `Placeholders` loses the field `baseFixedPointConjugate`;
`fundamentalGroupEquiv'` / `openCenter_fundamentalGroupEquiv` take only `BaseDiscreteness`.

Register: 11 entries; the open center now rests on the single base statement P2′ (discreteness of
`Δ(3,4,∞)`), everything else about `X°` is proved.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9592 jobs).`;
134 probes, all standard; the native theorems standard.
