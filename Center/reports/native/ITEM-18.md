# Item 18 — the cusp stabiliser and precise invariance of the horoball: P3a proved (round 6)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `6644a328`.

## What was built

`Center/Native/CuspStabilizer.lean` (new, fully proved):

* Matrices of elements: `exists_sl_of_baseAction` (every `g ∈ Γ` acts through some `M ∈ SL(2,ℝ)`),
  `eq_or_eq_neg_of_slToHomeo_eq` (two matrices with the same action differ by a sign: a matrix acting
  trivially fixes `i` and `2i`, hence is `±1`); `ActsAs g N` (`g` acts in the horocyclic coordinate
  through `N = cuspCoordMat · M · cuspCoordMat⁻¹`), closed under products, inverses, powers, signs;
  `actsAs_a₀ : ActsAs a₀ (transl (1/2))`.
* `not_tendsto_of_injective`: by proper discontinuity (item 17) no sequence of distinct elements moves
  a point to a sequence converging to it.
* **Shimizu's lemma** `two_le_abs_entry`: if `N 1 0 ≠ 0` then `|N 1 0| ≥ 2`.  The iteration
  `g_{n+1} = g_n a₀ g_n⁻¹`, `P_{n+1} = P_n T P_n⁻¹` has `c_{n+1} = -c_n²/2`, `a_{n+1} = 1 - a_n c_n/2`,
  `b_{n+1} = a_n²/2`, `d_{n+1} = 1 + a_n c_n/2`; for `0 < |c_0| < 2` the `|c_n|` strictly decrease to `0`
  (so the `g_n` are distinct) and once `|c_0| ≤ 1/2` the entries converge to those of `T`, so
  `g_n a₀⁻¹` moves the base point `cuspCoord⁻¹ i` back to itself in the limit — contradiction.
* `entry_eq_zero_of_mem_horoball`: for `R ≥ 1/2` an element moving a point of `B_R` into `B_R` fixes
  the cusp (`im(N w) = im w / |c w + d|² ≤ 1/(4 im w) < 1/2`).
* The cusp stabiliser: `sq_eq_one_of_entry_eq_zero` (an upper-triangular `N` has `(N 0 0)² = 1`: otherwise
  `g^n a₀ g^{-n}` are translations by `(N 0 0)^{2n}/2 → 0`, distinct), so every stabiliser element is
  `±` a translation (`exists_transl_of_entry_eq_zero`).  The translation amounts form an additive
  subgroup `translations ∋ 1/2` of `ℝ`, not dense (`not_dense_translations`: a dense subgroup gives
  distinct translations tending to `0`), hence `t₀ ℤ` with `1/2 = m t₀`, `m ≥ 1`
  (`exists_generator_translations`, Mathlib's `AddSubgroup.dense_or_cyclic`).
* `t₀ = 1/2` (`translations_eq`): the inverse coordinate is `z = c₁ - 1/w` (`coe_cuspCoord_symm`), the
  strip `(√2-1)/4 < Re w < √2/4`, `Im w ≥ 1` lies in the free region `pingRegion`
  (`stripPoint_mem_pingRegion` — the two sides of the quadrilateral at the cusp `c₁` are the lines
  `Re w = (√2-1)/4` and `Re w = √2/4`, width `1/4`), so a translation by `0 < t < 1/4` would move a
  point of the free region into it (`not_translation_small`, against `disjoint_smul_pingRegion`),
  which excludes `m ≥ 3`; `m = 2` would make `a₀` a square, excluded by the character
  `parity : Γ → ℤ/4`, `a₁ ↦ 0`, `a₂ ↦ 1`, under which `a₀ ↦ 3` is not a square (`not_sq_eq_a₀`).
* `mem_zpowers_a₀_of_transl`, and **`horoballPreciselyInvariant : 1/2 ≤ R → HoroballPreciselyInvariant R`**.

`CuspData` loses the fields `R_pos` and `preciselyInvariant`, keeping `half_le_R : 1/2 ≤ R`;
`CuspData.preciselyInvariant` is a theorem.  P3 = P3b (the open cap with its projection) + P3c (the
compact core).

## Old and new forms

Old: `CuspData.preciselyInvariant : HoroballPreciselyInvariant R` assumed (P3a, "Shimizu's lemma and
`Stab(c₁) = ⟨a₀⟩` from the cusp cycle of the fundamental domain, weeks").  New: proved for every
`R ≥ 1/2` from discreteness alone; the stabiliser identification did not need the full fundamental
domain, only the width of the free region's cusp strip and a character of `Γ`.

## Check lines

`lake build Center Center.Proof.AxiomAudit W4W1` (guarded wrapper) → `Build completed successfully (9601 jobs)`;
197 probes, all standard, no `sorryAx`.
`closure_count W4W1.NativeCircuit Center.Native.mathoverflow_1973_of_native Hopf` → `99209 constants, 0 from modules with prefix Hopf`.
`scripts/lib_stock_census.py --check` → `ratchet PASS: 38 <= baseline 1648`.  Isolation greps empty.
