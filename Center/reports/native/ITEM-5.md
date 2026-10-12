# Items 4–5 — the rank-one instance and the reduction of freeness to the base

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the items `495ecfe6`.

## Item 5: `Center/Native/DeckGroupStructure.lean` (all proved, any rank)

* `LatticeData.torusAction : Γ →* Equiv.Perm (Torus n)`, `a_i ↦ g_i` (the cap maps as permutations
  of order `3`, `4` by `capMap_i_iterate_three/four`); `LatticeData.linRep : Γ →* (Matrix (Fin n) (Fin n) ℤ)ˣ`,
  `a_i ↦ A_i`, with its real matrices `linRepReal`.
* `IsAffineLift e g c`: `e = ((h, x) ↦ (g · h, A_g x + c))` and `x ↦ A_g x + c` descends to
  `torusAction g` on `Tⁿ`.  Closed under `1`, `*`, `⁻¹` (`isAffineLift_one/mul/inv`; the inverse uses
  `A_{g⁻¹} A_g = 1` and the descent identity), so `AffineLift` is a subgroup; the translations and the
  two lifts are affine lifts; **`deckGroup_le_affineLift : D.DeckGroup ≤ D.AffineLift`**.
* `BaseFixedPointConjugate` (the new base placeholder P1′): a nontrivial element of `Γ` with a fixed
  point in `ℍ` is conjugate to a nontrivial power of `a₁` or `a₂`.
* `torusAction_ne_of_baseFixedPoint`: under P1′, the torus action of such a `g` is fixed-point free
  (conjugate `[x]` back to a fixed point of `g_i^k` and apply Lemma 2.4);
  `eq_one_of_isAffineLift_fixed`: an affine lift with a fixed point is the identity (base part trivial
  ⇒ `c = 0`; nontrivial ⇒ contradiction); **`isCancelSMul_of_baseFixedPointConjugate`**: the deck
  action of every lattice datum is free under P1′; `OpenCenterHypotheses.ofBase`.
* `Placeholders` now has `baseFixedPointConjugate` and `properlyDiscontinuous` instead of
  `openCenter : OpenCenterHypotheses` (`Placeholders.openCenter` derives the latter).

Mathematically: P1 ("the deck action is free") = fibre side (Lemma 2.4, done) + base side (P1′).
P1′ is a statement about `Δ(3,4,∞)` on `ℍ` only; its content is discreteness (the P2 half: an
elliptic element of a discrete group has finite order) plus the torsion theorem for free products.

## Item 4: the rank-one instance

`rankOneData.OpenCenter` (= `RankOneOpenCenter`, the complement of the `(3,4)` torus knot as the
Seifert circle bundle over `ℍ/Δ(3,4,∞)`) goes through the same generic statements: Lemma 2.4
(`rankOne_capMap_i_iterate_ne`: rotations of the circle by `k/3`, `k/4`), the deck relations
(`ã₁³ = t_1`, `ã₂⁴ = t_{-1}`, `ℤ` central), `DeckGroup ≤ AffineLift`, and freeness from P1′.  The
finding the owner asked for: **the base side (P1′, P2) is identical in rank one and rank four** —
the rank-one shadow costs nothing on the fibre side (already generic) and saves nothing on the base
side.  P5 for rank one (`π₁` of the lens space `L(12ℓ-1,·)` through van Kampen) needs the covering
structure, i.e. P1′/P2, like rank four; its algebraic half is `RankOne.lean` (Stage 4).

## Check lines (head of these items)

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9584 jobs).`
* 7 probes added for `DeckGroupStructure`, all standard; the native theorems standard.
* Register: P1 replaced by P1′ (`Center/Native/PLACEHOLDERS.md`).
