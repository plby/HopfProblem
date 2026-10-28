/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

universe u v

/-!
# Torsion in a free product is conjugate into a factor

For a free product `CoprodI G` of groups, every element of finite order is `1` or conjugate to
an element of one of the factors (`Monoid.CoprodI.eq_one_or_exists_conj_of_isOfFinOrder`).
This is the classical consequence of the normal form: a nonempty reduced word is cyclically
reduced after conjugation by its first letters, and a cyclically reduced word whose first and
last letters lie in different factors has all its powers nonempty reduced words, hence infinite
order.

The proof is organised on Mathlib's `NeWord` (nonempty reduced words with specified first and
last factors `i`, `j`):

* `NeWord.prod_ne_one`: the product of a nonempty reduced word is not `1` (uniqueness of reduced
  words, `Word.equiv`);
* `NeWord.not_isOfFinOrder_prod`: if `i ≠ j`, every positive power of `w.prod` is the product of
  the concatenated word, hence not `1`; so `w.prod` has infinite order;
* `NeWord.exists_head_decomp` / `exists_last_decomp`: a word is a single letter or
  `head * rest` with `rest` starting in another factor (and symmetrically for the last letter);
* `NeWord.exists_conj_of_isOfFinOrder`: for `w : NeWord i i` of finite order, by strong
  induction on the length, `w.prod` is conjugate to a single letter — conjugating by the first
  letter `x` turns `x * m * y` into `m * (y x)`, which is either shorter and of the same shape,
  or a word from a factor `k ≠ i` to `i` (infinite order, contradiction).

(Lyndon–Schupp, Combinatorial Group Theory, IV.1.6.  Promoted verbatim from
`Center/Native/FreeProductTorsion.lean`, 2026-10-14.)
-/

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

theorem isOfFinOrder_conj {H : Type*} [Group H] {g u : H} (h : IsOfFinOrder g) :
    IsOfFinOrder (u * g * u⁻¹) := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [conj_pow, hpow, mul_one, mul_inv_cancel]⟩

namespace NeWord

/-- The length of a nonempty reduced word. -/
def length {i j : ι} (w : NeWord G i j) : ℕ := w.toList.length

theorem toWord_ne_empty {i j : ι} (w : NeWord G i j) : w.toWord ≠ Word.empty := by
  intro h
  have := congrArg Word.toList h
  exact w.toList_ne_nil this

theorem toWord_toList {i j : ι} (w : NeWord G i j) : w.toWord.toList = w.toList := rfl

/-- The product of a nonempty reduced word is not `1`. -/
theorem prod_ne_one [DecidableEq ι] [∀ i, DecidableEq (G i)] {i j : ι} (w : NeWord G i j) :
    w.prod ≠ 1 := by
  intro h
  apply w.toWord_ne_empty
  apply Word.equiv.symm.injective
  show w.toWord.prod = Word.empty.prod
  rw [Word.prod_empty]
  exact h

/-- Concatenating `n + 1` copies of a word from `i` to `j ≠ i`. -/
def iterate {i j : ι} (w : NeWord G i j) (hij : j ≠ i) : ℕ → NeWord G i j
  | 0 => w
  | n + 1 => append w hij (iterate w hij n)

theorem iterate_prod {i j : ι} (w : NeWord G i j) (hij : j ≠ i) (n : ℕ) :
    (iterate w hij n).prod = w.prod ^ (n + 1) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate, append_prod, ih, ← pow_succ']

/-- A word from `i` to `j ≠ i` has infinite order. -/
theorem not_isOfFinOrder_prod [DecidableEq ι] [∀ i, DecidableEq (G i)] {i j : ι}
    (w : NeWord G i j) (hij : j ≠ i) :
    ¬ IsOfFinOrder w.prod := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← iterate_prod w hij m] at hpow
  exact prod_ne_one _ hpow

/-- The product of a word is its first letter times the product of the rest of its list. -/
theorem prod_eq_head_mul {i j : ι} (w : NeWord G i j) :
    w.prod = of w.head * (w.toList.tail.map fun l => of l.snd).prod := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp w.toList_head?
  show (w.toList.map fun l => of l.snd).prod = _
  rw [hrest, List.map_cons, List.prod_cons, List.tail_cons]

/-- A word of length one is a single letter. -/
theorem prod_eq_of_head_of_length_eq_one {i j : ι} (w : NeWord G i j) (h : w.length = 1) :
    w.prod = of w.head := by
  rw [prod_eq_head_mul]
  have : w.toList.tail = [] := by
    rw [← List.length_eq_zero_iff, List.length_tail]
    simp only [length] at h
    omega
  rw [this, List.map_nil, List.prod_nil, mul_one]

/-- A word of length one from `i` to `j` has `i = j`. -/
theorem eq_of_length_eq_one {i j : ι} (w : NeWord G i j) (h : w.length = 1) : i = j := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp w.toList_head?
  have hl := w.toList_getLast?
  have hr : rest = [] := by
    have := congrArg List.length hrest
    simp only [length] at h
    rw [h, List.length_cons] at this
    exact List.length_eq_zero_iff.mp (by omega)
  rw [hrest, hr] at hl
  simp only [List.getLast?_singleton, Option.some.injEq] at hl
  exact congrArg Sigma.fst hl

/-- A word is a single letter, or its first letter followed by a shorter word starting in
another factor. -/
theorem exists_head_decomp {i j : ι} (w : NeWord G i j) :
    w.length = 1 ∨
      ∃ (k : ι) (_hik : i ≠ k) (w' : NeWord G k j), w.prod = of w.head * w'.prod ∧
        w'.length + 1 = w.length := by
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp w.toList_head?
  rcases rest with _ | ⟨y, rest⟩
  · left
    simp [length, hrest]
  · right
    -- the rest of the list is a reduced word
    have hne : ∀ l ∈ y :: rest, Sigma.snd l ≠ 1 := fun l hl =>
      w.toWord.ne_one l (by rw [toWord_toList, hrest]; exact List.mem_cons_of_mem _ hl)
    have hchain := w.toWord.chain_ne
    rw [toWord_toList, hrest, List.isChain_cons_cons] at hchain
    let W : Word G := ⟨y :: rest, hne, hchain.2⟩
    obtain ⟨k, j', w', hw'⟩ := of_word W (by intro h; have := congrArg Word.toList h; simp [W] at this)
    have hlist : w'.toList = y :: rest := by rw [← toWord_toList, hw']
    -- the first index of the rest is `y.1 = k`, different from `i`
    have hk : y.1 = k := by
      have := w'.toList_head?
      rw [hlist] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      exact congrArg Sigma.fst this
    -- the last index of the rest is `j`
    have hj : j' = j := by
      have h1 := w'.toList_getLast?
      have h2 := w.toList_getLast?
      rw [hlist] at h1
      rw [hrest, List.getLast?_cons_cons] at h2
      rw [h1] at h2
      exact congrArg Sigma.fst (Option.some.inj h2)
    subst hj
    refine ⟨k, hk ▸ hchain.1, w', ?_, ?_⟩
    · rw [prod_eq_head_mul, hrest, List.tail_cons]
      congr 1
      show _ = (w'.toList.map fun l => of l.snd).prod
      rw [hlist]
    · simp [length, hlist, hrest]

theorem length_inv {i j : ι} (w : NeWord G i j) : w.inv.length = w.length := by
  induction w with
  | singleton x hx => rfl
  | append w₁ hne w₂ ih₁ ih₂ =>
    simp only [length, inv, toList, List.length_append] at *
    omega

/-- A word is a single letter, or a shorter word ending in another factor followed by its last
letter. -/
theorem exists_last_decomp {i j : ι} (w : NeWord G i j) :
    w.length = 1 ∨
      ∃ (k : ι) (_hjk : j ≠ k) (w' : NeWord G i k), w.prod = w'.prod * of w.last ∧
        w'.length + 1 = w.length := by
  rcases exists_head_decomp w.inv with h | ⟨k, hjk, w', hprod, hlen⟩
  · left
    rwa [length_inv] at h
  · right
    refine ⟨k, hjk, w'.inv, ?_, ?_⟩
    · have := congrArg (·⁻¹) hprod
      simp only [inv_prod, inv_inv, inv_head, mul_inv_rev, map_inv] at this
      rw [this, inv_prod]
    · rw [length_inv]; rwa [length_inv] at hlen

/-- Cyclic reduction: a word from `i` to `i` whose product has finite order is conjugate to a
single letter. -/
theorem exists_conj_of_isOfFinOrder [DecidableEq ι] [∀ i, DecidableEq (G i)] :
    ∀ (n : ℕ) {i : ι} (w : NeWord G i i), w.length = n → IsOfFinOrder w.prod →
      ∃ (k : ι) (x : G k) (u : CoprodI G), w.prod = u * of x * u⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i w hlen hfin
  rcases exists_head_decomp w with h1 | ⟨k, hik, w', hprod, hlen'⟩
  · exact ⟨i, w.head, 1, by rw [prod_eq_of_head_of_length_eq_one w h1]; simp⟩
  · rcases exists_last_decomp w' with h1' | ⟨k', hik', w'', hprod', hlen''⟩
    · exact absurd (eq_of_length_eq_one w' h1') (Ne.symm hik)
    · -- `w = x * w'' * y`; conjugate by `x`
      set x := w.head
      set y := w'.last
      have hconj : (of x)⁻¹ * w.prod * of x = w''.prod * of (y * x) := by
        rw [hprod, hprod', map_mul]; group
      have hfin' : IsOfFinOrder (w''.prod * of (y * x)) := by
        rw [← hconj]
        simpa using isOfFinOrder_conj (u := (of x)⁻¹) hfin
      by_cases hyx : y * x = 1
      · rw [hyx, map_one, mul_one] at hconj hfin'
        by_cases hkk : k = k'
        · subst hkk
          obtain ⟨m, xm, u, hu⟩ := ih w''.length (by omega) w'' rfl hfin'
          refine ⟨m, xm, of x * u, ?_⟩
          have : w.prod = of x * w''.prod * (of x)⁻¹ := by
            rw [← hconj]; group
          rw [this, hu]; group
        · exact absurd hfin' (not_isOfFinOrder_prod w'' (Ne.symm hkk))
      · -- `w'' * (y x)` is a word from `k` to `i`, `k ≠ i`: infinite order
        have := not_isOfFinOrder_prod (append w'' (Ne.symm hik') (singleton (y * x) hyx)) hik
        rw [append_prod, prod_singleton] at this
        exact absurd hfin' this

end NeWord

/-- Torsion in a free product is conjugate into a factor: an element of finite order of
`CoprodI G` is `1` or of the form `u * of x * u⁻¹`. -/
theorem eq_one_or_exists_conj_of_isOfFinOrder [DecidableEq ι] [∀ i, DecidableEq (G i)]
    (g : CoprodI G) (hg : IsOfFinOrder g) :
    g = 1 ∨ ∃ (k : ι) (x : G k) (u : CoprodI G), g = u * of x * u⁻¹ := by
  by_cases h1 : g = 1
  · exact Or.inl h1
  · right
    have hW : Word.equiv g ≠ Word.empty := by
      intro h
      apply h1
      have := congrArg Word.equiv.symm h
      rwa [Equiv.symm_apply_apply] at this
    obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv g) hW
    have hprod : w.prod = g := by
      show w.toWord.prod = g
      rw [hw]
      exact Word.equiv.symm_apply_apply g
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, x, u, hu⟩ := NeWord.exists_conj_of_isOfFinOrder w.length w rfl (hprod ▸ hg)
      exact ⟨k, x, u, hprod ▸ hu⟩
    · exact absurd (hprod ▸ hg) (NeWord.not_isOfFinOrder_prod w (Ne.symm hij))

/-- A nontrivial element of finite order in a free product of groups is conjugate to a nontrivial
element of one of the factors. -/
theorem nontrivial_torsion_conjugate_factor
    {ι : Type u} {G : ι → Type v} [∀ i, Group (G i)]
    (g : _root_.Monoid.CoprodI G) (hg : IsOfFinOrder g) (hne : g ≠ 1) :
  ∃ (i : ι) (x : G i) (a : _root_.Monoid.CoprodI G), x ≠ 1 ∧ g = a * _root_.Monoid.CoprodI.of (M := G) x * a⁻¹ := by
  classical
  rcases eq_one_or_exists_conj_of_isOfFinOrder g hg with h | ⟨k, x, u, hu⟩
  · exact absurd h hne
  · refine ⟨k, x, u, fun hx => hne ?_, hu⟩
    rw [hu, hx, map_one, mul_one, mul_inv_cancel]

end Monoid.CoprodI
