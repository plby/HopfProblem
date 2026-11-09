/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement

/-!
# The alternation homotopy of the full Čech complex

For a linearly ordered index type, the alternation of a function `F` on `(n + 1)`-tuples sends a
tuple `f` with a repeated entry to zero and an injective tuple to `sign(σ) • F (f ∘ σ)`, where `σ`
sorts `f`. Alternation commutes with the coboundary of functions on tuples, and it is the identity
in degree zero.

The identity and the alternation are chain homotopic by the method of acyclic carriers (Munkres,
*Elements of Algebraic Topology*, Chapter 1): the carrier of a tuple is the full simplex on its
entries, which is a cone with apex any of these entries. Coning with apex the first entry `f 0`,
the homotopy is defined recursively by
`h F f = (1 - A) (c F) f - δ (h (c F)) f`, where `(c F) g = F (f 0, g)`, `A` is the alternation and
`δ` the coboundary, and it satisfies `h δ + δ h = 1 - A`. The value `h F f` only involves values of
`F` on tuples with entries among those of `f`.

For a presheaf of abelian groups the full Čech cochains are evaluated after restriction to the
intersection `U_f` of the tuple `f`, which lies in every intersection of a tuple with entries among
those of `f`. This gives the alternation of full Čech cochains and the homotopy between the
identity and the alternation (Godement, *Topologie algébrique et théorie des faisceaux*, II.5.2;
Stacks Project, Tag 01FG, for the statement).

## Main definitions

* `TupleFunction.coboundary`, `TupleFunction.alternate`, `TupleFunction.homotopy`
* `alternation`, `alternationHomotopy`, `alternationHomotopy_spec`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace

universe u v w w'

namespace TopologicalSpace.OpenCover.FullCech

namespace TupleFunction

variable {ι : Type v} {M : Type w} [AddCommGroup M]

/-! ## Coboundary and cones of functions on tuples -/

/-- The coboundary of a function on `(n + 1)`-tuples: the alternating sum of its values on the
faces of an `(n + 2)`-tuple. -/
def coboundary (n : ℕ) : ((Fin (n + 1) → ι) → M) →+ ((Fin (n + 2) → ι) → M) where
  toFun F g := ∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val • F (IndexTuple.face g k)
  map_zero' := by
    funext g
    simp
  map_add' F F' := by
    funext g
    simp [Finset.sum_add_distrib]

/-- The component formula for the coboundary. -/
theorem coboundary_apply (n : ℕ) (F : (Fin (n + 1) → ι) → M) (g : Fin (n + 2) → ι) :
    coboundary n F g = ∑ k : Fin (n + 2), (-1 : ℤ) ^ k.val • F (IndexTuple.face g k) :=
  rfl

/-- The cone of a function on `(n + 2)`-tuples with a given apex: its value on `g` is the value
of the function on the tuple `(v, g)`. -/
def cone (v : ι) (n : ℕ) : ((Fin (n + 2) → ι) → M) →+ ((Fin (n + 1) → ι) → M) where
  toFun F g := F (Fin.cons v g)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The component formula for the cone. -/
theorem cone_apply (v : ι) (n : ℕ) (F : (Fin (n + 2) → ι) → M) (g : Fin (n + 1) → ι) :
    cone v n F g = F (Fin.cons v g) :=
  rfl

/-- Deleting two positions of a tuple in either order gives the same tuple, after the usual
adjustment of the two positions. -/
private theorem face_face_swap {n : ℕ} (σ : Fin (n + 3) → ι) (i : Fin (n + 2)) (j : Fin (n + 3)) :
    IndexTuple.face (IndexTuple.face σ j) i =
      IndexTuple.face (IndexTuple.face σ (j.succAbove i)) (i.predAbove j) :=
  Fin.removeNth_removeNth_eq_swap σ i j

/-- The coboundary of functions on tuples squares to zero. -/
theorem coboundary_coboundary (n : ℕ) (F : (Fin (n + 1) → ι) → M) :
    coboundary (n + 1) (coboundary n F) = 0 := by
  funext σ
  change ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val • coboundary n F (IndexTuple.face σ j) = 0
  simp only [coboundary_apply, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product' (f := fun j i => ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) •
    F (IndexTuple.face (IndexTuple.face σ j) i))]
  let Q := Fin (n + 3) × Fin (n + 2)
  let S : Finset Q := {ji : Q | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ji : Q, ji ∈ S → Q := fun ji hji =>
    (ji.2.succ, Fin.castLT ji.1 (lt_of_le_of_lt (Finset.mem_filter.mp hji).right (Fin.is_lt ji.2)))
  apply Finset.sum_bij φ
  · intro ji hji
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hji ⊢
    omega
  · rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ, Fin.castSucc_castLT] using!
        congr_arg Fin.castSucc (congr_arg Prod.snd h),
      by simpa [φ] using! congr_arg Prod.fst h⟩
  · rintro ⟨j', i'⟩ hji'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hji'
    refine ⟨(Fin.castSucc i', j'.pred ?_), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hji'
    · simpa [S] using! Nat.le_sub_one_of_lt hji'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j, i⟩ hji
    have hji' : j ≤ Fin.castSucc i := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hji).right
    simp only [φ, ← neg_smul]
    congr 1
    · simp [pow_succ, mul_comm]
    · have hswap := face_face_swap σ i j
      rw [Fin.predAbove_of_le_castSucc _ _ hji', Fin.succAbove_of_le_castSucc _ _ hji'] at hswap
      exact congrArg F hswap

/-- The first face of a coned tuple is the original tuple. -/
private theorem face_cons_zero {n : ℕ} (v : ι) (g : Fin (n + 2) → ι) :
    IndexTuple.face (Fin.cons v g : Fin (n + 3) → ι) 0 = g := by
  funext j
  simp [IndexTuple.face]

/-- The remaining faces of a coned tuple are the cones of the faces. -/
private theorem face_cons_succ {n : ℕ} (v : ι) (g : Fin (n + 2) → ι) (k : Fin (n + 2)) :
    IndexTuple.face (Fin.cons v g : Fin (n + 3) → ι) k.succ =
      Fin.cons v (IndexTuple.face g k) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [IndexTuple.face]
  · simp [IndexTuple.face]

/-- The cone formula: coning a coboundary gives the function minus the coboundary of its cone. -/
theorem cone_coboundary (v : ι) (n : ℕ) (F : (Fin (n + 2) → ι) → M) :
    cone v (n + 1) (coboundary (n + 1) F) = F - coboundary n (cone v n F) := by
  funext g
  rw [cone_apply, coboundary_apply, Fin.sum_univ_succ, Pi.sub_apply, coboundary_apply,
    face_cons_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, face_cons_succ, cone_apply,
    pow_succ, mul_neg_one, neg_smul]

/-! ## Alternation -/

variable [LinearOrder ι]

/-- The alternation of a function on tuples: zero on a tuple with a repeated entry, and on an
injective tuple the value at the sorted tuple multiplied by the sign of the sorting
permutation. -/
def alternate (n : ℕ) : ((Fin (n + 1) → ι) → M) →+ ((Fin (n + 1) → ι) → M) where
  toFun F f := if Function.Injective f then
      (Equiv.Perm.sign (Tuple.sort f) : ℤ) • F (f ∘ Tuple.sort f) else 0
  map_zero' := by
    funext f
    simp
  map_add' F F' := by
    funext f
    by_cases hf : Function.Injective f <;> simp [hf, smul_add]

/-- Alternation on an injective tuple. -/
theorem alternate_of_injective (n : ℕ) (F : (Fin (n + 1) → ι) → M) (f : Fin (n + 1) → ι)
    (hf : Function.Injective f) :
    alternate n F f = (Equiv.Perm.sign (Tuple.sort f) : ℤ) • F (f ∘ Tuple.sort f) :=
  if_pos hf

/-- Alternation vanishes on a tuple with a repeated entry. -/
theorem alternate_of_not_injective (n : ℕ) (F : (Fin (n + 1) → ι) → M) (f : Fin (n + 1) → ι)
    (hf : ¬ Function.Injective f) : alternate n F f = 0 :=
  if_neg hf

/-- Alternation is the identity in degree zero. -/
theorem alternate_zero (F : (Fin 1 → ι) → M) : alternate 0 F = F := by
  funext f
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [alternate_of_injective 0 F f (Function.injective_of_subsingleton f),
    Subsingleton.elim (Tuple.sort f) 1]
  simp

/-- Alternation changes by the sign of a permutation of the tuple. -/
theorem alternate_comp_perm (n : ℕ) (F : (Fin (n + 1) → ι) → M) (f : Fin (n + 1) → ι)
    (e : Equiv.Perm (Fin (n + 1))) :
    alternate n F (f ∘ e) = (Equiv.Perm.sign e : ℤ) • alternate n F f := by
  by_cases hinj : Function.Injective f
  · have hinje : Function.Injective (f ∘ e) := hinj.comp e.injective
    rw [alternate_of_injective n F _ hinje, alternate_of_injective n F _ hinj]
    have hperm : e * Tuple.sort (f ∘ e) = Tuple.sort f := by
      apply Equiv.ext
      intro j
      apply hinj
      exact congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := e)) j
    have hsort : Tuple.sort (f ∘ e) = e⁻¹ * Tuple.sort f := by
      rw [← hperm, ← mul_assoc, inv_mul_cancel, one_mul]
    have hsign : (Equiv.Perm.sign (Tuple.sort (f ∘ e)) : ℤ) =
        (Equiv.Perm.sign e : ℤ) * (Equiv.Perm.sign (Tuple.sort f) : ℤ) := by
      rw [hsort, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
      rfl
    rw [hsign, mul_smul,
      Tuple.comp_perm_comp_sort_eq_comp_sort (f := f) (σ := e)]
  · have hinje : ¬ Function.Injective (f ∘ e) := by
      intro h
      apply hinj
      simpa [Function.comp_assoc] using h.comp e.symm.injective
    rw [alternate_of_not_injective n F _ hinje, alternate_of_not_injective n F _ hinj, smul_zero]

/-- On an injective tuple, alternation commutes with the coboundary: the faces of the tuple are
reindexed by the sorting permutation. -/
private theorem coboundary_alternate_of_injective (n : ℕ) (F : (Fin (n + 1) → ι) → M)
    (f : Fin (n + 2) → ι) (hf : Function.Injective f) :
    coboundary n (alternate n F) f = alternate (n + 1) (coboundary n F) f := by
  rw [alternate_of_injective _ _ _ hf, coboundary_apply, coboundary_apply, Finset.smul_sum,
    ← Equiv.sum_comp (Tuple.sort f)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hface : Function.Injective (IndexTuple.face f (Tuple.sort f l)) :=
    hf.comp Fin.succAbove_right_injective
  rw [alternate_of_injective _ _ _ hface, smul_smul, smul_smul,
    IndexTuple.sign_sort_face f hf l, ← IndexTuple.deletePerm_sort_eq_sort_face f hf l]
  congr 1
  congr 1
  funext j
  exact congrArg f (IndexTuple.succAbove_deletePerm (Tuple.sort f) l j)

/-- On a tuple with a repeated entry, the two faces deleting the repeated pair cancel in the
coboundary of an alternation. -/
private theorem alternate_face_add_eq_zero_of_eq (n : ℕ) (F : (Fin (n + 1) → ι) → M)
    (f : Fin (n + 2) → ι) {a b : Fin (n + 2)} (hab : f a = f b) (hne : a ≠ b) :
    (-1 : ℤ) ^ (a : ℕ) • alternate n F (IndexTuple.face f a) +
      (-1 : ℤ) ^ (b : ℕ) • alternate n F (IndexTuple.face f b) = 0 := by
  let p : Equiv.Perm (Fin (n + 2)) := Equiv.swap a b
  let e : Equiv.Perm (Fin (n + 1)) := IndexTuple.deletePerm p a
  have hpa : p a = b := by simp [p]
  have hswap : f ∘ p = f := by
    funext k
    by_cases hka : k = a
    · subst k
      simp [p, hab]
    by_cases hkb : k = b
    · subst k
      simp [p, hab]
    · simp [p, Equiv.swap_apply_of_ne_of_ne hka hkb]
  have hface : IndexTuple.face f b ∘ e = IndexTuple.face f a := by
    funext j
    change f (b.succAbove (e j)) = f (a.succAbove j)
    calc
      f (b.succAbove (e j)) = f (p (a.succAbove j)) := by
        rw [← hpa]
        exact congrArg f (IndexTuple.succAbove_deletePerm p a j)
      _ = f (a.succAbove j) := congrFun hswap (a.succAbove j)
  rw [← hface, alternate_comp_perm, smul_smul, ← add_smul]
  suffices (-1 : ℤ) ^ (a : ℕ) * (Equiv.Perm.sign e : ℤ) + (-1 : ℤ) ^ (b : ℕ) = 0 by
    rw [this, zero_smul]
  rw [IndexTuple.sign_deletePerm p a]
  simp only [hpa]
  have hsignp : (Equiv.Perm.sign p : ℤ) = -1 := by
    simp [p, Equiv.Perm.sign_swap hne]
  rw [hsignp]
  have hsquare : (-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (a : ℕ) = 1 := by
    rw [← pow_add]
    have hadd : (a : ℕ) + (a : ℕ) = 2 * (a : ℕ) := by omega
    rw [hadd, pow_mul]
    simp
  calc
    (-1 : ℤ) ^ (a : ℕ) * ((-1 : ℤ) ^ (b : ℕ) * -1 * (-1 : ℤ) ^ (a : ℕ)) + (-1 : ℤ) ^ (b : ℕ) =
      -((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (a : ℕ)) * (-1 : ℤ) ^ (b : ℕ) +
        (-1 : ℤ) ^ (b : ℕ) := by ring
    _ = 0 := by rw [hsquare]; ring

/-- On a tuple with a repeated entry, the coboundary of an alternation vanishes. -/
private theorem coboundary_alternate_of_not_injective (n : ℕ) (F : (Fin (n + 1) → ι) → M)
    (f : Fin (n + 2) → ι) (hf : ¬ Function.Injective f) :
    coboundary n (alternate n F) f = alternate (n + 1) (coboundary n F) f := by
  rw [alternate_of_not_injective _ _ _ hf, coboundary_apply]
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hf
  rw [Fintype.sum_eq_add _ _ hne fun k ⟨hka, hkb⟩ => ?_]
  · exact alternate_face_add_eq_zero_of_eq n F f hab hne
  have hface : ¬ Function.Injective (IndexTuple.face f k) := by
    rw [Function.not_injective_iff]
    obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hka.symm
    obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hkb.symm
    refine ⟨ia, ib, ?_, ?_⟩
    · simpa [IndexTuple.face, hia, hib] using hab
    · intro hiab
      apply hne
      rw [← hia, ← hib, hiab]
  rw [alternate_of_not_injective _ _ _ hface, smul_zero]

/-- Alternation commutes with the coboundary of functions on tuples. -/
theorem coboundary_alternate (n : ℕ) (F : (Fin (n + 1) → ι) → M) :
    coboundary n (alternate n F) = alternate (n + 1) (coboundary n F) := by
  funext f
  by_cases hf : Function.Injective f
  · exact coboundary_alternate_of_injective n F f hf
  · exact coboundary_alternate_of_not_injective n F f hf

/-! ## The cone homotopy -/

/-- The homotopy between the identity and the alternation, defined recursively by coning with
apex the first entry of the tuple: `h F f = (1 - A) (c F) f - δ (h (c F)) f` with
`(c F) g = F (f 0, g)`. -/
def homotopy : (n : ℕ) → ((Fin (n + 2) → ι) → M) →+ ((Fin (n + 1) → ι) → M)
  | 0 => 0
  | n + 1 =>
    { toFun := fun F f =>
        cone (f 0) (n + 1) F f - alternate (n + 1) (cone (f 0) (n + 1) F) f -
          coboundary n (homotopy n (cone (f 0) (n + 1) F)) f
      map_zero' := by
        funext f
        simp
      map_add' := fun F F' => by
        funext f
        simp only [map_add, Pi.add_apply]
        abel }

/-- The homotopy vanishes in degree zero. -/
theorem homotopy_zero : homotopy (ι := ι) (M := M) 0 = 0 :=
  rfl

/-- The recursive formula for the homotopy. -/
theorem homotopy_succ_apply (n : ℕ) (F : (Fin (n + 3) → ι) → M) (f : Fin (n + 2) → ι) :
    homotopy (n + 1) F f =
      cone (f 0) (n + 1) F f - alternate (n + 1) (cone (f 0) (n + 1) F) f -
        coboundary n (homotopy n (cone (f 0) (n + 1) F)) f :=
  rfl

/-- One inductive step of the homotopy formula. -/
private theorem homotopy_step (n : ℕ)
    (hprev : ∀ K : (Fin (n + 1) → ι) → M,
      coboundary n (homotopy n (coboundary n K)) = coboundary n (K - alternate n K))
    (F : (Fin (n + 2) → ι) → M) :
    homotopy (n + 1) (coboundary (n + 1) F) + coboundary n (homotopy n F) =
      F - alternate (n + 1) F := by
  funext f
  rw [Pi.add_apply, homotopy_succ_apply, cone_coboundary, Pi.sub_apply]
  set K := cone (f 0) n F
  simp only [map_sub, hprev K, Pi.sub_apply, coboundary_alternate]
  abel

/-- The homotopy formula `h δ + δ h = 1 - A` in positive degrees. -/
theorem homotopy_spec (n : ℕ) (F : (Fin (n + 2) → ι) → M) :
    homotopy (n + 1) (coboundary (n + 1) F) + coboundary n (homotopy n F) =
      F - alternate (n + 1) F := by
  induction n with
  | zero =>
    refine homotopy_step 0 (fun K => ?_) F
    rw [alternate_zero, sub_self, homotopy_zero]
    rfl
  | succ m ih =>
    refine homotopy_step (m + 1) (fun K => ?_) F
    rw [← ih K, map_add, coboundary_coboundary, add_zero]

/-- The homotopy formula in degree zero: both sides vanish. -/
theorem homotopy_spec_zero (F : (Fin 1 → ι) → M) :
    homotopy 0 (coboundary 0 F) = F - alternate 0 F := by
  rw [alternate_zero, sub_self]
  rfl

/-! ## Locality and naturality -/

/-- Alternation at a tuple only involves values on tuples with the same entries. -/
theorem alternate_congr (T : Set ι) (n : ℕ) {F F' : (Fin (n + 1) → ι) → M}
    (h : ∀ g : Fin (n + 1) → ι, (∀ j, g j ∈ T) → F g = F' g)
    {f : Fin (n + 1) → ι} (hf : ∀ j, f j ∈ T) : alternate n F f = alternate n F' f := by
  by_cases hinj : Function.Injective f
  · rw [alternate_of_injective _ _ _ hinj, alternate_of_injective _ _ _ hinj,
      h (f ∘ Tuple.sort f) fun j => hf _]
  · rw [alternate_of_not_injective _ _ _ hinj, alternate_of_not_injective _ _ _ hinj]

/-- The homotopy at a tuple only involves values on tuples with entries among a set containing
the entries of the tuple. -/
theorem homotopy_congr (T : Set ι) (n : ℕ) {F F' : (Fin (n + 2) → ι) → M}
    (h : ∀ g : Fin (n + 2) → ι, (∀ j, g j ∈ T) → F g = F' g)
    {f : Fin (n + 1) → ι} (hf : ∀ j, f j ∈ T) : homotopy n F f = homotopy n F' f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hc : ∀ g : Fin (m + 2) → ι, (∀ j, g j ∈ T) →
        cone (f 0) (m + 1) F g = cone (f 0) (m + 1) F' g := by
      intro g hg
      refine h _ fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hf 0
      · simpa using hg j
    rw [homotopy_succ_apply, homotopy_succ_apply, hc f hf, alternate_congr T _ hc hf,
      coboundary_apply, coboundary_apply]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [ih hc (f := IndexTuple.face f k) fun j => hf _]

/-- Alternation commutes with a homomorphism of coefficient groups. -/
theorem alternate_map {N : Type w'} [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (F : (Fin (n + 1) → ι) → M) (f : Fin (n + 1) → ι) :
    φ (alternate n F f) = alternate n (fun g => φ (F g)) f := by
  by_cases hinj : Function.Injective f
  · rw [alternate_of_injective _ _ _ hinj, alternate_of_injective _ _ _ hinj, map_zsmul]
  · rw [alternate_of_not_injective _ _ _ hinj, alternate_of_not_injective _ _ _ hinj, map_zero]

omit [LinearOrder ι] in
/-- The coboundary commutes with a homomorphism of coefficient groups. -/
theorem coboundary_map {N : Type w'} [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (F : (Fin (n + 1) → ι) → M) (g : Fin (n + 2) → ι) :
    φ (coboundary n F g) = coboundary n (fun x => φ (F x)) g := by
  simp [coboundary_apply, map_sum, map_zsmul]

/-- The homotopy commutes with a homomorphism of coefficient groups. -/
theorem homotopy_map {N : Type w'} [AddCommGroup N] (φ : M →+ N) (n : ℕ)
    (F : (Fin (n + 2) → ι) → M) (f : Fin (n + 1) → ι) :
    φ (homotopy n F f) = homotopy n (fun g => φ (F g)) f := by
  induction n with
  | zero =>
    change φ 0 = 0
    exact map_zero φ
  | succ m ih =>
    have hh : (fun x => φ (homotopy m (cone (f 0) (m + 1) F) x)) =
        homotopy m (fun g => φ (cone (f 0) (m + 1) F g)) := funext fun g => ih _ g
    rw [homotopy_succ_apply, homotopy_succ_apply, map_sub, map_sub, alternate_map,
      coboundary_map, hh]
    rfl

end TupleFunction

/-! ## Alternation of full Čech cochains -/

variable {X : TopCat.{u}} {ι : Type u}

/-- The intersection of a tuple lies in the intersection of every tuple with entries among its
entries. -/
theorem intersection_le_of_mem_range (U : ι → Opens X) {a b : ℕ} (f : Fin (a + 1) → ι)
    (g : Fin (b + 1) → ι) (hg : ∀ j, g j ∈ Set.range f) :
    IndexTuple.intersection U f ≤ IndexTuple.intersection U g := by
  change ⨅ i, U (f i) ≤ ⨅ j, U (g j)
  refine le_iInf fun j => ?_
  obtain ⟨i, hi⟩ := hg j
  rw [← hi]
  exact iInf_le _ i

/-- Two successive restrictions of a presheaf agree with any restriction along the composite. -/
private theorem map_map_apply (P : TopCat.Presheaf AddCommGrpCat.{u} X) {A B C : Opens X}
    (f : A ⟶ B) (g : B ⟶ C) (h : A ⟶ C) (x : P.obj (op C)) :
    P.map f.op (P.map g.op x) = P.map h.op x := by
  rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Subsingleton.elim (f ≫ g) h]

open scoped Classical in
/-- The values of a full Čech cochain restricted to an open `W`, extended by zero on the tuples
whose intersection does not contain `W`. -/
def localize (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ)
    (W : Opens X) : cochains U P a →+ ((Fin (a + 1) → ι) → P.obj (op W)) where
  toFun z g := if h : W ≤ IndexTuple.intersection U g then P.map (homOfLE h).op (z g) else 0
  map_zero' := by
    funext g
    split_ifs <;> simp
  map_add' z z' := by
    funext g
    by_cases h : W ≤ IndexTuple.intersection U g <;> simp [h]

/-- The restricted value of a cochain on a tuple whose intersection contains `W`. -/
theorem localize_apply (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) {a : ℕ}
    {W : Opens X} (z : cochains U P a) {g : Fin (a + 1) → ι}
    (h : W ≤ IndexTuple.intersection U g) :
    localize U P a W z g = P.map (homOfLE h).op (z g) :=
  dif_pos h

/-- Restricting to the intersection of the tuple itself recovers the value of the cochain. -/
theorem localize_self (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) {a : ℕ}
    (z : cochains U P a) (f : Fin (a + 1) → ι) :
    localize U P a (IndexTuple.intersection U f) z f = z f := by
  rw [localize_apply U P z le_rfl, Subsingleton.elim (homOfLE _) (𝟙 _), op_id, P.map_id]
  rfl

/-- Restriction along `W ⊆ W'` of the values restricted to `W'`. -/
theorem localize_restrict (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) {a : ℕ}
    {W W' : Opens X} (i : W ⟶ W') (z : cochains U P a) {g : Fin (a + 1) → ι}
    (hg : W' ≤ IndexTuple.intersection U g) :
    P.map i.op (localize U P a W' z g) = localize U P a W z g := by
  rw [localize_apply U P z hg, localize_apply U P z ((leOfHom i).trans hg), map_map_apply]

/-- On the tuples whose intersection contains `W`, restriction to `W` intertwines the full Čech
differential with the coboundary of functions on tuples. -/
theorem localize_differential (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {a : ℕ} {W : Opens X} (z : cochains U P a) {g : Fin (a + 2) → ι}
    (hg : W ≤ IndexTuple.intersection U g) :
    localize U P (a + 1) W (differential U P a z) g =
      TupleFunction.coboundary a (localize U P a W z) g := by
  rw [localize_apply U P _ hg, differential_apply, map_sum, TupleFunction.coboundary_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, localize_apply U P z (hg.trans (IndexTuple.intersection_le_face U g k)),
    map_map_apply]

variable [LinearOrder ι]

/-- The alternation of full Čech cochains: on an injective tuple, the value at the sorted tuple
multiplied by the sign of the sorting permutation; zero on a tuple with a repeated index. -/
def alternation (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    cochains U P a →+ cochains U P a where
  toFun z f := TupleFunction.alternate a (localize U P a (IndexTuple.intersection U f) z) f
  map_zero' := by
    funext f
    simp
  map_add' z z' := by
    funext f
    simp

/-- The alternation of a full Čech cochain on an injective tuple. -/
theorem alternation_apply_of_injective (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    {a : ℕ} (z : cochains U P a) (f : Fin (a + 1) → ι) (hf : Function.Injective f)
    (h : IndexTuple.intersection U f ≤ IndexTuple.intersection U (f ∘ Tuple.sort f)) :
    alternation U P a z f =
      (Equiv.Perm.sign (Tuple.sort f) : ℤ) • P.map (homOfLE h).op (z (f ∘ Tuple.sort f)) := by
  change TupleFunction.alternate a _ f = _
  rw [TupleFunction.alternate_of_injective _ _ _ hf, localize_apply U P z h]

/-- The alternation of a full Čech cochain vanishes on a tuple with a repeated index. -/
theorem alternation_apply_of_not_injective (U : ι → Opens X)
    (P : TopCat.Presheaf AddCommGrpCat.{u} X) {a : ℕ} (z : cochains U P a) (f : Fin (a + 1) → ι)
    (hf : ¬ Function.Injective f) : alternation U P a z f = 0 :=
  TupleFunction.alternate_of_not_injective _ _ _ hf

/-- The alternation is the identity in degree zero. -/
theorem alternation_zero (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) :
    alternation U P 0 = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun z => funext fun f => ?_
  change TupleFunction.alternate 0 _ f = z f
  rw [TupleFunction.alternate_zero, localize_self]

/-- The homotopy between the identity and the alternation of full Čech cochains: the cone
homotopy of the cochain restricted to the intersection of the tuple. -/
def alternationHomotopy (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) (a : ℕ) :
    cochains U P (a + 1) →+ cochains U P a where
  toFun z f := TupleFunction.homotopy a (localize U P (a + 1) (IndexTuple.intersection U f) z) f
  map_zero' := by
    funext f
    simp
  map_add' z z' := by
    funext f
    simp

/-- The alternation homotopy vanishes in degree zero. -/
theorem alternationHomotopy_zero (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X) :
    alternationHomotopy U P 0 = 0 :=
  rfl

/-- The homotopy formula `h d + d h = 1 - A` for the alternation of full Čech cochains in
positive degrees. -/
theorem alternationHomotopy_spec (U : ι → Opens X) (P : TopCat.Presheaf AddCommGrpCat.{u} X)
    (a : ℕ) (z : cochains U P (a + 1)) :
    alternationHomotopy U P (a + 1) (differential U P (a + 1) z) +
      differential U P a (alternationHomotopy U P a z) = z - alternation U P (a + 1) z := by
  funext f
  have h1 : alternationHomotopy U P (a + 1) (differential U P (a + 1) z) f =
      TupleFunction.homotopy (a + 1)
        (TupleFunction.coboundary (a + 1)
          (localize U P (a + 1) (IndexTuple.intersection U f) z)) f :=
    TupleFunction.homotopy_congr (Set.range f) (a + 1)
      (fun g hg => localize_differential U P z (intersection_le_of_mem_range U f g hg))
      (fun j => ⟨j, rfl⟩)
  have h2 : differential U P a (alternationHomotopy U P a z) f =
      TupleFunction.coboundary a (TupleFunction.homotopy a
        (localize U P (a + 1) (IndexTuple.intersection U f) z)) f := by
    rw [differential_apply, TupleFunction.coboundary_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine (TupleFunction.homotopy_map (P.map (IndexTuple.faceHom U f k).op).hom a _ _).trans ?_
    exact TupleFunction.homotopy_congr (Set.range (IndexTuple.face f k)) a
      (fun g hg => localize_restrict U P _ z
        (intersection_le_of_mem_range U (IndexTuple.face f k) g hg))
      (fun j => ⟨j, rfl⟩)
  have h3 := congrFun (TupleFunction.homotopy_spec a
    (localize U P (a + 1) (IndexTuple.intersection U f) z)) f
  rw [Pi.add_apply, h1, h2, ← Pi.add_apply, h3, Pi.sub_apply, localize_self]
  rfl

end TopologicalSpace.OpenCover.FullCech
