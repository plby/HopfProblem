/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.FreeProduct.Torsion
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.ULift

/-!
# Centralizers of factor elements in a free product

In a free product `CoprodI G` of groups, an element commuting with a nontrivial element `a` of a
factor `G i` lies in that factor (`Monoid.CoprodI.exists_eq_of_of_commute`), so the centralizer
of `of a` is the image of the centralizer of `a` in `G i` (`Monoid.CoprodI.centralizer_of`).
The proof compares normal forms: if `g` has reduced word `w`, the reduced words of `a g` and
`g a` must agree, which forces `w` to start and end in the factor `i` and, if `w` has more than
one letter, `a · head w = head w`.

The binary free product `A ∗ B` (`Monoid.Coprod`) is identified with the free product of the
family indexed by `Bool` (`Monoid.Coprod.equivCoprodI`), which transports the statement to
`Monoid.Coprod.centralizer_inl`.
-/

namespace Monoid.CoprodI

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

namespace NeWord

theorem toWord_eq_of_prod_eq {i j k l : ι} {w₁ : NeWord G i j} {w₂ : NeWord G k l}
    (h : w₁.prod = w₂.prod) : w₁.toWord = w₂.toWord := by
  classical
  exact Word.equiv.symm.injective h

theorem toList_eq_of_prod_eq {i j k l : ι} {w₁ : NeWord G i j} {w₂ : NeWord G k l}
    (h : w₁.prod = w₂.prod) : w₁.toList = w₂.toList :=
  congrArg Word.toList (toWord_eq_of_prod_eq h)

/-- Reduced words with the same product start in the same factor. -/
theorem fst_eq_of_prod_eq {i j k l : ι} {w₁ : NeWord G i j} {w₂ : NeWord G k l}
    (h : w₁.prod = w₂.prod) : i = k := by
  have := congrArg List.head? (toList_eq_of_prod_eq h)
  rw [toList_head?, toList_head?] at this
  exact congrArg Sigma.fst (Option.some.inj this)

/-- Reduced words with the same product and the same first factor have the same first letter. -/
theorem head_eq_of_prod_eq {i j l : ι} {w₁ : NeWord G i j} {w₂ : NeWord G i l}
    (h : w₁.prod = w₂.prod) : w₁.head = w₂.head := by
  have := congrArg List.head? (toList_eq_of_prod_eq h)
  rw [toList_head?, toList_head?] at this
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj this)).2

theorem replaceHead_last {i j : ι} (x : G i) (hx : x ≠ 1) (w : NeWord G i j) (hw : w.length ≠ 1) :
    (replaceHead x hx w).last = w.last := by
  cases w with
  | singleton => exact absurd rfl hw
  | append _ _ _ => simp [replaceHead]

theorem mulHead_last {i j : ι} (w : NeWord G i j) (hw : w.length ≠ 1) (x : G i)
    (hx : x * w.head ≠ 1) : (mulHead w x hx).last = w.last :=
  replaceHead_last _ _ _ hw

/-- Right multiplication by a letter: the product is `1`, or the product of a reduced word
starting in the same factor. -/
theorem exists_prod_mul_of {i j k : ι} (w : NeWord G i j) (b : G k) (hb : b ≠ 1) :
    w.prod * of b = 1 ∨ ∃ (l : ι) (w' : NeWord G i l), w.prod * of b = w'.prod := by
  by_cases hjk : j = k
  · subst hjk
    rcases exists_last_decomp w with h1 | ⟨k', hjk', w'', hprod, -⟩
    · have hij := eq_of_length_eq_one w h1
      subst hij
      rw [prod_eq_of_head_of_length_eq_one w h1, ← map_mul]
      by_cases h : w.head * b = 1
      · left; rw [h, map_one]
      · right; exact ⟨_, singleton (w.head * b) h, (prod_singleton _ _).symm⟩
    · rw [hprod, mul_assoc, ← map_mul]
      by_cases h : w.last * b = 1
      · right; exact ⟨k', w'', by rw [h, map_one, mul_one]⟩
      · right
        exact ⟨_, append w'' (Ne.symm hjk') (singleton (w.last * b) h),
          by rw [append_prod, prod_singleton]⟩
  · right
    exact ⟨k, append w hjk (singleton b hb), by rw [append_prod, prod_singleton]⟩

/-- A reduced word whose product commutes with a nontrivial letter of `G k` starts in `G k`. -/
theorem fst_eq_of_commute {i j k : ι} (w : NeWord G i j) (a : G k) (ha : a ≠ 1)
    (hc : of a * w.prod = w.prod * of a) : i = k := by
  classical
  by_contra hik
  have hne : k ≠ i := Ne.symm hik
  have hL : of a * w.prod = (append (singleton a ha) hne w).prod := by
    rw [append_prod, prod_singleton]
  rcases exists_prod_mul_of w a ha with h1 | ⟨l, w', hw'⟩
  · rw [hc, h1] at hL
    exact prod_ne_one _ hL.symm
  · rw [hc, hw'] at hL
    exact hik (fst_eq_of_prod_eq hL)

/-- A reduced word of more than one letter from `i` to `i` whose product commutes with a
nontrivial `a : G i` is not cancelled by `a` at its first letter. -/
theorem mul_head_ne_one_of_commute {i : ι} (w : NeWord G i i) (hlen : w.length ≠ 1) (a : G i)
    (ha : a ≠ 1) (hc : of a * w.prod = w.prod * of a) : a * w.head ≠ 1 := by
  classical
  intro h
  rcases exists_head_decomp w with h1 | ⟨k, hik, w', hprod, -⟩
  · exact hlen h1
  · have hL : of a * w.prod = w'.prod := by
      rw [hprod, ← mul_assoc, ← map_mul, h, map_one, one_mul]
    rcases exists_prod_mul_of w a ha with h1 | ⟨l, w'', hw''⟩
    · rw [hc, h1] at hL
      exact prod_ne_one _ hL.symm
    · rw [hc, hw''] at hL
      exact hik (fst_eq_of_prod_eq hL)

end NeWord

/-- An element of a free product commuting with a nontrivial element of a factor lies in that
factor. -/
theorem exists_eq_of_of_commute {i : ι} (a : G i) (ha : a ≠ 1) (g : CoprodI G)
    (hc : of a * g = g * of a) : ∃ x : G i, g = of x := by
  classical
  by_cases h1 : g = 1
  · exact ⟨1, by rw [h1, map_one]⟩
  have hW : Word.equiv g ≠ Word.empty := by
    intro h
    apply h1
    have := congrArg Word.equiv.symm h
    rwa [Equiv.symm_apply_apply] at this
  obtain ⟨k, l, w, hw⟩ := NeWord.of_word (Word.equiv g) hW
  have hprod : w.prod = g := by
    show w.toWord.prod = g
    rw [hw]
    exact Word.equiv.symm_apply_apply g
  subst hprod
  have hc' : of a⁻¹ * w.inv.prod = w.inv.prod * of a⁻¹ := by
    rw [NeWord.inv_prod, map_inv, ← mul_inv_rev, ← mul_inv_rev, hc]
  have hk : k = i := NeWord.fst_eq_of_commute w a ha hc
  have hl : l = i := NeWord.fst_eq_of_commute w.inv a⁻¹ (inv_ne_one.mpr ha) hc'
  subst hk
  subst hl
  by_cases hlen : w.length = 1
  · exact ⟨w.head, (NeWord.prod_eq_of_head_of_length_eq_one w hlen)⟩
  · exfalso
    have h1 := NeWord.mul_head_ne_one_of_commute w hlen a ha hc
    have h2 : a⁻¹ * w.inv.head ≠ 1 :=
      NeWord.mul_head_ne_one_of_commute w.inv (by rwa [NeWord.length_inv]) a⁻¹
        (inv_ne_one.mpr ha) hc'
    have hE : (NeWord.mulHead w a h1).prod = (NeWord.mulHead w.inv a⁻¹ h2).inv.prod := by
      rw [NeWord.mulHead_prod, NeWord.inv_prod, NeWord.mulHead_prod, NeWord.inv_prod, map_inv,
        mul_inv_rev, inv_inv, inv_inv, hc]
    have hh := NeWord.head_eq_of_prod_eq hE
    rw [NeWord.mulHead_head, NeWord.inv_head, NeWord.mulHead_last _ (by rwa [NeWord.length_inv]),
      NeWord.inv_last, inv_inv] at hh
    exact ha (mul_right_cancel (hh.trans (one_mul _).symm))

/-- The centralizer of a nontrivial factor element `of a` is the image of the centralizer of
`a` in its factor. -/
theorem centralizer_of {i : ι} (a : G i) (ha : a ≠ 1) :
    Subgroup.centralizer ({of a} : Set (CoprodI G)) =
      (Subgroup.centralizer ({a} : Set (G i))).map of := by
  ext g
  constructor
  · intro hg
    have hc : of a * g = g * of a :=
      Subgroup.mem_centralizer_iff.mp hg _ (Set.mem_singleton _)
    obtain ⟨x, rfl⟩ := exists_eq_of_of_commute a ha g hc
    refine Subgroup.mem_map.mpr ⟨x, ?_, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact of_injective i (by rw [map_mul, map_mul, hc])
  · intro hg
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rw [← map_mul, hx a (Set.mem_singleton _), map_mul]

end Monoid.CoprodI

namespace Monoid.Coprod

universe u v

variable (A : Type u) (B : Type v) [Group A] [Group B]

/-- The two factors of a binary free product, indexed by `Bool` (lifted to a common universe). -/
abbrev Factor : Bool → Type (max u v) := fun b => bif b then ULift.{u} B else ULift.{v} A

instance : ∀ b, Group (Factor A B b)
  | false => inferInstanceAs (Group (ULift.{v} A))
  | true => inferInstanceAs (Group (ULift.{u} B))

/-- `A ∗ B` as the free product of the family `Factor A B`. -/
def toCoprodI : A ∗ B →* CoprodI (Factor A B) :=
  Monoid.Coprod.lift
    ((CoprodI.of (M := Factor A B) (i := false)).comp (MulEquiv.ulift (α := A)).symm.toMonoidHom)
    ((CoprodI.of (M := Factor A B) (i := true)).comp (MulEquiv.ulift (α := B)).symm.toMonoidHom)

/-- The inverse of `toCoprodI`. -/
def ofCoprodI : CoprodI (Factor A B) →* A ∗ B :=
  CoprodI.lift (fun b => match b with
    | false => (inl : A →* A ∗ B).comp (MulEquiv.ulift (α := A)).toMonoidHom
    | true => (inr : B →* A ∗ B).comp (MulEquiv.ulift (α := B)).toMonoidHom)

variable {A B}

theorem toCoprodI_inl (x : A) :
    toCoprodI A B (inl x) = CoprodI.of (M := Factor A B) (i := false) (ULift.up x) := by
  rw [toCoprodI, lift_apply_inl]
  rfl

theorem toCoprodI_inr (x : B) :
    toCoprodI A B (inr x) = CoprodI.of (M := Factor A B) (i := true) (ULift.up x) := by
  rw [toCoprodI, lift_apply_inr]
  rfl

theorem ofCoprodI_of_false (x : Factor A B false) :
    ofCoprodI A B (CoprodI.of (M := Factor A B) (i := false) x) = inl x.down := by
  rw [ofCoprodI, CoprodI.lift_of (M := Factor A B) _ (i := false)]
  rfl

theorem ofCoprodI_of_true (x : Factor A B true) :
    ofCoprodI A B (CoprodI.of (M := Factor A B) (i := true) x) = inr x.down := by
  rw [ofCoprodI, CoprodI.lift_of (M := Factor A B) _ (i := true)]
  rfl

theorem ofCoprodI_comp_toCoprodI : (ofCoprodI A B).comp (toCoprodI A B) = MonoidHom.id (A ∗ B) := by
  apply hom_ext
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [toCoprodI_inl, ofCoprodI_of_false]
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [toCoprodI_inr, ofCoprodI_of_true]

theorem toCoprodI_comp_ofCoprodI :
    (toCoprodI A B).comp (ofCoprodI A B) = MonoidHom.id (CoprodI (Factor A B)) := by
  apply CoprodI.ext_hom
  intro b
  cases b
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [ofCoprodI_of_false, toCoprodI_inl]
    rfl
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    rw [ofCoprodI_of_true, toCoprodI_inr]
    rfl

variable (A B) in
/-- `A ∗ B ≃* CoprodI (Factor A B)`. -/
def equivCoprodI : A ∗ B ≃* CoprodI (Factor A B) :=
  MonoidHom.toMulEquiv (toCoprodI A B) (ofCoprodI A B) ofCoprodI_comp_toCoprodI
    toCoprodI_comp_ofCoprodI

theorem equivCoprodI_apply (g : A ∗ B) : equivCoprodI A B g = toCoprodI A B g := rfl

theorem equivCoprodI_symm_apply (g : CoprodI (Factor A B)) :
    (equivCoprodI A B).symm g = ofCoprodI A B g :=
  rfl

/-- The centralizer of `inl a`, `a ≠ 1`, in `A ∗ B` is the image of the centralizer of `a`. -/
theorem centralizer_inl (a : A) (ha : a ≠ 1) :
    Subgroup.centralizer ({inl a} : Set (A ∗ B)) = (Subgroup.centralizer ({a} : Set A)).map inl := by
  ext g
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_map]
  constructor
  · intro hg
    have hc : inl a * g = g * inl a := hg _ (Set.mem_singleton _)
    have hc' : CoprodI.of (M := Factor A B) (i := false) (ULift.up a) * toCoprodI A B g =
        toCoprodI A B g * CoprodI.of (M := Factor A B) (i := false) (ULift.up a) := by
      rw [← toCoprodI_inl, ← map_mul, hc, map_mul]
    have ha' : (ULift.up a : Factor A B false) ≠ 1 := fun h => ha (congrArg ULift.down h)
    obtain ⟨x, hx⟩ := CoprodI.exists_eq_of_of_commute (G := Factor A B) (i := false)
      (ULift.up a) ha' _ hc'
    have hgx : g = inl x.down := by
      have := congrArg (ofCoprodI A B) hx
      rw [ofCoprodI_of_false] at this
      rw [← this]
      exact (congrArg (fun f : A ∗ B →* A ∗ B => f g) ofCoprodI_comp_toCoprodI).symm
    refine ⟨x.down, ?_, hgx.symm⟩
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rw [hgx, ← map_mul, ← map_mul] at hc
    exact inl_injective hc
  · rintro ⟨x, hx, rfl⟩
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    rw [← map_mul, Subgroup.mem_centralizer_iff.mp hx a (Set.mem_singleton _), map_mul]

end Monoid.Coprod
