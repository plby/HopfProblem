/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.GroupTheory.CoprodI
import Lib.GroupTheory.FreeProduct.Torsion

/-!
# Generating conjugates of free-product factors

The factors `A` and `tBt⁻¹` generate `A * B` exactly when `t` is a product of one
letter from each factor. After removing those outer letters, a nonempty conjugating
word starts in `B` and ends in `A`. Substitution into reduced words preserves all
seams, so its image misses every nonidentity one-letter word in `B`.

For abelian factors this criterion makes every surjective factorwise-conjugating
endomorphism inner.
-/

noncomputable section
open Set Function
set_option autoImplicit false
universe u v
namespace Monoid.Coprod

private def Factor (A : Type u) (B : Type v) : Bool → Type (max u v)
  | false => ULift.{v} A
  | true => ULift.{u} B
private instance {A : Type u} {B : Type v} [Group A] [Group B] (i : Bool) : Group (Factor A B i) := by
  cases i <;> dsimp [Factor] <;> infer_instance

private def toIndexed {A : Type u} {B : Type v} [Group A] [Group B] :
    Monoid.Coprod A B →* Monoid.CoprodI (Factor A B) :=
  Monoid.Coprod.lift
    ((Monoid.CoprodI.of (i := false)).comp (MulEquiv.ulift.symm.toMonoidHom))
    ((Monoid.CoprodI.of (i := true)).comp (MulEquiv.ulift.symm.toMonoidHom))

private def fromIndexed {A : Type u} {B : Type v} [Group A] [Group B] :
    Monoid.CoprodI (Factor A B) →* Monoid.Coprod A B :=
  Monoid.CoprodI.lift fun i => match i with
    | false => Monoid.Coprod.inl.comp MulEquiv.ulift.toMonoidHom
    | true => Monoid.Coprod.inr.comp MulEquiv.ulift.toMonoidHom

private theorem from_to {A : Type u} {B : Type v} [Group A] [Group B] :
    (fromIndexed (A := A) (B := B)).comp toIndexed = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext <;> ext x <;>
    simp [fromIndexed, toIndexed, MulEquiv.ulift] <;> rfl

private theorem to_from {A : Type u} {B : Type v} [Group A] [Group B] :
    (toIndexed (A := A) (B := B)).comp fromIndexed = MonoidHom.id _ := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i <;> ext x <;> simp [fromIndexed, toIndexed, MulEquiv.ulift] <;> rfl

open Monoid.CoprodI

private def twist {G : Bool → Type*} [∀ i, Group (G i)] (r : CoprodI G) :
    CoprodI G →* CoprodI G :=
  CoprodI.lift fun i => match i with
    | false => CoprodI.of
    | true => (MulAut.conj r).toMonoidHom.comp CoprodI.of

private theorem twist_left {G : Bool → Type*} [∀ i, Group (G i)] (r : CoprodI G) (a : G false) :
    twist r (CoprodI.of a) = CoprodI.of a := by simp [twist]

private theorem twist_right {G : Bool → Type*} [∀ i, Group (G i)] (r : CoprodI G) (b : G true) :
    twist r (CoprodI.of b) = r * CoprodI.of b * r⁻¹ := by simp [twist, MulAut.conj_apply]

private theorem word_length_pos {G : Bool → Type*} [∀ i, Group (G i)]
    {i j : Bool} (w : NeWord G i j) : 0 < w.length :=
  List.length_pos_iff.mpr w.toList_ne_nil

private theorem expanded_word {G : Bool → Type*} [∀ i, Group (G i)]
    (r : NeWord G true false) {i j : Bool} (w : NeWord G i j) :
    ∃ W : NeWord G i j, W.prod = twist r.prod w.prod ∧ (W.length = 1 → i = false) := by
  induction w with
  | @singleton i x hx =>
    cases i with
    | false => exact ⟨.singleton x hx, by simp [NeWord.prod_singleton, twist_left], fun _ => rfl⟩
    | true =>
      refine ⟨.append (.append r (by decide) (.singleton x hx)) (by decide) r.inv, ?_, ?_⟩
      · simp only [NeWord.append_prod, NeWord.prod_singleton, NeWord.inv_prod, twist_right]
      · simp only [NeWord.length, NeWord.toList, List.length_append, List.length_singleton]
        have hr := word_length_pos r
        change 0 < r.toList.length at hr
        omega
  | @append i j k l w₁ h w₂ ih₁ ih₂ =>
    obtain ⟨W₁, hW₁, -⟩ := ih₁
    obtain ⟨W₂, hW₂, -⟩ := ih₂
    refine ⟨.append W₁ h W₂, ?_, ?_⟩
    · simp only [NeWord.append_prod, hW₁, hW₂, map_mul]
    · have h₁ := word_length_pos W₁
      have h₂ := word_length_pos W₂
      simp only [NeWord.length, NeWord.toList, List.length_append] at *
      omega

private theorem twist_not_surjective {G : Bool → Type*} [∀ i, Group (G i)]
    [Nontrivial (G true)] (r : NeWord G true false) : ¬ Surjective (twist r.prod) := by
  classical
  obtain ⟨b, hb⟩ := exists_ne (1 : G true)
  intro hs
  obtain ⟨x, hx⟩ := hs (CoprodI.of b)
  by_cases hx1 : x = 1
  · rw [hx1, map_one] at hx
    exact hb (CoprodI.of_injective true (hx.symm.trans (map_one _).symm))
  have hw : Word.equiv x ≠ Word.empty := by
    intro he
    apply hx1
    have he' := congrArg Word.equiv.symm he
    rw [Equiv.symm_apply_apply] at he'
    exact he'
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv x) hw
  have hp : w.prod = x := by
    change w.toWord.prod = x
    rw [hw]
    exact Word.equiv.symm_apply_apply x
  obtain ⟨W, hW, hlen⟩ := expanded_word r w
  have heq : W.toWord = (NeWord.singleton b hb).toWord := by
    apply Word.equiv.symm.injective
    change W.prod = CoprodI.of b
    rw [hW, hp, hx]
  have hl : W.toList = [⟨true, b⟩] := congrArg Word.toList heq
  have hi : i = true := by
    have hh := W.toList_head?
    rw [hl] at hh
    exact (congrArg Sigma.fst (Option.some.inj hh)).symm
  have hi' := hlen (by simp [NeWord.length, hl])
  simp_all

private theorem strip_last {G : Bool → Type*} [∀ i, Group (G i)]
    {j : Bool} (w : NeWord G true j) :
    (∃ b : G true, w.prod = CoprodI.of b) ∨
    ∃ (r : NeWord G true false) (b : G true), w.prod = r.prod * CoprodI.of b := by
  cases j with
  | false => exact Or.inr ⟨w, 1, by simp⟩
  | true =>
    rcases w.exists_last_decomp with h | ⟨k, hk, w', hp, -⟩
    · exact Or.inl ⟨w.head, w.prod_eq_of_head_of_length_eq_one h⟩
    · cases k with
      | false => exact Or.inr ⟨w', w.last, hp⟩
      | true => exact (hk rfl).elim

private theorem strip_ends {G : Bool → Type*} [∀ i, Group (G i)] (t : CoprodI G) :
    (∃ (a : G false) (b : G true), t = CoprodI.of a * CoprodI.of b) ∨
    ∃ (a : G false) (r : NeWord G true false) (b : G true),
      t = CoprodI.of a * r.prod * CoprodI.of b := by
  classical
  by_cases ht : t = 1
  · exact Or.inl ⟨1, 1, by simp [ht]⟩
  have hw : Word.equiv t ≠ Word.empty := by
    intro he
    apply ht
    have he' := congrArg Word.equiv.symm he
    rw [Equiv.symm_apply_apply] at he'
    exact he'
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word (Word.equiv t) hw
  have hp : w.prod = t := by
    change w.toWord.prod = t
    rw [hw]
    exact Word.equiv.symm_apply_apply t
  rw [← hp]
  cases i with
  | true =>
    rcases strip_last w with ⟨b, hb⟩ | ⟨r, b, hb⟩
    · exact Or.inl ⟨1, b, by simpa using hb⟩
    · exact Or.inr ⟨1, r, b, by simpa using hb⟩
  | false =>
    rcases w.exists_head_decomp with h | ⟨k, hk, w', hp', -⟩
    · exact Or.inl ⟨w.head, 1, by simpa using w.prod_eq_of_head_of_length_eq_one h⟩
    · cases k with
      | false => exact (hk rfl).elim
      | true =>
        rcases strip_last w' with ⟨b, hb⟩ | ⟨r, b, hb⟩
        · exact Or.inl ⟨w.head, b, by rw [hp', hb]⟩
        · exact Or.inr ⟨w.head, r, b, by rw [hp', hb, mul_assoc]⟩

private theorem indexed_generation {G : Bool → Type*} [∀ i, Group (G i)]
    [Nontrivial (G true)] (t : CoprodI G)
    (ht : Subgroup.closure (Set.range (CoprodI.of : G false →* CoprodI G) ∪
      Set.range (fun b : G true => t * CoprodI.of b * t⁻¹)) = ⊤) :
    ∃ (a : G false) (b : G true), t = CoprodI.of a * CoprodI.of b := by
  rcases strip_ends t with h | ⟨a, r, b, ht'⟩
  · exact h
  exfalso
  apply twist_not_surjective r
  let c := MulAut.conj ((CoprodI.of a)⁻¹)
  have hm : ∀ x, c x ∈ (twist r.prod).range := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range (CoprodI.of : G false →* CoprodI G) ∪
        Set.range (fun b : G true => t * CoprodI.of b * t⁻¹)) := by rw [ht]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · refine ⟨CoprodI.of (a⁻¹ * a' * a), ?_⟩
        simp [twist_left, c, map_mul, map_inv]
      · refine ⟨CoprodI.of (b * b' * b⁻¹), ?_⟩
        change r.prod * CoprodI.of (b * b' * b⁻¹) * r.prod⁻¹ =
          (CoprodI.of a)⁻¹ * (t * CoprodI.of b' * t⁻¹) * ((CoprodI.of a)⁻¹)⁻¹
        rw [ht']
        simp only [map_mul, map_inv]
        group
    | one => simp
    | mul x y _ _ hx hy => simpa only [map_mul] using (twist r.prod).range.mul_mem hx hy
    | inv x _ hx => simpa only [map_inv] using (twist r.prod).range.inv_mem hx
  intro y
  obtain ⟨x, hx⟩ := c.surjective y
  rw [← hx]
  exact hm x

/-- Conjugating the right factor preserves generation precisely for conjugators in the product
of the two factors. -/
theorem conjugate_factors_generate_iff
    {A : Type u} {B : Type v} [Group A] [Group B] [Nontrivial A] [Nontrivial B]
    (t : Monoid.Coprod A B) :
    Subgroup.closure
      (Set.range (Monoid.Coprod.inl : A →* Monoid.Coprod A B) ∪
       Set.range (fun b : B => t * Monoid.Coprod.inr b * t⁻¹)) = ⊤ ↔
      ∃ a : A, ∃ b : B, t = Monoid.Coprod.inl a * Monoid.Coprod.inr b := by
  constructor
  · intro ht
    let T := toIndexed t
    let K := Subgroup.closure (Set.range (CoprodI.of : Factor A B false →* _) ∪
      Set.range (fun b : Factor A B true => T * CoprodI.of b * T⁻¹))
    have hm : ∀ x : Coprod A B, toIndexed x ∈ K := by
      intro x
      have hx : x ∈ Subgroup.closure
          (Set.range (inl : A →* Coprod A B) ∪ Set.range (fun b : B => t * inr b * t⁻¹)) := by
        rw [ht]; trivial
      induction hx using Subgroup.closure_induction with
      | mem x hx =>
        apply Subgroup.subset_closure
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨ULift.up a, rfl⟩
        · exact Or.inr ⟨ULift.up b, by simp [T, toIndexed]; rfl⟩
      | one => simp
      | mul x y _ _ hx hy => simpa only [map_mul] using K.mul_mem hx hy
      | inv x _ hx => simpa only [map_inv] using K.inv_mem hx
    have hK : K = ⊤ := by
      apply top_unique
      intro x _
      have h := hm (fromIndexed x)
      have he := DFunLike.congr_fun (to_from (A := A) (B := B)) x
      change toIndexed (fromIndexed x) = x at he
      rwa [he] at h
    let : Nontrivial (Factor A B true) := inferInstanceAs (Nontrivial (ULift B))
    obtain ⟨a, b, hab⟩ := indexed_generation T hK
    refine ⟨a.down, b.down, ?_⟩
    have h := congrArg fromIndexed hab
    have he := DFunLike.congr_fun (from_to (A := A) (B := B)) t
    change fromIndexed (toIndexed t) = t at he
    change fromIndexed (toIndexed t) = _ at h
    rw [he] at h
    exact h
  · rintro ⟨a, b, rfl⟩
    let K := Subgroup.closure (Set.range (inl : A →* Coprod A B) ∪
      Set.range (fun y : B => (inl a * inr b) * inr y * (inl a * inr b)⁻¹))
    have hA (x : A) : inl x ∈ K := Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
    have hB (y : B) : inr y ∈ K := by
      have hc : (inl a * inr b) * inr (b⁻¹ * y * b) * (inl a * inr b)⁻¹ ∈ K :=
        Subgroup.subset_closure (Or.inr ⟨b⁻¹ * y * b, rfl⟩)
      have h := K.mul_mem (K.mul_mem (K.inv_mem (hA a)) hc) (hA a)
      convert h using 1
      simp only [map_mul, map_inv]
      group
    apply top_unique
    intro x hx
    clear hx
    change x ∈ K
    induction x using Coprod.induction_on with
    | inl a => exact hA a
    | inr b => exact hB b
    | mul x y hx hy => exact K.mul_mem hx hy

/-- A surjective endomorphism conjugating each abelian factor uniformly is inner. -/
theorem surjective_factorwise_conjugate_is_inner
    {A : Type u} {B : Type v} [CommGroup A] [CommGroup B] [Nontrivial A] [Nontrivial B]
    (f : Monoid.Coprod A B →* Monoid.Coprod A B) (hf : Function.Surjective f)
    (g h : Monoid.Coprod A B)
    (hA : ∀ a : A, f (Monoid.Coprod.inl a) = g * Monoid.Coprod.inl a * g⁻¹)
    (hB : ∀ b : B, f (Monoid.Coprod.inr b) = h * Monoid.Coprod.inr b * h⁻¹) :
    ∃ w : Monoid.Coprod A B, ∀ x, f x = w * x * w⁻¹ := by
  let t := g⁻¹ * h
  let f' := (MulAut.conj (g⁻¹)).toMonoidHom.comp f
  have hA' (a : A) : f' (inl a) = inl a := by
    change g⁻¹ * f (inl a) * (g⁻¹)⁻¹ = _
    rw [hA]
    group
  have hB' (b : B) : f' (inr b) = t * inr b * t⁻¹ := by
    change g⁻¹ * f (inr b) * (g⁻¹)⁻¹ = _
    rw [hB]
    dsimp [t]
    group
  have ht : Subgroup.closure (Set.range (inl : A →* Coprod A B) ∪
      Set.range (fun b : B => t * inr b * t⁻¹)) = ⊤ := by
    let K := Subgroup.closure (Set.range (inl : A →* Coprod A B) ∪
      Set.range (fun b : B => t * inr b * t⁻¹))
    have hm (x : Coprod A B) : f' x ∈ K := by
      induction x using Coprod.induction_on with
      | inl a => rw [hA']; exact Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
      | inr b => rw [hB']; exact Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)
      | mul x y hx hy => rw [map_mul]; exact K.mul_mem hx hy
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := (MulAut.conj (g⁻¹)).surjective.comp hf y
    exact hm x
  obtain ⟨a, b, hab⟩ := (conjugate_factors_generate_iff t).mp ht
  have he : f' = (MulAut.conj (inl a)).toMonoidHom := by
    apply Coprod.hom_ext
    · ext x
      change f' (inl x) = inl a * inl x * (inl a)⁻¹
      rw [hA', ← map_inv, ← map_mul, ← map_mul]
      congr 1
      simp
    · ext y
      change f' (inr y) = inl a * inr y * (inl a)⁻¹
      rw [hB', hab]
      have hb : inr b * inr y * (inr b)⁻¹ = (inr y : Coprod A B) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        simp
      calc
        (inl a * inr b) * inr y * (inl a * inr b)⁻¹ =
          inl a * (inr b * inr y * (inr b)⁻¹) * (inl a)⁻¹ := by group
        _ = _ := by rw [hb]
  refine ⟨g * inl a, fun x => ?_⟩
  have hx := DFunLike.congr_fun he x
  change g⁻¹ * f x * (g⁻¹)⁻¹ = inl a * x * (inl a)⁻¹ at hx
  calc
    f x = g * (g⁻¹ * f x * (g⁻¹)⁻¹) * g⁻¹ := by group
    _ = _ := by rw [hx]; group

end Monoid.Coprod
end
