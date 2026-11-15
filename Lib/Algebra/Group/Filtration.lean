/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Collapse of short additive-subgroup filtrations

Nested additive subgroups coincide when their quotient is trivial. In particular, a two-step
filtration with both successive quotients trivial has bottom term equal to the ambient group.
-/

@[expose] public section

namespace AddSubgroup

/-- If `H ≤ K` and the quotient `K / H` is trivial, then `H = K`. -/
theorem eq_of_le_of_quotient_subsingleton {A : Type*} [AddCommGroup A]
    {H K : AddSubgroup A} (hHK : H ≤ K)
    (hquot : Subsingleton (K ⧸ H.addSubgroupOf K)) : H = K := by
  apply le_antisymm hHK
  exact AddSubgroup.addSubgroupOf_eq_top.mp
    (QuotientAddGroup.addSubgroup_eq_top_of_subsingleton _ hquot)

/-- A two-step filtration with trivial successive quotients has bottom term equal to the ambient
group. -/
theorem eq_top_of_le_of_quotient_subsingleton {A : Type*} [AddCommGroup A]
    (F₀ F₁ : AddSubgroup A) (h₀₁ : F₀ ≤ F₁)
    (h₁₀ : Subsingleton (F₁ ⧸ F₀.addSubgroupOf F₁))
    (hA₁ : Subsingleton (A ⧸ F₁)) : F₀ = ⊤ := by
  exact (eq_of_le_of_quotient_subsingleton h₀₁ h₁₀).trans
    (QuotientAddGroup.addSubgroup_eq_top_of_subsingleton F₁ hA₁)

end AddSubgroup

/-! ## Filtrations with a single nonzero graded piece -/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace AddSubgroup

/-- In a finite descending filtration `⊤ = F 0 ≥ F 1 ≥ ⋯ ≥ F (N + 1) = ⊥` whose graded pieces
`F i / F (i + 1)` vanish for every `i ≤ N` other than `a`, the zero pieces below `a` give
`F a = ⊤` and those above `a` give `F (a + 1) = ⊥`. -/
theorem single_graded_piece_extremes {H : Type u} [AddCommGroup H] (F : ℕ → AddSubgroup H)
    (hF : Antitone F) (N a : ℕ) (ha : a ≤ N) (hzero : F 0 = ⊤)
    (hend : F (N + 1) = ⊥)
    (hgraded : ∀ i, i ≤ N → i ≠ a → Subsingleton (F i ⧸ (F (i + 1)).addSubgroupOf (F i))) : F a = ⊤ ∧ F (a + 1) = ⊥ := by
  have hstep : ∀ i, i ≤ N → i ≠ a → F (i + 1) = F i := fun i hi hia =>
    eq_of_le_of_quotient_subsingleton (hF (Nat.le_succ i)) (hgraded i hi hia)
  have hlow : ∀ i, i ≤ a → F i = ⊤ := by
    intro i
    induction i with
    | zero => exact fun _ => hzero
    | succ i ih =>
      intro hi
      rw [hstep i (by omega) (by omega), ih (by omega)]
  have hhigh : ∀ k, k ≤ N - a → F (N + 1 - k) = ⊥ := by
    intro k
    induction k with
    | zero => exact fun _ => hend
    | succ k ih =>
      intro hk
      have h := hstep (N - k) (by omega) (by omega)
      rw [show N - k + 1 = N + 1 - k by omega] at h
      rw [show N + 1 - (k + 1) = N - k by omega, ← h, ih (by omega)]
  refine ⟨hlow a le_rfl, ?_⟩
  have h := hhigh (N - a) le_rfl
  rwa [show N + 1 - (N - a) = a + 1 by omega] at h

/-- For a finite descending filtration with a single possibly nonzero graded piece `a`, the
quotient map `H = F a → F a / F (a + 1)` is an additive equivalence. -/
def singleGradedPieceEquiv {H : Type u} [AddCommGroup H] (F : ℕ → AddSubgroup H)
    (hF : Antitone F) (N a : ℕ) (ha : a ≤ N) (hzero : F 0 = ⊤)
    (hend : F (N + 1) = ⊥)
    (hgraded : ∀ i, i ≤ N → i ≠ a → Subsingleton (F i ⧸ (F (i + 1)).addSubgroupOf (F i))) : H ≃+ (F a ⧸ (F (a + 1)).addSubgroupOf (F a)) :=
  have hext := single_graded_piece_extremes F hF N a ha hzero hend hgraded
  AddEquiv.ofBijective
    ((QuotientAddGroup.mk' ((F (a + 1)).addSubgroupOf (F a))).comp
      ((AddMonoidHom.id H).codRestrict (F a) fun x => hext.1 ▸ AddSubgroup.mem_top x))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
        rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf] at hx
        have hx' : x ∈ F (a + 1) := hx
        rw [hext.2] at hx'
        exact (AddSubgroup.mem_bot).1 hx',
      fun q => QuotientAddGroup.induction_on q fun y => ⟨y.val, rfl⟩⟩

/-- The single-graded-piece equivalence sends an element of `F a` to its class. -/
theorem singleGradedPieceEquiv_apply {H : Type u} [AddCommGroup H] (F : ℕ → AddSubgroup H)
    (hF : Antitone F) (N a : ℕ) (ha : a ≤ N) (hzero : F 0 = ⊤)
    (hend : F (N + 1) = ⊥)
    (hgraded : ∀ i, i ≤ N → i ≠ a → Subsingleton (F i ⧸ (F (i + 1)).addSubgroupOf (F i)))
    (x : F a) : singleGradedPieceEquiv F hF N a ha hzero hend hgraded x.val =
      QuotientAddGroup.mk x :=
  rfl

/-- The inverse of the single-graded-piece equivalence sends the class of `x ∈ F a` to `x`. -/
theorem singleGradedPieceEquiv_symm_mk {H : Type u} [AddCommGroup H] (F : ℕ → AddSubgroup H)
    (hF : Antitone F) (N a : ℕ) (ha : a ≤ N) (hzero : F 0 = ⊤)
    (hend : F (N + 1) = ⊥)
    (hgraded : ∀ i, i ≤ N → i ≠ a → Subsingleton (F i ⧸ (F (i + 1)).addSubgroupOf (F i)))
    (x : F a) : (singleGradedPieceEquiv F hF N a ha hzero hend hgraded).symm
      (QuotientAddGroup.mk x) = x.val := by
  rw [AddEquiv.symm_apply_eq, singleGradedPieceEquiv_apply]

end AddSubgroup
