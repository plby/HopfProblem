/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.ShortComplex.AbCycleClass
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# A homology-isomorphism criterion from cycle lifts

For a map of cochain complexes of abelian groups, exact lifts of closed representatives give
surjectivity on positive-degree homology, while detection of actual boundaries gives injectivity.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02], §2.1 (cycles modulo boundaries).
* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §1.1; compare
  `ShortComplex.ab_exact_iff` in Mathlib.
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.HomologicalComplex

universe w


private theorem shortHomologyMap_surjective_of_cycle_lifts
    {S T : ShortComplex AddCommGrpCat.{w}} (f : S ⟶ T)
    (hlift : ∀ (z : T.X₂), T.g z = 0 →
      ∃ x : S.X₂, S.g x = 0 ∧ f.τ₂ x = z) :
    Function.Surjective (ShortComplex.homologyMap f) := by
  intro a
  obtain ⟨z, hz, rfl⟩ := ShortComplex.shortCycleClass_surjective T a
  obtain ⟨x, hx, rfl⟩ := hlift z hz
  exact ⟨ShortComplex.shortCycleClass S x hx, ShortComplex.shortHomologyMap_cycleClass f x hx hz⟩

private theorem shortHomologyMap_injective_of_boundary_detection
    {S T : ShortComplex AddCommGrpCat.{w}} (f : S ⟶ T)
    (hdetect : ∀ (x : S.X₂), S.g x = 0 →
      (∃ b : T.X₁, T.f b = f.τ₂ x) → ∃ a : S.X₁, S.f a = x) :
    Function.Injective (ShortComplex.homologyMap f) := by
  apply (injective_iff_map_eq_zero (ShortComplex.homologyMap f).hom).mpr
  intro a ha
  obtain ⟨x, hx, rfl⟩ := ShortComplex.shortCycleClass_surjective S a
  have hfx : T.g (f.τ₂ x) = 0 :=
    (ConcreteCategory.congr_hom f.comm₂₃ x).trans (by
      change f.τ₃ (S.g x) = 0
      rw [hx]
      exact f.τ₃.hom.map_zero)
  rw [ShortComplex.shortHomologyMap_cycleClass f x hx hfx] at ha
  exact (ShortComplex.shortCycleClass_eq_zero_iff S x hx).mpr
    (hdetect x hx ((ShortComplex.shortCycleClass_eq_zero_iff T (f.τ₂ x) hfx).mp ha))

private theorem sc_closed_iff (K : CochainComplex AddCommGrpCat.{w} ℕ)
    (n : ℕ) (x : K.X (n + 1)) :
    (K.sc (n + 1)).g x = 0 ↔ K.d (n + 1) (n + 2) x = 0 := by
  change K.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) x = 0 ↔ _
  rw [CochainComplex.next]
  rfl

private theorem sc_boundary_iff (K : CochainComplex AddCommGrpCat.{w} ℕ)
    (n : ℕ) (x : K.X (n + 1)) :
    (∃ a : (K.sc (n + 1)).X₁, (K.sc (n + 1)).f a = x) ↔
      ∃ a : K.X n, K.d n (n + 1) a = x := by
  change (∃ a : K.X ((ComplexShape.up ℕ).prev (n + 1)),
    K.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1) a = x) ↔ _
  rw [CochainComplex.prev_nat_succ]

/-- Exact lifts of closed cochains and detection of actual boundaries make a positive-degree
homology map an isomorphism. -/
theorem isIso_homologyMap_succ_of_cycle_lifts
    {K L : CochainComplex AddCommGrpCat.{w} ℕ} (f : K ⟶ L) (n : ℕ)
    (hlift : ∀ (z : L.X (n + 1)), L.d (n + 1) (n + 2) z = 0 →
      ∃ x : K.X (n + 1), K.d (n + 1) (n + 2) x = 0 ∧ f.f (n + 1) x = z)
    (hdetect : ∀ (x : K.X (n + 1)), K.d (n + 1) (n + 2) x = 0 →
      (∃ b : L.X n, L.d n (n + 1) b = f.f (n + 1) x) →
        ∃ a : K.X n, K.d n (n + 1) a = x) :
    IsIso (HomologicalComplex.homologyMap f (n + 1)) := by
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat
    (ComplexShape.up ℕ) (n + 1)).map f
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨shortHomologyMap_injective_of_boundary_detection φ (by
      intro x hx hb
      exact (sc_boundary_iff K n x).mpr
        (hdetect x ((sc_closed_iff K n x).mp hx)
          ((sc_boundary_iff L n (f.f (n + 1) x)).mp hb))),
    shortHomologyMap_surjective_of_cycle_lifts φ (by
      intro z hz
      obtain ⟨x, hx, hfx⟩ := hlift z ((sc_closed_iff L n z).mp hz)
      exact ⟨x, (sc_closed_iff K n x).mpr hx, hfx⟩)⟩

private theorem sc_closed_iff_zero (K : CochainComplex AddCommGrpCat.{w} ℕ) (x : K.X 0) :
    (K.sc 0).g x = 0 ↔ K.d 0 1 x = 0 := by
  change K.d 0 ((ComplexShape.up ℕ).next 0) x = 0 ↔ _
  rw [CochainComplex.next]
  rfl

private theorem sc_f_zero (K : CochainComplex AddCommGrpCat.{w} ℕ) : (K.sc 0).f = 0 := by
  change K.d ((ComplexShape.up ℕ).prev 0) 0 = 0
  rw [CochainComplex.prev_nat_zero]
  exact K.shape 0 0 (by simp)

/-- Exact lifts of closed degree-zero cochains and injectivity on degree-zero cocycles make the
degree-zero homology map an isomorphism. -/
theorem isIso_homologyMap_zero_of_cycle_lifts
    {K L : CochainComplex AddCommGrpCat.{w} ℕ} (f : K ⟶ L)
    (hlift : ∀ (z : L.X 0), L.d 0 1 z = 0 →
      ∃ x : K.X 0, K.d 0 1 x = 0 ∧ f.f 0 x = z)
    (hinj : ∀ (x : K.X 0), K.d 0 1 x = 0 → f.f 0 x = 0 → x = 0) :
    IsIso (HomologicalComplex.homologyMap f 0) := by
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℕ) 0).map f
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨shortHomologyMap_injective_of_boundary_detection φ (by
      intro x hx hb
      obtain ⟨b, hb⟩ := hb
      refine ⟨0, ?_⟩
      rw [map_zero]
      symm
      apply hinj x ((sc_closed_iff_zero K x).mp hx)
      change (L.sc 0).f b = f.f 0 x at hb
      rw [sc_f_zero L] at hb
      exact hb.symm.trans (by rfl)),
    shortHomologyMap_surjective_of_cycle_lifts φ (by
      intro z hz
      obtain ⟨x, hx, hfx⟩ := hlift z ((sc_closed_iff_zero L z).mp hz)
      exact ⟨x, (sc_closed_iff_zero K x).mpr hx, hfx⟩)⟩

/-- The difference of two cocycle classes is the class of the difference. -/
private theorem shortCycleClass_sub (S : ShortComplex AddCommGrpCat.{w}) (z z' : S.X₂)
    (hz : S.g z = 0) (hz' : S.g z' = 0) (hzz' : S.g (z - z') = 0) :
    ShortComplex.shortCycleClass S z hz - ShortComplex.shortCycleClass S z' hz' =
      ShortComplex.shortCycleClass S (z - z') hzz' := by
  unfold ShortComplex.shortCycleClass
  rw [← map_sub, ← map_sub]
  rfl

/-- Lifts of closed cochains up to a boundary and detection of actual boundaries make a homology map
of integer-indexed cochain complexes an isomorphism. -/
theorem isIso_homologyMap_of_cycle_lifts_up_to_boundary
    {K L : CochainComplex AddCommGrpCat.{w} ℤ} (f : K ⟶ L) (n : ℤ)
    (hlift : ∀ (z : L.X (n + 1)), L.d (n + 1) (n + 1 + 1) z = 0 →
      ∃ x : K.X (n + 1), K.d (n + 1) (n + 1 + 1) x = 0 ∧
        ∃ b : L.X n, f.f (n + 1) x + L.d n (n + 1) b = z)
    (hdetect : ∀ (x : K.X (n + 1)), K.d (n + 1) (n + 1 + 1) x = 0 →
      (∃ b : L.X n, L.d n (n + 1) b = f.f (n + 1) x) →
        ∃ a : K.X n, K.d n (n + 1) a = x) :
    IsIso (HomologicalComplex.homologyMap f (n + 1)) := by
  have closed : ∀ (M : CochainComplex AddCommGrpCat.{w} ℤ) (x : M.X (n + 1)),
      (M.sc (n + 1)).g x = 0 ↔ M.d (n + 1) (n + 1 + 1) x = 0 := fun M x => by
    change M.d (n + 1) ((ComplexShape.up ℤ).next (n + 1)) x = 0 ↔ _
    rw [CochainComplex.next]
  have boundary : ∀ (M : CochainComplex AddCommGrpCat.{w} ℤ) (x : M.X (n + 1)),
      (∃ a : (M.sc (n + 1)).X₁, (M.sc (n + 1)).f a = x) ↔
        ∃ a : M.X n, M.d n (n + 1) a = x := fun M x => by
    change (∃ a : M.X ((ComplexShape.up ℤ).prev (n + 1)),
      M.d ((ComplexShape.up ℤ).prev (n + 1)) (n + 1) a = x) ↔ _
    rw [CochainComplex.prev, add_sub_cancel_right]
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat
    (ComplexShape.up ℤ) (n + 1)).map f
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap φ).hom).mpr
    intro a ha
    obtain ⟨x, hx, rfl⟩ := ShortComplex.shortCycleClass_surjective _ a
    have hfx : (L.sc (n + 1)).g (φ.τ₂ x) = 0 :=
      (ConcreteCategory.congr_hom φ.comm₂₃ x).trans (by
        change φ.τ₃ ((K.sc (n + 1)).g x) = 0
        rw [hx]
        exact φ.τ₃.hom.map_zero)
    change ShortComplex.homologyMap φ _ = 0 at ha
    rw [ShortComplex.shortHomologyMap_cycleClass φ x hx hfx] at ha
    exact (ShortComplex.shortCycleClass_eq_zero_iff _ x hx).mpr ((boundary K x).mpr
      (hdetect x ((closed K x).mp hx) ((boundary L (f.f (n + 1) x)).mp
        ((ShortComplex.shortCycleClass_eq_zero_iff _ (φ.τ₂ x) hfx).mp ha))))
  · intro a
    obtain ⟨z, hz, rfl⟩ := ShortComplex.shortCycleClass_surjective _ a
    obtain ⟨x, hx, b, hb⟩ := hlift z ((closed L z).mp hz)
    have hx' := (closed K x).mpr hx
    have hfx : (L.sc (n + 1)).g (φ.τ₂ x) = 0 :=
      (ConcreteCategory.congr_hom φ.comm₂₃ x).trans (by
        change φ.τ₃ ((K.sc (n + 1)).g x) = 0
        rw [hx']
        exact φ.τ₃.hom.map_zero)
    refine ⟨ShortComplex.shortCycleClass _ x hx', ?_⟩
    change ShortComplex.homologyMap φ _ = _
    rw [ShortComplex.shortHomologyMap_cycleClass φ x hx' hfx]
    have hsub : (L.sc (n + 1)).g (φ.τ₂ x - z) = 0 := by
      rw [map_sub, hfx, hz, sub_zero]
    rw [← sub_eq_zero, shortCycleClass_sub _ _ _ hfx hz hsub,
      ShortComplex.shortCycleClass_eq_zero_iff]
    obtain ⟨c, hc⟩ := (boundary L (φ.τ₂ x - z)).mpr ⟨-b, by
      rw [map_neg, ← hb]
      change -(L.d n (n + 1) b) = f.f (n + 1) x - (f.f (n + 1) x + L.d n (n + 1) b)
      abel⟩
    exact ⟨c, hc⟩

end CategoryTheory.HomologicalComplex
