/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.SpectralObject.StableEndpoint
public import Lib.Algebra.Homology.SpectralObject.FirstQuadrantTotal
public import Lib.Algebra.Homology.SpectralObject.FinitePageStabilization
public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# First-quadrant spectral sequences supported in three columns

Let `X` be a first-quadrant spectral object in abelian groups indexed by the extended integers,
with its `E₂` spectral sequence and its finite total filtrations.

* `total_subsingleton_iff_stableE` : a total group vanishes exactly when all stable endpoints in
  its degree vanish (a finite filtration detects zero).

Suppose now that page two vanishes in all columns `a ≥ 3`.  Every differential `d_r` with
`r ≥ 3` then lands in a column `≥ 3`, so it is zero and page three is already the stable
endpoint.  Since no differential enters column zero and none leaves column two on page two:

* `threeColumnPageThreeIsoStable` : `E₃^{p,q} ≅ E_∞^{p,q}`;
* `pageThreeZeroIsoKernel` : `E₃^{0,q+1} ≅ ker (d₂ : E₂^{0,q+1} → E₂^{2,q})`;
* `pageThreeTwoIsoCokernel` : `E₃^{2,q} ≅ coker (d₂ : E₂^{0,q+1} → E₂^{2,q})`.

If moreover `E₂^{1,b} = 0` for `b ≤ 2`, then the total groups in degrees one to three vanish
exactly when the first two differentials `d₂^{0,1}`, `d₂^{0,2}` are isomorphisms and the third
`d₂^{0,3}` is injective (`lowerHalf_vanishing_iff`).  When the six groups `E₂^{0,b}` and
`E₂^{2,b-1}`, `b = 1, 2, 3`, are infinite cyclic, injectivity of the third map is equivalent to its
being nonzero (`lowerHalf_vanishing_iff_nonzero`).

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §5.2 (bounded filtrations,
  convergence and the degrees in which a first-quadrant spectral sequence stabilises).
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
universe u v w

namespace CategoryTheory.Abelian.SpectralObject

/-- A finite filtration detects zero: the total group of a first-quadrant spectral object in
degree `n` vanishes if and only if every stable endpoint in that degree vanishes. -/
theorem total_subsingleton_iff_stableE
    (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (n : ℕ) :
    Subsingleton ((X.H (n : ℤ)).obj (CategoryTheory.ComposableArrows.mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ↔
      ∀ q : ℕ, q ≤ n → IsZero (X.stableE (n : ℤ) q) := by
  refine ⟨fun h q _ => ?_, X.subsingleton_total_of_isZero_stableE n⟩
  have : Subsingleton (X.totalFiltration (n : ℤ) (((q : ℤ) + 1 : ℤ) : EInt)) :=
    ⟨fun a b => Subtype.ext (h.elim _ _)⟩
  have : Subsingleton (X.stableE (n : ℤ) q) :=
    (X.totalFiltrationToStableE_surjective (n : ℤ) q).subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- For a first-quadrant spectral sequence vanishing on page two in the columns `a ≥ 3`, page
three is already the stable endpoint: `E₃^{p,q} ≅ E_∞^{p,q}`.  Every group survives unchanged
from page `r ≥ 3` to page `r + 1`, since both differentials at it are zero. -/
def threeColumnPageThreeIsoStable (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (p q : ℕ) : (X.E₂SpectralSequenceNat.page 3).X (p, q) ≅ X.stableE (p + q : ℤ) q :=
  have hd : ∀ r : ℤ, ∀ _ : 3 ≤ r, ∀ i j : ℕ × ℕ, (X.E₂SpectralSequenceNat.page r).d i j = 0 := by
    have hz : ∀ r : ℤ, ∀ _ : 2 ≤ r, ∀ a b : ℕ, 3 ≤ a →
        IsZero ((X.E₂SpectralSequenceNat.page r).X (a, b)) := by
      intro r hr a b ha
      induction r, hr using Int.leInduction with
      | base => exact hcolumns a b ha
      | succ r hr ih =>
        exact IsZero.of_iso
          (((X.E₂SpectralSequenceNat.page r).sc (a, b)).isZero_homology_of_isZero_X₂ ih)
          (X.E₂SpectralSequenceNat.iso r (r + 1) (a, b)).symm
    intro r hr i j
    by_cases hij : (ComplexShape.spectralSequenceNat ⟨r, 1 - r⟩).Rel i j
    · rw [ComplexShape.spectralSequenceNat_rel_iff] at hij
      exact (hz r (by omega) j.1 j.2 (by omega)).eq_of_tgt _ _
    · exact (X.E₂SpectralSequenceNat.page r).shape i j hij
  let rec go : ∀ k : ℕ, (X.E₂SpectralSequenceNat.page 3).X (p, q) ≅
      (X.E₂SpectralSequenceNat.page (3 + (k : ℤ))).X (p, q)
    | 0 => X.E₂SpectralSequenceNat.pageXIsoOfEq (p, q) 3 (3 + ((0 : ℕ) : ℤ))
    | k + 1 => go k ≪≫
        ((ShortComplex.HomologyData.ofZeros
          ((X.E₂SpectralSequenceNat.page (3 + (k : ℤ))).sc (p, q))
          (hd _ (by omega) _ _) (hd _ (by omega) _ _)).left.homologyIso).symm ≪≫
        X.E₂SpectralSequenceNat.iso (3 + (k : ℤ)) (3 + (k : ℤ) + 1) (p, q) ≪≫
        X.E₂SpectralSequenceNat.pageXIsoOfEq (p, q) (3 + (k : ℤ) + 1) (3 + ((k + 1 : ℕ) : ℤ))
  go (max p q) ≪≫ X.firstQuadrantPageIsoStableE (3 + ((max p q : ℕ) : ℤ)) p q (by omega)

set_option linter.unusedVariables false in
/-- On page two no differential enters the column zero, so `E₃^{0,q+1}` is the kernel of
`d₂ : E₂^{0,q+1} → E₂^{2,q}`. -/
def pageThreeZeroIsoKernel (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (q : ℕ) : (X.E₂SpectralSequenceNat.page 3).X (0, q + 1) ≅
      kernel ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q)) :=
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, q + 1) (2, q) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hTo : (X.E₂SpectralSequenceNat.page 2).dTo (0, q + 1) = 0 := by
    apply (X.E₂SpectralSequenceNat.page 2).dTo_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  (X.E₂SpectralSequenceNat.iso 2 3 (0, q + 1)).symm ≪≫
    (ShortComplex.HomologyData.ofHasKernel ((X.E₂SpectralSequenceNat.page 2).sc (0, q + 1))
      hTo).left.homologyIso ≪≫
    kernelIsoOfEq ((X.E₂SpectralSequenceNat.page 2).dFrom_eq hrel) ≪≫
    kernelCompMono ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q))
      ((X.E₂SpectralSequenceNat.page 2).xNextIso hrel).inv

/-- On page two no differential leaves the column two (the target column four vanishes), so
`E₃^{2,q}` is the cokernel of `d₂ : E₂^{0,q+1} → E₂^{2,q}`. -/
def pageThreeTwoIsoCokernel (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (q : ℕ) : (X.E₂SpectralSequenceNat.page 3).X (2, q) ≅
      cokernel ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q)) :=
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, q + 1) (2, q) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hFrom : (X.E₂SpectralSequenceNat.page 2).dFrom (2, q) = 0 := by
    by_cases h : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (2, q)
      ((ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).next (2, q))
    · rw [(X.E₂SpectralSequenceNat.page 2).dFrom_eq h]
      rw [ComplexShape.spectralSequenceNat_rel_iff] at h
      rw [(hcolumns _ _ (by omega)).eq_of_tgt ((X.E₂SpectralSequenceNat.page 2).d _ _) 0,
        zero_comp]
    · exact (X.E₂SpectralSequenceNat.page 2).dFrom_eq_zero h
  (X.E₂SpectralSequenceNat.iso 2 3 (2, q)).symm ≪≫
    (ShortComplex.HomologyData.ofHasCokernel ((X.E₂SpectralSequenceNat.page 2).sc (2, q))
      hFrom).left.homologyIso ≪≫
    cokernelIsoOfEq ((X.E₂SpectralSequenceNat.page 2).dTo_eq hrel) ≪≫
    cokernelEpiComp ((X.E₂SpectralSequenceNat.page 2).xPrevIso hrel).hom
      ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q))

/-- Page three vanishes wherever page two does. -/
private theorem pageThree_isZero_of_pageTwo
    (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant] (pq : ℕ × ℕ)
    (h : IsZero ((X.E₂SpectralSequenceNat.page 2).X pq)) :
    IsZero ((X.E₂SpectralSequenceNat.page 3).X pq) :=
  IsZero.of_iso (((X.E₂SpectralSequenceNat.page 2).sc pq).isZero_homology_of_isZero_X₂ h)
    (X.E₂SpectralSequenceNat.iso 2 3 pq).symm

/-- Page three at `(0, q+1)` vanishes exactly when `d₂ : E₂^{0,q+1} → E₂^{2,q}` is a
monomorphism, since no differential enters the column zero. -/
private theorem pageThree_zero_isZero_iff_mono
    (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant] (q : ℕ) :
    IsZero ((X.E₂SpectralSequenceNat.page 3).X (0, q + 1)) ↔
      Mono ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, q + 1) (2, q) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hTo : (X.E₂SpectralSequenceNat.page 2).dTo (0, q + 1) = 0 := by
    apply (X.E₂SpectralSequenceNat.page 2).dTo_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  have e := X.E₂SpectralSequenceNat.iso 2 3 (0, q + 1)
  have hex : (X.E₂SpectralSequenceNat.page 2).ExactAt (0, q + 1) ↔
      Mono ((X.E₂SpectralSequenceNat.page 2).dFrom (0, q + 1)) :=
    ShortComplex.exact_iff_mono ((X.E₂SpectralSequenceNat.page 2).sc (0, q + 1)) hTo
  rw [← mono_comp_iff_of_mono _ ((X.E₂SpectralSequenceNat.page 2).xNextIso hrel).inv,
    ← (X.E₂SpectralSequenceNat.page 2).dFrom_eq hrel, ← hex,
    HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- Page three at `(2, q)` vanishes exactly when `d₂ : E₂^{0,q+1} → E₂^{2,q}` is an
epimorphism, since no differential leaves the column two. -/
private theorem pageThree_two_isZero_iff_epi
    (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (q : ℕ) :
    IsZero ((X.E₂SpectralSequenceNat.page 3).X (2, q)) ↔
      Epi ((X.E₂SpectralSequenceNat.page 2).d (0, q + 1) (2, q)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, q + 1) (2, q) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hFrom : (X.E₂SpectralSequenceNat.page 2).dFrom (2, q) = 0 := by
    by_cases h : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (2, q)
      ((ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).next (2, q))
    · rw [(X.E₂SpectralSequenceNat.page 2).dFrom_eq h]
      rw [ComplexShape.spectralSequenceNat_rel_iff] at h
      rw [(hcolumns _ _ (by omega)).eq_of_tgt ((X.E₂SpectralSequenceNat.page 2).d _ _) 0,
        zero_comp]
    · exact (X.E₂SpectralSequenceNat.page 2).dFrom_eq_zero h
  have e := X.E₂SpectralSequenceNat.iso 2 3 (2, q)
  have hex : (X.E₂SpectralSequenceNat.page 2).ExactAt (2, q) ↔
      Epi ((X.E₂SpectralSequenceNat.page 2).dTo (2, q)) :=
    ShortComplex.exact_iff_epi ((X.E₂SpectralSequenceNat.page 2).sc (2, q)) hFrom
  rw [← epi_comp_iff_of_epi ((X.E₂SpectralSequenceNat.page 2).xPrevIso hrel).hom,
    ← (X.E₂SpectralSequenceNat.page 2).dTo_eq hrel, ← hex,
    HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun h => h.of_iso e, fun h => h.of_iso e.symm⟩

/-- In the three-column situation a total group vanishes exactly when page three vanishes on its
antidiagonal. -/
private theorem total_subsingleton_iff_pageThree
    (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (n : ℕ) :
    Subsingleton ((X.H (n : ℤ)).obj (CategoryTheory.ComposableArrows.mk₁
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ↔
      ∀ p q : ℕ, p + q = n → IsZero ((X.E₂SpectralSequenceNat.page 3).X (p, q)) := by
  rw [X.total_subsingleton_iff_stableE n]
  constructor
  · intro h p q hpq
    subst hpq
    have hq := h q (by omega)
    rw [Nat.cast_add] at hq
    exact IsZero.of_iso hq (X.threeColumnPageThreeIsoStable hcolumns p q)
  · intro h q hq
    obtain ⟨p, rfl⟩ : ∃ p, n = p + q := ⟨n - q, by omega⟩
    rw [Nat.cast_add]
    exact IsZero.of_iso (h p q rfl) (X.threeColumnPageThreeIsoStable hcolumns p q).symm

/-- **Lower-half criterion.**  For a first-quadrant spectral sequence vanishing on page two in
the columns `a ≥ 3` and at `(1, b)`, `b ≤ 2`, the total groups in degrees one to three vanish if
and only if `d₂^{0,1}` and `d₂^{0,2}` are isomorphisms and `d₂^{0,3}` is a monomorphism. -/
theorem lowerHalf_vanishing_iff (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (hmiddle : ∀ b : ℕ, b ≤ 2 → IsZero ((X.E₂SpectralSequenceNat.page 2).X (1, b))) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3 → Subsingleton
      ((X.H (n : ℤ)).obj (CategoryTheory.ComposableArrows.mk₁
        (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) ↔
      (IsIso ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) ∧
       IsIso ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) ∧
       Mono ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2))) := by
  have hker := X.pageThree_zero_isZero_iff_mono
  have hcoker := X.pageThree_two_isZero_iff_epi hcolumns
  have hhigh : ∀ p q : ℕ, 3 ≤ p → IsZero ((X.E₂SpectralSequenceNat.page 3).X (p, q)) :=
    fun p q hp => X.pageThree_isZero_of_pageTwo _ (hcolumns p q hp)
  have hone : ∀ q : ℕ, q ≤ 2 → IsZero ((X.E₂SpectralSequenceNat.page 3).X (1, q)) :=
    fun q hq => X.pageThree_isZero_of_pageTwo _ (hmiddle q hq)
  simp only [X.total_subsingleton_iff_pageThree hcolumns]
  constructor
  · intro h
    have h₁ := h 1 le_rfl (by omega)
    have h₂ := h 2 (by omega) (by omega)
    have h₃ := h 3 (by omega) le_rfl
    have m₁ := (hker 0).mp (h₁ 0 1 rfl)
    have e₁ := (hcoker 0).mp (h₂ 2 0 rfl)
    have m₂ := (hker 1).mp (h₂ 0 2 rfl)
    have e₂ := (hcoker 1).mp (h₃ 2 1 rfl)
    have m₃ := (hker 2).mp (h₃ 0 3 rfl)
    exact ⟨isIso_of_mono_of_epi _, isIso_of_mono_of_epi _, m₃⟩
  · rintro ⟨i₁, i₂, m₃⟩ n hn₁ hn₃ p q hpq
    match p, q with
    | 0, 0 => omega
    | 0, q + 1 =>
      rw [hker q]
      obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      · infer_instance
      · infer_instance
      · exact m₃
    | 1, q => exact hone q (by omega)
    | 2, q =>
      rw [hcoker q]
      obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
      · infer_instance
      · infer_instance
    | p + 3, q => exact hhigh (p + 3) q (by omega)

/-- A homomorphism between infinite cyclic groups is injective if and only if it is nonzero. -/
private theorem injective_iff_ne_zero_of_addEquiv_int {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (g : A →+ B) :
    Function.Injective g ↔ g ≠ 0 := by
  let h : ℤ →+ ℤ := (eB.toAddMonoidHom.comp g).comp eA.symm.toAddMonoidHom
  have hh : ∀ n : ℤ, h n = n * h 1 := fun n => by
    simpa using map_zsmul h n 1
  have hg : g = (eB.symm.toAddMonoidHom.comp h).comp eA.toAddMonoidHom := by
    ext a
    simp [h]
  constructor
  · intro hinj h0
    have := hinj (show g (eA.symm 1) = g 0 by rw [h0]; simp)
    simp at this
  · intro hne a b hab
    have h1 : h 1 ≠ 0 := by
      intro h1
      apply hne
      rw [hg]
      ext a
      simp [hh (eA a), h1]
    have : h (eA a) = h (eA b) := by simp [h, hab]
    rw [hh (eA a), hh (eA b)] at this
    exact eA.injective (mul_right_cancel₀ h1 this)

/-- **Lower-half criterion, nonzero form.**  If moreover the groups `E₂^{0,b}` and `E₂^{2,b-1}`,
`b = 1, 2, 3`, are infinite cyclic, the total groups in degrees one to three vanish if and only if
`d₂^{0,1}` and `d₂^{0,2}` are bijective and `d₂^{0,3}` is nonzero. -/
theorem lowerHalf_vanishing_iff_nonzero (X : CategoryTheory.Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (hmiddle : ∀ b : ℕ, b ≤ 2 → IsZero ((X.E₂SpectralSequenceNat.page 2).X (1, b)))
    (source : ∀ i : Fin 3, (X.E₂SpectralSequenceNat.page 2).X (0, i.val + 1) ≃+ ℤ)
    (target : ∀ i : Fin 3, (X.E₂SpectralSequenceNat.page 2).X (2, i.val) ≃+ ℤ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 3 → Subsingleton
      ((X.H (n : ℤ)).obj (CategoryTheory.ComposableArrows.mk₁
        (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) ↔
      (Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) ∧
       Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) ∧
       (X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2) ≠ 0) := by
  rw [X.lowerHalf_vanishing_iff hcolumns hmiddle, ConcreteCategory.isIso_iff_bijective,
    ConcreteCategory.isIso_iff_bijective, AddCommGrpCat.mono_iff_injective,
    injective_iff_ne_zero_of_addEquiv_int (source 2) (target 2)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_))
  exact ⟨fun h => by ext x; simp [h], fun h => by ext x; exact congrArg (· x) h⟩

end CategoryTheory.Abelian.SpectralObject
