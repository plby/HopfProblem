/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Algebra.MarkedLatticeExtensions.Normalization
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Triangular representations of a free product of two cyclic groups

The `m`-th power of the triangular automorphism `(k, n) ↦ (R k + n η, n)` is
`(k, n) ↦ (R^m k + n N_m η, n)` with the norm `N_m = ∑_{j<m} R^j` (`triangular_pow`). Hence
generators of `ℤ/m₀ * ℤ/m₁` can be sent to triangular automorphisms exactly when `R_i^{m_i} = 1`
and `N_{m_i} η_i = 0` (`finite_presentation_criterion`), a condition invariant under gauge changes
and readable in coordinates. Reduced words compute cocycles and representations.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The norm `∑_{j<m} R^j` of an automorphism. -/
def norm (R : Aut K) (m : ℕ) : K →+ K :=
  (CyclicIntegralAlgebra.powerNorm R.toLinearMap m).toAddMonoidHom

theorem norm_apply (A : Aut K) (m : ℕ) (k : K) :
    norm A m k = ∑ j ∈ Finset.range m, (A ^ j) k := by
  simp only [norm, CyclicIntegralAlgebra.powerNorm, LinearMap.toAddMonoidHom_coe,
    LinearMap.sum_apply]
  have h (j : ℕ) : (A.toLinearMap ^ j) k = (A ^ j) k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  exact Finset.sum_congr rfl fun j _ => h j

theorem triangular_pow (R : Aut K) (eta : K) (m : ℕ) (x : K × ℤ) :
    (triangular R eta ^ m) x = ((R ^ m) x.1 + x.2 • norm R m eta,x.2) := by
  induction m generalizing x with
  | zero => simp [norm_apply]
  | succ m ih =>
    rw [pow_succ', LinearEquiv.mul_apply, ih, triangular_apply, norm_apply, norm_apply,
      Finset.sum_range_succ', pow_succ', LinearEquiv.mul_apply]
    simp only [map_add, map_zsmul, map_sum, pow_succ', LinearEquiv.mul_apply, pow_zero,
      LinearEquiv.coe_one, id_eq, smul_add]
    ext
    · simp only; abel
    · rfl

theorem triangular_pow_eq_one_iff (R : Aut K) (eta : K) (m : ℕ) :
    triangular R eta ^ m = 1 ↔ R ^ m = 1 ∧ norm R m eta = 0 := by
  constructor
  · intro h
    have h1 : ∀ k, (R ^ m) k = k := fun k => by
      have := congrArg Prod.fst (LinearEquiv.congr_fun h (k, 0))
      simpa [triangular_pow] using this
    refine ⟨LinearEquiv.ext h1, ?_⟩
    have := congrArg Prod.fst (LinearEquiv.congr_fun h (0, 1))
    simpa [triangular_pow] using this
  · rintro ⟨h1, h2⟩
    ext x
    · simp [triangular_pow, h1, h2]
    · simp [triangular_pow]

/-- The two cyclic factors `ℤ/m₀` and `ℤ/m₁`, written multiplicatively. -/
abbrev CyclicFactors (m : Fin 2 → ℕ) (i : Fin 2) := Multiplicative (ZMod (m i))

/-- The free product `ℤ/m₀ * ℤ/m₁`. -/
abbrev CyclicFreeProduct (m : Fin 2 → ℕ) := Monoid.CoprodI (CyclicFactors m)

/-- The generator `1` of the `i`-th cyclic factor. -/
def cyclicGenerator (m : Fin 2 → ℕ) (i : Fin 2) : CyclicFreeProduct m :=
  Monoid.CoprodI.of (Multiplicative.ofAdd (1 : ZMod (m i)))

/-- The homomorphism `ℤ/n → H` sending the generator to an element `h` with `h ^ n = 1`. -/
def cyclicLift {H : Type*} [Group H] (n : ℕ) (h : H) (hn : h ^ n = 1) :
    Multiplicative (ZMod n) →* H :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive H) (Additive.ofMul h),
    by simp [← ofMul_pow, hn]⟩)

theorem cyclicLift_generator {H : Type*} [Group H] (n : ℕ) (h : H) (hn : h ^ n = 1) :
    cyclicLift n h hn (Multiplicative.ofAdd 1) = h := by
  have : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := Int.cast_one.symm
  simp only [cyclicLift, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [this, ZMod.lift_coe]
  simp

theorem cyclic_hom_ext {H : Type*} [Group H] (n : ℕ)
    {f g : Multiplicative (ZMod n) →* H}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd 1 ^ z := by
    rw [← ofAdd_zsmul, zsmul_one, hz]; rfl
  rw [hx, map_zpow, map_zpow, h]

theorem cyclicGenerator_pow (m : Fin 2 → ℕ) (i : Fin 2) :
    cyclicGenerator m i ^ m i = 1 := by
  rw [cyclicGenerator, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero,
    map_one]

/-- An element of a cyclic factor is a power of the generator. -/
theorem of_eq_cyclicGenerator_pow (m : Fin 2 → ℕ) (i : Fin 2) [NeZero (m i)]
    (a : CyclicFactors m i) :
    Monoid.CoprodI.of a = cyclicGenerator m i ^ (Multiplicative.toAdd a).val := by
  rw [cyclicGenerator, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  rfl

/-- Induction over the free product of two cyclic groups along its generators. -/
theorem cyclicFreeProduct_induction {m : Fin 2 → ℕ} (hm : ∀ i, 2 ≤ m i)
    {P : CyclicFreeProduct m → Prop} (h1 : P 1) (hgen : ∀ i, P (cyclicGenerator m i))
    (hmul : ∀ x y, P x → P y → P (x * y)) (g : CyclicFreeProduct m) : P g := by
  induction g using Monoid.CoprodI.induction_on with
  | one => exact h1
  | of i a =>
    have : NeZero (m i) := ⟨by have := hm i; omega⟩
    rw [of_eq_cyclicGenerator_pow]
    induction (Multiplicative.toAdd a).val with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul _ _ ih (hgen i)
  | mul x y hx hy => exact hmul x y hx hy

theorem finite_presentation_criterion (m : Fin 2 → ℕ)
    (R : Fin 2 → Aut K) (eta : Fin 2 → K) :
    (∃! A : CyclicFreeProduct m →* Aut (K × ℤ),
      ∀ i, A (cyclicGenerator m i) = triangular (R i) (eta i)) ↔
      ∀ i, R i ^ m i = 1 ∧ norm (R i) (m i) (eta i) = 0 := by
  constructor
  · rintro ⟨A, hA, -⟩ i
    rw [← triangular_pow_eq_one_iff, ← hA i, ← map_pow, cyclicGenerator_pow, map_one]
  · intro h
    have hT : ∀ i, triangular (R i) (eta i) ^ m i = 1 := fun i =>
      (triangular_pow_eq_one_iff _ _ _).2 (h i)
    refine ⟨Monoid.CoprodI.lift fun i => cyclicLift (m i) _ (hT i), fun i => ?_, ?_⟩
    · rw [cyclicGenerator, Monoid.CoprodI.lift_of, cyclicLift_generator]
    · intro B hB
      apply Monoid.CoprodI.ext_hom
      intro i
      apply cyclic_hom_ext
      simp only [MonoidHom.coe_comp, Function.comp_apply, Monoid.CoprodI.lift_of,
        cyclicLift_generator]
      exact hB i

theorem norm_gauge (R : Aut K) (eta t : K) (m : ℕ) (hm : R ^ m = 1) :
    norm R m (eta + (R t - t)) = norm R m eta := by
  rw [map_add, add_eq_left, norm_apply]
  have : ∀ j, (R ^ j) (R t - t) = (R ^ (j + 1)) t - (R ^ j) t := fun j => by
    rw [map_sub, pow_succ, LinearEquiv.mul_apply]
  simp only [this]
  rw [Finset.sum_range_sub (fun j => (R ^ j) t), hm]
  simp

theorem finite_coordinate_criterion {d : ℕ} (b : Module.Basis (Fin d) ℤ K)
    (R : Aut K) (eta : K) (m : ℕ) :
    (R ^ m = 1 ∧ norm R m eta = 0) ↔
      ((∀ j, (R ^ m) (b j) = b j) ∧ ∀ j, b.repr (norm R m eta) j = 0) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => by rw [h1]; rfl, fun j => by rw [h2]; simp⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : ((R ^ m : Aut K) : K →ₗ[ℤ] K) = LinearMap.id := b.ext h1
      ext k
      exact LinearMap.congr_fun this k
    · apply b.repr.injective
      ext j
      simp [h2 j]

/-- Elements of the free product as reduced words. -/
def reducedWordEquiv (m : Fin 2 → ℕ) :
    CyclicFreeProduct m ≃ Monoid.CoprodI.Word (CyclicFactors m) := Monoid.CoprodI.Word.equiv

/-- The indexed free product of the two factors is the binary free product. -/
def binaryCyclicEquiv (m n : ℕ) : CyclicFreeProduct ![m,n] ≃*
    Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)) :=
  MonoidHom.toMulEquiv
    (Monoid.CoprodI.lift fun i => Fin.cases
      (motive := fun i => CyclicFactors ![m,n] i →*
        Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)))
      Monoid.Coprod.inl
      (fun j => Fin.cases
        (motive := fun j => CyclicFactors ![m,n] j.succ →*
          Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)))
        Monoid.Coprod.inr (fun k => k.elim0) j) i)
    (Monoid.Coprod.lift (Monoid.CoprodI.of (M := CyclicFactors ![m,n]) (i := 0))
      (Monoid.CoprodI.of (M := CyclicFactors ![m,n]) (i := 1)))
    (by
      apply Monoid.CoprodI.ext_hom
      intro i
      fin_cases i <;> apply MonoidHom.ext <;> intro x <;>
        simp only [MonoidHom.comp_apply, Monoid.CoprodI.lift_of, MonoidHom.id_apply]
      · exact Monoid.Coprod.lift_apply_inl _ _ x
      · exact Monoid.Coprod.lift_apply_inr _ _ x)
    (by
      apply Monoid.Coprod.hom_ext <;> apply MonoidHom.ext <;> intro x <;>
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      · exact (congrArg _ (Monoid.Coprod.lift_apply_inl _ _ x)).trans
          (Monoid.CoprodI.lift_of (M := CyclicFactors ![m,n]) _ (i := 0)
            (show CyclicFactors ![m,n] 0 from x))
      · exact (congrArg _ (Monoid.Coprod.lift_apply_inr _ _ x)).trans
          (Monoid.CoprodI.lift_of (M := CyclicFactors ![m,n]) _ (i := 1)
            (show CyclicFactors ![m,n] 1 from x)))

theorem binaryCyclicEquiv_generators (m n : ℕ) :
    binaryCyclicEquiv m n (cyclicGenerator ![m,n] 0) = Monoid.Coprod.inl (Multiplicative.ofAdd 1) ∧
    binaryCyclicEquiv m n (cyclicGenerator ![m,n] 1) = Monoid.Coprod.inr (Multiplicative.ofAdd 1) :=
  by
  constructor <;> simp [binaryCyclicEquiv, cyclicGenerator] <;> rfl

theorem cocycle_word (P : Presentation G K I) (word : List G) :
    P.eta word.prod = ∑ j ∈ Finset.range word.length,
      P.R ((word.take j).prod) (P.eta (word[j]?.getD 1)) := by
  induction word with
  | nil =>
    have h := P.cocycle 1 1
    simp only [mul_one, map_one] at h
    simpa using h
  | cons a w ih =>
    rw [List.prod_cons, P.cocycle, ih, List.length_cons, Finset.sum_range_succ', map_sum]
    simp only [List.take_succ_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply,
      List.take_zero, List.prod_nil, map_one, LinearEquiv.coe_one, id_eq,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [add_comm]

theorem representation_word (R : G →* Aut K) (word : List G) :
    R word.prod = (word.map R).prod :=
  map_list_prod R word

theorem reducedWord_product (m : Fin 2 → ℕ) (g : CyclicFreeProduct m) :
    (((reducedWordEquiv m g).toList).map (fun a => Monoid.CoprodI.of a.2)).prod = g :=
  Monoid.CoprodI.Word.equiv.symm_apply_apply g

end MarkedLatticeExtension
