/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Lib.LinearAlgebra.FreeModule.SplitSurjection

/-!
# Surjectivity of graded algebra maps onto monomially generated pieces

Let `f : A → R` be a homomorphism of graded algebras. If the degree-`n` piece of a graded subspace
`𝒥` of `R` is spanned by products of homogeneous elements whose degrees add up to `n` and each of
which has a preimage of the same degree, then every element of `𝒥 n` has a preimage in degree `n`:
lift a monomial by the ordered product of the chosen preimages and extend linearly. Between finite
free abelian groups of the same rank such a surjection is a bijection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace GradedAlgebra
universe u v w t

/-- An ordered product of homogeneous elements with homogeneous preimages has a homogeneous
preimage of the total degree. -/
private theorem exists_lift_list_prod
    {K : Type u} [CommRing K] {A : Type v} {R : Type w} [Ring A] [Ring R]
    [Algebra K A] [Algebra K R] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] (f : A →ₐ[K] R)
    (l : List (ℕ × R)) (hl : ∀ v ∈ l, ∃ a ∈ 𝒜 v.1, f a = v.2) :
    ∃ a ∈ 𝒜 (l.map Prod.fst).sum, f a = (l.map Prod.snd).prod := by
  induction l with
  | nil => exact ⟨1, SetLike.GradedOne.one_mem, map_one f⟩
  | cons v l ih =>
    obtain ⟨b, hb, hfb⟩ := hl v List.mem_cons_self
    obtain ⟨c, hc, hfc⟩ := ih fun w hw => hl w (List.mem_cons_of_mem v hw)
    refine ⟨b * c, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]
      exact SetLike.GradedMul.mul_mem hb hc
    · simp only [List.map_cons, List.prod_cons, map_mul, hfb, hfc]

set_option linter.unusedVariables false in
/-- If the degree-`n` piece of a graded subspace containing the image is spanned by monomials whose
factors have homogeneous preimages of the same degrees, the map is onto that piece in degree
`n`. -/
theorem homogeneous_surjective_of_monomial_span
    {K : Type u} [CommRing K] {A : Type v} {R : Type w} [Ring A] [Ring R]
    [Algebra K A] [Algebra K R]
    (𝒜 : ℕ → Submodule K A) (ℛ : ℕ → Submodule K R)
    [GradedAlgebra 𝒜] [GradedAlgebra ℛ]
    (f : A →ₐ[K] R) (hf : ∀ n x, x∈𝒜 n → f x∈ℛ n)
    (𝒥 : ℕ → Submodule K R) [SetLike.GradedMonoid 𝒥] (h𝒥 : ∀ n, 𝒥 n ≤ ℛ n)
    (himage : ∀ n x, x∈𝒜 n → f x∈𝒥 n)
    (n : ℕ) {ι : Type t} (monomials : ι → List (ℕ × R))
    (hdegree : ∀ j, ((monomials j).map Prod.fst).sum=n)
    (hlift : ∀ j v, v∈monomials j → ∃ a∈𝒜 v.1, f a=v.2)
    (hspan : 𝒥 n=Submodule.span K (Set.range (fun j => ((monomials j).map Prod.snd).prod))) :
    ∀ y∈𝒥 n, ∃ x∈𝒜 n, f x=y := by
  intro y hy
  rw [hspan] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    obtain ⟨a, ha, hfa⟩ := exists_lift_list_prod 𝒜 f (monomials j) (hlift j)
    exact ⟨a, hdegree j ▸ ha, hfa⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero f⟩
  | add z w _ _ hz hw =>
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, rfl⟩ := hw
    exact ⟨a + b, Submodule.add_mem _ ha hb, map_add f a b⟩
  | smul c z _ hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨c • a, Submodule.smul_mem _ c ha, map_smul f c a⟩

/-- A homogeneous map between finite free abelian groups of the same rank which is onto is a
bijection. -/
theorem homogeneous_bijective_of_surjective
    {A R : Type u} [AddCommGroup A] [AddCommGroup R] [Module ℤ A] [Module ℤ R]
    (P : Submodule ℤ A) (Q : Submodule ℤ R) (f : A →ₗ[ℤ] R)
    (hf : ∀ x∈P, f x∈Q)
    [Module.Free ℤ P] [Module.Free ℤ Q] [Module.Finite ℤ P] [Module.Finite ℤ Q]
    (hrank : Module.finrank ℤ P=Module.finrank ℤ Q)
    (hs : ∀ y∈Q, ∃ x∈P, f x=y) :
    Function.Bijective (fun x : P => (⟨f x.val,hf x.val x.property⟩ : Q)) := by
  let g₀ : P →+ Q :=
    { toFun := fun x => ⟨f x.val, hf x.val x.property⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hg : Function.Surjective g₀.toIntLinearMap := fun y => by
    obtain ⟨x, hx, hfx⟩ := hs y.val y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  exact LinearMap.bijective_of_surjective_of_equal_free_rank g₀.toIntLinearMap hrank hg

end GradedAlgebra
