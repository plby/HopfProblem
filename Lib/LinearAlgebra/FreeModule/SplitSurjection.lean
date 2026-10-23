/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Split surjections of finite free abelian groups of equal rank

A surjective linear map between finite free `ℤ`-modules of the same rank is bijective (ℤ has the
Orzech property); consequently a right inverse of a linear map between finite free `ℤ`-modules of
the same rank is also a left inverse.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set
open scoped BigOperators Matrix

namespace LinearMap
universe u v
variable {P : Type u} {Q : Type v} [AddCommGroup P] [AddCommGroup Q]
  [Module ℤ P] [Module ℤ Q] [Module.Free ℤ P] [Module.Free ℤ Q]
  [Module.Finite ℤ P] [Module.Finite ℤ Q]

/-- A surjective linear map between finite free `ℤ`-modules of equal rank is bijective. -/
theorem bijective_of_surjective_of_equal_free_rank (f : P →ₗ[ℤ] Q)
    (hrank : Module.finrank ℤ P=Module.finrank ℤ Q) (hf : Function.Surjective f) :
    Function.Bijective f :=
  OrzechProperty.bijective_of_surjective_of_finrank_le f hf hrank.le

/-- A right inverse of a linear map between finite free `ℤ`-modules of equal rank is a left
inverse. -/
theorem leftInverse_of_rightInverse_of_equal_free_rank (f : P →ₗ[ℤ] Q) (s : Q →ₗ[ℤ] P)
    (hrank : Module.finrank ℤ P=Module.finrank ℤ Q) (hs : f.comp s=LinearMap.id) :
    s.comp f=LinearMap.id := by
  have hsurj : Function.Surjective f := fun q => ⟨s q, LinearMap.congr_fun hs q⟩
  have hinj := (bijective_of_surjective_of_equal_free_rank f hrank hsurj).1
  ext x
  exact hinj (LinearMap.congr_fun hs (f x))

end LinearMap

namespace AddMonoidHom

/-- A surjection onto `ℤⁿ` from a group with coordinates in `ℤⁿ` is injective. -/
theorem injective_of_surjective_coords {M : Type} [AddCommGroup M] {n : ℕ}
    (e : M ≃+ (Fin n → ℤ)) (φ : M →+ (Fin n → ℤ)) (hφ : Function.Surjective φ) :
    Function.Injective φ := by
  have : Module.Free ℤ M := Module.Free.of_equiv e.toIntLinearEquiv.symm
  have : Module.Finite ℤ M := Module.Finite.equiv e.toIntLinearEquiv.symm
  exact (LinearMap.bijective_of_surjective_of_equal_free_rank φ.toIntLinearMap
    (by rw [e.toIntLinearEquiv.finrank_eq]) hφ).1

end AddMonoidHom
