/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Algebra.MarkedLatticeExtensions.Normalization
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Comparison with ordinary first group cohomology

For an integral representation `A`, the crossed homomorphisms of the underlying action are
the inhomogeneous `1`-cocycles of `A` (`cocycleDictionary`), and the first cohomology
`cocycles / coboundaries` is Mathlib's `H¹(G, A)` (`cohomologyDictionary`).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace MarkedLatticeExtension

universe u v w

variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]

variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The integral automorphisms underlying a representation. -/
def repAut (A : Rep.{u} (ULift.{u} ℤ) G) : G →* Aut A where
  toFun g := AddEquiv.toIntLinearEquiv
    { toFun := A.ρ g
      invFun := A.ρ g⁻¹
      left_inv := @Representation.inv_self_apply _ _ _ _ _ _ A.hV2 A.ρ g
      right_inv := @Representation.self_inv_apply _ _ _ _ _ _ A.hV2 A.ρ g
      map_add' := map_add _ }
  map_one' := by
    ext x
    change A.ρ 1 x = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change A.ρ (g * h) x = A.ρ g (A.ρ h x)
    rw [map_mul]
    rfl

theorem repAut_apply (A : Rep.{u} (ULift.{u} ℤ) G) (g : G) (x : A) : repAut A g x = A.ρ g x := rfl

/-- Crossed homomorphisms are inhomogeneous `1`-cocycles. -/
def cocycleDictionary (A : Rep.{u} (ULift.{u} ℤ) G) : cocycles (repAut A) ≃+ groupCohomology.cocycles₁ A where
  toFun eta := ⟨eta.1, (groupCohomology.mem_cocycles₁_iff _).2 fun g h =>
    (eta.2 g h).trans (add_comm _ _)⟩
  invFun eta := ⟨eta.1, fun g h =>
    ((groupCohomology.mem_cocycles₁_iff _).1 eta.2 g h).trans (add_comm _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem cocycleDictionary_apply (A : Rep.{u} (ULift.{u} ℤ) G) (eta : cocycles (repAut A)) (g : G) :
    cocycleDictionary A eta g = eta.1 g := rfl

theorem mem_coboundaries₁_iff' (A : Rep.{u} (ULift.{u} ℤ) G) (f : G → A) :
    f ∈ groupCohomology.coboundaries₁ A ↔ ∃ t : A, ∀ g, f g = A.ρ g t - t := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun g => rfl⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, funext fun g => (ht g).symm⟩

/-- The cohomology class map from crossed homomorphisms to `H¹(G, A)`. -/
def cocycleClass (A : Rep.{u} (ULift.{u} ℤ) G) : cocycles (repAut A) →+ groupCohomology.H1 A :=
  (ConcreteCategory.hom (groupCohomology.H1π A)).toAddMonoidHom.comp
    (cocycleDictionary A).toAddMonoidHom

theorem cocycleClass_surjective (A : Rep.{u} (ULift.{u} ℤ) G) :
    Function.Surjective (cocycleClass A) := by
  intro x
  induction x using groupCohomology.H1_induction_on with
  | h y => exact ⟨(cocycleDictionary A).symm y, by simp [cocycleClass]⟩

theorem cocycleClass_ker (A : Rep.{u} (ULift.{u} ℤ) G) :
    (cocycleClass A).ker = (coboundary (repAut A)).range := by
  ext eta
  rw [AddMonoidHom.mem_ker]
  change groupCohomology.H1π A (cocycleDictionary A eta) = 0 ↔ _
  rw [groupCohomology.H1π_eq_zero_iff, mem_coboundaries₁_iff']
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext (funext fun g => (ht g).symm)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, fun g => rfl⟩

/-- Our first cohomology is Mathlib's `H¹(G, A)`. -/
def cohomologyDictionary (A : Rep.{u} (ULift.{u} ℤ) G) : H1 (repAut A) ≃+ groupCohomology.H1 A :=
  (QuotientAddGroup.quotientAddEquivOfEq (cocycleClass_ker A).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (cocycleClass_surjective A))

theorem cohomologyDictionary_mk (A : Rep.{u} (ULift.{u} ℤ) G) (eta : cocycles (repAut A)) :
    cohomologyDictionary A (QuotientAddGroup.mk eta) = groupCohomology.H1π A (cocycleDictionary A eta) :=
  rfl

theorem mathlibH1_quotient (A : Rep.{u} (ULift.{u} ℤ) G) :
    Function.Surjective (fun eta : groupCohomology.cocycles₁ A => groupCohomology.H1π A eta) ∧
    (∀ eta eta' : groupCohomology.cocycles₁ A,
      groupCohomology.H1π A eta = groupCohomology.H1π A eta' ↔
        ∃ t : A, ∀ g, eta g - eta' g = A.ρ g t - t) := by
  refine ⟨fun x => ?_, fun eta eta' => ?_⟩
  · induction x using groupCohomology.H1_induction_on with
    | h y => exact ⟨y, rfl⟩
  · rw [groupCohomology.H1π_eq_iff, mem_coboundaries₁_iff']
    rfl

end MarkedLatticeExtension
