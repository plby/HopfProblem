/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Center.Proof.Compat.Contragredient
import Hopf.Proof.LCP.BoundaryTopology

/-!
# Higher integral monodromy on the regular center fibre

This CHARGED production owner packages the actual singular-homology action in every degree and
identifies the full invariant dual lattices in degrees two and three.  It makes no sheaf or
higher-direct-image claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section



namespace W4W1.CenterRegularHigherMonodromy

attribute [local instance]
  TrianglePeriodFamilyHomologyAlgebra.cokernelQuotientModule
  TrianglePeriodFamilyHomologyAlgebra.kernelModule

abbrev FibreHomology (n : ℕ) :=
  SingularMayerVietoris.SingularHomology RealTorus₄ n

/-- The actual action on singular homology induced by the marked free meridians. -/
def regularHomologyRepresentation (n : ℕ) :
    FreeGroup Bool →* (FibreHomology n ≃ₗ[ℤ] FibreHomology n) where
  toFun g := PeriodFamily.Homology.triangleHomologyEquiv
    (PeriodFamily.Meridians.sourceFreeTriangleHom g) n
  map_one' := by
    rw [map_one, PeriodFamily.Homology.triangleHomologyEquiv_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro a
    rw [map_mul]
    exact PeriodFamily.Boundary.triangleHomologyEquiv_mul_apply
      (PeriodFamily.Meridians.sourceFreeTriangleHom g)
      (PeriodFamily.Meridians.sourceFreeTriangleHom h) n a

/-- The corresponding contragredient action on integral cohomology coordinates. -/
def regularCohomologyRepresentation (n : ℕ) :
    FreeGroup Bool →* (Module.Dual ℤ (FibreHomology n) ≃ₗ[ℤ]
      Module.Dual ℤ (FibreHomology n)) :=
  LinearRepresentation.contragredient (regularHomologyRepresentation n)

theorem regularHomologyRepresentation_generator (n : ℕ) (b : Bool) :
    regularHomologyRepresentation n (FreeGroup.of b) =
      PeriodFamily.Homology.generatorHomologyEquiv b n := by
  apply LinearEquiv.ext
  intro a
  cases b <;> rfl

theorem regularCohomologyRepresentation_generator (n : ℕ) (b : Bool) :
    regularCohomologyRepresentation n (FreeGroup.of b) =
      (PeriodFamily.Homology.generatorHomologyEquiv b n).symm.dualMap := by
  rw [regularCohomologyRepresentation, LinearRepresentation.contragredient]
  change (regularHomologyRepresentation n (FreeGroup.of b)⁻¹).dualMap = _
  rw [map_inv, regularHomologyRepresentation_generator]
  rfl

theorem dual_symm_fixed_iff {M : Type*} [AddCommGroup M] [Module ℤ M]
    (e : M ≃ₗ[ℤ] M) (phi : Module.Dual ℤ M) :
    e.symm.dualMap phi = phi ↔ ∀ x, phi (e x - x) = 0 := by
  constructor
  · intro h x
    have hx := LinearMap.congr_fun h (e x)
    simp only [LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply] at hx
    rw [map_sub, hx, sub_self]
  · intro h
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.dualMap_apply]
    have hx := h (e.symm x)
    rw [e.apply_symm_apply, map_sub, sub_eq_zero] at hx
    exact hx.symm

theorem generators_fixed_iff_sourceDifference_annihilated
    (n : ℕ) (phi : Module.Dual ℤ (FibreHomology n)) :
    (∀ b, regularCohomologyRepresentation n (FreeGroup.of b) phi = phi) ↔
      ∀ x, phi (PeriodFamily.Homology.sourceDifference n x) = 0 := by
  rw [show (∀ b, regularCohomologyRepresentation n (FreeGroup.of b) phi = phi) ↔
      (∀ b, ∀ x, phi (PeriodFamily.Homology.generatorHomologyEquiv b n x - x) = 0) by
    constructor
    · intro h b
      exact (dual_symm_fixed_iff
        (PeriodFamily.Homology.generatorHomologyEquiv b n) phi).mp
        (by rw [← regularCohomologyRepresentation_generator]; exact h b)
    · intro h b
      rw [regularCohomologyRepresentation_generator]
      exact (dual_symm_fixed_iff
        (PeriodFamily.Homology.generatorHomologyEquiv b n) phi).mpr (h b)]
  constructor
  · intro h x
    change phi
      ((PeriodFamily.Homology.generatorHomologyEquiv Bool.false n x.1 - x.1) +
        (PeriodFamily.Homology.generatorHomologyEquiv Bool.true n x.2 - x.2)) = 0
    rw [map_add, h Bool.false, h Bool.true, add_zero]
  · intro h b x
    cases b with
    | false =>
        have hx := h (x, 0)
        change phi
          ((PeriodFamily.Homology.generatorHomologyEquiv Bool.false n x - x) +
            (PeriodFamily.Homology.generatorHomologyEquiv Bool.true n 0 - 0)) = 0 at hx
        simpa using hx
    | true =>
        have hx := h (0, x)
        change phi
          ((PeriodFamily.Homology.generatorHomologyEquiv Bool.false n 0 - 0) +
            (PeriodFamily.Homology.generatorHomologyEquiv Bool.true n x - x)) = 0 at hx
        simpa using hx

/-- A functional annihilating a presentation map is an integral multiple of any primitive
quotient coordinate. -/
theorem dual_eq_smul_quotientCoordinate
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    (f : M →ₗ[ℤ] N)
    (e : (N ⧸ LinearMap.range f) ≃ₗ[ℤ] ℤ)
    (phi : Module.Dual ℤ N) (hphi : ∀ x, phi (f x) = 0) :
    ∃ z : ℤ, ∀ x, phi x = z * e (Submodule.Quotient.mk x) := by
  have hrange : LinearMap.range f ≤ LinearMap.ker phi := by
    rintro y ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    exact hphi x
  let descended : (N ⧸ LinearMap.range f) →ₗ[ℤ] ℤ :=
    (LinearMap.range f).liftQ phi hrange
  let z : ℤ := descended (e.symm 1)
  refine ⟨z, ?_⟩
  intro x
  have hy : Submodule.Quotient.mk x =
      e (Submodule.Quotient.mk x) • e.symm 1 := by
    apply e.injective
    simp
  calc
    phi x = descended (Submodule.Quotient.mk x) := by
      change phi x =
        ((LinearMap.range f).liftQ phi hrange) (Submodule.Quotient.mk x)
      rw [Submodule.liftQ_apply]
    _ = descended (e (Submodule.Quotient.mk x) • e.symm 1) := by rw [← hy]
    _ = e (Submodule.Quotient.mk x) • descended (e.symm 1) := by
      exact map_zsmul descended _ _
    _ = z * e (Submodule.Quotient.mk x) := by
      change e (Submodule.Quotient.mk x) * z = z * e (Submodule.Quotient.mk x)
      exact mul_comm _ _

/-! ## Exact invariant lattices in degrees two and three -/

/-- The paper's common degree-two character `q = 6 γ∧δ + u∧w`. -/
def commonCharacterTwo : Module.Dual ℤ (FibreHomology 2) :=
  PeriodFamily.FlatTorus.singularH2Coordinates.toLinearMap.dualMap
    TrianglePeriodFamilyHomologyLattice.functionalTwo

/-- The paper's common degree-three character `γ∧u∧w`. -/
def commonCharacterThree : Module.Dual ℤ (FibreHomology 3) :=
  PeriodFamily.FlatTorus.singularH3Coordinates.toLinearMap.dualMap
    TrianglePeriodFamilyHomologyLattice.functionalOdd

theorem commonCharacterTwo_sourceDifference
    (x : FibreHomology 2 × FibreHomology 2) :
    commonCharacterTwo (PeriodFamily.Homology.sourceDifference 2 x) = 0 := by
  change TrianglePeriodFamilyHomologyLattice.functionalTwo
    (PeriodFamily.FlatTorus.singularH2Coordinates
      (PeriodFamily.Homology.sourceDifference 2 x)) = 0
  rw [PeriodFamily.HomologyDifference.sourceDifferenceTwo_coordinates]
  exact TrianglePeriodFamilyHomologyLattice.functionalTwo_deltaTwo _

theorem commonCharacterThree_sourceDifference
    (x : FibreHomology 3 × FibreHomology 3) :
    commonCharacterThree (PeriodFamily.Homology.sourceDifference 3 x) = 0 := by
  change TrianglePeriodFamilyHomologyLattice.functionalOdd
    (PeriodFamily.FlatTorus.singularH3Coordinates
      (PeriodFamily.Homology.sourceDifference 3 x)) = 0
  rw [PeriodFamily.HomologyDifference.sourceDifferenceThree_coordinates]
  rcases x with ⟨b, c⟩
  rw [TrianglePeriodFamilyHomologyLattice.deltaThree_apply]
  rfl

/-- The full integral invariant lattice in degree two is exactly the primitive paper line. -/
theorem regularCohomologyTwo_invariant_iff
    (phi : Module.Dual ℤ (FibreHomology 2)) :
    (∀ g, regularCohomologyRepresentation 2 g phi = phi) ↔
      ∃ z : ℤ, phi = z • commonCharacterTwo := by
  rw [LinearRepresentation.freeGroup_invariant_iff]
  constructor
  · intro h
    have hann := (generators_fixed_iff_sourceDifference_annihilated 2 phi).mp h
    obtain ⟨z, hz⟩ := dual_eq_smul_quotientCoordinate
      (PeriodFamily.Homology.sourceDifference 2)
      PeriodFamily.HomologyDifference.cokernelTwoEquiv phi hann
    refine ⟨z, ?_⟩
    apply LinearMap.ext
    intro a
    rw [hz]
    change z *
        PeriodFamily.HomologyDifference.cokernelTwoEquiv (Submodule.Quotient.mk a) =
      z * commonCharacterTwo a
    rw [PeriodFamily.HomologyDifference.cokernelTwoEquiv_mk]
    rfl
  · rintro ⟨z, rfl⟩
    apply (generators_fixed_iff_sourceDifference_annihilated
      2 (z • commonCharacterTwo)).mpr
    intro x
    simp only [LinearMap.smul_apply, smul_eq_mul, commonCharacterTwo_sourceDifference, mul_zero]

/-- The full integral invariant lattice in degree three is exactly the primitive paper line. -/
theorem regularCohomologyThree_invariant_iff
    (phi : Module.Dual ℤ (FibreHomology 3)) :
    (∀ g, regularCohomologyRepresentation 3 g phi = phi) ↔
      ∃ z : ℤ, phi = z • commonCharacterThree := by
  rw [LinearRepresentation.freeGroup_invariant_iff]
  constructor
  · intro h
    have hann := (generators_fixed_iff_sourceDifference_annihilated 3 phi).mp h
    obtain ⟨z, hz⟩ := dual_eq_smul_quotientCoordinate
      (PeriodFamily.Homology.sourceDifference 3)
      PeriodFamily.HomologyDifference.cokernelThreeEquiv phi hann
    refine ⟨z, ?_⟩
    apply LinearMap.ext
    intro a
    rw [hz]
    change z *
        PeriodFamily.HomologyDifference.cokernelThreeEquiv (Submodule.Quotient.mk a) =
      z * commonCharacterThree a
    rw [PeriodFamily.HomologyDifference.cokernelThreeEquiv_mk]
    rfl
  · rintro ⟨z, rfl⟩
    apply (generators_fixed_iff_sourceDifference_annihilated
      3 (z • commonCharacterThree)).mpr
    intro x
    simp only [LinearMap.smul_apply, smul_eq_mul, commonCharacterThree_sourceDifference, mul_zero]

end W4W1.CenterRegularHigherMonodromy
