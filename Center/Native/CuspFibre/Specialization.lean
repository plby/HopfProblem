/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Invariants
import Center.Native.CuspFibre.Stalk

/-!
# Degree-two specialization from the marked collapse on homology

The mixed-cycle formula gives an explicit map from the six torus coordinates to the base
class and the three double curves. Its dual is exactly the full invariant lattice. For a
continuous collapse with these homology coordinates and projective first homology of the
central fibre, natural universal coefficients identify this dual map with actual pullback.
-/

noncomputable section

open CategoryTheory SingularMayerVietoris PeriodTorusHigherHomology
open scoped Matrix ContinuousMap
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace Center.Native.CuspFibre

/-- The marked mixed-cycle formula, in bases `(γu,γw,γδ,uw,uδ,wδ)` and
`(z_B,C₁,C₂,C₃)`. The exchange is `B₀γ = -δ`, `B₀u = w`. -/
def collapseHomologyTwo : (Fin 6 → ℤ) →ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := ![x 0, -x 2, -x 1 - x 2 + x 3 + x 4, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

/-- An integral section of the marked collapse matrix. -/
def collapseHomologyTwoSection : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 6 → ℤ) where
  toFun y := ![y 0, 0, -y 1, y 3, y 2 - y 1 - y 3, 0]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i; fin_cases i <;> simp <;> ring

theorem collapseHomologyTwo_section (y : Fin 4 → ℤ) :
    collapseHomologyTwo (collapseHomologyTwoSection y) = y := by
  ext i; fin_cases i <;> simp [collapseHomologyTwo, collapseHomologyTwoSection] <;> ring

/-- The dual of the marked collapse matrix is an integral isomorphism onto the invariant lattice. -/
def collapseDualEquiv : (Fin 4 → ℤ) ≃+ Invariants 2 where
  toFun z := ⟨![z 0, -z 2, -z 1 - z 2, z 2 + z 3, z 2, 0],
    (mem_invariants_two _).mpr (by simp)⟩
  invFun z := ![z.1 0, z.1 1 - z.1 2, z.1 4, z.1 3 - z.1 4]
  left_inv z := by ext i; fin_cases i <;> simp <;> ring
  right_inv z := by
    have hz := (mem_invariants_two z.1).mp z.2
    apply Subtype.ext
    change ![z.1 0, -z.1 4, -(z.1 1 - z.1 2) - z.1 4,
      z.1 4 + (z.1 3 - z.1 4), z.1 4, 0] = z.1
    rw [hz.1]
    ext i; fin_cases i <;> first | exact hz.1.symm | simp [hz.2] <;> ring
  map_add' z w := by apply Subtype.ext; ext i; fin_cases i <;> simp <;> ring

theorem collapseDualEquiv_pairing (z : Fin 4 → ℤ) (x : Fin 6 → ℤ) :
    (collapseDualEquiv z).1 ⬝ᵥ x = z ⬝ᵥ collapseHomologyTwo x := by
  change (![z 0, -z 2, -z 1 - z 2, z 2 + z 3, z 2, 0] : Fin 6 → ℤ) ⬝ᵥ x =
    z ⬝ᵥ (![x 0, -x 2, -x 1 - x 2 + x 3 + x 4, x 3] : Fin 4 → ℤ)
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- Geometric homology data for a continuous marked collapse onto the concrete central fibre. -/
structure DegreeTwoCollapse where
  collapse : C(Torus 4, W)
  homologyCoordinates : SingularHomology W 2 ≃ₗ[ℤ] (Fin 4 → ℤ)
  firstHomology_projective : Module.Projective ℤ (SingularHomology W 1)
  collapse_formula : ∀ a,
    homologyCoordinates (singularHomologyMap collapse 2 a) =
      collapseHomologyTwo (coordinateTorusH2Coordinates a)

/-- The universal-coefficient evaluation for the central fibre in degree two. -/
def centralCohomologyDualTwo (D : DegreeTwoCollapse) :
    Cohomology 2 ≃+ Module.Dual ℤ (SingularHomology W 2) := by
  letI : Module.Projective ℤ ((chains W).homology 1) := D.firstHomology_projective
  letI := singularUliftIntCohomologyEvaluation_isIso_of_projective W 1
  exact (asIso (uliftIntCohomologyEvaluation (chains W) 1)).addCommGroupIsoToAddEquiv

/-- Coordinates on functionals dual to the marked geometric homology basis. -/
def centralDualCoordinates (D : DegreeTwoCollapse) :
    Module.Dual ℤ (SingularHomology W 2) ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  D.homologyCoordinates.dualMap.symm.trans (Pi.basisFun ℤ (Fin 4)).dualBasis.equivFun

theorem centralDualCoordinates_eval (D : DegreeTwoCollapse)
    (φ : Module.Dual ℤ (SingularHomology W 2)) (a : SingularHomology W 2) :
    φ a = centralDualCoordinates D φ ⬝ᵥ D.homologyCoordinates a := by
  conv_lhs => rw [← (centralDualCoordinates D).symm_apply_apply φ]
  simp only [centralDualCoordinates, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.dualMap_apply, Module.Basis.equivFun_symm_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coe_dualBasis,
    Module.Basis.coord_apply, Pi.basisFun_repr, smul_eq_mul]
  rfl

/-- Actual cohomological pullback along the continuous collapse. -/
def collapsePullbackTwo (D : DegreeTwoCollapse) : Cohomology 2 →+ TorusCohomology 2 :=
  (HomologicalComplex.homologyMap (pullback IntCoeff D.collapse) 2).hom

theorem collapsePullbackTwo_dual (D : DegreeTwoCollapse) (m : Cohomology 2) :
    torusCohomologyDual 1 (collapsePullbackTwo D m) =
      (centralCohomologyDualTwo D m).comp (singularHomologyMap D.collapse 2) := by
  have h := ConcreteCategory.congr_hom
    (uliftIntCohomologyEvaluation_natural
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom D.collapse)) 1) m
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

/-- The degree-two specialization isomorphism supplied by the marked collapse homology data. -/
def cuspSpecializationTwo (D : DegreeTwoCollapse) : Cohomology 2 ≃+ Invariants 2 :=
  ((centralCohomologyDualTwo D).trans (centralDualCoordinates D).toAddEquiv).trans
    collapseDualEquiv

/-- The specialization isomorphism is actual pullback, read in `TorusExterior` dual coordinates. -/
theorem cuspSpecializationTwo_eq_pullback (D : DegreeTwoCollapse) (m : Cohomology 2) :
    (cuspSpecializationTwo D m).1 =
      dualCoords coordinateTorusH2Coordinates
        (torusCohomologyDual 1 (collapsePullbackTwo D m)) := by
  rw [collapsePullbackTwo_dual]
  ext i
  rw [dualCoords_apply, LinearMap.comp_apply, centralDualCoordinates_eval, D.collapse_formula,
    LinearEquiv.apply_symm_apply, ← collapseDualEquiv_pairing]
  simp [cuspSpecializationTwo, dotProduct, exteriorRank, Pi.single_apply]

/-- Actual degree-two pullback is injective for the displayed geometric collapse data. -/
theorem collapsePullbackTwo_injective (D : DegreeTwoCollapse) :
    Function.Injective (collapsePullbackTwo D) := by
  intro a b hab
  apply (cuspSpecializationTwo D).injective
  apply Subtype.ext
  rw [cuspSpecializationTwo_eq_pullback, cuspSpecializationTwo_eq_pullback, hab]

/-- Every integral invariant vector is the pullback of a central-fibre class. -/
theorem collapsePullbackTwo_surjective_invariants (D : DegreeTwoCollapse) (z : Invariants 2) :
    ∃ m : Cohomology 2,
      dualCoords coordinateTorusH2Coordinates
        (torusCohomologyDual 1 (collapsePullbackTwo D m)) = z.1 := by
  refine ⟨(cuspSpecializationTwo D).symm z, ?_⟩
  rw [← cuspSpecializationTwo_eq_pullback, AddEquiv.apply_symm_apply]

/-- The cohomology basis dual to the displayed geometric homology basis. -/
def centralBasisTwo (D : DegreeTwoCollapse) : Module.Basis (Fin 4) ℤ (Cohomology 2) :=
  (Pi.basisFun ℤ (Fin 4)).map
    ((centralCohomologyDualTwo D).trans (centralDualCoordinates D).toAddEquiv).toIntLinearEquiv.symm

theorem cohomologyTwo_free (D : DegreeTwoCollapse) : Module.Free ℤ (Cohomology 2) :=
  Module.Free.of_basis (centralBasisTwo D)

theorem cohomologyTwo_finrank (D : DegreeTwoCollapse) : Module.finrank ℤ (Cohomology 2) = 4 := by
  simpa using Module.finrank_eq_card_basis (centralBasisTwo D)

end Center.Native.CuspFibre
