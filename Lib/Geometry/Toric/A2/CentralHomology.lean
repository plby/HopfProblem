/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.DoubleHomology
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.RelativeBoundary
import Lib.Geometry.Toric.A2.RelativePairs
import Lib.Geometry.Toric.A2.Surface
import Lib.AlgebraicTopology.SingularCochains.CoverTransfer
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization

/-!
# Homology of the central fibre

The connecting maps of `(W, D)` vanish, so `0 → H_n(D) → H_n(W) → H_n(W, D) → 0` is exact in every
degree, with `H_n(W, D) ≅ H_{n-2}(T_f)`.  In degree two the image of the polygon times a point is a
cycle mapping to the generator of `H₂(W, D)`, which splits the sequence.  Hence the ranks of `H_*(W)`
are `1, 2, 4, 2, 1` and the double spheres are the last three degree-two coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

def fibreRank (n : ℕ) : ℕ := if n=0 then 1 else if n=1 then 2 else if n=2 then 4 else if n=3 then 2 else if n=4 then 1 else 0

section Sequence

variable [ModelHypotheses]

theorem double_inclusion_injective (n : ℕ) : Function.Injective (Hmap (inclusion doubleLocus) n) := by
  have hS := relativeSequence_shortExact doubleLocus
  have e := exact_at_leftHomology hS n
  rw [← LinearMap.ker_eq_bot]
  show LinearMap.ker (homologyLinearMap (relativeSequence doubleLocus).f n) = ⊥
  rw [← e]
  show LinearMap.range (relativeBoundary doubleLocus n) = ⊥
  rw [relativeBoundary_zero, LinearMap.range_zero]

/-- The projection `H_n(W) → H_n(W, D)`. -/
abbrev fibreProjection (n : ℕ) : H W n →ₗ[ℤ] HR doubleLocus n := homologyLinearMap (relativeSequence doubleLocus).g n

theorem fibreProjection_surjective (n : ℕ) : Function.Surjective (fibreProjection n) := by
  have hS := relativeSequence_shortExact doubleLocus
  cases n with
  | zero => exact homologyLinearMap_second_zero_surjective hS
  | succ m =>
    show Function.Surjective (homologyLinearMap (relativeSequence doubleLocus).g (m + 1))
    rw [← LinearMap.range_eq_top, exact_at_rightHomology hS (n := m)]
    show LinearMap.ker (relativeBoundary doubleLocus m) = ⊤
    rw [relativeBoundary_zero, LinearMap.ker_zero]

theorem fibre_exact (n : ℕ) :
    LinearMap.range (Hmap (inclusion doubleLocus) n) = LinearMap.ker (fibreProjection n) :=
  exact_at_middleHomology (relativeSequence_shortExact doubleLocus) n

theorem fibre_exact' (n : ℕ) (y : H W n) :
    fibreProjection n y = 0 ↔ ∃ b, Hmap (inclusion doubleLocus) n b = y :=
  (SetLike.ext_iff.mp (fibre_exact n) y).symm

/-- In degrees with vanishing relative homology the double locus carries the homology. -/
def inclusionEquiv (n : ℕ) (h : Subsingleton (HR doubleLocus n)) : H D n ≃ₗ[ℤ] H W n :=
  LinearEquiv.ofBijective (Hmap (inclusion doubleLocus) n) ⟨double_inclusion_injective n, fun y =>
    (fibre_exact' n y).mp (Subsingleton.elim _ _)⟩

/-- In degrees with vanishing double homology the relative homology carries the homology. -/
def projectionEquiv (n : ℕ) (h : Subsingleton (H D n)) : H W n ≃ₗ[ℤ] HR doubleLocus n :=
  LinearEquiv.ofBijective (fibreProjection n) ⟨by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨b, rfl⟩ := (fibre_exact' n y).mp hy
    rw [Subsingleton.elim b 0]; simp, fibreProjection_surjective n⟩

/-- The polygon cycle of the central fibre. -/
def polygonCycle : ModuleHomology.Cycle (singularComplex W) 2 :=
  ModuleHomology.mkCycle _ 2 (polygonProductChain 0 (SingularHomology.pointCycle (0 : Tf)).1)
    (paired_boundary_cancellation 0 (SingularHomology.pointCycle (0 : Tf)))

/-- Its homology class. -/
def polygonClass : H W 2 := ModuleHomology.cycleClass _ 2 polygonCycle

/-- The degree-two base coordinate. -/
def baseCoordinate : H W 2 →ₗ[ℤ] ℤ :=
  (SingularHomology.connectedHomologyZeroEquiv Tf).toLinearMap.comp
    ((fibreRelativeCoordinates 0).toLinearMap.comp (fibreProjection 2))

theorem baseCoordinate_polygonClass : baseCoordinate polygonClass = 1 := by
  obtain ⟨h, hg⟩ := fibreRelativeCoordinates_generator 0 (SingularHomology.pointCycle (0 : Tf))
  have hp : fibreProjection 2 polygonClass =
      relativeClass doubleLocus 2 (polygonProductChain 0 (SingularHomology.pointCycle (0 : Tf)).1) h := by
    show (HomologicalComplex.homologyMap (cokernel.π (singularChainMap (inclusion doubleLocus))) 2).hom
      (ModuleHomology.cycleClass _ 2 polygonCycle) = _
    rw [ModuleHomology.homologyMap_cycleClass]
    apply congrArg
    apply Subtype.ext
    rw [ModuleHomology.mapCycles_val]
    rfl
  show SingularHomology.connectedHomologyZeroEquiv Tf (fibreRelativeCoordinates 0 (fibreProjection 2 polygonClass)) = 1
  rw [hp, hg]
  exact SingularHomology.connectedHomologyZeroEquiv_pointClass (0 : Tf)

theorem baseCoordinate_eq_zero_iff (x : H W 2) : baseCoordinate x = 0 ↔ fibreProjection 2 x = 0 := by
  show SingularHomology.connectedHomologyZeroEquiv Tf (fibreRelativeCoordinates 0 (fibreProjection 2 x)) = 0 ↔ _
  constructor
  · intro h
    have h1 := (map_eq_zero_iff _ (SingularHomology.connectedHomologyZeroEquiv Tf).injective).mp h
    exact (map_eq_zero_iff _ (fibreRelativeCoordinates 0).injective).mp h1
  · intro h; rw [h]; simp

theorem baseCoordinate_zsmul (n : ℤ) : baseCoordinate (n • polygonClass) = n := by
  rw [map_zsmul, baseCoordinate_polygonClass, smul_eq_mul, mul_one]

/-- The degree-two splitting map `H₂(D) × ℤ → H₂(W)`. -/
def degreeTwoMap : (H D 2 × ℤ) →+ H W 2 where
  toFun p := Hmap (inclusion doubleLocus) 2 p.1 + p.2 • polygonClass
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_zsmul]; abel

theorem degreeTwoMap_bijective : Function.Bijective degreeTwoMap := by
  have hz : ∀ b : H D 2, baseCoordinate (Hmap (inclusion doubleLocus) 2 b) = 0 := fun b =>
    (baseCoordinate_eq_zero_iff _).mpr ((fibre_exact' 2 _).mpr ⟨b, rfl⟩)
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨a, n⟩ ⟨a', n'⟩ e
    have e' : Hmap (inclusion doubleLocus) 2 a + n • polygonClass =
        Hmap (inclusion doubleLocus) 2 a' + n' • polygonClass := e
    have hb := congrArg baseCoordinate e'
    rw [map_add, map_add, hz, hz, baseCoordinate_zsmul, baseCoordinate_zsmul, zero_add, zero_add] at hb
    subst hb
    exact Prod.ext (double_inclusion_injective 2 (add_right_cancel e')) rfl
  · set n := baseCoordinate x
    have hk : baseCoordinate (x - n • polygonClass) = 0 := by
      rw [map_sub, baseCoordinate_zsmul, sub_self]
    obtain ⟨a, ha⟩ := (fibre_exact' 2 _).mp ((baseCoordinate_eq_zero_iff _).mp hk)
    refine ⟨(a, n), ?_⟩
    show Hmap (inclusion doubleLocus) 2 a + n • polygonClass = x
    rw [ha, sub_add_cancel]

end Sequence

/-- `ℤ × ℤ³ ≅ ℤ⁴`, the base coordinate first. -/
def consAddEquiv : ((Fin 3 → ℤ) × ℤ) ≃+ (Fin 4 → ℤ) where
  toFun p := Fin.cons p.2 p.1
  invFun f := (Fin.tail f, f 0)
  left_inv p := by simp
  right_inv f := by simp
  map_add' p q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem consAddEquiv_double (k : Fin 3) : consAddEquiv (Pi.single k 1, 0) = Pi.single k.succ 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [consAddEquiv, Fin.succ_ne_zero]
  · simp [consAddEquiv, Pi.single_apply]

theorem doubleLocus_subsingleton_three [ModelHypotheses] (m : ℕ) : Subsingleton (H D (m + 3)) := doubleLocus_higher_subsingleton m

theorem torus_subsingleton (m : ℕ) : Subsingleton (H Tf (m + 3)) := by
  have : Subsingleton (PeriodTorusHigherHomology.binomialModule 2 (m + 3)) := by
    unfold PeriodTorusHigherHomology.binomialModule
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    infer_instance
  exact (PeriodTorusHigherHomology.productTorusHomologyEquiv 2 (m + 3)).injective.subsingleton

def fibreHomologyCoordinates [ModelHypotheses] (n : ℕ) : H W n ≃ₗ[ℤ] (Fin (fibreRank n) → ℤ) :=
  match n with
  | 0 => intLinearEquiv ((inclusionEquiv 0 fibreRelative_low.1).symm.trans (doubleHomologyCoordinates 0)).toAddEquiv
  | 1 => intLinearEquiv ((inclusionEquiv 1 fibreRelative_low.2).symm.trans (doubleHomologyCoordinates 1)).toAddEquiv
  | 2 => intLinearEquiv ((AddEquiv.ofBijective degreeTwoMap degreeTwoMap_bijective).symm.trans
      ((((doubleHomologyCoordinates 2).toAddEquiv).prodCongr (AddEquiv.refl ℤ)).trans consAddEquiv))
  | 3 => intLinearEquiv (((projectionEquiv 3 (doubleLocus_subsingleton_three 0)).trans
      ((fibreRelativeCoordinates 1).trans (PeriodTorusHigherHomology.productTorusHomologyEquiv 2 1))).toAddEquiv)
  | 4 => intLinearEquiv (((projectionEquiv 4 (doubleLocus_subsingleton_three 1)).trans
      ((fibreRelativeCoordinates 2).trans (PeriodTorusHigherHomology.productTorusHomologyEquiv 2 2))).toAddEquiv)
  | m + 5 =>
    haveI : Subsingleton (H W (m + 5)) := by
      have := torus_subsingleton m
      exact ((projectionEquiv (m + 5) (doubleLocus_subsingleton_three (m + 2))).trans
        (fibreRelativeCoordinates (m + 3))).injective.subsingleton
    haveI : IsEmpty (Fin (fibreRank (m + 5))) := by
      simp only [fibreRank, show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega,
        show m + 5 ≠ 3 by omega, show m + 5 ≠ 4 by omega, if_false]
      exact Fin.isEmpty'
    LinearEquiv.ofSubsingleton _ _

theorem fibreHomologyCoordinates_double [ModelHypotheses] (k : Fin 3) :
  fibreHomologyCoordinates 2 (Hmap (inclusion doubleLocus) 2 (Hmap (doubleSphere k) 2 projectiveLineClass)) = Pi.single k.succ 1 := by
  have h : (AddEquiv.ofBijective degreeTwoMap degreeTwoMap_bijective).symm
      (Hmap (inclusion doubleLocus) 2 (Hmap (doubleSphere k) 2 projectiveLineClass)) =
      (Hmap (doubleSphere k) 2 projectiveLineClass, 0) := by
    rw [AddEquiv.symm_apply_eq]
    show _ = Hmap (inclusion doubleLocus) 2 _ + (0 : ℤ) • polygonClass
    rw [zero_smul, add_zero]
  simp only [fibreHomologyCoordinates, intLinearEquiv_apply, AddEquiv.trans_apply, h]
  show consAddEquiv ((doubleHomologyCoordinates 2) (Hmap (doubleSphere k) 2 projectiveLineClass), 0) = _
  rw [doubleHomologyCoordinates_generators]
  exact consAddEquiv_double k

/-! ### Cohomology -/

section Cohomology

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

/-- Postcomposition with `ULift ℤ ≃+ ℤ` on additive duals. -/
def uliftDualIso : moduleDual.{0, 0} Zcoeff ≅ moduleDual.{0, 0} (AddCommGrpCat.of ℤ) :=
  NatIso.ofComponents (fun M => AddEquiv.toAddCommGrpIso
    { toFun := fun φ => (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddMonoidHom.comp φ
      invFun := fun ψ => (AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).symm.toAddMonoidHom.comp ψ
      left_inv := fun φ => AddMonoidHom.ext fun _ => rfl
      right_inv := fun ψ => AddMonoidHom.ext fun _ => rfl
      map_add' := fun φ ψ => AddMonoidHom.ext fun _ => rfl })
    (fun f => by
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext; intro φ
      apply AddMonoidHom.ext; intro c
      rfl)

/-- Integral cohomology with `ULift ℤ` and with `ℤ` coefficients agree. -/
def uliftCohomologyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    Hco X n ≃+ SingularIntegralCohomology.Coh (TopCat.of X) n :=
  ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) n).mapIso
    ((NatIso.mapHomologicalComplex uliftDualIso (ComplexShape.down ℕ).symm).app
      ((HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)).obj
        (Opposite.op (chains X))))).addCommGroupIsoToAddEquiv

/-- The dual coordinates of a functional on a module with coordinates. -/
def dualCoords {M : Type*} [AddCommGroup M] [Module ℤ M] {r : ℕ} (φ : M ≃ₗ[ℤ] (Fin r → ℤ)) :
    (M →ₗ[ℤ] ℤ) ≃+ (Fin r → ℤ) where
  toFun f i := f (φ.symm (Pi.single i 1))
  invFun v := (dotProductBilin ℤ ℤ v).comp φ.toLinearMap
  left_inv f := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, dotProductBilin_apply_apply, dotProduct]
    have hz : z = ∑ i, (φ z i) • φ.symm (Pi.single i 1) := by
      apply φ.injective
      rw [map_sum]
      simp only [map_zsmul, LinearEquiv.apply_symm_apply]
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_eq_mul, mul_comm]
  right_inv v := by
    funext i
    simp [dotProductBilin_apply_apply, dotProduct, Pi.single_apply]
  map_add' f g := by funext i; rfl

theorem dualCoords_spec {M : Type*} [AddCommGroup M] [Module ℤ M] {r : ℕ} (φ : M ≃ₗ[ℤ] (Fin r → ℤ))
    (f : M →ₗ[ℤ] ℤ) (z : M) : f z = dualCoords φ f ⬝ᵥ φ z := by
  conv_lhs => rw [← (dualCoords φ).symm_apply_apply f]
  rfl

theorem fibreHomology_projective [ModelHypotheses] (m : ℕ) : Module.Projective ℤ ((chains W).homology m) :=
  Module.Projective.of_equiv (fibreHomologyCoordinates m).symm

/-- The Kronecker evaluation of `W` in positive degrees, an isomorphism. -/
def fibreEvaluationEquiv [ModelHypotheses] (m : ℕ) : Hco W (m + 1) ≃+ (H W (m + 1) →ₗ[ℤ] ℤ) :=
  haveI := fibreHomology_projective m
  haveI := singularUliftIntCohomologyEvaluation_isIso_of_projective W m
  (asIso (uliftIntCohomologyEvaluation (chains W) m)).addCommGroupIsoToAddEquiv

/-- Degree zero. -/
def fibreEvaluationZero [ModelHypotheses] : Hco W 0 ≃+ (H W 0 →ₗ[ℤ] ℤ) :=
  (uliftCohomologyEquiv W 0).trans
    (LinearEquiv.ofBijective _ (SingularCohomologyCoverTransfer.uct_zero (TopCat.of W))).toAddEquiv

end Cohomology

def fibreCohomologyCoordinates [ModelHypotheses] (n : ℕ) : Hco W n ≃+ (Fin (fibreRank n) → ℤ) :=
  match n with
  | 0 => fibreEvaluationZero.trans (dualCoords (fibreHomologyCoordinates 0))
  | m + 1 => (fibreEvaluationEquiv m).trans (dualCoords (fibreHomologyCoordinates (m + 1)))

theorem fibreCohomologyCoordinates_evaluation [ModelHypotheses] (a : Hco W 2) (z : H W 2) :
  (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (SingularChains.singularComplex W) 1).hom a z =
  (fibreCohomologyCoordinates 2 a) ⬝ᵥ (fibreHomologyCoordinates 2 z) :=
  dualCoords_spec (fibreHomologyCoordinates 2) _ z

end Geometry.Toric.A2
