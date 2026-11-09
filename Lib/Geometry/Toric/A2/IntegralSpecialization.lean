/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.HomologySurjectivity
import Lib.Geometry.Toric.A2.LocalSystem
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Specialization
import Lib.LinearAlgebra.ExteriorPower.RankFourShear
import Lib.Topology.MappingTorus.RestrictionCohomology
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison

/-!
# Integral coordinates of the nearby torus and the specialization

The homology of the nearby torus `F = (S¹)⁴` has the exterior coordinates: the augmentation in
degree zero, the period loops in degree one, the exterior square and cube coordinates in degrees
two and three, and the top class in degree four. Its integral cohomology has the dual coordinates
through the universal coefficient evaluation.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### Homology coordinates -/

/-- The exterior coordinates of the homology of the nearby torus in degrees `0` to `4`. -/
def torusHomologyExteriorCoordinates (b : Fin 5) : H F b.1 ≃ₗ[ℤ] (Fin (exteriorRank b) → ℤ) :=
  match b with
  | ⟨0, _⟩ => (SingularHomology.connectedHomologyZeroEquiv F).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
  | ⟨1, _⟩ => (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm
  | ⟨2, _⟩ => PeriodTorusHigherHomology.coordinateTorusH2Coordinates
  | ⟨3, _⟩ => PeriodTorusHigherHomology.coordinateTorusH3Coordinates
  | ⟨4, _⟩ => PeriodTorusHigherHomology.productTorusHomologyEquiv 4 4
  | ⟨n+5, h⟩ => absurd h (by omega)

theorem torusHomologyExteriorCoordinates_one :
  torusHomologyExteriorCoordinates 1 = (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm := rfl
theorem torusHomologyExteriorCoordinates_two :
  torusHomologyExteriorCoordinates 2 = PeriodTorusHigherHomology.coordinateTorusH2Coordinates := rfl
theorem torusHomologyExteriorCoordinates_three :
  torusHomologyExteriorCoordinates 3 = PeriodTorusHigherHomology.coordinateTorusH3Coordinates := rfl
theorem torusHomologyExteriorCoordinates_four :
  torusHomologyExteriorCoordinates 4 (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1] := by
  show PeriodTorusHigherHomology.productTorusHomologyEquiv 4 4 (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1]
  rw [PeriodTorusHigherHomology.productTorusHomologyEquiv_topClass]
  funext i
  fin_cases i
  rfl

/-! ### Cohomology coordinates -/

section Cohomology

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

theorem torusHomology_projective (m : ℕ) : Module.Projective ℤ ((chains F).homology m) :=
  Module.Projective.of_equiv (PeriodTorusHigherHomology.productTorusHomologyEquiv 4 m).symm

/-- The Kronecker evaluation of the nearby torus in positive degrees, an isomorphism. -/
def torusEvaluationEquiv (m : ℕ) : Hco F (m + 1) ≃+ (H F (m + 1) →ₗ[ℤ] ℤ) :=
  haveI := torusHomology_projective m
  haveI := singularUliftIntCohomologyEvaluation_isIso_of_projective F m
  (asIso (uliftIntCohomologyEvaluation (chains F) m)).addCommGroupIsoToAddEquiv

/-- Degree zero. -/
def torusEvaluationZero : Hco F 0 ≃+ (H F 0 →ₗ[ℤ] ℤ) :=
  (uliftCohomologyEquiv F 0).trans
    (LinearEquiv.ofBijective _ (SingularCohomologyCoverTransfer.uct_zero (TopCat.of F))).toAddEquiv

end Cohomology

/-- The exterior coordinates of the integral cohomology of the nearby torus: the dual coordinates
of the homology coordinates through the universal coefficient evaluation. -/
def torusExteriorCoordinates (b : Fin 5) : Hco F b.1 ≃+ (Fin (exteriorRank b) → ℤ) :=
  match b with
  | ⟨0, _⟩ => torusEvaluationZero.trans (dualCoords (torusHomologyExteriorCoordinates 0))
  | ⟨m+1, h⟩ => (torusEvaluationEquiv m).trans (dualCoords (torusHomologyExteriorCoordinates ⟨m+1, h⟩))

theorem torusExteriorCoordinates_evaluation (n : Fin 4) (a : Hco F (n.1+1)) (z : H F (n.1+1)) :
  (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (SingularChains.singularComplex F) n.1).hom a z =
    torusExteriorCoordinates n.succ a ⬝ᵥ torusHomologyExteriorCoordinates n.succ z := by
  fin_cases n <;> exact dualCoords_spec _ _ z

/-! ### Minors and transposition -/

/-- Minors commute with transposition. -/
theorem _root_.LocalSystemMatrices.exteriorSquare_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (LocalSystemMatrices.exteriorSquare A)ᵀ = LocalSystemMatrices.exteriorSquare Aᵀ := by
  ext i j
  change (A.submatrix (LocalSystemMatrices.pairIndices j) (LocalSystemMatrices.pairIndices i)).det =
    (Aᵀ.submatrix (LocalSystemMatrices.pairIndices i) (LocalSystemMatrices.pairIndices j)).det
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

/-- Order-three minors commute with transposition. -/
theorem _root_.LocalSystemMatrices.exteriorCube_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (LocalSystemMatrices.exteriorCube A)ᵀ = LocalSystemMatrices.exteriorCube Aᵀ := by
  ext i j
  change (A.submatrix (LocalSystemMatrices.tripleIndices j) (LocalSystemMatrices.tripleIndices i)).det =
    (Aᵀ.submatrix (LocalSystemMatrices.tripleIndices i) (LocalSystemMatrices.tripleIndices j)).det
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]

section MonodromyCoordinates
open _root_.SingularIntegralCohomology CochainCocycle

/-! ### Degree-zero values -/

private theorem iso_inv_cocycleClass (X : Type) [TopologicalSpace X]
    (φ : Cocycle (AlgebraicTopology.SingularCochains.complex X Zcoeff) 0) :
    ((AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0).hom
      ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom
        (cocycleClass _ 0 φ)) = φ.1 := by
  have h1 : cocycleClass (AlgebraicTopology.SingularCochains.complex X Zcoeff) 0 φ =
      (CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).hom.hom
      (((AlgebraicTopology.SingularCochains.complex X Zcoeff).sc 0).abCyclesIso.inv.hom
        (ofCocycle _ 0 φ)) := rfl
  have h2 : ∀ y, (CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom
      ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).hom.hom y) = y :=
    fun y => congrArg (fun f => AddCommGrpCat.Hom.hom f y)
      (CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).hom_inv_id
  rw [h1]
  exact (congrArg (fun y => ((AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0).hom y)
    (h2 _)).trans
    (((AlgebraicTopology.SingularCochains.complex X Zcoeff).sc 0).abCyclesIso_inv_apply_iCycles _)

/-- The value at a point of the class of a degree-zero cocycle is the value of the cocycle. -/
private theorem value_cocycleClass (X : Type) [TopologicalSpace X]
    (φ : Cocycle (AlgebraicTopology.SingularCochains.complex X Zcoeff) 0) (x : X) :
    zeroCohomologyValue X (cocycleClass _ 0 φ) x =
      (TopCat.SingularCochainSheaf.zeroCochainEvaluate X Zcoeff φ.1 x).down := by
  unfold zeroCohomologyValue
  rw [iso_inv_cocycleClass]

/-- The value at a point of a pulled-back degree-zero class is the value at the image point. -/
theorem value_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (b : Hco Y 0) (x : X) :
    zeroCohomologyValue X (Hpull f 0 b) x = zeroCohomologyValue Y b (f x) := by
  obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ 0 b
  have h : Hpull f 0 (cocycleClass _ 0 ψ) =
      cocycleClass _ 0 (mapCocycle 0 (AlgebraicTopology.SingularCochains.pullback Zcoeff f) ψ) :=
    cohomologyHom_cocycleClass 0 _ ψ
  rw [h, value_cocycleClass, value_cocycleClass, mapCocycle_val]
  exact congrArg ULift.down
    (congrFun (TopCat.SingularCochainSheaf.zeroCochainEvaluate_pullback Zcoeff f ψ.1) x)

private theorem pointClass_eq (X : Type) [TopologicalSpace X] (x : X) :
    SingularHomology.pointClass x = HomologicalComplex.ChainCycleLift.cycleClass
      (AlgebraicTopology.SingularCochains.chains X) 0
      ⟨(SingularHomology.pointCycle x).1, (SingularHomology.pointCycle x).2⟩ := rfl

private theorem ulift_cocycleClass (X : Type) [TopologicalSpace X]
    (φ : Cocycle (AlgebraicTopology.SingularCochains.complex X Zcoeff) 0) :
    uliftCohomologyEquiv X 0 (cocycleClass _ 0 φ) =
      cocycleClass _ 0 (mapCocycle 0 ((NatIso.mapHomologicalComplex uliftDualIso (ComplexShape.down ℕ).symm).app
        ((HomologicalComplex.opFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ)).obj
          (Opposite.op (AlgebraicTopology.SingularCochains.chains X)))).hom φ) :=
  cohomologyHom_cocycleClass 0 _ φ

/-- Evaluation on a point class is the value at the point. -/
theorem evaluation_pointClass (X : Type) [TopologicalSpace X] (a : Hco X 0) (x : X) :
    evaluation (TopCat.of X) 0 (uliftCohomologyEquiv X 0 a) (SingularHomology.pointClass x) =
      zeroCohomologyValue X a x := by
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ 0 a
  rw [value_cocycleClass, ulift_cocycleClass, pointClass_eq]
  erw [evaluation_cocycleClass]
  rfl

/-- In degree zero the exterior coordinate of a class of the nearby torus is its value at the
origin. -/
theorem torusExteriorCoordinates_zero (a : Hco F 0) :
    torusExteriorCoordinates 0 a=![zeroCohomologyValue F a 0] := by
  funext i
  fin_cases i
  have hp : (torusHomologyExteriorCoordinates 0).symm (Pi.single 0 1) = SingularHomology.pointClass (0 : F) := by
    apply (torusHomologyExteriorCoordinates 0).injective
    rw [LinearEquiv.apply_symm_apply]
    show _ = (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm
      (SingularHomology.connectedHomologyZeroEquiv F (SingularHomology.pointClass (0 : F)))
    rw [SingularHomology.connectedHomologyZeroEquiv_pointClass]
    funext j
    fin_cases j
    rfl
  show evaluation (TopCat.of F) 0 (uliftCohomologyEquiv F 0 a)
    ((torusHomologyExteriorCoordinates 0).symm (Pi.single 0 1)) = _
  rw [hp, evaluation_pointClass]
  rfl

/-! ### The monodromy in exterior coordinates -/

/-- Evaluation is natural for the pullback along a self-map of the nearby torus. -/
private theorem evaluation_torus_pullback (f : C(F,F)) (n : ℕ) (a : Hco F (n+1)) (z : H F (n+1)) :
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (SingularChains.singularComplex F) n).hom (Hpull f (n+1) a) z =
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (SingularChains.singularComplex F) n).hom a (Hmap f (n+1) z) := by
  have h := ConcreteCategory.congr_hom
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation_natural
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)) n) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact LinearMap.congr_fun h z

/-- A coordinate of a pullback is the dot product with the coordinates of the pushed-forward basis
cycle. -/
private theorem pullback_coordinate (n : Fin 4) (f : C(F,F)) (a : Hco F (n.val+1))
    (i : Fin (exteriorRank n.succ)) :
    torusExteriorCoordinates n.succ (Hpull f (n.val+1) a) i =
      torusExteriorCoordinates n.succ a ⬝ᵥ torusHomologyExteriorCoordinates n.succ
        (Hmap f (n.val+1) ((torusHomologyExteriorCoordinates n.succ).symm (Pi.single i 1))) := by
  have h1 := torusExteriorCoordinates_evaluation n (Hpull f (n.val+1) a)
    ((torusHomologyExteriorCoordinates n.succ).symm (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h1
  rw [← h1, evaluation_torus_pullback, torusExteriorCoordinates_evaluation]

private theorem dot_mulVec_single {k : ℕ} (v : Fin k → ℤ) (M : Matrix (Fin k) (Fin k) ℤ) (i : Fin k) :
    v ⬝ᵥ (M *ᵥ Pi.single i 1) = (Mᵀ *ᵥ v) i := by
  rw [Matrix.mulVec_single_one, Matrix.mulVec, dotProduct_comm]
  rfl

private theorem det_M0inv : M0inv.det = 1 := by
  simp [M0inv, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- The exterior coordinates intertwine the pullback along `M₀⁻¹` with the monodromy matrices. -/
theorem torusExteriorCoordinates_monodromy (b : Fin 5) (a : Hco F b.val) :
    torusExteriorCoordinates b (Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) b.val a)=
      monodromy b *ᵥ torusExteriorCoordinates b a := by
  fin_cases b
  · show torusExteriorCoordinates 0 (Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) 0 a) =
      (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ torusExteriorCoordinates 0 a
    rw [Matrix.one_mulVec, torusExteriorCoordinates_zero, torusExteriorCoordinates_zero, value_pullback]
    congr 3
    funext j
    simp [PeriodTorusHigherHomology.torusMatrixMap_apply]
  · funext i
    refine (pullback_coordinate 0 (PeriodTorusHigherHomology.torusMatrixMap M0inv) a i).trans ?_
    have h : torusHomologyExteriorCoordinates (Fin.succ 0)
        (Hmap (PeriodTorusHigherHomology.torusMatrixMap M0inv) (((0 : Fin 4) : ℕ)+1)
          ((torusHomologyExteriorCoordinates (Fin.succ 0)).symm (Pi.single i 1))) =
        M0inv *ᵥ Pi.single i 1 := by
      show (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm
        (SingularChains.inducedHomology (PeriodTorusHigherHomology.torusMatrixMap M0inv)
          (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single i 1))) = _
      rw [PeriodTorusHigherHomology.coordinateH1_matrix_natural]
      exact (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm_apply_apply _
    rw [h, dot_mulVec_single]
    rfl
  · funext i
    refine (pullback_coordinate 1 (PeriodTorusHigherHomology.torusMatrixMap M0inv) a i).trans ?_
    have h : torusHomologyExteriorCoordinates (Fin.succ 1)
        (Hmap (PeriodTorusHigherHomology.torusMatrixMap M0inv) (((1 : Fin 4) : ℕ)+1)
          ((torusHomologyExteriorCoordinates (Fin.succ 1)).symm (Pi.single i 1))) =
        LocalSystemMatrices.exteriorSquare M0inv *ᵥ Pi.single i 1 := by
      show PeriodTorusHigherHomology.coordinateTorusH2Coordinates
        (Hmap (PeriodTorusHigherHomology.torusMatrixMap M0inv) 2
          (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1))) = _
      rw [PeriodTorusHigherHomology.coordinateTorusH2Coordinates_matrix, LinearEquiv.apply_symm_apply]
    rw [h, dot_mulVec_single, LocalSystemMatrices.exteriorSquare_transpose]
    rfl
  · funext i
    refine (pullback_coordinate 2 (PeriodTorusHigherHomology.torusMatrixMap M0inv) a i).trans ?_
    have h : torusHomologyExteriorCoordinates (Fin.succ 2)
        (Hmap (PeriodTorusHigherHomology.torusMatrixMap M0inv) (((2 : Fin 4) : ℕ)+1)
          ((torusHomologyExteriorCoordinates (Fin.succ 2)).symm (Pi.single i 1))) =
        LocalSystemMatrices.exteriorCube M0inv *ᵥ Pi.single i 1 := by
      show PeriodTorusHigherHomology.coordinateTorusH3Coordinates
        (Hmap (PeriodTorusHigherHomology.torusMatrixMap M0inv) 3
          (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1))) = _
      rw [PeriodTorusHigherHomology.coordinateTorusH3Coordinates_matrix, LinearEquiv.apply_symm_apply]
    rw [h, dot_mulVec_single, LocalSystemMatrices.exteriorCube_transpose]
    rfl
  · have hfix : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) 4 a = a := by
      apply (coefficientNormalization (TopCat.of F) 4).injective
      have hp := coefficientEquiv_pullback ULift.ringEquiv (TopCat.ofHom
        (PeriodTorusHigherHomology.torusMatrixMap M0inv)) 4 a
      refine hp.trans ?_
      obtain ⟨c, hc⟩ := MappingTorusCohomology.topClass_span 4 (coefficientNormalization (TopCat.of F) 4 a)
      show pullback (torusMap M0inv) 4 (coefficientNormalization (TopCat.of F) 4 a) = _
      rw [hc, map_zsmul, MappingTorusCohomology.pullback_topClass 4 M0inv det_M0inv]
    show torusExteriorCoordinates 4 (Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) 4 a) =
      !![T0.det] *ᵥ torusExteriorCoordinates 4 a
    rw [hfix, det_T0]
    funext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]

end MonodromyCoordinates

end Geometry.Toric.A2
