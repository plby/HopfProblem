/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.Specialization
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Lib.Geometry.Toric.A2.LocalSystem
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.CupSections
import Center.Native.CuspFibre.CupSpecialization
import Center.Native.CuspFibre.DegreeTwoSpecialization
import Center.Native.CuspFibre.InwardSpecialization
import Center.Native.CuspFibre.LowDegrees
import Lib.Topology.MappingTorus.RestrictionCohomology

/-!
# The integral specialization, conditional on the collapse formula

The exterior coordinates of the integral cohomology of the nearby torus are compatible with the
cohomological monodromy `T₀ = (M₀⁻¹)ᵗ`, and in degree zero they are the value at the origin.
Assuming the collapse formula `CF2`, the pullback along the collapse is an isomorphism of the
cohomology of the central fibre onto the monodromy invariants in every degree `0 ≤ b ≤ 4`; it
equals the specialization `j_r^* R_ε^*`. Transport along the native identification of the central
fibres gives the same statements for the native central fibre and its collapse, together with the
native degree-two collapse data.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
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
private theorem value_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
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
private theorem evaluation_pointClass (X : Type) [TopologicalSpace X] (a : Hco X 0) (x : X) :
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

private theorem exteriorSquare_transpose (B : Matrix (Fin 4) (Fin 4) ℤ) :
    LocalSystemMatrices.exteriorSquare Bᵀ = (LocalSystemMatrices.exteriorSquare B)ᵀ := by
  ext i j
  simp only [LocalSystemMatrices.exteriorSquare, Matrix.transpose_apply]
  rw [← Matrix.det_transpose]
  rfl

private theorem exteriorCube_transpose (B : Matrix (Fin 4) (Fin 4) ℤ) :
    LocalSystemMatrices.exteriorCube Bᵀ = (LocalSystemMatrices.exteriorCube B)ᵀ := by
  ext i j
  simp only [LocalSystemMatrices.exteriorCube, Matrix.transpose_apply]
  rw [← Matrix.det_transpose]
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
    rw [h, dot_mulVec_single, ← exteriorSquare_transpose]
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
    rw [h, dot_mulVec_single, ← exteriorCube_transpose]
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

/-! ### The specialization isomorphism -/

/-- In degree one the exterior coordinates of a character class are its character vector. -/
private theorem torusExteriorCoordinates_one_character (v : Fin 4 → ℤ) :
    torusExteriorCoordinates 1 ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v)) = v := by
  funext i
  have h1 := torusExteriorCoordinates_evaluation 0
    ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v))
    (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1))
  have h2 := coefficientNormalization_evaluation (TopCat.of F) 0
    ((coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 v))
    (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply] at h2
  have h3 : torusHomologyExteriorCoordinates (Fin.succ 0)
      (PeriodTorusHigherHomology.coordinateH1Equiv 4 (Pi.single i 1)) = Pi.single i 1 :=
    (PeriodTorusHigherHomology.coordinateH1Equiv 4).symm_apply_apply _
  rw [h3, dotProduct_single, mul_one] at h1
  refine h1.symm.trans (h2.symm.trans ?_)
  show evaluation (torus 4) 1 (characterClass 4 v) (PeriodTorusHigherHomology.coordinateH1 4 (Pi.single i 1)) = v i
  rw [characterClass_period]
  simp [Pi.single_apply]

/-- In degree one the pullback of `z₀a + z₁b` has exterior coordinates `(z₀, z₁, 0, 0)`. -/
private theorem pullback_one [ModelHypotheses] (z : Fin 2 → ℤ) :
    torusExteriorCoordinates 1 (Hpull collapse 1 (z 0 • baseCohomologyA + z 1 • baseCohomologyB)) =
      ![z 0, z 1, 0, 0] := by
  rw [map_add, map_zsmul, map_zsmul, baseCohomologyA_pullback, baseCohomologyB_pullback,
    map_add, map_zsmul, map_zsmul, torusExteriorCoordinates_one_character,
    torusExteriorCoordinates_one_character]
  funext i
  fin_cases i <;> simp

private theorem degree_one [ModelHypotheses] :
    Function.Injective (Hpull collapse 1) ∧
      (∀ x : Invariants 1, ∃ a : Hco W 1, torusExteriorCoordinates 1 (Hpull collapse 1 a)=x.val) := by
  obtain ⟨hinj, hsurj⟩ := baseCohomology_basis
  refine ⟨fun a a' h => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj a
    obtain ⟨z', rfl⟩ := hsurj a'
    have h' := congrArg (torusExteriorCoordinates 1) h
    simp only at h'
    rw [pullback_one, pullback_one] at h'
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    simp at e0 e1
    have hz : z = z' := by
      funext j; fin_cases j
      · exact e0
      · exact e1
    rw [hz]
  · obtain ⟨h2, h3⟩ := (mem_invariants_one x.val).mp x.2
    refine ⟨x.val 0 • baseCohomologyA + x.val 1 • baseCohomologyB, ?_⟩
    refine (pullback_one ![x.val 0, x.val 1]).trans ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm

/-- On a path-connected space a degree-zero class is determined by its value at a point, and every
integer is a value. -/
private theorem value_bijective (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (w : X) :
    Function.Bijective fun a : Hco X 0 => zeroCohomologyValue X a w := by
  have hfun : (fun a : Hco X 0 => zeroCohomologyValue X a w) =
      (fun f : Hom (TopCat.of X) 0 →ₗ[ℤ] ℤ => f (SingularHomology.pointClass w)) ∘
        (evaluation (TopCat.of X) 0) ∘ (uliftCohomologyEquiv X 0) := by
    funext a
    exact (evaluation_pointClass X a w).symm
  rw [hfun]
  refine Function.Bijective.comp ?_ ((SingularCohomologyCoverTransfer.uct_zero (TopCat.of X)).comp
    (uliftCohomologyEquiv X 0).bijective)
  have hp : (SingularHomology.connectedHomologyZeroEquiv X).symm 1 = SingularHomology.pointClass w := by
    rw [LinearEquiv.symm_apply_eq, SingularHomology.connectedHomologyZeroEquiv_pointClass]
  constructor
  · intro f g h
    have hc : f.comp (SingularHomology.connectedHomologyZeroEquiv X).symm.toLinearMap =
        g.comp (SingularHomology.connectedHomologyZeroEquiv X).symm.toLinearMap := by
      apply LinearMap.ext_ring
      show f ((SingularHomology.connectedHomologyZeroEquiv X).symm 1) =
        g ((SingularHomology.connectedHomologyZeroEquiv X).symm 1)
      rw [hp]
      exact h
    apply LinearMap.ext
    intro a
    have h1 := LinearMap.congr_fun hc (SingularHomology.connectedHomologyZeroEquiv X a)
    have e : (SingularHomology.connectedHomologyZeroEquiv X).symm
        (SingularHomology.connectedHomologyZeroEquiv X a) = a :=
      (SingularHomology.connectedHomologyZeroEquiv X).symm_apply_apply a
    calc f a = f ((SingularHomology.connectedHomologyZeroEquiv X).symm
          (SingularHomology.connectedHomologyZeroEquiv X a)) := by rw [e]
      _ = g ((SingularHomology.connectedHomologyZeroEquiv X).symm
          (SingularHomology.connectedHomologyZeroEquiv X a)) := h1
      _ = g a := by rw [e]
  · intro n
    refine ⟨n • (SingularHomology.connectedHomologyZeroEquiv X).toLinearMap, ?_⟩
    show n • SingularHomology.connectedHomologyZeroEquiv X (SingularHomology.pointClass w) = n
    rw [SingularHomology.connectedHomologyZeroEquiv_pointClass, smul_eq_mul, mul_one]

private theorem degree_zero [ModelHypotheses] :
    Function.Injective (Hpull collapse 0) ∧
      (∀ x : Invariants 0, ∃ a : Hco W 0, torusExteriorCoordinates 0 (Hpull collapse 0 a)=x.val) := by
  have hval : ∀ a : Hco W 0, torusExteriorCoordinates 0 (Hpull collapse 0 a) =
      ![zeroCohomologyValue W a (collapse 0)] := fun a => by
    rw [torusExteriorCoordinates_zero, value_pullback]
  obtain ⟨hinj, hsurj⟩ := value_bijective W (collapse 0)
  refine ⟨fun a a' h => hinj ?_, fun x => ?_⟩
  · have := congrArg (fun y => torusExteriorCoordinates 0 y 0) h
    simpa [hval] using this
  · obtain ⟨a, ha⟩ := hsurj (x.val 0)
    refine ⟨a, ?_⟩
    rw [hval]
    funext i
    fin_cases i
    exact ha

/-- The pullback along the collapse in degree `b`, with values in the monodromy invariants. -/
private def specializationMap [ModelHypotheses] (b : Fin 5) : Hco W b.val →+ Invariants b where
  toFun a := ⟨torusExteriorCoordinates b (Hpull collapse b.val a), by
    show monodromy b *ᵥ _ = _
    rw [← torusExteriorCoordinates_monodromy, collapse_monodromy_fixed]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a a' := Subtype.ext (by simp)

private theorem specialization_bijective [ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) :
    Function.Bijective (specializationMap b) := by
  have key : Function.Injective (Hpull collapse b.val) ∧
      (∀ x : Invariants b, ∃ a : Hco W b.val, torusExteriorCoordinates b (Hpull collapse b.val a)=x.val) := by
    fin_cases b
    · exact degree_zero
    · exact degree_one
    · exact collapse_pullback_two_range hCF2
    · exact higher_pullback_bijective hCF2 3 (Or.inl rfl)
    · exact higher_pullback_bijective hCF2 4 (Or.inr rfl)
  refine ⟨fun a a' h => key.1 ((torusExteriorCoordinates b).injective
    (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨a, ha⟩ := key.2 x
  exact ⟨a, Subtype.ext ha⟩

/-- Under the collapse formula, the specialization isomorphism of the cohomology of the central
fibre with the monodromy invariants, in every degree. -/
def specializationIso [ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) : Hco W b.val ≃+ Invariants b :=
  AddEquiv.ofBijective (specializationMap b) (specialization_bijective hCF2 b)

/-- The specialization isomorphism is the pullback along the collapse. -/
theorem specializationIso_eq_pullback [ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) (a : Hco W b.val) :
    (specializationIso hCF2 b a).val=torusExteriorCoordinates b (Hpull collapse b.val a) :=
  rfl

/-- In degree two the specialization is the transpose of the collapse matrix. -/
theorem specialization_dual_matrix [ModelHypotheses] (hCF2 : CollapseFormula) (a : Hco W 2) :
    (specializationIso hCF2 2 a).val=
      let z : Fin 4 → ℤ := fibreCohomologyCoordinates 2 a
      ![z 0,-z 2,-z 1-z 2,z 2+z 3,z 2,0] :=
  collapse_pullback_two hCF2 a

end Geometry.Toric.A2

namespace Center.Native.CuspFibre
open _root_.Center.Native.CuspFibre

/-- The collapse formula for the model of the native central fibre. -/
abbrev NativeCollapseFormula : Prop := letI := nativeModelHypotheses; Geometry.Toric.A2.CollapseFormula

/-- The native degree-two collapse data: the native collapse, the model homology coordinates
transported along the native identification of the central fibres, and the collapse formula. -/
def nativeDegreeTwoCollapse (hCF2 : NativeCollapseFormula) : DegreeTwoCollapse :=
  letI := nativeModelHypotheses
  { collapse := nativeCollapse
    homologyCoordinates := (SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm.trans
      (Geometry.Toric.A2.fibreHomologyCoordinates 2)
    firstHomology_projective := Module.Projective.of_equiv
      ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 1).symm.trans
        (Geometry.Toric.A2.fibreHomologyCoordinates 1)).symm
    collapse_formula := fun x => by
      show Geometry.Toric.A2.fibreHomologyCoordinates 2
        ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
          (SingularMayerVietoris.singularHomologyMap
            ((nativeFibreEquiv : C(Geometry.Toric.A2.W, W)).comp Geometry.Toric.A2.collapse) 2 x)) = _
      rw [SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply,
        ← SingularHomology.homeomorphHomologyEquiv_apply, LinearEquiv.symm_apply_apply]
      exact hCF2 x }

/-- The native degree-two collapse data use the native collapse. -/
theorem nativeDegreeTwoCollapse_map (hCF2 : NativeCollapseFormula) :
    (nativeDegreeTwoCollapse hCF2).collapse=nativeCollapse :=
  rfl

/-- Pullback along a homeomorphism, as an isomorphism of integral cohomology. -/
private def pullbackEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) : Geometry.Toric.A2.Hco Y n ≃+ Geometry.Toric.A2.Hco X n where
  toFun := Geometry.Toric.A2.Hpull (e : C(X, Y)) n
  invFun := Geometry.Toric.A2.Hpull (e.symm : C(Y, X)) n
  left_inv a := by
    show (Geometry.Toric.A2.Hpull (e.symm : C(Y, X)) n).comp
      (Geometry.Toric.A2.Hpull (e : C(X, Y)) n) a = a
    unfold Geometry.Toric.A2.Hpull
    rw [← AddCommGrpCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      ← AlgebraicTopology.SingularCochains.pullback_comp]
    have : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [this, AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
    rfl
  right_inv a := by
    show (Geometry.Toric.A2.Hpull (e : C(X, Y)) n).comp
      (Geometry.Toric.A2.Hpull (e.symm : C(Y, X)) n) a = a
    unfold Geometry.Toric.A2.Hpull
    rw [← AddCommGrpCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      ← AlgebraicTopology.SingularCochains.pullback_comp]
    have : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [this, AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
    rfl
  map_add' := map_add _

private theorem monodromy_eq (b : Fin 5) :
    (Geometry.Toric.A2.monodromy b : Matrix (Fin (exteriorRank b)) (Fin (exteriorRank b)) ℤ) =
      monodromy b := by
  have hT : Geometry.Toric.A2.T0 = T₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  fin_cases b
  · rfl
  · exact hT
  · show LocalSystemMatrices.exteriorSquare Geometry.Toric.A2.T0 = LocalSystemMatrices.exteriorSquare T₀
    rw [hT]
  · show LocalSystemMatrices.exteriorCube Geometry.Toric.A2.T0 = LocalSystemMatrices.exteriorCube T₀
    rw [hT]
  · show !![Geometry.Toric.A2.T0.det] = !![T₀.det]
    rw [hT]

/-- The model and native monodromy-invariant lattices coincide. -/
private def invariantsTransfer (b : Fin 5) : Geometry.Toric.A2.Invariants b ≃+ Invariants b where
  toFun x := ⟨x.val, (mem_Invariants_iff b _).mpr (by rw [← monodromy_eq]; exact x.2)⟩
  invFun x := ⟨x.val, by
    show Geometry.Toric.A2.monodromy b *ᵥ _ = _
    rw [monodromy_eq]; exact (mem_Invariants_iff b _).mp x.2⟩
  left_inv x := rfl
  right_inv x := rfl
  map_add' x y := rfl

/-- The native specialization isomorphism, conditional on the collapse formula. -/
def nativeSpecialization (hCF2 : NativeCollapseFormula) (b : Fin 5) : Cohomology b.val ≃+ Invariants b :=
  letI := nativeModelHypotheses
  ((pullbackEquiv nativeFibreEquiv b.val).trans (Geometry.Toric.A2.specializationIso hCF2 b)).trans
    (invariantsTransfer b)

/-- The native specialization is the pullback along the native collapse. -/
theorem nativeSpecialization_pullback (hCF2 : NativeCollapseFormula) (b : Fin 5) (a : Cohomology b.val) :
    (nativeSpecialization hCF2 b a).val=
      _root_.Geometry.Toric.A2.torusExteriorCoordinates b (_root_.Geometry.Toric.A2.Hpull nativeCollapse b.val a) := by
  have := nativeModelHypotheses
  show Geometry.Toric.A2.torusExteriorCoordinates b (Geometry.Toric.A2.Hpull Geometry.Toric.A2.collapse b.val
    (Geometry.Toric.A2.Hpull (nativeFibreEquiv : C(Geometry.Toric.A2.W, W)) b.val a)) = _
  congr 1
  show _ = Geometry.Toric.A2.Hpull ((nativeFibreEquiv : C(Geometry.Toric.A2.W, W)).comp
    Geometry.Toric.A2.collapse) b.val a
  unfold Geometry.Toric.A2.Hpull
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The native degree-two homology coordinates are the model coordinates. -/
theorem nativeDegreeTwoCollapse_coordinates (hCF2 : NativeCollapseFormula)
    (a : _root_.Geometry.Toric.A2.H _root_.Geometry.Toric.A2.W 2) :
    letI := nativeModelHypotheses
    (nativeDegreeTwoCollapse hCF2).homologyCoordinates
      (_root_.Geometry.Toric.A2.Hmap (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W,W)) 2 a)=
      _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2 a := by
  have := nativeModelHypotheses
  show Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2 a)) = _
  rw [LinearEquiv.symm_apply_apply]

end Center.Native.CuspFibre
