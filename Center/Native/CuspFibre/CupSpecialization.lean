/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.DegreeTwoSpecialization
import Center.Native.CuspFibre.InwardSpecialization
import Center.Native.CuspFibre.LowDegrees
import Lib.RingTheory.GradedAlgebra.Surjectivity

/-!
# The collapse in degrees three and four by cup products

Assume the collapse formula `CF2`. The classes `a, b ∈ H¹(W)` and `C, D ∈ H²(W)` pull back to
`γ, u, uw, γδ`, so by naturality of cup products `c^*(aC) = γuw`, `c^*(bD) = uγδ = -γuδ` and
`c^*(DC) = γδuw = γuwδ`, computed with the ordered character products of the torus. These span
the monodromy invariants in degrees three and four, and the central cohomology there is free of the
same ranks, so the pullback along the collapse is an isomorphism onto the invariants.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-! ### Exterior coordinates of ordered cup products on the nearby torus -/

private theorem coordinateTorusH2Coordinates_symm_single (i : Fin 6) :
    PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1) =
      PeriodTorusHigherHomology.coordinateTorusWedgeTwo (exteriorPower.ιMulti ℤ 2
        (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.pairIndices i)) := by
  apply PeriodTorusHigherHomology.coordinateTorusH2Coordinates.injective
  rw [LinearEquiv.apply_symm_apply, ← PeriodTorusHigherHomologyExterior.squareBasis_apply]
  show _ = PeriodTorusHigherHomologyExterior.squareCoordinates
    (PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv
      (PeriodTorusHigherHomology.coordinateTorusWedgeTwo _))
  rw [PeriodTorusHigherHomology.coordinateTorusH2ExteriorEquiv_wedge]
  classical
  funext j
  rw [PeriodTorusHigherHomologyExterior.squareCoordinates, Module.Basis.equivFun_self,
    Pi.single_apply]
  simp only [eq_comm]

private theorem coordinateTorusH3Coordinates_symm_single (i : Fin 4) :
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1) =
      PeriodTorusHigherHomology.coordinateTorusWedgeThree (exteriorPower.ιMulti ℤ 3
        (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.tripleIndices i)) := by
  apply PeriodTorusHigherHomology.coordinateTorusH3Coordinates.injective
  rw [LinearEquiv.apply_symm_apply, ← PeriodTorusHigherHomologyExterior.cubeBasis_apply]
  show _ = PeriodTorusHigherHomologyExterior.cubeCoordinates
    (PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv
      (PeriodTorusHigherHomology.coordinateTorusWedgeThree _))
  rw [PeriodTorusHigherHomology.coordinateTorusH3ExteriorEquiv_wedge]
  classical
  funext j
  rw [PeriodTorusHigherHomologyExterior.cubeCoordinates, Module.Basis.equivFun_self,
    Pi.single_apply]
  simp only [eq_comm]

/-- The `i`-th degree-two exterior coordinate of an ordered character product. -/
private theorem torusExteriorCoordinates_two_orderedCup (v : Fin 2 → (Fin 4 → ℤ)) (i : Fin 6) :
    torusExteriorCoordinates 2 ((coefficientNormalization (TopCat.of F) 2).symm (orderedCup 4 2 v)) i =
      Matrix.det (fun a b => ∑ j, v a j *
        (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.pairIndices i) b j) := by
  have h1 := torusExteriorCoordinates_evaluation 1
    ((coefficientNormalization (TopCat.of F) 2).symm (orderedCup 4 2 v))
    (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1))
  have h2 := coefficientNormalization_evaluation (TopCat.of F) 1
    ((coefficientNormalization (TopCat.of F) 2).symm (orderedCup 4 2 v))
    (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply] at h2
  have h3 : torusExteriorCoordinates 2 ((coefficientNormalization (TopCat.of F) 2).symm
      (orderedCup 4 2 v)) i =
      evaluation (TopCat.of F) 2 (orderedCup 4 2 v)
        (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1)) := by
    rw [h2]
    refine Eq.trans ?_ h1.symm
    show _ = _ ⬝ᵥ PeriodTorusHigherHomology.coordinateTorusH2Coordinates
      (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one]
    rfl
  rw [h3, coordinateTorusH2Coordinates_symm_single]
  exact wedgeTwo_period v _

/-- The `i`-th degree-three exterior coordinate of an ordered character product. -/
private theorem torusExteriorCoordinates_three_orderedCup (v : Fin 3 → (Fin 4 → ℤ)) (i : Fin 4) :
    torusExteriorCoordinates 3 ((coefficientNormalization (TopCat.of F) 3).symm (orderedCup 4 3 v)) i =
      Matrix.det (fun a b => ∑ j, v a j *
        (PeriodTorusHigherHomologyExterior.latticeBasis ∘ LocalSystemMatrices.tripleIndices i) b j) := by
  have h1 := torusExteriorCoordinates_evaluation 2
    ((coefficientNormalization (TopCat.of F) 3).symm (orderedCup 4 3 v))
    (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1))
  have h2 := coefficientNormalization_evaluation (TopCat.of F) 2
    ((coefficientNormalization (TopCat.of F) 3).symm (orderedCup 4 3 v))
    (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply] at h2
  have h3 : torusExteriorCoordinates 3 ((coefficientNormalization (TopCat.of F) 3).symm
      (orderedCup 4 3 v)) i =
      evaluation (TopCat.of F) 3 (orderedCup 4 3 v)
        (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1)) := by
    rw [h2]
    refine Eq.trans ?_ h1.symm
    show _ = _ ⬝ᵥ PeriodTorusHigherHomology.coordinateTorusH3Coordinates
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one]
    rfl
  rw [h3, coordinateTorusH3Coordinates_symm_single]
  exact wedgeThree_period v _

/-- The top exterior coordinate of an ordered character product is its determinant. -/
private theorem torusExteriorCoordinates_four_orderedCup (v : Fin 4 → (Fin 4 → ℤ)) :
    torusExteriorCoordinates 4 ((coefficientNormalization (TopCat.of F) 4).symm (orderedCup 4 4 v)) =
      ![Matrix.det (Matrix.of v)] := by
  have h1 := torusExteriorCoordinates_evaluation 3
    ((coefficientNormalization (TopCat.of F) 4).symm (orderedCup 4 4 v))
    (PeriodTorusHigherHomology.productTorusTopClass 4)
  have h2 := coefficientNormalization_evaluation (TopCat.of F) 3
    ((coefficientNormalization (TopCat.of F) 4).symm (orderedCup 4 4 v))
    (PeriodTorusHigherHomology.productTorusTopClass 4)
  rw [LinearEquiv.apply_symm_apply] at h2
  have h4 : torusHomologyExteriorCoordinates (Fin.succ 3)
      (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1] :=
    torusHomologyExteriorCoordinates_four
  rw [h4] at h1
  funext i
  fin_cases i
  have h5 := orderedCup_top_period 4 v
  show torusExteriorCoordinates 4 _ 0 = Matrix.det (Matrix.of v)
  rw [← h5, h2]
  refine Eq.trans ?_ h1.symm
  simp only [dotProduct, Matrix.cons_val_fin_one, mul_one]
  exact (Fin.sum_univ_one _).symm

/-- The cup product of ordered character products is the ordered product of the concatenation. -/
private theorem cup_orderedCup {p q : ℕ} (v : Fin p → (Fin 4 → ℤ)) (w : Fin q → (Fin 4 → ℤ)) :
    cup (torus 4) p q (orderedCup 4 p v) (orderedCup 4 q w) = orderedCup 4 (p+q) (Fin.append v w) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus 4) k) (p+q)
  rw [orderedCup_total, ← gradedRing_mul, ← DirectSum.of_mul_of, orderedCup_total, orderedCup_total]
  have hcomp : (fun j => DirectSum.of (fun k => Coh (torus 4) k) 1 (characterClass 4 (Fin.append v w j))) =
      Fin.append (fun j => DirectSum.of (fun k => Coh (torus 4) k) 1 (characterClass 4 (v j)))
        (fun j => DirectSum.of (fun k => Coh (torus 4) k) 1 (characterClass 4 (w j))) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [hcomp, List.ofFn_fin_append, List.prod_append]

/-- A character class is the ordered product of one character. -/
private theorem characterClass_eq_orderedCup (x : Fin 4 → ℤ) :
    characterClass 4 x = orderedCup 4 1 ![x] := by
  apply DirectSum.of_injective (β := fun k => Coh (torus 4) k) 1
  rw [orderedCup_total]
  simp

private theorem det_two (M : Fin 2 → Fin 2 → ℤ) :
    Matrix.det M = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private theorem det_three (M : Fin 3 → Fin 3 → ℤ) :
    Matrix.det M = M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
      M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 :=
  Matrix.det_fin_three M

private theorem basis_entry (v : Fin 4 → ℤ) (k : Fin 4) :
    ∑ j, v j * (PeriodTorusHigherHomologyExterior.latticeBasis k) j = v k := by
  simp [PeriodTorusHigherHomologyExterior.latticeBasis, Pi.single_apply]

/-- Pullback along the collapse respects the coefficient-normalized cup product. -/
private theorem hpull_cup [ModelHypotheses] (p q : ℕ) (a : Hco W p) (b : Hco W q) :
    Hpull collapse (p+q) (coefficientCup ULift.ringEquiv (TopCat.of W) p q a b) =
      coefficientCup ULift.ringEquiv (TopCat.of F) p q (Hpull collapse p a) (Hpull collapse q b) :=
  coefficientPullback_cup ULift.ringEquiv (TopCat.ofHom collapse) p q a b

/-- The normalized cup product of normalized integral classes. -/
private theorem coefficientCup_normalization (X : TopCat.{0}) (p q : ℕ) (x : Coh X p) (y : Coh X q) :
    coefficientCup ULift.ringEquiv X p q ((coefficientNormalization X p).symm x)
      ((coefficientNormalization X q).symm y) =
      (coefficientNormalization X (p+q)).symm (cup X p q x y) := by
  unfold coefficientCup
  rw [show coefficientEquiv ULift.ringEquiv X p ((coefficientNormalization X p).symm x) = x from
      (coefficientNormalization X p).apply_symm_apply x,
    show coefficientEquiv ULift.ringEquiv X q ((coefficientNormalization X q).symm y) = y from
      (coefficientNormalization X q).apply_symm_apply y]
  rfl

private theorem hpull_A [ModelHypotheses] : Hpull collapse 1 baseCohomologyA =
    (coefficientNormalization (TopCat.of F) 1).symm (orderedCup 4 1 ![![1,0,0,0]]) := by
  rw [baseCohomologyA_pullback, characterClass_eq_orderedCup]

private theorem hpull_B [ModelHypotheses] : Hpull collapse 1 baseCohomologyB =
    (coefficientNormalization (TopCat.of F) 1).symm (orderedCup 4 1 ![![0,1,0,0]]) := by
  rw [baseCohomologyB_pullback, characterClass_eq_orderedCup]

private theorem hpull_C [ModelHypotheses] (hCF2 : CollapseFormula) : Hpull collapse 2 degreeTwoClassC =
    (coefficientNormalization (TopCat.of F) 2).symm (orderedCup 4 2 ![![0,1,0,0],![0,0,1,0]]) := by
  apply (torusExteriorCoordinates 2).injective
  rw [degreeTwoClassC_pullback hCF2]
  funext i
  rw [torusExteriorCoordinates_two_orderedCup]
  rw [det_two]
  fin_cases i <;> simp [LocalSystemMatrices.pairIndices, basis_entry]

private theorem hpull_D [ModelHypotheses] (hCF2 : CollapseFormula) : Hpull collapse 2 degreeTwoClassD =
    (coefficientNormalization (TopCat.of F) 2).symm (orderedCup 4 2 ![![1,0,0,0],![0,0,0,1]]) := by
  apply (torusExteriorCoordinates 2).injective
  rw [degreeTwoClassD_pullback hCF2]
  funext i
  rw [torusExteriorCoordinates_two_orderedCup]
  rw [det_two]
  fin_cases i <;> simp [LocalSystemMatrices.pairIndices, basis_entry]

/-! ### The cup classes and their pullbacks -/

/-- The degree-three class `aC`. -/
def cupAC [ModelHypotheses] : Hco W 3 :=
  coefficientCup ULift.ringEquiv (TopCat.of W) 1 2 baseCohomologyA degreeTwoClassC

/-- The degree-three class `bD`. -/
def cupBD [ModelHypotheses] : Hco W 3 :=
  coefficientCup ULift.ringEquiv (TopCat.of W) 1 2 baseCohomologyB degreeTwoClassD

/-- The degree-four class `DC`. -/
def cupDC [ModelHypotheses] : Hco W 4 :=
  coefficientCup ULift.ringEquiv (TopCat.of W) 2 2 degreeTwoClassD degreeTwoClassC

/-- Under the collapse formula `aC` pulls back to `γuw`. -/
theorem cupAC_pullback [ModelHypotheses] (hCF2 : CollapseFormula) :
    torusExteriorCoordinates 3 (Hpull collapse 3 cupAC)=![1,0,0,0] := by
  have h : Hpull collapse 3 cupAC = (coefficientNormalization (TopCat.of F) 3).symm
      (orderedCup 4 3 ![![1,0,0,0],![0,1,0,0],![0,0,1,0]]) := by
    refine (hpull_cup 1 2 _ _).trans ?_
    rw [hpull_A, hpull_C hCF2, coefficientCup_normalization, cup_orderedCup]
    congr 2
  rw [h]
  funext i
  rw [torusExteriorCoordinates_three_orderedCup, det_three]
  fin_cases i <;> simp [LocalSystemMatrices.tripleIndices, basis_entry]

/-- Under the collapse formula `bD` pulls back to `uγδ = -γuδ`. -/
theorem cupBD_pullback [ModelHypotheses] (hCF2 : CollapseFormula) :
    torusExteriorCoordinates 3 (Hpull collapse 3 cupBD)=![0,-1,0,0] := by
  have h : Hpull collapse 3 cupBD = (coefficientNormalization (TopCat.of F) 3).symm
      (orderedCup 4 3 ![![0,1,0,0],![1,0,0,0],![0,0,0,1]]) := by
    refine (hpull_cup 1 2 _ _).trans ?_
    rw [hpull_B, hpull_D hCF2, coefficientCup_normalization, cup_orderedCup]
    congr 2
  rw [h]
  funext i
  rw [torusExteriorCoordinates_three_orderedCup, det_three]
  fin_cases i <;> simp [LocalSystemMatrices.tripleIndices, basis_entry]

/-- Under the collapse formula `DC` pulls back to `γδuw = γuwδ`. -/
theorem cupDC_pullback [ModelHypotheses] (hCF2 : CollapseFormula) :
    torusExteriorCoordinates 4 (Hpull collapse 4 cupDC)=![1] := by
  have h : Hpull collapse 4 cupDC = (coefficientNormalization (TopCat.of F) 4).symm
      (orderedCup 4 4 ![![1,0,0,0],![0,0,0,1],![0,1,0,0],![0,0,1,0]]) := by
    refine (hpull_cup 2 2 _ _).trans ?_
    rw [hpull_D hCF2, hpull_C hCF2, coefficientCup_normalization, cup_orderedCup]
    congr 2
  rw [h, torusExteriorCoordinates_four_orderedCup]
  congr 1

/-- A surjection onto `ℤⁿ` from a group with coordinates in `ℤⁿ` is injective. -/
private theorem injective_of_surjective_coords {M : Type} [AddCommGroup M] {n : ℕ}
    (e : M ≃+ (Fin n → ℤ)) (φ : M →+ (Fin n → ℤ)) (hφ : Function.Surjective φ) :
    Function.Injective φ := by
  have : Module.Free ℤ M := Module.Free.of_equiv e.toIntLinearEquiv.symm
  have : Module.Finite ℤ M := Module.Finite.equiv e.toIntLinearEquiv.symm
  exact (LinearMap.bijective_of_surjective_of_equal_free_rank φ.toIntLinearMap
    (by rw [e.toIntLinearEquiv.finrank_eq]) hφ).1

/-- Under the collapse formula the pullback along the collapse is injective in degrees three and
four, with image the monodromy invariants. -/
theorem higher_pullback_bijective [ModelHypotheses] (hCF2 : CollapseFormula)
    (b : Fin 5) (hb : b=3 ∨ b=4) :
    Function.Injective (Hpull collapse b.val) ∧
      (∀ x : Invariants b, ∃ a : Hco W b.val, torusExteriorCoordinates b (Hpull collapse b.val a)=x.val) := by
  rcases hb with rfl | rfl
  · let ρ : Hco W 3 →+ (Fin 4 → ℤ) := (torusExteriorCoordinates 3).toAddMonoidHom.comp (Hpull collapse 3)
    have hAC : ρ cupAC = ![1,0,0,0] := cupAC_pullback hCF2
    have hBD : ρ cupBD = ![0,-1,0,0] := cupBD_pullback hCF2
    have hρ : ∀ z : Fin 2 → ℤ, ρ (z 0 • cupAC - z 1 • cupBD) = ![z 0, z 1, 0, 0] := by
      intro z
      rw [map_sub, map_zsmul, map_zsmul, hAC, hBD]
      funext i
      fin_cases i <;> simp
    let π : (Fin 4 → ℤ) →+ (Fin 2 → ℤ) :=
      { toFun := fun v => ![v 0, v 1]
        map_zero' := by funext i; fin_cases i <;> rfl
        map_add' := fun v w => by funext i; fin_cases i <;> rfl }
    have hinj := injective_of_surjective_coords (n := 2) (fibreCohomologyCoordinates 3) (π.comp ρ)
      fun z => ⟨z 0 • cupAC - z 1 • cupBD, by
        show π (ρ _) = z
        rw [hρ]
        funext i
        fin_cases i <;> rfl⟩
    refine ⟨fun a a' h => hinj (congrArg (fun y => π (torusExteriorCoordinates 3 y)) h), fun x => ?_⟩
    obtain ⟨h2, h3⟩ := (mem_invariants_three x.val).mp x.2
    refine ⟨x.val 0 • cupAC - x.val 1 • cupBD, ?_⟩
    show ρ _ = x.val
    refine (hρ ![x.val 0, x.val 1]).trans ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm
  · let ρ : Hco W 4 →+ (Fin 1 → ℤ) := (torusExteriorCoordinates 4).toAddMonoidHom.comp (Hpull collapse 4)
    have hDC : ρ cupDC = ![1] := cupDC_pullback hCF2
    have hρ : ∀ z : Fin 1 → ℤ, ρ (z 0 • cupDC) = z := by
      intro z
      rw [map_zsmul, hDC]
      funext i
      fin_cases i
      simp
    have hinj := injective_of_surjective_coords (n := 1) (fibreCohomologyCoordinates 4) ρ
      fun z => ⟨z 0 • cupDC, hρ z⟩
    exact ⟨fun a a' h => hinj (congrArg (fun y => torusExteriorCoordinates 4 y) h),
      fun x => ⟨x.val 0 • cupDC, hρ x.val⟩⟩

end Geometry.Toric.A2
