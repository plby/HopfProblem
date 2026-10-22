/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Lib.LinearAlgebra.ExteriorPower.RankFourShear
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.LowDegrees
import Lib.LinearAlgebra.FreeModule.SplitSurjection

/-!
# The degree-two pullback along the collapse, conditional on the collapse formula

Assume the collapse formula `CF2`. Natural evaluation identifies the pullback `c^*` in degree two
with the transpose of the collapse matrix: a class with coordinates `(z₀, z₁, z₂, z₃)` in the dual
basis of `(z_P, D₁, D₂, D₃)` pulls back to `(z₀, -z₂, -z₁-z₂, z₂+z₃, z₂, 0)` in the dual exterior
coordinates of the nearby torus. Hence `c^*` is injective in degree two, with image exactly the
monodromy invariants `{x₅ = 0, x₄ = -x₁}`, with explicit integral preimages.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-- The degree-two class with coordinates `(0,0,0,1)`. -/
def degreeTwoClassC [ModelHypotheses] : Hco W 2 := (fibreCohomologyCoordinates 2).symm ![0,0,0,1]

/-- The degree-two class with coordinates `(0,-1,0,0)`. -/
def degreeTwoClassD [ModelHypotheses] : Hco W 2 := -(fibreCohomologyCoordinates 2).symm ![0,1,0,0]

/-- Evaluation is natural for the pullback along the collapse. -/
private theorem evaluation_collapse [ModelHypotheses] (a : Hco W 2) (z : H F 2) :
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (SingularChains.singularComplex F) 1).hom (Hpull collapse 2 a) z =
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (SingularChains.singularComplex W) 1).hom a (Hmap collapse 2 z) := by
  have h := ConcreteCategory.congr_hom
    (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation_natural
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom collapse)) 1) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact LinearMap.congr_fun h z

/-- The degree-two cohomology coordinates of the central fibre, as a vector of `ℤ⁴`. -/
private def coords4 [ModelHypotheses] (a : Hco W 2) : Fin 4 → ℤ := fibreCohomologyCoordinates 2 a

/-- Under the collapse formula the `i`-th exterior coordinate of `c^*a` is the dot product of the
coordinates of `a` with the `i`-th column of the collapse matrix. -/
private theorem collapse_pullback_coordinate [ModelHypotheses] (hCF2 : CollapseFormula)
    (a : Hco W 2) (i : Fin 6) :
    torusExteriorCoordinates 2 (Hpull collapse 2 a) i =
      coords4 a ⬝ᵥ collapseMatrix (Pi.single i 1) := by
  have h1 : (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
      (SingularChains.singularComplex F) 1).hom (Hpull collapse 2 a)
        (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1)) =
      torusExteriorCoordinates 2 (Hpull collapse 2 a) ⬝ᵥ
        PeriodTorusHigherHomology.coordinateTorusH2Coordinates
          (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm (Pi.single i 1)) :=
    torusExteriorCoordinates_evaluation 1 _ _
  rw [evaluation_collapse, fibreCohomologyCoordinates_evaluation, hCF2,
    LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h1
  exact h1.symm

/-- The pullback formula with the coordinates written out. -/
private theorem pullback_formula [ModelHypotheses] (hCF2 : CollapseFormula) (a : Hco W 2) :
    torusExteriorCoordinates 2 (Hpull collapse 2 a) =
      ![coords4 a 0, -coords4 a 2,
        -coords4 a 1 - coords4 a 2,
        coords4 a 2 + coords4 a 3,
        coords4 a 2, 0] := by
  funext i
  rw [collapse_pullback_coordinate hCF2]
  generalize coords4 a = z
  fin_cases i <;> simp [collapseMatrix, dotProduct, Fin.sum_univ_four, Pi.single_apply, Fin.ext_iff]
  all_goals ring

/-- Under the collapse formula the pullback of a class with coordinates `z` is
`(z₀, -z₂, -z₁-z₂, z₂+z₃, z₂, 0)`. -/
theorem collapse_pullback_two [ModelHypotheses] (hCF2 : CollapseFormula) (a : Hco W 2) :
    torusExteriorCoordinates 2 (Hpull collapse 2 a)=
      let z : Fin 4 → ℤ := fibreCohomologyCoordinates 2 a
      ![z 0,-z 2,-z 1-z 2,z 2+z 3,z 2,0] :=
  pullback_formula hCF2 a

/-- The pullback of the class with coordinates `(x₀, x₁-x₂, x₄, x₃-x₄)` is the invariant `x`. -/
private theorem pullback_inverse [ModelHypotheses] (hCF2 : CollapseFormula) (x : Invariants 2) :
    torusExteriorCoordinates 2 (Hpull collapse 2 ((fibreCohomologyCoordinates 2).symm
      ![x.val 0,x.val 1-x.val 2,x.val 4,x.val 3-x.val 4]))=x.val := by
  obtain ⟨h5, h4⟩ := (invariant_degree_two x.val).mp x.2
  have hv : coords4 ((fibreCohomologyCoordinates 2).symm
      ![x.val 0,x.val 1-x.val 2,x.val 4,x.val 3-x.val 4]) =
      ![x.val 0,x.val 1-x.val 2,x.val 4,x.val 3-x.val 4] :=
    AddEquiv.apply_symm_apply _ _
  rw [pullback_formula hCF2, hv]
  funext i
  fin_cases i <;> simp [h5, h4]

/-- Under the collapse formula the pullback is injective in degree two, with image the
monodromy invariants. -/
theorem collapse_pullback_two_range [ModelHypotheses] (hCF2 : CollapseFormula) :
    Function.Injective (Hpull collapse 2) ∧
    (∀ x : Invariants 2, ∃ a : Hco W 2, torusExteriorCoordinates 2 (Hpull collapse 2 a)=x.val) := by
  refine ⟨fun a b hab => ?_, fun x => ⟨_, pullback_inverse hCF2 x⟩⟩
  have h := congrArg (torusExteriorCoordinates 2) hab
  rw [pullback_formula hCF2, pullback_formula hCF2] at h
  apply (fibreCohomologyCoordinates 2).injective
  have h0 := congrFun h 0
  have h1 := congrFun h 2
  have h2 := congrFun h 4
  have h3 := congrFun h 3
  simp at h0 h1 h2 h3
  show coords4 a = coords4 b
  funext j
  fin_cases j
  · exact h0
  · show coords4 a 1 = coords4 b 1
    linarith
  · exact h2
  · show coords4 a 3 = coords4 b 3
    linarith

/-- Under the collapse formula the pullback of the class with coordinates
`(x₀, x₁-x₂, x₄, x₃-x₄)` is the invariant `x`. -/
theorem collapse_pullback_two_inverse [ModelHypotheses] (hCF2 : CollapseFormula) (x : Invariants 2) :
    torusExteriorCoordinates 2 (Hpull collapse 2 ((fibreCohomologyCoordinates 2).symm
      ![x.val 0,x.val 1-x.val 2,x.val 4,x.val 3-x.val 4]))=x.val :=
  pullback_inverse hCF2 x

/-- Under the collapse formula the class `C` pulls back to `u∧w`. -/
theorem degreeTwoClassC_pullback [ModelHypotheses] (hCF2 : CollapseFormula) :
    torusExteriorCoordinates 2 (Hpull collapse 2 degreeTwoClassC)=![0,0,0,1,0,0] := by
  have hv : coords4 degreeTwoClassC = ![0,0,0,1] :=
    AddEquiv.apply_symm_apply _ _
  rw [pullback_formula hCF2, hv]
  funext i
  fin_cases i <;> simp

/-- Under the collapse formula the class `D` pulls back to `g∧d`. -/
theorem degreeTwoClassD_pullback [ModelHypotheses] (hCF2 : CollapseFormula) :
    torusExteriorCoordinates 2 (Hpull collapse 2 degreeTwoClassD)=![0,0,1,0,0,0] := by
  have hv : coords4 degreeTwoClassD = -![0,1,0,0] := by
    rw [coords4, degreeTwoClassD, map_neg]
    exact congrArg Neg.neg (AddEquiv.apply_symm_apply _ _)
  rw [pullback_formula hCF2, hv]
  funext i
  fin_cases i <;> simp

end Geometry.Toric.A2
