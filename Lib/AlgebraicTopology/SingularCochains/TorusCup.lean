/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.Hurewicz.Degree1
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup

/-!
# Period classes in the first cohomology of the product torus

For a period character `x : Hom(ℤʳ, ℤ)` of the product torus `(S¹)ʳ`, the period class
`x♯ ∈ H¹((S¹)ʳ; ℤ)` is the unique class whose value on the period loop of every `v ∈ ℤʳ` is
`x v`.  It is the inverse of the universal-coefficient evaluation `H¹ → Hom(H₁, ℤ)` in the period
coordinates `ℤʳ ≃ H₁`; the evaluation is an isomorphism because `H₀` is free.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory
universe u v w

namespace PeriodTorusHigherHomology

/-- The universal-coefficient evaluation `H¹((S¹)ʳ; ℤ) → Hom(ℤʳ, ℤ)` in the period coordinates
of `H₁`. -/
private abbrev periodEvaluation (r : ℕ) :=
  AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationAlong
    (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0
    (_root_.PeriodTorusHigherHomology.coordinateH1Equiv r).symm

private theorem periodEvaluation_isIso (r : ℕ) : IsIso (periodEvaluation r) := by
  let : Module.Free ℤ ((AlgebraicTopology.SingularCochains.chains
      (_root_.PeriodTorusHigherHomology.ProductTorus r)).homology 0) :=
    _root_.PeriodTorusHigherHomology.productTorus_homology_free r 0
  exact AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singularH1EvaluationAlong_isIso
    (_root_.PeriodTorusHigherHomology.ProductTorus r) _

/-- The period class `x♯ ∈ H¹((S¹)ʳ; ℤ)` of a period character `x : Hom(ℤʳ, ℤ)`. -/
def periodClass (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) :
    AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) 1 := by
  letI : Module.Free ℤ ((AlgebraicTopology.SingularCochains.chains
      (_root_.PeriodTorusHigherHomology.ProductTorus r)).homology 0) :=
    _root_.PeriodTorusHigherHomology.productTorus_homology_free r 0
  let e := (_root_.PeriodTorusHigherHomology.coordinateH1Equiv r).symm
  let E := AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationAlong
    (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0 e
  letI : IsIso E := AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singularH1EvaluationAlong_isIso
    (_root_.PeriodTorusHigherHomology.ProductTorus r) e
  exact (asIso E).inv x

private theorem periodEvaluation_periodClass (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) :
    periodEvaluation r (periodClass r x) = x := by
  let := periodEvaluation_isIso r
  exact ConcreteCategory.congr_hom (asIso (periodEvaluation r)).inv_hom_id x

/-- The period class takes the value `x v` on the period loop of `v`. -/
theorem periodClass_evaluation (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) (v : Fin r → ℤ) :
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
      (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0 (periodClass r x)
      (AlgebraicTopology.Hurewicz.loopHomologyClass (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop r v)) = x v := by
  rw [← LinearMap.congr_fun (periodEvaluation_periodClass r x) v]
  exact congrArg (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
    (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0
      (periodClass r x)) (coordinateH1_apply r v).symm

/-- A class with the periods of `x` on all period loops is the period class of `x`. -/
theorem periodClass_unique (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ))
    (α : AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) 1)
    (hα : ∀ v : Fin r → ℤ,
      AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
        (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0 α
        (AlgebraicTopology.Hurewicz.loopHomologyClass (_root_.PeriodTorusHigherHomology.coordinatePeriodLoop r v)) = x v) :
    α = periodClass r x := by
  let := periodEvaluation_isIso r
  have hinj : Function.Injective (periodEvaluation r) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance |>.1
  apply hinj
  rw [periodEvaluation_periodClass]
  refine LinearMap.ext fun v => ?_
  rw [← hα v]
  exact congrArg (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
    (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0 α)
      (coordinateH1_apply r v)

end PeriodTorusHigherHomology
