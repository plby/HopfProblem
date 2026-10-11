/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherComparison
import W4W1.CenterZeroOpenBallHomotopyEquiv
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalCriterion
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantEvaluationBijective
import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive

/-!
# Regular positive-degree cofinal fibre evaluation

The open product chart around every regular zero-center point deformation-retracts to the
literal fibre.  This CHARGED owner uses canonical finite-closed Ext-to-singular naturality to
make the intrinsic pullback an isomorphism in every positive degree, then applies the generic
cofinal-bijective criterion to prove actual regular-stalk base change.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace W4W1.CenterRegularPositiveCofinalEvaluation

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization
open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularCompactBallZero
open W4W1.CenterRegularOpenBallZero
open W4W1.CenterZeroCompactProductH1
open W4W1.CenterZeroOpenProductChart
open W4W1.CenterZeroOpenFibreH1
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CenterZeroOpenBallHomotopyEquiv
open W4W1.CenterRegularHigherComparison

abbrev Coeff : AddCommGrpCat.{0} :=
  W4W1.CenterRegularHigherComparison.A

/-- Pullback from an open zero-center product chart to its literal regular fibre is an
isomorphism in every positive degree. -/
theorem fibreToZeroOpenBall_positive_isIso
    (q : ℕ) (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsIso (TopCat.ConstantSheafCohomology.pullback
      (fibreToZeroOpenBallMap b U hb)
      (fibreToZeroOpenBallMap_isClosedMap b U hb)
      (fibreToZeroOpenBallMap_finite_fibres b U hb) Coeff (q + 1)) := by
  let hFibre : LocallyContractibleSpace (FibreAt b) :=
    StronglyLocallyContractibleSpace.locallyContractible
  let hOpen : LocallyContractibleSpace (ZeroOpenBallPreimage b U hb) :=
    StronglyLocallyContractibleSpace.locallyContractible
  let _ : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback Coeff
        (fibreToZeroOpenBallMap b U hb).hom) (q + 1)) := by
    rw [← zeroOpenBallFibreHomotopyEquiv_symm_toFun b U hb]
    change IsIso
      (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Coeff
        (zeroOpenBallFibreHomotopyEquiv b U hb) (q + 1)).inv
    infer_instance
  exact TopCat.SingularCochainSheaf.constantSheafCohomology_pullback_isIso_of_singular
    (fibreToZeroOpenBallMap b U hb)
    (fibreToZeroOpenBallMap_isClosedMap b U hb)
    (fibreToZeroOpenBallMap_finite_fibres b U hb) Coeff hFibre hOpen q

/-- Every regular neighborhood contains an open product chart on which literal
neighborhood-to-fibre evaluation is bijective. -/
theorem cofinalEvaluation_bijective (q : ℕ) (b : Regular) :
    ∀ (U : Opens (TopCat.of Base)) (_hb : b.1 ∈ U),
      ∃ (V : Opens (TopCat.of Base)) (_hVU : V ≤ U) (hbV : b.1 ∈ V),
        Function.Bijective
          (cohomologyEvaluation
            (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1)
            (fibreInclusion_isClosedMap
              (W4W1.CenterPageEntrance.centerProjection 0) b.1)
            (fibreInclusion_finite_fibres
              (W4W1.CenterPageEntrance.centerProjection 0) b.1)
            (TopCat.ConstantSheaf.pushforwardHom Coeff
              (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1))
            ((Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj V)
            (fibre_mem_preimage
              (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1)
              (W4W1.CenterPageEntrance.centerProjection 0) b.1
              (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1)
              V hbV) (q + 1)) := by
  intro U hb
  let V := openBallBase b U hb
  let i := fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1
  let W := (Opens.map (W4W1.CenterPageEntrance.centerProjection 0)).obj V
  let hW := fibre_mem_preimage i
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
    (map_fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0) b.1)
    V (center_mem_openBallBase b U hb)
  let hi := fibreInclusion_isClosedMap
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
  let hfinite := fibreInclusion_finite_fibres
    (W4W1.CenterPageEntrance.centerProjection 0) b.1
  refine ⟨V, openBallBase_le_U b U hb, center_mem_openBallBase b U hb, ?_⟩
  let _ : StronglyLocallyContractibleSpace W :=
    W4W1.CenterZeroOpenProductChart.zeroOpenBallStronglyLocallyContractible b U hb
  let _ : IsIso (TopCat.ConstantSheafCohomology.pullback
      (induced i W hW) (induced_isClosedMap i W hW hi)
      (induced_finite_fibres i W hW hfinite) Coeff (q + 1)) := by
    exact fibreToZeroOpenBall_positive_isIso q b U hb
  exact canonicalConstantEvaluation_bijective_of_pullback_isIso
    i W hW hi hfinite Coeff (q + 1)

/-- The canonical map from the actual regular `R^(q+1)` stalk to literal fibre Ext cohomology
is an isomorphism in every positive degree. -/
theorem stalkToFibreExt_isIso_actual (q : ℕ) (b : Regular) :
    IsIso (stalkToFibreExt q b) := by
  exact canonicalStalkToFibrePositive_isIso_of_cofinal_bijective
    (W4W1.CenterPageEntrance.centerProjection 0) b.1 Coeff
    (W4W1.CenterR1ResolutionModel.integralResolution 0) q
    (cofinalEvaluation_bijective q b)

end W4W1.CenterRegularPositiveCofinalEvaluation
