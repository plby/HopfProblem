/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Analysis.Normed.Module.Connected
import W4W1.CenterZeroOpenFibreH1

/-!
# The regular fibre inclusion into a zero-center open product chart

The literal fibre inclusion into the open-ball product chart is the inverse map of an explicit
homotopy equivalence.  This CHARGED point-set topology is needed by the positive-degree cofinal
evaluation criterion; it makes no cohomology or higher-direct-image claim.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory Topology TopologicalSpace ContinuousMap

namespace W4W1.CenterZeroOpenBallHomotopyEquiv

open CenterRegularLocalProductZero
open CenterRegularCompactBallZero
open CenterRegularOpenBallZero
open CenterZeroCompactProductH1
open CenterZeroOpenProductChart
open CenterZeroOpenFibreH1
open CenterZeroCompactSandwichMaps

noncomputable instance openBallContractible
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    ContractibleSpace (OpenBall b U hb) :=
  Metric.contractibleSpace_ball (compactBallRadius_pos b U hb)

/-- The open zero-center product chart deformation retracts onto its literal fibre. -/
def zeroOpenBallFibreHomotopyEquiv
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb ≃ₕ FibreAt b :=
  (zeroOpenBallProductHomeomorph b U hb).toHomotopyEquiv.trans
    ((TopCat.ConstantProductH1.basedProductHomotopyEquiv
      (OpenBall b U hb) RealTorus₄ (openBallCenter b U hb)).trans
        (zeroFibreHomeomorph b).symm.toHomotopyEquiv)

/-- The inverse of the displayed deformation equivalence is literally the already-constructed
fibre-to-open-chart map. -/
theorem zeroOpenBallFibreHomotopyEquiv_symm_toFun
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    (zeroOpenBallFibreHomotopyEquiv b U hb).symm.toFun =
      (fibreToZeroOpenBallMap b U hb).hom := by
  apply ContinuousMap.ext
  intro x
  apply (zeroOpenBallToCompactProduct_isOpenEmbedding b U hb).injective
  simp only [zeroOpenBallFibreHomotopyEquiv, zeroOpenBallToCompactProduct,
    TopCat.ConstantProductH1.basedProductHomotopyEquiv,
    ContinuousMap.HomotopyEquiv.symm, ContinuousMap.HomotopyEquiv.trans,
    ContinuousMap.comp_apply, Homeomorph.toHomotopyEquiv,
    Homeomorph.symm_symm]
  change openProductToCompactProduct b U hb
      (zeroOpenBallProductHomeomorph b U hb
        ((zeroOpenBallProductHomeomorph b U hb).symm
          (openBallCenter b U hb, zeroFibreHomeomorph b x))) = _
  rw [(zeroOpenBallProductHomeomorph b U hb).apply_symm_apply]
  apply congrArg (openProductToCompactProduct b U hb)
  apply Prod.ext
  · apply (openBallBaseHomeomorph b U hb).injective
    apply Subtype.ext
    change openBallToBase b U hb (openBallCenter b U hb) =
      openBallToBase b U hb
        (zeroOpenBallProductHomeomorph b U hb
          (fibreToZeroOpenBall b U hb x)).1
    rw [openBallToBase_center,
      zeroOpenBallProductHomeomorph_fst_base b U hb]
    exact x.2.symm
  · change zeroFibreHomeomorph b x =
      (zeroPatchHomeomorph b
        (zeroOpenBallToPatch b U hb (fibreToZeroOpenBall b U hb x))).2
    have hp : zeroOpenBallToPatch b U hb (fibreToZeroOpenBall b U hb x) =
        fibrePointInZeroPatch b x := by
      apply Subtype.ext
      rfl
    rw [hp, zeroPatchHomeomorph_fibrePoint]

end W4W1.CenterZeroOpenBallHomotopyEquiv
