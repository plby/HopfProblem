/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterZeroCompactSandwichMaps

/-!
# The literal zero-centre fibre inside the open product chart

This CHARGED point-set module constructs the fibre-to-open-chart map and proves that its
composition with the open product embedding is the compact-product fibre map.

It makes no higher-direct-image, base-change, local-system, or page claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory ContinuousMap Metric

namespace W4W1.CenterZeroOpenFibreH1

set_option warningAsError true
set_option autoImplicit false


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero
open CenterRegularOpenBallZero
open CenterZeroOpenProductChart
open CenterZeroCompactProductH1
open CenterZeroCompactSandwichMaps

def fibreToZeroOpenBall (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    FibreAt b → ZeroOpenBallPreimage b U hb :=
  fun x ↦ ⟨x.1, by
    change CenterFamily.projection 0 x.1 ∈ openBallBase b U hb
    rw [x.2]
    exact center_mem_openBallBase b U hb⟩

theorem fibreToZeroOpenBall_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (fibreToZeroOpenBall b U hb) :=
  continuous_subtype_val.subtype_mk _

theorem fibreToZeroOpenBall_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (fibreToZeroOpenBall b U hb) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z : ZeroOpenBallPreimage b U hb ↦ z.1) hxy

def fibreToZeroOpenBallMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (FibreAt b) ⟶ TopCat.of (ZeroOpenBallPreimage b U hb) :=
  TopCat.ofHom ⟨fibreToZeroOpenBall b U hb, fibreToZeroOpenBall_continuous b U hb⟩

theorem fibreToZeroOpenBallMap_isClosedMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsClosedMap (fibreToZeroOpenBallMap b U hb) :=
  (fibreToZeroOpenBallMap b U hb).hom.continuous.isClosedMap

theorem fibreToZeroOpenBallMap_finite_fibres (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : ZeroOpenBallPreimage b U hb) :
    ((fibreToZeroOpenBallMap b U hb) ⁻¹'
      ({x} : Set (ZeroOpenBallPreimage b U hb))).Finite :=
  Set.Finite.preimage (fibreToZeroOpenBall_injective b U hb).injOn
    (Set.finite_singleton x)

theorem fibreToZeroOpenBallMap_comp_zeroOpenBallToCompactProductMap
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    fibreToZeroOpenBallMap b U hb ≫ zeroOpenBallToCompactProductMap b U hb =
      fibreToCompactProductMap b U hb := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Prod.ext
  · apply Subtype.ext
    change ((zeroOpenBallProductHomeomorph b U hb
      (fibreToZeroOpenBall b U hb x)).1 : ℂ) = (regularCenter b : ℂ)
    have hfirst : (zeroOpenBallProductHomeomorph b U hb
        (fibreToZeroOpenBall b U hb x)).1 = openBallCenter b U hb := by
      apply (openBallBaseHomeomorph b U hb).injective
      apply Subtype.ext
      change openBallToBase b U hb
          (zeroOpenBallProductHomeomorph b U hb
            (fibreToZeroOpenBall b U hb x)).1 =
        openBallToBase b U hb (openBallCenter b U hb)
      rw [zeroOpenBallProductHomeomorph_fst_base, openBallToBase_center]
      exact x.2
    exact congrArg Subtype.val hfirst
  · change (zeroPatchHomeomorph b
      (zeroOpenBallToPatch b U hb (fibreToZeroOpenBall b U hb x))).2 =
        zeroFibreHomeomorph b x
    have hp : zeroOpenBallToPatch b U hb (fibreToZeroOpenBall b U hb x) =
        fibrePointInZeroPatch b x := by
      apply Subtype.ext
      rfl
    rw [hp, zeroPatchHomeomorph_fibrePoint]

end W4W1.CenterZeroOpenFibreH1
