/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterZeroCompactSandwichMaps
import W4W1.CoreAH1LocalSystem.LocalProductChart

/-!
# Compact zero-centre products with a coherent displayed lift

This charged adapter shrinks the existing compact-ball construction into the product patch based at
an explicitly displayed triangle-cover lift.  Its fibre coordinate is therefore the coherent
marking used by the pointwise `H¹` comparison.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CoreAH1LocalSystem.CompactProduct

open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularCompactBallZero
open W4W1.CenterZeroCompactProductH1
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking
open W4W1.CoreAH1LocalSystem.LocalProductChart

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous

/-- Shrink an ambient neighborhood into the product patch based at `z`. -/
def compactTargetAtLift (z : SpecialPeriods.TriangleRegularPoint) (U : Opens Base) :
    Opens Base :=
  U ⊓ ambientPatchAtLift z

theorem mem_compactTargetAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    b.1 ∈ compactTargetAtLift z U :=
  ⟨hb, mem_ambientPatchAtLift b z hz⟩

abbrev CompactBallAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :=
  CompactBall b (compactTargetAtLift z U) (mem_compactTargetAtLift b z hz U hb)

abbrev compactBallCenterAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb :=
  compactBallCenter b (compactTargetAtLift z U) (mem_compactTargetAtLift b z hz U hb)

def compactBallToRegularAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb → Regular :=
  compactBallToRegular b (compactTargetAtLift z U) (mem_compactTargetAtLift b z hz U hb)

def compactBallToBaseAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb → Base :=
  compactBallToBase b (compactTargetAtLift z U) (mem_compactTargetAtLift b z hz U hb)

theorem compactBallToBaseAtLift_mem
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    compactBallToBaseAtLift b z hz U hb q ∈ U ∧
      compactBallToBaseAtLift b z hz U hb q ∈ ambientPatchAtLift z := by
  exact (compactBallToBase_mem b (compactTargetAtLift z U)
    (mem_compactTargetAtLift b z hz U hb) q).1

theorem compactBallToRegularAtLift_mem_patch
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    compactBallToRegularAtLift b z hz U hb q ∈ regularPatchAtLift z := by
  obtain ⟨r, hr, heq⟩ := (compactBallToBaseAtLift_mem b z hz U hb q).2
  have hrq : r = compactBallToRegularAtLift b z hz U hb q := by
    apply Subtype.ext
    exact heq
  rwa [← hrq]

/-- The lift of a compact-ball base point selected by the displayed-lift patch. -/
def compactBallLocalLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) : SpecialPeriods.TriangleRegularPoint :=
  localLiftAtRegularPoint z (compactBallToRegularAtLift b z hz U hb q)
    (compactBallToRegularAtLift_mem_patch b z hz U hb q)

theorem compactBallLocalLift_baseQuotient
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    D.baseQuotient (compactBallLocalLift b z hz U hb q) =
      quotientPoint (compactBallToRegularAtLift b z hz U hb q) := by
  exact localLiftAtRegularPoint_baseQuotient z
    (compactBallToRegularAtLift b z hz U hb q)
    (compactBallToRegularAtLift_mem_patch b z hz U hb q)

def compactBallPatchPointAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) : ambientPatchAtLift z :=
  ⟨compactBallToBaseAtLift b z hz U hb q,
    (compactBallToBaseAtLift_mem b z hz U hb q).2⟩

theorem compactBallPatchPointAtLift_continuous
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Continuous (compactBallPatchPointAtLift b z hz U hb) :=
  (compactBallToBase_continuous b (compactTargetAtLift z U)
    (mem_compactTargetAtLift b z hz U hb)).subtype_mk _

def compactProductToZeroPatchAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb × RealTorus₄ → zeroPatchPreimageAtLift z :=
  fun p ↦ (zeroPatchHomeomorphAtLift z).symm
    (compactBallPatchPointAtLift b z hz U hb p.1, p.2)

theorem compactProductToZeroPatchAtLift_continuous
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Continuous (compactProductToZeroPatchAtLift b z hz U hb) :=
  (zeroPatchHomeomorphAtLift z).symm.continuous.comp
    ((compactBallPatchPointAtLift_continuous b z hz U hb).fst'.prodMk continuous_snd)

theorem compactProductToZeroPatchAtLift_injective
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Function.Injective (compactProductToZeroPatchAtLift b z hz U hb) := by
  intro p q hpq
  have h := (zeroPatchHomeomorphAtLift z).symm.injective hpq
  exact Prod.ext
    (compactBallToBase_injective b (compactTargetAtLift z U)
      (mem_compactTargetAtLift b z hz U hb)
      (congrArg (fun r : ambientPatchAtLift z × RealTorus₄ ↦ r.1.1) h))
    (congrArg (fun r : ambientPatchAtLift z × RealTorus₄ ↦ r.2) h)

def compactProductToZeroAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb × RealTorus₄ → W4W1.CenterFamily.CenterSpace 0 :=
  fun p ↦ (compactProductToZeroPatchAtLift b z hz U hb p).1

theorem compactProductToZeroAtLift_continuous
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Continuous (compactProductToZeroAtLift b z hz U hb) :=
  continuous_subtype_val.comp (compactProductToZeroPatchAtLift_continuous b z hz U hb)

theorem compactProductToZeroAtLift_injective
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Function.Injective (compactProductToZeroAtLift b z hz U hb) := by
  intro p q hpq
  apply compactProductToZeroPatchAtLift_injective b z hz U hb
  apply Subtype.ext
  exact hpq

theorem compactProductToZeroAtLift_projection
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (p : CompactBallAtLift b z hz U hb × RealTorus₄) :
    W4W1.CenterFamily.projection 0 (compactProductToZeroAtLift b z hz U hb p) =
      compactBallToBaseAtLift b z hz U hb p.1 := by
  have hp := zeroPatchHomeomorphAtLift_projection z
    (compactProductToZeroPatchAtLift b z hz U hb p)
  have he : zeroPatchHomeomorphAtLift z
      (compactProductToZeroPatchAtLift b z hz U hb p) =
      (compactBallPatchPointAtLift b z hz U hb p.1, p.2) :=
    (zeroPatchHomeomorphAtLift z).apply_symm_apply _
  exact hp.symm.trans (congrArg (fun r ↦ r.1.1) he)

/-- The coherent compact product, viewed inside the inverse image of the original ambient open. -/
def compactProductToZeroPreimageAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBallAtLift b z hz U hb × RealTorus₄ → ZeroPreimage U :=
  fun p ↦ ⟨compactProductToZeroAtLift b z hz U hb p, by
    change W4W1.CenterFamily.projection 0
      (compactProductToZeroAtLift b z hz U hb p) ∈ U
    rw [compactProductToZeroAtLift_projection]
    exact (compactBallToBaseAtLift_mem b z hz U hb p.1).1⟩

theorem compactProductToZeroPreimageAtLift_continuous
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Continuous (compactProductToZeroPreimageAtLift b z hz U hb) :=
  (compactProductToZeroAtLift_continuous b z hz U hb).subtype_mk _

theorem compactProductToZeroPreimageAtLift_injective
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    Function.Injective (compactProductToZeroPreimageAtLift b z hz U hb) := by
  intro p q hpq
  apply compactProductToZeroAtLift_injective b z hz U hb
  exact congrArg (fun x : ZeroPreimage U ↦ x.1) hpq

def compactProductPreimageMapAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄) ⟶
      TopCat.of (ZeroPreimage U) :=
  TopCat.ofHom ⟨compactProductToZeroPreimageAtLift b z hz U hb,
    compactProductToZeroPreimageAtLift_continuous b z hz U hb⟩

theorem compactProductPreimageMapAtLift_isClosedMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U) :
    IsClosedMap (compactProductPreimageMapAtLift b z hz U hb) :=
  (compactProductPreimageMapAtLift b z hz U hb).hom.continuous.isClosedMap

theorem compactProductPreimageMapAtLift_finite_fibres
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (x : ZeroPreimage U) :
    ((compactProductPreimageMapAtLift b z hz U hb) ⁻¹' ({x} : Set _)).Finite :=
  Set.Finite.preimage (compactProductToZeroPreimageAtLift_injective b z hz U hb).injOn
    (Set.finite_singleton x)

abbrev FibreAtBall
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :=
  zeroFibre (compactBallToRegularAtLift b z hz U hb q)

/-- Inclusion of a literal fibre into the coherent compact product, written in the marking
selected by the displayed-lift patch. -/
def fibreToCompactProductAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    FibreAtBall b z hz U hb q → CompactBallAtLift b z hz U hb × RealTorus₄ :=
  fun x ↦ (q,
    coherentZeroFibreHomeomorph
      (compactBallToRegularAtLift b z hz U hb q)
      (compactBallLocalLift b z hz U hb q)
      (localLiftAtRegularPoint_baseQuotient z
        (compactBallToRegularAtLift b z hz U hb q)
        (compactBallToRegularAtLift_mem_patch b z hz U hb q)) x)

theorem fibreToCompactProductAtLift_continuous
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    Continuous (fibreToCompactProductAtLift b z hz U hb q) :=
  continuous_const.prodMk
    (coherentZeroFibreHomeomorph
      (compactBallToRegularAtLift b z hz U hb q)
      (compactBallLocalLift b z hz U hb q)
      (localLiftAtRegularPoint_baseQuotient z
        (compactBallToRegularAtLift b z hz U hb q)
        (compactBallToRegularAtLift_mem_patch b z hz U hb q))).continuous

def fibreToCompactProductMapAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    TopCat.of (FibreAtBall b z hz U hb q) ⟶
      TopCat.of (CompactBallAtLift b z hz U hb × RealTorus₄) :=
  TopCat.ofHom ⟨fibreToCompactProductAtLift b z hz U hb q,
    fibreToCompactProductAtLift_continuous b z hz U hb q⟩

theorem fibreToCompactProductMapAtLift_isClosedMap
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    IsClosedMap (fibreToCompactProductMapAtLift b z hz U hb q) :=
  (fibreToCompactProductMapAtLift b z hz U hb q).hom.continuous.isClosedMap

theorem fibreToCompactProductAtLift_injective
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    Function.Injective (fibreToCompactProductAtLift b z hz U hb q) := by
  intro x y hxy
  apply (coherentZeroFibreHomeomorph
    (compactBallToRegularAtLift b z hz U hb q)
    (compactBallLocalLift b z hz U hb q)
    (localLiftAtRegularPoint_baseQuotient z
      (compactBallToRegularAtLift b z hz U hb q)
      (compactBallToRegularAtLift_mem_patch b z hz U hb q))).injective
  exact congrArg
    (fun p : CompactBallAtLift b z hz U hb × RealTorus₄ ↦ p.2) hxy

theorem fibreToCompactProductMapAtLift_finite_fibres
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb)
    (p : CompactBallAtLift b z hz U hb × RealTorus₄) :
    ((fibreToCompactProductMapAtLift b z hz U hb q) ⁻¹' ({p} : Set _)).Finite :=
  Set.Finite.preimage (fibreToCompactProductAtLift_injective b z hz U hb q).injOn
    (Set.finite_singleton p)

theorem compactBallPatchPointAtLift_eq
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    compactBallPatchPointAtLift b z hz U hb q =
      ⟨(compactBallToRegularAtLift b z hz U hb q).1,
        ⟨compactBallToRegularAtLift b z hz U hb q,
          compactBallToRegularAtLift_mem_patch b z hz U hb q, rfl⟩⟩ := by
  rfl

theorem compactProductToZeroAtLift_fibreToCompactProduct
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) (x : FibreAtBall b z hz U hb q) :
    compactProductToZeroAtLift b z hz U hb
        (fibreToCompactProductAtLift b z hz U hb q x) = x.1 := by
  let bq := compactBallToRegularAtLift b z hz U hb q
  let hbq := compactBallToRegularAtLift_mem_patch b z hz U hb q
  let xp := zeroFibreToPatchOfMem z bq hbq x
  have hchart := zeroPatchHomeomorphAtLift_fibre_of_mem z bq hbq x
  have hpair :
      (compactBallPatchPointAtLift b z hz U hb q,
        coherentZeroFibreHomeomorph bq (localLiftAtRegularPoint z bq hbq)
          (localLiftAtRegularPoint_baseQuotient z bq hbq) x) =
        zeroPatchHomeomorphAtLift z xp := by
    apply Prod.ext
    · calc
        compactBallPatchPointAtLift b z hz U hb q =
            ⟨bq.1, ⟨bq, hbq, rfl⟩⟩ := by
          apply Subtype.ext
          rfl
        _ = (zeroPatchHomeomorphAtLift z xp).1 :=
          (congrArg Prod.fst hchart).symm
    · exact (congrArg Prod.snd hchart).symm
  change ((zeroPatchHomeomorphAtLift z).symm
    (compactBallPatchPointAtLift b z hz U hb q,
      coherentZeroFibreHomeomorph bq (localLiftAtRegularPoint z bq hbq)
        (localLiftAtRegularPoint_baseQuotient z bq hbq) x)).1 = x.1
  rw [hpair]
  exact congrArg Subtype.val ((zeroPatchHomeomorphAtLift z).symm_apply_apply xp)

theorem fibreToCompactProductMapAtLift_comp_compactProductPreimageMapAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (U : Opens Base) (hb : b.1 ∈ U)
    (q : CompactBallAtLift b z hz U hb) :
    fibreToCompactProductMapAtLift b z hz U hb q ≫
        compactProductPreimageMapAtLift b z hz U hb =
      fibreToZeroPreimageMap (compactBallToRegularAtLift b z hz U hb q) U
        (compactBallToBaseAtLift_mem b z hz U hb q).1 := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact compactProductToZeroAtLift_fibreToCompactProduct b z hz U hb q x

end W4W1.CoreAH1LocalSystem.CompactProduct
