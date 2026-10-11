/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterRegularLocalProductZero
import W4W1.CenterTopology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Compact zero-centre product neighborhoods

This CHARGED module chooses a compact complex closed ball around a regular base point inside an
arbitrary ambient neighborhood and maps its product with the flat four-torus into the literal
zero-centre carrier. The map is continuous, injective, closed, and has finite fibres.

These are point-set local geometry receipts only. No cohomology comparison, proper-base-change
theorem, derived-stalk identification, or global center claim is asserted.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Metric

namespace W4W1.CenterRegularCompactBallZero


open CenterRegularLocalProductZero

abbrev Plane := SpecialPeriods.Triangle.TwicePuncturedPlane

def regularPlaneHomeomorph : Regular ≃ₜ Plane :=
  baseHomeomorph.symm.trans
    SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph

def regularTargetOpen (b : Regular) (U : Opens Base) : Opens Regular :=
  ⟨Subtype.val ⁻¹' ((U : Set Base) ∩ (ambientPatchAt b : Set Base)),
    (U.isOpen.inter (ambientPatchAt b).isOpen).preimage continuous_subtype_val⟩

def planeTargetOpen (b : Regular) (U : Opens Base) : Opens Plane :=
  ⟨regularPlaneHomeomorph '' (regularTargetOpen b U : Set Regular),
    regularPlaneHomeomorph.isOpenMap _ (regularTargetOpen b U).isOpen⟩

def complexTargetOpen (b : Regular) (U : Opens Base) : Opens ℂ :=
  ⟨Subtype.val '' (planeTargetOpen b U : Set Plane),
    SpecialPeriods.Triangle.twicePuncturedPlaneDomain.isOpen.isOpenMap_subtype_val
      _ (planeTargetOpen b U).isOpen⟩

def regularCenter (b : Regular) : Plane := regularPlaneHomeomorph b

theorem regularCenter_mem_planeTargetOpen (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : regularCenter b ∈ planeTargetOpen b U := by
  refine ⟨b, ?_, rfl⟩
  exact ⟨hb, mem_ambientPatchAt b⟩

theorem regularCenter_mem_complexTargetOpen (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : (regularCenter b : ℂ) ∈ complexTargetOpen b U := by
  exact ⟨regularCenter b, regularCenter_mem_planeTargetOpen b U hb, rfl⟩

theorem exists_compactBallRadius (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (regularCenter b : ℂ) r ⊆ complexTargetOpen b U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (complexTargetOpen b U).isOpen
    (regularCenter b : ℂ) (regularCenter_mem_complexTargetOpen b U hb)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball

def compactBallRadius (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) : ℝ :=
  Classical.choose (exists_compactBallRadius b U hb)

theorem compactBallRadius_pos (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    0 < compactBallRadius b U hb :=
  (Classical.choose_spec (exists_compactBallRadius b U hb)).1

theorem compactBall_subset_target (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    Metric.closedBall (regularCenter b : ℂ) (compactBallRadius b U hb) ⊆
      complexTargetOpen b U :=
  (Classical.choose_spec (exists_compactBallRadius b U hb)).2

abbrev CompactBall (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) : Type :=
  Metric.closedBall (regularCenter b : ℂ) (compactBallRadius b U hb)

noncomputable instance compactBallContractible (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : ContractibleSpace (CompactBall b U hb) :=
  Metric.contractibleSpace_closedBall (compactBallRadius_pos b U hb).le

instance compactBallCompact (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactSpace (CompactBall b U hb) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def compactBallToPlane (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBall b U hb) : Plane :=
  ⟨x.1, by
    obtain ⟨z, -, hzx⟩ := compactBall_subset_target b U hb x.2
    rw [← hzx]
    exact z.2⟩

@[simp]
theorem compactBallToPlane_val (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBall b U hb) : (compactBallToPlane b U hb x : ℂ) = x.1 := rfl

theorem compactBallToPlane_mem_target (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : CompactBall b U hb) :
    compactBallToPlane b U hb x ∈ planeTargetOpen b U := by
  obtain ⟨z, hz, hzx⟩ := compactBall_subset_target b U hb x.2
  have heq : z = compactBallToPlane b U hb x := Subtype.ext hzx
  rwa [← heq]

theorem compactBallToPlane_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactBallToPlane b U hb) :=
  continuous_subtype_val.subtype_mk _

theorem compactBallToPlane_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (compactBallToPlane b U hb) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z : Plane ↦ (z : ℂ)) hxy

def compactBallToRegular (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb → Regular :=
  fun x ↦ regularPlaneHomeomorph.symm (compactBallToPlane b U hb x)

def compactBallToBase (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb → Base :=
  fun x ↦ (compactBallToRegular b U hb x).1

theorem compactBallToBase_mem (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBall b U hb) :
    compactBallToBase b U hb x ∈ U ∧
      compactBallToBase b U hb x ∈ ambientPatchAt b := by
  obtain ⟨r, hr, hre⟩ := compactBallToPlane_mem_target b U hb x
  have hr' : compactBallToRegular b U hb x = r := by
    change regularPlaneHomeomorph.symm (compactBallToPlane b U hb x) = r
    rw [← hre, regularPlaneHomeomorph.symm_apply_apply]
  change (compactBallToRegular b U hb x).1 ∈ U ∧
    (compactBallToRegular b U hb x).1 ∈ ambientPatchAt b
  rw [hr']
  exact hr

theorem compactBallToBase_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactBallToBase b U hb) :=
  continuous_subtype_val.comp
    (regularPlaneHomeomorph.symm.continuous.comp
      (compactBallToPlane_continuous b U hb))

theorem compactBallToBase_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (compactBallToBase b U hb) := by
  intro x y hxy
  apply compactBallToPlane_injective b U hb
  apply regularPlaneHomeomorph.symm.injective
  apply Subtype.ext
  exact hxy

def compactBallCenter (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb :=
  ⟨(regularCenter b : ℂ), by simp [compactBallRadius_pos b U hb |>.le]⟩

theorem compactBallToBase_center (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    compactBallToBase b U hb (compactBallCenter b U hb) = b.1 := by
  change (regularPlaneHomeomorph.symm
    (compactBallToPlane b U hb (compactBallCenter b U hb))).1 = b.1
  have hp : compactBallToPlane b U hb (compactBallCenter b U hb) = regularCenter b :=
    Subtype.ext rfl
  rw [hp]
  exact congrArg Subtype.val (regularPlaneHomeomorph.symm_apply_apply b)

def compactBallMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (CompactBall b U hb) ⟶ TopCat.of Base :=
  TopCat.ofHom ⟨compactBallToBase b U hb, compactBallToBase_continuous b U hb⟩

def zeroFibreHomeomorph (b : Regular) :
    (CenterFamily.projection 0 ⁻¹' {b.1}) ≃ₜ RealTorus₄ :=
  DiagonalQuotient.fibreHomeomorphOfLocalTrivializations
    (CenterFamily.projection 0) (fun _ : Unit ↦ ambientPatchAt b)
    (fun _ ↦ zeroPatchHomeomorph b)
    (fun _ ↦ zeroPatchHomeomorph_projection b) () b.1 (mem_ambientPatchAt b)

def compactBallPatchPoint (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : CompactBall b U hb) : ambientPatchAt b :=
  ⟨compactBallToBase b U hb x, (compactBallToBase_mem b U hb x).2⟩

theorem compactBallPatchPoint_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactBallPatchPoint b U hb) :=
  (compactBallToBase_continuous b U hb).subtype_mk _

def compactProductToZeroPatch (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb × RealTorus₄ → zeroPatchPreimage b :=
  fun p ↦ (zeroPatchHomeomorph b).symm (compactBallPatchPoint b U hb p.1, p.2)

theorem compactProductToZeroPatch_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactProductToZeroPatch b U hb) :=
  (zeroPatchHomeomorph b).symm.continuous.comp
    ((compactBallPatchPoint_continuous b U hb).fst'.prodMk continuous_snd)

theorem compactProductToZeroPatch_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (compactProductToZeroPatch b U hb) := by
  intro x y hxy
  have hp := (zeroPatchHomeomorph b).symm.injective hxy
  exact Prod.ext
    (compactBallToBase_injective b U hb (congrArg (fun q ↦ q.1.1) hp))
    (congrArg (fun q : ambientPatchAt b × RealTorus₄ ↦ q.2) hp)

def compactProductToZero (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb × RealTorus₄ → CenterFamily.CenterSpace 0 :=
  fun p ↦ (compactProductToZeroPatch b U hb p).1

theorem compactProductToZero_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactProductToZero b U hb) :=
  continuous_subtype_val.comp (compactProductToZeroPatch_continuous b U hb)

theorem compactProductToZero_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (compactProductToZero b U hb) := by
  intro x y hxy
  apply compactProductToZeroPatch_injective b U hb
  apply Subtype.ext
  exact hxy

theorem compactProductToZero_projection (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (p : CompactBall b U hb × RealTorus₄) :
    CenterFamily.projection 0 (compactProductToZero b U hb p) =
      compactBallToBase b U hb p.1 := by
  have hp := zeroPatchHomeomorph_projection b (compactProductToZeroPatch b U hb p)
  have he : zeroPatchHomeomorph b (compactProductToZeroPatch b U hb p) =
      (compactBallPatchPoint b U hb p.1, p.2) := by
    change zeroPatchHomeomorph b ((zeroPatchHomeomorph b).symm _) = _
    exact (zeroPatchHomeomorph b).apply_symm_apply _
  exact hp.symm.trans (congrArg (fun q ↦ q.1.1) he)

def compactProductMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (CompactBall b U hb × RealTorus₄) ⟶
      CenterFamily.CenterSpace 0 :=
  TopCat.ofHom ⟨compactProductToZero b U hb, compactProductToZero_continuous b U hb⟩

theorem compactProductMap_isClosedMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsClosedMap (compactProductMap b U hb) :=
  (compactProductMap b U hb).hom.continuous.isClosedMap

theorem compactProductMap_finite_fibres (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : CenterFamily.CenterSpace 0) :
    ((compactProductMap b U hb) ⁻¹' ({x} : Set (CenterFamily.CenterSpace 0))).Finite :=
  Set.Finite.preimage (compactProductToZero_injective b U hb).injOn
    (Set.finite_singleton x)

end W4W1.CenterRegularCompactBallZero
