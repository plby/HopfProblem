/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterRegularCompactBallZero
import W4W1.CoreAH1LocalSystem.ZeroFibreMarking
import W4W1.CoreAH1LocalSystem.DiagonalQuotientPatchFibreMarking

/-!
# A zero-centre product chart based at a displayed cover lift

The existing local product chart chooses a lift by classical choice.  For the local-system
comparison we instead base the same diagonal-quotient chart at the displayed lift supplied by
the free cover, so its torus coordinate is definitionally coherent with the pointwise marking.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CoreAH1LocalSystem.LocalProductChart

open W4W1.CenterRegularLocalProductZero
open W4W1.CoreAH1LocalSystem.ZeroFibreMarking

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous

/-- Quotient-base patch obtained from the local inverse at a displayed lift. -/
def quotientPatchAtLift (z : SpecialPeriods.TriangleRegularPoint) : Opens D.BaseSpace :=
  DiagonalQuotient.patch covering z

/-- The same patch in the regular base. -/
def regularPatchAtLift (z : SpecialPeriods.TriangleRegularPoint) : Opens Regular :=
  (Opens.map regularToQuotient).obj (quotientPatchAtLift z)

/-- The displayed regular patch as an ambient open of the compactified base. -/
def ambientPatchAtLift (z : SpecialPeriods.TriangleRegularPoint) : Opens Base :=
  ⟨Subtype.val '' (regularPatchAtLift z : Set Regular),
    SpecialPeriods.Threefold.regularPatch.isOpen.isOpenMap_subtype_val
      _ (regularPatchAtLift z).isOpen⟩

theorem mem_regularPatchAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) : b ∈ regularPatchAtLift z := by
  change quotientPoint b ∈ DiagonalQuotient.patch covering z
  rw [← hz]
  exact DiagonalQuotient.baseQuotient_mem_patch covering z

theorem mem_ambientPatchAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) : b.1 ∈ ambientPatchAtLift z :=
  ⟨b, mem_regularPatchAtLift b z hz, rfl⟩

theorem ambientPatchAtLift_le_regular (z : SpecialPeriods.TriangleRegularPoint) :
    ambientPatchAtLift z ≤ SpecialPeriods.Threefold.regularPatch := by
  rintro _ ⟨q, _, rfl⟩
  exact q.2

/-- Identify the regular-subspace patch with its ambient image. -/
def regularPatchToAmbientPatchAtLift (z : SpecialPeriods.TriangleRegularPoint) :
    regularPatchAtLift z ≃ₜ ambientPatchAtLift z :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage
      (regularPatchAtLift z : Set Regular)).trans
    (Homeomorph.setCongr rfl)

@[simp]
theorem regularPatchToAmbientPatchAtLift_apply
    (z : SpecialPeriods.TriangleRegularPoint) (x : regularPatchAtLift z) :
    (regularPatchToAmbientPatchAtLift z x).1 = x.1.1 := rfl

/-- Transport the quotient patch through the regular-base homeomorphism. -/
def quotientPatchToRegularPatchAtLift (z : SpecialPeriods.TriangleRegularPoint) :
    quotientPatchAtLift z ≃ₜ regularPatchAtLift z :=
  baseHomeomorph.subtype
    (p := fun q => q ∈ quotientPatchAtLift z)
    (q := fun r => r ∈ regularPatchAtLift z)
    (fun q => by
      change q ∈ quotientPatchAtLift z ↔
        baseHomeomorph.symm (baseHomeomorph q) ∈ quotientPatchAtLift z
      simp)

theorem specialProjection_preimage_patchAtLift
    (z : SpecialPeriods.TriangleRegularPoint) :
    SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
        (regularPatchAtLift z : Set Regular) =
      D.projection ⁻¹' (quotientPatchAtLift z : Set D.BaseSpace) := by
  ext x
  change
    baseHomeomorph.symm (baseHomeomorph (D.projection x)) ∈ quotientPatchAtLift z ↔
      D.projection x ∈ quotientPatchAtLift z
  simp

/-- The regular-family product chart based at the displayed lift. -/
def specialPatchHomeomorphAtLift (z : SpecialPeriods.TriangleRegularPoint) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
      (regularPatchAtLift z : Set Regular)) ≃ₜ
      (regularPatchAtLift z × RealTorus₄) :=
  (Homeomorph.setCongr (specialProjection_preimage_patchAtLift z)).trans
    ((DiagonalQuotient.patchHomeomorph covering z).trans
      ((quotientPatchToRegularPatchAtLift z).prodCongr
        (Homeomorph.refl RealTorus₄)))

theorem specialPatchHomeomorphAtLift_projection
    (z : SpecialPeriods.TriangleRegularPoint)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
      (regularPatchAtLift z : Set Regular)) :
    (specialPatchHomeomorphAtLift z x).1.1 =
      SpecialPeriods.Threefold.specialRegularFamilyProjection x.1 := by
  let y := (Homeomorph.setCongr (specialProjection_preimage_patchAtLift z)) x
  have hp := DiagonalQuotient.patchHomeomorph_projection (F := RealTorus₄)
    covering z y
  dsimp [specialPatchHomeomorphAtLift, quotientPatchToRegularPatchAtLift]
  change baseHomeomorph
      ((DiagonalQuotient.patchHomeomorph (F := RealTorus₄) covering z y).1.1) =
    baseHomeomorph (D.projection x.1)
  exact congrArg baseHomeomorph hp

theorem specialProjectionToBase_preimage_ambientPatchAtLift
    (z : SpecialPeriods.TriangleRegularPoint) :
    SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
        (ambientPatchAtLift z : Set Base) =
      SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
        (regularPatchAtLift z : Set Regular) := by
  ext x
  constructor
  · rintro ⟨q, hq, heq⟩
    have hqeq : q = SpecialPeriods.Threefold.specialRegularFamilyProjection x :=
      Subtype.ext heq
    change SpecialPeriods.Threefold.specialRegularFamilyProjection x ∈
      regularPatchAtLift z
    rw [← hqeq]
    exact hq
  · intro hx
    exact ⟨SpecialPeriods.Threefold.specialRegularFamilyProjection x, hx, rfl⟩

/-- Ambient-base form of the displayed-lift product chart. -/
def specialAmbientPatchHomeomorphAtLift
    (z : SpecialPeriods.TriangleRegularPoint) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAtLift z : Set Base)) ≃ₜ
      (ambientPatchAtLift z × RealTorus₄) :=
  (Homeomorph.setCongr
      (specialProjectionToBase_preimage_ambientPatchAtLift z)).trans
    ((specialPatchHomeomorphAtLift z).trans
      ((regularPatchToAmbientPatchAtLift z).prodCongr
        (Homeomorph.refl RealTorus₄)))

theorem specialAmbientPatchHomeomorphAtLift_projection
    (z : SpecialPeriods.TriangleRegularPoint)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAtLift z : Set Base)) :
    (specialAmbientPatchHomeomorphAtLift z x).1.1 =
      SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase x.1 := by
  change
    ((specialPatchHomeomorphAtLift z
      ((Homeomorph.setCongr
        (specialProjectionToBase_preimage_ambientPatchAtLift z)) x)).1.1).1 = _
  exact congrArg Subtype.val
    (specialPatchHomeomorphAtLift_projection z
      ((Homeomorph.setCongr
        (specialProjectionToBase_preimage_ambientPatchAtLift z)) x))

/-- Zero-centre preimage of the displayed-lift patch. -/
abbrev zeroPatchPreimageAtLift (z : SpecialPeriods.TriangleRegularPoint) :
    Set (W4W1.CenterFamily.CenterSpace 0) :=
  W4W1.CenterFamily.projection 0 ⁻¹' (ambientPatchAtLift z : Set Base)

theorem zeroPatchPreimageAtLift_le_regular
    (z : SpecialPeriods.TriangleRegularPoint) :
    zeroPatchPreimageAtLift z ⊆ zeroRegularPreimage := by
  intro x hx
  exact ambientPatchAtLift_le_regular z hx

/-- Transport the displayed-lift chart from the regular family to the literal zero-centre
carrier. -/
def specialToZeroPatchHomeomorphAtLift
    (z : SpecialPeriods.TriangleRegularPoint) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAtLift z : Set Base)) ≃ₜ zeroPatchPreimageAtLift z := by
  let e := zeroRegularPreimageHomeomorph.subtype
    (p := fun x => SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase x ∈
      ambientPatchAtLift z)
    (q := fun x => W4W1.CenterFamily.projection 0 x.1 ∈ ambientPatchAtLift z)
    (fun x => by rw [zeroRegularPreimageHomeomorph_projection x])
  have hset :
      {x : zeroRegularPreimage |
        W4W1.CenterFamily.projection 0 x.1 ∈ ambientPatchAtLift z} =
        (Subtype.val : zeroRegularPreimage → W4W1.CenterFamily.CenterSpace 0) ⁻¹'
          zeroPatchPreimageAtLift z := by
    rfl
  exact e.trans ((Homeomorph.setCongr hset).trans
    (SpecialPeriods.Threefold.subspacePreimageHomeomorph
      (zeroPatchPreimageAtLift_le_regular z)))

@[simp]
theorem specialToZeroPatchHomeomorphAtLift_apply_val
    (z : SpecialPeriods.TriangleRegularPoint)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAtLift z : Set Base)) :
    (specialToZeroPatchHomeomorphAtLift z x).1 =
      (zeroRegularPreimageHomeomorph x.1).1 := rfl

/-- Literal zero-centre product chart whose torus coordinate is based at `z`. -/
def zeroPatchHomeomorphAtLift (z : SpecialPeriods.TriangleRegularPoint) :
    zeroPatchPreimageAtLift z ≃ₜ (ambientPatchAtLift z × RealTorus₄) :=
  (specialToZeroPatchHomeomorphAtLift z).symm.trans
    (specialAmbientPatchHomeomorphAtLift z)

theorem zeroPatchHomeomorphAtLift_projection
    (z : SpecialPeriods.TriangleRegularPoint) (x : zeroPatchPreimageAtLift z) :
    (zeroPatchHomeomorphAtLift z x).1.1 =
      W4W1.CenterFamily.projection 0 x.1 := by
  let y := (specialToZeroPatchHomeomorphAtLift z).symm x
  calc
    (zeroPatchHomeomorphAtLift z x).1.1 =
        SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase y.1 :=
      specialAmbientPatchHomeomorphAtLift_projection z y
    _ = W4W1.CenterFamily.projection 0
        (zeroRegularPreimageHomeomorph y.1).1 :=
      (zeroRegularPreimageHomeomorph_projection y.1).symm
    _ = W4W1.CenterFamily.projection 0 x.1 := by
      congr 1
      exact (specialToZeroPatchHomeomorphAtLift_apply_val z y).symm.trans
        (congrArg Subtype.val
          ((specialToZeroPatchHomeomorphAtLift z).apply_symm_apply x))

/-- Regard a point of the literal fibre over `b` as a point in the product-chart domain based
at a displayed lift of `b`. -/
def zeroFibreToPatchAtLift
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (x : zeroFibre b) :
    zeroPatchPreimageAtLift z :=
  ⟨x.1, by
    change W4W1.CenterFamily.projection 0 x.1 ∈ ambientPatchAtLift z
    rw [Set.mem_singleton_iff.mp x.2]
    exact mem_ambientPatchAtLift b z hz⟩

@[simp]
theorem zeroFibreToPatchAtLift_val
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (x : zeroFibre b) :
    (zeroFibreToPatchAtLift b z hz x).1 = x.1 := rfl

/-- The displayed-lift product chart restricts on the literal fibre to the coherent marking
defined from the same lift. -/
theorem zeroPatchHomeomorphAtLift_fibre_coordinate
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (x : zeroFibre b) :
    (zeroPatchHomeomorphAtLift z (zeroFibreToPatchAtLift b z hz x)).2 =
      coherentZeroFibreHomeomorph b z hz x := by
  rfl

/-- Pair-valued form of `zeroPatchHomeomorphAtLift_fibre_coordinate`: on the fibre over `b`,
the displayed-lift chart is the constant base coordinate paired with the coherent marking. -/
theorem zeroPatchHomeomorphAtLift_fibre
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (x : zeroFibre b) :
    zeroPatchHomeomorphAtLift z (zeroFibreToPatchAtLift b z hz x) =
      (⟨b.1, mem_ambientPatchAtLift b z hz⟩,
        coherentZeroFibreHomeomorph b z hz x) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [zeroPatchHomeomorphAtLift_projection]
    exact Set.mem_singleton_iff.mp x.2
  · exact zeroPatchHomeomorphAtLift_fibre_coordinate b z hz x

/-- The lift of a regular point selected by the local inverse of the chart based at `z`. -/
def localLiftAtRegularPoint
    (z : SpecialPeriods.TriangleRegularPoint) (b : Regular)
    (hb : b ∈ regularPatchAtLift z) : SpecialPeriods.TriangleRegularPoint :=
  DiagonalQuotient.localLiftInPatch covering z
    ((quotientPatchToRegularPatchAtLift z).symm ⟨b, hb⟩)

theorem localLiftAtRegularPoint_baseQuotient
    (z : SpecialPeriods.TriangleRegularPoint) (b : Regular)
    (hb : b ∈ regularPatchAtLift z) :
    D.baseQuotient (localLiftAtRegularPoint z b hb) = quotientPoint b := by
  exact DiagonalQuotient.localLiftInPatch_baseQuotient covering z
    ((quotientPatchToRegularPatchAtLift z).symm ⟨b, hb⟩)

/-- A point of any literal fibre lying over the displayed-lift chart. -/
def zeroFibreToPatchOfMem
    (z : SpecialPeriods.TriangleRegularPoint) (b : Regular)
    (hb : b ∈ regularPatchAtLift z) (x : zeroFibre b) :
    zeroPatchPreimageAtLift z :=
  ⟨x.1, by
    change W4W1.CenterFamily.projection 0 x.1 ∈ ambientPatchAtLift z
    rw [Set.mem_singleton_iff.mp x.2]
    exact ⟨b, hb, rfl⟩⟩

/-- On every fibre in the patch, the chart coordinate is the coherent marking based at the
local lift selected by the same patch. -/
theorem zeroPatchHomeomorphAtLift_fibre_coordinate_of_mem
    (z : SpecialPeriods.TriangleRegularPoint) (b : Regular)
    (hb : b ∈ regularPatchAtLift z) (x : zeroFibre b) :
    (zeroPatchHomeomorphAtLift z (zeroFibreToPatchOfMem z b hb x)).2 =
      coherentZeroFibreHomeomorph b (localLiftAtRegularPoint z b hb)
        (localLiftAtRegularPoint_baseQuotient z b hb) x := by
  let q := (quotientPatchToRegularPatchAtLift z).symm ⟨b, hb⟩
  let y := zeroFibreRegularFamilyHomeomorph b x
  have h := DiagonalQuotient.patchHomeomorph_fibre_coordinate covering z q y
  exact h

theorem zeroPatchHomeomorphAtLift_fibre_of_mem
    (z : SpecialPeriods.TriangleRegularPoint) (b : Regular)
    (hb : b ∈ regularPatchAtLift z) (x : zeroFibre b) :
    zeroPatchHomeomorphAtLift z (zeroFibreToPatchOfMem z b hb x) =
      (⟨b.1, ⟨b, hb, rfl⟩⟩,
        coherentZeroFibreHomeomorph b (localLiftAtRegularPoint z b hb)
          (localLiftAtRegularPoint_baseQuotient z b hb) x) := by
  apply Prod.ext
  · apply Subtype.ext
    rw [zeroPatchHomeomorphAtLift_projection]
    exact Set.mem_singleton_iff.mp x.2
  · exact zeroPatchHomeomorphAtLift_fibre_coordinate_of_mem z b hb x

end W4W1.CoreAH1LocalSystem.LocalProductChart
