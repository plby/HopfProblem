/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterFamily

/-!
# Zero-centre regular local product charts

This CHARGED module gives explicit product charts for the regular part of the literal zero-centre
carrier. It transports the existing regular-family quotient trivializations to neighborhoods in
`W4W1.CenterFamily.CenterSpace 0` and records their projection formula.

The construction is local and only concerns `ell = 0`. It makes no sheaf-cohomology,
proper-base-change, local-system, transfer, or six-sphere-recognition claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory

namespace W4W1.CenterRegularLocalProductZero



attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace

abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace
abbrev Regular := SpecialPeriods.Threefold.regularPatch
abbrev QuotientBase := SpecialPeriods.TriangleRegularQuotient
abbrev D := SpecialPeriods.Threefold.regularFamilyData
  SpecialPeriods.specialPeriodMap
  SpecialPeriods.specialPeriodMap_generator₁
  SpecialPeriods.specialPeriodMap_generator₂

def baseHomeomorph : D.BaseSpace ≃ₜ Regular := by
  change QuotientBase ≃ₜ Regular
  exact SpecialPeriods.Threefold.regularBiholomorph.toHomeomorph

theorem covering : IsQuotientCoveringMap D.baseQuotient SpecialPeriods.TriangleGroup :=
  PeriodFamily.regularCovering SpecialPeriods.specialPeriodMap
    SpecialPeriods.specialPeriodMap_generator₁
    SpecialPeriods.specialPeriodMap_generator₂

def quotientPoint (b : Regular) : D.BaseSpace :=
  baseHomeomorph.symm b

def liftPoint (b : Regular) : SpecialPeriods.TriangleRegularPoint :=
  Classical.choose (covering.surjective (quotientPoint b))

theorem baseQuotient_liftPoint (b : Regular) :
    D.baseQuotient (liftPoint b) = quotientPoint b :=
  Classical.choose_spec (covering.surjective (quotientPoint b))

def quotientPatch (b : Regular) : Opens D.BaseSpace :=
  DiagonalQuotient.patch covering (liftPoint b)

theorem quotientPoint_mem_patch (b : Regular) : quotientPoint b ∈ quotientPatch b := by
  rw [← baseQuotient_liftPoint b]
  exact DiagonalQuotient.baseQuotient_mem_patch covering (liftPoint b)

def regularToQuotient : TopCat.of Regular ⟶ TopCat.of D.BaseSpace :=
  TopCat.ofHom ⟨baseHomeomorph.symm, baseHomeomorph.symm.continuous⟩

def regularPatchAt (b : Regular) : Opens Regular :=
  (Opens.map regularToQuotient).obj (quotientPatch b)

theorem mem_regularPatchAt (b : Regular) : b ∈ regularPatchAt b := by
  change quotientPoint b ∈ quotientPatch b
  exact quotientPoint_mem_patch b

def ambientPatchAt (b : Regular) : Opens Base :=
  ⟨Subtype.val '' (regularPatchAt b : Set Regular),
    SpecialPeriods.Threefold.regularPatch.isOpen.isOpenMap_subtype_val
      _ (regularPatchAt b).isOpen⟩

theorem mem_ambientPatchAt (b : Regular) : b.1 ∈ ambientPatchAt b :=
  ⟨b, mem_regularPatchAt b, rfl⟩

theorem ambientPatchAt_le_regular (b : Regular) :
    ambientPatchAt b ≤ SpecialPeriods.Threefold.regularPatch := by
  rintro x ⟨y, _, rfl⟩
  exact y.property

def regularPatchToAmbientPatch (b : Regular) :
    regularPatchAt b ≃ₜ ambientPatchAt b :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage
      (regularPatchAt b : Set Regular)).trans
    (Homeomorph.setCongr rfl)

@[simp]
theorem regularPatchToAmbientPatch_apply (b : Regular) (x : regularPatchAt b) :
    (regularPatchToAmbientPatch b x).1 = x.1.1 := rfl

def quotientPatchToRegularPatch (b : Regular) : quotientPatch b ≃ₜ regularPatchAt b :=
  baseHomeomorph.subtype
    (p := fun q => q ∈ quotientPatch b)
    (q := fun r => r ∈ regularPatchAt b)
    (fun q => by
      change q ∈ quotientPatch b ↔
        baseHomeomorph.symm (baseHomeomorph q) ∈ quotientPatch b
      simp)

theorem specialProjection_preimage_patch (b : Regular) :
    SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
        (regularPatchAt b : Set Regular) =
      D.projection ⁻¹' (quotientPatch b : Set D.BaseSpace) := by
  ext x
  change
    baseHomeomorph.symm (baseHomeomorph (D.projection x)) ∈ quotientPatch b ↔
      D.projection x ∈ quotientPatch b
  simp

def specialPatchHomeomorph (b : Regular) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
      (regularPatchAt b : Set Regular)) ≃ₜ
      (regularPatchAt b × RealTorus₄) := by
  letI := SpecialPeriods.triangleTorusAction
  letI := SpecialPeriods.triangleTorusAction_continuous
  exact
    (Homeomorph.setCongr (specialProjection_preimage_patch b)).trans
      ((DiagonalQuotient.patchHomeomorph covering (liftPoint b)).trans
        ((quotientPatchToRegularPatch b).prodCongr (Homeomorph.refl RealTorus₄)))

theorem specialPatchHomeomorph_projection (b : Regular)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
      (regularPatchAt b : Set Regular)) :
    (specialPatchHomeomorph b x).1.1 =
      SpecialPeriods.Threefold.specialRegularFamilyProjection x.1 := by
  let _ := SpecialPeriods.triangleTorusAction
  let _ := SpecialPeriods.triangleTorusAction_continuous
  let y := (Homeomorph.setCongr (specialProjection_preimage_patch b)) x
  have hp := DiagonalQuotient.patchHomeomorph_projection (F := RealTorus₄)
    covering (liftPoint b) y
  dsimp [specialPatchHomeomorph, quotientPatchToRegularPatch]
  change baseHomeomorph
      ((DiagonalQuotient.patchHomeomorph (F := RealTorus₄)
        covering (liftPoint b) y).1.1) =
    baseHomeomorph (D.projection x.1)
  exact congrArg baseHomeomorph hp

theorem specialProjectionToBase_preimage_ambientPatch (b : Regular) :
    SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
        (ambientPatchAt b : Set Base) =
      SpecialPeriods.Threefold.specialRegularFamilyProjection ⁻¹'
        (regularPatchAt b : Set Regular) := by
  ext x
  constructor
  · rintro ⟨q, hq, heq⟩
    have hval : q.1 =
        (SpecialPeriods.Threefold.specialRegularFamilyProjection x).1 := heq
    have hqeq : q = SpecialPeriods.Threefold.specialRegularFamilyProjection x :=
      Subtype.ext hval
    change SpecialPeriods.Threefold.specialRegularFamilyProjection x ∈ regularPatchAt b
    rw [← hqeq]
    exact hq
  · intro hx
    exact ⟨SpecialPeriods.Threefold.specialRegularFamilyProjection x, hx, rfl⟩

def specialAmbientPatchHomeomorph (b : Regular) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAt b : Set Base)) ≃ₜ
      (ambientPatchAt b × RealTorus₄) :=
  (Homeomorph.setCongr (specialProjectionToBase_preimage_ambientPatch b)).trans
    ((specialPatchHomeomorph b).trans
      ((regularPatchToAmbientPatch b).prodCongr (Homeomorph.refl RealTorus₄)))

theorem specialAmbientPatchHomeomorph_projection (b : Regular)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAt b : Set Base)) :
    (specialAmbientPatchHomeomorph b x).1.1 =
      SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase x.1 := by
  change
    ((specialPatchHomeomorph b
      ((Homeomorph.setCongr (specialProjectionToBase_preimage_ambientPatch b)) x)).1.1).1 = _
  exact congrArg Subtype.val
    (specialPatchHomeomorph_projection b
      ((Homeomorph.setCongr (specialProjectionToBase_preimage_ambientPatch b)) x))

abbrev zeroRegularPreimage : Set (CenterFamily.CenterSpace 0) :=
  CenterFamily.projection 0 ⁻¹'
    (SpecialPeriods.Threefold.regularPatch : Set Base)

def zeroRegularPreimageHomeomorph :
    SpecialPeriods.Threefold.SpecialRegularFamily ≃ₜ zeroRegularPreimage :=
  (CenterFamily.twistedStar 0).toData.patchHomeomorph Option.none

theorem zeroRegularPreimageHomeomorph_projection
    (x : SpecialPeriods.Threefold.SpecialRegularFamily) :
    CenterFamily.projection 0 (zeroRegularPreimageHomeomorph x).1 =
      SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase x :=
  (CenterFamily.twistedStar 0).toData.projection_inclusion Option.none x

abbrev zeroPatchPreimage (b : Regular) : Set (CenterFamily.CenterSpace 0) :=
  CenterFamily.projection 0 ⁻¹' (ambientPatchAt b : Set Base)

theorem zeroPatchPreimage_le_regular (b : Regular) :
    zeroPatchPreimage b ⊆ zeroRegularPreimage := by
  intro x hx
  exact ambientPatchAt_le_regular b hx

def specialToZeroPatchHomeomorph (b : Regular) :
    (SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAt b : Set Base)) ≃ₜ zeroPatchPreimage b := by
  let e := zeroRegularPreimageHomeomorph.subtype
    (p := fun x => SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase x ∈
      ambientPatchAt b)
    (q := fun x => CenterFamily.projection 0 x.1 ∈ ambientPatchAt b)
    (fun x => by rw [zeroRegularPreimageHomeomorph_projection x])
  have hset :
      {x : zeroRegularPreimage |
        CenterFamily.projection 0 x.1 ∈ ambientPatchAt b} =
        (Subtype.val : zeroRegularPreimage → CenterFamily.CenterSpace 0) ⁻¹'
          zeroPatchPreimage b := by
    rfl
  exact e.trans ((Homeomorph.setCongr hset).trans
    (SpecialPeriods.Threefold.subspacePreimageHomeomorph
      (zeroPatchPreimage_le_regular b)))

@[simp]
theorem specialToZeroPatchHomeomorph_apply_val (b : Regular)
    (x : SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase ⁻¹'
      (ambientPatchAt b : Set Base)) :
    (specialToZeroPatchHomeomorph b x).1 =
      (zeroRegularPreimageHomeomorph x.1).1 := rfl

def zeroPatchHomeomorph (b : Regular) :
    zeroPatchPreimage b ≃ₜ (ambientPatchAt b × RealTorus₄) :=
  (specialToZeroPatchHomeomorph b).symm.trans
    (specialAmbientPatchHomeomorph b)

theorem zeroPatchHomeomorph_projection (b : Regular) (x : zeroPatchPreimage b) :
    (zeroPatchHomeomorph b x).1.1 = CenterFamily.projection 0 x.1 := by
  let y := (specialToZeroPatchHomeomorph b).symm x
  calc
    (zeroPatchHomeomorph b x).1.1 =
        SpecialPeriods.Threefold.specialRegularFamilyProjectionToBase y.1 :=
      specialAmbientPatchHomeomorph_projection b y
    _ = CenterFamily.projection 0 (zeroRegularPreimageHomeomorph y.1).1 :=
      (zeroRegularPreimageHomeomorph_projection y.1).symm
    _ = CenterFamily.projection 0 x.1 := by
      congr 1
      exact (specialToZeroPatchHomeomorph_apply_val b y).symm.trans
        (congrArg Subtype.val
          ((specialToZeroPatchHomeomorph b).apply_symm_apply x))

end W4W1.CenterRegularLocalProductZero
