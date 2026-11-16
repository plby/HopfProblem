/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterRegularCompactBallZero
import W4W1.CoreAH1LocalSystem.DiagonalQuotientFibreMarking

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory


namespace W4W1.CoreAH1LocalSystem.ZeroFibreMarking

open W4W1.CenterRegularLocalProductZero

attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous

abbrev zeroFibre (b : Regular) := W4W1.CenterFamily.projection 0 ⁻¹' {b.1}

/-- A literal zero-fibre point, regarded as a point of the regular zero-centre locus. -/
def zeroFibreToRegularPreimage (b : Regular) (x : zeroFibre b) : zeroRegularPreimage :=
  ⟨x.1, by
    change W4W1.CenterFamily.projection 0 x.1 ∈
      (SpecialPeriods.Threefold.regularPatch : Set Base)
    rw [Set.mem_singleton_iff.mp x.2]
    exact b.2⟩

@[simp]
theorem zeroFibreToRegularPreimage_val (b : Regular) (x : zeroFibre b) :
    (zeroFibreToRegularPreimage b x).1 = x.1 := rfl

/-- The corresponding point of the diagonal-quotient regular family. -/
def zeroFibreToRegularFamily (b : Regular) (x : zeroFibre b) : D.Space :=
  zeroRegularPreimageHomeomorph.symm (zeroFibreToRegularPreimage b x)

theorem zeroFibreToRegularFamily_projection (b : Regular) (x : zeroFibre b) :
    D.projection (zeroFibreToRegularFamily b x) = quotientPoint b := by
  apply baseHomeomorph.injective
  change baseHomeomorph (D.projection (zeroFibreToRegularFamily b x)) =
    baseHomeomorph (baseHomeomorph.symm b)
  rw [baseHomeomorph.apply_symm_apply b]
  apply Subtype.ext
  have hproj := zeroRegularPreimageHomeomorph_projection
    (zeroFibreToRegularFamily b x)
  change W4W1.CenterFamily.projection 0
      (zeroRegularPreimageHomeomorph (zeroFibreToRegularFamily b x)).1 =
    (baseHomeomorph (D.projection (zeroFibreToRegularFamily b x))).1 at hproj
  have hinv := zeroRegularPreimageHomeomorph.apply_symm_apply
    (zeroFibreToRegularPreimage b x)
  change
    (baseHomeomorph (D.projection (zeroFibreToRegularFamily b x))).1 = b.1
  rw [← hproj]
  change W4W1.CenterFamily.projection 0
      (zeroRegularPreimageHomeomorph
        (zeroRegularPreimageHomeomorph.symm (zeroFibreToRegularPreimage b x))).1 = b.1
  rw [hinv]
  exact Set.mem_singleton_iff.mp x.2

/-- The literal zero fibre is canonically homeomorphic to the corresponding fibre of the
diagonal-quotient regular family.  This homeomorphism is independent of any lift of the base. -/
def zeroFibreRegularFamilyHomeomorph (b : Regular) :
    zeroFibre b ≃ₜ (D.projection ⁻¹' {quotientPoint b}) where
  toFun x := ⟨zeroFibreToRegularFamily b x,
    Set.mem_singleton_iff.mpr (zeroFibreToRegularFamily_projection b x)⟩
  invFun y :=
    ⟨(zeroRegularPreimageHomeomorph y.1).1, by
      apply Set.mem_singleton_iff.mpr
      have hproj := zeroRegularPreimageHomeomorph_projection y.1
      change W4W1.CenterFamily.projection 0 (zeroRegularPreimageHomeomorph y.1).1 = b.1
      rw [hproj]
      apply congrArg Subtype.val
      change baseHomeomorph (D.projection y.1) = b
      rw [Set.mem_singleton_iff.mp y.2]
      exact baseHomeomorph.apply_symm_apply b⟩
  left_inv x := by
    apply Subtype.ext
    change
      (zeroRegularPreimageHomeomorph
        (zeroRegularPreimageHomeomorph.symm (zeroFibreToRegularPreimage b x))).1 = x.1
    rw [zeroRegularPreimageHomeomorph.apply_symm_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    exact zeroRegularPreimageHomeomorph.symm_apply_apply y.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact zeroRegularPreimageHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (zeroRegularPreimageHomeomorph.continuous.comp continuous_subtype_val)

/-- Reindex the regular-family fibre from an equality of base points. -/
def regularFamilyFibreCongr (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    (D.projection ⁻¹' {quotientPoint b}) ≃ₜ
      (D.projection ⁻¹' {D.baseQuotient z}) := by
  apply Homeomorph.setCongr
  rw [hz]

/-- The marking of a literal zero fibre induced by a chosen lift of its regular base point. -/
def coherentZeroFibreHomeomorph
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) :
    zeroFibre b ≃ₜ RealTorus₄ := by
  let _ := SpecialPeriods.triangleTorusAction
  let _ := SpecialPeriods.triangleTorusAction_continuous
  exact
    (zeroFibreRegularFamilyHomeomorph b).trans
      ((regularFamilyFibreCongr b z hz).trans
        (DiagonalQuotient.fibreHomeomorphOver (F := RealTorus₄) covering z))

/-- The base-point equation for a deck translate of a chosen lift. -/
theorem deckTranslatedLift_eq
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : SpecialPeriods.TriangleGroup) :
    D.baseQuotient (g • z) = quotientPoint b :=
  (covering.map_smul g).trans hz

/-- Changing the chosen lift by a deck transformation changes the literal fibre marking by
the same left action on the real torus. -/
theorem coherentZeroFibreHomeomorph_deck_apply
    (b : Regular) (z : SpecialPeriods.TriangleRegularPoint)
    (hz : D.baseQuotient z = quotientPoint b) (g : SpecialPeriods.TriangleGroup)
    (x : zeroFibre b) :
    coherentZeroFibreHomeomorph b (g • z) (deckTranslatedLift_eq b z hz g) x =
      g • coherentZeroFibreHomeomorph b z hz x := by
  let _ := SpecialPeriods.triangleTorusAction
  let _ := SpecialPeriods.triangleTorusAction_continuous
  let y := (regularFamilyFibreCongr b z hz)
    (zeroFibreRegularFamilyHomeomorph b x)
  have h := DiagonalQuotient.fibreHomeomorphOver_rebaseFibrePoint
    (F := RealTorus₄) covering g z y
  change
    DiagonalQuotient.fibreHomeomorphOver (F := RealTorus₄) covering (g • z)
        ((regularFamilyFibreCongr b (g • z) (deckTranslatedLift_eq b z hz g))
          (zeroFibreRegularFamilyHomeomorph b x)) =
      g • DiagonalQuotient.fibreHomeomorphOver (F := RealTorus₄) covering z y
  rw [← h]
  congr 1

end W4W1.CoreAH1LocalSystem.ZeroFibreMarking
