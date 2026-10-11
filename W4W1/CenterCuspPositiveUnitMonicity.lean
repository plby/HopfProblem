/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.CategoryTheory.Sites.Leray.CanonicalPositiveNeighborhoodSection
import W4W1.CenterCuspPositivePatchEvaluation
import W4W1.CenterCuspPositiveTargetStalk

/-!
# Monicity of the actual positive-degree cusp open-restriction unit

This CHARGED adapter generalizes the released degree-one patch argument to every positive degree.
An arbitrary source-stalk class is represented by a canonical Ext class on the literal cusp
patch. Equality after applying the open-restriction unit is detected on one small cusp disc and
then at a distinguished regular point, where the unit is an isomorphism. Uniform injectivity of
canonical patch evaluation on that regular fibre recovers the original Ext class.

No proper-base-change/unit compatibility is assumed. This file proves only cusp-stalk monicity;
it constructs no cusp lift, global section, Leray-page coordinate, spectral sequence,
convergence, abutment, differential, filtration, or world arrow.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspPositiveUnitMonicity

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open TopCat.Sheaf.OpenRestriction
open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspPositivePatchEvaluation
open W4W1.CenterCuspPositiveTargetStalk
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterRegularHigherComparison

/-- The canonical open-restriction unit for the actual `R^(q+1)`. -/
def restrictionUnitPositive (q : ℕ) : RPositive q ⟶ JStarRPositive q :=
  (nearbyRestrictionUnit regularOpen).app (RPositive q)

/-- The actual `R^(q+1)` section canonically represented by an Ext class on the cusp patch. -/
def cuspPatchCanonicalSectionPositive (q : ℕ) :
    CuspPatchAmbientExtPositive q ⟶ (RPositive q).obj.obj (op cuspPatch) :=
  canonicalDerivedNeighborhoodSectionPositive
    (CenterPageEntrance.centerProjection 0)
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch

/-- The cusp germ of a canonical positive-degree cusp-patch section is the released source-stalk
presentation. -/
theorem cuspPatchCanonicalSectionPositive_comp_cuspGerm (q : ℕ) :
    cuspPatchCanonicalSectionPositive q ≫
        (RPositive q).presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none) =
      cuspPatchSourceGermPositive q := by
  exact canonicalDerivedNeighborhoodSectionPositive_comp_germ
    (CenterPageEntrance.centerProjection 0) cuspPoint
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive-degree open-restriction unit is injective on the cusp stalk. -/
theorem restrictionUnitPositive_cusp_stalk_injective (q : ℕ) :
    Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
        (restrictionUnitPositive q).hom) := by
  obtain ⟨δ, hδsmall, hδ, heval⟩ :=
    exists_uniform_cuspPatchRegularEvaluationPositive_injective
  let r := δ
  have hr : 0 < r := hδ
  have hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none := hδsmall
  let V := cuspCoordinateDisc r
  let hVcusp : cuspPoint ∈ V := cuspPoint_mem_cuspCoordinateDisc hr
  let hVPatch : V ≤ cuspPatch := cuspCoordinateDisc_subset_cuspPatch hrsmall
  let b := cuspRadiusRegularBase r hr
  have hbV : b.1 ∈ V := (cuspRadiusBase r hr).2
  have hbRegular : b.1 ∈ regularOpen := b.2
  letI : IsIso (cuspPatchSourceGermPositive q) :=
    cuspPatchSourceGermPositive_isIso q
  intro x y hxy
  obtain ⟨a, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (cuspPatchSourceGermPositive q)).2 x
  obtain ⟨a', rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (cuspPatchSourceGermPositive q)).2 y
  have hxy' :
      nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          (cuspPatchSourceGermPositive q a) =
        nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          (cuspPatchSourceGermPositive q a') := by
    exact hxy
  apply congrArg (cuspPatchSourceGermPositive q)
  apply heval q r hr (le_refl r)
  have hsourceCusp := cuspPatchCanonicalSectionPositive_comp_cuspGerm q
  have hunitCusp := germ_nearbyStalkUnit regularOpen (RPositive q) cuspPoint cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
  have hsourceCuspA := ConcreteCategory.congr_hom hsourceCusp a
  have hsourceCuspA' := ConcreteCategory.congr_hom hsourceCusp a'
  have hunitCuspA :=
    ConcreteCategory.congr_hom hunitCusp (cuspPatchCanonicalSectionPositive q a)
  have hunitCuspA' :=
    ConcreteCategory.congr_hom hunitCusp (cuspPatchCanonicalSectionPositive q a')
  simp only [ConcreteCategory.comp_apply] at hsourceCuspA hsourceCuspA'
  simp only [ConcreteCategory.comp_apply] at hunitCuspA hunitCuspA'
  have htargetCusp :
      (JStarRPositive q).presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
          ((restrictionUnitPositive q).hom.app (op cuspPatch)
            (cuspPatchCanonicalSectionPositive q a)) =
        (JStarRPositive q).presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
          ((restrictionUnitPositive q).hom.app (op cuspPatch)
            (cuspPatchCanonicalSectionPositive q a')) := by
    calc
      _ = nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          ((RPositive q).presheaf.germ cuspPatch cuspPoint
            (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
            (cuspPatchCanonicalSectionPositive q a)) := hunitCuspA.symm
      _ = nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          (cuspPatchSourceGermPositive q a) := congrArg _ hsourceCuspA
      _ = nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          (cuspPatchSourceGermPositive q a') := hxy'
      _ = nearbyStalkUnit regularOpen (RPositive q) cuspPoint
          ((RPositive q).presheaf.germ cuspPatch cuspPoint
            (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
            (cuspPatchCanonicalSectionPositive q a')) := congrArg _ hsourceCuspA'.symm
      _ = _ := hunitCuspA'
  have htargetV :
      (JStarRPositive q).presheaf.map (homOfLE hVPatch).op
          ((restrictionUnitPositive q).hom.app (op cuspPatch)
            (cuspPatchCanonicalSectionPositive q a)) =
        (JStarRPositive q).presheaf.map (homOfLE hVPatch).op
          ((restrictionUnitPositive q).hom.app (op cuspPatch)
            (cuspPatchCanonicalSectionPositive q a')) := by
    letI := cuspTargetRadiusGermPositive_isIso q r hr hrsmall
    apply (ConcreteCategory.bijective_of_isIso
      ((JStarRPositive q).presheaf.germ V cuspPoint hVcusp)).1
    rw [(JStarRPositive q).presheaf.germ_res_apply
        (homOfLE hVPatch) cuspPoint hVcusp,
      (JStarRPositive q).presheaf.germ_res_apply
        (homOfLE hVPatch) cuspPoint hVcusp]
    exact htargetCusp
  have hnat := (restrictionUnitPositive q).hom.naturality (homOfLE hVPatch).op
  have hnatA := ConcreteCategory.congr_hom hnat (cuspPatchCanonicalSectionPositive q a)
  have hnatA' := ConcreteCategory.congr_hom hnat (cuspPatchCanonicalSectionPositive q a')
  simp only [ConcreteCategory.comp_apply] at hnatA hnatA'
  have hunitV :
      (restrictionUnitPositive q).hom.app (op V)
          ((RPositive q).presheaf.map (homOfLE hVPatch).op
            (cuspPatchCanonicalSectionPositive q a)) =
        (restrictionUnitPositive q).hom.app (op V)
          ((RPositive q).presheaf.map (homOfLE hVPatch).op
            (cuspPatchCanonicalSectionPositive q a')) :=
    hnatA.trans (htargetV.trans hnatA'.symm)
  have hsourceVGerm :
      (RPositive q).presheaf.germ V b.1 hbV
          ((RPositive q).presheaf.map (homOfLE hVPatch).op
            (cuspPatchCanonicalSectionPositive q a)) =
        (RPositive q).presheaf.germ V b.1 hbV
          ((RPositive q).presheaf.map (homOfLE hVPatch).op
            (cuspPatchCanonicalSectionPositive q a')) := by
    letI : IsIso
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat b.1).map
          (restrictionUnitPositive q).hom) := by
      change IsIso (nearbyStalkUnit regularOpen (RPositive q) b.1)
      exact nearbyStalkUnit_isIso_of_mem regularOpen (RPositive q) b.1 hbRegular
    have hstalkA := TopCat.Presheaf.stalkFunctor_map_germ_apply V b.1 hbV
      (restrictionUnitPositive q).hom
      ((RPositive q).presheaf.map (homOfLE hVPatch).op
        (cuspPatchCanonicalSectionPositive q a))
    have hstalkA' := TopCat.Presheaf.stalkFunctor_map_germ_apply V b.1 hbV
      (restrictionUnitPositive q).hom
      ((RPositive q).presheaf.map (homOfLE hVPatch).op
        (cuspPatchCanonicalSectionPositive q a'))
    apply (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat b.1).map
        (restrictionUnitPositive q).hom)).1
    exact hstalkA.trans
      ((congrArg ((JStarRPositive q).presheaf.germ V b.1 hbV) hunitV).trans
        hstalkA'.symm)
  rw [(RPositive q).presheaf.germ_res_apply (homOfLE hVPatch) b.1 hbV,
    (RPositive q).presheaf.germ_res_apply (homOfLE hVPatch) b.1 hbV]
    at hsourceVGerm
  have hsection := canonicalDerivedNeighborhoodSectionPositive_comp_germ
    (CenterPageEntrance.centerProjection 0) b.1
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
    (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  have hsectionA := ConcreteCategory.congr_hom hsection a
  have hsectionA' := ConcreteCategory.congr_hom hsection a'
  simp only [ConcreteCategory.comp_apply] at hsectionA hsectionA'
  have hsourceGerm :
      canonicalDerivedNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection 0) b.1
          (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) a =
        canonicalDerivedNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection 0) b.1
          (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) a' := by
    calc
      _ = (RPositive q).presheaf.germ cuspPatch b.1
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
          (cuspPatchCanonicalSectionPositive q a) := hsectionA.symm
      _ = (RPositive q).presheaf.germ cuspPatch b.1
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
          (cuspPatchCanonicalSectionPositive q a') := hsourceVGerm
      _ = _ := hsectionA'
  have hfibre := congrArg
    (W4W1.CenterRegularHigherComparison.stalkToFibreExt q b) hsourceGerm
  rw [show canonicalDerivedNeighborhoodGermPositive
      (F := TopCat.ConstantSheaf.sheaf
        (W4W1.CenterFamily.CenterSpace 0) Coeff)
      (CenterPageEntrance.centerProjection 0) b.1
      (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
      (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) =
    canonicalNeighborhoodGermPositive
      (CenterPageEntrance.centerProjection 0) b.1 Coeff
      (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
      (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) from rfl] at hfibre
  rw [show W4W1.CenterRegularHigherComparison.stalkToFibreExt q b =
      canonicalStalkToFibrePositive
        (CenterPageEntrance.centerProjection 0) b.1 Coeff
        (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q from rfl]
    at hfibre
  have hcanonical := canonicalStalkToFibre_neighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) b.1 Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) q cuspPatch
    (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  have hcanonicalA := ConcreteCategory.congr_hom hcanonical a
  have hcanonicalA' := ConcreteCategory.congr_hom hcanonical a'
  simp only [ConcreteCategory.comp_apply] at hcanonicalA hcanonicalA'
  rw [hcanonicalA, hcanonicalA'] at hfibre
  exact hfibre

/-- Categorical cusp-stalk monicity of the actual positive-degree restriction unit. -/
theorem restrictionUnitPositive_cusp_stalk_mono (q : ℕ) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
      (restrictionUnitPositive q).hom) :=
  (AddCommGrpCat.mono_iff_injective _).mpr
    (restrictionUnitPositive_cusp_stalk_injective q)

/-- Cusp-stalk monicity of the actual degree-two restriction unit. -/
theorem restrictionUnitTwo_cusp_stalk_mono :
    Mono (nearbyStalkUnit regularOpen (RPositive 1) cuspPoint) :=
  restrictionUnitPositive_cusp_stalk_mono 1

/-- Cusp-stalk monicity of the actual degree-three restriction unit. -/
theorem restrictionUnitThree_cusp_stalk_mono :
    Mono (nearbyStalkUnit regularOpen (RPositive 2) cuspPoint) :=
  restrictionUnitPositive_cusp_stalk_mono 2

end W4W1.CenterCuspPositiveUnitMonicity
