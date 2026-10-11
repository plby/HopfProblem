/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.CategoryTheory.Sites.Leray.CanonicalPositiveNeighborhoodSection
import W4W1.CenterCuspH1PatchEvaluation
import W4W1.CenterCuspH1TargetStalk
import W4W1.CenterR1OpenRestriction

/-!
# Monicity of the actual degree-one cusp open-restriction unit

This CHARGED adapter proves that the actual unit `R¹ ⟶ j_*j^*R¹` is injective on the cusp
stalk. An arbitrary source-stalk class is represented by a canonical class on the literal cusp
patch. Equality after applying the unit can be detected on a fixed small cusp-coordinate disc;
at a distinguished regular point the unit is an isomorphism, while canonical fibre evaluation
is injective on the representing cusp-patch class.

No proper-base-change or special-fibre/unit compatibility is assumed. The resulting injection of
whole-base sections into the known regular integer coordinate is recorded, but no nonzero or
surjective whole-base section, Leray-page identification, spectral sequence, convergence,
abutment, differential, filtration, or world arrow is claimed.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace W4W1.CenterCuspH1UnitMonicity

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open TopCat.Sheaf.OpenRestriction
open W4W1.CenterCuspCofinalEvaluation
open W4W1.CenterCuspH1PatchEvaluation
open W4W1.CenterCuspH1PatchFibre
open W4W1.CenterCuspH1TargetStalk
open W4W1.CenterCuspPuncturedMonodromy
open W4W1.CenterCuspRadiusPreimage
open W4W1.CenterHigherNearbyUnit
open W4W1.CenterR1OpenRestriction
open W4W1.CenterRegularHigherComparison

/-- The actual `R¹` section canonically represented by an Ext class on the cusp patch. -/
def cuspPatchCanonicalSection :
    CuspPatchAmbientExt ⟶ R1.obj.obj (op cuspPatch) :=
  canonicalDerivedNeighborhoodSectionPositive
    (CenterPageEntrance.centerProjection 0)
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch

/-- The cusp germ of the canonical actual cusp-patch section is the released source-stalk
presentation. -/
theorem cuspPatchCanonicalSection_comp_cuspGerm :
    cuspPatchCanonicalSection ≫
        R1.presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none) =
      cuspPatchSourceGerm := by
  exact canonicalDerivedNeighborhoodSectionPositive_comp_germ
    (CenterPageEntrance.centerProjection 0) cuspPoint
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)

set_option backward.isDefEq.respectTransparency false in
/-- The actual degree-one open-restriction unit is injective on the cusp stalk. -/
theorem restrictionUnit_cusp_stalk_injective :
    Function.Injective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
        restrictionUnit.hom) := by
  obtain ⟨δ, hδsmall, hδ, heval⟩ :=
    exists_uniform_cuspPatchRegularEvaluation_injective
  let r := δ
  have hr : 0 < r := hδ
  have hrsmall : r ≤ SpecialPeriods.Threefold.specialBaseCover.radius none := hδsmall
  let V := cuspCoordinateDisc r
  let hVcusp : cuspPoint ∈ V := cuspPoint_mem_cuspCoordinateDisc hr
  let hVPatch : V ≤ cuspPatch := cuspCoordinateDisc_subset_cuspPatch hrsmall
  let b := cuspRadiusRegularBase r hr
  have hbV : b.1 ∈ V := by
    exact (cuspRadiusBase r hr).2
  have hbRegular : b.1 ∈ regularOpen := b.2
  letI : IsIso cuspPatchSourceGerm := cuspPatchSourceGerm_isIso
  intro x y hxy
  obtain ⟨a, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso cuspPatchSourceGerm).2 x
  obtain ⟨a', rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso cuspPatchSourceGerm).2 y
  have hxy' := hxy
  rw [restrictionUnit_stalk_eq_nearbyStalkUnit] at hxy'
  apply congrArg cuspPatchSourceGerm
  apply heval r hr (le_refl r)
  have hsourceCusp := cuspPatchCanonicalSection_comp_cuspGerm
  have hunitCusp := germ_nearbyStalkUnit regularOpen R1 cuspPoint cuspPatch
    (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
  have hsourceCuspA := ConcreteCategory.congr_hom hsourceCusp a
  have hsourceCuspA' := ConcreteCategory.congr_hom hsourceCusp a'
  have hunitCuspA :=
    ConcreteCategory.congr_hom hunitCusp (cuspPatchCanonicalSection a)
  have hunitCuspA' :=
    ConcreteCategory.congr_hom hunitCusp (cuspPatchCanonicalSection a')
  simp only [ConcreteCategory.comp_apply] at hsourceCuspA
  simp only [ConcreteCategory.comp_apply] at hsourceCuspA'
  simp only [ConcreteCategory.comp_apply] at hunitCuspA
  simp only [ConcreteCategory.comp_apply] at hunitCuspA'
  have htargetCusp :
      JStarR1.presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
          (restrictionUnit.hom.app (op cuspPatch) (cuspPatchCanonicalSection a)) =
        JStarR1.presheaf.germ cuspPatch cuspPoint
          (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
          (restrictionUnit.hom.app (op cuspPatch) (cuspPatchCanonicalSection a')) := by
    calc
      _ = nearbyStalkUnit regularOpen R1 cuspPoint
          (R1.presheaf.germ cuspPatch cuspPoint
            (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
            (cuspPatchCanonicalSection a)) := hunitCuspA.symm
      _ = nearbyStalkUnit regularOpen R1 cuspPoint (cuspPatchSourceGerm a) :=
        congrArg _ hsourceCuspA
      _ = nearbyStalkUnit regularOpen R1 cuspPoint (cuspPatchSourceGerm a') := hxy'
      _ = nearbyStalkUnit regularOpen R1 cuspPoint
          (R1.presheaf.germ cuspPatch cuspPoint
            (SpecialPeriods.Threefold.specialBaseCover.point_mem_fillingPatch none)
            (cuspPatchCanonicalSection a')) := congrArg _ hsourceCuspA'.symm
      _ = _ := hunitCuspA'
  have htargetV :
      JStarR1.presheaf.map (homOfLE hVPatch).op
          (restrictionUnit.hom.app (op cuspPatch) (cuspPatchCanonicalSection a)) =
        JStarR1.presheaf.map (homOfLE hVPatch).op
          (restrictionUnit.hom.app (op cuspPatch) (cuspPatchCanonicalSection a')) := by
    letI := cuspTargetRadiusGerm_isIso r hr hrsmall
    apply (ConcreteCategory.bijective_of_isIso
      (JStarR1.presheaf.germ V cuspPoint hVcusp)).1
    rw [JStarR1.presheaf.germ_res_apply (homOfLE hVPatch) cuspPoint hVcusp,
      JStarR1.presheaf.germ_res_apply (homOfLE hVPatch) cuspPoint hVcusp]
    exact htargetCusp
  have hnat := restrictionUnit.hom.naturality (homOfLE hVPatch).op
  have hnatA := ConcreteCategory.congr_hom hnat (cuspPatchCanonicalSection a)
  have hnatA' := ConcreteCategory.congr_hom hnat (cuspPatchCanonicalSection a')
  simp only [ConcreteCategory.comp_apply] at hnatA hnatA'
  have hunitV :
      restrictionUnit.hom.app (op V)
          (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a)) =
        restrictionUnit.hom.app (op V)
          (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a')) :=
    hnatA.trans (htargetV.trans hnatA'.symm)
  have hsourceVGerm :
      R1.presheaf.germ V b.1 hbV
          (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a)) =
        R1.presheaf.germ V b.1 hbV
          (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a')) := by
    letI := restrictionUnit_regular_stalk_isIso b.1 hbRegular
    have hstalkA := TopCat.Presheaf.stalkFunctor_map_germ_apply V b.1 hbV
      restrictionUnit.hom
      (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a))
    have hstalkA' := TopCat.Presheaf.stalkFunctor_map_germ_apply V b.1 hbV
      restrictionUnit.hom
      (R1.presheaf.map (homOfLE hVPatch).op (cuspPatchCanonicalSection a'))
    apply (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat b.1).map restrictionUnit.hom)).1
    exact hstalkA.trans
      ((congrArg (JStarR1.presheaf.germ V b.1 hbV) hunitV).trans hstalkA'.symm)
  rw [R1.presheaf.germ_res_apply (homOfLE hVPatch) b.1 hbV,
    R1.presheaf.germ_res_apply (homOfLE hVPatch) b.1 hbV] at hsourceVGerm
  have hsection := canonicalDerivedNeighborhoodSectionPositive_comp_germ
    (CenterPageEntrance.centerProjection 0) b.1
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
    (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  have hsectionA := ConcreteCategory.congr_hom hsection a
  have hsectionA' := ConcreteCategory.congr_hom hsection a'
  simp only [ConcreteCategory.comp_apply] at hsectionA hsectionA'
  have hsourceGerm :
      canonicalDerivedNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection 0) b.1
          (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) a =
        canonicalDerivedNeighborhoodGermPositive
          (CenterPageEntrance.centerProjection 0) b.1
          (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) a' := by
    calc
      _ = R1.presheaf.germ cuspPatch b.1
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
          (cuspPatchCanonicalSection a) := hsectionA.symm
      _ = R1.presheaf.germ cuspPatch b.1
          (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
          (cuspPatchCanonicalSection a') := hsourceVGerm
      _ = _ := hsectionA'
  have hfibre := congrArg (stalkToFibreExt 0 b) hsourceGerm
  rw [show canonicalDerivedNeighborhoodGermPositive
      (F := TopCat.ConstantSheaf.sheaf
        (W4W1.CenterFamily.CenterSpace 0) Coeff)
      (CenterPageEntrance.centerProjection 0) b.1
      (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
      (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) =
    canonicalNeighborhoodGermPositive
      (CenterPageEntrance.centerProjection 0) b.1 Coeff
      (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
      (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall) from rfl] at hfibre
  rw [show stalkToFibreExt 0 b =
      canonicalStalkToFibrePositive
        (CenterPageEntrance.centerProjection 0) b.1 Coeff
        (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 from rfl]
    at hfibre
  have hcanonical := canonicalStalkToFibre_neighborhoodGermPositive
    (CenterPageEntrance.centerProjection 0) b.1 Coeff
    (injectiveResolution (CenterPageEntrance.integralCoefficients 0)) 0 cuspPatch
    (cuspRadiusRegularBase_mem_cuspPatch r hr hrsmall)
  have hcanonicalA := ConcreteCategory.congr_hom hcanonical a
  have hcanonicalA' := ConcreteCategory.congr_hom hcanonical a'
  simp only [ConcreteCategory.comp_apply] at hcanonicalA hcanonicalA'
  rw [hcanonicalA, hcanonicalA'] at hfibre
  exact hfibre

/-- Categorical cusp-stalk monicity of the actual degree-one restriction unit. -/
theorem restrictionUnit_cusp_stalk_mono :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat cuspPoint).map
      restrictionUnit.hom) :=
  (AddCommGrpCat.mono_iff_injective _).mpr restrictionUnit_cusp_stalk_injective

/-- The actual degree-one restriction unit is globally monic. -/
theorem restrictionUnit_mono : Mono restrictionUnit :=
  restrictionUnit_mono_of_cusp restrictionUnit_cusp_stalk_mono

/-- The actual whole-base degree-one sections inject into the canonical regular integer
coordinate. -/
theorem wholeBaseCoordinate_injective : Function.Injective wholeBaseCoordinate :=
  wholeBaseCoordinate_injective_of_cusp restrictionUnit_cusp_stalk_mono

end W4W1.CenterCuspH1UnitMonicity
