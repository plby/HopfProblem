/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterEllipticResidual
import W4W1.CenterChargedAssembly

open Set Function Topology

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterResidualDescent


open W4W1.CenterResidualCharacter
open W4W1.CenterCuspResidual
open W4W1.CenterEllipticResidual

attribute [local instance]
  W4W1.CenterResidualCharacter.specialRegularFamilyPathConnectedSpace

theorem inducedH1_comp_apply
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (a : SingularChains.SingularH1 X) :
    SingularChains.inducedHomology (g.comp f) a =
      SingularChains.inducedHomology g (SingularChains.inducedHomology f a) :=
  LinearMap.congr_fun
    (PeriodTorusHigherHomology.singularHomologyMap_comp f g 1) a

theorem h1CharacterOfPi1_rebased_map
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (ell : ℤ) (f : C(X, SpecialPeriods.Threefold.SpecialRegularFamily))
    (x : X)
    (tau : Path (f x) SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    h1CharacterOfPi1 x
        ((specialRegularResidualCharacterAt ell tau).comp
          (FundamentalGroup.map f x)) =
      (regularResidualH1 ell).comp
        (SingularChains.inducedHomology f) := by
  apply LinearMap.ext
  intro a
  obtain ⟨p, rfl⟩ := SingularChains.loopHomologyClass_surjective x a
  rw [h1CharacterOfPi1_loop]
  change
    ((specialRegularResidualCharacterAt ell tau)
      (FundamentalGroup.map f x (SingularChains.loopQuotient p))).toAdd = _
  rw [LinearMap.comp_apply]
  rw [SingularChains.inducedHomology_loopHomologyClass]
  rw [regularResidualH1,
    W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      (specialRegularResidualCharacter ell) tau (p.map f.continuous)]
  rfl

def overlapResidualH1 (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture) :
    SingularChains.SingularH1 (SpecialPeriods.Threefold.RegularOverlap i) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (regularResidualH1 ell).comp
    (SingularMayerVietoris.singularHomologyMap
      (ThreefoldHomology.overlapToRegularFamily i) 1)

theorem overlapFillingH1_kernel_le_residual_kernel
    (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (hboundary :
      (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap i 1).ker ≤
        (boundaryResidualH1 ell i).ker) :
    (SingularMayerVietoris.singularHomologyMap
        (ThreefoldHomology.overlapToFilling i) 1).ker ≤
      (overlapResidualH1 ell i).ker := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  have hfill :
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap i 1
          (ThreefoldOverlapMappingTorus.overlapHomologyEquiv i 1 a) = 0 := by
    have hmap := LinearMap.congr_fun
      (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap_retraction i 1) a
    change
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap i 1
          (ThreefoldOverlapMappingTorus.overlapHomologyEquiv i 1 a) =
        SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToFilling i) 1 a at hmap
    exact hmap.trans ha
  have hres := hboundary hfill
  rw [LinearMap.mem_ker] at hres
  change
    regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 1
          (ThreefoldOverlapMappingTorus.overlapHomologyEquiv i 1 a)) = 0 at hres
  change
    regularResidualH1 ell
        (SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToRegularFamily i) 1 a) = 0
  have hmap := LinearMap.congr_fun
    (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap_retraction i 1) a
  change
    ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 1
        (ThreefoldOverlapMappingTorus.overlapHomologyEquiv i 1 a) =
      SingularMayerVietoris.singularHomologyMap
        (ThreefoldHomology.overlapToRegularFamily i) 1 a at hmap
  rw [← hmap]
  exact hres

def localOverlapToBoundary (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) :
    C(CenterResidualCharacter.LocalOverlap ell i,
      ThreefoldOverlapMappingTorus.Boundary i) :=
  (ThreefoldOverlapMappingTorus.overlapRetraction i).comp
    (CenterResidualCharacter.localOverlapHomeomorph ell i : C(_, _))

theorem localOverlapToFilling_eq_overlap_comp (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) :
    CenterResidualCharacter.localOverlapToFilling ell i =
      (ThreefoldHomology.overlapToFilling i).comp
        (CenterResidualCharacter.localOverlapHomeomorph ell i : C(_, _)) := by
  apply ContinuousMap.ext
  intro o
  apply (SpecialPeriods.Threefold.gluingData.patchHomeomorph
    (Option.some i)).injective
  change
    SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i) o.val =
      SpecialPeriods.Threefold.gluingData.patchHomeomorph (Option.some i)
        (ThreefoldHomology.overlapToFilling i
          (CenterResidualCharacter.localOverlapHomeomorph ell i o))
  rw [CenterResidualCharacter.localOverlapHomeomorph_filling]
  exact ((ThreefoldHomology.originalPatchHomeomorph (Option.some i)).apply_symm_apply
      ⟨(CenterResidualCharacter.localOverlapHomeomorph ell i o).val,
        (CenterResidualCharacter.localOverlapHomeomorph ell i o).property.2⟩).symm

theorem localOverlapToRegular_elliptic_eq_overlap_comp (ell : ℤ)
    (j : Elliptic.Kind) :
    CenterResidualCharacter.localOverlapToRegular ell (Option.some j) =
      (ThreefoldHomology.overlapToRegularFamily (Option.some j)).comp
        (CenterResidualCharacter.localOverlapHomeomorph ell (Option.some j) : C(_, _)) := by
  apply ContinuousMap.ext
  intro o
  apply (SpecialPeriods.Threefold.gluingData.patchHomeomorph Option.none).injective
  apply Subtype.ext
  change
    SpecialPeriods.Threefold.inclusion Option.none
        (W4W1.CenterFamily.localOverlap ell (Option.some j) o) =
      SpecialPeriods.Threefold.inclusion Option.none
        (ThreefoldHomology.overlapToRegularFamily (Option.some j)
          (CenterResidualCharacter.localOverlapHomeomorph ell (Option.some j) o))
  rw [ThreefoldHomology.inclusion_overlapToRegularFamily]
  have ho : o.val ∈
      (SpecialPeriods.Threefold.localOverlap (Option.some j)).source := o.property
  have hglue :
      SpecialPeriods.Threefold.inclusion Option.none
          (SpecialPeriods.Threefold.localOverlap (Option.some j) o.val) =
        SpecialPeriods.Threefold.inclusion (Option.some (Option.some j)) o.val :=
    ((SpecialPeriods.Threefold.gluingData.inclusion_eq_iff
      (Option.some (Option.some j)) Option.none o.val
        (SpecialPeriods.Threefold.localOverlap (Option.some j) o.val)).mpr
      ⟨ho, rfl⟩).symm
  rw [show W4W1.CenterFamily.localOverlap ell (Option.some j) o =
      SpecialPeriods.Threefold.localOverlap (Option.some j) o.val by rfl]
  refine hglue.trans ?_
  exact congrArg Subtype.val
    (CenterResidualCharacter.localOverlapHomeomorph_filling ell (Option.some j) o)

theorem localOverlapPathConnectedSpace (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) :
    PathConnectedSpace (CenterResidualCharacter.LocalOverlap ell i) := by
  let _ := SpecialPeriods.Threefold.liftedPatch_regular_inter_pathConnectedSpace i
  exact (CenterResidualCharacter.localOverlapHomeomorph ell i).symm.surjective.pathConnectedSpace
    (CenterResidualCharacter.localOverlapHomeomorph ell i).symm.continuous

attribute [local instance] localOverlapPathConnectedSpace

def localResidualH1 (ell : ℤ)
    (i : SpecialPeriods.Threefold.Puncture) :
    SingularChains.SingularH1 (CenterResidualCharacter.LocalOverlap ell i) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (overlapResidualH1 ell i).comp
    (SingularChains.inducedHomology
      (CenterResidualCharacter.localOverlapHomeomorph ell i : C(_, _)))

theorem ellipticLocalFillingH1_kernel_le_residual_kernel
    (ell : ℤ) (j : Elliptic.Kind) :
    (SingularChains.inducedHomology
      (CenterResidualCharacter.localOverlapToFilling ell (Option.some j))).ker ≤
      (localResidualH1 ell (Option.some j)).ker := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  let E : C(CenterResidualCharacter.LocalOverlap ell (Option.some j),
      SpecialPeriods.Threefold.RegularOverlap (Option.some j)) :=
    CenterResidualCharacter.localOverlapHomeomorph ell (Option.some j)
  have hfill :
      SingularChains.inducedHomology
          (ThreefoldHomology.overlapToFilling (Option.some j))
          (SingularChains.inducedHomology E a) = 0 := by
    rw [← LinearMap.comp_apply,
      ← PeriodTorusHigherHomology.singularHomologyMap_comp]
    rw [← localOverlapToFilling_eq_overlap_comp ell (Option.some j)]
    exact ha
  have hres := overlapFillingH1_kernel_le_residual_kernel ell (Option.some j)
    (ellipticFillingH1_kernel_le_residual_kernel ell j) hfill
  rw [LinearMap.mem_ker] at hres
  exact hres

theorem regularResidualH1_localRegular_elliptic
    (ell : ℤ) (j : Elliptic.Kind)
    (a : SingularChains.SingularH1
      (CenterResidualCharacter.LocalOverlap ell (Option.some j))) :
    regularResidualH1 ell
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapToRegular ell (Option.some j)) a) =
      localResidualH1 ell (Option.some j) a := by
  rw [localOverlapToRegular_elliptic_eq_overlap_comp]
  rw [localResidualH1, overlapResidualH1, LinearMap.comp_apply, LinearMap.comp_apply]
  have hcomp := LinearMap.congr_fun
    (PeriodTorusHigherHomology.singularHomologyMap_comp
      (CenterResidualCharacter.localOverlapHomeomorph ell
        (Option.some j) : C(_, _))
      (ThreefoldHomology.overlapToRegularFamily (Option.some j)) 1) a
  change
    SingularChains.inducedHomology
        ((ThreefoldHomology.overlapToRegularFamily (Option.some j)).comp
          (CenterResidualCharacter.localOverlapHomeomorph ell
            (Option.some j) : C(_, _))) a =
      SingularChains.inducedHomology
        (ThreefoldHomology.overlapToRegularFamily (Option.some j))
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapHomeomorph ell
            (Option.some j) : C(_, _)) a) at hcomp
  exact congrArg (regularResidualH1 ell) hcomp

theorem ellipticFillingKernelCompatibility
    (ell : ℤ) (j : Elliptic.Kind)
    (o : CenterResidualCharacter.LocalOverlap ell (Option.some j))
    (tau : Path (W4W1.CenterFamily.localOverlap ell (Option.some j) o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    CenterResidualCharacter.FillingKernelCompatibility ell (Option.some j) o tau := by
  apply pi1_ker_le_of_h1_ker_le
    (CenterResidualCharacter.localOverlapToFilling ell (Option.some j)) o
    (CenterResidualCharacter.overlapResidualCharacter ell (Option.some j) o tau)
  intro a ha
  have hlocal := ellipticLocalFillingH1_kernel_le_residual_kernel ell j ha
  rw [LinearMap.mem_ker] at hlocal ⊢
  have hnat := LinearMap.congr_fun
    (h1CharacterOfPi1_rebased_map ell
      (CenterResidualCharacter.localOverlapToRegular ell (Option.some j)) o tau) a
  change
    h1CharacterOfPi1 o
        (CenterResidualCharacter.overlapResidualCharacter ell (Option.some j) o tau) a =
      regularResidualH1 ell
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapToRegular ell (Option.some j)) a) at hnat
  exact hnat.trans ((regularResidualH1_localRegular_elliptic ell j a).trans hlocal)

theorem cuspSpecialRetraction_puncturedPieceShear (ell : ℤ)
    (x : W4W1.CenterFamily.CuspPuncturedPiece) :
    ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv
        (W4W1.CenterFamily.puncturedPieceShear ell x) =
      W4W1.CuspGammaFraming.gammaShear ell
        (ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv x) := by
  change
    (ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph
      W4W1.CenterFamily.CuspData
      (W4W1.CenterFamily.puncturedQuotientShear ell
        (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph x))).2 =
      W4W1.CuspGammaFraming.gammaShear ell
        ((ThreefoldOverlapMappingTorus.Cusp.puncturedProductHomeomorph
          W4W1.CenterFamily.CuspData
          (ThreefoldOverlapMappingTorus.Cusp.specialPuncturedHomeomorph x)).2)
  simp [
    W4W1.CenterFamily.puncturedQuotientShear,
    W4W1.CenterFamily.heightBoundaryShear]

def localCuspShearMap (ell : ℤ) :
    C(CenterResidualCharacter.LocalOverlap ell Option.none,
      CenterResidualCharacter.LocalOverlap ell Option.none) where
  toFun o := ⟨W4W1.CenterFamily.cuspSourceShear ell o.val, by
    have ho : o.val ∈ (W4W1.CenterFamily.cuspSourceShear ell).source := by
      rw [W4W1.CenterFamily.cuspSourceShear_source]
      change o.val ∈ (SpecialPeriods.Threefold.gluingStar.overlap Option.none).source
      rw [← CenterResidualCharacter.localOverlap_source_eq_original ell Option.none]
      exact o.property
    have ht := (W4W1.CenterFamily.cuspSourceShear ell).map_source ho
    rw [W4W1.CenterFamily.cuspSourceShear_target] at ht
    change (W4W1.CenterFamily.cuspSourceShear ell o.val) ∈
      (SpecialPeriods.Threefold.gluingStar.overlap Option.none).source at ht
    show (W4W1.CenterFamily.cuspSourceShear ell o.val) ∈
      (W4W1.CenterFamily.localOverlap ell Option.none).source
    exact
      (CenterResidualCharacter.localOverlap_source_eq_original ell Option.none).symm ▸ ht⟩
  continuous_toFun :=
    (W4W1.CenterFamily.cuspSourceShear ell).continuousOn.domRestrict.subtype_mk _

theorem localOverlapToRegular_cusp_eq_overlap_comp_shear (ell : ℤ) :
    CenterResidualCharacter.localOverlapToRegular ell Option.none =
      (ThreefoldHomology.overlapToRegularFamily Option.none).comp
        ((CenterResidualCharacter.localOverlapHomeomorph ell Option.none : C(_, _)).comp
          (localCuspShearMap ell)) := by
  apply ContinuousMap.ext
  intro o
  apply (SpecialPeriods.Threefold.gluingData.patchHomeomorph Option.none).injective
  apply Subtype.ext
  change
    SpecialPeriods.Threefold.inclusion Option.none
        (W4W1.CenterFamily.localOverlap ell Option.none o) =
      SpecialPeriods.Threefold.inclusion Option.none
        (ThreefoldHomology.overlapToRegularFamily Option.none
          (CenterResidualCharacter.localOverlapHomeomorph ell Option.none
            (localCuspShearMap ell o)))
  rw [ThreefoldHomology.inclusion_overlapToRegularFamily]
  let q := localCuspShearMap ell o
  have hq : q.val ∈ (SpecialPeriods.Threefold.localOverlap Option.none).source := by
    change q.val ∈ (SpecialPeriods.Threefold.gluingStar.overlap Option.none).source
    rw [← CenterResidualCharacter.localOverlap_source_eq_original ell Option.none]
    exact q.property
  have hglue :
      SpecialPeriods.Threefold.inclusion Option.none
          (SpecialPeriods.Threefold.localOverlap Option.none q.val) =
        SpecialPeriods.Threefold.inclusion (Option.some Option.none) q.val :=
    ((SpecialPeriods.Threefold.gluingData.inclusion_eq_iff
      (Option.some Option.none) Option.none q.val
        (SpecialPeriods.Threefold.localOverlap Option.none q.val)).mpr
      ⟨hq, rfl⟩).symm
  rw [show W4W1.CenterFamily.localOverlap ell Option.none o =
      SpecialPeriods.Threefold.localOverlap Option.none q.val by rfl]
  refine hglue.trans ?_
  exact congrArg Subtype.val
    (CenterResidualCharacter.localOverlapHomeomorph_filling ell Option.none q)

def localCuspPuncturedPiece (ell : ℤ)
    (o : CenterResidualCharacter.LocalOverlap ell Option.none) :
    W4W1.CenterFamily.CuspPuncturedPiece := ⟨o.val, by
  have hoRegular :
      SpecialPeriods.Threefold.specialCuspPieceProjectionToBase o.val ∈
        SpecialPeriods.Threefold.regularPatch := by
    have ho : o.val ∈
        (W4W1.CenterFamily.localOverlap ell Option.none).source := o.property
    rw [W4W1.CenterFamily.localOverlap_source] at ho
    exact ho
  exact hoRegular⟩

theorem overlapRetraction_localHomeomorph_cusp (ell : ℤ)
    (o : CenterResidualCharacter.LocalOverlap ell Option.none) :
    ThreefoldOverlapMappingTorus.overlapRetraction Option.none
        (CenterResidualCharacter.localOverlapHomeomorph ell Option.none o) =
      ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv
        (localCuspPuncturedPiece ell o) := by
  change
    ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv
        (ThreefoldOverlapMappingTorus.overlapPieceHomeomorph Option.none
          (CenterResidualCharacter.localOverlapHomeomorph ell Option.none o)) =
      ThreefoldOverlapMappingTorus.Cusp.specialMappingTorusHomotopyEquiv
        (localCuspPuncturedPiece ell o)
  apply congrArg
  apply Subtype.ext
  have h := DFunLike.congr_fun
    (localOverlapToFilling_eq_overlap_comp ell Option.none) o
  exact h.symm

theorem localCuspPuncturedPiece_shear (ell : ℤ)
    (o : CenterResidualCharacter.LocalOverlap ell Option.none) :
    localCuspPuncturedPiece ell (localCuspShearMap ell o) =
      W4W1.CenterFamily.puncturedPieceShear ell (localCuspPuncturedPiece ell o) := by
  have hoSource : o.val ∈ SpecialPeriods.Threefold.specialCuspOverlap.source := by
    rw [SpecialPeriods.Threefold.specialCuspOverlap_source]
    exact (localCuspPuncturedPiece ell o).property
  apply Subtype.ext
  exact W4W1.CenterFamily.cuspSourceShear_apply ell o.val hoSource

theorem overlapRetraction_localCuspShear (ell : ℤ)
    (o : CenterResidualCharacter.LocalOverlap ell Option.none) :
    ThreefoldOverlapMappingTorus.overlapRetraction Option.none
        (CenterResidualCharacter.localOverlapHomeomorph ell Option.none
          (localCuspShearMap ell o)) =
      W4W1.CuspGammaFraming.gammaShear ell
        (ThreefoldOverlapMappingTorus.overlapRetraction Option.none
          (CenterResidualCharacter.localOverlapHomeomorph ell Option.none o)) := by
  rw [overlapRetraction_localHomeomorph_cusp,
    overlapRetraction_localHomeomorph_cusp,
    localCuspPuncturedPiece_shear]
  exact cuspSpecialRetraction_puncturedPieceShear ell (localCuspPuncturedPiece ell o)

theorem overlapRetraction_comp_localCuspShear (ell : ℤ) :
    (ThreefoldOverlapMappingTorus.overlapRetraction Option.none).comp
        ((CenterResidualCharacter.localOverlapHomeomorph ell Option.none : C(_, _)).comp
          (localCuspShearMap ell)) =
      (W4W1.CenterCuspGamma.gammaShearMap ell).comp
        (localOverlapToBoundary ell Option.none) := by
  apply ContinuousMap.ext
  intro o
  exact overlapRetraction_localCuspShear ell o

def chargedLocalCuspResidualH1 (ell : ℤ) :
    SingularChains.SingularH1
        (CenterResidualCharacter.LocalOverlap ell Option.none) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (chargedCuspBoundaryResidualH1 ell).comp
    (SingularChains.inducedHomology (localOverlapToBoundary ell Option.none))

theorem cuspLocalFillingH1_kernel_le_chargedResidual_kernel (ell : ℤ) :
    (SingularChains.inducedHomology
      (CenterResidualCharacter.localOverlapToFilling ell Option.none)).ker ≤
      (chargedLocalCuspResidualH1 ell).ker := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  let E : C(CenterResidualCharacter.LocalOverlap ell Option.none,
      SpecialPeriods.Threefold.RegularOverlap Option.none) :=
    CenterResidualCharacter.localOverlapHomeomorph ell Option.none
  have hfill :
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1
          (SingularChains.inducedHomology
            (localOverlapToBoundary ell Option.none) a) = 0 := by
    change
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1
          (SingularChains.inducedHomology
            ((ThreefoldOverlapMappingTorus.overlapRetraction Option.none).comp E) a) = 0
    have hcomp := LinearMap.congr_fun
      (PeriodTorusHigherHomology.singularHomologyMap_comp E
        (ThreefoldOverlapMappingTorus.overlapRetraction Option.none) 1) a
    change
      SingularChains.inducedHomology
          ((ThreefoldOverlapMappingTorus.overlapRetraction Option.none).comp E) a =
        SingularChains.inducedHomology
          (ThreefoldOverlapMappingTorus.overlapRetraction Option.none)
          (SingularChains.inducedHomology E a) at hcomp
    rw [hcomp]
    have hret := LinearMap.congr_fun
      (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap_retraction
        Option.none 1) (SingularChains.inducedHomology E a)
    change
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1
          (SingularChains.inducedHomology
            (ThreefoldOverlapMappingTorus.overlapRetraction Option.none)
            (SingularChains.inducedHomology E a)) =
        SingularChains.inducedHomology
          (ThreefoldHomology.overlapToFilling Option.none)
          (SingularChains.inducedHomology E a) at hret
    rw [hret]
    rw [← LinearMap.comp_apply,
      ← PeriodTorusHigherHomology.singularHomologyMap_comp]
    rw [← localOverlapToFilling_eq_overlap_comp ell Option.none]
    exact ha
  have hres := cuspFillingH1_kernel_le_chargedResidual_kernel ell hfill
  rw [LinearMap.mem_ker] at hres
  exact hres

theorem regularResidualH1_localRegular_cusp (ell : ℤ)
    (a : SingularChains.SingularH1
      (CenterResidualCharacter.LocalOverlap ell Option.none)) :
    regularResidualH1 ell
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapToRegular ell Option.none) a) =
      chargedLocalCuspResidualH1 ell a := by
  let E : C(CenterResidualCharacter.LocalOverlap ell Option.none,
      SpecialPeriods.Threefold.RegularOverlap Option.none) :=
    CenterResidualCharacter.localOverlapHomeomorph ell Option.none
  let S : C(CenterResidualCharacter.LocalOverlap ell Option.none,
      CenterResidualCharacter.LocalOverlap ell Option.none) := localCuspShearMap ell
  let R := ThreefoldOverlapMappingTorus.overlapRetraction Option.none
  let B := W4W1.CenterCuspGamma.gammaShearMap ell
  let L := localOverlapToBoundary ell Option.none
  let O := ThreefoldHomology.overlapToRegularFamily Option.none
  have hret := LinearMap.congr_fun
    (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap_retraction
      Option.none 1)
    (SingularChains.inducedHomology E (SingularChains.inducedHomology S a))
  change
    ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
        (SingularChains.inducedHomology R
          (SingularChains.inducedHomology E
            (SingularChains.inducedHomology S a))) =
      SingularChains.inducedHomology O
        (SingularChains.inducedHomology E
          (SingularChains.inducedHomology S a)) at hret
  have hshearMap : R.comp (E.comp S) = B.comp L := by
    exact overlapRetraction_comp_localCuspShear ell
  calc
    regularResidualH1 ell
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapToRegular ell Option.none) a) =
      regularResidualH1 ell
        (SingularChains.inducedHomology (O.comp (E.comp S)) a) := by
          rw [localOverlapToRegular_cusp_eq_overlap_comp_shear]
    _ = regularResidualH1 ell
        (SingularChains.inducedHomology O
          (SingularChains.inducedHomology E
            (SingularChains.inducedHomology S a))) := by
          apply congrArg (regularResidualH1 ell)
          exact (inducedH1_comp_apply (E.comp S) O a).trans
            (congrArg (SingularChains.inducedHomology O)
              (inducedH1_comp_apply S E a))
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.inducedHomology R
            (SingularChains.inducedHomology E
              (SingularChains.inducedHomology S a)))) :=
      congrArg (regularResidualH1 ell) hret.symm
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.inducedHomology (R.comp (E.comp S)) a)) := by
      rw [inducedH1_comp_apply (E.comp S) R a,
        inducedH1_comp_apply S E a]
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.inducedHomology (B.comp L) a)) := by
      rw [hshearMap]
      rfl
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.inducedHomology B
            (SingularChains.inducedHomology L a))) := by
      rw [inducedH1_comp_apply L B a]
      rfl
    _ = chargedLocalCuspResidualH1 ell a := rfl

theorem cuspFillingKernelCompatibility
    (ell : ℤ)
    (o : CenterResidualCharacter.LocalOverlap ell Option.none)
    (tau : Path (W4W1.CenterFamily.localOverlap ell Option.none o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    CenterResidualCharacter.FillingKernelCompatibility ell Option.none o tau := by
  apply pi1_ker_le_of_h1_ker_le
    (CenterResidualCharacter.localOverlapToFilling ell Option.none) o
    (CenterResidualCharacter.overlapResidualCharacter ell Option.none o tau)
  intro a ha
  have hlocal := cuspLocalFillingH1_kernel_le_chargedResidual_kernel ell ha
  rw [LinearMap.mem_ker] at hlocal ⊢
  have hnat := LinearMap.congr_fun
    (h1CharacterOfPi1_rebased_map ell
      (CenterResidualCharacter.localOverlapToRegular ell Option.none) o tau) a
  change
    h1CharacterOfPi1 o
        (CenterResidualCharacter.overlapResidualCharacter ell Option.none o tau) a =
      regularResidualH1 ell
        (SingularChains.inducedHomology
          (CenterResidualCharacter.localOverlapToRegular ell Option.none) a) at hnat
  exact hnat.trans ((regularResidualH1_localRegular_cusp ell a).trans hlocal)

theorem fillingKernelCompatibility
    (ell : ℤ) (i : SpecialPeriods.Threefold.Puncture)
    (o : CenterResidualCharacter.LocalOverlap ell i)
    (tau : Path (W4W1.CenterFamily.localOverlap ell i o)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    CenterResidualCharacter.FillingKernelCompatibility ell i o tau := by
  cases i with
  | none => exact cuspFillingKernelCompatibility ell o tau
  | some j => exact ellipticFillingKernelCompatibility ell j o tau

end W4W1.CenterResidualDescent
