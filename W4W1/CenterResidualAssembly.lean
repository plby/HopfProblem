/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterResidualDescent

open Set Function Topology

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterResidualAssembly


open W4W1.CenterResidualCharacter
open W4W1.CenterResidualDescent
open W4W1.CenterChargedAssembly

abbrev CData (ell : ℤ) := W4W1.CenterChargedAssembly.D ell
abbrev Puncture := SpecialPeriods.Threefold.Puncture

abbrev RawLiftedPatch (ell : ℤ) (i : SpecialPeriods.Threefold.Index) :=
  ↑((CData ell).projection ⁻¹'
    ((CData ell).patch i : Set SpecialPeriods.TriangleCompactifiedOrbitSpace))

abbrev fillingLiftedPoint (ell : ℤ) (i : Puncture) :
    RawLiftedPatch ell (Option.some i) :=
  ⟨attachmentPoint ell i, attachmentPoint_mem_filling ell i⟩

abbrev regularLiftedPoint (ell : ℤ) (i : Puncture) :
    RawLiftedPatch ell Option.none :=
  ⟨attachmentPoint ell i, attachmentPoint_mem_regular ell i⟩

def attachmentLocalPoint (ell : ℤ) (i : Puncture) :
    CenterResidualCharacter.LocalOverlap ell i :=
  (localOverlapToLiftedHomeomorph ell i).symm (regularOverlapLiftedPoint ell i)

theorem attachmentLocalPoint_toLifted (ell : ℤ) (i : Puncture) :
    localOverlapToLiftedHomeomorph ell i (attachmentLocalPoint ell i) =
      regularOverlapLiftedPoint ell i := by
  exact (localOverlapToLiftedHomeomorph ell i).apply_symm_apply _

theorem attachmentLocalPoint_filling_chart (ell : ℤ) (i : Puncture) :
    (CData ell).patchHomeomorph (Option.some i) (attachmentLocalPoint ell i).val =
      fillingLiftedPoint ell i := by
  apply Subtype.ext
  have h := congrArg Subtype.val (attachmentLocalPoint_toLifted ell i)
  exact h

def attachmentRegularPoint (ell : ℤ) (i : Puncture) :
    SpecialPeriods.Threefold.SpecialRegularFamily :=
  W4W1.CenterFamily.localOverlap ell i (attachmentLocalPoint ell i)

theorem attachmentRegularPoint_chart (ell : ℤ) (i : Puncture) :
    (CData ell).patchHomeomorph Option.none (attachmentRegularPoint ell i) =
      regularLiftedPoint ell i := by
  apply Subtype.ext
  have hglue :
      (CData ell).inclusion (Option.some i) (attachmentLocalPoint ell i).val =
        (CData ell).inclusion Option.none (attachmentRegularPoint ell i) :=
    ((CData ell).inclusion_eq_iff (Option.some i) Option.none
      (attachmentLocalPoint ell i).val (attachmentRegularPoint ell i)).mpr
      ⟨(attachmentLocalPoint ell i).property, rfl⟩
  have hfill := congrArg Subtype.val (attachmentLocalPoint_filling_chart ell i)
  exact hglue.symm.trans hfill

theorem regularPatchInverse_eq_attachmentRegularPoint (ell : ℤ) (i : Puncture) :
    ((CData ell).patchHomeomorph Option.none).symm (regularLiftedPoint ell i) =
      attachmentRegularPoint ell i := by
  apply ((CData ell).patchHomeomorph Option.none).injective
  rw [Homeomorph.apply_symm_apply, attachmentRegularPoint_chart]

attribute [local instance]
  W4W1.CenterResidualCharacter.specialRegularFamilyPathConnectedSpace

def attachmentTau (ell : ℤ) (i : Puncture) :
    Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  PathConnectedSpace.somePath _ _

def regularPatchToMarkedPath (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    Path (((CData ell).patchHomeomorph Option.none).symm (regularLiftedPoint ell i))
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  tau.cast
    (regularPatchInverse_eq_attachmentRegularPoint ell i) rfl

def regularLiftedResidualCharacter (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup (RawLiftedPatch ell Option.none) (regularLiftedPoint ell i) →*
      ResidualGroup ell :=
  (specialRegularResidualCharacterAt ell (regularPatchToMarkedPath ell i tau)).comp
    (homeomorphFundamentalGroupEquiv
      ((CData ell).patchHomeomorph Option.none).symm (regularLiftedPoint ell i)).toMonoidHom

def localFillingResidualCharacter (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup (SpecialPeriods.Threefold.localPiece (Option.some i))
        (attachmentLocalPoint ell i).val →* ResidualGroup ell :=
  fillingResidualCharacter ell i (attachmentLocalPoint ell i) tau
    (fillingKernelCompatibility ell i (attachmentLocalPoint ell i) tau)

def fillingLiftedResidualCharacter (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FillingLiftedGroup ell i →* ResidualGroup ell :=
  (localFillingResidualCharacter ell i tau).comp
    (homeomorphFundamentalGroupEquiv
      ((CData ell).patchHomeomorph (Option.some i)).symm
      (fillingLiftedPoint ell i)).toMonoidHom

def overlapRegularLiftedInclusion (ell : ℤ) (i : Puncture) :
    C(RegularOverlapLifted ell i, RawLiftedPatch ell Option.none) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

def regularPatchInverseMap (ell : ℤ) :
    C(RawLiftedPatch ell Option.none,
      SpecialPeriods.Threefold.SpecialRegularFamily) :=
  ⟨fun x => ((CData ell).patchHomeomorph Option.none).symm x,
    ((CData ell).patchHomeomorph Option.none).symm.continuous⟩

def localOverlapFromLiftedMap (ell : ℤ) (i : Puncture) :
    C(RegularOverlapLifted ell i,
      W4W1.CenterChargedAssembly.LocalOverlap ell i) :=
  (localOverlapToLiftedHomeomorph ell i).symm

def regularInclusion (ell : ℤ) :
    SpecialPeriods.Threefold.SpecialRegularFamily → (CData ell).Space :=
  fun x => (CData ell).inclusion Option.none x

theorem regularInclusion_injective (ell : ℤ) :
    Function.Injective (regularInclusion ell) :=
  (CData ell).inclusion_openEmbedding Option.none |>.injective

def overlapRegularLiftedHom (ell : ℤ) (i : Puncture) :
    RegularOverlapLiftedGroup ell i →*
      FundamentalGroup (RawLiftedPatch ell Option.none) (regularLiftedPoint ell i) :=
  FundamentalGroup.map (overlapRegularLiftedInclusion ell i)
    (regularOverlapLiftedPoint ell i)

def overlapToLocalGroupEquiv (ell : ℤ) (i : Puncture) :
    RegularOverlapLiftedGroup ell i ≃*
      FundamentalGroup (CenterResidualCharacter.LocalOverlap ell i)
        (attachmentLocalPoint ell i) :=
  homeomorphFundamentalGroupEquiv
    (localOverlapToLiftedHomeomorph ell i).symm (regularOverlapLiftedPoint ell i)

theorem fillingLiftedChart_naturality (ell : ℤ) (i : Puncture) :
    (homeomorphFundamentalGroupEquiv
        ((CData ell).patchHomeomorph (Option.some i)).symm
        (fillingLiftedPoint ell i)).toMonoidHom.comp
        (overlapFillingLiftedHom ell i) =
      (CenterResidualCharacter.localOverlapFillingHom ell i
        (attachmentLocalPoint ell i)).comp
        (overlapToLocalGroupEquiv ell i).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem regularLifted_chart_square (ell : ℤ) (i : Puncture) :
    (regularPatchInverseMap ell).comp
        (overlapRegularLiftedInclusion ell i) =
      (CenterResidualCharacter.localOverlapToRegular ell i).comp
        (localOverlapFromLiftedMap ell i) := by
  apply ContinuousMap.ext
  intro z
  apply regularInclusion_injective ell
  let o := (localOverlapToLiftedHomeomorph ell i).symm z
  have hglue :
      (CData ell).inclusion (Option.some i) o.val =
        (CData ell).inclusion Option.none
          (W4W1.CenterFamily.localOverlap ell i o) :=
    ((CData ell).inclusion_eq_iff (Option.some i) Option.none o.val
      (W4W1.CenterFamily.localOverlap ell i o)).mpr ⟨o.property, rfl⟩
  have hlift : localOverlapToLiftedHomeomorph ell i o = z :=
    (localOverlapToLiftedHomeomorph ell i).apply_symm_apply z
  have hfill :
      (CData ell).inclusion (Option.some i) o.val = z.val := by
    have h := congrArg Subtype.val hlift
    exact h
  have hleft := congrArg Subtype.val
    (((CData ell).patchHomeomorph Option.none).apply_symm_apply
      ⟨z.val, z.property.1⟩)
  exact hleft.trans (hglue.symm.trans hfill).symm

theorem regularLiftedCharacter_comp_overlap (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (regularLiftedResidualCharacter ell i tau).comp
        (overlapRegularLiftedHom ell i) =
      (CenterResidualCharacter.overlapResidualCharacter ell i
        (attachmentLocalPoint ell i) tau).comp
        (overlapToLocalGroupEquiv ell i).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  let fL : C(RegularOverlapLifted ell i,
      SpecialPeriods.Threefold.SpecialRegularFamily) :=
    (regularPatchInverseMap ell).comp (overlapRegularLiftedInclusion ell i)
  let fO : C(RegularOverlapLifted ell i,
      CenterResidualCharacter.LocalOverlap ell i) := localOverlapFromLiftedMap ell i
  let pL := p.map fL.continuous
  let pO := p.map fO.continuous
  let pR := pO.map (CenterResidualCharacter.localOverlapToRegular ell i).continuous
  change
    specialRegularResidualCharacter ell
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (regularPatchToMarkedPath ell i tau)
          (SingularChains.loopQuotient pL)) =
      specialRegularResidualCharacter ell
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          tau
          (SingularChains.loopQuotient pR))
  apply Multiplicative.toAdd.injective
  have hL :=
    W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      (specialRegularResidualCharacter ell) (regularPatchToMarkedPath ell i tau) pL
  have hR :=
    W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      (specialRegularResidualCharacter ell) tau pR
  have hhom :
      SingularChains.loopHomologyClass pL =
        SingularChains.loopHomologyClass pR := by
    let fR : C(RegularOverlapLifted ell i,
        SpecialPeriods.Threefold.SpecialRegularFamily) :=
      (CenterResidualCharacter.localOverlapToRegular ell i).comp fO
    calc
      SingularChains.loopHomologyClass pL =
          SingularChains.inducedHomology fL
            (SingularChains.loopHomologyClass p) := by
        exact (SingularChains.inducedHomology_loopHomologyClass fL _ p).symm
      _ = SingularChains.inducedHomology fR
            (SingularChains.loopHomologyClass p) := by
        rw [show fL = fR from regularLifted_chart_square ell i]
      _ = SingularChains.loopHomologyClass (p.map fR.continuous) := by
        exact SingularChains.inducedHomology_loopHomologyClass fR _ p
      _ = SingularChains.loopHomologyClass pR := by
        apply congrArg SingularChains.loopHomologyClass
        apply Path.ext
        funext t
        rfl
  exact hL.symm.trans ((congrArg (regularResidualH1 ell) hhom).trans hR)

theorem fillingLiftedCharacter_comp_overlap (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (fillingLiftedResidualCharacter ell i tau).comp
        (overlapFillingLiftedHom ell i) =
      (CenterResidualCharacter.overlapResidualCharacter ell i
        (attachmentLocalPoint ell i) tau).comp
        (overlapToLocalGroupEquiv ell i).toMonoidHom := by
  ext gamma
  have hchart := DFunLike.congr_fun (fillingLiftedChart_naturality ell i) gamma
  change
    localFillingResidualCharacter ell i tau
        ((homeomorphFundamentalGroupEquiv
          ((CData ell).patchHomeomorph (Option.some i)).symm
          (fillingLiftedPoint ell i))
          (overlapFillingLiftedHom ell i gamma)) = _
  calc
    _ = localFillingResidualCharacter ell i tau
        (CenterResidualCharacter.localOverlapFillingHom ell i
          (attachmentLocalPoint ell i)
          ((overlapToLocalGroupEquiv ell i) gamma)) :=
      congrArg (localFillingResidualCharacter ell i tau) hchart
    _ = CenterResidualCharacter.overlapResidualCharacter ell i
        (attachmentLocalPoint ell i) tau
        ((overlapToLocalGroupEquiv ell i) gamma) :=
      DFunLike.congr_fun
        (CenterResidualCharacter.fillingResidualCharacter_comp_overlap ell i
          (attachmentLocalPoint ell i) tau
          (fillingKernelCompatibility ell i (attachmentLocalPoint ell i)
            tau))
        ((overlapToLocalGroupEquiv ell i) gamma)
    _ = _ := rfl

/-! ## Basepoint-free regular character data -/

theorem rawLiftedRegularPathConnectedSpace (ell : ℤ) :
    PathConnectedSpace (RawLiftedPatch ell Option.none) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (liftedPatch_isPathConnected ell Option.none)

attribute [local instance] rawLiftedRegularPathConnectedSpace

theorem regularOverlapLiftedPathConnectedSpace (ell : ℤ) (i : Puncture) :
    PathConnectedSpace (RegularOverlapLifted ell i) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (liftedPatch_regular_inter_isPathConnected ell i)

attribute [local instance] regularOverlapLiftedPathConnectedSpace
attribute [local instance] partialPatch_pathConnectedSpace

def regularLiftedResidualCharacterAt (ell : ℤ)
    (x : RawLiftedPatch ell Option.none)
    (tau : Path (((CData ell).patchHomeomorph Option.none).symm x)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup (RawLiftedPatch ell Option.none) x →* ResidualGroup ell :=
  (specialRegularResidualCharacterAt ell tau).comp
    (homeomorphFundamentalGroupEquiv
      ((CData ell).patchHomeomorph Option.none).symm x).toMonoidHom

def regularLiftedResidualH1 (ell : ℤ) :
    SingularChains.SingularH1 (RawLiftedPatch ell Option.none) →ₗ[ℤ]
      ResidualBoundaryCokernel ell :=
  (regularResidualH1 ell).comp
    (SingularChains.inducedHomology
      (regularPatchInverseMap ell))

theorem regularLiftedResidualCharacterAt_h1 (ell : ℤ)
    (x : RawLiftedPatch ell Option.none)
    (tau : Path (((CData ell).patchHomeomorph Option.none).symm x)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    h1CharacterOfPi1 x (regularLiftedResidualCharacterAt ell x tau) =
      regularLiftedResidualH1 ell := by
  exact
    h1CharacterOfPi1_rebased_map ell
      (regularPatchInverseMap ell) x tau

theorem regularLiftedResidualCharacterAt_surjective (ell : ℤ)
    (x : RawLiftedPatch ell Option.none)
    (tau : Path (((CData ell).patchHomeomorph Option.none).symm x)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    Function.Surjective (regularLiftedResidualCharacterAt ell x tau) :=
  (specialRegularResidualCharacter_surjective ell).comp
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath tau).surjective.comp
      (homeomorphFundamentalGroupEquiv
        ((CData ell).patchHomeomorph Option.none).symm x).surjective)

theorem monoidHom_eq_of_h1Character_eq
    {X A : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [AddCommGroup A] (x : X)
    (f g : FundamentalGroup X x →* Multiplicative A)
    (h : h1CharacterOfPi1 x f = h1CharacterOfPi1 x g) : f = g := by
  ext gamma
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective gamma
  change (f (SingularChains.loopQuotient p)).toAdd =
    (g (SingularChains.loopQuotient p)).toAdd
  rw [← h1CharacterOfPi1_loop x f p,
    ← h1CharacterOfPi1_loop x g p, h]

theorem h1CharacterOfPi1_rebaseCharacter
    {X A : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [AddCommGroup A] {x y : X} (p : Path x y)
    (chi : FundamentalGroup X y →* Multiplicative A) :
    h1CharacterOfPi1 x (rebaseCharacter p chi) =
      h1CharacterOfPi1 y chi := by
  apply LinearMap.ext
  intro a
  obtain ⟨q, rfl⟩ := SingularChains.loopHomologyClass_surjective x a
  rw [h1CharacterOfPi1_loop]
  exact
    (W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
      y chi p q).symm

theorem h1CharacterOfPi1_comp_map
    {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] [AddCommGroup A]
    (f : C(X, Y)) (x : X)
    (chi : FundamentalGroup Y (f x) →* Multiplicative A) :
    h1CharacterOfPi1 x (chi.comp (FundamentalGroup.map f x)) =
      (h1CharacterOfPi1 (f x) chi).comp
        (SingularChains.inducedHomology f) := by
  apply LinearMap.ext
  intro a
  obtain ⟨p, rfl⟩ := SingularChains.loopHomologyClass_surjective x a
  rw [h1CharacterOfPi1_loop, LinearMap.comp_apply,
    SingularChains.inducedHomology_loopHomologyClass,
    h1CharacterOfPi1_loop]
  rfl

/-! ## The regular chart inside every partial stage -/

def stageRegularInclusion (ell : ℤ) (s : Finset Puncture) :
    C(RawLiftedPatch ell Option.none, partialPatch ell s) :=
  ⟨fun x => ⟨x.val, regular_le_partialPatch ell s x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def overlapPreviousStageLiftedInclusion (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) :
    C(RegularOverlapLifted ell i, partialPatch ell s) :=
  ⟨fun x => ⟨x.val, regular_le_partialPatch ell s x.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def overlapPreviousStageLiftedHom (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) :
    RegularOverlapLiftedGroup ell i →* PreviousStageGroup ell s i :=
  FundamentalGroup.map (overlapPreviousStageLiftedInclusion ell s i)
    (regularOverlapLiftedPoint ell i)

theorem overlapPreviousStageLiftedInclusion_factor (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) :
    overlapPreviousStageLiftedInclusion ell s i =
      (stageRegularInclusion ell s).comp
        (overlapRegularLiftedInclusion ell i) := by
  rfl

theorem overlapPreviousStageLiftedHom_factor (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) :
    overlapPreviousStageLiftedHom ell s i =
      (FundamentalGroup.map (stageRegularInclusion ell s)
        (regularLiftedPoint ell i)).comp (overlapRegularLiftedHom ell i) := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem attachmentLeftGroupEquiv_overlap (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s) :
    (attachmentLeftGroupEquiv ell s i hi).toMonoidHom.comp
        (attachmentCover ell s i hi).overlapHomU =
      (overlapPreviousStageLiftedHom ell s i).comp
        (attachmentOverlapGroupEquiv ell s i hi).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

def ExtendsRegular (ell : ℤ) (s : Finset Puncture)
    (x : RawLiftedPatch ell Option.none)
    (chi : FundamentalGroup (partialPatch ell s)
      (stageRegularInclusion ell s x) →* ResidualGroup ell) : Prop :=
  (h1CharacterOfPi1 (stageRegularInclusion ell s x) chi).comp
      (SingularChains.inducedHomology (stageRegularInclusion ell s)) =
    regularLiftedResidualH1 ell

theorem regularLiftedResidualCharacter_h1 (ell : ℤ) (i : Puncture)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    h1CharacterOfPi1 (regularLiftedPoint ell i)
        (regularLiftedResidualCharacter ell i tau) =
      regularLiftedResidualH1 ell := by
  exact regularLiftedResidualCharacterAt_h1 ell (regularLiftedPoint ell i)
    (regularPatchToMarkedPath ell i tau)

theorem stageCharacter_comp_overlap (ell : ℤ) (s : Finset Puncture)
    (i : Puncture)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    chi.comp (overlapPreviousStageLiftedHom ell s i) =
      (regularLiftedResidualCharacter ell i tau).comp
        (overlapRegularLiftedHom ell i) := by
  ext gamma
  obtain ⟨p⟩ := gamma
  change
    chi (Path.Homotopic.Quotient.mk
      (p.map (overlapPreviousStageLiftedInclusion ell s i).continuous)) =
    regularLiftedResidualCharacter ell i tau
      (Path.Homotopic.Quotient.mk
        (p.map (overlapRegularLiftedInclusion ell i).continuous))
  change
    (chi (Path.Homotopic.Quotient.mk
      (p.map (overlapPreviousStageLiftedInclusion ell s i).continuous))).toAdd =
    (regularLiftedResidualCharacter ell i tau
      (Path.Homotopic.Quotient.mk
        (p.map (overlapRegularLiftedInclusion ell i).continuous))).toAdd
  let pR := p.map (overlapRegularLiftedInclusion ell i).continuous
  let pS := p.map (overlapPreviousStageLiftedInclusion ell s i).continuous
  have hpaths :
      SingularChains.loopHomologyClass pS =
        SingularChains.inducedHomology (stageRegularInclusion ell s)
          (SingularChains.loopHomologyClass pR) := by
    rw [SingularChains.inducedHomology_loopHomologyClass]
    apply congrArg SingularChains.loopHomologyClass
    apply Path.ext
    funext t
    rfl
  calc
    (chi (SingularChains.loopQuotient pS)).toAdd =
        h1CharacterOfPi1 (stageRegularInclusion ell s
          (regularLiftedPoint ell i)) chi
          (SingularChains.loopHomologyClass pS) :=
      (h1CharacterOfPi1_loop _ chi pS).symm
    _ = h1CharacterOfPi1 (stageRegularInclusion ell s
          (regularLiftedPoint ell i)) chi
          (SingularChains.inducedHomology (stageRegularInclusion ell s)
            (SingularChains.loopHomologyClass pR)) :=
      congrArg _ hpaths
    _ = regularLiftedResidualH1 ell
          (SingularChains.loopHomologyClass pR) :=
      LinearMap.congr_fun hext _
    _ = h1CharacterOfPi1 (regularLiftedPoint ell i)
          (regularLiftedResidualCharacter ell i tau)
          (SingularChains.loopHomologyClass pR) := by
      rw [regularLiftedResidualCharacter_h1]
    _ = (regularLiftedResidualCharacter ell i tau
          (SingularChains.loopQuotient pR)).toAdd :=
      h1CharacterOfPi1_loop _ _ pR

def attachmentLeftCharacter (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell) :
    (attachmentCover ell s i hi).UGroup →* ResidualGroup ell :=
  chi.comp (attachmentLeftGroupEquiv ell s i hi).toMonoidHom

def attachmentRightCharacter (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (attachmentCover ell s i hi).VGroup →* ResidualGroup ell :=
  (fillingLiftedResidualCharacter ell i tau).comp
    (attachmentRightGroupEquiv ell s i hi).toMonoidHom

theorem attachmentCharacters_compatible (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (attachmentCover ell s i hi).Compatible
      (attachmentLeftCharacter ell s i hi chi)
      (attachmentRightCharacter ell s i hi tau) := by
  ext gamma
  let a := (attachmentOverlapGroupEquiv ell s i hi) gamma
  have hleft := DFunLike.congr_fun
    (attachmentLeftGroupEquiv_overlap ell s i hi) gamma
  have hstage := DFunLike.congr_fun
    (stageCharacter_comp_overlap ell s i chi hext tau) a
  have hregular := DFunLike.congr_fun
    (regularLiftedCharacter_comp_overlap ell i tau) a
  have hfilling := DFunLike.congr_fun
    (fillingLiftedCharacter_comp_overlap ell i tau) a
  have hright := DFunLike.congr_fun
    (attachmentRightGroupEquiv_overlap ell s i hi) gamma
  change
    chi ((attachmentLeftGroupEquiv ell s i hi)
      ((attachmentCover ell s i hi).overlapHomU gamma)) =
    fillingLiftedResidualCharacter ell i tau
      ((attachmentRightGroupEquiv ell s i hi)
        ((attachmentCover ell s i hi).overlapHomV gamma))
  calc
    _ = chi (overlapPreviousStageLiftedHom ell s i a) := congrArg chi hleft
    _ = regularLiftedResidualCharacter ell i tau
        (overlapRegularLiftedHom ell i a) := hstage
    _ = CenterResidualCharacter.overlapResidualCharacter ell i
        (attachmentLocalPoint ell i) tau
        ((overlapToLocalGroupEquiv ell i) a) := hregular
    _ = fillingLiftedResidualCharacter ell i tau
        (overlapFillingLiftedHom ell i a) := hfilling.symm
    _ = _ := congrArg (fillingLiftedResidualCharacter ell i tau) hright.symm

def attachResidualCharacter (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    AttachmentGroup ell s i →* ResidualGroup ell :=
  attachmentLift ell s i hi
    (attachmentLeftCharacter ell s i hi chi)
    (attachmentRightCharacter ell s i hi tau)
    (attachmentCharacters_compatible ell s i hi chi hext tau)

theorem attachResidualCharacter_surjective (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint)
    (hsurj : Function.Surjective chi) :
    Function.Surjective
      (attachResidualCharacter ell s i hi chi hext tau) := by
  apply attachmentLift_surjective_of_left ell s i hi
  exact hsurj.comp (attachmentLeftGroupEquiv ell s i hi).surjective

theorem attachResidualCharacter_comp_previousStage (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (attachResidualCharacter ell s i hi chi hext tau).comp
        (previousStageHom ell s i) = chi := by
  ext gamma
  obtain ⟨u, rfl⟩ := (attachmentLeftGroupEquiv ell s i hi).surjective gamma
  have hinc := DFunLike.congr_fun
    (attachmentLeftGroupEquiv_inclusion ell s i hi) u
  have hlift := DFunLike.congr_fun
    (attachmentLift_comp_left ell s i hi
      (attachmentLeftCharacter ell s i hi chi)
      (attachmentRightCharacter ell s i hi tau)
      (attachmentCharacters_compatible ell s i hi chi hext tau)) u
  change
    attachResidualCharacter ell s i hi chi hext tau
        (previousStageHom ell s i
          ((attachmentLeftGroupEquiv ell s i hi) u)) =
      chi ((attachmentLeftGroupEquiv ell s i hi) u)
  have hinc' :
      previousStageHom ell s i ((attachmentLeftGroupEquiv ell s i hi) u) =
        (attachmentCover ell s i hi).inclusionHomU u := hinc
  rw [hinc']
  exact hlift

theorem stageRegularInclusion_insert_fundamentalGroup_map
    (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (x : RawLiftedPatch ell Option.none) :
    (FundamentalGroup.map (previousStageInclusion ell s i)
      (stageRegularInclusion ell s x)).comp
        (FundamentalGroup.map (stageRegularInclusion ell s) x) =
      FundamentalGroup.map (stageRegularInclusion ell (Insert.insert i s)) x := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

def regularToAttachmentLeft (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    C(RawLiftedPatch ell Option.none, (attachmentCover ell s i hi).U) :=
  ⟨fun x => ⟨⟨x.val, regular_le_partialPatch ell (Insert.insert i s) x.property⟩,
      regular_le_partialPatch ell s x.property⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

def regularToAttachmentLeftHom (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    FundamentalGroup (RawLiftedPatch ell Option.none) (regularLiftedPoint ell i) →*
      (attachmentCover ell s i hi).UGroup :=
  FundamentalGroup.map (regularToAttachmentLeft ell s i hi)
    (regularLiftedPoint ell i)

theorem attachmentLeftGroupEquiv_regular (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s) :
    (attachmentLeftGroupEquiv ell s i hi).toMonoidHom.comp
        (regularToAttachmentLeftHom ell s i hi) =
      FundamentalGroup.map (stageRegularInclusion ell s)
        (regularLiftedPoint ell i) := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem attachmentInclusionU_regular (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s) :
    (attachmentCover ell s i hi).inclusionHomU.comp
        (regularToAttachmentLeftHom ell s i hi) =
      FundamentalGroup.map
        (stageRegularInclusion ell (Insert.insert i s))
        (regularLiftedPoint ell i) := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem attachResidualCharacter_comp_stageRegular (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    (attachResidualCharacter ell s i hi chi hext tau).comp
        (FundamentalGroup.map
          (stageRegularInclusion ell (Insert.insert i s))
          (regularLiftedPoint ell i)) =
      chi.comp
        (FundamentalGroup.map (stageRegularInclusion ell s)
          (regularLiftedPoint ell i)) := by
  ext gamma
  let u := regularToAttachmentLeftHom ell s i hi gamma
  have hnew := DFunLike.congr_fun
    (attachmentInclusionU_regular ell s i hi) gamma
  have hold := DFunLike.congr_fun
    (attachmentLeftGroupEquiv_regular ell s i hi) gamma
  have hlift := DFunLike.congr_fun
    (attachmentLift_comp_left ell s i hi
      (attachmentLeftCharacter ell s i hi chi)
      (attachmentRightCharacter ell s i hi tau)
      (attachmentCharacters_compatible ell s i hi chi hext tau)) u
  calc
    attachResidualCharacter ell s i hi chi hext tau
        (FundamentalGroup.map
          (stageRegularInclusion ell (Insert.insert i s))
          (regularLiftedPoint ell i) gamma) =
      attachResidualCharacter ell s i hi chi hext tau
        ((attachmentCover ell s i hi).inclusionHomU u) :=
      congrArg _ hnew.symm
    _ = attachmentLeftCharacter ell s i hi chi u := hlift
    _ = chi ((attachmentLeftGroupEquiv ell s i hi) u) := rfl
    _ = chi (FundamentalGroup.map (stageRegularInclusion ell s)
          (regularLiftedPoint ell i) gamma) := congrArg chi hold

theorem attachResidualCharacter_extendsRegular (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    ExtendsRegular ell (Insert.insert i s) (regularLiftedPoint ell i)
      (attachResidualCharacter ell s i hi chi hext tau) := by
  unfold ExtendsRegular
  have hnew := h1CharacterOfPi1_comp_map
    (stageRegularInclusion ell (Insert.insert i s))
    (regularLiftedPoint ell i)
    (attachResidualCharacter ell s i hi chi hext tau)
  have hold := h1CharacterOfPi1_comp_map
    (stageRegularInclusion ell s) (regularLiftedPoint ell i) chi
  calc
    (h1CharacterOfPi1
        (stageRegularInclusion ell (Insert.insert i s)
          (regularLiftedPoint ell i))
        (attachResidualCharacter ell s i hi chi hext tau)).comp
          (SingularChains.inducedHomology
            (stageRegularInclusion ell (Insert.insert i s))) =
      h1CharacterOfPi1 (regularLiftedPoint ell i)
        ((attachResidualCharacter ell s i hi chi hext tau).comp
          (FundamentalGroup.map
            (stageRegularInclusion ell (Insert.insert i s))
            (regularLiftedPoint ell i))) := hnew.symm
    _ = h1CharacterOfPi1 (regularLiftedPoint ell i)
        (chi.comp (FundamentalGroup.map (stageRegularInclusion ell s)
          (regularLiftedPoint ell i))) :=
      congrArg (h1CharacterOfPi1 (regularLiftedPoint ell i))
        (attachResidualCharacter_comp_stageRegular ell s i hi chi hext tau)
    _ = (h1CharacterOfPi1
          (stageRegularInclusion ell s (regularLiftedPoint ell i)) chi).comp
        (SingularChains.inducedHomology (stageRegularInclusion ell s)) := hold
    _ = regularLiftedResidualH1 ell := hext

def stagePathToAttachment (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (x : RawLiftedPatch ell Option.none) :
    Path (stageRegularInclusion ell (Insert.insert i s) x)
      (attachmentBase ell s i) :=
  PathConnectedSpace.somePath _ _

def rebasedAttachResidualCharacter (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (x : RawLiftedPatch ell Option.none)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    FundamentalGroup (partialPatch ell (Insert.insert i s))
        (stageRegularInclusion ell (Insert.insert i s) x) →*
      ResidualGroup ell :=
  rebaseCharacter (stagePathToAttachment ell s i x)
    (attachResidualCharacter ell s i hi chi hext tau)

theorem rebasedAttachResidualCharacter_surjective (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (x : RawLiftedPatch ell Option.none)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint)
    (hsurj : Function.Surjective chi) :
    Function.Surjective
      (rebasedAttachResidualCharacter ell s i hi x chi hext tau) :=
  (attachResidualCharacter_surjective ell s i hi chi hext tau hsurj).comp
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (stagePathToAttachment ell s i x)).surjective

theorem rebasedAttachResidualCharacter_extendsRegular (ell : ℤ)
    (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (x : RawLiftedPatch ell Option.none)
    (chi : PreviousStageGroup ell s i →* ResidualGroup ell)
    (hext : ExtendsRegular ell s (regularLiftedPoint ell i) chi)
    (tau : Path (attachmentRegularPoint ell i)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint) :
    ExtendsRegular ell (Insert.insert i s) x
      (rebasedAttachResidualCharacter ell s i hi x chi hext tau) := by
  unfold ExtendsRegular
  change
    (h1CharacterOfPi1 (stageRegularInclusion ell (Insert.insert i s) x)
      (rebaseCharacter (stagePathToAttachment ell s i x)
        (attachResidualCharacter ell s i hi chi hext tau))).comp
          (SingularChains.inducedHomology
            (stageRegularInclusion ell (Insert.insert i s))) =
      regularLiftedResidualH1 ell
  rw [h1CharacterOfPi1_rebaseCharacter]
  exact attachResidualCharacter_extendsRegular ell s i hi chi hext tau

/-! ## Empty stage and the finite-stage induction -/

def emptyStageHomeomorph (ell : ℤ) :
    partialPatch ell ∅ ≃ₜ RawLiftedPatch ell Option.none :=
  Homeomorph.setCongr (by
    change (partialPatch ell ∅ : Set (Space ell)) =
      (liftedPatch ell Option.none : Set (Space ell))
    rw [partialPatch_empty])

def emptyStageTau (ell : ℤ) (x : RawLiftedPatch ell Option.none) :
    Path (((CData ell).patchHomeomorph Option.none).symm x)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  @PathConnectedSpace.somePath
    SpecialPeriods.Threefold.SpecialRegularFamily _
    W4W1.CenterResidualCharacter.specialRegularFamilyPathConnectedSpace
    (((CData ell).patchHomeomorph Option.none).symm x)
    SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint

def emptyStageResidualCharacter (ell : ℤ)
    (x : RawLiftedPatch ell Option.none) :
    FundamentalGroup (partialPatch ell ∅)
        (stageRegularInclusion ell ∅ x) →* ResidualGroup ell :=
  (regularLiftedResidualCharacterAt ell x (emptyStageTau ell x)).comp
    (homeomorphFundamentalGroupEquiv (emptyStageHomeomorph ell)
      (stageRegularInclusion ell ∅ x)).toMonoidHom

theorem emptyStageResidualCharacter_comp_stageRegular (ell : ℤ)
    (x : RawLiftedPatch ell Option.none) :
    (emptyStageResidualCharacter ell x).comp
        (FundamentalGroup.map (stageRegularInclusion ell ∅) x) =
      regularLiftedResidualCharacterAt ell x (emptyStageTau ell x) := by
  ext gamma
  obtain ⟨p⟩ := gamma
  rfl

theorem emptyStageResidualCharacter_surjective (ell : ℤ)
    (x : RawLiftedPatch ell Option.none) :
    Function.Surjective (emptyStageResidualCharacter ell x) :=
  (regularLiftedResidualCharacterAt_surjective ell x (emptyStageTau ell x)).comp
    (homeomorphFundamentalGroupEquiv (emptyStageHomeomorph ell)
      (stageRegularInclusion ell ∅ x)).surjective

theorem emptyStageResidualCharacter_extendsRegular (ell : ℤ)
    (x : RawLiftedPatch ell Option.none) :
    ExtendsRegular ell ∅ x (emptyStageResidualCharacter ell x) := by
  unfold ExtendsRegular
  calc
    (h1CharacterOfPi1 (stageRegularInclusion ell ∅ x)
        (emptyStageResidualCharacter ell x)).comp
          (SingularChains.inducedHomology (stageRegularInclusion ell ∅)) =
      h1CharacterOfPi1 x
        ((emptyStageResidualCharacter ell x).comp
          (FundamentalGroup.map (stageRegularInclusion ell ∅) x)) :=
      (h1CharacterOfPi1_comp_map (stageRegularInclusion ell ∅) x
        (emptyStageResidualCharacter ell x)).symm
    _ = h1CharacterOfPi1 x
        (regularLiftedResidualCharacterAt ell x (emptyStageTau ell x)) :=
      congrArg (h1CharacterOfPi1 x)
        (emptyStageResidualCharacter_comp_stageRegular ell x)
    _ = regularLiftedResidualH1 ell :=
      regularLiftedResidualCharacterAt_h1 ell x (emptyStageTau ell x)

theorem exists_stageResidualCharacter (ell : ℤ)
    (s : Finset Puncture) (x : RawLiftedPatch ell Option.none) :
    ∃ chi : FundamentalGroup (partialPatch ell s)
        (stageRegularInclusion ell s x) →* ResidualGroup ell,
      Function.Surjective chi ∧ ExtendsRegular ell s x chi := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
      exact ⟨emptyStageResidualCharacter ell x,
        emptyStageResidualCharacter_surjective ell x,
        emptyStageResidualCharacter_extendsRegular ell x⟩
  | @insert i s hi ih =>
      obtain ⟨chi, hsurj, hext⟩ := ih (regularLiftedPoint ell i)
      let tau := attachmentTau ell i
      exact ⟨rebasedAttachResidualCharacter ell s i hi x chi hext tau,
        rebasedAttachResidualCharacter_surjective ell s i hi x chi hext tau hsurj,
        rebasedAttachResidualCharacter_extendsRegular ell s i hi x chi hext tau⟩

/-! ## The global residual character and the circuit-facing endpoint -/

abbrev globalRegularBase (ell : ℤ) : RawLiftedPatch ell Option.none :=
  regularLiftedPoint ell (Option.none : Puncture)

abbrev fullStageBase (ell : ℤ) : partialPatch ell Finset.univ :=
  stageRegularInclusion ell Finset.univ (globalRegularBase ell)

abbrev twistedResidualBase (ell : ℤ) : Space ell :=
  fullStageHomeomorph ell (fullStageBase ell)

def fullStageResidualCharacter (ell : ℤ) :
    FundamentalGroup (partialPatch ell Finset.univ) (fullStageBase ell) →*
      ResidualGroup ell :=
  (exists_stageResidualCharacter ell Finset.univ (globalRegularBase ell)).choose

theorem fullStageResidualCharacter_surjective (ell : ℤ) :
    Function.Surjective (fullStageResidualCharacter ell) :=
  (exists_stageResidualCharacter ell Finset.univ
    (globalRegularBase ell)).choose_spec.1

def twistedResidualCharacter (ell : ℤ) :
    FundamentalGroup (Space ell) (twistedResidualBase ell) →* ResidualGroup ell :=
  (fullStageResidualCharacter ell).comp
    (homeomorphFundamentalGroupEquiv (fullStageHomeomorph ell)
      (fullStageBase ell)).symm.toMonoidHom

theorem twistedResidualCharacter_surjective (ell : ℤ) :
    Function.Surjective (twistedResidualCharacter ell) :=
  (fullStageResidualCharacter_surjective ell).comp
    (homeomorphFundamentalGroupEquiv (fullStageHomeomorph ell)
      (fullStageBase ell)).symm.surjective

theorem residualBoundaryCokernel_subsingleton_of_twisted_simplyConnected
    (ell : ℤ) (hsc : SimplyConnectedSpace (Space ell)) :
    Subsingleton (ResidualBoundaryCokernel ell) := by
  let _ : SimplyConnectedSpace (Space ell) := hsc
  exact (twistedResidualCharacter_surjective ell).subsingleton

theorem ell_eq_zero_of_twisted_simplyConnected (ell : ℤ)
    (hsc : SimplyConnectedSpace (Space ell)) : ell = 0 :=
  (residualBoundaryCokernel_subsingleton_iff ell).mp
    (residualBoundaryCokernel_subsingleton_of_twisted_simplyConnected ell hsc)

theorem ell_eq_zero_of_centerSpace_simplyConnected (ell : ℤ)
    (hsc : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell)) :
    ell = 0 :=
  ell_eq_zero_of_twisted_simplyConnected ell hsc

theorem w3_of_centerSpace_simplyConnected (ell : ℤ)
    (hsc : SimplyConnectedSpace (W4W1.CenterFamily.CenterSpace ell)) :
    W4W1.W3 ell :=
  (CenterBoundary.paperRelationMatrix_isUnit_iff ell).2
    (ell_eq_zero_of_centerSpace_simplyConnected ell hsc)

theorem w2_to_w3 (ell : ℤ) (P : ThreeColumnPage.Data ℤ) :
    W4W1.W2 (W4W1.CenterFamily.CenterSpace ell) P → W4W1.W3 ell := by
  intro hW2
  exact w3_of_centerSpace_simplyConnected ell hW2.1

end W4W1.CenterResidualAssembly
