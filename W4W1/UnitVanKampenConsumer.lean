/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterFamily
import W4W1.Worlds
import Hopf.Proof.LCP.BoundaryTopology
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity

/-!
# Retained source van Kampen attachment machinery

This module retains the old-source sequential attachment covers and their
fundamental-group and simple-connectivity receipts. It routes the four-piece
source star through three successive two-open covers using the generic
van Kampen surjectivity corollary and the checked local SpecialPeriods inputs.

The native CenterFamily carrier is a separate construction. Its circuit-facing
W3-to-simple-connectivity wrapper lives downstream in CenterLowerPage, where
the native zero-framing receipt is available without a reverse import into
this early source module. No lower-transfer or full W3-to-W2 theorem is
proved here.
-/

open Set Function Topology

noncomputable section

namespace W4W1.CenterUnitVanKampen



/-! ## The actual sequential attachment cover, routed through the new library van Kampen core -/

/--
At one attachment stage, the old partial union and the next filling form an actual two-open cover
of the enlarged partial union.
-/
def attachmentCover (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    FundamentalGroup.VanKampen.Cocone.TwoOpenCover
      (SpecialPeriods.Threefold.partialPatch (Insert.insert i s)) where
  U := SpecialPeriods.Threefold.attachmentLeft s i
  V := SpecialPeriods.Threefold.attachmentRight s i
  cover := SpecialPeriods.Threefold.attachmentLeft_union_right s i
  pathConnectedU := SpecialPeriods.Threefold.attachmentLeft_isPathConnected s i
  pathConnectedV := SpecialPeriods.Threefold.attachmentRight_isPathConnected s i
  pathConnectedIntersection :=
    SpecialPeriods.Threefold.attachmentIntersection_isPathConnected s i hi
  base := SpecialPeriods.Threefold.attachmentBase s i
  baseU := SpecialPeriods.Threefold.attachmentPoint_mem_partialPatch s i
  baseV := SpecialPeriods.Threefold.attachmentPoint_mem_filling i

def attachmentLeftGroupEquiv (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    (attachmentCover s i hi).UGroup ≃*
      SpecialPeriods.Threefold.PreviousStageGroup s i :=
  homeomorphFundamentalGroupEquiv
    (SpecialPeriods.Threefold.attachmentLeftHomeomorph s i hi)
    (attachmentCover s i hi).baseUPoint

def attachmentRightGroupEquiv (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    (attachmentCover s i hi).VGroup ≃*
      SpecialPeriods.Threefold.FillingGroup i :=
  homeomorphFundamentalGroupEquiv
    (SpecialPeriods.Threefold.attachmentRightHomeomorph s i hi)
    (attachmentCover s i hi).baseVPoint

def attachmentOverlapGroupEquiv (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    (attachmentCover s i hi).OverlapGroup ≃*
      SpecialPeriods.Threefold.RegularOverlapGroup i :=
  homeomorphFundamentalGroupEquiv
    (SpecialPeriods.Threefold.attachmentOverlapHomeomorph s i hi)
    (attachmentCover s i hi).baseOverlapPoint

theorem attachmentLeftGroupEquiv_inclusion
    (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    (SpecialPeriods.Threefold.previousStageHom s i).comp
        (attachmentLeftGroupEquiv s i hi).toMonoidHom =
      (attachmentCover s i hi).inclusionHomU := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem attachmentRightGroupEquiv_overlap
    (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s) :
    (attachmentRightGroupEquiv s i hi).toMonoidHom.comp
        (attachmentCover s i hi).overlapHomV =
      (SpecialPeriods.Threefold.overlapFillingHom i).comp
        (attachmentOverlapGroupEquiv s i hi).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

/-- One honest van Kampen attachment preserves surjectivity from the previous stage. -/
theorem previousStageHom_surjective_of_overlapFillingHom_surjective
    (s : Finset SpecialPeriods.Threefold.Puncture)
    (i : SpecialPeriods.Threefold.Puncture) (hi : i ∉ s)
    (hF : Function.Surjective (SpecialPeriods.Threefold.overlapFillingHom i)) :
    Function.Surjective (SpecialPeriods.Threefold.previousStageHom s i) := by
  have hV : Function.Surjective (attachmentCover s i hi).overlapHomV := by
    intro gamma
    obtain ⟨delta, hdelta⟩ := hF (attachmentRightGroupEquiv s i hi gamma)
    obtain ⟨epsilon, hepsilon⟩ := (attachmentOverlapGroupEquiv s i hi).surjective delta
    refine ⟨epsilon, (attachmentRightGroupEquiv s i hi).injective ?_⟩
    exact
      (DFunLike.congr_fun (attachmentRightGroupEquiv_overlap s i hi) epsilon).trans
        ((congrArg (SpecialPeriods.Threefold.overlapFillingHom i) hepsilon).trans hdelta)
  intro gamma
  obtain ⟨delta, hdelta⟩ :=
    (attachmentCover s i hi).inclusionHomU_surjective_of_overlapHomV_surjective hV gamma
  exact
    ⟨attachmentLeftGroupEquiv s i hi delta,
      (DFunLike.congr_fun (attachmentLeftGroupEquiv_inclusion s i hi) delta).trans hdelta⟩

/-- Iterating the actual attachment covers makes the regular chart surjective on `pi_1`. -/
theorem stageRegularInclusion_fundamentalGroup_map_surjective
    (hF : ∀ i : SpecialPeriods.Threefold.Puncture,
      Function.Surjective (SpecialPeriods.Threefold.overlapFillingHom i))
    (s : Finset SpecialPeriods.Threefold.Puncture)
    (x : SpecialPeriods.Threefold.liftedPatch Option.none) :
    Function.Surjective
      (FundamentalGroup.map (SpecialPeriods.Threefold.stageRegularInclusion s) x) := by
  induction s using Finset.induction_on with
  | empty =>
      exact
        SpecialPeriods.Threefold.stageRegularInclusion_empty_fundamentalGroup_map_surjective x
  | @insert i s hi ih =>
      let := SpecialPeriods.Threefold.partialPatch_pathConnectedSpace s
      have hprev :=
        FundamentalGroup.map_surjective_at_of_pathConnected
          (SpecialPeriods.Threefold.previousStageInclusion s i)
          ⟨SpecialPeriods.Threefold.attachmentPoint i,
            SpecialPeriods.Threefold.attachmentPoint_mem_partialPatch s i⟩
          (SpecialPeriods.Threefold.stageRegularInclusion s x)
          (previousStageHom_surjective_of_overlapFillingHom_surjective s i hi (hF i))
      have hcomp := hprev.comp ih
      rw [← SpecialPeriods.Threefold.stageRegularInclusion_insert_fundamentalGroup_map s i x]
      exact hcomp

theorem regularLiftedInclusion_fundamentalGroup_map_surjective
    (hF : ∀ i : SpecialPeriods.Threefold.Puncture,
      Function.Surjective (SpecialPeriods.Threefold.overlapFillingHom i))
    (x : SpecialPeriods.Threefold.liftedPatch Option.none) :
    Function.Surjective
      (FundamentalGroup.map SpecialPeriods.Threefold.regularLiftedInclusion x) := by
  have hstage :=
    stageRegularInclusion_fundamentalGroup_map_surjective hF Finset.univ x
  have hfull :=
    (SpecialPeriods.Threefold.fullStageFundamentalGroupEquiv
      (SpecialPeriods.Threefold.stageRegularInclusion Finset.univ x)).surjective
  have hmap :
    (SpecialPeriods.Threefold.fullStageFundamentalGroupEquiv
          (SpecialPeriods.Threefold.stageRegularInclusion Finset.univ x)).toMonoidHom.comp
        (FundamentalGroup.map
          (SpecialPeriods.Threefold.stageRegularInclusion Finset.univ) x) =
      FundamentalGroup.map SpecialPeriods.Threefold.regularLiftedInclusion x := by
    ext gamma
    obtain ⟨p⟩ := gamma
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl
  rw [← hmap]
  exact hfull.comp hstage

/-- The actual source regular-family inclusion is surjective, via the new library core. -/
theorem sourceRegularFamilyInclusion_fundamentalGroup_surjective
    (x : SpecialPeriods.Threefold.SpecialRegularFamily) :
    Function.Surjective
      (FundamentalGroup.map SpecialPeriods.Threefold.regularFamilyInclusionMap x) := by
  let e := SpecialPeriods.Threefold.gluingData.patchHomeomorph Option.none
  have hpatch :=
    regularLiftedInclusion_fundamentalGroup_map_surjective
      SpecialPeriods.Threefold.overlapFillingHom_surjective (e x)
  have hlocal := (homeomorphFundamentalGroupEquiv e x).surjective
  have hmap :
    (FundamentalGroup.map SpecialPeriods.Threefold.regularLiftedInclusion (e x)).comp
        (homeomorphFundamentalGroupEquiv e x).toMonoidHom =
      FundamentalGroup.map SpecialPeriods.Threefold.regularFamilyInclusionMap x := by
    ext gamma
    obtain ⟨p⟩ := gamma
    apply congrArg Path.Homotopic.Quotient.mk
    ext t
    rfl
  rw [← hmap]
  exact hpatch.comp hlocal

/-! ## Unit-only relator discharge -/

theorem sourceRegularHom_surjective :
    Function.Surjective SpecialPeriods.Threefold.PiOne.regularHom :=
  sourceRegularFamilyInclusion_fundamentalGroup_surjective
    SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint

/-- Homomorphisms from the actual source `pi_1` are determined by the marked regular generators. -/
theorem sourceHom_ext {H : Type*} [Monoid H]
    (f g : SpecialPeriods.Threefold.PiOne.GlobalGroup →* H)
    (hL : ∀ v : Multiplicative PeriodLattice,
      f (SpecialPeriods.Threefold.PiOne.latticeHom v) =
        g (SpecialPeriods.Threefold.PiOne.latticeHom v))
    (hM : ∀ b : Bool,
      f (SpecialPeriods.Threefold.PiOne.meridian b) =
        g (SpecialPeriods.Threefold.PiOne.meridian b)) : f = g := by
  have h :=
    PeriodFamily.markedRegularFundamentalGroupHom_ext SpecialPeriods.specialPeriodMap
      SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂
      (f.comp SpecialPeriods.Threefold.PiOne.regularHom)
      (g.comp SpecialPeriods.Threefold.PiOne.regularHom) hL hM
  ext gamma
  obtain ⟨delta, rfl⟩ := sourceRegularHom_surjective gamma
  exact DFunLike.congr_fun h delta

theorem sourceHom_eq_one {H : Type*} [Monoid H]
    (f : SpecialPeriods.Threefold.PiOne.GlobalGroup →* H)
    (hL : ∀ v : Multiplicative PeriodLattice,
      f (SpecialPeriods.Threefold.PiOne.latticeHom v) = 1)
    (hM : ∀ b : Bool, f (SpecialPeriods.Threefold.PiOne.meridian b) = 1) : f = 1 :=
  sourceHom_ext f 1 hL hM

/-- The source fundamental group is trivial using only the unit relators, not a family census. -/
theorem sourceFundamentalGroup_eq_one
    (gamma : SpecialPeriods.Threefold.PiOne.GlobalGroup) : gamma = 1 := by
  let c := SpecialPeriods.Threefold.PiOne.orientedCentral
    PeriodFamily.Meridians.normalizationReversesMeridians
  let x := SpecialPeriods.Threefold.PiOne.meridian Bool.false
  let y := SpecialPeriods.Threefold.PiOne.meridian Bool.true
  have hgen :=
    TwistGroup.main_realization_generators_eq_one c x y
      (SpecialPeriods.Threefold.PiOne.orientedCentral_commute
        PeriodFamily.Meridians.normalizationReversesMeridians _)
      (SpecialPeriods.Threefold.PiOne.orientedCentral_commute
        PeriodFamily.Meridians.normalizationReversesMeridians _)
      SpecialPeriods.Threefold.PiOne.meridian_product_eq_one
      SpecialPeriods.Threefold.PiOne.meridian_first_cube
      SpecialPeriods.Threefold.PiOne.meridian_second_fourth
  have hc : SpecialPeriods.Threefold.PiOne.c = 1 :=
    SpecialPeriods.Threefold.PiOne.c_eq_one_of_orientedCentral_eq_one
      PeriodFamily.Meridians.normalizationReversesMeridians hgen.1
  have hid :
      MonoidHom.id SpecialPeriods.Threefold.PiOne.GlobalGroup =
        (1 : SpecialPeriods.Threefold.PiOne.GlobalGroup →*
          SpecialPeriods.Threefold.PiOne.GlobalGroup) := by
    apply sourceHom_eq_one
    · intro v
      change SpecialPeriods.Threefold.PiOne.latticeHom
          (Multiplicative.ofAdd v.toAdd) = 1
      rw [SpecialPeriods.Threefold.PiOne.latticeHom_eq_c_zpow, hc, one_zpow]
    · intro b
      cases b
      · exact hgen.2.1
      · exact hgen.2.2
  exact DFunLike.congr_fun hid gamma

/-- Path connectedness uses the actual connected glued carrier and its genuine charted topology. -/
theorem sourcePathConnectedSpace :
    PathConnectedSpace SpecialPeriods.Threefold.Space := by
  let := SpecialPeriods.Threefold.chartedSpace
  let : LocallyPathConnectedSpace SpecialPeriods.Threefold.Space :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ComplexPlane₂)
      SpecialPeriods.Threefold.Space
  exact pathConnectedSpace_iff_connectedSpace.mpr SpecialPeriods.Threefold.space_connected

/-- The source carrier is simply connected by the actual van Kampen computation. -/
theorem sourceSimplyConnectedSpace :
    SimplyConnectedSpace SpecialPeriods.Threefold.Space := by
  let := sourcePathConnectedSpace
  exact
    FundamentalGroup.simplyConnectedSpace_of_eq_one
      SpecialPeriods.Threefold.PiOne.basepoint sourceFundamentalGroup_eq_one

end W4W1.CenterUnitVanKampen
