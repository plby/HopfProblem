/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.SheafificationNeighborhoodGerm
import Lib.Topology.Sheaves.OpenRestrictionStalk
import W4W1.CoreAH1LocalSystem.CoverLocalPatch
import W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation
import W4W1.CoreAH1LocalSystem.DeckComparison

/-!
# Local constancy of the coherent H¹ stalk comparison

Charged production adapter deriving local constancy from local sheafification representatives and the coherent
compact-product calculation.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Opposite


namespace W4W1.CoreAH1LocalSystem.LocalConstancy

open W4W1.CenterR1ResolutionModel
open W4W1.CenterRegularH1LocalSystem
open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularOpenBallZero
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CoreAH1LocalSystem.CoverPointwiseComparison
open W4W1.CoreAH1LocalSystem.CoverLocalPatch
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CoreAH1LocalSystem.ProductH1Constancy
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization

attribute [local instance] SpecialPeriods.Triangle.discreteFreeGroup
  SpecialPeriods.Triangle.discreteFreeGroup_discrete
attribute [local instance] SpecialPeriods.triangleRegularQuotientChartedSpace
  SpecialPeriods.triangleOrbitChartedSpace
  SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.triangleTorusAction
  SpecialPeriods.triangleTorusAction_continuous
attribute [local instance] regularCohomologyAction

abbrev Source := SpecialPeriods.Triangle.freeGroupCover.TotalSpace

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev LiftedOpen (U : Opens Regular) :=
  PrincipalCoverLocalSystem.LiftedOpen regularCoverProjection U

def liftedBase {U : Opens Regular} (e : LiftedOpen U) : Base :=
  TopCat.Sheaf.OpenRestriction.inclusion regularOpen (regularCoverProjection e.1)

@[simp]
theorem liftedBase_eq
    {U : Opens Regular} (e : LiftedOpen U) :
    liftedBase e = (regularCoverProjection e.1).1 := by
  rfl

theorem liftedBase_continuous (U : Opens Regular) :
    Continuous (liftedBase (U := U)) :=
  (TopCat.Sheaf.OpenRestriction.inclusion regularOpen).hom.continuous.comp
    (regularCoverProjection_isQuotientCoveringMap.continuous.comp continuous_subtype_val)

abbrev localTarget
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base) : Opens Base :=
  compactTargetAtLift (sourceLift e₀.1) V

abbrev mem_localTarget
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) :
    liftedBase e₀ ∈ localTarget e₀ V :=
  mem_compactTargetAtLift (regularCoverProjection e₀.1) (sourceLift e₀.1)
    (sourceLift_baseQuotient e₀.1) V he₀V

abbrev localOpenBall
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) : Opens Base :=
  openBallBase (regularCoverProjection e₀.1) (localTarget e₀ V)
    (mem_localTarget e₀ V he₀V)

def localNeighborhood
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) : Set (LiftedOpen U) :=
  {e | e.1 ∈ liftTargetPatch e₀.1 ∧ liftedBase e ∈ localOpenBall e₀ V he₀V}

theorem localNeighborhood_isOpen
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) :
    IsOpen (localNeighborhood e₀ V he₀V) := by
  exact (liftTargetPatch e₀.1).isOpen.preimage continuous_subtype_val |>.inter
    ((localOpenBall e₀ V he₀V).isOpen.preimage (liftedBase_continuous U))

theorem mem_localNeighborhood
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) :
    e₀ ∈ localNeighborhood e₀ V he₀V := by
  exact ⟨mem_liftTargetPatch e₀.1,
    center_mem_openBallBase (regularCoverProjection e₀.1) (localTarget e₀ V)
      (mem_localTarget e₀ V he₀V)⟩

def ballWitness
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (he : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    W4W1.CenterRegularOpenBallZero.OpenBall
      (regularCoverProjection e₀.1) (localTarget e₀ V)
      (mem_localTarget e₀ V he₀V) :=
  Classical.choose he

theorem ballWitness_base
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (he : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    openBallToBase (regularCoverProjection e₀.1) (localTarget e₀ V)
        (mem_localTarget e₀ V he₀V) (ballWitness e₀ V he₀V e he) =
      liftedBase e :=
  Classical.choose_spec he

def ballPoint
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (he : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    CompactBallAtLift
      (regularCoverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V :=
  openBallToCompactBall (regularCoverProjection e₀.1) (localTarget e₀ V)
    (mem_localTarget e₀ V he₀V) (ballWitness e₀ V he₀V e he)

theorem ballPoint_base
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (he : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    compactBallToBaseAtLift
        (regularCoverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e he) =
      liftedBase e := by
  exact (openBallToBase_eq_compactBallToBase
    (regularCoverProjection e₀.1) (localTarget e₀ V)
    (mem_localTarget e₀ V he₀V) (ballWitness e₀ V he₀V e he)).symm.trans
      (ballWitness_base e₀ V he₀V e he)

theorem ballPoint_regular
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (he : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    compactBallToRegularAtLift
        (regularCoverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e he) =
      regularCoverProjection e.1 := by
  apply Subtype.ext
  exact ballPoint_base e₀ V he₀V e he

theorem ballPoint_localLift
    {U : Opens Regular} (e₀ : LiftedOpen U) (V : Opens Base)
    (he₀V : liftedBase e₀ ∈ V) (e : LiftedOpen U)
    (hePatch : e.1 ∈ liftTargetPatch e₀.1)
    (heBall : liftedBase e ∈ localOpenBall e₀ V he₀V) :
    compactBallLocalLift
        (regularCoverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e heBall) =
      sourceLift e.1 := by
  change DiagonalQuotient.baseLocalInverse covering (sourceLift e₀.1)
      (quotientPoint (compactBallToRegularAtLift
        (regularCoverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e heBall))) = sourceLift e.1
  have hregular := ballPoint_regular e₀ V he₀V e heBall
  rw [congrArg quotientPoint hregular, ← sourceLift_baseQuotient e.1]
  change DiagonalQuotient.baseLocalInverse covering (sourceLift e₀.1)
      (DiagonalQuotient.baseQuotient SpecialPeriods.TriangleGroup
        SpecialPeriods.TriangleRegularPoint (sourceLift e.1)) = sourceLift e.1
  simpa [DiagonalQuotient.baseLocalInverse] using
    (DiagonalQuotient.baseLocalInverse covering (sourceLift e₀.1)).right_inv hePatch

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Germwise coherent coordinates of every section of the restricted actual `R¹` are locally
constant on the actual free principal cover. -/
theorem section_isLocallyConstant
    (U : Opens Regular)
    (s : restrictedR1.obj.obj (op U)) :
    IsLocallyConstant fun e : LiftedOpen U ↦
      stalkMap e.1
        (restrictedR1.presheaf.germ U (regularCoverProjection e.1) e.2 s) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro e₀
  let ambientU := (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj U
  let sAmbient : (R1 0).obj.obj (op ambientU) := s
  let sSheaf := (r1SheafificationIso 0).hom.hom.app (op ambientU) sAmbient
  have he₀Ambient : liftedBase e₀ ∈ ambientU := by
    exact TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage
      regularOpen U (regularCoverProjection e₀.1) e₀.2
  obtain ⟨V, hVU, t, he₀V, hrep⟩ :=
    TopCat.SheafificationLocal.exists_local_representative
      (resolutionPresheaf 0) ambientU sSheaf (liftedBase e₀) he₀Ambient
  let rho := pushedResolutionCohomologyPresheafIsoPositive
    (W4W1.CenterPageEntrance.centerProjection 0) (integralResolution 0) 0
  let a := rho.hom.app (op V) t
  let aK := TopCat.ConstantSheafCohomology.pullback
    (compactProductPreimageMapAtLift
      (regularCoverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V)
    (compactProductPreimageMapAtLift_isClosedMap
      (regularCoverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V)
    (compactProductPreimageMapAtLift_finite_fibres
      (regularCoverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V) A 1
    (intrinsicOpenClass (ZeroPreimageOpen V) A 1 a)
  have hvalue (e : LiftedOpen U)
      (hePatch : e.1 ∈ liftTargetPatch e₀.1)
      (heBall : liftedBase e ∈ localOpenBall e₀ V he₀V) :
      stalkMap e.1
          (restrictedR1.presheaf.germ U (regularCoverProjection e.1) e.2 s) =
        coherentFibreExtEvaluation
          (regularCoverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e heBall) aK := by
    have heTarget : liftedBase e ∈ localTarget e₀ V :=
      openBallBase_le_U (regularCoverProjection e₀.1) (localTarget e₀ V)
        (mem_localTarget e₀ V he₀V) heBall
    have heV : liftedBase e ∈ V := heTarget.1
    have hopen := TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ
      regularOpen (R1 0) U (regularCoverProjection e.1) e.2 sAmbient
    have hopen' :
        (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (R1 0)
          (regularCoverProjection e.1)).inv
            (restrictedR1.presheaf.germ U (regularCoverProjection e.1) e.2 s) =
          (R1 0).presheaf.germ ambientU (liftedBase e) (hVU heV) sAmbient := by
      simpa only [ambientU, sAmbient, liftedBase] using hopen
    have hlocal :=
      derivedNeighborhoodGerm_eq_germ_of_localRepresentative
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CenterPageEntrance.integralCoefficients 0)
        (integralResolution 0) 1 rho hVU sAmbient t hrep
        (liftedBase e) heV
    change canonicalNeighborhoodGermPositive
        (W4W1.CenterPageEntrance.centerProjection 0) (liftedBase e) A
        (integralResolution 0) 0 V heV a =
      (R1 0).presheaf.germ ambientU (liftedBase e) (hVU heV) sAmbient at hlocal
    have hcanonMap := canonicalStalkToFibre_neighborhoodGermPositive
      (W4W1.CenterPageEntrance.centerProjection 0) (liftedBase e) A
      (integralResolution 0) 0 V heV
    have hcanon := ConcreteCategory.congr_hom hcanonMap a
    rw [ConcreteCategory.comp_apply] at hcanon
    have hfibre :=
      (congrArg (fun x ↦ canonicalStalkToFibrePositive
        (W4W1.CenterPageEntrance.centerProjection 0) (liftedBase e) A
        (integralResolution 0) 0 x) hlocal).symm.trans hcanon
    have heV' : (regularCoverProjection e.1).1 ∈ V := by
      simpa only [liftedBase_eq] using heV
    have hproduct :=
      W4W1.CoreAH1LocalSystem.ProductH1NeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
        (regularCoverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e heBall) a
        (regularCoverProjection e.1) (sourceLift e.1) heV'
        (sourceLift_baseQuotient e.1)
        (ballPoint_regular e₀ V he₀V e heBall).symm
        (ballPoint_localLift e₀ V he₀V e hePatch heBall).symm
    change W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
        (regularCoverProjection e.1) (sourceLift e.1)
        (sourceLift_baseQuotient e.1)
        ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (R1 0)
          (regularCoverProjection e.1)).inv
          (restrictedR1.presheaf.germ U (regularCoverProjection e.1) e.2 s)) = _
    calc
      _ = W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
          (regularCoverProjection e.1) (sourceLift e.1)
          (sourceLift_baseQuotient e.1)
          ((R1 0).presheaf.germ ambientU (liftedBase e) (hVU heV) sAmbient) :=
        congrArg _ hopen'
      _ = _ := by
        have hpost := congrArg (fun c ↦
          W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice
              (regularCoverProjection e.1) (sourceLift e.1)
              (sourceLift_baseQuotient e.1)
            ((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
              (regularCoverProjection e.1)).hom c)) hfibre
        change _ =
          W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.fibreNativeH1ToDualLattice
              (regularCoverProjection e.1) (sourceLift e.1)
              (sourceLift_baseQuotient e.1)
            ((W4W1.CoreAH1LocalSystem.PointwiseComparison.fibreExtH1Comparison
              (regularCoverProjection e.1)).hom
              (cohomologyEvaluation
                (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
                  (regularCoverProjection e.1).1)
                (fibreInclusion_isClosedMap
                  (W4W1.CenterPageEntrance.centerProjection 0)
                  (regularCoverProjection e.1).1)
                (fibreInclusion_finite_fibres
                  (W4W1.CenterPageEntrance.centerProjection 0)
                  (regularCoverProjection e.1).1)
                (TopCat.ConstantSheaf.pushforwardHom A
                  (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
                    (regularCoverProjection e.1).1))
                (ZeroPreimageOpen V)
                (fibreInclusion_mem_zeroPreimage
                  (regularCoverProjection e.1) V heV') 1 a)) at hpost
        unfold W4W1.CoreAH1LocalSystem.CoherentPointwiseComparison.r1StalkToDualLattice
        exact hpost.trans (by
          simpa only [aK]
            using hproduct)
  refine ⟨localNeighborhood e₀ V he₀V,
    localNeighborhood_isOpen e₀ V he₀V,
    mem_localNeighborhood e₀ V he₀V, ?_⟩
  intro e he
  have he₀ := mem_localNeighborhood e₀ V he₀V
  calc
    _ = coherentFibreExtEvaluation
          (regularCoverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e he.2) aK :=
      hvalue e he.1 he.2
    _ = coherentFibreExtEvaluation
          (regularCoverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e₀ he₀.2) aK := by
      exact ConcreteCategory.congr_hom
        (coherentFibreExtEvaluation_eq
          (regularCoverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e he.2)
          (ballPoint e₀ V he₀V e₀ he₀.2)) aK
    _ = _ := (hvalue e₀ he₀.1 he₀.2).symm

end W4W1.CoreAH1LocalSystem.LocalConstancy
