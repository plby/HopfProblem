/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterRegularHigherNeighborhoodEvaluation
import W4W1.CoreAH1LocalSystem.LocalConstancy

/-!
# Local constancy of the coherent positive-degree stalk comparison

This CHARGED production owner reuses the committed H¹ topology and local product charts. The
sheafification, neighborhood-germ, compact-product, and pointwise comparison calculation is
carried out in arbitrary positive degree `q + 1`. It supplies the local-constancy field of the
conditional regular comparison, but not stalk-to-fibre base change or the final comparison.
-/

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Opposite


namespace W4W1.CenterRegularHigherLocalConstancy

open W4W1.CenterR1ResolutionModel
open W4W1.CenterRegularH1LocalSystem
open W4W1.CenterRegularLocalProductZero
open W4W1.CenterRegularOpenBallZero
open W4W1.CenterZeroCompactSandwichMaps
open W4W1.CoreAH1LocalSystem.CoverLocalPatch
open W4W1.CoreAH1LocalSystem.CompactProduct
open W4W1.CoreAH1LocalSystem.LocalConstancy
open W4W1.CenterRegularHigherComparison
open W4W1.CenterRegularHigherProductConstancy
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

abbrev Source := CoverSource

abbrev Coeff : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

abbrev LiftedOpen (U : Opens Regular) :=
  PrincipalCoverLocalSystem.LiftedOpen coverProjection U

/-- The actual pushed-resolution homology presheaf in degree `q + 1`. -/
abbrev resolutionPresheafPositive (q : ℕ) :
    TopCat.Presheaf AddCommGrpCat
      (TopCat.of SpecialPeriods.TriangleCompactifiedOrbitSpace) :=
  homologyPresheaf
    (pushedResolution (W4W1.CenterPageEntrance.centerProjection 0)
      (integralResolution 0)) (q + 1)

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Germwise coherent coordinates of every section of the restricted actual `R^(q+1)` are
locally constant on the actual free principal cover. -/
theorem section_isLocallyConstant
    (q : ℕ) (U : Opens Regular)
    (s : (restrictedRPositive q).obj.obj (op U)) :
    IsLocallyConstant fun e : LiftedOpen U ↦
      coverStalkMap q e.1
        ((restrictedRPositive q).presheaf.germ U (coverProjection e.1) e.2 s) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro e₀
  let ambientU := (TopCat.Sheaf.OpenRestriction.openImage regularOpen).obj U
  let sAmbient : (RPositive q).obj.obj (op ambientU) := s
  let sSheaf :=
    (higherDirectImageResolutionSheafificationIso
      (W4W1.CenterPageEntrance.centerProjection 0)
      (W4W1.CenterPageEntrance.integralCoefficients 0)
      (integralResolution 0) (q + 1)).hom.hom.app (op ambientU) sAmbient
  have he₀Ambient : W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e₀ ∈ ambientU := by
    exact TopCat.Sheaf.OpenRestriction.inclusion_mem_openImage
      regularOpen U (coverProjection e₀.1) e₀.2
  obtain ⟨V, hVU, t, he₀V, hrep⟩ :=
    TopCat.SheafificationLocal.exists_local_representative
      (resolutionPresheafPositive q) ambientU sSheaf
      (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e₀) he₀Ambient
  let rho := pushedResolutionCohomologyPresheafIsoPositive
    (W4W1.CenterPageEntrance.centerProjection 0) (integralResolution 0) q
  let a := rho.hom.app (op V) t
  let aK := TopCat.ConstantSheafCohomology.pullback
    (compactProductPreimageMapAtLift
      (coverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V)
    (compactProductPreimageMapAtLift_isClosedMap
      (coverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V)
    (compactProductPreimageMapAtLift_finite_fibres
      (coverProjection e₀.1) (sourceLift e₀.1)
      (sourceLift_baseQuotient e₀.1) V he₀V) Coeff (q + 1)
    (intrinsicOpenClass (ZeroPreimageOpen V) Coeff (q + 1) a)
  have hvalue (e : LiftedOpen U)
      (hePatch : e.1 ∈ liftTargetPatch e₀.1)
      (heBall : W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e ∈
        W4W1.CoreAH1LocalSystem.LocalConstancy.localOpenBall e₀ V he₀V) :
      coverStalkMap q e.1
          ((restrictedRPositive q).presheaf.germ U (coverProjection e.1) e.2 s) =
        coherentFibreExtEvaluation q
          (coverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e heBall) aK := by
    have heTarget : W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e ∈
        W4W1.CoreAH1LocalSystem.LocalConstancy.localTarget e₀ V :=
      openBallBase_le_U (coverProjection e₀.1)
        (W4W1.CoreAH1LocalSystem.LocalConstancy.localTarget e₀ V)
        (W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localTarget e₀ V he₀V) heBall
    have heV : W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e ∈ V := heTarget.1
    have hopen := TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ
      regularOpen (RPositive q) U (coverProjection e.1) e.2 sAmbient
    have hopen' :
        (TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (RPositive q)
          (coverProjection e.1)).inv
            ((restrictedRPositive q).presheaf.germ U (coverProjection e.1) e.2 s) =
          (RPositive q).presheaf.germ ambientU
            (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) (hVU heV) sAmbient := by
      simpa only [ambientU, sAmbient,
        W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase] using hopen
    have hlocal :=
      derivedNeighborhoodGerm_eq_germ_of_localRepresentative
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CenterPageEntrance.integralCoefficients 0)
        (integralResolution 0) (q + 1) rho hVU sAmbient t hrep
        (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) heV
    change canonicalNeighborhoodGermPositive
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) Coeff
        (integralResolution 0) q V heV a =
      (RPositive q).presheaf.germ ambientU
        (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) (hVU heV) sAmbient at hlocal
    have hcanonMap := canonicalStalkToFibre_neighborhoodGermPositive
      (W4W1.CenterPageEntrance.centerProjection 0)
      (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) Coeff
      (integralResolution 0) q V heV
    have hcanon := ConcreteCategory.congr_hom hcanonMap a
    rw [ConcreteCategory.comp_apply] at hcanon
    have hfibre :=
      (congrArg (fun x ↦ canonicalStalkToFibrePositive
        (W4W1.CenterPageEntrance.centerProjection 0)
        (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e) Coeff
        (integralResolution 0) q x) hlocal).symm.trans hcanon
    have heV' : (coverProjection e.1).1 ∈ V := by
      simpa only [W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase_eq] using heV
    have hproduct :=
      W4W1.CenterRegularHigherNeighborhoodEvaluation.canonicalEvaluation_eq_coherentFibreExtEvaluation_of_eq
        q (coverProjection e₀.1) (sourceLift e₀.1)
        (sourceLift_baseQuotient e₀.1) V he₀V
        (ballPoint e₀ V he₀V e heBall) a
        (coverProjection e.1) (sourceLift e.1) heV'
        (sourceLift_baseQuotient e.1)
        (ballPoint_regular e₀ V he₀V e heBall).symm
        (ballPoint_localLift e₀ V he₀V e hePatch heBall).symm
    change stalkToDual q (coverProjection e.1) (sourceLift e.1)
        (sourceLift_baseQuotient e.1)
        ((TopCat.Sheaf.OpenRestriction.stalkIso regularOpen (RPositive q)
          (coverProjection e.1)).inv
          ((restrictedRPositive q).presheaf.germ U (coverProjection e.1) e.2 s)) = _
    calc
      _ = stalkToDual q (coverProjection e.1) (sourceLift e.1)
          (sourceLift_baseQuotient e.1)
          ((RPositive q).presheaf.germ ambientU
            (W4W1.CoreAH1LocalSystem.LocalConstancy.liftedBase e)
            (hVU heV) sAmbient) := congrArg _ hopen'
      _ = _ := by
        have hpost := congrArg (fun c ↦
          fibreNativeToDual q (coverProjection e.1) (sourceLift e.1)
              (sourceLift_baseQuotient e.1)
            ((fibreExtToNative q (coverProjection e.1)).hom c)) hfibre
        change _ =
          fibreNativeToDual q (coverProjection e.1) (sourceLift e.1)
              (sourceLift_baseQuotient e.1)
            ((fibreExtToNative q (coverProjection e.1)).hom
              (cohomologyEvaluation
                (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
                  (coverProjection e.1).1)
                (fibreInclusion_isClosedMap
                  (W4W1.CenterPageEntrance.centerProjection 0) (coverProjection e.1).1)
                (fibreInclusion_finite_fibres
                  (W4W1.CenterPageEntrance.centerProjection 0) (coverProjection e.1).1)
                (TopCat.ConstantSheaf.pushforwardHom Coeff
                  (fibreInclusion (W4W1.CenterPageEntrance.centerProjection 0)
                    (coverProjection e.1).1))
                (ZeroPreimageOpen V)
                (fibreInclusion_mem_zeroPreimage (coverProjection e.1) V heV')
                (q + 1) a)) at hpost
        unfold stalkToDual
        exact hpost.trans (by simpa only [aK] using hproduct)
  refine ⟨W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood e₀ V he₀V,
    W4W1.CoreAH1LocalSystem.LocalConstancy.localNeighborhood_isOpen e₀ V he₀V,
    W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localNeighborhood e₀ V he₀V, ?_⟩
  intro e he
  have he₀ := W4W1.CoreAH1LocalSystem.LocalConstancy.mem_localNeighborhood e₀ V he₀V
  calc
    _ = coherentFibreExtEvaluation q
          (coverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e he.2) aK := hvalue e he.1 he.2
    _ = coherentFibreExtEvaluation q
          (coverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e₀ he₀.2) aK := by
      exact ConcreteCategory.congr_hom
        (coherentFibreExtEvaluation_eq q
          (coverProjection e₀.1) (sourceLift e₀.1)
          (sourceLift_baseQuotient e₀.1) V he₀V
          (ballPoint e₀ V he₀V e he.2)
          (ballPoint e₀ V he₀V e₀ he₀.2)) aK
    _ = _ := (hvalue e₀ he₀.1 he₀.2).symm

end W4W1.CenterRegularHigherLocalConstancy
