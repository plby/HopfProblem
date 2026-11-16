/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterCuspBase
import W4W1.CenterCuspGamma
import W4W1.CenterResidualCharacter

open Set Function Topology

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterCuspResidual


open W4W1.CenterResidualCharacter
open W4W1.CenterCuspBase
open W4W1.CenterCuspGamma

abbrev D := ThreefoldOverlapMappingTorus.Cusp.boundaryRegularData

abbrev regularMarkedBase : SpecialPeriods.TriangleRegularQuotient :=
  SpecialPeriods.triangleRegularProject
    PeriodFamily.Meridians.normalizedRegularMeridianBasepoint

theorem regularMarkedBase_eq_planeInverse :
    regularMarkedBase =
      SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm
        SpecialPeriods.Triangle.meridianBasepoint := by
  apply SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.injective
  rw [SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.apply_symm_apply]
  exact PeriodFamily.Meridians.normalizedRegularMeridianBasepoint_coordinate

def regularOuterTail :
    Path regularMarkedBase PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint :=
  ((SpecialPeriods.Triangle.outerMeridianTail 2 (by norm_num)).map
      SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm.continuous).cast
    regularMarkedBase_eq_planeInverse rfl

def regularOuterToMarked :
    Path PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint regularMarkedBase :=
  regularOuterTail.symm

def planeRegularSectionMap :
    C(SpecialPeriods.Triangle.TwicePuncturedPlane,
      SpecialPeriods.Threefold.SpecialRegularFamily) :=
  (⟨D.zeroSection, D.zeroSection_continuous⟩ :
      C(SpecialPeriods.TriangleRegularQuotient,
        SpecialPeriods.Threefold.SpecialRegularFamily)).comp
    (⟨SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm,
      SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm.continuous⟩ :
      C(SpecialPeriods.Triangle.TwicePuncturedPlane,
        SpecialPeriods.TriangleRegularQuotient))

theorem planeRegularSectionMap_basepoint :
    planeRegularSectionMap SpecialPeriods.Triangle.meridianBasepoint =
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint := by
  unfold planeRegularSectionMap
  change D.zeroSection
      (SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm
        SpecialPeriods.Triangle.meridianBasepoint) =
    D.zeroSection regularMarkedBase
  exact congrArg D.zeroSection regularMarkedBase_eq_planeInverse.symm

def planeRegularSectionHom :
    FundamentalGroup SpecialPeriods.Triangle.TwicePuncturedPlane
        SpecialPeriods.Triangle.meridianBasepoint →*
      FundamentalGroup SpecialPeriods.Threefold.SpecialRegularFamily
        SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  FundamentalGroup.mapOfEq planeRegularSectionMap planeRegularSectionMap_basepoint

theorem planeRegularSectionHom_meridian (b : Bool) :
    planeRegularSectionHom (SpecialPeriods.Triangle.meridianClass b) =
      SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b := by
  rw [planeRegularSectionHom, FundamentalGroup.mapOfEq_apply]
  unfold SpecialPeriods.Triangle.meridianClass
    SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  simp only [planeRegularSectionMap]
  unfold SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath
  change D.zeroSection
      (SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.symm
        ((if b then SpecialPeriods.Triangle.positiveMeridianOne
          else SpecialPeriods.Triangle.positiveMeridianZero) t)) =
    D.zeroSection (PeriodFamily.Meridians.compatibleRegularMeridian b t)
  congr 1
  apply SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.injective
  rw [SpecialPeriods.Triangle.triangleRegularPlaneHomeomorph.apply_symm_apply,
    PeriodFamily.Meridians.compatibleRegularMeridian_coordinate,
    PeriodFamily.Meridians.compatiblePlanarMeridian_eq]
  rw [if_neg (not_lt_of_ge PeriodFamily.Boundary.normalizationOrientation_nonpos)]

theorem planeRegularSectionHom_positiveOuter :
    planeRegularSectionHom
        (SingularChains.loopQuotient
          (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num))) =
      SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass Bool.false *
        SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass Bool.true := by
  change planeRegularSectionHom
      (Path.Homotopic.Quotient.mk
        (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num))) = _
  rw [SpecialPeriods.Triangle.positiveOuterMeridian_class_eq]
  rw [map_mul, planeRegularSectionHom_meridian, planeRegularSectionHom_meridian]

theorem specialRegularResidualCharacter_planePositiveOuter (ell : ℤ) :
    specialRegularResidualCharacter ell
        (planeRegularSectionHom
          (SingularChains.loopQuotient
            (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num)))) =
      residualC ell ^ ell := by
  rw [planeRegularSectionHom_positiveOuter, map_mul,
    specialRegularResidualCharacter_meridian,
    specialRegularResidualCharacter_meridian]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [
    residualX_mul_residualY]

def planeClockwiseOuterFamilyLoop :
    Path SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  (((SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num)).symm.map
      planeRegularSectionMap.continuous).cast
    planeRegularSectionMap_basepoint.symm planeRegularSectionMap_basepoint.symm)

theorem planeClockwiseOuterFamilyLoop_class :
    SingularChains.loopQuotient planeClockwiseOuterFamilyLoop =
      (planeRegularSectionHom
        (SingularChains.loopQuotient
          (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num))))⁻¹ := by
  rw [← map_inv]
  unfold planeClockwiseOuterFamilyLoop planeRegularSectionHom
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

attribute [local instance] specialRegularFamilyPathConnectedSpace

theorem regularResidualH1_planeClockwiseOuter (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass planeClockwiseOuterFamilyLoop) =
      -(ell • (residualC ell).toAdd) := by
  rw [regularResidualH1, h1CharacterOfPi1_loop,
    planeClockwiseOuterFamilyLoop_class, map_inv,
    specialRegularResidualCharacter_planePositiveOuter]
  change (-(ell • (residualC ell).toAdd)) = _
  rfl

def zeroSectionOuterClockwiseLoop :
    Path
      (D.zeroSection PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint)
      (D.zeroSection PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint) :=
  PeriodFamily.Boundary.Cusp.outerClockwiseRegularMeridian.map
    D.zeroSection_continuous

theorem planeSection_outerClockwise_path :
    PeriodFamily.Boundary.Cusp.outerClockwiseCircle.map
        planeRegularSectionMap.continuous =
      zeroSectionOuterClockwiseLoop := by
  rfl

theorem loopHomologyClass_cast {X : Type} [TopologicalSpace X]
    {x x' : X} (p : Path x x) (h : x' = x) :
    SingularChains.loopHomologyClass (p.cast h h) =
      SingularChains.loopHomologyClass p := by
  apply SingularChains.homologyToChainClass_injective X
  rw [SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.pathClass_cast]

theorem plane_positiveOuter_symm_homology_eq_outerClockwise :
    SingularChains.loopHomologyClass
        (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num)).symm =
      SingularChains.loopHomologyClass
        PeriodFamily.Boundary.Cusp.outerClockwiseCircle := by
  apply SingularChains.homologyToChainClass_injective _
  rw [SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.pathClass_symm]
  unfold SpecialPeriods.Triangle.positiveOuterMeridian
  rw [SingularChains.pathClass_trans, SingularChains.pathClass_trans,
    SingularChains.pathClass_symm]
  rw [PeriodFamily.Boundary.Cusp.outerClockwiseCircle,
    SingularChains.pathClass_symm]
  abel

theorem planeClockwiseOuter_homology_eq_zeroSection :
    SingularChains.loopHomologyClass planeClockwiseOuterFamilyLoop =
      SingularChains.loopHomologyClass zeroSectionOuterClockwiseLoop := by
  calc
    _ = SingularChains.loopHomologyClass
          ((SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num)).symm.map
            planeRegularSectionMap.continuous) :=
      loopHomologyClass_cast _ _
    _ = SingularChains.inducedHomology planeRegularSectionMap
          (SingularChains.loopHomologyClass
            (SpecialPeriods.Triangle.positiveOuterMeridian 2 (by norm_num)).symm) := by
      rw [SingularChains.inducedHomology_loopHomologyClass]
    _ = SingularChains.inducedHomology planeRegularSectionMap
          (SingularChains.loopHomologyClass
            PeriodFamily.Boundary.Cusp.outerClockwiseCircle) :=
      congrArg (SingularChains.inducedHomology planeRegularSectionMap)
        plane_positiveOuter_symm_homology_eq_outerClockwise
    _ = SingularChains.loopHomologyClass
          (PeriodFamily.Boundary.Cusp.outerClockwiseCircle.map
            planeRegularSectionMap.continuous) := by
      rw [SingularChains.inducedHomology_loopHomologyClass]
    _ = _ := congrArg SingularChains.loopHomologyClass
      planeSection_outerClockwise_path

theorem regularResidualH1_zeroSectionOuterClockwise (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass zeroSectionOuterClockwiseLoop) =
      -(ell • (residualC ell).toAdd) := by
  calc
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass planeClockwiseOuterFamilyLoop) :=
      congrArg (regularResidualH1 ell)
        planeClockwiseOuter_homology_eq_zeroSection.symm
    _ = _ := regularResidualH1_planeClockwiseOuter ell

theorem normalizedBoundaryMap_baseLoop_apply (t : unitInterval) :
    PeriodFamily.Boundary.Cusp.normalizedBoundaryMap (baseLoop t) =
      D.zeroSection (PeriodFamily.Boundary.Cusp.outerClockwiseRegularMeridian t) := by
  let _ := SpecialPeriods.triangleTorusAction
  let _ := D.totalAction
  rw [baseLoop_apply]
  change
    PeriodFamily.Boundary.Cusp.normalizedBoundaryMap
        (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy ((t : ℝ), 0)) = _
  rw [PeriodFamily.Boundary.Cusp.normalizedBoundaryMap_mk,
    PeriodFamily.Boundary.Cusp.nativeLiftedSquare_final]
  rw [← PeriodFamily.Boundary.Cusp.outerClockwiseRegularCurve_unit]
  rw [← PeriodFamily.Boundary.Cusp.outerClockwiseLift_projection]
  change
    D.quotient
        (PeriodFamily.Boundary.Cusp.tailFrame •
          PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ), 0) =
      D.zeroSection
        (D.baseQuotient (PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ)))
  rw [D.zeroSection_baseQuotient]
  change
    D.quotient
        (PeriodFamily.Boundary.Cusp.tailFrame •
          PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ), 0) =
      D.quotient (PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ), 0)
  calc
    _ = D.quotient
        (PeriodFamily.Boundary.Cusp.tailFrame •
          (PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ), 0)) := by
      congr 1
      exact Prod.ext rfl
        (SpecialPeriods.triangleTorusAction_zero
          PeriodFamily.Boundary.Cusp.tailFrame).symm
    _ = _ := D.quotient_smul PeriodFamily.Boundary.Cusp.tailFrame
      (PeriodFamily.Boundary.Cusp.outerClockwiseLift (t : ℝ), 0)

theorem centerReverse_cuspCapGenerator_val :
    W4W1.CenterResidualCharacter.cuspCapGenerator.val =
      W4W1.CenterCuspBase.cuspCapGenerator := by
  rfl

theorem normalizedBoundaryMap_baseLoop_endpoint :
    PeriodFamily.Boundary.Cusp.normalizedBoundaryMap basepoint =
      D.zeroSection PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint := by
  calc
    _ = PeriodFamily.Boundary.Cusp.normalizedBoundaryMap (baseLoop 0) :=
      congrArg PeriodFamily.Boundary.Cusp.normalizedBoundaryMap baseLoop.source.symm
    _ = D.zeroSection
        (PeriodFamily.Boundary.Cusp.outerClockwiseRegularMeridian 0) :=
      normalizedBoundaryMap_baseLoop_apply 0
    _ = _ := congrArg D.zeroSection
      PeriodFamily.Boundary.Cusp.outerClockwiseRegularMeridian.source

def normalizedBoundaryBaseLoop :
    Path
      (D.zeroSection PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint)
      (D.zeroSection PeriodFamily.Boundary.Cusp.outerClockwiseRegularBasepoint) :=
  ((baseLoop.map PeriodFamily.Boundary.Cusp.normalizedBoundaryMap.continuous).cast
    normalizedBoundaryMap_baseLoop_endpoint.symm
    normalizedBoundaryMap_baseLoop_endpoint.symm)

theorem normalizedBoundaryBaseLoop_eq_zeroSectionOuterClockwise :
    normalizedBoundaryBaseLoop = zeroSectionOuterClockwiseLoop := by
  apply Path.ext
  funext t
  exact normalizedBoundaryMap_baseLoop_apply t

theorem boundaryResidualH1_cuspCapGenerator_unsheared (ell : ℤ) :
    boundaryResidualH1 ell Option.none
        W4W1.CenterResidualCharacter.cuspCapGenerator.val =
      -(ell • (residualC ell).toAdd) := by
  calc
    _ = boundaryResidualH1 ell Option.none
        (SingularChains.loopHomologyClass baseLoop) :=
      congrArg (boundaryResidualH1 ell Option.none)
        ((baseLoop_class_eq_cuspCapGenerator.trans
          centerReverse_cuspCapGenerator_val.symm).symm)
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.loopHomologyClass baseLoop)) := rfl
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (baseLoop.map PeriodFamily.Boundary.Cusp.normalizedBoundaryMap.continuous)) := by
      apply congrArg (regularResidualH1 ell)
      exact
        (LinearMap.congr_fun
          (PeriodFamily.Boundary.Cusp.boundaryRegularHomologyMap_normalized 1)
          (SingularChains.loopHomologyClass baseLoop)).trans
        (SingularChains.inducedHomology_loopHomologyClass
          PeriodFamily.Boundary.Cusp.normalizedBoundaryMap basepoint baseLoop)
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass normalizedBoundaryBaseLoop) :=
      congrArg (regularResidualH1 ell)
        (loopHomologyClass_cast _ _).symm
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass zeroSectionOuterClockwiseLoop) :=
      congrArg (regularResidualH1 ell)
        (congrArg SingularChains.loopHomologyClass
          normalizedBoundaryBaseLoop_eq_zeroSectionOuterClockwise)
    _ = _ := regularResidualH1_zeroSectionOuterClockwise ell

theorem loopHomologyClass_conjugate {X : Type} [TopologicalSpace X]
    {x b : X} (tau : Path x b) (p : Path x x) :
    SingularChains.loopHomologyClass (tau.symm.trans (p.trans tau)) =
      SingularChains.loopHomologyClass p := by
  apply SingularChains.homologyToChainClass_injective X
  simp only [SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.pathClass_trans, SingularChains.pathClass_symm]
  abel

theorem h1CharacterOfPi1_loop_at {X A : Type} [TopologicalSpace X]
    [AddCommGroup A] [PathConnectedSpace X] (b : X)
    (chi : FundamentalGroup X b →* Multiplicative A)
    {x : X} (tau : Path x b) (p : Path x x) :
    h1CharacterOfPi1 b chi (SingularChains.loopHomologyClass p) =
      ((chi.comp
          (FundamentalGroup.fundamentalGroupMulEquivOfPath tau).toMonoidHom)
        (SingularChains.loopQuotient p)).toAdd := by
  rw [← loopHomologyClass_conjugate tau p,
    h1CharacterOfPi1_loop]
  rfl

def gammaWindingRealPath (ell : ℤ) :
    Path (0 : RealPlane₄)
      (PeriodFamily.FlatTorus.periodVector
        (ell • W4W1.CenterMatrices.eGamma)) where
  toFun t := ell • W4W1.CuspGammaFraming.gammaData.windingLift (t : ℝ)
  continuous_toFun := by
    rw [show (fun t : unitInterval =>
        ell • W4W1.CuspGammaFraming.gammaData.windingLift (t : ℝ)) =
      fun t : unitInterval => ell • ![(t : ℝ), 0, 0,
        (t : ℝ) * ((t : ℝ) - 1) / 2] by
      funext t
      rw [W4W1.CuspGammaFraming.gammaData_windingLift]]
    fun_prop
  source' := by
    rw [W4W1.CuspGammaFraming.gammaData_windingLift]
    ext i
    fin_cases i <;> simp
  target' := by
    rw [W4W1.CuspGammaFraming.gammaData_windingLift]
    ext i
    fin_cases i <;>
      simp [PeriodFamily.FlatTorus.periodVector,
        Elliptic.realCast, W4W1.CenterMatrices.eGamma]

def gammaWindingTorusLoop (ell : ℤ) : Path (0 : RealTorus₄) 0 :=
  ((gammaWindingRealPath ell).map standardLattice.continuous_mkQ).cast
    (map_zero standardLattice.mkQ).symm
    (PeriodFamily.FlatTorus.mkQ_periodVector
      (ell • W4W1.CenterMatrices.eGamma)).symm

theorem gammaWindingTorusLoop_monodromy (ell : ℤ) :
    PeriodFamily.FlatTorus.quotientCovering.isCoveringMap.monodromy
        (SingularChains.loopQuotient (gammaWindingTorusLoop ell))
        PeriodFamily.FlatTorus.zeroLift =
      ⟨PeriodFamily.FlatTorus.periodVector
          (ell • W4W1.CenterMatrices.eGamma),
        PeriodFamily.FlatTorus.mkQ_periodVector
          (ell • W4W1.CenterMatrices.eGamma)⟩ := by
  apply
    PeriodFamily.FlatTorus.quotientCovering.isCoveringMap.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk (gammaWindingRealPath ell))
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem gammaWindingTorusLoop_class (ell : ℤ) :
    SingularChains.loopQuotient (gammaWindingTorusLoop ell) =
      SingularChains.loopQuotient
        (PeriodFamily.FlatTorus.periodLoop
          (ell • W4W1.CenterMatrices.eGamma)) := by
  apply PeriodFamily.FlatTorus.fundamentalGroupEquiv.injective
  apply Multiplicative.toAdd.injective
  apply PeriodFamily.FlatTorus.periodVector_injective
  rw [PeriodFamily.FlatTorus.fundamentalGroupEquiv_monodromy,
    gammaWindingTorusLoop_monodromy,
    PeriodFamily.FlatTorus.fundamentalGroupEquiv_periodLoop]
  rfl

def cuspGammaFibreLoop (ell : ℤ) : Path basepoint basepoint :=
  (gammaWindingTorusLoop ell).map
    (MappingTorus.HomologyCover.fibreInclusion
      ThreefoldOverlapMappingTorus.Cusp.monodromy).continuous

def cuspRegularLift : SpecialPeriods.TriangleRegularPoint :=
  PeriodFamily.Boundary.Cusp.nativeLiftedSquare (1, 0)

def regularFibreInclusionAtCuspLift : C(RealTorus₄,
    SpecialPeriods.Threefold.SpecialRegularFamily) :=
  ⟨fun x => D.quotient (cuspRegularLift, x),
    D.quotient_continuous.comp (continuous_const.prodMk continuous_id)⟩

def normalizedGammaFibreLoop (ell : ℤ) :
    Path (D.fundamentalGroupBasepoint cuspRegularLift)
      (D.fundamentalGroupBasepoint cuspRegularLift) :=
  (gammaWindingTorusLoop ell).map regularFibreInclusionAtCuspLift.continuous

theorem normalizedBoundaryMap_cuspGammaFibreLoop_apply (ell : ℤ)
    (t : unitInterval) :
    PeriodFamily.Boundary.Cusp.normalizedBoundaryMap (cuspGammaFibreLoop ell t) =
      normalizedGammaFibreLoop ell t := by
  change PeriodFamily.Boundary.Cusp.normalizedBoundaryMap
      (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy
        (0, gammaWindingTorusLoop ell t)) = _
  rw [PeriodFamily.Boundary.Cusp.normalizedBoundaryMap_mk]
  rfl

def cuspLiftToMarkedLift :
    Path cuspRegularLift
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint :=
  PathConnectedSpace.somePath _ _

def cuspFibreToMarkedPath :
    Path (D.fundamentalGroupBasepoint cuspRegularLift)
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  D.zeroSectionPath cuspLiftToMarkedLift

theorem normalizedGammaFibreLoop_class (ell : ℤ) :
    SingularChains.loopQuotient (normalizedGammaFibreLoop ell) =
      D.latticeFundamentalGroupHom cuspRegularLift
        (Multiplicative.ofAdd (ell • W4W1.CenterMatrices.eGamma)) := by
  change D.flatFibreFundamentalGroupHom cuspRegularLift
      (SingularChains.loopQuotient (gammaWindingTorusLoop ell)) = _
  rw [gammaWindingTorusLoop_class]
  exact
    (D.latticeFundamentalGroupHom_periodLoop cuspRegularLift
      (ell • W4W1.CenterMatrices.eGamma)).symm

theorem normalizedGammaFibreLoop_rebased_class (ell : ℤ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath cuspFibreToMarkedPath
        (SingularChains.loopQuotient (normalizedGammaFibreLoop ell)) =
      SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom
        (Multiplicative.ofAdd (ell • W4W1.CenterMatrices.eGamma)) := by
  rw [normalizedGammaFibreLoop_class]
  exact D.latticeFundamentalGroupHom_baseChange cuspLiftToMarkedLift
    (Multiplicative.ofAdd (ell • W4W1.CenterMatrices.eGamma))

theorem regularResidualH1_normalizedGammaFibreLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass (normalizedGammaFibreLoop ell)) =
      ell • (residualC ell).toAdd := by
  rw [regularResidualH1,
    h1CharacterOfPi1_loop_at
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      (specialRegularResidualCharacter ell) cuspFibreToMarkedPath
      (normalizedGammaFibreLoop ell)]
  change
    (specialRegularResidualCharacter ell
      (FundamentalGroup.fundamentalGroupMulEquivOfPath cuspFibreToMarkedPath
        (SingularChains.loopQuotient (normalizedGammaFibreLoop ell)))).toAdd = _
  rw [normalizedGammaFibreLoop_rebased_class,
    specialRegularResidualCharacter_lattice,
    residualLatticeHom_eq_residualC_zpow]
  rw [map_zsmul, W4W1.CenterMatrices.gammaChar_eGamma]
  simp

theorem gammaShear_basepoint (ell : ℤ) :
    W4W1.CuspGammaFraming.gammaShear ell basepoint = basepoint := by
  unfold basepoint
  change W4W1.CuspGammaFraming.gammaShear ell
      (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (0, 0)) =
    MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (0, 0)
  rw [W4W1.CuspGammaFraming.gammaShear_mk,
    W4W1.CuspGammaFraming.gammaData_windingLift]
  rw [zero_add]
  have hz : (![(0 : ℝ), 0, 0, 0 * (0 - 1) / 2] : RealPlane₄) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hz, map_zero, smul_zero]

def shearedBaseLoop (ell : ℤ) : Path basepoint basepoint :=
  (baseLoop.map (W4W1.CuspGammaFraming.gammaShear ell).continuous).cast
    (gammaShear_basepoint ell).symm (gammaShear_basepoint ell).symm

def cuspShearSquare (ell : ℤ) :
    C((unitInterval) × (unitInterval), Boundary) where
  toFun u :=
    MappingTorus.mk monodromy
      ((u.1 : ℝ), standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift (u.2 : ℝ)))
  continuous_toFun := by
    apply (MappingTorus.mk_continuous monodromy).comp
    apply Continuous.prodMk
    · exact continuous_subtype_val.comp continuous_fst
    · apply standardLattice.continuous_mkQ.comp
      rw [show (fun u : unitInterval × unitInterval =>
          ell • W4W1.CuspGammaFraming.gammaData.windingLift (u.2 : ℝ)) =
        fun u : unitInterval × unitInterval =>
          ell • ![(u.2 : ℝ), 0, 0,
            (u.2 : ℝ) * ((u.2 : ℝ) - 1) / 2] by
        funext u
        rw [W4W1.CuspGammaFraming.gammaData_windingLift]]
      fun_prop

def squareDiagonalPath :
    Path ((0 : unitInterval), (0 : unitInterval)) (1, 1) where
  toFun t := (t, t)
  continuous_toFun := continuous_id.prodMk continuous_id
  source' := rfl
  target' := rfl

def squareLeftTopPath :
    Path ((0 : unitInterval), (0 : unitInterval)) (1, 1) :=
  ((Path.refl (0 : unitInterval)).prod Path.id).trans
    (Path.id.prod (Path.refl (1 : unitInterval)))

theorem basepoint_eq_cuspShearSquare_zero_zero (ell : ℤ) :
    basepoint = cuspShearSquare ell (0, 0) := by
  symm
  change MappingTorus.mk monodromy
      (0, standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift 0)) = basepoint
  rw [W4W1.CuspGammaFraming.gammaData_windingLift]
  have hz : (![(0 : ℝ), 0, 0, 0 * (0 - 1) / 2] : RealPlane₄) = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hz, smul_zero, map_zero]
  rfl

theorem basepoint_eq_cuspShearSquare_zero_one (ell : ℤ) :
    basepoint = cuspShearSquare ell (0, 1) := by
  symm
  change MappingTorus.mk monodromy
      (0, standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift 1)) = basepoint
  rw [W4W1.CuspGammaFraming.gammaData_windingLift]
  have hw :
      ell • ![(1 : ℝ), 0, 0, 1 * (1 - 1) / 2] =
        PeriodFamily.FlatTorus.periodVector
          (ell • W4W1.CenterMatrices.eGamma) := by
    ext i
    fin_cases i <;>
      simp [PeriodFamily.FlatTorus.periodVector,
        Elliptic.realCast, W4W1.CenterMatrices.eGamma]
  rw [hw, PeriodFamily.FlatTorus.mkQ_periodVector]
  rfl

theorem basepoint_eq_cuspShearSquare_one_one (ell : ℤ) :
    basepoint = cuspShearSquare ell (1, 1) := by
  unfold basepoint cuspShearSquare
  change MappingTorus.mk monodromy (0, 0) =
    MappingTorus.mk monodromy
      (1, standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift 1))
  rw [W4W1.CuspGammaFraming.gammaData_windingLift]
  have hw :
      ell • ![(1 : ℝ), 0, 0, 1 * (1 - 1) / 2] =
        PeriodFamily.FlatTorus.periodVector
          (ell • W4W1.CenterMatrices.eGamma) := by
    ext i
    fin_cases i <;>
      simp [PeriodFamily.FlatTorus.periodVector,
        Elliptic.realCast, W4W1.CenterMatrices.eGamma]
  rw [hw, PeriodFamily.FlatTorus.mkQ_periodVector]
  have hmono : monodromy (0 : RealTorus₄) = 0 := by
    change SpecialPeriods.CuspFamily.cuspTorusHomeomorph 1
        (standardLattice.mkQ (0 : RealPlane₄)) = standardLattice.mkQ 0
    rw [SpecialPeriods.CuspFamily.cuspTorusHomeomorph_mkQ]
    simp [SpecialPeriods.CuspFamily.cuspRealEquiv_apply]
  simpa [hmono] using (MappingTorus.mk_add_one monodromy 0 0).symm

def squareDiagonalBoundaryLoop (ell : ℤ) : Path basepoint basepoint :=
  (squareDiagonalPath.map (cuspShearSquare ell).continuous).cast
    (basepoint_eq_cuspShearSquare_zero_zero ell)
    (basepoint_eq_cuspShearSquare_one_one ell)

def squareLeftBoundaryLoop (ell : ℤ) : Path basepoint basepoint :=
  (((Path.refl (0 : unitInterval)).prod Path.id).map
    (cuspShearSquare ell).continuous).cast
      (basepoint_eq_cuspShearSquare_zero_zero ell)
      (basepoint_eq_cuspShearSquare_zero_one ell)

def squareTopBoundaryLoop (ell : ℤ) : Path basepoint basepoint :=
  ((Path.id.prod (Path.refl (1 : unitInterval))).map
    (cuspShearSquare ell).continuous).cast
      (basepoint_eq_cuspShearSquare_zero_one ell)
      (basepoint_eq_cuspShearSquare_one_one ell)

def squareLeftTopBoundaryLoop (ell : ℤ) : Path basepoint basepoint :=
  (squareLeftTopPath.map (cuspShearSquare ell).continuous).cast
    (basepoint_eq_cuspShearSquare_zero_zero ell)
    (basepoint_eq_cuspShearSquare_one_one ell)

theorem cuspShearSquare_diagonal (ell : ℤ) :
    squareDiagonalBoundaryLoop ell =
      shearedBaseLoop ell := by
  apply Path.ext
  funext t
  change cuspShearSquare ell (t, t) =
    W4W1.CuspGammaFraming.gammaShear ell
      (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy
        ((t : ℝ), 0))
  rw [W4W1.CuspGammaFraming.gammaShear_mk]
  unfold cuspShearSquare
  change MappingTorus.mk monodromy
      ((t : ℝ), standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift (t : ℝ))) =
    MappingTorus.mk monodromy
      ((t : ℝ), 0 + ell • standardLattice.mkQ
        (W4W1.CuspGammaFraming.gammaData.windingLift (t : ℝ)))
  rw [zero_add, map_zsmul]

theorem cuspShearSquare_left (ell : ℤ) :
    squareLeftBoundaryLoop ell =
      cuspGammaFibreLoop ell := by
  apply Path.ext
  funext t
  change cuspShearSquare ell (0, t) = cuspGammaFibreLoop ell t
  rfl

theorem cuspShearSquare_top (ell : ℤ) :
    squareTopBoundaryLoop ell =
      baseLoop := by
  apply Path.ext
  funext t
  change cuspShearSquare ell (t, 1) = baseLoop t
  rw [baseLoop_apply]
  unfold cuspShearSquare
  change MappingTorus.mk monodromy
      ((t : ℝ), standardLattice.mkQ
        (ell • W4W1.CuspGammaFraming.gammaData.windingLift (1 : ℝ))) =
    MappingTorus.mk monodromy ((t : ℝ), 0)
  rw [W4W1.CuspGammaFraming.gammaData_windingLift]
  have hw :
      ell • ![(1 : ℝ), 0, 0, 1 * (1 - 1) / 2] =
        PeriodFamily.FlatTorus.periodVector
          (ell • W4W1.CenterMatrices.eGamma) := by
    ext i
    fin_cases i <;>
      simp [PeriodFamily.FlatTorus.periodVector,
        Elliptic.realCast, W4W1.CenterMatrices.eGamma]
  rw [hw, PeriodFamily.FlatTorus.mkQ_periodVector]

theorem cuspShearSquare_leftTop (ell : ℤ) :
    squareLeftTopBoundaryLoop ell =
      (cuspGammaFibreLoop ell).trans baseLoop := by
  unfold squareLeftTopBoundaryLoop squareLeftTopPath
  rw [Path.map_trans, Path.cast_trans]
  change (squareLeftBoundaryLoop ell).trans (squareTopBoundaryLoop ell) = _
  rw [cuspShearSquare_left, cuspShearSquare_top]

theorem shearedBaseLoop_homotopic_fibre_trans_base (ell : ℤ) :
    (shearedBaseLoop ell).Homotopic
      ((cuspGammaFibreLoop ell).trans baseLoop) := by
  have huncast :
      (squareDiagonalPath.map (cuspShearSquare ell).continuous).Homotopic
        (squareLeftTopPath.map (cuspShearSquare ell).continuous) :=
    ⟨(FundamentalGroup.VanKampen.Cocone.squarePathHomotopy
      squareDiagonalPath squareLeftTopPath).map (cuspShearSquare ell)⟩
  have hraw :
      (squareDiagonalBoundaryLoop ell).Homotopic
        (squareLeftTopBoundaryLoop ell) :=
    huncast.pathCast
      (basepoint_eq_cuspShearSquare_zero_zero ell)
      (basepoint_eq_cuspShearSquare_one_one ell)
  rw [cuspShearSquare_diagonal, cuspShearSquare_leftTop] at hraw
  exact hraw

theorem shearedBaseLoop_homology (ell : ℤ) :
    SingularChains.loopHomologyClass (shearedBaseLoop ell) =
      SingularChains.loopHomologyClass (cuspGammaFibreLoop ell) +
        SingularChains.loopHomologyClass baseLoop := by
  rw [SingularChains.loopHomologyClass_homotopic
      (shearedBaseLoop_homotopic_fibre_trans_base ell),
    SingularChains.loopHomologyClass_trans]

theorem normalizedBoundaryMap_cuspGammaFibreLoop_endpoint (ell : ℤ) :
    PeriodFamily.Boundary.Cusp.normalizedBoundaryMap basepoint =
      D.fundamentalGroupBasepoint cuspRegularLift := by
  calc
    _ = PeriodFamily.Boundary.Cusp.normalizedBoundaryMap
        (cuspGammaFibreLoop ell 0) :=
      congrArg PeriodFamily.Boundary.Cusp.normalizedBoundaryMap
        (cuspGammaFibreLoop ell).source.symm
    _ = normalizedGammaFibreLoop ell 0 :=
      normalizedBoundaryMap_cuspGammaFibreLoop_apply ell 0
    _ = _ := (normalizedGammaFibreLoop ell).source

def normalizedBoundaryGammaFibreLoop (ell : ℤ) :
    Path (D.fundamentalGroupBasepoint cuspRegularLift)
      (D.fundamentalGroupBasepoint cuspRegularLift) :=
  ((cuspGammaFibreLoop ell).map
      PeriodFamily.Boundary.Cusp.normalizedBoundaryMap.continuous).cast
    (normalizedBoundaryMap_cuspGammaFibreLoop_endpoint ell).symm
    (normalizedBoundaryMap_cuspGammaFibreLoop_endpoint ell).symm

theorem normalizedBoundaryGammaFibreLoop_eq (ell : ℤ) :
    normalizedBoundaryGammaFibreLoop ell = normalizedGammaFibreLoop ell := by
  apply Path.ext
  funext t
  exact normalizedBoundaryMap_cuspGammaFibreLoop_apply ell t

theorem boundaryResidualH1_cuspGammaFibreLoop (ell : ℤ) :
    boundaryResidualH1 ell Option.none
        (SingularChains.loopHomologyClass (cuspGammaFibreLoop ell)) =
      ell • (residualC ell).toAdd := by
  calc
    _ = regularResidualH1 ell
        (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap Option.none 1
          (SingularChains.loopHomologyClass (cuspGammaFibreLoop ell))) := rfl
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass
          ((cuspGammaFibreLoop ell).map
            PeriodFamily.Boundary.Cusp.normalizedBoundaryMap.continuous)) := by
      apply congrArg (regularResidualH1 ell)
      exact
        (LinearMap.congr_fun
          (PeriodFamily.Boundary.Cusp.boundaryRegularHomologyMap_normalized 1)
          (SingularChains.loopHomologyClass (cuspGammaFibreLoop ell))).trans
        (SingularChains.inducedHomology_loopHomologyClass
          PeriodFamily.Boundary.Cusp.normalizedBoundaryMap basepoint
          (cuspGammaFibreLoop ell))
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (normalizedBoundaryGammaFibreLoop ell)) :=
      congrArg (regularResidualH1 ell) (loopHomologyClass_cast _ _).symm
    _ = regularResidualH1 ell
        (SingularChains.loopHomologyClass (normalizedGammaFibreLoop ell)) :=
      congrArg (regularResidualH1 ell)
        (congrArg SingularChains.loopHomologyClass
          (normalizedBoundaryGammaFibreLoop_eq ell))
    _ = _ := regularResidualH1_normalizedGammaFibreLoop ell

theorem chargedCuspBoundaryResidualH1_cuspCapGenerator (ell : ℤ) :
    chargedCuspBoundaryResidualH1 ell
        W4W1.CenterResidualCharacter.cuspCapGenerator.val = 0 := by
  calc
    _ = chargedCuspBoundaryResidualH1 ell
        (SingularChains.loopHomologyClass baseLoop) :=
      congrArg (chargedCuspBoundaryResidualH1 ell)
        ((baseLoop_class_eq_cuspCapGenerator.trans
          centerReverse_cuspCapGenerator_val.symm).symm)
    _ = boundaryResidualH1 ell Option.none
        (SingularChains.inducedHomology
          (gammaShearMap ell)
          (SingularChains.loopHomologyClass baseLoop)) := rfl
    _ = boundaryResidualH1 ell Option.none
        (SingularChains.loopHomologyClass
          (baseLoop.map (gammaShearMap ell).continuous)) := by
      apply congrArg (boundaryResidualH1 ell Option.none)
      exact SingularChains.inducedHomology_loopHomologyClass
        (gammaShearMap ell) basepoint baseLoop
    _ = boundaryResidualH1 ell Option.none
        (SingularChains.loopHomologyClass (shearedBaseLoop ell)) :=
      congrArg (boundaryResidualH1 ell Option.none)
        (loopHomologyClass_cast _ _).symm
    _ = boundaryResidualH1 ell Option.none
        (SingularChains.loopHomologyClass (cuspGammaFibreLoop ell) +
          SingularChains.loopHomologyClass baseLoop) :=
      congrArg (boundaryResidualH1 ell Option.none)
        (shearedBaseLoop_homology ell)
    _ = boundaryResidualH1 ell Option.none
          (SingularChains.loopHomologyClass (cuspGammaFibreLoop ell)) +
        boundaryResidualH1 ell Option.none
          (SingularChains.loopHomologyClass baseLoop) := by
      rw [map_add]
    _ = (ell • (residualC ell).toAdd) +
        (-(ell • (residualC ell).toAdd)) := by
      rw [boundaryResidualH1_cuspGammaFibreLoop,
        ← boundaryResidualH1_cuspCapGenerator_unsheared]
      congr 1
      exact congrArg (boundaryResidualH1 ell Option.none)
        (baseLoop_class_eq_cuspCapGenerator.trans
          centerReverse_cuspCapGenerator_val.symm)
    _ = 0 := add_neg_cancel _

theorem cuspFillingH1_kernel_le_chargedResidual_kernel (ell : ℤ) :
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1).ker ≤
      (chargedCuspBoundaryResidualH1 ell).ker :=
  cuspFillingH1_kernel_le_chargedResidual_kernel_of_generator ell
    (chargedCuspBoundaryResidualH1_cuspCapGenerator ell)

end W4W1.CenterCuspResidual
