/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterCuspResidual
import W4W1.CenterPeriodicLoop

open Set Function Topology

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterEllipticResidual


open W4W1.CenterResidualCharacter
open W4W1.CenterPeriodicLoop

abbrev RegularData :=
  PeriodFamily.regularData SpecialPeriods.specialPeriodMap
    SpecialPeriods.specialPeriodMap_generator₁
    SpecialPeriods.specialPeriodMap_generator₂

def ellipticCapBasepoint (j : Elliptic.Kind) :
    ThreefoldOverlapMappingTorus.Elliptic.SpecialBoundary j :=
  PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j
    (0, (0 : RealTorus₄))

def ellipticCapLoop (j : Elliptic.Kind) :
    Path (ellipticCapBasepoint j) (ellipticCapBasepoint j) :=
  PeriodTorusHigherHomology.CirclePaths.positiveLoop.map
    ((PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j).comp
      (PeriodTorusHigherHomology.crossInsertRight (0 : RealTorus₄))).continuous

@[simp] theorem ellipticCapLoop_apply (j : Elliptic.Kind) (t : unitInterval) :
    ellipticCapLoop j t =
      MappingTorus.mk (Elliptic.flatTorusAffine j j.twist)
        ((t : ℝ) * j.order, 0) := by
  rw [ellipticCapLoop]
  change PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j
      (((t : ℝ) : MappingTorus.Circle), 0) = _
  exact
    PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover_real_apply
      j (t : ℝ) 0

theorem nativeProductCover_crossInsert_zero (j : Elliptic.Kind) :
    (PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j).comp
        (PeriodTorusHigherHomology.crossInsertRight (0 : RealTorus₄)) =
      ((PeriodFamily.Boundary.EllipticCapProduct.boundaryCircleFirstHomeomorph j).symm :
          C(_, _)).comp
        (PeriodTorusHigherHomology.crossInsertRight
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j 0)) := by
  apply ContinuousMap.ext
  intro c
  change
    PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j (c, 0) =
      (PeriodFamily.Boundary.EllipticCapProduct.boundaryCircleFirstHomeomorph j).symm
        (c, PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j 0)
  have hzero :
      PeriodFamily.Boundary.EllipticCapKernelWang.twistCircleCharacter j
          (0 : RealTorus₄) = 0 := by
    change
      (Elliptic.HigherHomology.splitFlatTorusHomeomorph j
        (standardLattice.mkQ (0 : RealPlane₄))).1 = 0
    rw [Elliptic.HigherHomology.splitFlatTorusHomeomorph_mkQ]
    rw [Elliptic.HigherHomology.splitRealCoordinates_apply]
    simp
  have h :=
    PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover_shear_apply
      j c (0 : RealTorus₄)
  change
    PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j
        (c - PeriodFamily.Boundary.EllipticCapKernelWang.twistCircleCharacter j 0, 0) =
      (PeriodFamily.Boundary.EllipticCapProduct.boundaryCircleFirstHomeomorph j).symm
        (c, PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j 0) at h
  rw [hzero, sub_zero] at h
  exact h

set_option maxHeartbeats 800000 in
theorem ellipticCapGenerator_val_eq_loop (j : Elliptic.Kind) :
    (ellipticCapGenerator j).val =
      SingularChains.loopHomologyClass (ellipticCapLoop j) := by
  rw [ellipticCapGenerator, ellipticCapKernelEquivZ]
  change
    PeriodFamily.Boundary.EllipticCapProduct.boundaryPositiveCircleCross j 0
        ((PeriodTorusHigherHomology.connectedHomologyZeroEquiv
          (ThreefoldOverlapMappingTorus.Elliptic.BoundaryCentralSurface j)).symm 1) = _
  have hpoint :
      (PeriodTorusHigherHomology.connectedHomologyZeroEquiv
          (ThreefoldOverlapMappingTorus.Elliptic.BoundaryCentralSurface j)).symm 1 =
        PeriodTorusHigherHomology.pointClass
          (PeriodFamily.Boundary.EllipticCapKernelWang.surfaceCover j 0) := by
    apply (PeriodTorusHigherHomology.connectedHomologyZeroEquiv
      (ThreefoldOverlapMappingTorus.Elliptic.BoundaryCentralSurface j)).injective
    rw [LinearEquiv.apply_symm_apply,
      PeriodTorusHigherHomology.connectedHomologyZeroEquiv_pointClass]
  rw [hpoint,
    PeriodFamily.Boundary.EllipticCapProduct.boundaryPositiveCircleCross_apply]
  rw [PeriodTorusHigherHomology.positiveCircleCross,
    PeriodTorusHigherHomology.crossProductHomology_pointClass_right,
    ← LinearMap.comp_apply,
    ← PeriodTorusHigherHomology.singularHomologyMap_comp,
    ← nativeProductCover_crossInsert_zero]
  rw [PeriodTorusHigherHomology.singularHomologyMap_comp,
    LinearMap.comp_apply,
    SingularChains.inducedHomology_loopHomologyClass]
  rw [SingularChains.inducedHomology_loopHomologyClass]
  rfl

def nativePositiveBaseSection (j : Elliptic.Kind) :
    C(ℝ, SpecialPeriods.Threefold.SpecialRegularFamily) :=
  (⟨RegularData.zeroSection, RegularData.zeroSection_continuous⟩ :
      C(SpecialPeriods.TriangleRegularQuotient,
        SpecialPeriods.Threefold.SpecialRegularFamily)).comp
    ((⟨SpecialPeriods.triangleRegularProject,
        SpecialPeriods.triangleRegularProject_covering.continuous⟩ :
        C(SpecialPeriods.TriangleRegularPoint,
          SpecialPeriods.TriangleRegularQuotient)).comp
      (PeriodFamily.Boundary.nativePositiveBase j))

@[simp] theorem nativePositiveBaseSection_apply (j : Elliptic.Kind) (t : ℝ) :
    nativePositiveBaseSection j t =
      RegularData.zeroSection
        (SpecialPeriods.triangleRegularProject
          (PeriodFamily.Boundary.nativePositiveBase j t)) := rfl

theorem nativePositiveBaseSection_periodic (j : Elliptic.Kind) :
    Function.Periodic (nativePositiveBaseSection j) 1 := by
  intro t
  rw [nativePositiveBaseSection_apply, nativePositiveBaseSection_apply]
  change
    RegularData.zeroSection
        (SpecialPeriods.triangleRegularProject
          (PeriodFamily.Boundary.nativePositiveBase j (t + 1))) =
      RegularData.zeroSection
        (SpecialPeriods.triangleRegularProject
          (PeriodFamily.Boundary.nativePositiveBase j t))
  have hshift :
      PeriodFamily.Boundary.nativePositiveBase j (t + 1) =
        (SpecialPeriods.Triangle.ellipticGenerator j ^ (-(1 : ℤ))) •
          PeriodFamily.Boundary.nativePositiveBase j t := by
    simpa [PeriodFamily.Boundary.nativeShiftedBase] using
      (PeriodFamily.Boundary.nativeShiftedBase_translate j 0 1 t)
  rw [hshift, SpecialPeriods.triangleRegularProject_covering.map_smul]

def nativePositiveBaseUnitLoop (j : Elliptic.Kind) :
    Path (nativePositiveBaseSection j 0) (nativePositiveBaseSection j 0) :=
  periodicScaledLoop (nativePositiveBaseSection j)
    (nativePositiveBaseSection_periodic j) 1

def nativePositiveBaseSectionSquareMap (j : Elliptic.Kind) :
    C(unitInterval × unitInterval,
      SpecialPeriods.Threefold.SpecialRegularFamily) :=
  (⟨RegularData.zeroSection, RegularData.zeroSection_continuous⟩ :
      C(SpecialPeriods.TriangleRegularQuotient,
        SpecialPeriods.Threefold.SpecialRegularFamily)).comp
    ((⟨SpecialPeriods.triangleRegularProject,
        SpecialPeriods.triangleRegularProject_covering.continuous⟩ :
        C(SpecialPeriods.TriangleRegularPoint,
          SpecialPeriods.TriangleRegularQuotient)).comp
      ((PeriodFamily.Boundary.nativePositiveSquareLift j).comp
        ⟨fun p : unitInterval × unitInterval => (p.1, (p.2 : ℝ)),
          continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩))

@[simp] theorem nativePositiveBaseSectionSquareMap_apply
    (j : Elliptic.Kind) (p : unitInterval × unitInterval) :
    nativePositiveBaseSectionSquareMap j p =
      RegularData.zeroSection
        (SpecialPeriods.triangleRegularProject
          (PeriodFamily.Boundary.nativePositiveSquareLift j (p.1, (p.2 : ℝ)))) := rfl

def nativePositiveBaseSectionSquare (j : Elliptic.Kind) :
    SpecialPeriods.EllipticAttachingMeridians.LoopSquare
      (nativePositiveBaseUnitLoop j)
      (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath
        (SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j)) where
  map := nativePositiveBaseSectionSquareMap j
  initial := by
    intro t
    rw [nativePositiveBaseSectionSquareMap_apply]
    rw [nativePositiveBaseUnitLoop, periodicScaledLoop_apply,
      nativePositiveBaseSection_apply]
    rw [PeriodFamily.Boundary.nativePositiveSquareLift_zero]
    norm_num
  final := by
    intro t
    rw [nativePositiveBaseSectionSquareMap_apply]
    unfold SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath
    change
      RegularData.zeroSection
          (SpecialPeriods.triangleRegularProject
            (PeriodFamily.Boundary.nativePositiveSquareLift j (1, (t : ℝ)))) =
        RegularData.zeroSection
          (PeriodFamily.Meridians.compatibleRegularMeridian
            (SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j) t)
    rw [PeriodFamily.Boundary.nativePositiveSquareLift_final,
      SpecialPeriods.triangleRegularProject_covering.map_smul]
    change
      RegularData.zeroSection
          (SpecialPeriods.triangleRegularProject
            (PeriodFamily.Boundary.canonicalPositiveLift
              (SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j) (t : ℝ))) = _
    rw [PeriodFamily.Boundary.canonicalPositiveLift_projection,
      PeriodFamily.BoundaryLoopSquares.loopPeriodic_unit]
  closed := by
    intro s
    rw [nativePositiveBaseSectionSquareMap_apply,
      nativePositiveBaseSectionSquareMap_apply]
    change
      RegularData.zeroSection
          (SpecialPeriods.triangleRegularProject
            (PeriodFamily.Boundary.nativePositiveSquareLift j (s, (0 : ℝ)))) =
        RegularData.zeroSection
          (SpecialPeriods.triangleRegularProject
            (PeriodFamily.Boundary.nativePositiveSquareLift j (s, (1 : ℝ))))
    rw [show (1 : ℝ) = 0 + (1 : ℤ) by norm_num,
      PeriodFamily.Boundary.nativePositiveSquareLift_translate,
      SpecialPeriods.triangleRegularProject_covering.map_smul]

theorem loopHomologyClass_loopSquare {X : Type} [TopologicalSpace X]
    {a b : X} {p : Path a a} {q : Path b b}
    (S : SpecialPeriods.EllipticAttachingMeridians.LoopSquare p q) :
    SingularChains.loopHomologyClass p =
      SingularChains.loopHomologyClass q := by
  rw [SingularChains.loopHomologyClass_homotopic S.homotopic_conjugate]
  simpa only [Path.symm_symm] using
    (W4W1.CenterCuspResidual.loopHomologyClass_conjugate
      S.tail.symm q)

theorem nativePositiveBaseUnitLoop_homology (j : Elliptic.Kind) :
    SingularChains.loopHomologyClass (nativePositiveBaseUnitLoop j) =
      SingularChains.loopHomologyClass
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath
          (SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j)) := by
  exact loopHomologyClass_loopSquare (nativePositiveBaseSectionSquare j)

abbrev ellipticRegularLift (j : Elliptic.Kind) :
    SpecialPeriods.TriangleRegularPoint :=
  PeriodFamily.Boundary.nativePositiveBase j 0

def ellipticRegularFibreLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  SpecialPeriods.Threefold.CuspAttaching.regularLatticeLoop
    (ellipticRegularLift j) j.twist

def ellipticLiftToMarkedLift (j : Elliptic.Kind) :
    Path (ellipticRegularLift j)
      PeriodFamily.Meridians.normalizedRegularMeridianBasepoint :=
  PathConnectedSpace.somePath _ _

def ellipticFibreToMarkedPath (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint :=
  RegularData.zeroSectionPath (ellipticLiftToMarkedLift j)

theorem ellipticRegularFibreLoop_class (j : Elliptic.Kind) :
    SingularChains.loopQuotient (ellipticRegularFibreLoop j) =
      RegularData.latticeFundamentalGroupHom (ellipticRegularLift j)
        (Multiplicative.ofAdd j.twist) := by
  exact
    (RegularData.latticeFundamentalGroupHom_periodLoop
      (ellipticRegularLift j) j.twist).symm

theorem ellipticRegularFibreLoop_rebased_class (j : Elliptic.Kind) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (ellipticFibreToMarkedPath j)
        (SingularChains.loopQuotient (ellipticRegularFibreLoop j)) =
      SpecialPeriods.Threefold.specialRegularFamilyMarkedLatticeHom
        (Multiplicative.ofAdd j.twist) := by
  rw [ellipticRegularFibreLoop_class]
  exact RegularData.latticeFundamentalGroupHom_baseChange
    (ellipticLiftToMarkedLift j) (Multiplicative.ofAdd j.twist)

attribute [local instance] specialRegularFamilyPathConnectedSpace

theorem regularResidualH1_ellipticRegularFibreLoop (ell : ℤ)
    (j : Elliptic.Kind) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass (ellipticRegularFibreLoop j)) =
      W4W1.CenterMatrices.gammaChar j.twist • (residualC ell).toAdd := by
  rw [regularResidualH1,
    W4W1.CenterCuspResidual.h1CharacterOfPi1_loop_at
      SpecialPeriods.Threefold.specialRegularFamilyMarkedPoint
      (specialRegularResidualCharacter ell) (ellipticFibreToMarkedPath j)
      (ellipticRegularFibreLoop j)]
  change
    (specialRegularResidualCharacter ell
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (ellipticFibreToMarkedPath j)
        (SingularChains.loopQuotient (ellipticRegularFibreLoop j)))).toAdd = _
  rw [ellipticRegularFibreLoop_rebased_class,
    specialRegularResidualCharacter_lattice,
    residualLatticeHom_eq_residualC_zpow]
  rfl

theorem regularResidualH1_ellipticThreeFibreLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (ellipticRegularFibreLoop Elliptic.Kind.three)) =
      (residualC ell).toAdd := by
  rw [regularResidualH1_ellipticRegularFibreLoop]
  norm_num [W4W1.CenterMatrices.gammaChar, Elliptic.Kind.twist,
    ε]

theorem regularResidualH1_ellipticFourFibreLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (ellipticRegularFibreLoop Elliptic.Kind.four)) =
      -(residualC ell).toAdd := by
  rw [regularResidualH1_ellipticRegularFibreLoop]
  norm_num [W4W1.CenterMatrices.gammaChar, Elliptic.Kind.twist,
    ε']

theorem ellipticRegularBasepoint_eq_linearCapBasepoint (j : Elliptic.Kind) :
    RegularData.fundamentalGroupBasepoint (ellipticRegularLift j) =
      PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap j 0
        (ellipticCapBasepoint j) := by
  change
    RegularData.quotient (PeriodFamily.Boundary.nativePositiveBase j 0, 0) =
      PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap j 0
        (PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover j
          (((0 : ℝ) : MappingTorus.Circle), 0))
  rw [PeriodFamily.Boundary.EllipticCapKernelWang.nativeProductCover_real_apply,
    PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap_mk]
  simp [PeriodFamily.Boundary.nativeShiftedBase,
    PeriodFamily.Boundary.nativePositiveBase]

def linearEllipticCapLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  ((ellipticCapLoop j).map
      (PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap j 0).continuous).cast
    (ellipticRegularBasepoint_eq_linearCapBasepoint j)
    (ellipticRegularBasepoint_eq_linearCapBasepoint j)

@[simp] theorem linearEllipticCapLoop_apply (j : Elliptic.Kind)
    (t : unitInterval) :
    linearEllipticCapLoop j t =
      RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j ((j.order : ℝ) * (t : ℝ)),
          standardLattice.mkQ ((t : ℝ) • Elliptic.realCast j.twist)) := by
  simp only [linearEllipticCapLoop, Path.cast_coe, Path.map_coe,
    Function.comp_apply]
  rw [ellipticCapLoop_apply,
    PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap_mk]
  simp only [PeriodFamily.Boundary.nativeShiftedBase, ContinuousMap.comp_apply,
    add_zero, zero_add]
  have hj : (j.order : ℝ) ≠ 0 := by exact_mod_cast j.order_pos.ne'
  rw [mul_div_cancel_right₀ _ hj]
  congr 2
  all_goals simp
  all_goals ring

theorem nativePositiveBaseSection_zero_eq (j : Elliptic.Kind) :
    nativePositiveBaseSection j 0 =
      RegularData.fundamentalGroupBasepoint (ellipticRegularLift j) := by
  rw [nativePositiveBaseSection_apply]
  change
    RegularData.zeroSection
        (RegularData.baseQuotient (PeriodFamily.Boundary.nativePositiveBase j 0)) =
      RegularData.quotient (PeriodFamily.Boundary.nativePositiveBase j 0, 0)
  rw [RegularData.zeroSection_baseQuotient]
  rfl

def ellipticBaseScaledLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  (periodicScaledLoop (nativePositiveBaseSection j)
    (nativePositiveBaseSection_periodic j) j.order).cast
      (nativePositiveBaseSection_zero_eq j).symm
      (nativePositiveBaseSection_zero_eq j).symm

theorem ellipticBaseScaledLoop_homology (j : Elliptic.Kind) :
    SingularChains.loopHomologyClass (ellipticBaseScaledLoop j) =
      (j.order : ℤ) • SingularChains.loopHomologyClass
        (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath
          (SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j)) := by
  calc
    _ = SingularChains.loopHomologyClass
          (periodicScaledLoop (nativePositiveBaseSection j)
            (nativePositiveBaseSection_periodic j) j.order) :=
      W4W1.CenterCuspResidual.loopHomologyClass_cast _ _
    _ = (j.order : ℤ) • SingularChains.loopHomologyClass
          (nativePositiveBaseUnitLoop j) :=
      loopHomologyClass_periodicScaledLoop _ _ _
    _ = _ := congrArg ((j.order : ℤ) • ·)
      (nativePositiveBaseUnitLoop_homology j)

@[simp] theorem ellipticBaseScaledLoop_apply (j : Elliptic.Kind)
    (t : unitInterval) :
    ellipticBaseScaledLoop j t =
      RegularData.zeroSection
        (SpecialPeriods.triangleRegularProject
          (PeriodFamily.Boundary.nativePositiveBase j
            ((j.order : ℝ) * (t : ℝ)))) := by
  have hcast :
      ellipticBaseScaledLoop j t =
        periodicScaledLoop (nativePositiveBaseSection j)
          (nativePositiveBaseSection_periodic j) j.order t := rfl
  rw [hcast, periodicScaledLoop_apply, nativePositiveBaseSection_apply]

def ellipticCapSplitSquareMap (j : Elliptic.Kind) :
    C(unitInterval × unitInterval,
      SpecialPeriods.Threefold.SpecialRegularFamily) where
  toFun u :=
    RegularData.quotient
      (PeriodFamily.Boundary.nativePositiveBase j
          ((j.order : ℝ) * (u.1 : ℝ)),
        standardLattice.mkQ ((u.2 : ℝ) • Elliptic.realCast j.twist))
  continuous_toFun := by
    apply RegularData.quotient_continuous.comp
    apply Continuous.prodMk
    · exact (PeriodFamily.Boundary.nativePositiveBase j).continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    · apply standardLattice.continuous_mkQ.comp
      fun_prop

@[simp] theorem ellipticCapSplitSquareMap_apply (j : Elliptic.Kind)
    (u : unitInterval × unitInterval) :
    ellipticCapSplitSquareMap j u =
      RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j
            ((j.order : ℝ) * (u.1 : ℝ)),
          standardLattice.mkQ ((u.2 : ℝ) • Elliptic.realCast j.twist)) := rfl

theorem ellipticCapSplit_basepoint_zero_zero (j : Elliptic.Kind) :
    RegularData.fundamentalGroupBasepoint (ellipticRegularLift j) =
      ellipticCapSplitSquareMap j (0, 0) := by
  change
    RegularData.quotient (PeriodFamily.Boundary.nativePositiveBase j 0, 0) =
      RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j ((j.order : ℝ) * 0),
          standardLattice.mkQ ((0 : ℝ) • Elliptic.realCast j.twist))
  simp

theorem ellipticCapSplit_basepoint_zero_one (j : Elliptic.Kind) :
    RegularData.fundamentalGroupBasepoint (ellipticRegularLift j) =
      ellipticCapSplitSquareMap j (0, 1) := by
  change
    RegularData.quotient (PeriodFamily.Boundary.nativePositiveBase j 0, 0) =
      RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j ((j.order : ℝ) * 0),
          standardLattice.mkQ ((1 : ℝ) • Elliptic.realCast j.twist))
  have hperiod :
      standardLattice.mkQ (Elliptic.realCast j.twist) = (0 : RealTorus₄) :=
    PeriodFamily.FlatTorus.mkQ_periodVector j.twist
  simp [hperiod]

theorem ellipticCapSplit_basepoint_one_one (j : Elliptic.Kind) :
    RegularData.fundamentalGroupBasepoint (ellipticRegularLift j) =
      ellipticCapSplitSquareMap j (1, 1) := by
  calc
    _ = linearEllipticCapLoop j 1 := (linearEllipticCapLoop j).target.symm
    _ = _ := by rw [linearEllipticCapLoop_apply]; norm_num

def ellipticCapSplitDiagonalLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  (W4W1.CenterCuspResidual.squareDiagonalPath.map
      (ellipticCapSplitSquareMap j).continuous).cast
    (ellipticCapSplit_basepoint_zero_zero j)
    (ellipticCapSplit_basepoint_one_one j)

def ellipticCapSplitLeftLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  (((Path.refl (0 : unitInterval)).prod Path.id).map
      (ellipticCapSplitSquareMap j).continuous).cast
    (ellipticCapSplit_basepoint_zero_zero j)
    (ellipticCapSplit_basepoint_zero_one j)

def ellipticCapSplitTopLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  ((Path.id.prod (Path.refl (1 : unitInterval))).map
      (ellipticCapSplitSquareMap j).continuous).cast
    (ellipticCapSplit_basepoint_zero_one j)
    (ellipticCapSplit_basepoint_one_one j)

def ellipticCapSplitLeftTopLoop (j : Elliptic.Kind) :
    Path (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j))
      (RegularData.fundamentalGroupBasepoint (ellipticRegularLift j)) :=
  (W4W1.CenterCuspResidual.squareLeftTopPath.map
      (ellipticCapSplitSquareMap j).continuous).cast
    (ellipticCapSplit_basepoint_zero_zero j)
    (ellipticCapSplit_basepoint_one_one j)

theorem ellipticCapSplit_diagonal (j : Elliptic.Kind) :
    ellipticCapSplitDiagonalLoop j = linearEllipticCapLoop j := by
  apply Path.ext
  funext t
  change ellipticCapSplitSquareMap j (t, t) = linearEllipticCapLoop j t
  rw [ellipticCapSplitSquareMap_apply, linearEllipticCapLoop_apply]

theorem ellipticCapSplit_left (j : Elliptic.Kind) :
    ellipticCapSplitLeftLoop j = ellipticRegularFibreLoop j := by
  apply Path.ext
  funext t
  change
    RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j ((j.order : ℝ) * 0),
          standardLattice.mkQ ((t : ℝ) • Elliptic.realCast j.twist)) =
      SpecialPeriods.Threefold.CuspAttaching.regularLatticeLoop
        (ellipticRegularLift j) j.twist t
  unfold SpecialPeriods.Threefold.CuspAttaching.regularLatticeLoop
    SpecialPeriods.Threefold.CuspAttaching.regularFibreMap
  change
    RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j ((j.order : ℝ) * 0),
          standardLattice.mkQ ((t : ℝ) • Elliptic.realCast j.twist)) =
      RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j 0,
          PeriodFamily.FlatTorus.periodLoop j.twist t)
  rw [PeriodFamily.FlatTorus.periodLoop_apply]
  norm_num

theorem ellipticCapSplit_top (j : Elliptic.Kind) :
    ellipticCapSplitTopLoop j = ellipticBaseScaledLoop j := by
  apply Path.ext
  funext t
  change
    RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j
            ((j.order : ℝ) * (t : ℝ)),
          standardLattice.mkQ ((1 : ℝ) • Elliptic.realCast j.twist)) =
      ellipticBaseScaledLoop j t
  rw [ellipticBaseScaledLoop_apply]
  have hperiod :
      standardLattice.mkQ (Elliptic.realCast j.twist) = (0 : RealTorus₄) :=
    PeriodFamily.FlatTorus.mkQ_periodVector j.twist
  simp only [one_smul, hperiod]
  change
    RegularData.quotient
        (PeriodFamily.Boundary.nativePositiveBase j
          ((j.order : ℝ) * (t : ℝ)), 0) =
      RegularData.zeroSection
        (RegularData.baseQuotient
          (PeriodFamily.Boundary.nativePositiveBase j
            ((j.order : ℝ) * (t : ℝ))))
  rw [RegularData.zeroSection_baseQuotient]
  rfl

theorem ellipticCapSplit_leftTop (j : Elliptic.Kind) :
    ellipticCapSplitLeftTopLoop j =
      (ellipticRegularFibreLoop j).trans (ellipticBaseScaledLoop j) := by
  unfold ellipticCapSplitLeftTopLoop
    W4W1.CenterCuspResidual.squareLeftTopPath
  rw [Path.map_trans, Path.cast_trans]
  change
    (ellipticCapSplitLeftLoop j).trans (ellipticCapSplitTopLoop j) = _
  rw [ellipticCapSplit_left, ellipticCapSplit_top]

theorem linearEllipticCapLoop_homotopic_split (j : Elliptic.Kind) :
    (linearEllipticCapLoop j).Homotopic
      ((ellipticRegularFibreLoop j).trans (ellipticBaseScaledLoop j)) := by
  have huncast :
      (W4W1.CenterCuspResidual.squareDiagonalPath.map
          (ellipticCapSplitSquareMap j).continuous).Homotopic
        (W4W1.CenterCuspResidual.squareLeftTopPath.map
          (ellipticCapSplitSquareMap j).continuous) :=
    ⟨(FundamentalGroup.VanKampen.Cocone.squarePathHomotopy
      W4W1.CenterCuspResidual.squareDiagonalPath
      W4W1.CenterCuspResidual.squareLeftTopPath).map
        (ellipticCapSplitSquareMap j)⟩
  have hraw :
      (ellipticCapSplitDiagonalLoop j).Homotopic
        (ellipticCapSplitLeftTopLoop j) :=
    huncast.pathCast
      (ellipticCapSplit_basepoint_zero_zero j)
      (ellipticCapSplit_basepoint_one_one j)
  rw [ellipticCapSplit_diagonal, ellipticCapSplit_leftTop] at hraw
  exact hraw

theorem linearEllipticCapLoop_homology (j : Elliptic.Kind) :
    SingularChains.loopHomologyClass (linearEllipticCapLoop j) =
      SingularChains.loopHomologyClass (ellipticRegularFibreLoop j) +
        SingularChains.loopHomologyClass (ellipticBaseScaledLoop j) := by
  rw [SingularChains.loopHomologyClass_homotopic
      (linearEllipticCapLoop_homotopic_split j),
    SingularChains.loopHomologyClass_trans]

theorem regularResidualH1_markedMeridian (ell : ℤ) (b : Bool) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianPath b)) =
      if b then (residualY ell).toAdd else (residualX ell).toAdd := by
  rw [regularResidualH1, h1CharacterOfPi1_loop]
  change
    (specialRegularResidualCharacter ell
      (SpecialPeriods.Threefold.specialRegularFamilyMarkedMeridianClass b)).toAdd = _
  rw [specialRegularResidualCharacter_meridian]
  split <;> rfl

theorem regularResidualH1_ellipticBaseScaledLoop (ell : ℤ)
    (j : Elliptic.Kind) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass (ellipticBaseScaledLoop j)) =
      (j.order : ℤ) •
        (if SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex j
          then (residualY ell).toAdd else (residualX ell).toAdd) := by
  rw [ellipticBaseScaledLoop_homology, map_zsmul,
    regularResidualH1_markedMeridian]

theorem regularResidualH1_ellipticThreeBaseScaledLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (ellipticBaseScaledLoop Elliptic.Kind.three)) =
      3 • (residualX ell).toAdd := by
  rw [regularResidualH1_ellipticBaseScaledLoop]
  norm_num [Elliptic.Kind.order,
    SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex]
  module

theorem regularResidualH1_ellipticFourBaseScaledLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (ellipticBaseScaledLoop Elliptic.Kind.four)) =
      4 • (residualY ell).toAdd := by
  rw [regularResidualH1_ellipticBaseScaledLoop]
  norm_num [Elliptic.Kind.order,
    SpecialPeriods.Threefold.EllipticGeometry.attachingMeridianIndex]
  module

theorem regularResidualH1_linearEllipticThreeCapLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (linearEllipticCapLoop Elliptic.Kind.three)) =
      (residualC ell).toAdd + 3 • (residualX ell).toAdd := by
  rw [linearEllipticCapLoop_homology, map_add,
    regularResidualH1_ellipticThreeFibreLoop,
    regularResidualH1_ellipticThreeBaseScaledLoop]

theorem regularResidualH1_linearEllipticFourCapLoop (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (linearEllipticCapLoop Elliptic.Kind.four)) =
      -(residualC ell).toAdd + 4 • (residualY ell).toAdd := by
  rw [linearEllipticCapLoop_homology, map_add,
    regularResidualH1_ellipticFourFibreLoop,
    regularResidualH1_ellipticFourBaseScaledLoop]

theorem regularResidualH1_linearEllipticThreeCapLoop_eq_zero (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (linearEllipticCapLoop Elliptic.Kind.three)) =
      0 := by
  rw [regularResidualH1_linearEllipticThreeCapLoop]
  have h : 3 • (residualX ell).toAdd = -(residualC ell).toAdd := by
    change 3 • residualQuotient ell (1, 0) = -residualQuotient ell (0, 1)
    rw [← sub_eq_zero, sub_neg_eq_add, ← map_nsmul, ← map_add]
    simpa [S6.TwoExceptionalGluing.relationMap] using
      residualQuotient_relationMap ell (1, 0)
  rw [h]
  exact add_neg_cancel _

theorem regularResidualH1_linearEllipticFourCapLoop_eq_zero (ell : ℤ) :
    regularResidualH1 ell
        (SingularChains.loopHomologyClass
          (linearEllipticCapLoop Elliptic.Kind.four)) =
      0 := by
  rw [regularResidualH1_linearEllipticFourCapLoop]
  have h : 4 • (residualY ell).toAdd = (residualC ell).toAdd := by
    change 4 • residualQuotient ell (-1, ell) = residualQuotient ell (0, 1)
    rw [← sub_eq_zero, ← map_nsmul, ← map_sub]
    have hr := residualQuotient_relationMap ell (0, 1)
    have hn := congrArg Neg.neg hr
    rw [neg_zero, ← map_neg] at hn
    simpa [S6.TwoExceptionalGluing.relationMap] using hn
  rw [h]
  exact neg_add_cancel _

theorem boundaryResidualH1_ellipticCapGenerator_eq_linearLoop
    (ell : ℤ) (j : Elliptic.Kind) :
    boundaryResidualH1 ell (Option.some j) (ellipticCapGenerator j).val =
      regularResidualH1 ell
        (SingularChains.loopHomologyClass (linearEllipticCapLoop j)) := by
  rw [boundaryResidualH1, ellipticCapGenerator_val_eq_loop,
    PeriodFamily.Boundary.EllipticGaugeLinearization.boundaryRegularHomologyMap_linear j 0 1]
  change
    regularResidualH1 ell
        (SingularChains.inducedHomology
          (PeriodFamily.Boundary.EllipticGaugeLinearization.linearRegularBoundaryMap j 0)
          (SingularChains.loopHomologyClass (ellipticCapLoop j))) = _
  rw [SingularChains.inducedHomology_loopHomologyClass]
  exact congrArg (regularResidualH1 ell)
    (W4W1.CenterCuspResidual.loopHomologyClass_cast _ _).symm

theorem boundaryResidualH1_ellipticThreeCapGenerator_eq_zero (ell : ℤ) :
    boundaryResidualH1 ell (Option.some Elliptic.Kind.three)
        (ellipticCapGenerator Elliptic.Kind.three).val =
      0 := by
  rw [boundaryResidualH1_ellipticCapGenerator_eq_linearLoop,
    regularResidualH1_linearEllipticThreeCapLoop_eq_zero]

theorem boundaryResidualH1_ellipticFourCapGenerator_eq_zero (ell : ℤ) :
    boundaryResidualH1 ell (Option.some Elliptic.Kind.four)
        (ellipticCapGenerator Elliptic.Kind.four).val =
      0 := by
  rw [boundaryResidualH1_ellipticCapGenerator_eq_linearLoop,
    regularResidualH1_linearEllipticFourCapLoop_eq_zero]

theorem ellipticFillingH1_kernel_le_residual_kernel
    (ell : ℤ) (j : Elliptic.Kind) :
    (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap
        (Option.some j) 1).ker ≤
      (boundaryResidualH1 ell (Option.some j)).ker := by
  apply ellipticFillingH1_kernel_le_residual_kernel_of_generator ell j
  cases j
  · exact boundaryResidualH1_ellipticThreeCapGenerator_eq_zero ell
  · exact boundaryResidualH1_ellipticFourCapGenerator_eq_zero ell

end W4W1.CenterEllipticResidual
