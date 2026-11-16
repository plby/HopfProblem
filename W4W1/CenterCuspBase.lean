/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.UnitVanKampenConsumer
import Hopf.Proof.LCP.IntegralHomology

open Set Function Topology

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterCuspBase



abbrev monodromy := ThreefoldOverlapMappingTorus.monodromy Option.none

abbrev Boundary := ThreefoldOverlapMappingTorus.Boundary Option.none

def basepoint : Boundary :=
  MappingTorus.mk monodromy (0, 0)

def baseLoop : Path basepoint basepoint where
  toFun t := MappingTorus.mk monodromy ((t : ℝ), 0)
  continuous_toFun :=
    (MappingTorus.mk_continuous monodromy).comp
      (continuous_subtype_val.prodMk continuous_const)
  source' := rfl
  target' := by
    change MappingTorus.mk monodromy (1, 0) =
      MappingTorus.mk monodromy (0, 0)
    rw [show (1 : ℝ) = 0 + 1 by norm_num,
      MappingTorus.mk_add_one]
    congr 2
    change SpecialPeriods.CuspFamily.cuspTorusHomeomorph 1
      (standardLattice.mkQ (0 : RealPlane₄)) = standardLattice.mkQ 0
    rw [SpecialPeriods.CuspFamily.cuspTorusHomeomorph_mkQ]
    simp [SpecialPeriods.CuspFamily.cuspRealEquiv_apply]

@[simp] theorem baseLoop_apply (t : unitInterval) :
    baseLoop t =
      MappingTorus.mk monodromy ((t : ℝ), 0) :=
  rfl

def exponentialDisc (t : ℝ) :
    CuspQuotient.disc ThreefoldOverlapMappingTorus.Cusp.specialData.radius :=
  ⟨CuspUniformization.exponential
      (ThreefoldOverlapMappingTorus.Cusp.logPoint
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius_pos t
        ThreefoldOverlapMappingTorus.Cusp.specialHeight),
    (ThreefoldOverlapMappingTorus.Cusp.logPoint
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius
      ThreefoldOverlapMappingTorus.Cusp.specialData.radius_pos t
      ThreefoldOverlapMappingTorus.Cusp.specialHeight).property⟩

theorem exponentialDisc_continuous : Continuous exponentialDisc :=
  (CuspUniformization.exponential_holomorphic.continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).subtype_mk _

def baseDiscPoint := exponentialDisc 0

def baseDiscLoop : Path baseDiscPoint baseDiscPoint where
  toFun t := exponentialDisc (t : ℝ)
  continuous_toFun := exponentialDisc_continuous.comp continuous_subtype_val
  source' := rfl
  target' := by
    apply Subtype.ext
    change CuspUniformization.exponential
        (((1 : ℝ) : ℂ) + _ * Complex.I) =
      CuspUniformization.exponential (((0 : ℝ) : ℂ) + _ * Complex.I)
    rw [show (((1 : ℝ) : ℂ) + _ * Complex.I) =
        (((0 : ℝ) : ℂ) + _ * Complex.I) + (1 : ℤ) by push_cast; ring,
      CuspUniformization.exponential_add_int]

theorem boundaryToFilling_baseLoop_apply (t : unitInterval) :
    ThreefoldOverlapMappingTorus.boundaryToFilling Option.none (baseLoop t) =
      CuspQuotient.zeroSection
        ThreefoldOverlapMappingTorus.Cusp.specialData.correction
        ThreefoldOverlapMappingTorus.Cusp.specialData.radius (baseDiscLoop t) := by
  rw [ThreefoldOverlapMappingTorus.boundaryToFilling_cusp]
  change
    ((ThreefoldOverlapMappingTorus.Cusp.boundaryInclusion
          ThreefoldOverlapMappingTorus.Cusp.specialData
          ThreefoldOverlapMappingTorus.Cusp.specialHeight)
        (MappingTorus.mk monodromy ((t : ℝ), 0))).val = _
  rw [show
      (ThreefoldOverlapMappingTorus.Cusp.boundaryInclusion
          ThreefoldOverlapMappingTorus.Cusp.specialData
          ThreefoldOverlapMappingTorus.Cusp.specialHeight)
        (MappingTorus.mk monodromy ((t : ℝ), 0)) =
      ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder
        ThreefoldOverlapMappingTorus.Cusp.specialData
        ThreefoldOverlapMappingTorus.Cusp.specialHeight ((t : ℝ), 0) by rfl]
  rw [show (0 : RealTorus₄) = standardLattice.mkQ (0 : RealPlane₄) by simp]
  rw [ThreefoldOverlapMappingTorus.Cusp.boundaryCylinder_realCoordinates]
  simp only [map_zero]
  exact CuspUniformization.puncturedCuspCover_eq_zeroSection_of_zero _ _ _ rfl _ rfl

def fillingBaseLoopContraction :
    (baseLoop.map
      (ThreefoldOverlapMappingTorus.boundaryToFilling Option.none).continuous).Homotopy
      (Path.refl
        (ThreefoldOverlapMappingTorus.boundaryToFilling Option.none basepoint)) := by
  let H := CuspQuotient.discLoopContraction baseDiscLoop
  refine
    { toFun := fun u =>
        CuspQuotient.zeroSection
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius (H u)
      continuous_toFun :=
        (CuspQuotient.zeroSection_continuous
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius).comp H.continuous
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }
  · intro t
    exact
      (congrArg
        (CuspQuotient.zeroSection
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
        (H.map_zero_left t)).trans
        (boundaryToFilling_baseLoop_apply t).symm
  · intro t
    exact
      (congrArg
        (CuspQuotient.zeroSection
          ThreefoldOverlapMappingTorus.Cusp.specialData.correction
          ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
        (H.map_one_left t)).trans
        (boundaryToFilling_baseLoop_apply 0).symm
  · intro s t ht
    rcases ht with rfl | rfl
    · exact
        (congrArg
          (CuspQuotient.zeroSection
            ThreefoldOverlapMappingTorus.Cusp.specialData.correction
            ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
          (Path.Homotopy.source H s)).trans
          (boundaryToFilling_baseLoop_apply 0).symm
    · exact
        (congrArg
            (CuspQuotient.zeroSection
              ThreefoldOverlapMappingTorus.Cusp.specialData.correction
              ThreefoldOverlapMappingTorus.Cusp.specialData.radius)
          (Path.Homotopy.target H s)).trans
          (by
            rw [← baseDiscLoop.target]
            exact (boundaryToFilling_baseLoop_apply 1).symm)

theorem boundaryFillingHomologyMap_baseLoop_eq_zero :
    ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1
        (SingularChains.loopHomologyClass baseLoop) = 0 := by
  change
    SingularChains.inducedHomology
        (ThreefoldOverlapMappingTorus.boundaryToFilling Option.none)
        (SingularChains.loopHomologyClass baseLoop) = 0
  rw [SingularChains.inducedHomology_loopHomologyClass]
  exact
    (SingularChains.loopHomologyClass_homotopic ⟨fillingBaseLoopContraction⟩).trans
      (SingularChains.loopHomologyClass_refl _)

theorem monodromy_zero : monodromy 0 = 0 := by
  change SpecialPeriods.CuspFamily.cuspTorusHomeomorph 1
    (standardLattice.mkQ (0 : RealPlane₄)) = standardLattice.mkQ 0
  rw [SpecialPeriods.CuspFamily.cuspTorusHomeomorph_mkQ]
  simp [SpecialPeriods.CuspFamily.cuspRealEquiv_apply]

theorem reflUnit_pow_one : (Homeomorph.refl Unit) ^ (1 : ℕ) = 1 := by
  change Homeomorph.refl Unit = Homeomorph.refl Unit
  rfl

def unitProductCover :
    C(MappingTorus.Circle × Unit,
      MappingTorus.Torus (Homeomorph.refl Unit).symm) :=
  MappingTorusHomology.Covering.productCover 1 (Homeomorph.refl Unit) reflUnit_pow_one

def zeroFibreMap : C(Unit, RealTorus₄) :=
  ⟨fun _ => 0, continuous_const⟩

theorem zeroFibreMap_equivariant (x : Unit) :
    zeroFibreMap ((Homeomorph.refl Unit).symm x) =
      monodromy (zeroFibreMap x) := by
  simpa [zeroFibreMap] using monodromy_zero.symm

def zeroBoundaryMap :
    C(MappingTorus.Torus (Homeomorph.refl Unit).symm, Boundary) :=
  CuspBoundaryGammaZero.mappingTorusMap
    (Homeomorph.refl Unit).symm monodromy
    zeroFibreMap zeroFibreMap_equivariant

def unitBaseClass :
    SingularMayerVietoris.SingularHomology
        (MappingTorus.Torus (Homeomorph.refl Unit).symm) 1 :=
  SingularMayerVietoris.singularHomologyMap unitProductCover 1
    (PeriodTorusHigherHomology.positiveCircleCross Unit 0
      (PeriodTorusHigherHomology.pointClass ()))

def circleToUnitProduct :
    C(MappingTorus.Circle, MappingTorus.Circle × Unit) :=
  (Homeomorph.prodUnique MappingTorus.Circle Unit).symm

theorem loopHomologyClass_eq_of_apply_eq {X : Type} [TopologicalSpace X]
    {x y : X} (p : Path x x) (q : Path y y) (h : ∀ t, p t = q t) :
    SingularChains.loopHomologyClass p = SingularChains.loopHomologyClass q := by
  apply SingularChains.homologyToChainClass_injective X
  rw [SingularChains.homologyToChainClass_loopHomologyClass,
    SingularChains.homologyToChainClass_loopHomologyClass]
  have hxy : x = y :=
    p.source.symm.trans ((h 0).trans q.source)
  have hpq : p = q.cast hxy hxy := by
    apply Path.ext
    funext t
    exact h t
  rw [hpq, SingularChains.pathClass_cast]

theorem zeroBoundary_productCover_positiveLoop_apply (t : unitInterval) :
    (PeriodTorusHigherHomology.CirclePaths.positiveLoop.map
        ((zeroBoundaryMap.comp (unitProductCover.comp circleToUnitProduct)).continuous)) t =
      baseLoop t := by
  change
    zeroBoundaryMap
        (unitProductCover
          (PeriodTorusHigherHomology.CirclePaths.positiveLoop t, ())) =
      baseLoop t
  rw [PeriodTorusHigherHomology.CirclePaths.positiveLoop_apply]
  obtain ⟨s, hs⟩ := t
  unfold unitProductCover
  rw [MappingTorusHomology.Covering.productCover_real_apply]
  change
    MappingTorus.mk monodromy
        (s * (1 : ℕ), zeroFibreMap ()) =
      MappingTorus.mk monodromy (s, 0)
  simp [zeroFibreMap]

theorem zeroBoundaryMap_unitBaseClass :
    SingularMayerVietoris.singularHomologyMap zeroBoundaryMap 1 unitBaseClass =
      SingularChains.loopHomologyClass baseLoop := by
  rw [unitBaseClass, PeriodTorusHigherHomology.positiveCircleCross_pointClass]
  change
    SingularChains.inducedHomology zeroBoundaryMap
        (SingularChains.inducedHomology unitProductCover
          (SingularChains.inducedHomology circleToUnitProduct
            (SingularChains.loopHomologyClass
              PeriodTorusHigherHomology.CirclePaths.positiveLoop))) =
      _
  calc
    _ = SingularChains.inducedHomology
        (zeroBoundaryMap.comp (unitProductCover.comp circleToUnitProduct))
        (SingularChains.loopHomologyClass
          PeriodTorusHigherHomology.CirclePaths.positiveLoop) := by
      rw [SingularChains.inducedHomology_comp, SingularChains.inducedHomology_comp,
        LinearMap.comp_apply, LinearMap.comp_apply]
    _ = SingularChains.loopHomologyClass
        (PeriodTorusHigherHomology.CirclePaths.positiveLoop.map
          (zeroBoundaryMap.comp (unitProductCover.comp circleToUnitProduct)).continuous) := by
      rw [SingularChains.inducedHomology_loopHomologyClass]
    _ = SingularChains.loopHomologyClass baseLoop :=
      loopHomologyClass_eq_of_apply_eq _ _ zeroBoundary_productCover_positiveLoop_apply

theorem unitBaseClass_wang :
    MappingTorusHomology.wangBoundary (Homeomorph.refl Unit).symm 0 unitBaseClass =
      PeriodTorusHigherHomology.pointClass () := by
  change
    MappingTorusHomology.wangBoundary (Homeomorph.refl Unit).symm 0
        (MappingTorusHomology.Covering.productCoverHomology 1
          (Homeomorph.refl Unit) reflUnit_pow_one 1
          (PeriodTorusHigherHomology.positiveCircleCross Unit 0
            (PeriodTorusHigherHomology.pointClass ()))) = _
  rw [MappingTorusHomology.Covering.wangBoundary_productCover_positiveCircleCross]
  simp [MappingTorusHomology.Covering.homologyNorm]

theorem baseLoop_wang :
    MappingTorusHomology.wangBoundary monodromy 0
        (SingularChains.loopHomologyClass baseLoop) =
      PeriodTorusHigherHomology.pointClass (0 : RealTorus₄) := by
  rw [← zeroBoundaryMap_unitBaseClass]
  unfold zeroBoundaryMap
  rw [CuspBoundaryGammaZero.wangBoundary_mappingTorusMap,
    unitBaseClass_wang,
    PeriodTorusHigherHomology.singularHomologyMap_pointClass]
  rfl

def cuspCapGeneratorKernel :
    LinearMap.ker
      (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 1) :=
  (ThreefoldHomologyCuspFibre.cuspCapKernelWangEquivDegree 0).symm
    ((ThreefoldHomology.BoundaryFirst.boundaryKernelZeroEquiv Option.none).symm 1)

def cuspCapGenerator :
    SingularMayerVietoris.SingularHomology Boundary 1 :=
  cuspCapGeneratorKernel.val

theorem boundaryKernelZeroGenerator_val :
    ((ThreefoldHomology.BoundaryFirst.boundaryKernelZeroEquiv Option.none).symm 1).val =
      PeriodTorusHigherHomology.pointClass (0 : RealTorus₄) := by
  apply (PeriodTorusHigherHomology.connectedHomologyZeroEquiv RealTorus₄).injective
  change
    (ThreefoldHomology.BoundaryFirst.boundaryKernelZeroEquiv Option.none)
        ((ThreefoldHomology.BoundaryFirst.boundaryKernelZeroEquiv Option.none).symm 1) =
      (PeriodTorusHigherHomology.connectedHomologyZeroEquiv RealTorus₄)
        (PeriodTorusHigherHomology.pointClass (0 : RealTorus₄))
  rw [LinearEquiv.apply_symm_apply,
    PeriodTorusHigherHomology.connectedHomologyZeroEquiv_pointClass]

theorem cuspCapGenerator_wang :
    MappingTorusHomology.wangBoundary monodromy 0 cuspCapGenerator =
      PeriodTorusHigherHomology.pointClass (0 : RealTorus₄) := by
  change
    MappingTorusHomology.wangBoundary monodromy 0 cuspCapGeneratorKernel.val = _
  rw [cuspCapGeneratorKernel,
    ThreefoldHomologyCuspFibre.cuspCapKernelWangEquivDegree_symm_wang]
  exact boundaryKernelZeroGenerator_val

theorem baseLoop_class_eq_cuspCapGenerator :
    SingularChains.loopHomologyClass baseLoop = cuspCapGenerator := by
  apply ThreefoldHomologyCuspFibre.cuspCap_wang_ext 0
  · rw [boundaryFillingHomologyMap_baseLoop_eq_zero]
    exact cuspCapGeneratorKernel.property.symm
  · rw [baseLoop_wang, cuspCapGenerator_wang]

end W4W1.CenterCuspBase
