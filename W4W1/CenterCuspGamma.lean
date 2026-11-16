/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.ConcreteGammaConsumer
import Hopf.Proof.LCP.IntegralHomology

open Function

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterCuspGamma



abbrev Circle := MappingTorus.Circle

def gammaTorusCoordinate : C(RealTorus₄, Circle) :=
  ⟨fun x => PeriodTorusHigherHomology.flatTorusCircleHomeomorph x 0,
    (continuous_apply 0).comp
      PeriodTorusHigherHomology.flatTorusCircleHomeomorph.continuous⟩

@[simp] theorem gammaTorusCoordinate_zero : gammaTorusCoordinate 0 = 0 := by
  simp [gammaTorusCoordinate, PeriodFamily.FlatTorus.flatTorusCircleHomeomorph_zero]

theorem gammaTorusCoordinate_add (x y : RealTorus₄) :
    gammaTorusCoordinate (x + y) = gammaTorusCoordinate x + gammaTorusCoordinate y := by
  change PeriodTorusHigherHomology.flatTorusCircleHomeomorph (x + y) 0 = _
  rw [PeriodTorusHigherHomology.flatTorusCircleHomeomorph_add]
  rfl

def gammaTorusCoordinateAddHom : RealTorus₄ →+ Circle where
  toFun := gammaTorusCoordinate
  map_zero' := gammaTorusCoordinate_zero
  map_add' := gammaTorusCoordinate_add

theorem gammaTorusCoordinate_zsmul (ell : ℤ) (x : RealTorus₄) :
    gammaTorusCoordinate (ell • x) = ell • gammaTorusCoordinate x := by
  exact map_zsmul gammaTorusCoordinateAddHom ell x

theorem gammaTorusCoordinate_mkQ (x : RealPlane₄) :
    gammaTorusCoordinate (standardLattice.mkQ x) = (x 0 : Circle) := by
  change PeriodTorusHigherHomology.flatTorusCircleHomeomorph
      (standardLattice.mkQ x) 0 = _
  rw [
    PeriodTorusHigherHomology.flatTorusCircleHomeomorph_mkQ,
    PeriodTorusHigherHomology.coordinateProjection_apply]

theorem gammaTorusCoordinate_monodromy (x : RealTorus₄) :
    gammaTorusCoordinate (ThreefoldOverlapMappingTorus.Cusp.monodromy x) =
      gammaTorusCoordinate x := by
  obtain ⟨y, rfl⟩ := standardLattice.mkQ_surjective x
  change gammaTorusCoordinate
      (SpecialPeriods.CuspFamily.cuspTorusHomeomorph 1 (standardLattice.mkQ y)) = _
  rw [SpecialPeriods.CuspFamily.cuspTorusHomeomorph_mkQ,
    gammaTorusCoordinate_mkQ, gammaTorusCoordinate_mkQ,
    SpecialPeriods.CuspFamily.cuspRealEquiv_apply]
  simp [SpecialPeriods.CuspFamily.cuspIntegralMatrix, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]

theorem gammaTorusCoordinate_monodromy_symm (x : RealTorus₄) :
    gammaTorusCoordinate (ThreefoldOverlapMappingTorus.Cusp.monodromy.symm x) =
      gammaTorusCoordinate x := by
  have h := gammaTorusCoordinate_monodromy
    (ThreefoldOverlapMappingTorus.Cusp.monodromy.symm x)
  simpa using h.symm

theorem gammaTorusCoordinate_monodromy_zpow (k : ℤ) (x : RealTorus₄) :
    gammaTorusCoordinate ((ThreefoldOverlapMappingTorus.Cusp.monodromy ^ k) x) =
      gammaTorusCoordinate x := by
  exact zpow_induction_left
    (g := ThreefoldOverlapMappingTorus.Cusp.monodromy)
    (P := fun e => ∀ x, gammaTorusCoordinate (e x) = gammaTorusCoordinate x)
    (by intro x; rfl)
    (by
      intro e he x
      simp only [Homeomorph.mul_apply]
      rw [gammaTorusCoordinate_monodromy, he])
    (by
      intro e he x
      simp only [Homeomorph.mul_apply]
      change gammaTorusCoordinate
          (ThreefoldOverlapMappingTorus.Cusp.monodromy.symm (e x)) = _
      rw [gammaTorusCoordinate_monodromy_symm, he])
    k x

def cuspGammaCoordinate :
    C(ThreefoldOverlapMappingTorus.Cusp.Boundary, Circle) where
  toFun := Quotient.lift (fun p : ℝ × RealTorus₄ => gammaTorusCoordinate p.2) (by
    rintro p q ⟨n, rfl⟩
    simp only [MappingTorus.deck]
    exact (gammaTorusCoordinate_monodromy_zpow (-n) p.2).symm)
  continuous_toFun :=
    ((gammaTorusCoordinate.continuous.comp continuous_snd)).quotient_lift _

@[simp] theorem cuspGammaCoordinate_mk (t : ℝ) (x : RealTorus₄) :
    cuspGammaCoordinate
        (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x)) =
      gammaTorusCoordinate x :=
  rfl

theorem gammaTorusCoordinate_windingShift (t : ℝ) :
    gammaTorusCoordinate
        (standardLattice.mkQ (W4W1.CuspGammaFraming.gammaData.windingLift t)) =
      (t : Circle) := by
  rw [gammaTorusCoordinate_mkQ, W4W1.CuspGammaFraming.gammaData_windingLift]
  rfl

theorem cuspGammaCoordinate_gammaShear (ell : ℤ)
    (z : ThreefoldOverlapMappingTorus.Cusp.Boundary) :
    cuspGammaCoordinate (W4W1.CuspGammaFraming.gammaShear ell z) =
      cuspGammaCoordinate z +
        ell • MappingTorus.base ThreefoldOverlapMappingTorus.Cusp.monodromy z := by
  obtain ⟨⟨t, x⟩, rfl⟩ :=
    MappingTorus.mk_surjective ThreefoldOverlapMappingTorus.Cusp.monodromy z
  rw [W4W1.CuspGammaFraming.gammaShear_mk, cuspGammaCoordinate_mk,
    cuspGammaCoordinate_mk, MappingTorus.base_mk, gammaTorusCoordinate_add,
    gammaTorusCoordinate_zsmul, gammaTorusCoordinate_windingShift]

def gammaShearMap (ell : ℤ) :
    C(ThreefoldOverlapMappingTorus.Cusp.Boundary,
      ThreefoldOverlapMappingTorus.Cusp.Boundary) :=
  ⟨W4W1.CuspGammaFraming.gammaShear ell,
    (W4W1.CuspGammaFraming.gammaShear ell).continuous⟩

theorem cuspGammaCoordinate_comp_gammaShear (ell : ℤ) :
    cuspGammaCoordinate.comp (gammaShearMap ell) =
      cuspGammaCoordinate +
        ell • MappingTorus.base ThreefoldOverlapMappingTorus.Cusp.monodromy := by
  ext z
  exact cuspGammaCoordinate_gammaShear ell z

end W4W1.CenterCuspGamma
