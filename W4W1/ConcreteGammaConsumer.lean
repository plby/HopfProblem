/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Hopf.Proof.LCP.LocalModels
import Lib.Topology.MappingTorus.SquareZeroWinding
import W4W1.CenterMatrices
import Mathlib.Tactic.FinCases

/-!
# The concrete primitive-gamma square-zero winding

This charged adapter identifies the reusable square-zero winding construction with the cusp
monodromy already used by `Hopf.LCP.LocalModels`.  It constructs only topological shears; no
smooth, holomorphic, meridian-sign, or realization statement is asserted here.
-/



noncomputable section

namespace W4W1.CuspGammaFraming

/-- The current standard lattice, cusp monodromy nilpotent, and primitive gamma vector. -/
def gammaData : MappingTorus.SquareZeroWinding.Data RealPlane₄ where
  lattice := standardLattice
  nilpotent := ⟨dualCuspNReal, dualCuspNReal.continuous_of_finiteDimensional⟩
  nilpotent_sq := dualCuspNReal_square_zero
  nilpotent_mem := by
    intro x hx
    obtain ⟨v, rfl⟩ := (Elliptic.standardLattice_mem_iff x).mp hx
    apply (Elliptic.standardLattice_mem_iff _).mpr
    refine ⟨![0, 0, v 1, -v 0], ?_⟩
    change dualCuspNReal (Elliptic.realCast v) = _
    rw [dualCuspNReal_apply]
    ext i
    fin_cases i <;> simp [Elliptic.realCast]
  vector := Elliptic.realCast CenterMatrices.eGamma
  vector_mem :=
    (Elliptic.standardLattice_mem_iff _).mpr ⟨CenterMatrices.eGamma, rfl⟩

/-- The concrete primitive winding lift in the paper's ordered real coordinates. -/
@[simp]
theorem gammaData_windingLift (t : ℝ) :
    gammaData.windingLift t = ![t, 0, 0, t * (t - 1) / 2] := by
  unfold MappingTorus.SquareZeroWinding.Data.windingLift
  change
    t • Elliptic.realCast CenterMatrices.eGamma -
        (t * (t - 1) / 2) • dualCuspNReal (Elliptic.realCast CenterMatrices.eGamma) = _
  rw [dualCuspNReal_apply]
  ext i
  fin_cases i <;>
    simp [Elliptic.realCast, CenterMatrices.eGamma]

/-- The generic primitive-gamma shear on the existing cusp boundary carrier. -/
def gammaShear (ell : ℤ) :
    ThreefoldOverlapMappingTorus.Cusp.Boundary ≃ₜ
      ThreefoldOverlapMappingTorus.Cusp.Boundary :=
  gammaData.shear ell

/-- The zero gamma shear is literally the identity homeomorphism. -/
@[simp]
theorem gammaShear_zero : gammaShear 0 = Homeomorph.refl _ :=
  gammaData.shear_zero

/-- Gamma indices add under composition of the concrete boundary shears. -/
theorem gammaShear_add_apply (m n : ℤ)
    (x : ThreefoldOverlapMappingTorus.Cusp.Boundary) :
    gammaShear (m + n) x = gammaShear m (gammaShear n x) :=
  gammaData.shear_add_apply m n x

/-- The concrete gamma shear preserves the mapping-torus base coordinate. -/
@[simp]
theorem gammaShear_base (ell : ℤ) (x : ThreefoldOverlapMappingTorus.Cusp.Boundary) :
    MappingTorus.base ThreefoldOverlapMappingTorus.Cusp.monodromy
        (gammaShear ell x) =
      MappingTorus.base ThreefoldOverlapMappingTorus.Cusp.monodromy x :=
  MappingTorus.TranslationCocycle.base_shear gammaData.translationCocycle ell x

/-- The concrete gamma shear evaluated on a mapping-torus representative. -/
theorem gammaShear_mk (ell : ℤ) (t : ℝ) (x : RealTorus₄) :
    gammaShear ell
        (MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy (t, x)) =
      MappingTorus.mk ThreefoldOverlapMappingTorus.Cusp.monodromy
        (t, x + ell • standardLattice.mkQ (gammaData.windingLift t)) := by
  rfl

/-- The actual primitive-gamma shear family on the existing boundary is faithful. -/
theorem gammaShear_injective : Function.Injective gammaShear := by
  let detector : MappingTorus.SquareZeroWinding.Detector gammaData :=
    { functional := LinearMap.proj 0
      lattice_integral := by
        intro x hx
        obtain ⟨v, rfl⟩ := (Elliptic.standardLattice_mem_iff x).mp hx
        exact ⟨v 0, rfl⟩
      vector_one := by
        simp [gammaData, Elliptic.realCast, CenterMatrices.eGamma]
      nilpotent_vector_zero := by
        change dualCuspNReal (Elliptic.realCast CenterMatrices.eGamma) 0 = 0
        rw [dualCuspNReal_apply]
        rfl }
  exact detector.shear_injective

end W4W1.CuspGammaFraming
