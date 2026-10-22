/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.MatrixInput
import Center.Native.ClosedCenterData

/-!
# Native target and period input

The native data for the analytic realization of the closed center: the upper half-plane as a
Riemann surface (`baseAtlas`), the standard real form `ℝ⁴ ⊆ ℂ⁴` (`realForm`), the real
monodromy `x ↦ ρ(g) x` of the deck group (`monodromy`), and the input record of a holomorphic
period family of planes covariant for the monodromy (`PeriodInput`). The target is an analytic
realization of the closed center (`ClosedTarget`); a complex atlas on the zero member provides
one (`analyticRealizationOfAtlas`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

open ComplexGeometry

namespace Center.Native.Complex

section
open Center.Native
open scoped UpperHalfPlane

/-- The upper half-plane with its complex structure. -/
def baseAtlas : Atlas ℂ UpperHalfPlane := ⟨inferInstance,inferInstance⟩

/-- The standard real form `ℝ⁴ ⊆ ℂ⁴`. -/
def realForm : RealForm (Center.Native.E 4) (Fin 4 → ℂ) where
  embed := piOfRealCLM 4
  re := piReCLM 4
  im := piImCLM 4
  re_embed v := by ext i; simp [piReCLM, piOfRealCLM]
  im_embed v := by ext i; simp [piImCLM, piOfRealCLM]
  re_I_embed v := by ext i; simp [piReCLM, piOfRealCLM]
  im_I_embed v := by ext i; simp [piImCLM, piOfRealCLM]
  decompose w := by
    ext i
    simp [piReCLM, piImCLM, piOfRealCLM, mul_comm Complex.I, Complex.re_add_im]

theorem realForm_coordinates (x : Center.Native.E 4) (w : Fin 4 → ℂ) (i : Fin 4) :
    realForm.embed x i = (x i : ℂ) ∧ realForm.re w i = (w i).re ∧ realForm.im w i = (w i).im :=
  ⟨rfl, rfl, rfl⟩

/-- The real monodromy `x ↦ ρ(g) x`. -/
def monodromy (g : Center.Native.Γ) : Center.Native.E 4 →L[ℝ] Center.Native.E 4 :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Center.Native.paperData.linRepReal g))

theorem monodromy_apply (g : Center.Native.Γ) (x : Center.Native.E 4) :
    monodromy g x = (Center.Native.paperData.linRepReal g).mulVec x := rfl

/-- A holomorphic period family of planes over the upper half-plane, covariant for the
monodromy. -/
structure PeriodInput where
  periods : HolomorphicPeriodFamily (Fin 2 → ℂ) baseAtlas realForm
  covariance : ∀ g : Center.Native.Γ,
    Covariant periods periods (fun z => g • z) (monodromy g)

/-- An analytic realization of the closed center. -/
abbrev ClosedTarget := Center.Native.AnalyticRealization Center.Native.closedCenter

end

section

theorem closedCarrier_eq : Center.Native.closedCenter.Space 0 =
    Glue Center.Native.toricCuspCap.cuspEnd (Center.Native.toricCuspCap.shearedCollar 0) := rfl

/-- A complex atlas on the zero member of the closed center is an analytic realization. -/
def analyticRealizationOfAtlas
    (a : Atlas (EuclideanSpace ℂ (Fin 3)) (Center.Native.closedCenter.Space 0)) : ClosedTarget :=
  { chartedSpace := a.charts, isManifold := a.manifold }

end

end Center.Native.Complex

end
