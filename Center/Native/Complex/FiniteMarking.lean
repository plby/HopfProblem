/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointCharts

/-!
# The marking of the native finite cone-point neighbourhoods

The deck group `Γ` acts on the torus `T⁴ = ℝ⁴/ℤ⁴` through the native lattice action
(`nativeTorusAction`). At the two finite cone points the stabilizer orders are `3` and `4`, and the
toric projection of a chart point `[z, x]` of the closed neighbourhood is the class of `z` in the
compact base (`marking`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts

/-- The action of the deck group on the torus `T⁴` through the native lattice action. -/
instance nativeTorusAction : MulAction Center.Native.Γ (Center.Native.Torus 4) :=
  MulAction.compHom (Center.Native.Torus 4) Center.Native.paperData.torusAction

/-- The deck-group action on `T⁴` is the native lattice action. -/
theorem nativeTorusAction_formula (g : Center.Native.Γ) (x : Center.Native.Torus 4) :
    g • x=Center.Native.paperData.torusAction g x := rfl

/-- The finite cone points have stabilizer orders `3` and `4`, and the toric projection of the
chart point `[z, x]` is the class of `z` in the compact base. -/
theorem marking (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Center.Native.FinitePoint.order 0 = 3 ∧ Center.Native.FinitePoint.order 1 = 4 ∧
    ∀ z : Center.Native.FinitePoint.Charts.disc i r, ∀ x : Center.Native.Torus 4,
      Center.Native.toricProjection 0 (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r (z,x))).val =
        (Center.Native.baseMk z.val : Center.Native.CompactBase) :=
  ⟨rfl, rfl, fun z x => Center.Native.FinitePoint.Charts.chart_projection 0 i r z x⟩

end Center.Native.Complex.Finite
end
