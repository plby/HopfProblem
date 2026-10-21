/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Topology
import Center.Native.CuspFibre.Geometry
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.MarkedHomotopy
import Lib.Geometry.Toric.A2.Model
import Lib.Topology.Homotopy.LocalCollapse.Retraction

/-!
# The native collapse of the nearby torus

The collapse of the nearby torus onto the native central fibre is the model collapse transported
along the identification of the central fibres, and the native marking of the nearby fibre at
height `r` is the native collar at angle zero.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

/-- The native collapse of the nearby torus onto the central fibre. -/
def nativeCollapse : C(_root_.Center.Native.Torus 4,_root_.Center.Native.CuspFibre.W) :=
  letI := nativeModelHypotheses
  (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W,_root_.Center.Native.CuspFibre.W)).comp
    _root_.Geometry.Toric.A2.collapse

theorem nativeCollapse_transport (x : _root_.Geometry.Toric.A2.F) : letI := nativeModelHypotheses
  nativeCollapse x = nativeFibreEquiv (_root_.Geometry.Toric.A2.collapse x) := rfl

/-- The native marking of the nearby torus into the tube `{|t| < ε}` at height `r`: the native
collar at angle zero. -/
def nativeMarkingInto (ε r : ℝ) (h : 0<r ∧ r<ε ∧ ε<1) :
  C(_root_.Center.Native.Torus 4,{p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖<ε}) :=
  ⟨fun x => ⟨_root_.Center.Native.ToricCap.collarTorus x 0 (⟨r,h.1,lt_trans h.2.1 h.2.2⟩ : _root_.Center.Native.Collar), by
      rw [← ToricCap.collar_mk (x, 0), ToricCap.norm_capHeight_collar]
      exact h.2.1⟩, by
    refine Continuous.subtype_mk ?_ _
    show Continuous fun x : _root_.Center.Native.Torus 4 =>
      ToricCap.collar (Quotient.mk'' (x, (0:ℝ)), (⟨r,h.1,lt_trans h.2.1 h.2.2⟩ : _root_.Center.Native.Collar))
    exact ToricCap.continuous_collar.comp
      ((continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)⟩

theorem nativeMarkingInto_val (ε r : ℝ) (h : 0<r ∧ r<ε ∧ ε<1) (x : _root_.Center.Native.Torus 4) :
  (nativeMarkingInto ε r h x).1 = _root_.Center.Native.ToricCap.collarTorus x 0
    (⟨r,h.1,lt_trans h.2.1 h.2.2⟩ : _root_.Center.Native.Collar) := rfl

end Center.Native.CuspFibre
