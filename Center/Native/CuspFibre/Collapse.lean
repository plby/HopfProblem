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
import Center.Native.CuspFibre.InwardPush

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

/-! ### The native marked homotopy -/

/-- The model tube of radius `ε` as the native tube. -/
private def nativeTubeMap (ε : ℝ) :
    C(_root_.Geometry.Toric.A2.TubeAt ε,
      {p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖<ε}) :=
  ⟨fun p => ⟨nativeCapEquiv p.1, by rw [nativeCapEquiv_q]; exact p.2⟩,
    Continuous.subtype_mk (nativeCapEquiv.continuous.comp continuous_subtype_val) _⟩

/-- The model marking, read in the native cap, is the native collar at angle zero. -/
private theorem nativeCapEquiv_marking (r : ℝ) (hr : 0 < r ∧ r < 1) (x : _root_.Geometry.Toric.A2.F) :
    letI := nativeModelHypotheses
    nativeCapEquiv (_root_.Geometry.Toric.A2.marking r hr x) =
      _root_.Center.Native.ToricCap.collarTorus x 0 (⟨r, hr⟩ : _root_.Center.Native.Collar) := by
  have := nativeModelHypotheses
  obtain ⟨z, rfl⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 4 x
  have h0 : _root_.Center.Native.ToricCap.isotopy 0 = 0 := by
    simp [_root_.Center.Native.ToricCap.isotopy]
  have := native_marking (⟨r, hr⟩ : _root_.Center.Native.Collar) 0 z
  rw [h0, add_zero] at this
  show nativeCapEquiv (_root_.Geometry.Toric.A2.sectorMark r hr 0 _) = _
  rw [this]
  exact (_root_.Center.Native.ToricCap.collarTorus_toTorus z 0 _).symm

set_option linter.unusedVariables false in
/-- The native collapse is homotopic in the native cap to the native collar at angle zero. -/
theorem native_marked_homotopy (r : _root_.Center.Native.Collar) (h : (r:ℝ)<nativeRetraction.bound) :
    let c : C(_root_.Center.Native.Torus 4,_root_.Center.Native.ToricCap.Cap) :=
      (⟨Subtype.val,continuous_subtype_val⟩ : C(W,_root_.Center.Native.ToricCap.Cap)).comp nativeCollapse
    c.Homotopic (⟨fun x => _root_.Center.Native.ToricCap.collarTorus x 0 r,by
      exact _root_.Center.Native.ToricCap.continuous_collar.comp
        ((continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)⟩ :
        C(_root_.Center.Native.Torus 4,_root_.Center.Native.ToricCap.Cap)) := by
  have := nativeModelHypotheses
  intro c
  have hr1 : (r:ℝ) < ((r:ℝ) + 1) / 2 := by linarith [r.2.2]
  have hε1 : ((r:ℝ) + 1) / 2 < 1 := by linarith [r.2.2]
  have H := _root_.Geometry.Toric.A2.collapse_marking_homotopic (((r:ℝ) + 1) / 2) r
    ⟨r.2.1, hr1, hε1⟩
  have H' := (ContinuousMap.Homotopic.refl
    ((⟨Subtype.val, continuous_subtype_val⟩ : C({p : _root_.Center.Native.ToricCap.Cap //
      ‖_root_.Center.Native.ToricCap.capHeight p‖<((r:ℝ) + 1) / 2},
        _root_.Center.Native.ToricCap.Cap)).comp (nativeTubeMap (((r:ℝ) + 1) / 2)))).comp H
  convert H' using 1
  · ext1 x
    rfl
  · ext1 x
    show _ = nativeCapEquiv (_root_.Geometry.Toric.A2.marking r ⟨r.2.1, r.2.2⟩ x)
    rw [nativeCapEquiv_marking]
    rfl

/-- The native collapse, in the native tube of radius `ε`, is homotopic there to the native
marking at height `r`. -/
theorem native_marked_tube_homotopy (ε r : ℝ)
    (h : 0<r ∧ r<ε ∧ ε< min nativeRetraction.bound (1/2)) :
    (⟨fun x => ⟨(nativeCollapse x).val,by
        rw [(nativeCollapse x).property,norm_zero]; exact lt_trans h.1 h.2.1⟩,by fun_prop⟩ :
      C(_root_.Center.Native.Torus 4,{p : _root_.Center.Native.ToricCap.Cap // ‖_root_.Center.Native.ToricCap.capHeight p‖<ε})).Homotopic
      (nativeMarkingInto ε r ⟨h.1,h.2.1,by linarith [lt_of_lt_of_le h.2.2 (min_le_right nativeRetraction.bound (1/2))]⟩) := by
  have := nativeModelHypotheses
  have hε1 : ε < 1 := by linarith [lt_of_lt_of_le h.2.2 (min_le_right nativeRetraction.bound (1/2))]
  have H := _root_.Geometry.Toric.A2.collapse_marking_homotopic ε r ⟨h.1, h.2.1, hε1⟩
  have H' := (ContinuousMap.Homotopic.refl (nativeTubeMap ε)).comp H
  convert H' using 1
  · ext1 x
    rfl
  · ext1 x
    apply Subtype.ext
    show _ = nativeCapEquiv (_root_.Geometry.Toric.A2.marking r ⟨h.1, h.2.1.trans hε1⟩ x)
    rw [nativeCapEquiv_marking, nativeMarkingInto_val]

end Center.Native.CuspFibre
