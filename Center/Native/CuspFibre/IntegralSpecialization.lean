/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.Specialization
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.LinearAlgebra.ExteriorPower.RankFourShear
import Center.Native.CuspFibre.CollapseFormula

/-!
# The native degree-two collapse

The native collapse is the model collapse followed by the identification `J` of the central
fibres, and its homology coordinates are the model coordinates transported along `J`.  By
functoriality the collapse matrix formula holds in the native fibre without a change of basis;
the first homology of the native fibre is free.  These are the data of the degree-two collapse
of the native fibre.
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre
open _root_.Center.Native.CuspFibre

def nativeCollapseCoordinates : _root_.SingularMayerVietoris.SingularHomology
    _root_.Center.Native.CuspFibre.W 2 ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  letI := nativeModelHypotheses
  (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm.trans
    (_root_.Geometry.Toric.A2.fibreHomologyCoordinates 2)
theorem nativeFirstHomology_projective : Module.Projective ℤ
    (_root_.SingularMayerVietoris.SingularHomology _root_.Center.Native.CuspFibre.W 1) := by
  let := nativeModelHypotheses
  have : Module.Projective ℤ
      (_root_.SingularMayerVietoris.SingularHomology _root_.Geometry.Toric.A2.W 1) :=
    _root_.Geometry.Toric.A2.fibreHomology_projective 1
  exact Module.Projective.of_equiv (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 1)
theorem nativeCollapse_formula (a : _root_.SingularMayerVietoris.SingularHomology (_root_.Center.Native.Torus 4) 2) :
  nativeCollapseCoordinates (_root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a) =
    collapseHomologyTwo (_root_.PeriodTorusHigherHomology.coordinateTorusH2Coordinates a) := by
  let := nativeModelHypotheses
  have h : _root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a =
      _root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2
        (_root_.Geometry.Toric.A2.Hmap _root_.Geometry.Toric.A2.collapse 2 a) := by
    rw [_root_.SingularHomology.homeomorphHomologyEquiv_apply]
    exact (_root_.SingularHomology.ProjectiveLineCylinder.singularHomologyMap_comp_apply' _ _ 2 a).symm
  change _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (_root_.SingularMayerVietoris.singularHomologyMap nativeCollapse 2 a)) = _
  rw [h, LinearEquiv.symm_apply_apply]
  exact _root_.Geometry.Toric.A2.collapseMatrix_formula a
def nativeDegreeTwoCollapse : _root_.Center.Native.CuspFibre.DegreeTwoCollapse where
  collapse := nativeCollapse
  homologyCoordinates := nativeCollapseCoordinates
  firstHomology_projective := nativeFirstHomology_projective
  collapse_formula := nativeCollapse_formula
theorem nativeDegreeTwoCollapse_map : nativeDegreeTwoCollapse.collapse = nativeCollapse := rfl
theorem nativeDegreeTwoCollapse_coordinates (a : _root_.Geometry.Toric.A2.H _root_.Geometry.Toric.A2.W 2) :
  letI := nativeModelHypotheses
  nativeDegreeTwoCollapse.homologyCoordinates
    (_root_.Geometry.Toric.A2.Hmap (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W,_root_.Center.Native.CuspFibre.W)) 2 a) =
    _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2 a := by
  let := nativeModelHypotheses
  change _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (_root_.SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2 a)) = _
  rw [LinearEquiv.symm_apply_apply]
theorem collapseMatrix_eq_native :
    _root_.Geometry.Toric.A2.collapseMatrix = collapseHomologyTwo := rfl
end Center.Native.CuspFibre
