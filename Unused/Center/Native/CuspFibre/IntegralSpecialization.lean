/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Center.Native.CuspFibre.IntegralSpecialization

/-!
# The native degree-two collapse, conditional on the collapse formula

The inward-push packet (S3, node N25) recorded the native degree-two collapse data with an explicit
collapse-formula hypothesis `hCF2 : NativeCollapseFormula`. The collapse formula is now a theorem
(`Geometry.Toric.A2.collapseMatrix_formula`), and the unconditional data
`Center.Native.CuspFibre.nativeDegreeTwoCollapse`, `nativeDegreeTwoCollapse_map` and
`nativeDegreeTwoCollapse_coordinates` live in `Center.Native.CuspFibre.IntegralSpecialization`.
The conditional versions are moved here verbatim; the only change is the enclosing namespace
`Center.Native.CuspFibre.OfCollapseFormula`, forced by the unconditional declarations of the same
names (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration and review fixes"). The
hypothesis `Center.Native.CuspFibre.NativeCollapseFormula` itself, used only by them, is moved here
verbatim as well (same receipt, "Cleanup moves (2026-10-23)").
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre
open _root_.Center.Native.CuspFibre

/-- The collapse formula for the model of the native central fibre. -/
abbrev NativeCollapseFormula : Prop := letI := nativeModelHypotheses; Geometry.Toric.A2.CollapseFormula

end Center.Native.CuspFibre

namespace Center.Native.CuspFibre.OfCollapseFormula

/-- The native degree-two collapse data: the native collapse, the model homology coordinates
transported along the native identification of the central fibres, and the collapse formula. -/
def nativeDegreeTwoCollapse (hCF2 : NativeCollapseFormula) : DegreeTwoCollapse :=
  letI := nativeModelHypotheses
  { collapse := nativeCollapse
    homologyCoordinates := (SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm.trans
      (Geometry.Toric.A2.fibreHomologyCoordinates 2)
    firstHomology_projective := Module.Projective.of_equiv
      ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 1).symm.trans
        (Geometry.Toric.A2.fibreHomologyCoordinates 1)).symm
    collapse_formula := fun x => by
      show Geometry.Toric.A2.fibreHomologyCoordinates 2
        ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
          (SingularMayerVietoris.singularHomologyMap
            ((nativeFibreEquiv : C(Geometry.Toric.A2.W, W)).comp Geometry.Toric.A2.collapse) 2 x)) = _
      rw [SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply,
        ← SingularHomology.homeomorphHomologyEquiv_apply, LinearEquiv.symm_apply_apply]
      exact hCF2 x }

/-- The native degree-two collapse data use the native collapse. -/
theorem nativeDegreeTwoCollapse_map (hCF2 : NativeCollapseFormula) :
    (nativeDegreeTwoCollapse hCF2).collapse=nativeCollapse :=
  rfl

/-- The native degree-two homology coordinates are the model coordinates. -/
theorem nativeDegreeTwoCollapse_coordinates (hCF2 : NativeCollapseFormula)
    (a : _root_.Geometry.Toric.A2.H _root_.Geometry.Toric.A2.W 2) :
    letI := nativeModelHypotheses
    (nativeDegreeTwoCollapse hCF2).homologyCoordinates
      (_root_.Geometry.Toric.A2.Hmap (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W,W)) 2 a)=
      _root_.Geometry.Toric.A2.fibreHomologyCoordinates 2 a := by
  have := nativeModelHypotheses
  show Geometry.Toric.A2.fibreHomologyCoordinates 2
    ((SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2).symm
      (SingularHomology.homeomorphHomologyEquiv nativeFibreEquiv 2 a)) = _
  rw [LinearEquiv.symm_apply_apply]

end Center.Native.CuspFibre.OfCollapseFormula

end

#print axioms Center.Native.CuspFibre.NativeCollapseFormula
#print axioms Center.Native.CuspFibre.OfCollapseFormula.nativeDegreeTwoCollapse
#print axioms Center.Native.CuspFibre.OfCollapseFormula.nativeDegreeTwoCollapse_map
#print axioms Center.Native.CuspFibre.OfCollapseFormula.nativeDegreeTwoCollapse_coordinates
