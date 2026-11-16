/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterRegularH1Monodromy
import W4W1.CenterH1DualEvaluation
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoordinateChange

/-!
# Exact deck variance of the marked torus H¹ target

Charged production adapter: identifies the all-word homology transport already computed upstream with the
representation used by the regular H¹ local system.  The final theorem records the resulting
contragredient convention pointwise on the integral dual.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section


open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CoreAH1LocalSystem.DeckVariance

open W4W1.CenterRegularH1Monodromy

/-- The existing marked torus H₁ equivalence, with its native-chain type made explicit for
stable use with the Kronecker API. -/
abbrev nativeTorusH1Coordinates :
    (chains RealTorus₄).homology 1 ≃ₗ[ℤ] PeriodLattice :=
  PeriodFamily.FlatTorus.singularH1Equiv

/-- For every free word, the actual singular-H₁ map of the corresponding torus deck
homeomorphism is the homology representation used by the center local system. -/
theorem singularH1Coordinates_sourceFree_deck
    (g : FreeGroup Bool) (a : SingularChains.SingularH1 RealTorus₄) :
    PeriodFamily.FlatTorus.singularH1Equiv
        (SingularChains.inducedHomology
          (SpecialPeriods.triangleTorusHomeomorph
            (PeriodFamily.Meridians.sourceFreeTriangleHom g) :
              C(RealTorus₄, RealTorus₄)) a) =
      regularHomologyRepresentation g
        (PeriodFamily.FlatTorus.singularH1Equiv a) := by
  rw [PeriodFamily.FlatTorus.singularH1Equiv_inducedHomology_triangle]
  rfl

/-- Exact variance convention on the coefficient target: the deck action at `g` evaluates a
functional after the inverse homology transport. -/
theorem regularCohomologyRepresentation_apply
    (g : FreeGroup Bool) (phi : Module.Dual ℤ PeriodLattice) (x : PeriodLattice) :
    regularCohomologyRepresentation g phi x =
      phi (regularHomologyRepresentation g⁻¹ x) := by
  rfl

/-- If markings transform covariantly by `ρ(g)`, then the induced dual coordinates transform by
the associated local system's left action `ρ(g⁻¹)⁎`. -/
theorem dualCoordinate_deck
    (g : FreeGroup Bool) (phi : Module.Dual ℤ PeriodLattice) (x : PeriodLattice) :
    phi (regularHomologyRepresentation g⁻¹ x) =
      regularCohomologyRepresentation g phi x := by
  rfl

/-- Kronecker coordinates for the marking changed by the geometric homology action transform by
the exact contragredient coefficient action used in `regularGeometricH1LocalSystem`. -/
theorem torusKroneckerCoordinates_deck
    (g : FreeGroup Bool)
    (a : (complex RealTorus₄ (AddCommGrpCat.of ℤ)).homology 1)
    (x : PeriodLattice) :
    cohomologyEvaluationAlong (chains RealTorus₄) 0
        (nativeTorusH1Coordinates.trans
          (regularHomologyRepresentation g)) a x =
      regularCohomologyRepresentation g
        (cohomologyEvaluationAlong (chains RealTorus₄) 0
          nativeTorusH1Coordinates a) x := by
  rw [cohomologyEvaluationAlong_trans_apply]
  rw [regularCohomologyRepresentation_apply]
  rw [map_inv]
  rfl

end W4W1.CoreAH1LocalSystem.DeckVariance
