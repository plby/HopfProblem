/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
import W4W1.CenterRegularCompactBallZero

/-!
# Canonical degree-one evaluation on the regular center fibres

This file specializes the generic local integral UCT to the marked real four-torus and to each
literal zero-fibre.  The forward map is canonical Kronecker evaluation followed by the existing
homology marking; no cohomology basis or rank argument is chosen.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterH1DualEvaluation

/-- Canonical integral `H¹` evaluation on the marked real four-torus. -/
abbrev realTorusH1ToDualLattice :
    (complex RealTorus₄ (AddCommGrpCat.of ℤ)).homology 1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  cohomologyEvaluationAlong (chains RealTorus₄) 0
    PeriodFamily.FlatTorus.singularH1Equiv

@[simp]
theorem realTorusH1ToDualLattice_apply
    (a : (complex RealTorus₄ (AddCommGrpCat.of ℤ)).homology 1) (c : PeriodLattice) :
    realTorusH1ToDualLattice a c =
      cohomologyEvaluation (AddCommGrpCat.of ℤ) (chains RealTorus₄) 0 a
        (PeriodFamily.FlatTorus.singularH1Equiv.symm c) := rfl

/-- The canonical evaluation marking of torus `H¹` is an isomorphism. -/
theorem realTorusH1ToDualLattice_isIso : IsIso realTorusH1ToDualLattice := by
  let hfree := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hprojective : Module.Projective ℤ ((chains RealTorus₄).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact @singularH1EvaluationAlong_isIso RealTorus₄ inferInstance PeriodLattice
    inferInstance inferInstance PeriodFamily.FlatTorus.singularH1Equiv hprojective

namespace ZeroFibre

open W4W1.CenterRegularCompactBallZero

/-- Homology coordinates on a literal zero-fibre, transported through its geometric
homeomorphism with the marked real four-torus. -/
def h1Coordinates (b : W4W1.CenterRegularLocalProductZero.Regular) :
    (chains (CenterFamily.projection 0 ⁻¹' {b.1})).homology 1 ≃ₗ[ℤ] PeriodLattice :=
  (PeriodTorusHigherHomology.homeomorphHomologyEquiv (zeroFibreHomeomorph b) 1).trans
    PeriodFamily.FlatTorus.singularH1Equiv

/-- Canonical integral `H¹` evaluation on a literal zero-fibre, in the fixed lattice marking. -/
def h1ToDualLattice (b : W4W1.CenterRegularLocalProductZero.Regular) :
    (complex (CenterFamily.projection 0 ⁻¹' {b.1})
        (AddCommGrpCat.of ℤ)).homology 1 ⟶
      AddCommGrpCat.of (Module.Dual ℤ PeriodLattice) :=
  cohomologyEvaluationAlong (chains (CenterFamily.projection 0 ⁻¹' {b.1})) 0
    (h1Coordinates b)

@[simp]
theorem h1ToDualLattice_apply
    (b : W4W1.CenterRegularLocalProductZero.Regular)
    (a : (complex (CenterFamily.projection 0 ⁻¹' {b.1})
      (AddCommGrpCat.of ℤ)).homology 1) (c : PeriodLattice) :
    h1ToDualLattice b a c =
      cohomologyEvaluation (AddCommGrpCat.of ℤ)
        (chains (CenterFamily.projection 0 ⁻¹' {b.1})) 0 a
        ((h1Coordinates b).symm c) := rfl

/-- The canonical evaluation marking of every literal zero-fibre `H¹` is an isomorphism. -/
theorem h1ToDualLattice_isIso
    (b : W4W1.CenterRegularLocalProductZero.Regular) :
    IsIso (h1ToDualLattice b) := by
  let htorus := PeriodTorusHigherHomology.realTorus_homology_free 0
  let hfibre : Module.Free ℤ
      ((chains (CenterFamily.projection 0 ⁻¹' {b.1})).homology 0) := by
    let _ := htorus
    exact Module.Free.of_equiv
      (PeriodTorusHigherHomology.homeomorphHomologyEquiv
        (zeroFibreHomeomorph b) 0).symm
  let hprojective : Module.Projective ℤ
      ((chains (CenterFamily.projection 0 ⁻¹' {b.1})).homology 0) := by
    exact @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfibre
  exact @singularH1EvaluationAlong_isIso
    (CenterFamily.projection 0 ⁻¹' {b.1}) inferInstance PeriodLattice inferInstance
      inferInstance (h1Coordinates b) hprojective

end ZeroFibre

end W4W1.CenterH1DualEvaluation
