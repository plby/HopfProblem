/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Algebra.Homology.ThreeColumnPage
public import Lib.Algebra.Homology.ThreeColumnPage.LowerDifferentials
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import W4W1.CenterBoundary

/-!
# The four nodes of the W4--W1 circuit

This module gives the four circuit nodes independent names. The geometric nodes are parameterized
by a carrier and by its actual lower page until the completed center family supplies those values.
Only the already-proved outer arrows are defined here.

`W1` is the linked topological recognition endpoint used by the official `Solution.lean`: the
actual carrier is homeomorphic to the standard six-sphere. Transporting the analytic atlas across
that homeomorphism is a later final construction. An original-atlas diffeomorphism is an optional
strengthening and is not part of this green circuit.
-/

@[expose] public section

namespace W4W1

universe u

/-- The standard unit six-sphere in seven-dimensional Euclidean space. -/
abbrev SixSphere :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

/-- W4: the absolute value of the denominator-cleared Hamiltonian charge is one. -/
def W4 (ell0 : ℤ) : Prop :=
  (CenterBoundary.p ell0).natAbs = 1

/-- W3: the paper's residual relation matrix is unimodular over the integers. -/
def W3 (ell0 : ℤ) : Prop :=
  IsUnit (CenterBoundary.paperRelationMatrix ell0)

/-- The three lower integral Leray-map assertions occurring in W2, reusing the generic
three-column predicate definitionally. -/
abbrev LowerTransferCondition (P : ThreeColumnPage.Data ℤ) : Prop :=
  ThreeColumnPage.LowerDifferentialsBijectiveAndNeZero P

/-- W2: actual simple connectivity together with the three lower integral Leray-map assertions. -/
def W2 (X : Type u) [TopologicalSpace X] (P : ThreeColumnPage.Data ℤ) : Prop :=
  SimplyConnectedSpace X ∧ LowerTransferCondition P

/--
W1: the actual carrier is homeomorphic to the standard topological six-sphere.

This is exactly the recognition strength used by `Solution.lean` before it transports the analytic
atlas. It is a deliberate scope weakening of the paper's smooth-diffeomorphism node; the stronger
smooth statement is retained as an optional final extension.
-/
def W1 (X : Type u) [TopologicalSpace X] : Prop :=
  Nonempty (X ≃ₜ SixSphere)

namespace WorldCircuit

/-- The forward outer edge: unit absolute charge makes the residual matrix unimodular. -/
theorem w4_to_w3 (ell0 : ℤ) : W4 ell0 → W3 ell0 := by
  intro h
  have hp : IsUnit (CenterBoundary.p ell0) := Int.isUnit_iff_natAbs_eq.mpr h
  rw [W3, Matrix.isUnit_iff_isUnit_det, CenterBoundary.det_paperRelationMatrix]
  exact hp.neg

/-- The reverse outer edge: residual unimodularity recovers unit absolute charge. -/
theorem w3_to_w4 (ell0 : ℤ) : W3 ell0 → W4 ell0 := by
  intro h
  apply Int.isUnit_iff_natAbs_eq.mp
  rw [W3, Matrix.isUnit_iff_isUnit_det, CenterBoundary.det_paperRelationMatrix] at h
  exact (IsUnit.neg_iff (CenterBoundary.p ell0)).mp h

end WorldCircuit

end W4W1
