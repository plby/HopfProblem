/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodQuotient
import Lib.Topology.Covering.Quotient
import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
# Quotients by free properly discontinuous holomorphic actions

Let a group `G` act freely, properly discontinuously and holomorphically on a Hausdorff
second-countable complex manifold `M` modelled on a finite-dimensional space. The orbit space carries
the quotient complex structure (`properAtlas`): the orbit projection is a holomorphic local
diffeomorphism onto a Hausdorff second-countable space (`properAtlas_cover`), and a map out of the
quotient is holomorphic exactly when its composite with the projection is (`properAtlas_descent`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Quotients
variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (a : Atlas E M) (G : Type w) [Group G] [MulAction G M] [ContinuousConstSMul G M]
variable (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))
/-- The quotient complex structure on the orbit space of a free properly discontinuous
holomorphic action. -/
def properAtlas (a : Atlas E M) (G : Type w) [Group G] [MulAction G M]
    [ContinuousConstSMul G M] [T2Space M] [SecondCountableTopology M]
    (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))
    [FiniteDimensional ℂ E] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M] :
    Atlas E (MulAction.orbitRel.Quotient G M) :=
  letI := a.charts
  haveI := ChartedSpace.locallyCompactSpace E M
  quotientAtlas a isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul hG

/-- For the quotient structure the orbit projection is a holomorphic local diffeomorphism, and the
orbit space is Hausdorff and second countable. -/
theorem properAtlas_cover [FiniteDimensional ℂ E] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M] :
    letI := a.charts
    letI := (properAtlas a G hG).charts
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel G M)) ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧
    SecondCountableTopology (MulAction.orbitRel.Quotient G M) := by
  let _a := a.charts
  have _m := a.manifold
  have _l : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨-, ht, hs⟩ := free_quotient_topology (G := G) (M := M)
  exact ⟨(ComplexManifold.quotient_isManifold
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul hG).2, ht, hs⟩

/-- A map out of the orbit space is holomorphic exactly when its composite with the orbit
projection is. -/
theorem properAtlas_descent [FiniteDimensional ℂ E] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M]
    {N : Type uB} [TopologicalSpace N] {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : Atlas F N) (f : MulAction.orbitRel.Quotient G M → N) :
    Hol (properAtlas a G hG).charts c.charts f ↔
      Hol a.charts c.charts (f ∘ Quotient.mk (MulAction.orbitRel G M)) := by
  let _a := a.charts
  have _l : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  exact quotient_hol_iff a isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul hG c f
end Quotients
end ComplexGeometry.Finite
end
