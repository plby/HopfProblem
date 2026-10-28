/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.GraphNormalization
import Lib.Geometry.Complex.Surface.Quotient
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.Topology.Covering.Quotient
import Lib.Topology.Homotopy.PuncturedPlaneCyclic
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Pushout

/-!
# Quotients and covers of Riemann surfaces

For a discrete group acting properly discontinuously on a Riemann surface: precisely invariant
stabilizer neighbourhoods and their local quotients, separation and countability of the
quotient, and its holomorphic quotient charts.
-/

noncomputable section
universe u v w w' h s t
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

namespace RiemannSurface
open HolomorphicGraph

section N29
variable (G : Type u) (S : Type s) [Group G] [TopologicalSpace S] [MulAction G S]
variable [ContinuousConstSMul G S] [T2Space S] [LocallyCompactSpace S] [ProperlyDiscontinuousSMul G S]

omit [ContinuousConstSMul G S] [T2Space S] [LocallyCompactSpace S] in
/-- A properly discontinuous action has finite stabilizers. -/
private theorem finite_stabilizer (x : S) : Finite (MulAction.stabilizer G x) := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
    (isCompact_singleton (x := x)) (isCompact_singleton (x := x))
  refine (hfin.subset fun g hg => ?_).to_subtype
  have : g • x = x := hg
  simp [Set.image_singleton, this]

/-- Every open neighbourhood of a point contains a precisely invariant neighbourhood of it. -/
theorem invariant_neighborhood (x : S) (O : TopologicalSpace.Opens S) (hx : x ∈ O) :
    ∃ U : StabilizerNeighborhood.Neighborhood G S x, U.domain ≤ O := by
  have := finite_stabilizer G S x
  obtain ⟨U, hxU, hUO, hU⟩ := StabilizerNeighborhood.preciselyInvariant_exists G S x O hx
  refine ⟨StabilizerNeighborhood.symmetrize G S x U hxU hU, fun y hy => hUO ?_⟩
  have hy' : y ∈ (⋂ h : MulAction.stabilizer G x, (fun z : S => h.val • z) '' (U : Set S)) := by
    rw [← StabilizerNeighborhood.symmetrize_domain G S x U hxU hU]
    exact hy
  obtain ⟨z, hz, hzy⟩ := Set.mem_iInter.1 hy' 1
  simp only [OneMemClass.coe_one, one_smul] at hzy
  exact hzy ▸ hz

/-- The local quotient of a precisely invariant neighbourhood by its stabilizer embeds openly in
the orbit space. -/
theorem invariant_local_quotient (x : S) (U : StabilizerNeighborhood.Neighborhood G S x) :
    Topology.IsOpenEmbedding (StabilizerNeighborhood.baseChart G S x U) :=
  StabilizerNeighborhood.baseChart_openEmbedding G S x U

end N29

end RiemannSurface
