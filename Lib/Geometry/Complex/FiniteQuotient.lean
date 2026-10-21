import Lib.Geometry.Complex.Quotient
import Lib.Topology.Covering.FiniteQuotientGeometry

/-!
# Finite free holomorphic quotients

The quotient of a complex manifold by a free holomorphic action of a finite group is a complex
manifold on which the projection is a holomorphic local diffeomorphism with fibres of the order of
the group (`finite_holomorphic_quotient`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Finite free quotients -/

section N14
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {G : Type w} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]

/-- The quotient of a complex manifold by a free holomorphic action of a finite group is a
Hausdorff second-countable complex manifold, the projection is a holomorphic local
diffeomorphism, and every fibre has the order of the group as its number of points. -/
theorem finite_holomorphic_quotient
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) :
    let hq := EquivariantQuotientGeometry.finiteFreeCover G hfree
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold 𝓘(ℂ, E) 1 (MulAction.orbitRel.Quotient G M) ∧
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (Quotient.mk (MulAction.orbitRel G M)) ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧ SecondCountableTopology (MulAction.orbitRel.Quotient G M) ∧
    ∀ y : MulAction.orbitRel.Quotient G M,
      Nat.card {x : M // Quotient.mk (MulAction.orbitRel G M) x = y} = Nat.card G := by
  intro hq
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  obtain ⟨hman, hloc⟩ := quotient_isManifold hq hG
  refine ⟨hman, hloc, EquivariantQuotientGeometry.finiteQuotient_t2 G, ?_,
    EquivariantQuotientGeometry.finiteFreeCover_degree G hfree⟩
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis M
  obtain ⟨hB', hc'⟩ := EquivariantQuotientGeometry.quotient_countable_basis G B hB hBc
  exact hB'.secondCountableTopology hc'
end N14

end ComplexManifold

end
