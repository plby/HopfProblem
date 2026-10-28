/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodQuotient
import Lib.Topology.Covering.Quotient

/-!
# Free proper quotients and change of marking

A group acting freely by biholomorphisms on a finite-dimensional, Hausdorff, locally compact,
second countable complex manifold, with finitely many transporters between any two compact sets,
has a Hausdorff second countable orbit space; the orbit map is a quotient covering and the
quotient carries the complex structure for which the projection is locally biholomorphic.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Pointwise
set_option autoImplicit false
universe u v w a b
namespace ComplexGeometry
section ProperQuotient
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type v} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {G : Type w} [Group G] [MulAction G X]
variable (a : Atlas E X) (hG : ∀ g : G, Hol a.charts a.charts (fun x : X => g • x))
variable (hf : ∀ (g : G) (x : X), g • x = x → g = 1)
variable (hp : ∀ K L : Set X, IsCompact K → IsCompact L → {g : G | (g • K ∩ L).Nonempty}.Finite)
include a hG hf hp in
/-- A free action by biholomorphisms with finitely many transporters between compact sets has a
Hausdorff, second countable orbit space, and the orbit map is a quotient covering map. -/
theorem compact_pair_quotient :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G ∧
      T2Space (MulAction.orbitRel.Quotient G X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient G X) := by
  have _ : ContinuousConstSMul G X := ⟨fun g => by
    let _ := a.charts
    exact (hG g).continuous⟩
  have _ : ProperlyDiscontinuousSMul G X := ⟨fun {K L} hK hL => by
    simpa only [Set.image_smul] using hp K L hK hL⟩
  have _ : IsCancelSMul G X := isCancelSMul_iff_eq_one_of_smul_eq.mpr hf
  exact ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul,
    t2Space_of_properlyDiscontinuousSMul_of_t2Space,
    ContinuousConstSMul.secondCountableTopology⟩

/-- The complex structure on the orbit space of a free action with finitely many transporters
between compact sets. -/
def compactPairQuotientAtlas : Atlas E (MulAction.orbitRel.Quotient G X) :=
  quotientAtlas a (compact_pair_quotient a hG hf hp).1 hG

/-- The orbit map and its local inverses are holomorphic for the quotient structure. -/
theorem compactPairQuotientAtlas_local :
    Hol a.charts (compactPairQuotientAtlas a hG hf hp).charts (Quotient.mk (MulAction.orbitRel G X)) ∧
    ∀ x : X, HolOn (compactPairQuotientAtlas a hG hf hp).charts a.charts
      (CoveringQuotient.localInverse (compact_pair_quotient a hG hf hp).1 x)
      (CoveringQuotient.localInverse (compact_pair_quotient a hG hf hp).1 x).source :=
  quotient_locally_biholomorphic a (compact_pair_quotient a hG hf hp).1 hG
end ProperQuotient
end ComplexGeometry
end
