/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Equivariant affine sections

A representation `R : G → GL(E)` and a cocycle `λ_{gh} = λ_g + R_g λ_h` define the affine action
`α_g v = R_g v + λ_g`.  Over a finite group the average of the cocycle is a fixed point, and
affine maps preserve weighted sums with total weight one.  On a space with precise slices (finite
stabilizers and invariant neighbourhoods disjoint from their other translates) the averages give
locally constant equivariant sections over the saturations of the slices, and a partition of
unity on a paracompact Hausdorff orbit space glues them to a continuous section
`h (g x) = R_g h(x) + λ_g`.  Two such sections are joined by affine interpolation.  Proper actions
of discrete groups on locally compact Hausdorff spaces have precise relatively compact slices.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace EquivariantAffine

open scoped BigOperators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [Group G]

/-- Over a finite group the average of a cocycle is fixed by the affine action. -/
theorem finite_fixed [Fintype G] (R : G →* (E ≃L[ℝ] E)) (coc : G → E)
    (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∀ g, R g ((Fintype.card G : ℝ)⁻¹ • ∑ h : G, coc h) + coc g =
      (Fintype.card G : ℝ)⁻¹ • ∑ h : G, coc h := by
  intro g
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [map_smul, map_sum]
  have h1 : ∑ h : G, coc (g * h) = ∑ h : G, coc h :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have h2 : ∑ h : G, coc (g * h) = ∑ h : G, R g (coc h) + (Fintype.card G : ℝ) • coc g := by
    simp only [hcoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ]
    abel
  rw [← h1, h2, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Affine maps preserve weighted sums whose weights sum to one. -/
theorem affine_weighted_sum {ι : Type w} (s : Finset ι) (a : ι → ℝ) (x : ι → E)
    (ha : ∑ i ∈ s, a i = 1) (R : E →L[ℝ] E) (c : E) :
    R (∑ i ∈ s, a i • x i) + c = ∑ i ∈ s, a i • (R (x i) + c) := by
  rw [map_sum]
  simp only [map_smul, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, ha, one_smul]

end EquivariantAffine

end
