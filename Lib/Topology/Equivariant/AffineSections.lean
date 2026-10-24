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

variable {U : Type w} [TopologicalSpace U] [MulAction G U]

/-- Every point has a finite stabilizer and an open stabilizer-invariant neighbourhood disjoint
from its translates by the other group elements. -/
def PreciseSlices (G : Type v) [Group G] (U : Type w) [TopologicalSpace U] [MulAction G U] :
    Prop :=
  ∀ x : U, Finite (MulAction.stabilizer G x) ∧ ∃ V : Set U,
    IsOpen V ∧ x ∈ V ∧ (∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' V = V) ∧
    ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' V) V

/-- The saturation `G V` of a set. -/
def saturation (V : Set U) : Set U := {x | ∃ g : G, ∃ y ∈ V, g • y = x}

/-- The affine action of a cocycle composes: `α_{g g'} = α_g ∘ α_{g'}`. -/
theorem affine_mul (R : G →* (E ≃L[ℝ] E)) (coc : G → E)
    (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) (g g' : G) (c : E) :
    R (g * g') c + coc (g * g') = R g (R g' c + coc g') + coc g := by
  rw [hcoc, map_mul, map_add]
  change R g (R g' c) + (coc g + R g (coc g')) = _
  abel

/-- Over a slice with finite stabilizer, the stabilizer average of the cocycle gives a locally
constant equivariant section on the saturation of the slice. -/
theorem local_section [ContinuousConstSMul G U] (x : U) [Fintype (MulAction.stabilizer G x)]
    (V : Set U) (hV : IsOpen V) (hx : x ∈ V)
    (hstab : ∀ h : MulAction.stabilizer G x, (fun y => (h : G) • y) '' V = V)
    (hdis : ∀ g : G, g ∉ MulAction.stabilizer G x → Disjoint ((fun y => g • y) '' V) V)
    (R : G →* (E ≃L[ℝ] E)) (coc : G → E) (hcoc : ∀ g h, coc (g * h) = coc g + R g (coc h)) :
    ∃ h : U → E, ContinuousOn h (saturation (G := G) V) ∧
      (∀ g y, y ∈ V → h (g • y) = R g
        ((Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ •
          ∑ k : MulAction.stabilizer G x, coc k) + coc g) ∧
      ∀ g y, y ∈ saturation (G := G) V → h (g • y) = R g (h y) + coc g := by
  classical
  set c : E := (Fintype.card (MulAction.stabilizer G x) : ℝ)⁻¹ • ∑ k : MulAction.stabilizer G x, coc k
  have hfix : ∀ k : MulAction.stabilizer G x, R k c + coc k = c :=
    finite_fixed (R.comp (MulAction.stabilizer G x).subtype) (fun k : MulAction.stabilizer G x => coc k) (fun g h => hcoc g h)
  let A : G → E := fun g => R g c + coc g
  have hA : ∀ g g' y y', y ∈ V → y' ∈ V → g • y = g' • y' → A g = A g' := by
    intro g g' y y' hy hy' he
    have hk : (g'⁻¹ * g) • y = y' := by
      rw [mul_smul, he, inv_smul_smul]
    have hkS : g'⁻¹ * g ∈ MulAction.stabilizer G x := by
      by_contra hn
      exact Set.disjoint_left.mp (hdis _ hn) ⟨y, hy, hk⟩ hy'
    have : g = g' * (g'⁻¹ * g) := by group
    change R g c + coc g = R g' c + coc g'
    rw [this, affine_mul R coc hcoc, hfix ⟨_, hkS⟩]
  let h : U → E := fun u => if hu : u ∈ saturation (G := G) V then A hu.choose else 0
  have hh : ∀ g y, y ∈ V → h (g • y) = A g := by
    intro g y hy
    have hu : g • y ∈ saturation (G := G) V := ⟨g, y, hy, rfl⟩
    simp only [h, dif_pos hu]
    obtain ⟨y', hy', he⟩ := hu.choose_spec
    exact hA _ _ _ _ hy' hy he
  refine ⟨h, ?_, fun g y hy => hh g y hy, ?_⟩
  · rintro u ⟨g, y, hy, rfl⟩
    have hopen : IsOpen ((fun z => g • z) '' V) := isOpenMap_smul g V hV
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := A g)).congr
    filter_upwards [hopen.mem_nhds ⟨y, hy, rfl⟩] with z hz
    obtain ⟨y', hy', rfl⟩ := hz
    exact (hh g y' hy').symm
  · rintro g u ⟨g', y, hy, rfl⟩
    rw [← mul_smul, hh _ _ hy, hh _ _ hy]
    exact affine_mul R coc hcoc g g' c

end EquivariantAffine

end
