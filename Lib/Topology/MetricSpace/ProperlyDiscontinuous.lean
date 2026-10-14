/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib

/-!
# Proper discontinuity from a free open set

A group of isometries of a proper metric space with a nonempty open set `F` whose translates are
pairwise disjoint acts properly discontinuously (`properlyDiscontinuousSMul_of_free_open`): for
`x₀ ∈ F` and `ε` with `B(x₀, ε) ⊆ F` the orbit points `g • x₀` are `ε`-separated, the `g` with
`g • K ∩ L ≠ ∅` send `x₀` into a closed ball, which is compact, and a finite `ε/2`-net of it
injects the set of such `g` (Ratcliffe, Foundations of Hyperbolic Manifolds, §5.3).

(Promoted verbatim from `Center/Native/BaseDiscrete.lean`, 2026-10-14; the namespace
`Center.Native` was dropped.)
-/

open Set Topology

open scoped Pointwise

/-! ## Proper discontinuity from a free open set -/

/-- A group of isometries of a proper metric space with a nonempty open set whose translates are
pairwise disjoint acts properly discontinuously. -/
theorem properlyDiscontinuousSMul_of_free_open {G X : Type*} [Group G] [MetricSpace X]
    [ProperSpace X] [MulAction G X] (hiso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    {F : Set X} (hF : IsOpen F) {x₀ : X} (hx₀ : x₀ ∈ F)
    (hfree : ∀ g : G, g ≠ 1 → Disjoint (g • F) F) : ProperlyDiscontinuousSMul G X := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF x₀ hx₀
  obtain ⟨r₁, hr₁⟩ := hK.isBounded.subset_closedBall x₀
  obtain ⟨r₂, hr₂⟩ := hL.isBounded.subset_closedBall x₀
  set S := {g : G | ((g • ·) '' K ∩ L).Nonempty} with hS
  -- the orbit points of the relevant `g` lie in a closed ball
  have hdist : ∀ g ∈ S, dist (g • x₀) x₀ ≤ r₁ + r₂ := by
    rintro g ⟨_, ⟨x, hxK, rfl⟩, hxL⟩
    calc dist (g • x₀) x₀ ≤ dist (g • x₀) (g • x) + dist (g • x) x₀ := dist_triangle _ _ _
      _ = dist x x₀ + dist (g • x) x₀ := by rw [hiso, dist_comm]
      _ ≤ r₁ + r₂ := add_le_add (hr₁ hxK) (hr₂ hxL)
  -- the orbit points are `ε`-separated
  have hsep : ∀ g g' : G, g ≠ g' → ε ≤ dist (g • x₀) (g' • x₀) := by
    intro g g' hne
    by_contra hlt
    push_neg at hlt
    have hne' : g'⁻¹ * g ≠ 1 := by
      intro h
      exact hne (inv_mul_eq_one.mp h).symm
    have h1 : g'⁻¹ • (g • x₀) ∈ F := by
      apply hball
      rw [Metric.mem_ball, ← hiso g', smul_inv_smul]
      exact hlt
    have h2 : g'⁻¹ • (g • x₀) ∈ (g'⁻¹ * g) • F := by
      rw [mul_smul]
      exact Set.smul_mem_smul_set (Set.smul_mem_smul_set hx₀)
    exact (hfree _ hne').le_bot ⟨h2, h1⟩
  -- a finite `ε/2`-net of the closed ball
  obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall x₀ (r₁ + r₂)).totallyBounded (ε / 2) (by positivity)
  have hnet : ∀ g ∈ S, ∃ y ∈ t, dist (g • x₀) y < ε / 2 := by
    intro g hg
    have := hcover (Metric.mem_closedBall.mpr (hdist g hg))
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using this
  haveI : Nonempty X := ⟨x₀⟩
  choose! y hy using hnet
  refine Set.Finite.of_finite_image (f := y) (htfin.subset ?_) ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact (hy g hg).1
  · intro g hg g' hg' hyy
    by_contra hne
    have := hsep g g' hne
    have h1 := (hy g hg).2
    have h2 := (hy g' hg').2
    rw [hyy] at h1
    linarith [dist_triangle_right (g • x₀) (g' • x₀) (y g')]
