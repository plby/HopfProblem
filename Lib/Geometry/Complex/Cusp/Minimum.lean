/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.Basic

/-! # Minima of functions diverging at punctures of a compact space -/

noncomputable section
set_option autoImplicit false
namespace ComplexGeometry
universe u

/-- A continuous function diverging at the punctures attains its minimum, which determines its positive constant shifts. -/
theorem minimum_of_divergence {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] (D : Set K) (hD : D.Finite) (hDn : D.Nonempty)
    (hX : Dᶜ.Nonempty) (f : {x : K // x ∉ D} → ℝ) (hf : Continuous f)
    (hdiv : ∀ A : ℝ, ∃ V : Set K, IsOpen V ∧ D ⊆ V ∧
      ∀ x : {x : K // x ∉ D}, x.val ∈ V → A < f x) :
    ∃ x : {x : K // x ∉ D}, (∀ y, f x ≤ f y) ∧
      ∀ c : ℂ, (∀ y, 0 < f y + c.im) ↔ -f x < c.im := by
  obtain ⟨x₀, hx₀⟩ := hX
  let x : {x : K // x ∉ D} := ⟨x₀, hx₀⟩
  obtain ⟨V, hV, hDV, hVf⟩ := hdiv (f x)
  have hxV : x.val ∉ V := fun h => (lt_irrefl (f x)) (hVf x h)
  have hcompact : IsCompact (Subtype.val ⁻¹' Vᶜ : Set {x : K // x ∉ D}) := by
    apply Topology.IsInducing.subtypeVal.isCompact_preimage' hV.isClosed_compl.isCompact
    intro y hy
    exact ⟨⟨y, fun h => hy (hDV h)⟩, rfl⟩
  obtain ⟨z, hz, hmin⟩ := hcompact.exists_isMinOn ⟨x, hxV⟩ hf.continuousOn
  have hglobal (y : {x : K // x ∉ D}) : f z ≤ f y := by
    by_cases hy : y.val ∈ V
    · exact (hmin hxV).trans (hVf y hy).le
    · exact hmin hy
  refine ⟨z, hglobal, ?_⟩
  intro c
  constructor
  · intro h
    exact neg_lt_iff_pos_add.mpr (by simpa only [add_comm] using h z)
  · intro h y
    exact (neg_lt_iff_pos_add.mp h).trans_le (by
      simpa only [add_comm] using add_le_add_right (hglobal y) c.im)

end ComplexGeometry
end
