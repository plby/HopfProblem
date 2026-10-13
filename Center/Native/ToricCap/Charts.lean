/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Center.Native.ToricCap.Fan

/-!
# The affine charts of the toric threefold and their transition maps

For a maximal cone `σ` with rays `v₀, v₁, v₂` and dual basis `m₀, m₁, m₂`, the affine chart
`U_σ = Spec ℂ[σ^∨ ∩ M]` is `ℂ³` with coordinates `xᵢ = χ^{mᵢ}`.  A point `x ∈ ℂ³` of the chart
is the monoid homomorphism `σ^∨ ∩ M → (ℂ, ·)`, `m ↦ ∏ᵢ xᵢ^{⟨m, vᵢ⟩}`; we extend it to all of `M`
by Lean's convention `0^n = 0` for `n < 0` (`charValue`) and record separately which rays the
point "lies on", `zeroRays (σ, x) = {vᵢ | xᵢ = 0}`.  Two chart points represent the same point
of the toric variety exactly when these two invariants agree (`chartInv`): the orbit `O(τ)` of a
point is determined by its zero rays `τ` and its torus coordinate by the values on `τ^⊥ ∩ M`.

The transition map from the chart of `σ'` to the chart of `σ` is the monomial map
`transition σ' σ : x' ↦ (∏ⱼ x'ⱼ^{⟨mᵢ, v'ⱼ⟩})ᵢ`, defined on the open set `Dom σ' σ` of points
whose zero rays are rays of `σ` (the chart of the common face `σ ∩ σ'`).  The main lemma
`chartInv_eq_iff` says: `(σ, x)` and `(σ', x')` have the same invariant iff `x' ∈ Dom σ' σ` and
`x = transition σ' σ x'`.  The transition map is continuous on its domain
(`continuousOn_transition`).

Everything in this module is proved.
-/

open Topology

noncomputable section

namespace Center.Native.ToricCap

/-- A chart point: a maximal cone and coordinates in its chart `ℂ³`. -/
abbrev ChartPt := Tri × (Fin 3 → ℂ)

/-- The value of the character `χ^m` at a chart point, `∏ᵢ xᵢ^{⟨m, vᵢ⟩}` (with `0^n = 0` for
`n < 0`). -/
def charValue (p : ChartPt) (m : M) : ℂ := ∏ i, p.2 i ^ pair m (ray p.1 i)

/-- The rays on which a chart point lies: the rays of its cone whose coordinate vanishes. -/
def zeroRays (p : ChartPt) : Set N := {v | ∃ i, p.2 i = 0 ∧ ray p.1 i = v}

/-- The complete invariant of a chart point: its zero rays and its character values. -/
def chartInv (p : ChartPt) : Set N × (M → ℂ) := (zeroRays p, charValue p)

/-- The domain of the transition map into the chart of `σ`: the points of the chart of `σ'`
whose zero rays are rays of `σ`. -/
def Dom (σ' σ : Tri) : Set (Fin 3 → ℂ) := {x' | ∀ j, x' j = 0 → ∃ i, ray σ i = ray σ' j}

/-- The monomial transition map from the chart of `σ'` to the chart of `σ`. -/
def transition (σ' σ : Tri) (x' : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun i => charValue (σ', x') (dual σ i)

theorem transition_apply (σ' σ : Tri) (x' : Fin 3 → ℂ) (i : Fin 3) :
    transition σ' σ x' i = ∏ j, x' j ^ pair (dual σ i) (ray σ' j) := rfl

/-! ## Elementary facts about the invariants -/

/-- The value of the dual basis character is the coordinate. -/
theorem charValue_dual (p : ChartPt) (i : Fin 3) : charValue p (dual p.1 i) = p.2 i := by
  unfold charValue
  rw [Finset.prod_eq_single i]
  · rw [pair_dual_ray, if_pos rfl, zpow_one]
  · intro j _ hj
    rw [pair_dual_ray, if_neg (Ne.symm hj), zpow_zero]
  · simp

/-- The height character is the product of the three coordinates in every chart. -/
theorem charValue_heightChar (p : ChartPt) : charValue p heightChar = p.2 0 * p.2 1 * p.2 2 := by
  unfold charValue
  simp only [pair_heightChar_ray, zpow_one, Fin.prod_univ_three]

theorem charValue_dualShift (μ : ℤ × ℤ) (σ : Tri) (x : Fin 3 → ℂ) (m : M) :
    charValue (shift μ σ, x) m = charValue (σ, x) (dualShift μ m) := by
  unfold charValue
  simp only [ray_shift, pair_dualShift]

theorem zeroRays_shift (μ : ℤ × ℤ) (σ : Tri) (x : Fin 3 → ℂ) :
    zeroRays (shift μ σ, x) = latticeShift μ '' zeroRays (σ, x) := by
  ext v
  simp only [zeroRays, Set.mem_ofPred_eq, Set.mem_image, ray_shift]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨ray σ i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩

/-- The invariant is equivariant for the translation action, so the action descends. -/
theorem chartInv_shift_eq_iff (μ : ℤ × ℤ) (σ σ' : Tri) (x x' : Fin 3 → ℂ) :
    chartInv (shift μ σ, x) = chartInv (shift μ σ', x') ↔ chartInv (σ, x) = chartInv (σ', x') := by
  simp only [chartInv, Prod.mk.injEq, zeroRays_shift]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Set.image_injective.mpr (latticeShift_injective μ) h1, funext fun m => ?_⟩
    obtain ⟨m', rfl⟩ := dualShift_surjective μ m
    have := congrFun h2 m'
    rwa [charValue_dualShift, charValue_dualShift] at this
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], funext fun m => by rw [charValue_dualShift, charValue_dualShift, h2]⟩

/-! ## Powers with the zero convention -/

theorem zpow_sum₀ {x : ℂ} (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    x ^ (∑ i ∈ s, n i) = ∏ i ∈ s, x ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hx, ih]

/-- The coordinate `xᵢ = 0` exactly when the ray `vᵢ` is a zero ray. -/
theorem ray_mem_zeroRays_iff (σ : Tri) (x : Fin 3 → ℂ) (i : Fin 3) :
    ray σ i ∈ zeroRays (σ, x) ↔ x i = 0 := by
  constructor
  · rintro ⟨k, hk, hki⟩
    rw [ray_injective σ hki] at hk; exact hk
  · intro h; exact ⟨i, h, rfl⟩

/-! ## The transition lemma -/

/-- On the domain, the transition map sends the invariant of `(σ', x')` to that of
`(σ, transition σ' σ x')`: the character values agree. -/
theorem charValue_transition (σ' σ : Tri) {x' : Fin 3 → ℂ} (hx' : x' ∈ Dom σ' σ) (m : M) :
    charValue (σ, transition σ' σ x') m = charValue (σ', x') m := by
  unfold charValue
  simp only [transition_apply]
  -- `∏ᵢ (∏ⱼ x'ⱼ^{aᵢⱼ})^{eᵢ} = ∏ⱼ ∏ᵢ x'ⱼ^{aᵢⱼ eᵢ}`
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pair_eq_sum σ m (ray σ' j)]
  by_cases hj : x' j = 0
  · obtain ⟨k, hk⟩ := hx' j hj
    rw [hj]
    simp_rw [← hk, pair_dual_ray]
    rw [Finset.prod_eq_single k, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · simp
    · intro i _ hik; simp [hik]
    · simp
  · rw [zpow_sum₀ hj]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring_nf

/-- On the domain, the zero rays agree. -/
theorem zeroRays_transition (σ' σ : Tri) {x' : Fin 3 → ℂ} (hx' : x' ∈ Dom σ' σ) :
    zeroRays (σ, transition σ' σ x') = zeroRays (σ', x') := by
  -- `transition x' i = 0 ↔ ∃ j, x' j = 0 ∧ ray σ' j = ray σ i`
  have key : ∀ i, transition σ' σ x' i = 0 ↔ ∃ j, x' j = 0 ∧ ray σ' j = ray σ i := by
    intro i
    rw [transition_apply, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨j, -, hj⟩
      have hj0 : x' j = 0 := eq_zero_of_zpow_eq_zero hj
      obtain ⟨k, hk⟩ := hx' j hj0
      refine ⟨j, hj0, ?_⟩
      rw [hj0, ← hk, pair_dual_ray] at hj
      by_cases hik : i = k
      · rw [hik, hk]
      · rw [if_neg hik, zpow_zero] at hj; exact absurd hj one_ne_zero
    · rintro ⟨j, hj0, hj⟩
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hj0, hj, pair_dual_ray, if_pos rfl, zpow_one]
  ext v
  simp only [zeroRays, Set.mem_ofPred_eq, key]
  constructor
  · rintro ⟨i, ⟨j, hj0, hji⟩, rfl⟩; exact ⟨j, hj0, hji⟩
  · rintro ⟨j, hj0, rfl⟩
    obtain ⟨i, hi⟩ := hx' j hj0
    exact ⟨i, ⟨j, hj0, hi.symm⟩, hi⟩

/-- **The transition lemma.**  Two chart points have the same invariant iff the second lies in
the domain of the transition map to the first chart and the first is its image. -/
theorem chartInv_eq_iff (σ σ' : Tri) (x x' : Fin 3 → ℂ) :
    chartInv (σ, x) = chartInv (σ', x') ↔ x' ∈ Dom σ' σ ∧ x = transition σ' σ x' := by
  constructor
  · intro h
    simp only [chartInv, Prod.mk.injEq] at h
    have hdom : x' ∈ Dom σ' σ := by
      intro j hj
      have : ray σ' j ∈ zeroRays (σ, x) := by rw [h.1]; exact ⟨j, hj, rfl⟩
      obtain ⟨i, _, hi⟩ := this
      exact ⟨i, hi⟩
    refine ⟨hdom, funext fun i => ?_⟩
    calc x i = charValue (σ, x) (dual σ i) := (charValue_dual (σ, x) i).symm
      _ = charValue (σ', x') (dual σ i) := by rw [h.2]
  · rintro ⟨hdom, rfl⟩
    simp only [chartInv, Prod.mk.injEq]
    exact ⟨zeroRays_transition σ' σ hdom, funext (charValue_transition σ' σ hdom)⟩

/-- The invariant determines the coordinates: the chart maps are injective. -/
theorem chartInv_injective_right (σ : Tri) {x x' : Fin 3 → ℂ}
    (h : chartInv (σ, x) = chartInv (σ, x')) : x = x' := by
  funext i
  simp only [chartInv, Prod.mk.injEq] at h
  calc x i = charValue (σ, x) (dual σ i) := (charValue_dual (σ, x) i).symm
    _ = charValue (σ, x') (dual σ i) := by rw [h.2]
    _ = x' i := charValue_dual (σ, x') i

/-! ## Topology of the transition maps -/

/-- The domain of a transition map is open. -/
theorem isOpen_Dom (σ' σ : Tri) : IsOpen (Dom σ' σ) := by
  have : Dom σ' σ = ⋂ j, {x' : Fin 3 → ℂ | x' j = 0 → ∃ i, ray σ i = ray σ' j} := by
    ext x'; simp [Dom]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : ∃ i, ray σ i = ray σ' j
  · have : {x' : Fin 3 → ℂ | x' j = 0 → ∃ i, ray σ i = ray σ' j} = Set.univ := by
      ext x'; simp [hj]
    rw [this]; exact isOpen_univ
  · have : {x' : Fin 3 → ℂ | x' j = 0 → ∃ i, ray σ i = ray σ' j} = {x' | x' j ≠ 0} := by
      ext x'; simp [hj]
    rw [this]; exact isOpen_ne_fun (continuous_apply j) continuous_const

/-- The transition map is continuous on its domain. -/
theorem continuousOn_transition (σ' σ : Tri) : ContinuousOn (transition σ' σ) (Dom σ' σ) := by
  refine continuousOn_pi.mpr fun i => ?_
  simp only [transition_apply]
  refine continuousOn_finsetProd _ fun j _ => ?_
  intro x' hx'
  have hzp : x' j ≠ 0 ∨ 0 ≤ pair (dual σ i) (ray σ' j) := by
    by_cases hj : x' j = 0
    · right
      obtain ⟨k, hk⟩ := hx' j hj
      rw [← hk, pair_dual_ray]
      split_ifs <;> decide
    · exact Or.inl hj
  exact ((continuous_apply j).continuousAt.zpow₀ _ hzp).continuousWithinAt

end Center.Native.ToricCap
