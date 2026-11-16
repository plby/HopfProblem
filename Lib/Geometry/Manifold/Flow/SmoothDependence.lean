/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Geometry.Manifold.Flow.Compact
public import Lib.Geometry.Manifold.Flow.Continuation

/-!
# Smooth local flows and compact continuation

A smooth vector field on a Hausdorff, second-countable manifold has, near every point, a jointly
smooth local flow consisting of integral curves and inverted by the backward flow. An integral
curve on an open interval `(a, b)` which stays in a compact set extends beyond `b`.
-/

public noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace ComplexGeometry.CuspFilling

universe u v

/-- A smooth vector field has a jointly smooth local flow near every point. -/
theorem smooth_local_flow {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (V : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hV : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) M))) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ Φ : M × ℝ → M,
      ContMDiffOn (𝓘(ℝ,E).prod 𝓘(ℝ)) 𝓘(ℝ,E) ∞ Φ (U ×ˢ Set.Ioo (-ε) ε) ∧
      (∀ x ∈ U, Φ (x,0)=x ∧ IsMIntegralCurveOn (fun t => Φ (x,t)) V (Set.Ioo (-ε) ε)) ∧
      ∀ x ∈ U, ∀ t ∈ Set.Ioo (-ε) ε, Φ (x,t) ∈ U → Φ (Φ (x,t),-t)=x := by
  obtain ⟨U,hU,hpU,ε,hε,Φ,hΦ,hcurve,-,hinv⟩ := FlowConstruction.exists_smooth_local_flow V hV p
  exact ⟨U,hU,hpU,ε,hε,Φ,hΦ,hcurve,hinv⟩

/-- An integral curve on `(a, b)` staying in a compact set extends to an integral curve on
`(a, b + ε)` for some `ε > 0`. -/
theorem compact_continuation {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (V : (x : M) → TangentSpace 𝓘(ℝ,E) x)
    (hV : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E).tangent) ∞
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E) M)))
    (a b : ℝ) (hab : a < b) (γ : ℝ → M)
    (hγ : IsMIntegralCurveOn γ V (Set.Ioo a b))
    (K : Set M) (hK : IsCompact K) (hstay : Set.MapsTo γ (Set.Ioo a b) K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ' : ℝ → M,
      IsMIntegralCurveOn γ' V (Set.Ioo a (b+ε)) ∧ Set.EqOn γ γ' (Set.Ioo a b) := by
  classical
  set c := (a+b)/2 with hc
  have hac : a < c := by rw [hc]; linarith
  have hcb : c < b := by rw [hc]; linarith
  have hsub : Set.Ico c b ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hac ht.1,ht.2⟩
  obtain ⟨ε,hε,γ₁,hγ₁,heq⟩ := FlowConstruction.compact_trajectory_continuation V hV c b hcb γ
    (hγ.mono hsub) K hK (hstay.mono_left hsub)
  let γ' : ℝ → M := fun t => if t < c then γ t else γ₁ t
  -- an integral curve on a neighbourhood of `t` which agrees with `γ'` near `t`
  have hlocal (g : ℝ → M) (s : Set ℝ) (t : ℝ) (hst : s ∈ 𝓝 t)
      (hg : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) g s t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (g t))))
      (hev : γ' =ᶠ[𝓝 t] g) :
      HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ' (Set.Ioo a (b+ε)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ' t))) := by
    rw [hev.eq_of_nhds]
    exact ((hg.hasMFDerivAt hst).congr_of_eventuallyEq hev).hasMFDerivWithinAt
  refine ⟨ε,hε,γ',fun t ht => ?_,?_⟩
  · by_cases htc : t < c
    · have hev : γ' =ᶠ[𝓝 t] γ := by
        filter_upwards [isOpen_Iio.mem_nhds htc] with s hs
        simp only [γ',if_pos (show s < c from hs)]
      exact hlocal γ _ t (Ioo_mem_nhds ht.1 (lt_trans htc hcb)) (hγ t ⟨ht.1,lt_trans htc hcb⟩) hev
    · have hct : c ≤ t := not_lt.1 htc
      by_cases htb : t < b
      · have hev : γ' =ᶠ[𝓝 t] γ := by
          filter_upwards [Ioo_mem_nhds (lt_of_lt_of_le hac hct) htb] with s hs
          by_cases hsc : s < c
          · simp only [γ',if_pos hsc]
          · simp only [γ',if_neg hsc]
            exact heq ⟨not_lt.1 hsc,hs.2⟩
        exact hlocal γ _ t (Ioo_mem_nhds ht.1 htb) (hγ t ⟨ht.1,htb⟩) hev
      · have hbt : b ≤ t := not_lt.1 htb
        have hev : γ' =ᶠ[𝓝 t] γ₁ := by
          filter_upwards [isOpen_Ioi.mem_nhds (lt_of_lt_of_le hcb hbt)] with s hs
          simp only [γ',if_neg (not_lt.2 (le_of_lt (show c < s from hs)))]
        have hn : Set.Ico c (b+ε) ∈ 𝓝 t :=
          Filter.mem_of_superset (Ioo_mem_nhds (lt_of_lt_of_le hcb hbt) ht.2)
            fun s hs => ⟨le_of_lt hs.1,hs.2⟩
        exact hlocal γ₁ _ t hn (hγ₁ t ⟨hct,ht.2⟩) hev
  · intro t ht
    by_cases htc : t < c
    · simp only [γ',if_pos htc]
    · simp only [γ',if_neg htc]
      exact (heq ⟨not_lt.1 htc,ht.2⟩).symm

end ComplexGeometry.CuspFilling
end
