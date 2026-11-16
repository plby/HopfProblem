/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Manifold.Flow.Continuation

/-!
# Unused uniform-step transport along integral curves

Congruence, concatenation and uniqueness of integral curves, and transport to a fixed time for a
field of linear growth, on a manifold modelled on an arbitrary finite-dimensional real space.
Proved towards a radial lift that was retired before it was finished; nothing uses it.  Moved
here verbatim.
-/

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace RadialTransportScratch
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- A curve agreeing near `t` with an integral curve is an integral curve at `t`. -/
private theorem isMIntegralCurveAt_congr {X : (x : M) → TangentSpace (𝓘(ℝ,E)) x}
    {γ γ' : ℝ → M} {t : ℝ} (h : IsMIntegralCurveAt γ' X t) (he : γ =ᶠ[𝓝 t] γ') :
    IsMIntegralCurveAt γ X t := by
  have key : ∀ (s : ℝ) (z w : M), z = w →
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X w)) →
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X z)) := by
    rintro s z w rfl hd
    exact hd
  have h' : ∀ᶠ s in 𝓝 t, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ' s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ' s))) := h
  filter_upwards [h', he.eventually_nhds] with s hs hes
  have hes' : γ =ᶠ[𝓝 s] γ' := hes
  exact key s _ _ hes'.eq_of_nhds (hs.congr_of_eventuallyEq hes')

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Two integral curves on open intervals which meet at a common time glue to an integral
curve. -/
private theorem isMIntegralCurveOn_concat {X : (x : M) → TangentSpace (𝓘(ℝ,E)) x}
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    {γ₁ γ₂ : ℝ → M} {a b c d s : ℝ} (h₁ : IsMIntegralCurveOn γ₁ X (Ioo a b))
    (h₂ : IsMIntegralCurveOn γ₂ X (Ioo c d)) (hs₁ : s ∈ Ioo a b) (hs₂ : s ∈ Ioo c d)
    (he : γ₁ s = γ₂ s) :
    IsMIntegralCurveOn (fun t => if t ≤ s then γ₁ t else γ₂ t) X (Ioo a d) := by
  apply IsMIntegralCurveAt.isMIntegralCurveOn
  intro t ht
  rcases lt_trichotomy t s with hts | rfl | hts
  · refine isMIntegralCurveAt_congr
      (h₁.isMIntegralCurveAt (Ioo_mem_nhds ht.1 (hts.trans hs₁.2))) ?_
    filter_upwards [Iio_mem_nhds hts] with u hu
    exact if_pos (le_of_lt hu)
  · have h12 : γ₁ =ᶠ[𝓝 t] γ₂ := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      ((hX.of_le (by simp)).contMDiffAt) (h₁.isMIntegralCurveAt (Ioo_mem_nhds hs₁.1 hs₁.2))
      (h₂.isMIntegralCurveAt (Ioo_mem_nhds hs₂.1 hs₂.2)) he
    refine isMIntegralCurveAt_congr (h₁.isMIntegralCurveAt (Ioo_mem_nhds hs₁.1 hs₁.2)) ?_
    filter_upwards [h12] with u hu
    split_ifs
    · rfl
    · exact hu.symm
  · refine isMIntegralCurveAt_congr
      (h₂.isMIntegralCurveAt (Ioo_mem_nhds (hs₂.1.trans hts) ht.2)) ?_
    filter_upwards [Ioi_mem_nhds hts] with u hu
    exact if_neg (not_le.mpr hu)

omit [FiniteDimensional ℝ E] in
/-- Integral curves around `[0, T]` with the same initial point agree on `[0, T]`. -/
private theorem curve_unique {X : (x : M) → TangentSpace (𝓘(ℝ,E)) x}
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    {γ₁ γ₂ : ℝ → M} {η₁ η₂ T : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hT : 0 ≤ T)
    (h₁ : IsMIntegralCurveOn γ₁ X (Ioo (-η₁) (T + η₁)))
    (h₂ : IsMIntegralCurveOn γ₂ X (Ioo (-η₂) (T + η₂))) (he : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  have hη : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hl := min_le_left η₁ η₂
  have hr := min_le_right η₁ η₂
  have hsub₁ : Ioo (-min η₁ η₂) (T + min η₁ η₂) ⊆ Ioo (-η₁) (T + η₁) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub₂ : Ioo (-min η₁ η₂) (T + min η₁ η₂) ⊆ Ioo (-η₂) (T + η₂) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    ⟨by linarith, by linarith⟩ (hX.of_le (by simp)) (h₁.mono hsub₁) (h₂.mono hsub₂) he
  exact fun t ht => heq ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- A function whose derivative along `X` is the constant `c` grows linearly with slope `c` along
integral curves of `X`. -/
private theorem sub_smul_along {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : M → F') (hf : MDifferentiable (𝓘(ℝ,E)) (𝓘(ℝ,F')) f) (c : F')
    {X : (x : M) → TangentSpace (𝓘(ℝ,E)) x}
    (hfX : ∀ x, mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F')) f x (X x) = c)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsMIntegralCurveOn γ X (Ioo a b)) {t s : ℝ}
    (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) : f (γ t) - t • c = f (γ s) - s • c := by
  have hd : ∀ u ∈ Ioo a b, HasDerivAt (fun u => f (γ u) - u • c) 0 u := by
    intro u hu
    have hγu := (hγ u hu).hasMFDerivAt (isOpen_Ioo.mem_nhds hu)
    have hc := ((hf (γ u)).hasMFDerivAt).comp u hγu
    have hc' : HasDerivAt (fun u => f (γ u)) c u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hc
      have key : ∀ (L : E →L[ℝ] F') (v : E), L v = c →
          L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = ContinuousLinearMap.toSpanSingleton ℝ c := by
        intro L v hv
        ext
        simp [hv]
      exact h2.congr_fderiv (key _ _ (hfX _))
    have h3 := hc'.sub ((hasDerivAt_id u).smul_const c)
    convert h3 using 1
    · rfl
    · simp
  refine isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) ?_ ht hs
  intro u hu
  rw [(hd u hu).hasFDerivAt.fderiv]
  ext
  simp

/-- Transport along a smooth field for a fixed time `T`, when the trajectories from `A` stay in a
compact set `K` up to time `T`: near each point of `A` the endpoint is a smooth map. -/
private theorem transport_core (X : (x : M) → TangentSpace (𝓘(ℝ,E)) x)
    (hX : ContMDiff (𝓘(ℝ,E)) (𝓘(ℝ,E)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,E)) M)))
    (K : Set M) (hK : IsCompact K) (A : Set M) (T : ℝ) (hT : 0 ≤ T)
    (htrap : ∀ y ∈ A, ∀ (γ : ℝ → M) (η b : ℝ), 0 < η → γ 0 = y →
      IsMIntegralCurveOn γ X (Ioo (-η) b) → ∀ s ∈ Icc 0 T, s < b → γ s ∈ K)
    (x : M) (hx : x ∈ A) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ X (Ioo (-η) (T + η)) ∧ γ T = Ψ y := by
  choose U hU hpU ε hε F hFs hF _huniq _hinv using
    fun p : M => FlowConstruction.exists_smooth_local_flow X hX p
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (fun x _ => Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  have hN0 : (⋂ p ∈ s, Set.Ioo (-(ε p)) (ε p)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem s).mpr fun p _ => Ioo_mem_nhds (neg_lt_zero.mpr (hε p)) (hε p)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN0
  have hsmall : ∀ p ∈ s, ∀ t : ℝ, 0 ≤ t → t < δ → t < ε p := by
    intro p hp t ht0 ht
    have hb : t ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact ht
    exact (Set.mem_iInter₂.mp (hδsub hb) p hp).2
  set m : ℕ := ⌈T / δ⌉₊ + 1 with hm
  have hm0 : (0:ℝ) < m := by positivity
  set τ : ℝ := T / m with hτ
  have hτ0 : 0 ≤ τ := div_nonneg hT hm0.le
  have hτδ : τ < δ := by
    rw [hτ, div_lt_iff₀ hm0]
    have h1 : T / δ < m := by
      rw [hm]
      push_cast
      linarith [Nat.le_ceil (T / δ)]
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have claim : ∀ k : ℕ, k ≤ m → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,E)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ X (Ioo (-η) ((k:ℝ) * τ + η)) ∧ γ ((k:ℝ) * τ) = Ψ y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨univ, isOpen_univ, mem_univ x, id, contMDiffOn_id, fun y _ => ?_⟩
      refine ⟨fun t => F y (y, t), ε y, hε y, (hF y y (hpU y)).1, ?_, ?_⟩
      · simpa using (hF y y (hpU y)).2
      · simpa using (hF y y (hpU y)).1
    | succ k ih =>
      intro hk
      obtain ⟨N, hN, hxN, Ψ, hΨ, hcurve⟩ := ih (Nat.le_of_succ_le hk)
      have hk0 : (0:ℝ) ≤ (k:ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ0
      have hkT : (k:ℝ) * τ ∈ Icc 0 T := by
        refine ⟨hk0, ?_⟩
        have h1 : (k:ℝ) * τ ≤ m * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hk) hτ0
        rwa [hτ, mul_div_cancel₀ _ hm0.ne'] at h1
      obtain ⟨γx, ηx, hηx, hγx0, hγx, hγxk⟩ := hcurve x hxN
      have hΨK : Ψ x ∈ K := hγxk ▸ htrap x hx γx ηx _ hηx hγx0 hγx _ hkT (by linarith)
      obtain ⟨q, hq, hΨq⟩ := Set.mem_iUnion₂.mp (hs hΨK)
      have hτq : τ < ε q := hsmall q hq τ hτ0 hτδ
      have hεq := hε q
      have hsucc : ((k + 1 : ℕ) : ℝ) * τ = (k:ℝ) * τ + τ := by push_cast; ring
      refine ⟨N ∩ Ψ ⁻¹' U q, hΨ.continuousOn.isOpen_inter_preimage hN (hU q), ⟨hxN, hΨq⟩,
        fun y => F q (Ψ y, τ), ?_, ?_⟩
      · refine (hFs q).comp ((hΨ.mono inter_subset_left).prodMk contMDiffOn_const) ?_
        intro y hy
        exact ⟨hy.2, by linarith, hτq⟩
      · intro y hy
        obtain ⟨γ, η, hη, hγ0, hγ, hγk⟩ := hcurve y hy.1
        have hβ : IsMIntegralCurveOn (fun t => F q (Ψ y, t + -((k:ℝ) * τ))) X
            (Ioo ((k:ℝ) * τ - ε q) ((k:ℝ) * τ + ε q)) := by
          refine ((hF q (Ψ y) hy.2).2.comp_add (-((k:ℝ) * τ))).mono ?_
          intro t ht
          simp only [mem_ofPred_eq, mem_Ioo] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]
        have hjoin := isMIntegralCurveOn_concat hX hγ hβ
          (⟨by linarith, by linarith⟩ : (k:ℝ) * τ ∈ Ioo (-η) ((k:ℝ) * τ + η))
          (⟨by linarith, by linarith⟩ : (k:ℝ) * τ ∈ Ioo ((k:ℝ) * τ - ε q) ((k:ℝ) * τ + ε q))
          (by simp only [add_neg_cancel]; rw [(hF q (Ψ y) hy.2).1, hγk])
        have hl := min_le_left η (ε q - τ)
        have hr := min_le_right η (ε q - τ)
        refine ⟨_, min η (ε q - τ), lt_min hη (by linarith), ?_, hjoin.mono ?_, ?_⟩
        · simp only [if_pos hk0, hγ0]
        · rw [hsucc]
          exact Ioo_subset_Ioo (by linarith) (by linarith)
        · simp only
          rw [hsucc]
          split_ifs with h
          · have hτz : τ = 0 := le_antisymm (by linarith) hτ0
            rw [show (k:ℝ) * τ + τ = (k:ℝ) * τ by rw [hτz, add_zero], hγk, hτz,
              (hF q (Ψ y) hy.2).1]
          · congr 2
            ring
  obtain ⟨N, hN, hxN, Ψ, hΨ, hc⟩ := claim m le_rfl
  have hmT : (m:ℝ) * τ = T := by rw [hτ]; exact mul_div_cancel₀ T hm0.ne'
  simp only [hmT] at hc
  exact ⟨N, hN, hxN, Ψ, hΨ, hc⟩



#print axioms transport_core
#print axioms curve_unique
#print axioms sub_smul_along
end RadialTransportScratch
