/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Analysis.Meromorphic.Order

/-!
# Holomorphic functions on compact curves and on the sphere

A holomorphic function on a compact connected complex curve is constant, and a bounded
holomorphic function on a punctured disc extends uniquely across the puncture. An entire function
whose reciprocal-coordinate germ at infinity has a pole of order at most `d` is a polynomial of
degree at most `d`; consequently it vanishes identically as soon as its zeros have total
multiplicity greater than `d`.
-/

noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry
universe u

/-- A holomorphic function on a compact connected complex curve is constant. -/
theorem compact_holomorphic_constancy {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ)
    (hf : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f) :
    ∃ c : ℂ, ∀ x, f x = c := by
  let := a.charts
  let := a.manifold
  have hm : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f :=
    (hf : ContMDiff (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f).mdifferentiable
      one_ne_zero
  obtain ⟨v, hv⟩ := hm.exists_eq_const_of_compactSpace
  exact ⟨v, fun x => congrFun hv x⟩

/-- Riemann's removable singularity theorem: a bounded holomorphic function on a punctured disc
extends uniquely to a holomorphic function on the disc. -/
theorem bounded_puncture_extension (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r \ {0}))
    (hb : ∃ M : ℝ, ∀ z ∈ Metric.ball 0 r \ {0}, ‖f z‖ ≤ M) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
      Set.EqOn F f (Metric.ball 0 r \ {0}) ∧
      ∀ F' : ℂ → ℂ, AnalyticOnNhd ℂ F' (Metric.ball 0 r) →
        Set.EqOn F' f (Metric.ball 0 r \ {0}) → Set.EqOn F' F (Metric.ball 0 r) := by
  obtain ⟨M, hM⟩ := hb
  have hbdd : BddAbove (norm ∘ f '' (Metric.ball 0 r \ {0})) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hM z hz
  let F : ℂ → ℂ := Function.update f 0 ((𝓝[{(0 : ℂ)}ᶜ] (0 : ℂ)).limUnder f)
  have hd : DifferentiableOn ℂ F (Metric.ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 hr)
      hf.differentiableOn hbdd
  have hFa : AnalyticOnNhd ℂ F (Metric.ball 0 r) := hd.analyticOnNhd Metric.isOpen_ball
  have hEq : Set.EqOn F f (Metric.ball 0 r \ {0}) := by
    intro z hz
    exact Function.update_of_ne hz.2 _ _
  refine ⟨F, hFa, hEq, ?_⟩
  intro F' hF' hF'eq z hz
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
    have hev : F' =ᶠ[𝓝[≠] (0 : ℂ)] F := by
      have hball : Metric.ball (0 : ℂ) r ∈ 𝓝[≠] (0 : ℂ) :=
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)
      filter_upwards [hball, self_mem_nhdsWithin] with w hw hw0
      rw [hF'eq ⟨hw, hw0⟩, hEq ⟨hw, hw0⟩]
    have h1 := ((hF' 0 h0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    have h2 := ((hFa 0 h0).continuousAt.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    exact tendsto_nhds_unique (h1.congr' hev) h2
  · rw [hF'eq ⟨hz, hz0⟩, hEq ⟨hz, hz0⟩]

/-- Growth at infinity of an entire function from the pole order of its reciprocal-coordinate
germ. -/
private theorem growth_of_pole_order (f : ℂ → ℂ) (d : ℕ)
    (hmer : MeromorphicAt (fun z : ℂ => f z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => f z⁻¹) 0) :
    ∃ R A : ℝ, 0 < R ∧ ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ A * ‖w‖ ^ d := by
  set g : ℂ → ℂ := fun z => f z⁻¹ with hg
  -- a punctured neighbourhood of zero where `‖g z‖ ≤ A * ‖z‖⁻¹ ^ d`
  have hloc : ∃ δ A : ℝ, 0 < δ ∧ ∀ z : ℂ, z ≠ 0 → ‖z‖ < δ → ‖g z‖ ≤ A * ‖z⁻¹‖ ^ d := by
    cases hm : meromorphicOrderAt g 0 with
    | top =>
      have hz := meromorphicOrderAt_eq_top_iff.mp hm
      obtain ⟨U, hU, hUz⟩ := eventually_nhdsWithin_iff.mp hz |> fun h =>
        (Metric.eventually_nhds_iff.mp h)
      refine ⟨U, 0, hU, fun z hz0 hzU => ?_⟩
      rw [hUz (by simpa [dist_zero_right] using hzU) hz0]
      simp
    | coe n =>
      rw [hm] at hord
      have hn : -(d : ℤ) ≤ n := by exact_mod_cast hord
      obtain ⟨h, hh, -, hgh⟩ := (meromorphicOrderAt_eq_int_iff hmer).mp hm
      have hc := hh.continuousAt
      obtain ⟨δ₁, hδ₁, hδ₁h⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
      obtain ⟨δ₂, hδ₂, hδ₂g⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp hgh)
      refine ⟨min (min δ₁ δ₂) 1, ‖h 0‖ + 1, by positivity, fun z hz0 hzδ => ?_⟩
      have hz1 : ‖z‖ < δ₁ := lt_of_lt_of_le hzδ ((min_le_left _ _).trans (min_le_left _ _))
      have hz2 : ‖z‖ < δ₂ := lt_of_lt_of_le hzδ ((min_le_left _ _).trans (min_le_right _ _))
      have hz3 : ‖z‖ ≤ 1 := (lt_of_lt_of_le hzδ (min_le_right _ _)).le
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [hδ₂g (by simpa [dist_zero_right] using hz2) hz0, smul_eq_mul, norm_mul, norm_zpow, sub_zero]
      have hhb : ‖h z‖ ≤ ‖h 0‖ + 1 := by
        have := hδ₁h (by simpa [dist_zero_right] using hz1)
        have h' : ‖h z‖ ≤ ‖h z - h 0‖ + ‖h 0‖ := by
          simpa using norm_le_norm_sub_add (h z) (h 0)
        rw [dist_eq_norm] at this
        linarith
      have hpow : ‖z‖ ^ n ≤ ‖z⁻¹‖ ^ d := by
        rw [norm_inv, ← zpow_natCast, ← zpow_neg_one, ← zpow_mul]
        apply zpow_le_zpow_right_of_le_one₀ hzpos hz3
        simpa using hn
      calc ‖z‖ ^ n * ‖h z‖ ≤ ‖z⁻¹‖ ^ d * (‖h 0‖ + 1) :=
            mul_le_mul hpow hhb (norm_nonneg _) (by positivity)
        _ = (‖h 0‖ + 1) * ‖z⁻¹‖ ^ d := by ring
  obtain ⟨δ, A, hδ, hA⟩ := hloc
  refine ⟨2 / δ, A, by positivity, fun w hw => ?_⟩
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  have hsmall : ‖w⁻¹‖ < δ := by
    rw [norm_inv]
    rw [inv_lt_comm₀ hwpos hδ]
    calc δ⁻¹ < 2 / δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hδ]
      _ ≤ ‖w‖ := hw
  have := hA w⁻¹ (inv_ne_zero hw0) hsmall
  simpa [hg] using this

/-- An entire function whose germ at infinity has a pole of order at most `d` is a polynomial of
degree at most `d`. -/
theorem sphere_pole_budget (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => f z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => f z⁻¹) 0) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, f z = p.eval z := by
  obtain ⟨R, A, hR, hA⟩ := growth_of_pole_order f d hinfty hord
  have hdiff : Differentiable ℂ f := fun z => (hf z (Set.mem_univ z)).differentiableAt
  -- Taylor coefficients beyond `d` vanish by the Cauchy estimates
  have hcoeff : ∀ n, d < n → iteratedDeriv n f 0 = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖iteratedDeriv n f 0‖ := norm_pos_iff.mpr hne
    have hbound : ∀ ρ : ℝ, R ≤ ρ →
        ‖iteratedDeriv n f 0‖ ≤ n.factorial * (A * ρ ^ d) / ρ ^ n := by
      intro ρ hρ
      have hρpos : 0 < ρ := lt_of_lt_of_le hR hρ
      apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρpos
      · exact hdiff.diffContOnCl
      · intro w hw
        have hwn : ‖w‖ = ρ := by simpa using hw
        simpa [hwn] using hA w (hwn ▸ hρ)
    -- the bound tends to zero as `ρ → ∞`
    have htend : Tendsto (fun ρ : ℝ => n.factorial * (A * ρ ^ d) / ρ ^ n) atTop (𝓝 0) := by
      have hk : 0 < n - d := Nat.sub_pos_of_lt hn
      have h1 : Tendsto (fun ρ : ℝ => (ρ ^ (n - d))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk.ne')
      have h2 := h1.const_mul ((n.factorial : ℝ) * A)
      rw [mul_zero] at h2
      apply h2.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      have hρn : ρ ^ n = ρ ^ d * ρ ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hn.le]
      rw [hρn]
      field_simp
    have hev : ∀ᶠ ρ in atTop, ‖iteratedDeriv n f 0‖ ≤ n.factorial * (A * ρ ^ d) / ρ ^ n :=
      eventually_atTop.mpr ⟨R, hbound⟩
    have := ge_of_tendsto htend hev
    linarith
  let p : Polynomial ℂ := ∑ n ∈ Finset.range (d + 1),
    Polynomial.C (iteratedDeriv n f 0 / n.factorial) * Polynomial.X ^ n
  refine ⟨p, ?_, ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  · intro z
    have hs := Complex.hasSum_taylorSeries_of_entire hdiff 0 z
    simp only [smul_eq_mul] at hs
    have hfin : HasSum (fun n => (n.factorial : ℂ)⁻¹ * ((z - 0) ^ n * iteratedDeriv n f 0))
        (∑ n ∈ Finset.range (d + 1),
          (n.factorial : ℂ)⁻¹ * ((z - 0) ^ n * iteratedDeriv n f 0)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [hcoeff n (by simpa using hn), mul_zero, mul_zero]
    have := hs.unique hfin
    rw [this]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring

/-- The analytic order of a nonzero polynomial function at a point is its root multiplicity. -/
private theorem analyticOrderAt_polynomial (p : Polynomial ℂ) (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt (fun w => p.eval w) z = p.rootMultiplicity z := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp z
  have hqz : q.eval z ≠ 0 := by
    intro h
    exact hnd (Polynomial.dvd_iff_isRoot.mpr h)
  apply (AnalyticAt.analyticOrderAt_eq_natCast ((Polynomial.differentiable p).analyticAt z)).mpr
  refine ⟨fun w => q.eval w, (Polynomial.differentiable q).analyticAt z, hqz, Eventually.of_forall fun w => ?_⟩
  conv_lhs => rw [hq]
  simp [smul_eq_mul]

/-- An entire function with a pole of order at most `d` at infinity and finite zeros of total
multiplicity greater than `d` vanishes identically. -/
theorem sphere_zero_obstruction (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f Set.univ)
    (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => f z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => f z⁻¹) 0)
    (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt f z)
    (hm : d < ∑ z ∈ s, m z) : ∀ z, f z = 0 := by
  obtain ⟨p, hpd, hfp⟩ := sphere_pole_budget f hf d hinfty hord
  have hfeq : f = fun w => p.eval w := funext hfp
  by_cases hp : p = 0
  · intro z
    rw [hfp z, hp, Polynomial.eval_zero]
  exfalso
  have hle : ∀ z ∈ s, m z ≤ p.roots.count z := by
    intro z hzs
    have := hz z hzs
    rw [hfeq, analyticOrderAt_polynomial p hp z] at this
    rw [Polynomial.count_roots]
    exact_mod_cast this
  have hsum : ∑ z ∈ s, p.roots.count z ≤ Multiset.card p.roots := by
    classical
    calc ∑ z ∈ s, p.roots.count z ≤ ∑ z ∈ s ∪ p.roots.toFinset, p.roots.count z :=
          Finset.sum_le_sum_of_subset Finset.subset_union_left
      _ = Multiset.card p.roots :=
          Multiset.sum_count_eq_card fun z hz =>
            Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz)
  have := (Finset.sum_le_sum hle).trans (hsum.trans ((Polynomial.card_roots' p).trans hpd))
  omega

end ComplexGeometry

end
