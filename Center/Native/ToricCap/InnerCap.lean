/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.Collar

/-!
# The inner cap `{|t| ≤ 1/2}/Λ̄` is compact

The quotient triangulation has two triangles, `up(0,0)` and `down(0,0)`, so the compact
polydiscs `K = {|xᵢ| ≤ 1, |x₀x₁x₂| ≤ 1/2}` of their two charts cover the inner cap modulo `Λ̄`
(`isCompact_innerCap`).  The proof is the tropical covering argument of the paper:

* a torus point `u` with `|t| = |u₂| ≤ 1/2` has logarithmic coordinates `ρ = -log|u|` with
  `ρ₂ ≥ log 2 > 0`; the point `(ρ₀, ρ₁)/ρ₂` of the plane lies in the triangle `up(a,b)` or
  `down(a,b)` with `a = ⌊ρ₀/ρ₂⌋`, `b = ⌊ρ₁/ρ₂⌋` according to the fractional parts, and in that
  chart its coordinates `|xᵢ| = e^{-⟨mᵢ, ρ⟩}` are the exponentials of minus the barycentric
  coordinates, so `|xᵢ| ≤ 1` (`exists_chart_mem_polydisc`); translating by `-(a, b)` brings the
  chart to `up(0,0)` or `down(0,0)`;
* the image `C` of the two polydiscs in the cap is compact, hence closed (the cap is
  Hausdorff), contains the torus part of the inner cap by the first step, and the torus part is
  dense in the inner cap (`exists_torus_mem` applied to `{|t| < 1/2}` around a point of the
  central fibre), so `C` is the whole inner cap.

Everything in this module is proved.
-/

open Topology Filter Set

noncomputable section

namespace Center.Native.ToricCap

/-! ## Logarithmic coordinates of a torus point -/

/-- The logarithmic coordinates `-log|uₖ|` of a torus point. -/
def logCoord (u : Fin 3 → ℂ) (k : Fin 3) : ℝ := -Real.log ‖u k‖

theorem norm_monomial {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m : M) :
    ‖monomial u m‖ = Real.exp (-∑ k, (m k : ℝ) * logCoord u k) := by
  unfold monomial logCoord
  rw [norm_prod]
  have : ∀ k, ‖u k ^ m k‖ = Real.exp ((m k : ℝ) * Real.log ‖u k‖) := fun k => by
    rw [norm_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (norm_pos_iff.mpr (hu k)), mul_comm]
  simp_rw [this, ← Real.exp_sum]
  congr 1
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem norm_monomial_le_one_iff {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m : M) :
    ‖monomial u m‖ ≤ 1 ↔ 0 ≤ ∑ k, (m k : ℝ) * logCoord u k := by
  rw [norm_monomial hu, Real.exp_le_one_iff, neg_nonpos]

/-- The polydisc of radius one with height at most `1/2`, in a chart. -/
def polydisc : Set (Fin 3 → ℂ) := {x | (∀ i, ‖x i‖ ≤ 1) ∧ ‖x 0 * x 1 * x 2‖ ≤ 1 / 2}

theorem isCompact_polydisc : IsCompact polydisc := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have hp : polydisc = {x | ∀ i, ‖x i‖ ≤ 1} ∩ {x | ‖x 0 * x 1 * x 2‖ ≤ 1 / 2} := rfl
    rw [hp]
    refine IsClosed.inter ?_ (isClosed_le (f := fun x : Fin 3 → ℂ => ‖x 0 * x 1 * x 2‖)
      (by fun_prop) continuous_const)
    have : {x : Fin 3 → ℂ | ∀ i, ‖x i‖ ≤ 1} = ⋂ i, {x | ‖x i‖ ≤ 1} := by ext; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (continuous_apply i).norm continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact hx.1

/-- A torus point of height `≤ 1/2` lies in the polydisc of the chart of the triangle containing
its tropical point: `chart σ x = torusMk u` with `x ∈ polydisc`. -/
theorem exists_chart_mem_polydisc {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (hu2 : ‖u 2‖ ≤ 1 / 2) :
    ∃ σ : Tri, ∃ x ∈ polydisc, chart σ x = torusMk u := by
  set ρ := logCoord u
  have hh : 0 < ρ 2 := by
    show 0 < -Real.log ‖u 2‖
    have := Real.log_neg (norm_pos_iff.mpr (hu 2)) (by linarith : ‖u 2‖ < 1)
    linarith
  set a : ℤ := ⌊ρ 0 / ρ 2⌋
  set b : ℤ := ⌊ρ 1 / ρ 2⌋
  -- the fractional parts, scaled by the height
  have ha1 : 0 ≤ ρ 0 - a * ρ 2 := by
    have := Int.floor_le (ρ 0 / ρ 2)
    have h2 := (le_div_iff₀ hh).mp this
    linarith
  have ha2 : ρ 0 - a * ρ 2 < ρ 2 := by
    have := Int.lt_floor_add_one (ρ 0 / ρ 2)
    have h2 := (div_lt_iff₀ hh).mp this
    linarith
  have hb1 : 0 ≤ ρ 1 - b * ρ 2 := by
    have := Int.floor_le (ρ 1 / ρ 2)
    have h2 := (le_div_iff₀ hh).mp this
    linarith
  have hb2 : ρ 1 - b * ρ 2 < ρ 2 := by
    have := Int.lt_floor_add_one (ρ 1 / ρ 2)
    have h2 := (div_lt_iff₀ hh).mp this
    linarith
  -- the chart
  obtain ⟨σ, hσ⟩ : ∃ σ : Tri, ∀ i, 0 ≤ ∑ k, ((dual σ i k : ℤ) : ℝ) * ρ k := by
    by_cases hc : ρ 0 - a * ρ 2 + (ρ 1 - b * ρ 2) ≤ ρ 2
    · refine ⟨(a, b, true), fun i => ?_⟩
      fin_cases i <;> simp [dual, Fin.sum_univ_three] <;> nlinarith
    · refine ⟨(a, b, false), fun i => ?_⟩
      fin_cases i <;> simp [dual, Fin.sum_univ_three] <;> nlinarith
  refine ⟨σ, fun i => monomial u (dual σ i), ⟨fun i => ?_, ?_⟩, (torusMk_eq_chart σ hu).symm⟩
  · rw [norm_monomial_le_one_iff hu]
    exact hσ i
  · have : (fun i => monomial u (dual σ i)) 0 * (fun i => monomial u (dual σ i)) 1 *
        (fun i => monomial u (dual σ i)) 2 = height (torusMk u) := by
      rw [torusMk_eq_chart σ hu, height_chart]
    rw [this, height_torusMk hu]
    exact hu2

/-! ## The inner cap -/

/-- The two base cones `up(0,0)` and `down(0,0)`. -/
def baseCones : Set Tri := {(0, 0, true), (0, 0, false)}

/-- The image in the cap of the two polydiscs of the base charts. -/
def innerCore : Set Cap :=
  capMk '' (Subtype.val ⁻¹' (⋃ σ ∈ baseCones, chart σ '' polydisc))

theorem polydisc_subset_tube (σ : Tri) : chart σ '' polydisc ⊆ tubeSet := by
  rintro _ ⟨x, hx, rfl⟩
  show ‖height (chart σ x)‖ < 1
  rw [height_chart]
  linarith [hx.2]

theorem baseCones_finite : baseCones.Finite := (Set.finite_singleton _).insert _

theorem isCompact_innerCore : IsCompact innerCore := by
  refine IsCompact.image ?_ continuous_capMk
  rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
  · exact baseCones_finite.isCompact_biUnion fun σ _ => isCompact_polydisc.image (continuous_chart σ)
  · intro y hy
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.mp hy
    exact ⟨⟨y, polydisc_subset_tube σ hσ⟩, rfl⟩

theorem innerCore_subset : innerCore ⊆ {p | ‖capHeight p‖ ≤ 1 / 2} := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨σ, _, x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
  show ‖capHeight (capMk y)‖ ≤ 1 / 2
  rw [capHeight_capMk, tubeHeight, ← hyx, height_chart]
  exact hx.2

/-- A torus point of the tube with height `≤ 1/2` lies in the inner core. -/
theorem torus_mem_innerCore {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (hu2 : ‖u 2‖ ≤ 1 / 2)
    (hy : torusMk u ∈ tubeSet) : capMk ⟨torusMk u, hy⟩ ∈ innerCore := by
  obtain ⟨σ, x, hx, hσx⟩ := exists_chart_mem_polydisc hu hu2
  -- translate the chart to the base cone
  have hbase : σ = shift (σ.1, σ.2.1) (0, 0, σ.2.2) := eq_shift_base σ
  have hmem : (0, 0, σ.2.2) ∈ baseCones := by
    cases σ.2.2 <;> simp [baseCones]
  have hy' : chart (0, 0, σ.2.2) x ∈ tubeSet := polydisc_subset_tube _ ⟨x, hx, rfl⟩
  have : capMk ⟨torusMk u, hy⟩ = capMk ⟨chart (0, 0, σ.2.2) x, hy'⟩ := by
    rw [← capMk_smul (Multiplicative.ofAdd (σ.1, σ.2.1)) ⟨chart (0, 0, σ.2.2) x, hy'⟩]
    congr 1
    apply Subtype.ext
    show torusMk u = deckAct (σ.1, σ.2.1) (chart (0, 0, σ.2.2) x)
    rw [deckAct_chart, ← hbase, hσx]
  rw [this]
  exact ⟨_, Set.mem_iUnion₂.mpr ⟨_, hmem, ⟨x, hx, rfl⟩⟩, rfl⟩

/-- The inner cap `{|t| ≤ 1/2}` is the image of the two polydiscs. -/
theorem innerCap_eq_innerCore : {p : Cap | ‖capHeight p‖ ≤ 1 / 2} = innerCore := by
  refine Set.Subset.antisymm ?_ innerCore_subset
  intro p hp
  rw [← isCompact_innerCore.isClosed.closure_eq, mem_closure_iff]
  intro U hU hpU
  obtain ⟨y, rfl⟩ := capMk_surjective p
  have hp' : ‖height y.1‖ ≤ 1 / 2 := hp
  have hV : IsOpen (Subtype.val '' (capMk ⁻¹' U) ∩ {z | ‖height z‖ < 1 / 2}) :=
    (isOpen_tubeSet.isOpenMap_subtype_val _ (hU.preimage continuous_capMk)).inter
      (isOpen_lt continuous_height.norm continuous_const)
  by_cases h0 : height y.1 = 0
  · -- a torus point of the tube near `y`
    obtain ⟨u, hu, ⟨z, hz, hzu⟩, hu2⟩ := exists_torus_mem hV (y := y.1)
      ⟨⟨y, hpU, rfl⟩, by show ‖height y.1‖ < 1 / 2; rw [h0, norm_zero]; linarith⟩
    have hu2' : ‖u 2‖ ≤ 1 / 2 := by
      have : ‖height (torusMk u)‖ < 1 / 2 := hu2
      rw [height_torusMk hu] at this
      exact this.le
    refine ⟨capMk z, hz, ?_⟩
    have : z = ⟨torusMk u, hzu ▸ z.2⟩ := Subtype.ext hzu
    rw [this]
    exact torus_mem_innerCore hu hu2' _
  · obtain ⟨u, hu, huy⟩ := exists_torusMk_of_height_ne_zero h0
    have hu2' : ‖u 2‖ ≤ 1 / 2 := by rw [← height_torusMk hu, huy]; exact hp'
    refine ⟨capMk y, hpU, ?_⟩
    have : y = ⟨torusMk u, huy ▸ y.2⟩ := Subtype.ext huy.symm
    rw [this]
    exact torus_mem_innerCore hu hu2' _

/-- **The inner cap is compact.** -/
theorem isCompact_innerCap : IsCompact {p : Cap | ‖capHeight p‖ ≤ 1 / 2} := by
  rw [innerCap_eq_innerCore]; exact isCompact_innerCore

/-- The complement of the open outer half of the collar is compact. -/
theorem isCompact_compl_collar_outer : IsCompact (collar '' {q | 1 / 2 < (q.2 : ℝ)})ᶜ := by
  rw [collar_image_compl]; exact isCompact_innerCap

end Center.Native.ToricCap
