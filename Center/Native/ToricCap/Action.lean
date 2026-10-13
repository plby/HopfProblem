/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Center.Native.ToricCap.Threefold

/-!
# The action of `Λ̄ ≅ ℤ²` and the cap `N₀ = Y_{<1}/Λ̄`

The paper's lattice automorphisms `(y, k) ↦ (y + k B₀ λ, k)` of `N` preserve the fan and act on
`Y` by toric automorphisms `Φ_λ`; in the charts of `Center/Native/ToricCap/Threefold.lean` the
automorphism `Φ_μ` (`μ = B₀ λ ∈ ℤ²`) sends the chart of `σ` identically onto the chart of the
translated cone `shift μ σ`.  It preserves the height and acts on the torus by
`(u₀, u₁, t) ↦ (u₀ t^{μ₁}, u₁ t^{μ₂}, t)`.

On the tube `Y_{<1} = {|t| < 1}` the action is properly discontinuous
(`instProperlyDiscontinuousSMul`).  The proof is the tropical estimate of the paper: a compact
set lies in finitely many chart balls `‖x‖ ≤ c` and has height `≤ ε < 1`; if `μ • chart σ x` and
`chart σ' x'` are both in such balls, a nearby torus point `u` (the torus is dense) has
logarithmic coordinates `ρ = -log|u|` with `ρ = ∑ᵢ βᵢ vᵢ^{shift μ σ} = ∑ⱼ β'ⱼ vⱼ^{σ'}`,
`βᵢ, β'ⱼ > -log(2c)` and height `ρ₂ > -log ε' > 0`; since the ray coordinates of a triangle lie in
`{a, a+1}`, comparing the two expansions bounds `|a + μ₁ - a'|` by `1 + 6 log(2c)/(-log ε')`.

The cap is the orbit space `Cap = Y_{<1}/Λ̄`: Hausdorff (Mathlib's criterion for properly
discontinuous actions on locally compact Hausdorff spaces) and second countable, with the
continuous height `capHeight : Cap → ℂ`.

Everything in this module is proved.
-/

open Topology Filter Set

noncomputable section

namespace Center.Native.ToricCap

/-! ## The action on `Y` -/

/-- The translation `Φ_μ` of `Y`: the chart of `σ` goes identically to the chart of
`shift μ σ`. -/
def deckAct (μ : ℤ × ℤ) : Threefold → Threefold :=
  Quotient.map' (fun p : ChartPt => (shift μ p.1, p.2)) fun p q h =>
    (chartInv_shift_eq_iff μ p.1 q.1 p.2 q.2).mpr h

theorem deckAct_chart (μ : ℤ × ℤ) (σ : Tri) (x : Fin 3 → ℂ) :
    deckAct μ (chart σ x) = chart (shift μ σ) x := rfl

theorem continuous_deckAct (μ : ℤ × ℤ) : Continuous (deckAct μ) := by
  have h : Continuous fun p : ChartPt => (shift μ p.1, p.2) :=
    ((continuous_of_discreteTopology (f := shift μ)).comp continuous_fst).prodMk continuous_snd
  exact h.quotient_map' _

theorem deckAct_zero (y : Threefold) : deckAct 0 y = y := by
  induction y using Threefold.ind with
  | h σ x => rw [deckAct_chart, shift_zero]

theorem deckAct_add (μ ν : ℤ × ℤ) (y : Threefold) : deckAct μ (deckAct ν y) = deckAct (ν + μ) y := by
  induction y using Threefold.ind with
  | h σ x => rw [deckAct_chart, deckAct_chart, deckAct_chart, shift_add]

theorem height_deckAct (μ : ℤ × ℤ) (y : Threefold) : height (deckAct μ y) = height y := by
  induction y using Threefold.ind with
  | h σ x => rw [deckAct_chart, height_chart, height_chart]

/-- The group `Λ̄ ≅ ℤ²`, written multiplicatively for Mathlib's orbit spaces. -/
abbrev Deck := Multiplicative (ℤ × ℤ)

instance : MulAction Deck Threefold where
  smul g y := deckAct g.toAdd y
  one_smul y := deckAct_zero y
  mul_smul g h y := by
    show deckAct (g.toAdd + h.toAdd) y = deckAct g.toAdd (deckAct h.toAdd y)
    rw [deckAct_add, add_comm]

theorem deck_smul_def (g : Deck) (y : Threefold) : g • y = deckAct g.toAdd y := rfl

theorem deck_smul_chart (g : Deck) (σ : Tri) (x : Fin 3 → ℂ) :
    g • chart σ x = chart (shift g.toAdd σ) x := rfl

instance : ContinuousConstSMul Deck Threefold := ⟨fun g => continuous_deckAct g.toAdd⟩

theorem height_deck_smul (g : Deck) (y : Threefold) : height (g • y) = height y :=
  height_deckAct _ y

/-- The twist of the torus coordinates by `Φ_μ`: `(u₀, u₁, t) ↦ (u₀ t^{μ₁}, u₁ t^{μ₂}, t)`. -/
def twist (μ : ℤ × ℤ) (u : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 0 * u 2 ^ μ.1, u 1 * u 2 ^ μ.2, u 2]

theorem twist_ne_zero {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (μ : ℤ × ℤ) (k : Fin 3) :
    twist μ u k ≠ 0 := by
  fin_cases k <;> simp [twist, hu, zpow_ne_zero]

theorem monomial_twist {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (μ : ℤ × ℤ) (m : M) :
    monomial (twist μ u) m = monomial u (dualShift μ m) := by
  simp only [monomial, twist, dualShift, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, zpow_add₀ (hu 2), zpow_add₀ (hu 2),
    mul_comm μ.1 (m 0), mul_comm μ.2 (m 1)]
  ring

/-- The action on the torus is the twist. -/
theorem deckAct_torusMk (μ : ℤ × ℤ) {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) :
    deckAct μ (torusMk u) = torusMk (twist μ u) := by
  rw [torusMk, deckAct_chart, torusMk_eq_chart (shift μ baseCone) (twist_ne_zero hu μ)]
  congr 1
  funext i
  rw [dual_shift, monomial_twist hu]
  have := dualShift_neg_dualShift (-μ) (dual baseCone i)
  rw [neg_neg] at this
  rw [this]

/-! ## The tube `Y_{<1}` -/

/-- The tube `{|t| < 1}` as a subset of `Y`. -/
def tubeSet : Set Threefold := {y | ‖height y‖ < 1}

theorem isOpen_tubeSet : IsOpen tubeSet := isOpen_lt (continuous_height.norm) continuous_const

/-- The tube `Y_{<1} = {|t| < 1}` on which the action is free and properly discontinuous. -/
def Tube : Type := tubeSet

instance : TopologicalSpace Tube := inferInstanceAs (TopologicalSpace tubeSet)

instance : T2Space Tube := inferInstanceAs (T2Space tubeSet)

instance : SecondCountableTopology Tube := inferInstanceAs (SecondCountableTopology tubeSet)

instance : LocallyCompactSpace Tube := isOpen_tubeSet.locallyCompactSpace

theorem Tube.height_lt (y : Tube) : ‖height y.1‖ < 1 := y.2

instance : MulAction Deck Tube where
  smul g y := ⟨g • y.1, by show ‖height (g • y.1)‖ < 1; rw [height_deck_smul]; exact y.2⟩
  one_smul y := Subtype.ext (one_smul Deck y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

theorem tube_smul_val (g : Deck) (y : Tube) : (g • y).1 = g • y.1 := rfl

instance : ContinuousConstSMul Deck Tube :=
  ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-- The height of a point of the tube. -/
def tubeHeight (y : Tube) : ℂ := height y.1

theorem continuous_tubeHeight : Continuous tubeHeight := continuous_height.comp continuous_subtype_val

theorem tubeHeight_smul (g : Deck) (y : Tube) : tubeHeight (g • y) = tubeHeight y :=
  height_deck_smul g y.1

/-! ## The tropical estimate -/

/-- The logarithmic coordinates `-log|u|` of a torus point are expanded in the rays of any
chart containing it: `-log|torusCoord (σ, x) k| = ∑ᵢ (ray σ i)ₖ · (-log|xᵢ|)`. -/
theorem neg_log_norm_torusCoord (σ : Tri) {x : Fin 3 → ℂ} (hx : ∀ i, x i ≠ 0) (k : Fin 3) :
    -Real.log ‖torusCoord (σ, x) k‖ = ∑ i, (ray σ i k : ℝ) * (-Real.log ‖x i‖) := by
  rw [torusCoord_apply, norm_prod, Real.log_prod fun i _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (hx i))]
  simp only [norm_zpow, Real.log_zpow]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The real estimate behind proper discontinuity: two expansions of the same vector in two
unit triangles, with coefficients bounded below by `-δ` and total height `h ≥ h₀ > 0`, have
first vertex coordinates at distance `≤ 1 + 6δ/h₀`. -/
theorem triangle_bound {β β' : Fin 3 → ℝ} {δ h₀ : ℝ} (hδ : 0 ≤ δ) (hh₀ : 0 < h₀)
    (hβ : ∀ i, -δ ≤ β i) (hβ' : ∀ i, -δ ≤ β' i) (hsum : ∑ i, β i = ∑ i, β' i)
    (hh : h₀ ≤ ∑ i, β i) {A A' : ℝ} {v v' : Fin 3 → ℝ} (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hv' : ∀ i, 0 ≤ v' i ∧ v' i ≤ 1)
    (heq : ∑ i, (A + v i) * β i = ∑ i, (A' + v' i) * β' i) : |A - A'| ≤ 1 + 6 * δ / h₀ := by
  have hpos : 0 < ∑ i, β i := lt_of_lt_of_le hh₀ hh
  -- the mixed sums `∑ vᵢ βᵢ` lie in `[-3δ, h + 3δ]`
  have hmix : ∀ (β : Fin 3 → ℝ) (v : Fin 3 → ℝ), (∀ i, -δ ≤ β i) → (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      -3 * δ ≤ ∑ i, v i * β i ∧ ∑ i, v i * β i ≤ ∑ i, β i + 3 * δ := by
    intro β v hβ hv
    have h1 : ∀ i, -δ ≤ v i * β i := fun i => by
      rcases le_or_gt 0 (β i) with h | h
      · nlinarith [hβ i, (hv i).1, (hv i).2]
      · nlinarith [hβ i, (hv i).1, (hv i).2]
    have h2 : ∀ i, v i * β i ≤ β i + δ := fun i => by
      rcases le_or_gt 0 (β i) with h | h
      · nlinarith [hβ i, (hv i).1, (hv i).2]
      · nlinarith [hβ i, (hv i).1, (hv i).2]
    constructor
    · calc -3 * δ = ∑ _i : Fin 3, -δ := by simp
        _ ≤ ∑ i, v i * β i := Finset.sum_le_sum fun i _ => h1 i
    · calc ∑ i, v i * β i ≤ ∑ i, (β i + δ) := Finset.sum_le_sum fun i _ => h2 i
        _ = ∑ i, β i + 3 * δ := by simp [Fin.sum_univ_three]; ring
  obtain ⟨hm1, hm2⟩ := hmix β v hβ hv
  obtain ⟨hm1', hm2'⟩ := hmix β' v' hβ' hv'
  have e1 : ∑ i, (A + v i) * β i = A * ∑ i, β i + ∑ i, v i * β i := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have e2 : ∑ i, (A' + v' i) * β' i = A' * ∑ i, β i + ∑ i, v' i * β' i := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  rw [e1, e2] at heq
  rw [← hsum] at hm2'
  set h := ∑ i, β i
  -- `|A - A'| h ≤ h + 6δ`
  have key : |A - A'| * h ≤ h + 6 * δ := by
    have : |(A - A') * h| ≤ h + 6 * δ := by
      rw [abs_le]; constructor <;> nlinarith
    rwa [abs_mul, abs_of_pos hpos] at this
  calc |A - A'| = |A - A'| * h / h := by field_simp
    _ ≤ (h + 6 * δ) / h := by gcongr
    _ = 1 + 6 * δ / h := by field_simp
    _ ≤ 1 + 6 * δ / h₀ := by gcongr

/-- A chart point `(σ, x)` with `‖x‖ < c` has torus coordinates with logarithmic height
expansion coefficients `> -log c`; this is the data entering the estimate. -/
theorem neg_log_norm_lower {x : Fin 3 → ℂ} {c : ℝ} (hx : ∀ i, x i ≠ 0)
    (hxc : ∀ i, ‖x i‖ < c) (i : Fin 3) : -Real.log c ≤ -Real.log ‖x i‖ := by
  have := Real.log_lt_log (norm_pos_iff.mpr (hx i)) (hxc i)
  linarith

/-- The core estimate: if the translate by `μ` of a chart ball of `σ` meets a chart ball of
`σ'` inside the tube `{|t| < ε'}`, then `μ` is bounded in terms of `σ, σ'`, the radius and
`ε'`. -/
theorem deck_bound {σ σ' : Tri} {c ε' : ℝ} (hc : 1 ≤ c) (hε'0 : 0 < ε') (hε' : ε' < 1)
    {μ : ℤ × ℤ} {y y' : Fin 3 → ℂ} (hy : ∀ i, ‖y i‖ < c) (hy' : ∀ j, ‖y' j‖ < c)
    (hyz : ∀ i, y i ≠ 0) (hyz' : ∀ j, y' j ≠ 0) (hh : ‖height (chart σ' y')‖ < ε')
    (heq : chart (shift μ σ) y = chart σ' y') :
    |((σ.1 + μ.1 - σ'.1 : ℤ) : ℝ)| ≤ 1 + 6 * Real.log c / (-Real.log ε') ∧
    |((σ.2.1 + μ.2 - σ'.2.1 : ℤ) : ℝ)| ≤ 1 + 6 * Real.log c / (-Real.log ε') := by
  -- the common torus point and its two expansions
  have hu : torusCoord (shift μ σ, y) = torusCoord (σ', y') :=
    torusMk_injective (torusCoord_ne_zero hyz) (torusCoord_ne_zero hyz')
      (by rw [← chart_eq_torusMk _ hyz, ← chart_eq_torusMk _ hyz', heq])
  have hexp : ∀ k, ∑ i, (ray (shift μ σ) i k : ℝ) * (-Real.log ‖y i‖) =
      ∑ j, (ray σ' j k : ℝ) * (-Real.log ‖y' j‖) := fun k => by
    rw [← neg_log_norm_torusCoord _ hyz, ← neg_log_norm_torusCoord _ hyz', hu]
  have hβ : ∀ i, -Real.log c ≤ -Real.log ‖y i‖ := neg_log_norm_lower hyz hy
  have hβ' : ∀ j, -Real.log c ≤ -Real.log ‖y' j‖ := neg_log_norm_lower hyz' hy'
  have hδ : 0 ≤ Real.log c := Real.log_nonneg hc
  have hh₀ : 0 < -Real.log ε' := by linarith [Real.log_neg hε'0 hε']
  -- the height expansion
  have hsum : ∑ i, -Real.log ‖y i‖ = ∑ j, -Real.log ‖y' j‖ := by
    have := hexp 2
    simpa only [ray_height, Int.cast_one, one_mul] using this
  have hheight : -Real.log ε' ≤ ∑ i, -Real.log ‖y i‖ := by
    rw [hsum]
    have h1 : ∑ j, -Real.log ‖y' j‖ = -Real.log ‖torusCoord (σ', y') 2‖ := by
      rw [neg_log_norm_torusCoord _ hyz']
      simp only [ray_height, Int.cast_one, one_mul]
    have h2 : ‖torusCoord (σ', y') 2‖ < ε' := by
      have : height (chart σ' y') = torusCoord (σ', y') 2 := by
        rw [chart_eq_torusMk _ hyz', height_torusMk (torusCoord_ne_zero hyz')]
      rwa [this] at hh
    have h3 : 0 < ‖torusCoord (σ', y') 2‖ := norm_pos_iff.mpr (torusCoord_ne_zero hyz' 2)
    rw [h1]
    linarith [Real.log_lt_log h3 h2]
  -- the two coordinates
  constructor
  · have hv : ∀ i, ((ray (shift μ σ) i 0 : ℤ) : ℝ) = ((σ.1 + μ.1 : ℤ) : ℝ) +
        ((ray (shift μ σ) i 0 - (σ.1 + μ.1) : ℤ) : ℝ) := fun i => by push_cast; ring
    have hv' : ∀ j, ((ray σ' j 0 : ℤ) : ℝ) = ((σ'.1 : ℤ) : ℝ) + ((ray σ' j 0 - σ'.1 : ℤ) : ℝ) :=
      fun j => by push_cast; ring
    have heq0 := hexp 0
    simp_rw [hv, hv'] at heq0
    have hb : ∀ i, 0 ≤ ((ray (shift μ σ) i 0 - (σ.1 + μ.1) : ℤ) : ℝ) ∧
        ((ray (shift μ σ) i 0 - (σ.1 + μ.1) : ℤ) : ℝ) ≤ 1 := fun i => by
      have := ray_zero_bounds (shift μ σ) i
      have h2 : (shift μ σ).1 = σ.1 + μ.1 := rfl
      rw [h2] at this
      constructor <;> exact_mod_cast (by omega)
    have hb' : ∀ j, 0 ≤ ((ray σ' j 0 - σ'.1 : ℤ) : ℝ) ∧ ((ray σ' j 0 - σ'.1 : ℤ) : ℝ) ≤ 1 :=
      fun j => by
      have := ray_zero_bounds σ' j
      constructor <;> exact_mod_cast (by omega)
    have := triangle_bound hδ hh₀ hβ hβ' hsum hheight hb hb' heq0
    push_cast at this ⊢
    convert this using 2
  · have hv : ∀ i, ((ray (shift μ σ) i 1 : ℤ) : ℝ) = ((σ.2.1 + μ.2 : ℤ) : ℝ) +
        ((ray (shift μ σ) i 1 - (σ.2.1 + μ.2) : ℤ) : ℝ) := fun i => by push_cast; ring
    have hv' : ∀ j, ((ray σ' j 1 : ℤ) : ℝ) = ((σ'.2.1 : ℤ) : ℝ) + ((ray σ' j 1 - σ'.2.1 : ℤ) : ℝ) :=
      fun j => by push_cast; ring
    have heq1 := hexp 1
    simp_rw [hv, hv'] at heq1
    have hb : ∀ i, 0 ≤ ((ray (shift μ σ) i 1 - (σ.2.1 + μ.2) : ℤ) : ℝ) ∧
        ((ray (shift μ σ) i 1 - (σ.2.1 + μ.2) : ℤ) : ℝ) ≤ 1 := fun i => by
      have := ray_one_bounds (shift μ σ) i
      have h2 : (shift μ σ).2.1 = σ.2.1 + μ.2 := rfl
      rw [h2] at this
      constructor <;> exact_mod_cast (by omega)
    have hb' : ∀ j, 0 ≤ ((ray σ' j 1 - σ'.2.1 : ℤ) : ℝ) ∧ ((ray σ' j 1 - σ'.2.1 : ℤ) : ℝ) ≤ 1 :=
      fun j => by
      have := ray_one_bounds σ' j
      constructor <;> exact_mod_cast (by omega)
    have := triangle_bound hδ hh₀ hβ hβ' hsum hheight hb hb' heq1
    push_cast at this ⊢
    convert this using 2

/-! ## Proper discontinuity -/

/-- The chart ball of radius `c` in the chart of `σ`. -/
def chartBall (σ : Tri) (c : ℝ) : Set Threefold := chart σ '' {x | ∀ i, ‖x i‖ < c}

theorem isOpen_chartBall (σ : Tri) (c : ℝ) : IsOpen (chartBall σ c) := by
  refine isOpenMap_chart σ _ ?_
  have : {x : Fin 3 → ℂ | ∀ i, ‖x i‖ < c} = ⋂ i, {x | ‖x i‖ < c} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

/-- A compact subset of `Y` lies in finitely many chart balls. -/
theorem exists_finite_chartBall_cover {K : Set Threefold} (hK : IsCompact K) :
    ∃ (F : Finset Tri) (c : ℝ), 1 ≤ c ∧ K ⊆ ⋃ σ ∈ F, chartBall σ c := by
  classical
  -- a chart ball around each point
  have hcov : ∀ y ∈ K, ∃ σ : Tri, ∃ r : ℝ, y ∈ chartBall σ r := by
    intro y _
    induction y using Threefold.ind with
    | h σ x =>
    exact ⟨σ, ‖x‖ + 1, x, fun i => lt_of_le_of_lt (norm_le_pi_norm x i) (lt_add_one _), rfl⟩
  choose! σ r hσr using hcov
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun y => chartBall (σ y) (r y)) fun y hy =>
    (isOpen_chartBall _ _).mem_nhds (hσr y hy)
  refine ⟨t.image σ, max 1 ((t.sup fun y => ⌈r y⌉₊ : ℕ) : ℝ), le_max_left _ _, ?_⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hcover hy)
  refine Set.mem_iUnion₂.mpr ⟨σ z, Finset.mem_image_of_mem σ hz, ?_⟩
  obtain ⟨x, hx, rfl⟩ := hyz
  refine ⟨x, fun i => lt_of_lt_of_le (hx i) ?_, rfl⟩
  calc r z ≤ (⌈r z⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((t.sup fun y => ⌈r y⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun y => ⌈r y⌉₊) hz
    _ ≤ max 1 _ := le_max_right _ _

/-- A compact subset of the tube has height bounded by some `ε < 1`. -/
theorem exists_height_bound {K : Set Tube} (hK : IsCompact K) :
    ∃ ε : ℝ, ε < 1 ∧ ∀ y ∈ K, ‖tubeHeight y‖ ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_lt_one, fun y hy => absurd hy (Set.notMem_empty y)⟩
  obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne continuous_tubeHeight.norm.continuousOn
  exact ⟨‖tubeHeight y₀‖, y₀.2, fun y hy => hmax hy⟩

/-- The set of translates `μ` for which a chart ball of `σ`, translated by `μ`, meets a chart ball
of `σ'` inside `{|t| < ε'}` is finite. -/
theorem finite_deck_of_chartBall (σ σ' : Tri) {c ε' : ℝ} (hc : 1 ≤ c) (hε'0 : 0 < ε')
    (hε' : ε' < 1) :
    {μ : ℤ × ℤ | ∃ y : Threefold, ‖height y‖ < ε' ∧ y ∈ deckAct μ '' chartBall σ c ∧
      y ∈ chartBall σ' c}.Finite := by
  set B : ℝ := 1 + 6 * Real.log c / (-Real.log ε')
  refine (Set.Finite.prod (Set.finite_Icc (σ'.1 - σ.1 - ⌈B⌉) (σ'.1 - σ.1 + ⌈B⌉))
    (Set.finite_Icc (σ'.2.1 - σ.2.1 - ⌈B⌉) (σ'.2.1 - σ.2.1 + ⌈B⌉))).subset ?_
  rintro μ ⟨y, hy, ⟨z, hz, rfl⟩, hy'⟩
  -- a torus point in the open intersection
  have hopen : IsOpen ({w : Threefold | ‖height w‖ < ε'} ∩ deckAct μ '' chartBall σ c ∩ chartBall σ' c) :=
    ((isOpen_lt continuous_height.norm continuous_const).inter
      (by
        have : deckAct μ '' chartBall σ c = chartBall (shift μ σ) c := by
          unfold chartBall
          rw [Set.image_image]; rfl
        rw [this]; exact isOpen_chartBall _ _)).inter (isOpen_chartBall _ _)
  obtain ⟨u, hu, ⟨hw, w, hwmem, hw2⟩, x, hx, hx1⟩ :=
    exists_torus_mem hopen (y := deckAct μ z) ⟨⟨hy, ⟨z, hz, rfl⟩⟩, hy'⟩
  obtain ⟨w', hw', rfl⟩ := hwmem
  -- `torusMk u = chart (shift μ σ) w' = chart σ' x` with nonzero coordinates
  rw [deckAct_chart] at hw2
  have hnz : ∀ i, w' i ≠ 0 := by
    rw [← height_chart_ne_zero_iff, hw2, height_torusMk hu]; exact hu 2
  have hnz' : ∀ i, x i ≠ 0 := by
    rw [← height_chart_ne_zero_iff, hx1, height_torusMk hu]; exact hu 2
  have hh : ‖height (chart σ' x)‖ < ε' := by rw [hx1]; exact hw
  obtain ⟨h1, h2⟩ := deck_bound hc hε'0 hε' hw' hx hnz hnz' hh (hw2.trans hx1.symm)
  have hB : ∀ n : ℤ, |(n : ℝ)| ≤ B → -⌈B⌉ ≤ n ∧ n ≤ ⌈B⌉ := fun n hn => by
    have h1 := (abs_le.mp hn).1
    have h2 := (abs_le.mp hn).2
    have h3 := Int.le_ceil B
    constructor
    · have : ((-⌈B⌉ : ℤ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    · have : (n : ℝ) ≤ ((⌈B⌉ : ℤ) : ℝ) := by linarith
      exact_mod_cast this
  obtain ⟨a1, a2⟩ := hB _ h1
  obtain ⟨b1, b2⟩ := hB _ h2
  simp only [Set.mem_prod, Set.mem_Icc]
  omega

/-- The action of `Λ̄` on the tube is properly discontinuous. -/
instance : ProperlyDiscontinuousSMul Deck Tube := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨ε, hε, hKε⟩ := exists_height_bound hK
  obtain ⟨ε₂, hε₂, hLε⟩ := exists_height_bound hL
  set ε' : ℝ := max (max ε ε₂) 0 with hε'def
  have hε'1 : ε' < 1 := by simp [hε'def, hε, hε₂]
  -- enlarge slightly to an open bound
  set ε'' : ℝ := (ε' + 1) / 2
  have hε''0 : 0 < ε'' := by have : 0 ≤ ε' := le_max_right _ _; simp only [ε'']; linarith
  have hε''1 : ε'' < 1 := by simp only [ε'']; linarith
  have hε'ε'' : ε' < ε'' := by simp only [ε'']; linarith
  obtain ⟨F, c, hc, hFK⟩ := exists_finite_chartBall_cover (hK.image continuous_subtype_val)
  obtain ⟨F', c', hc', hFL⟩ := exists_finite_chartBall_cover (hL.image continuous_subtype_val)
  set C := max c c'
  have hC : 1 ≤ C := le_trans hc (le_max_left _ _)
  have hball : ∀ (σ : Tri) (r : ℝ), r ≤ C → chartBall σ r ⊆ chartBall σ C := fun σ r hr => by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, fun i => lt_of_lt_of_le (hx i) hr, rfl⟩
  refine (((F.finite_toSet.prod F'.finite_toSet).biUnion fun p _ =>
    finite_deck_of_chartBall p.1 p.2 hC hε''0 hε''1).image Multiplicative.ofAdd).subset ?_
  intro g hg
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hg
  -- `z ∈ K`, `g • z ∈ L`
  obtain ⟨σ, hσ, hzσ⟩ := Set.mem_iUnion₂.mp (hFK ⟨z, hz, rfl⟩)
  obtain ⟨σ', hσ', hyσ'⟩ := Set.mem_iUnion₂.mp (hFL ⟨g • z, hy, rfl⟩)
  refine ⟨g.toAdd, Set.mem_iUnion₂.mpr ⟨(σ, σ'), ⟨hσ, hσ'⟩, (g • z).1, ?_, ?_,
    hball σ' c' (le_max_right _ _) hyσ'⟩, rfl⟩
  · have := hLε _ hy
    show ‖height (g • z).1‖ < ε''
    calc ‖height (g • z).1‖ = ‖tubeHeight (g • z)‖ := rfl
      _ ≤ ε₂ := this
      _ ≤ ε' := le_trans (le_max_right _ _) (le_max_left _ _)
      _ < ε'' := hε'ε''
  · exact ⟨z.1, hball σ c (le_max_left _ _) hzσ, rfl⟩

/-! ## The cap -/

/-- The toric cusp cap `N₀ = Y_{<1}/Λ̄`. -/
abbrev Cap := MulAction.orbitRel.Quotient Deck Tube

/-- The quotient map of the cap. -/
def capMk : Tube → Cap := Quotient.mk _

theorem continuous_capMk : Continuous capMk := continuous_quotient_mk'

theorem isOpenMap_capMk : IsOpenMap capMk := isOpenMap_quotient_mk'_mul

theorem capMk_surjective : Function.Surjective capMk := Quotient.mk_surjective

theorem capMk_eq_iff (y z : Tube) : capMk y = capMk z ↔ ∃ g : Deck, g • z = y :=
  (Quotient.eq (r := MulAction.orbitRel Deck Tube)).trans
    (MulAction.orbitRel_apply.trans MulAction.mem_orbit_iff)

theorem capMk_smul (g : Deck) (y : Tube) : capMk (g • y) = capMk y :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)

/-- The cap is Hausdorff. -/
instance : T2Space Cap := t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The cap is second countable. -/
instance : SecondCountableTopology Cap := ContinuousConstSMul.secondCountableTopology

/-- The height `t : N₀ → ℂ`. -/
def capHeight : Cap → ℂ :=
  Quotient.lift tubeHeight fun y z hyz => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hyz
    rw [← hg, tubeHeight_smul]

theorem capHeight_capMk (y : Tube) : capHeight (capMk y) = tubeHeight y := rfl

theorem continuous_capHeight : Continuous capHeight := continuous_tubeHeight.quotient_lift _

theorem norm_capHeight_lt_one (p : Cap) : ‖capHeight p‖ < 1 := by
  obtain ⟨y, rfl⟩ := capMk_surjective p
  exact y.2

end Center.Native.ToricCap
