/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Lib.Geometry.Toric.A2.Model

/-!
# Chart transitions of the toric model

Every maximal cone `σ` of the fan of `Y` is unimodular; its dual basis `dualChar σ k` consists
of the characters with `⟨dualChar σ k, ray σ l⟩ = δ_{kl}`.  The chart coordinates of a point of
`chart σ` are the values of the dual characters, and a chart point lies in the chart of a second
cone `τ` as soon as its vanishing rays are rays of `τ`; its coordinates there are the values of
the dual characters of `τ`.  Characters are analytic in the chart coordinates wherever their
exponents on the vanishing coordinates are nonnegative.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace

namespace Geometry.Toric.A2

/-- The dual basis of the rays of a maximal cone. -/
def dualChar (σ : Tri) : Fin 3 → N :=
  if σ.2.2 then ![![-1,-1,1+σ.1+σ.2.1],![1,0,-σ.1],![0,1,-σ.2.1]]
  else ![![0,-1,σ.2.1+1],![-1,0,σ.1+1],![1,1,-σ.1-σ.2.1-1]]

/-- The dual characters pair with the rays as the Kronecker delta. -/
theorem pair_dualChar_ray (σ : Tri) (k l : Fin 3) :
    pair (dualChar σ k) (ray σ l) = if k = l then 1 else 0 := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> fin_cases k <;> fin_cases l <;>
    simp [pair, dualChar, ray, Fin.sum_univ_three] <;> ring

/-- The rays of a maximal cone are pairwise distinct. -/
theorem ray_injective (σ : Tri) : Function.Injective (ray σ) := by
  intro k l h
  have h1 := congrArg (pair (dualChar σ k)) h
  rw [pair_dualChar_ray, pair_dualChar_ray] at h1
  by_contra hkl
  simp [hkl] at h1

/-- Every pairing is the sum over the dual basis: `⟨m, v⟩ = Σ_k ⟨m_k^*, v⟩ ⟨m, v_k⟩`. -/
theorem pair_eq_sum_dual (σ : Tri) (m v : N) :
    pair m v = ∑ k, pair (dualChar σ k) v * pair m (ray σ k) := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> simp [pair, dualChar, ray, Fin.sum_univ_three] <;> ring

/-- The value of a dual character at a chart point is the corresponding coordinate. -/
theorem charValue_dualChar (σ : Tri) (x : C3) (k : Fin 3) :
    charValue (σ,x) (dualChar σ k) = x k := by
  unfold charValue
  simp only [pair_dualChar_ray]
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hl
    rw [if_neg (Ne.symm hl), zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- A chart point whose image lies in a second chart has, there, the coordinates given by the
dual characters of the second cone. -/
theorem eq_of_chart_eq_chart {σ τ : Tri} {x x' : C3} (h : chart σ x = chart τ x') :
    x' = fun k => charValue (σ,x) (dualChar τ k) := by
  have h2 : charValue (σ,x) = charValue (τ,x') := congrArg Prod.snd ((chart_eq_chart_iff _ _ _ _).mp h)
  funext k
  rw [h2, charValue_dualChar]

/-- Equal chart points have the same vanishing rays. -/
theorem zeroRays_eq_of_chart_eq_chart {σ τ : Tri} {x x' : C3} (h : chart σ x = chart τ x') :
    zeroRays (σ,x) = zeroRays (τ,x') :=
  congrArg Prod.fst ((chart_eq_chart_iff _ _ _ _).mp h)

/-- A vanishing coordinate of a chart point lying in a second chart belongs to a ray of the
second cone. -/
theorem exists_ray_eq_of_chart_eq_chart {σ τ : Tri} {x x' : C3} (h : chart σ x = chart τ x')
    (j : Fin 3) (hj : x j = 0) : ∃ k, ray σ j = ray τ k ∧ x' k = 0 := by
  have : ray σ j ∈ zeroRays (σ,x) := ⟨j, hj, rfl⟩
  rw [zeroRays_eq_of_chart_eq_chart h] at this
  obtain ⟨k, hk, hk'⟩ := this
  exact ⟨k, hk'.symm, hk⟩

/-- A product of powers of a fixed element along a unit exponent vector. -/
theorem prod_zpow_ite (a : ℂ) (k₀ : Fin 3) (f : Fin 3 → ℤ) :
    ∏ k, a ^ ((if k₀ = k then (1:ℤ) else 0) * f k) = a ^ f k₀ := by
  rw [Finset.prod_eq_single k₀]
  · simp
  · intro k _ hk
    rw [if_neg (Ne.symm hk), zero_mul, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ k₀) h

/-- **Chart transition.**  If every vanishing coordinate of `x` belongs to a ray of `τ`, then
`chart σ x` lies in the chart of `τ`, with the dual characters of `τ` as coordinates. -/
theorem chart_eq_chart_dual (σ τ : Tri) (x : C3)
    (hx : ∀ j, x j = 0 → ∃ k, ray σ j = ray τ k) :
    chart σ x = chart τ (fun k => charValue (σ,x) (dualChar τ k)) := by
  rw [chart_eq_chart_iff]
  -- for a vanishing coordinate, the exponent vector is a unit vector
  have hunit : ∀ j, x j = 0 → ∃ k₀, ∀ k, pair (dualChar τ k) (ray σ j) = if k₀ = k then 1 else 0 := by
    intro j hj
    obtain ⟨k₀, hk₀⟩ := hx j hj
    refine ⟨k₀, fun k => ?_⟩
    rw [hk₀, pair_dualChar_ray]
    by_cases h : k = k₀
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  unfold chartInv
  refine Prod.ext ?_ ?_
  · show zeroRays (σ,x) = zeroRays (τ,_)
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨k₀, hk₀⟩ := hx j hj
      refine ⟨k₀, ?_, hk₀.symm⟩
      show ∏ l, x l ^ pair (dualChar τ k₀) (ray σ l) = 0
      rw [Finset.prod_eq_zero_iff]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [hk₀, pair_dualChar_ray, if_pos rfl, zpow_one]
      exact hj
    · rintro ⟨k, hk, rfl⟩
      have hk' : ∏ l, x l ^ pair (dualChar τ k) (ray σ l) = 0 := hk
      rw [Finset.prod_eq_zero_iff] at hk'
      obtain ⟨j, _, hj⟩ := hk'
      have hj0 : x j = 0 := by
        by_contra hne
        exact zpow_ne_zero _ hne hj
      have hne : pair (dualChar τ k) (ray σ j) ≠ 0 := by
        intro h0
        rw [h0, zpow_zero] at hj
        exact one_ne_zero hj
      obtain ⟨k₁, hk₁⟩ := hx j hj0
      have : k₁ = k := by
        rw [hk₁, pair_dualChar_ray] at hne
        by_contra hne'
        exact hne (if_neg (Ne.symm hne'))
      subst this
      exact ⟨j, hj0, hk₁⟩
  · show charValue (σ,x) = charValue (τ,_)
    funext m
    unfold charValue
    simp only
    have : ∀ k, (∏ l, x l ^ pair (dualChar τ k) (ray σ l)) ^ pair m (ray τ k) =
        ∏ l, x l ^ (pair (dualChar τ k) (ray σ l) * pair m (ray τ k)) := by
      intro k
      rw [← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun l _ => (zpow_mul _ _ _).symm
    simp only [this]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : x j = 0
    · obtain ⟨k₀, hk₀⟩ := hunit j hj
      simp only [hk₀]
      rw [prod_zpow_ite, pair_eq_sum_dual τ m (ray σ j)]
      simp only [hk₀]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        rw [if_neg (Ne.symm hk), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    · rw [pair_eq_sum_dual τ m (ray σ j), Fin.prod_univ_three, Fin.sum_univ_three,
        zpow_add₀ hj, zpow_add₀ hj]

/-- A coordinate function of `ℂ³` is analytic. -/
theorem analyticAt_coord (j : Fin 3) (x₀ : C3) : AnalyticAt ℂ (fun x : C3 => x j) x₀ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt x₀

/-- A character is analytic in the chart coordinates at every point where its exponents on the
vanishing coordinates are nonnegative. -/
theorem analyticAt_charValue (σ : Tri) (m : N) (x₀ : C3)
    (h : ∀ j, x₀ j = 0 → 0 ≤ pair m (ray σ j)) :
    AnalyticAt ℂ (fun x : C3 => charValue (σ,x) m) x₀ := by
  unfold charValue
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  by_cases hj : x₀ j = 0
  · exact (analyticAt_coord j x₀).zpow_nonneg (h j hj)
  · exact (analyticAt_coord j x₀).zpow (n := pair m (ray σ j)) hj

/-- A character is continuous in the chart coordinates at every point where its exponents on
the vanishing coordinates are nonnegative. -/
theorem continuousAt_charValue (σ : Tri) (m : N) (x₀ : C3)
    (h : ∀ j, x₀ j = 0 → 0 ≤ pair m (ray σ j)) :
    ContinuousAt (fun x : C3 => charValue (σ,x) m) x₀ :=
  (analyticAt_charValue σ m x₀ h).continuousAt

/-- A character with nonnegative exponents on all rays of a cone is continuous on its chart. -/
theorem continuous_charValue (σ : Tri) (m : N) (h : ∀ j, 0 ≤ pair m (ray σ j)) :
    Continuous (fun x : C3 => charValue (σ,x) m) :=
  continuous_iff_continuousAt.mpr fun x₀ => continuousAt_charValue σ m x₀ fun j _ => h j

/-- Multiplicativity: at a chart point, the character of a sum is the product of the
characters, provided both have nonnegative exponents on the vanishing coordinates. -/
theorem charValue_add (p : Tri × C3) (m m' : N)
    (h : ∀ j, p.2 j = 0 → 0 ≤ pair m (ray p.1 j) ∧ 0 ≤ pair m' (ray p.1 j)) :
    charValue p (m + m') = charValue p m * charValue p m' := by
  unfold charValue
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hadd : pair (m + m') (ray p.1 j) = pair m (ray p.1 j) + pair m' (ray p.1 j) := by
    simp [pair, Finset.sum_add_distrib, add_mul]
  rw [hadd]
  by_cases hj : p.2 j = 0
  · obtain ⟨h1, h2⟩ := h j hj
    lift pair m (ray p.1 j) to ℕ using h1 with a
    lift pair m' (ray p.1 j) to ℕ using h2 with b
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
  · exact zpow_add₀ hj _ _

/-- A character vanishes at a chart point exactly when it has a nonzero exponent on a vanishing
coordinate. -/
theorem charValue_eq_zero_iff (p : Tri × C3) (m : N) :
    charValue p m = 0 ↔ ∃ j, p.2 j = 0 ∧ pair m (ray p.1 j) ≠ 0 := by
  unfold charValue
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    refine ⟨j, ?_, ?_⟩
    · by_contra hne
      exact zpow_ne_zero _ hne hj
    · intro h0
      rw [h0, zpow_zero] at hj
      exact one_ne_zero hj
  · rintro ⟨j, hj, hne⟩
    exact ⟨j, Finset.mem_univ _, by rw [hj, zero_zpow _ hne]⟩

/-! ### Projective character vectors -/

theorem pair_sub (m m' v : N) : pair (m - m') v = pair m v - pair m' v := by
  simp [pair, Finset.sum_sub_distrib, sub_mul]

theorem pair_add (m m' v : N) : pair (m + m') v = pair m v + pair m' v := by
  simp [pair, Finset.sum_add_distrib, add_mul]

/-- The trivial character has value one. -/
theorem charValue_zero (p : Tri × C3) : charValue p 0 = 1 := by
  simp [charValue, pair]

/-- An index whose character is minimal on every ray of a set. -/
def IsMinIndex {r : ℕ} (A : Fin (r+1) → N) (Z : Set N) (κ : Fin (r+1)) : Prop :=
  ∀ v ∈ Z, ∀ j, pair (A κ) v ≤ pair (A j) v

/-- The character vector `(χ^{A j - A κ})_j` of a chart point, normalized at the index `κ`. -/
def projChar {r : ℕ} (A : Fin (r+1) → N) (κ : Fin (r+1)) (p : Tri × C3) : Fin (r+1) → ℂ :=
  fun j => charValue p (A j - A κ)

theorem projChar_self {r : ℕ} (A : Fin (r+1) → N) (κ : Fin (r+1)) (p : Tri × C3) :
    projChar A κ p κ = 1 := by
  simp [projChar, charValue_zero]

theorem projChar_ne_zero {r : ℕ} (A : Fin (r+1) → N) (κ : Fin (r+1)) (p : Tri × C3) :
    projChar A κ p ≠ 0 := by
  intro h
  have := congrFun h κ
  rw [projChar_self] at this
  exact one_ne_zero this

/-- Normalizations at two minimal indices give proportional character vectors. -/
theorem projChar_cross {r : ℕ} (A : Fin (r+1) → N) (p : Tri × C3) {κ κ' : Fin (r+1)}
    (hκ : IsMinIndex A (zeroRays p) κ) (hκ' : IsMinIndex A (zeroRays p) κ') (a b : Fin (r+1)) :
    projChar A κ p a * projChar A κ' p b = projChar A κ p b * projChar A κ' p a := by
  unfold projChar
  have hnn : ∀ (c : Fin (r+1)) {μ : Fin (r+1)}, IsMinIndex A (zeroRays p) μ →
      ∀ l, p.2 l = 0 → 0 ≤ pair (A c - A μ) (ray p.1 l) := by
    intro c μ hμ l hl
    rw [pair_sub, sub_nonneg]
    exact hμ _ ⟨l, hl, rfl⟩ c
  rw [← charValue_add p _ _ fun l hl => ⟨hnn a hκ l hl, hnn b hκ' l hl⟩,
    ← charValue_add p _ _ fun l hl => ⟨hnn b hκ l hl, hnn a hκ' l hl⟩]
  congr 1
  abel

/-- At a minimal normalization, an entry of the character vector vanishes exactly when its
character is not minimal on the vanishing rays. -/
theorem projChar_eq_zero_iff {r : ℕ} (A : Fin (r+1) → N) (p : Tri × C3) {κ : Fin (r+1)}
    (hκ : IsMinIndex A (zeroRays p) κ) (j : Fin (r+1)) :
    projChar A κ p j = 0 ↔ ¬ IsMinIndex A (zeroRays p) j := by
  unfold projChar
  rw [charValue_eq_zero_iff]
  constructor
  · rintro ⟨l, hl, hne⟩ hj
    apply hne
    rw [pair_sub]
    have h1 := hκ _ ⟨l, hl, rfl⟩ j
    have h2 := hj _ ⟨l, hl, rfl⟩ κ
    omega
  · intro hj
    unfold IsMinIndex at hj
    push Not at hj
    obtain ⟨v, ⟨l, hl, rfl⟩, j', hj'⟩ := hj
    refine ⟨l, hl, ?_⟩
    rw [pair_sub]
    have h1 := hκ _ ⟨l, hl, rfl⟩ j'
    omega

/-- A character vector normalized at an index minimal on all rays of the cone is continuous on
the chart. -/
theorem continuous_projChar {r : ℕ} (A : Fin (r+1) → N) (σ : Tri) {κ : Fin (r+1)}
    (hκ : ∀ l j, pair (A κ) (ray σ l) ≤ pair (A j) (ray σ l)) :
    Continuous fun x : C3 => projChar A κ (σ,x) := by
  refine continuous_pi fun j => ?_
  refine continuous_charValue σ _ fun l => ?_
  rw [pair_sub, sub_nonneg]
  exact hκ l j

/-- A character vector normalized at an index minimal on all rays of the cone is analytic on
the chart. -/
theorem analyticAt_projChar {r : ℕ} (A : Fin (r+1) → N) (σ : Tri) {κ : Fin (r+1)}
    (hκ : ∀ l j, pair (A κ) (ray σ l) ≤ pair (A j) (ray σ l)) (x₀ : C3) :
    AnalyticAt ℂ (fun x : C3 => projChar A κ (σ,x)) x₀ := by
  refine AnalyticAt.pi fun j => ?_
  refine analyticAt_charValue σ _ x₀ fun l _ => ?_
  rw [pair_sub, sub_nonneg]
  exact hκ l j

/-- Products of normalized characters with equal total exponent agree. -/
theorem charValue_mul_charValue_eq {r r' : ℕ} (A : Fin (r+1) → N) (A' : Fin (r'+1) → N)
    (p : Tri × C3) {κ : Fin (r+1)} {κ' : Fin (r'+1)} (hκ : IsMinIndex A (zeroRays p) κ)
    (hκ' : IsMinIndex A' (zeroRays p) κ') (a c : Fin (r+1)) (b d : Fin (r'+1))
    (h : A a + A' b = A c + A' d) :
    charValue p (A a - A κ) * charValue p (A' b - A' κ') =
      charValue p (A c - A κ) * charValue p (A' d - A' κ') := by
  have hnn : ∀ {r'' : ℕ} (B : Fin (r''+1) → N) (e : Fin (r''+1)) {μ : Fin (r''+1)},
      IsMinIndex B (zeroRays p) μ → ∀ l, p.2 l = 0 → 0 ≤ pair (B e - B μ) (ray p.1 l) := by
    intro r'' B e μ hμ l hl
    rw [pair_sub, sub_nonneg]
    exact hμ _ ⟨l, hl, rfl⟩ e
  rw [← charValue_add p _ _ fun l hl => ⟨hnn A a hκ l hl, hnn A' b hκ' l hl⟩,
    ← charValue_add p _ _ fun l hl => ⟨hnn A c hκ l hl, hnn A' d hκ' l hl⟩]
  congr 1
  calc A a - A κ + (A' b - A' κ') = (A a + A' b) - A κ - A' κ' := by abel
    _ = (A c + A' d) - A κ - A' κ' := by rw [h]
    _ = A c - A κ + (A' d - A' κ') := by abel

end Geometry.Toric.A2
