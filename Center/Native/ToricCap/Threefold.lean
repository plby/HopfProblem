/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Center.Native.ToricCap.Charts

/-!
# The toric threefold `Y` of the periodic `A₂` fan

`Y = Y_Σ` is glued from the affine charts `U_σ ≅ ℂ³`, one for each maximal cone `σ` of the fan,
along the monomial transition maps of `Center/Native/ToricCap/Charts.lean`: it is the quotient of
`Tri × ℂ³` by the kernel of the invariant `chartInv` (zero rays and character values), with the
quotient topology.  This module proves the topology of `Y`:

* the quotient map `toric : Tri × ℂ³ → Y` is open, and each chart `chart σ : ℂ³ → Y` is an open
  embedding (`chart_isOpenEmbedding`);
* `Y` is Hausdorff (`instT2Space`): the gluing relation is closed, because for each pair of cones
  it is cut out by polynomial equations — the transition identities with denominators cleared,
  and one equation `χ^{-m}(x) χ^{m}(x') = 1` for a separating character `m` of
  `Center/Native/ToricCap/Fan.lean`, which forbids the coordinates of `σ'` outside `σ` from
  vanishing;
* `Y` is locally compact and second countable;
* the height character is a continuous map `height : Y → ℂ`, equal to `x₀ x₁ x₂` in every chart;
* the dense torus `T = (ℂ^×)³ ⊆ Y` (`torusMk`): the points of `Y` with nonvanishing height, in
  every chart the points with nonvanishing coordinates; every nonempty open set of `Y` contains a
  torus point (`exists_torus_mem`).

Everything in this module is proved.
-/

open Topology Filter Set

noncomputable section

namespace Center.Native.ToricCap

/-- The gluing relation: two chart points represent the same point of `Y` iff they have the
same invariant. -/
def chartRel : Setoid ChartPt := Setoid.ker chartInv

/-- The toric threefold `Y` of the periodic `A₂` fan, with the quotient topology. -/
def Threefold : Type := Quotient chartRel

instance : TopologicalSpace Threefold := instTopologicalSpaceQuotient

/-- The quotient map from the disjoint union of the charts. -/
def toric : ChartPt → Threefold := Quotient.mk chartRel

/-- The chart of the maximal cone `σ`. -/
def chart (σ : Tri) (x : Fin 3 → ℂ) : Threefold := toric (σ, x)

theorem toric_eq_iff (p q : ChartPt) : toric p = toric q ↔ chartInv p = chartInv q :=
  Quotient.eq (r := chartRel)

theorem chart_eq_chart_iff (σ σ' : Tri) (x x' : Fin 3 → ℂ) :
    chart σ x = chart σ' x' ↔ x' ∈ Dom σ' σ ∧ x = transition σ' σ x' := by
  rw [chart, chart, toric_eq_iff, chartInv_eq_iff]

theorem toric_surjective : Function.Surjective toric := Quotient.mk_surjective

theorem continuous_toric : Continuous toric := continuous_quotient_mk'

theorem isQuotientMap_toric : IsQuotientMap toric := isQuotientMap_quotient_mk'

@[elab_as_elim]
theorem Threefold.ind {P : Threefold → Prop} (h : ∀ σ x, P (chart σ x)) (y : Threefold) : P y :=
  Quotient.ind (fun p => h p.1 p.2) y

/-! ## Products with a discrete factor -/

/-- A subset of a product with a discrete first factor is open iff all its slices are. -/
theorem isOpen_prod_discrete_iff {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (S : Set (ι × X)) : IsOpen S ↔ ∀ i, IsOpen (Prod.mk i ⁻¹' S) := by
  constructor
  · intro h i; exact h.preimage (Continuous.prodMk continuous_const continuous_id)
  · intro h
    have : S = ⋃ i, {i} ×ˢ (Prod.mk i ⁻¹' S) := by
      ext ⟨i, x⟩; simp
    rw [this]
    exact isOpen_iUnion fun i => (isOpen_discrete _).prod (h i)

theorem isClosed_prod_discrete_iff {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (S : Set (ι × X)) : IsClosed S ↔ ∀ i, IsClosed (Prod.mk i ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_prod_discrete_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]

/-! ## The quotient map is open; the charts are open embeddings -/

/-- The saturation of an open set is open: the toric quotient map is open. -/
theorem isOpenMap_toric : IsOpenMap toric := by
  intro U hU
  rw [← isQuotientMap_toric.isOpen_preimage, isOpen_prod_discrete_iff]
  intro σ'
  have : Prod.mk σ' ⁻¹' (toric ⁻¹' (toric '' U)) =
      ⋃ σ, Dom σ' σ ∩ transition σ' σ ⁻¹' (Prod.mk σ ⁻¹' U) := by
    ext x'
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨σ, x⟩, hx, hxx'⟩
      rw [toric_eq_iff, chartInv_eq_iff] at hxx'
      exact ⟨σ, hxx'.1, by rw [← hxx'.2]; exact hx⟩
    · rintro ⟨σ, hdom, hx⟩
      exact ⟨(σ, transition σ' σ x'), hx, by rw [toric_eq_iff, chartInv_eq_iff]; exact ⟨hdom, rfl⟩⟩
  rw [this]
  exact isOpen_iUnion fun σ => (continuousOn_transition σ' σ).isOpen_inter_preimage (isOpen_Dom σ' σ)
    (hU.preimage (Continuous.prodMk continuous_const continuous_id))

theorem isOpenQuotientMap_toric : IsOpenQuotientMap toric :=
  ⟨toric_surjective, continuous_toric, isOpenMap_toric⟩

theorem continuous_chart (σ : Tri) : Continuous (chart σ) :=
  continuous_toric.comp (Continuous.prodMk continuous_const continuous_id)

theorem chart_injective (σ : Tri) : Function.Injective (chart σ) := fun _ _ h =>
  chartInv_injective_right σ ((toric_eq_iff _ _).mp h)

theorem isOpenMap_chart (σ : Tri) : IsOpenMap (chart σ) := by
  intro V hV
  have : chart σ '' V = toric '' ({σ} ×ˢ V) := by
    rw [Set.singleton_prod, Set.image_image]; rfl
  rw [this]
  exact isOpenMap_toric _ ((isOpen_discrete _).prod hV)

/-- The chart of a maximal cone is an open embedding `ℂ³ → Y`. -/
theorem chart_isOpenEmbedding (σ : Tri) : IsOpenEmbedding (chart σ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_chart σ) (chart_injective σ)
    (isOpenMap_chart σ)

/-! ## Hausdorffness: the gluing relation is closed -/

/-- The clearing of denominators of the transition identities: the left side. -/
def relLeft (σ' σ : Tri) (i : Fin 3) (q : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  q.1 i * ∏ j, q.2 j ^ max 0 (-pair (dual σ i) (ray σ' j))

/-- The clearing of denominators of the transition identities: the right side. -/
def relRight (σ' σ : Tri) (i : Fin 3) (q : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  ∏ j, q.2 j ^ max 0 (pair (dual σ i) (ray σ' j))

/-- The separating equation `χ^{-m}(x) · χ^{m}(x') = 1`. -/
def relSep (σ' σ : Tri) (m : M) (q : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : ℂ :=
  (∏ i, q.1 i ^ (-pair m (ray σ i))) * ∏ k, q.2 k ^ pair m (ray σ' k)

theorem continuous_relLeft (σ' σ : Tri) (i : Fin 3) : Continuous (relLeft σ' σ i) := by
  unfold relLeft
  refine ((continuous_apply i).comp continuous_fst).mul (continuous_finsetProd _ fun j _ => ?_)
  exact ((continuous_apply j).comp continuous_snd).zpow₀ _ fun _ => Or.inr (le_max_left _ _)

theorem continuous_relRight (σ' σ : Tri) (i : Fin 3) : Continuous (relRight σ' σ i) := by
  unfold relRight
  refine continuous_finsetProd _ fun j _ => ?_
  exact ((continuous_apply j).comp continuous_snd).zpow₀ _ fun _ => Or.inr (le_max_left _ _)

theorem continuous_relSep (σ' σ : Tri) {m : M} (hσ : ∀ i, pair m (ray σ i) ≤ 0)
    (hσ' : ∀ k, 0 ≤ pair m (ray σ' k)) : Continuous (relSep σ' σ m) := by
  unfold relSep
  refine (continuous_finsetProd _ fun i _ => ?_).mul (continuous_finsetProd _ fun k _ => ?_)
  · exact ((continuous_apply i).comp continuous_fst).zpow₀ _ fun _ => Or.inr (by linarith [hσ i])
  · exact ((continuous_apply k).comp continuous_snd).zpow₀ _ fun _ => Or.inr (hσ' k)

/-- A coordinate of `σ'` with a negative transition exponent, or a positive pairing with a
character that is nonpositive on `σ`, belongs to a ray outside `σ`. -/
theorem not_mem_rays_of_pair_neg (σ' σ : Tri) {m : M} (hσ : ∀ i, pair m (ray σ i) ≤ 0) (j : Fin 3)
    (hj : 0 < pair m (ray σ' j)) : ¬ ∃ i, ray σ i = ray σ' j := by
  rintro ⟨i, hi⟩
  have := hσ i
  rw [hi] at this
  omega

theorem not_mem_rays_of_transition_neg (σ' σ : Tri) (i j : Fin 3)
    (hj : pair (dual σ i) (ray σ' j) < 0) : ¬ ∃ k, ray σ k = ray σ' j := by
  rintro ⟨k, hk⟩
  rw [← hk, pair_dual_ray] at hj
  split_ifs at hj <;> omega

/-- The slice of the gluing relation at a pair of cones is the zero locus of the transition
equations and the separating equation. -/
theorem relation_slice_eq (σ' σ : Tri) {m : M} (hσ : ∀ i, pair m (ray σ i) ≤ 0)
    (hσ' : ∀ k, 0 ≤ pair m (ray σ' k)) (hsep : ∀ j, (¬ ∃ i, ray σ i = ray σ' j) → 0 < pair m (ray σ' j)) :
    {q : (Fin 3 → ℂ) × (Fin 3 → ℂ) | q.2 ∈ Dom σ' σ ∧ q.1 = transition σ' σ q.2} =
      {q | ∀ i, relLeft σ' σ i q = relRight σ' σ i q} ∩ {q | relSep σ' σ m q = 1} := by
  ext ⟨x, x'⟩
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hdom, rfl⟩
    -- the nonvanishing of the coordinates outside `σ`
    have hnz : ∀ j, (¬ ∃ i, ray σ i = ray σ' j) → x' j ≠ 0 := fun j hj hx => hj (hdom j hx)
    refine ⟨fun i => ?_, ?_⟩
    · simp only [relLeft, relRight, transition_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : x' j = 0
      · have h0 : 0 ≤ pair (dual σ i) (ray σ' j) := by
          obtain ⟨k, hk⟩ := hdom j hj
          rw [← hk, pair_dual_ray]; split_ifs <;> decide
        rw [max_eq_left (by omega : -pair (dual σ i) (ray σ' j) ≤ 0), max_eq_right h0, zpow_zero, mul_one]
      · rw [← zpow_add₀ hj]; congr 1; omega
    · simp only [relSep]
      have h1 : ∏ i, transition σ' σ x' i ^ (-pair m (ray σ i)) = charValue (σ', x') (-m) := by
        rw [← charValue_transition σ' σ hdom (-m)]
        unfold charValue
        simp only [pair_neg_left]
      rw [h1]
      unfold charValue
      simp only [pair_neg_left, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ => ?_
      by_cases hk : pair m (ray σ' k) = 0
      · rw [hk]; simp
      · have hpos : 0 < pair m (ray σ' k) := lt_of_le_of_ne (hσ' k) (Ne.symm hk)
        have hx' : x' k ≠ 0 := hnz k (not_mem_rays_of_pair_neg σ' σ hσ k hpos)
        rw [← zpow_add₀ hx', neg_add_cancel, zpow_zero]
  · rintro ⟨htr, hs⟩
    -- the separating equation forbids the zeros outside `σ`
    have hdom : x' ∈ Dom σ' σ := by
      intro j hj
      by_contra hcon
      have hpos := hsep j hcon
      have : relSep σ' σ m (x, x') = 0 := by
        simp only [relSep]
        exact mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, zero_zpow _ hpos.ne']))
      rw [this] at hs
      exact zero_ne_one hs
    refine ⟨hdom, funext fun i => ?_⟩
    have hi := htr i
    simp only [relLeft, relRight] at hi
    have hden : ∏ j, x' j ^ max 0 (-pair (dual σ i) (ray σ' j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      by_cases hneg : pair (dual σ i) (ray σ' j) < 0
      · exact zpow_ne_zero _ fun hx => (not_mem_rays_of_transition_neg σ' σ i j hneg) (hdom j hx)
      · rw [max_eq_left (by omega), zpow_zero]; exact one_ne_zero
    rw [transition_apply]
    refine mul_right_cancel₀ hden ?_
    rw [hi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : x' j = 0
    · have h0 : 0 ≤ pair (dual σ i) (ray σ' j) := by
        obtain ⟨k, hk⟩ := hdom j hj
        rw [← hk, pair_dual_ray]; split_ifs <;> decide
      rw [max_eq_left (by omega : -pair (dual σ i) (ray σ' j) ≤ 0), max_eq_right h0, zpow_zero, mul_one]
    · rw [← zpow_add₀ hj]; congr 1; omega

/-- The separating character of a pair of cones: the sum of the separating characters of the
rays of `σ'` outside `σ` (zero if there are none). -/
theorem exists_separating_pair (σ' σ : Tri) :
    ∃ m : M, (∀ i, pair m (ray σ i) ≤ 0) ∧ (∀ k, 0 ≤ pair m (ray σ' k)) ∧
      ∀ j, (¬ ∃ i, ray σ i = ray σ' j) → 0 < pair m (ray σ' j) := by
  classical
  -- choose a separator for each outside ray
  have : ∀ j, ∃ m : M, (¬ ∃ i, ray σ i = ray σ' j) →
      (∀ i, pair m (ray σ i) ≤ 0) ∧ (∀ k, 0 ≤ pair m (ray σ' k)) ∧ 0 < pair m (ray σ' j) := by
    intro j
    by_cases hj : ∃ i, ray σ i = ray σ' j
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨m, hm⟩ := exists_separating σ σ' j (fun i hi => hj ⟨i, hi⟩)
      exact ⟨m, fun _ => hm⟩
  choose ms hms using this
  let out : Finset (Fin 3) := Finset.univ.filter fun j => ¬ ∃ i, ray σ i = ray σ' j
  refine ⟨∑ j ∈ out, ms j, ?_, ?_, ?_⟩
  · intro i
    rw [pair_sum_left]
    exact Finset.sum_nonpos fun j hj => ((hms j (Finset.mem_filter.mp hj).2).1 i)
  · intro k
    rw [pair_sum_left]
    exact Finset.sum_nonneg fun j hj => ((hms j (Finset.mem_filter.mp hj).2).2.1 k)
  · intro j hj
    rw [pair_sum_left]
    have hjout : j ∈ out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    refine lt_of_lt_of_le (hms j hj).2.2 ?_
    exact Finset.single_le_sum (fun l hl => (hms l (Finset.mem_filter.mp hl).2).2.1 j) hjout

/-- The slice of the gluing relation at a pair of cones is closed. -/
theorem isClosed_relation_slice (σ' σ : Tri) :
    IsClosed {q : (Fin 3 → ℂ) × (Fin 3 → ℂ) | q.2 ∈ Dom σ' σ ∧ q.1 = transition σ' σ q.2} := by
  obtain ⟨m, hσ, hσ', hsep⟩ := exists_separating_pair σ' σ
  rw [relation_slice_eq σ' σ hσ hσ' hsep]
  refine IsClosed.inter ?_ (isClosed_eq (continuous_relSep σ' σ hσ hσ') continuous_const)
  have : {q : (Fin 3 → ℂ) × (Fin 3 → ℂ) | ∀ i, relLeft σ' σ i q = relRight σ' σ i q} =
      ⋂ i, {q | relLeft σ' σ i q = relRight σ' σ i q} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_eq (continuous_relLeft σ' σ i) (continuous_relRight σ' σ i)

/-- The gluing relation is closed in `(Tri × ℂ³) × (Tri × ℂ³)`. -/
theorem isClosed_relation : IsClosed {q : ChartPt × ChartPt | toric q.1 = toric q.2} := by
  -- regroup as `(Tri × Tri) × (ℂ³ × ℂ³)` and use the discrete slices
  let e := Homeomorph.prodProdProdComm Tri (Fin 3 → ℂ) Tri (Fin 3 → ℂ)
  have : {q : ChartPt × ChartPt | toric q.1 = toric q.2} =
      e ⁻¹' {r : (Tri × Tri) × ((Fin 3 → ℂ) × (Fin 3 → ℂ)) |
        toric (r.1.1, r.2.1) = toric (r.1.2, r.2.2)} := by
    ext ⟨⟨σ, x⟩, ⟨σ', x'⟩⟩; rfl
  rw [this]
  refine IsClosed.preimage e.continuous ?_
  rw [isClosed_prod_discrete_iff]
  rintro ⟨σ, σ'⟩
  have : Prod.mk (σ, σ') ⁻¹' {r : (Tri × Tri) × ((Fin 3 → ℂ) × (Fin 3 → ℂ)) |
      toric (r.1.1, r.2.1) = toric (r.1.2, r.2.2)} =
      {q : (Fin 3 → ℂ) × (Fin 3 → ℂ) | q.2 ∈ Dom σ' σ ∧ q.1 = transition σ' σ q.2} := by
    ext ⟨x, x'⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact chart_eq_chart_iff σ σ' x x'
  rw [this]
  exact isClosed_relation_slice σ' σ

/-- `Y` is Hausdorff. -/
instance : T2Space Threefold :=
  (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_toric).mpr isClosed_relation

/-! ## Local compactness and second countability -/

instance : LocallyCompactSpace Threefold := by
  refine ⟨fun y n hn => ?_⟩
  induction y using Threefold.ind with
  | h σ x =>
  rw [← (chart_isOpenEmbedding σ).map_nhds_eq, Filter.mem_map] at hn
  obtain ⟨s, hs, hsn, hsc⟩ := LocallyCompactSpace.local_compact_nhds x _ hn
  exact ⟨chart σ '' s, (isOpenMap_chart σ).image_mem_nhds hs, Set.image_subset_iff.mpr hsn,
    hsc.image (continuous_chart σ)⟩

instance : SecondCountableTopology Threefold :=
  isQuotientMap_toric.secondCountableTopology isOpenMap_toric

/-! ## The height map -/

/-- The height character `t : Y → ℂ`. -/
def height : Threefold → ℂ :=
  Quotient.lift (fun p : ChartPt => charValue p heightChar) fun p q hpq => by
    have h : chartInv p = chartInv q := hpq
    simp only [chartInv, Prod.mk.injEq] at h
    rw [h.2]

theorem height_chart (σ : Tri) (x : Fin 3 → ℂ) : height (chart σ x) = x 0 * x 1 * x 2 :=
  charValue_heightChar (σ, x)

theorem continuous_height : Continuous height := by
  refine continuous_quot_lift _ ?_
  have : (fun p : ChartPt => charValue p heightChar) = fun p => p.2 0 * p.2 1 * p.2 2 :=
    funext charValue_heightChar
  rw [this]
  fun_prop

theorem height_chart_ne_zero_iff (σ : Tri) (x : Fin 3 → ℂ) :
    height (chart σ x) ≠ 0 ↔ ∀ i, x i ≠ 0 := by
  rw [height_chart]
  constructor
  · intro h i
    fin_cases i
    · exact left_ne_zero_of_mul (left_ne_zero_of_mul h)
    · exact right_ne_zero_of_mul (left_ne_zero_of_mul h)
    · exact right_ne_zero_of_mul h
  · intro h
    exact mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)

/-! ## The dense torus -/

/-- The Laurent monomial `u^m = ∏ₖ uₖ^{mₖ}`. -/
def monomial (u : Fin 3 → ℂ) (m : M) : ℂ := ∏ k, u k ^ m k

theorem monomial_ne_zero {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m : M) : monomial u m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hu k)

theorem monomial_add {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m m' : M) :
    monomial u (m + m') = monomial u m * monomial u m' := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by rw [Pi.add_apply, zpow_add₀ (hu k)]

theorem monomial_zsmul (u : Fin 3 → ℂ) (e : ℤ) (m : M) : monomial u (e • m) = monomial u m ^ e := by
  unfold monomial
  rw [← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem monomial_sum {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → M) :
    monomial u (∑ i ∈ s, f i) = ∏ i ∈ s, monomial u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_add hu, ih]

theorem monomial_single (u : Fin 3 → ℂ) (k : Fin 3) : monomial u (Pi.single k 1) = u k := by
  unfold monomial
  rw [Finset.prod_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem monomial_heightChar (u : Fin 3 → ℂ) : monomial u heightChar = u 2 := by
  unfold monomial
  simp [heightChar, Fin.prod_univ_three]

/-- The base chart `up(0, 0)`. -/
def baseCone : Tri := (0, 0, true)

/-- The torus point of `Y` with character values `u`: `χ^m ↦ u^m`. -/
def torusMk (u : Fin 3 → ℂ) : Threefold := chart baseCone fun i => monomial u (dual baseCone i)

/-- The character values of a chart point with nonvanishing coordinates agree with the Laurent
monomials of its torus coordinates. -/
theorem charValue_eq_monomial (σ : Tri) {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m : M) :
    charValue (σ, fun i => monomial u (dual σ i)) m = monomial u m := by
  unfold charValue
  conv_rhs => rw [← sum_pair_smul_dual σ m, monomial_sum hu]
  exact Finset.prod_congr rfl fun i _ => by rw [monomial_zsmul]

/-- A torus point lies in every chart, with the monomial coordinates. -/
theorem torusMk_eq_chart (σ : Tri) {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) :
    torusMk u = chart σ fun i => monomial u (dual σ i) := by
  unfold torusMk chart
  rw [toric_eq_iff]
  simp only [chartInv, Prod.mk.injEq]
  constructor
  · ext v
    simp only [zeroRays, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, -⟩; exact absurd hi (monomial_ne_zero hu _)
    · rintro ⟨i, hi, -⟩; exact absurd hi (monomial_ne_zero hu _)
  · funext m
    rw [charValue_eq_monomial _ hu, charValue_eq_monomial _ hu]

theorem charValue_torusMk {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (m : M) :
    charValue (baseCone, fun i => monomial u (dual baseCone i)) m = monomial u m :=
  charValue_eq_monomial baseCone hu m

theorem height_torusMk {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) : height (torusMk u) = u 2 := by
  unfold torusMk
  show charValue (baseCone, fun i => monomial u (dual baseCone i)) heightChar = u 2
  rw [charValue_torusMk hu, monomial_heightChar]

theorem torusMk_injective {u u' : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (hu' : ∀ k, u' k ≠ 0)
    (h : torusMk u = torusMk u') : u = u' := by
  unfold torusMk chart at h
  rw [toric_eq_iff] at h
  simp only [chartInv, Prod.mk.injEq] at h
  funext k
  have := congrFun h.2 (Pi.single k 1)
  rwa [charValue_torusMk hu, charValue_torusMk hu', monomial_single, monomial_single] at this

/-- The torus coordinates of a chart point: the values of the three coordinate characters. -/
def torusCoord (p : ChartPt) : Fin 3 → ℂ := fun k => charValue p (Pi.single k 1)

theorem torusCoord_apply (σ : Tri) (x : Fin 3 → ℂ) (k : Fin 3) :
    torusCoord (σ, x) k = ∏ i, x i ^ ray σ i k := by
  unfold torusCoord charValue
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  simp [pair, Pi.single_apply]

theorem torusCoord_ne_zero {σ : Tri} {x : Fin 3 → ℂ} (hx : ∀ i, x i ≠ 0) (k : Fin 3) :
    torusCoord (σ, x) k ≠ 0 := by
  rw [torusCoord_apply]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i)

/-- A chart point with nonvanishing coordinates is a torus point. -/
theorem chart_eq_torusMk (σ : Tri) {x : Fin 3 → ℂ} (hx : ∀ i, x i ≠ 0) :
    chart σ x = torusMk (torusCoord (σ, x)) := by
  rw [torusMk_eq_chart σ (torusCoord_ne_zero hx)]
  congr 1
  funext i
  -- `monomial (torusCoord x) (dual σ i) = x i`
  unfold monomial
  simp only [torusCoord_apply]
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  have : ∀ l, ∏ k, x l ^ (ray σ l k * dual σ i k) = x l ^ pair (dual σ i) (ray σ l) := by
    intro l
    rw [← zpow_sum₀ (hx l)]
    congr 1
    simp only [pair]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [this, pair_dual_ray]
  rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

/-- A point of `Y` with nonvanishing height is a torus point. -/
theorem exists_torusMk_of_height_ne_zero {y : Threefold} (hy : height y ≠ 0) :
    ∃ u, (∀ k, u k ≠ 0) ∧ torusMk u = y := by
  induction y using Threefold.ind with
  | h σ x =>
  have hx := (height_chart_ne_zero_iff σ x).mp hy
  exact ⟨torusCoord (σ, x), torusCoord_ne_zero hx, (chart_eq_torusMk σ hx).symm⟩

/-- Every nonempty open subset of `Y` contains a torus point: the torus is dense. -/
theorem exists_torus_mem {U : Set Threefold} (hU : IsOpen U) {y : Threefold} (hy : y ∈ U) :
    ∃ u, (∀ k, u k ≠ 0) ∧ torusMk u ∈ U := by
  induction y using Threefold.ind with
  | h σ x =>
  have hV : IsOpen (chart σ ⁻¹' U) := hU.preimage (continuous_chart σ)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hy
  let x' : Fin 3 → ℂ := fun i => if x i = 0 then ((r / 2 : ℝ) : ℂ) else x i
  have hx' : ∀ i, x' i ≠ 0 := by
    intro i
    simp only [x']
    split_ifs with h
    · exact_mod_cast (half_pos hr).ne'
    · exact h
  have hmem : x' ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    simp only [x']
    split_ifs with h
    · rw [h, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rw [dist_self]; exact hr
  refine ⟨torusCoord (σ, x'), torusCoord_ne_zero hx', ?_⟩
  rw [← chart_eq_torusMk σ hx']
  exact hball hmem

end Center.Native.ToricCap
