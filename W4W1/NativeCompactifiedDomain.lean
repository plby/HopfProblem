/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeCornerThree

/-!
# The compact closure of the native triangle

The reviewed compactified-domain proof, sections on topology and finite-domain
identification (P18–24, P57–61, P110–125), supplies the source of this file.
It establishes an open dense finite domain inside a compact Hausdorff closure
and identifies it with the original triangle. The explicit closure formula
is supplied by P26–28, P63–108, and the full boundary classification by
P30–42, P127–168. No analytic realization is asserted.
-/
noncomputable section
set_option autoImplicit false
open Complex Topology
namespace W4W1.NativeCompactifiedDomain
open W4W1.NativeCornerThree

/-- The closure of the triangle's finite image in the one-point plane. -/
def compactClosure : Set (OnePoint ℂ) :=
  closure (RiemannBoundary.onePointDomain domain)

/-- The same finite image, now considered as a subset of its closure. -/
def finiteDomain : Set compactClosure :=
  {x | (x : OnePoint ℂ) ∈ RiemannBoundary.onePointDomain domain}

-- The actual endpoint and width arithmetic (canonical P10–12).
private theorem numerical_data :
  0 < (1 / 2 : ℝ) ∧
  (1 / 2 : ℝ) < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 ∧
  (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) ∧
  0 < Real.sqrt 3 / 2 ∧ (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) ∧
  stripLeft = -1 - Real.sqrt 2 / 2 ∧ stripLeft < -1 ∧
  (-1 : ℝ) < -1 / 2 ∧
  -1 / 2 - stripLeft = 1 / 2 + Real.sqrt 2 / 2 ∧
  0 < -1 / 2 - stripLeft ∧ -1 / 2 - stripLeft < 2 := by
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  dsimp [stripLeft, width]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_⟩ <;>
    nlinarith

-- Strict continuous inequalities give openness; the midpoint at height two
-- lies above the excluded circle (canonical P57–61).
private theorem source_geometry :
  IsOpen domain ∧
  stripLeft < (stripLeft + (-1 / 2 : ℝ)) / 2 ∧
  (stripLeft + (-1 / 2 : ℝ)) / 2 < -1 / 2 ∧
  (⟨(stripLeft + (-1 / 2 : ℝ)) / 2, 2⟩ : ℂ) ∈ domain := by
  have hleft : stripLeft < -1 := numerical_data.2.2.2.2.2.2.2.1
  have hmleft : stripLeft < (stripLeft + (-1 / 2 : ℝ)) / 2 := by linarith
  have hmright : (stripLeft + (-1 / 2 : ℝ)) / 2 < -1 / 2 := by linarith
  have hopen : IsOpen domain := by
    have h₁ : IsOpen {z : ℂ | stripLeft < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h₂ : IsOpen {z : ℂ | z.re < (-1 / 2 : ℝ)} :=
      isOpen_lt Complex.continuous_re continuous_const
    have h₃ : IsOpen {z : ℂ | (0 : ℝ) < z.im} :=
      isOpen_lt continuous_const Complex.continuous_im
    have h₄ : IsOpen {z : ℂ | (1 : ℝ) < ‖z + 1‖} :=
      isOpen_lt continuous_const ((continuous_id.add continuous_const).norm)
    exact h₁.inter (h₂.inter (h₃.inter h₄))
  have hnorm : (2 : ℝ) ≤
      ‖(⟨(stripLeft + (-1 / 2 : ℝ)) / 2, 2⟩ : ℂ) + 1‖ := by
    simpa using Complex.abs_im_le_norm
      ((⟨(stripLeft + (-1 / 2 : ℝ)) / 2, 2⟩ : ℂ) + 1)
  refine ⟨hopen, hmleft, hmright, ?_⟩
  exact ⟨hmleft, hmright, by norm_num, lt_of_lt_of_le (by norm_num) hnorm⟩

/-- Identify the triangle with its finite image inside the compact closure.
The finite-image homeomorphism is composed with the inverse restricted subtype
inclusion, preserving the two nested subspace topologies (canonical P118–125). -/
def domainHomeomorph : domain ≃ₜ finiteDomain :=
  (RiemannBoundary.onePointDomainHomeomorph domain).trans
    (Topology.IsEmbedding.homeomorphOfSubsetRange
      (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : compactClosure → OnePoint ℂ))
      (s := RiemannBoundary.onePointDomain domain)
        (by
          intro x hx
          exact ⟨⟨x, subset_closure hx⟩, rfl⟩)).symm

/-- The actual triangle is open and nonempty; its compactified closure is
compact Hausdorff, and its finite domain is open and dense (canonical P57–61,
P110–116). These conclusions do not require a description of the boundary. -/
theorem topology_properties :
  IsOpen domain ∧ domain.Nonempty ∧ IsCompact compactClosure ∧
  CompactSpace compactClosure ∧ T2Space compactClosure ∧
  IsOpen finiteDomain ∧ Dense finiteDomain := by
  -- A closed subset of the compact one-point plane is compact.
  have hc : IsCompact compactClosure := isClosed_closure.isCompact
  have hi : (Subtype.val : compactClosure → OnePoint ℂ) '' finiteDomain =
      RiemannBoundary.onePointDomain domain := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
  -- Relative density is the closure inclusion after identifying the finite image.
  have hd : Dense finiteDomain := by
    rw [Subtype.dense_iff, hi]
    exact subset_rfl
  exact ⟨source_geometry.1, ⟨_, source_geometry.2.2.2⟩,
    hc, isCompact_iff_compactSpace.mp hc, inferInstance,
    (RiemannBoundary.isOpen_onePointDomain source_geometry.1).preimage
      continuous_subtype_val, hd⟩

/-- The finite-domain identification is the finite embedding, and its inverse
has the unique finite coordinate represented by the given point (P118–125). -/
theorem domainHomeomorph_coordinates :
  (∀ z : domain,
    ((domainHomeomorph z : compactClosure) : OnePoint ℂ) =
      ((z : ℂ) : OnePoint ℂ)) ∧
  (∀ y : finiteDomain,
    (((domainHomeomorph.symm y : domain) : ℂ) : OnePoint ℂ) =
      ((y : compactClosure) : OnePoint ℂ)) ∧
  (∀ (y : finiteDomain) (z : domain),
    domainHomeomorph.symm y = z ↔
      ((y : compactClosure) : OnePoint ℂ) = ((z : ℂ) : OnePoint ℂ)) := by
  -- The two subtype inclusions compose to an embedding, hence induce exactly
  -- the ambient subspace topology on the nested finite domain.
  have _nested : Topology.IsEmbedding
      (fun y : finiteDomain => ((y : compactClosure) : OnePoint ℂ)) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have forward (z : domain) :
      ((domainHomeomorph z : compactClosure) : OnePoint ℂ) =
        ((z : ℂ) : OnePoint ℂ) := by
    let h : RiemannBoundary.onePointDomain domain ⊆
        Set.range (Subtype.val : compactClosure → OnePoint ℂ) := by
      intro x hx
      exact ⟨⟨x, subset_closure hx⟩, rfl⟩
    let g : finiteDomain ≃ₜ RiemannBoundary.onePointDomain domain :=
      Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange h
    change ((g (g.symm (RiemannBoundary.onePointDomainHomeomorph domain z)) :
      RiemannBoundary.onePointDomain domain) : OnePoint ℂ) = _
    exact congrArg Subtype.val
      (g.apply_symm_apply (RiemannBoundary.onePointDomainHomeomorph domain z))
  have inverse (y : finiteDomain) :
      (((domainHomeomorph.symm y : domain) : ℂ) : OnePoint ℂ) =
        ((y : compactClosure) : OnePoint ℂ) := by
    simpa only [Homeomorph.apply_symm_apply] using
      (forward (domainHomeomorph.symm y)).symm
  refine ⟨forward, inverse, ?_⟩
  intro y z
  constructor
  · intro h
    simpa only [h] using (inverse y).symm
  · intro h
    apply Subtype.ext
    exact OnePoint.coe_injective ((inverse y).trans h)


open Filter Set

local notation "F" => (Set.ofPred (fun z : ℂ => stripLeft ≤ Complex.re z ∧ Complex.re z ≤ -1 / 2 ∧
  0 ≤ Complex.im z ∧ 1 ≤ ‖z + 1‖))
local notation "m" => (stripLeft + (-1 / 2 : ℝ)) / 2

/-- Exact closure of the native triangle (canonical P26–28, P63–108).
Finite points satisfy precisely the four weak inequalities, and infinity is
also present. The proof uses explicit midpoint/square-root approximations and
compact escape; no analytic map or boundary classification is assumed. -/
theorem closure_geometry :
  (∀ z : ℂ, (z : OnePoint ℂ) ∈ compactClosure ↔
    stripLeft ≤ z.re ∧ z.re ≤ -1 / 2 ∧ 0 ≤ z.im ∧ 1 ≤ ‖z + 1‖) ∧
  (OnePoint.infty : OnePoint ℂ) ∈ compactClosure ∧
  compactClosure = {OnePoint.infty} ∪ ((↑) : ℂ → OnePoint ℂ) ''
    {z : ℂ | stripLeft ≤ z.re ∧ z.re ≤ -1 / 2 ∧ 0 ≤ z.im ∧ 1 ≤ ‖z + 1‖} := by
  -- Weak inequalities are closed in the finite plane and contain the strict domain.
  have weak_region_data : IsClosed F ∧ domain ⊆ F := by
    have h₁ : IsClosed {z : ℂ | stripLeft ≤ z.re} :=
      isClosed_le continuous_const Complex.continuous_re
    have h₂ : IsClosed {z : ℂ | z.re ≤ (-1 / 2 : ℝ)} :=
      isClosed_le Complex.continuous_re continuous_const
    have h₃ : IsClosed {z : ℂ | (0 : ℝ) ≤ z.im} :=
      isClosed_le continuous_const Complex.continuous_im
    have h₄ : IsClosed {z : ℂ | (1 : ℝ) ≤ ‖z + 1‖} :=
      isClosed_le continuous_const ((continuous_id.add continuous_const).norm)
    refine ⟨h₁.inter (h₂.inter (h₃.inter h₄)), ?_⟩
    intro z hz
    exact ⟨le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2.1, le_of_lt hz.2.2.2⟩
  obtain ⟨hhalf, hrhalf, hrone, hrsq, hspos, hssq, ha, haone, hd, hw, hwpos, hwlt⟩ :=
    numerical_data
  have hmleft : stripLeft < m := source_geometry.2.1
  have hmright : m < -1 / 2 := source_geometry.2.2.1
  -- The actual strip bounds control the horizontal circle coordinate by r < 1.
  have horizontal_bounds (z : ℂ) (hz : z ∈ F) :
      -(Real.sqrt 2 / 2) ≤ z.re + 1 ∧ z.re + 1 ≤ 1 / 2 ∧
      |z.re + 1| ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 ∧
      -1 / 2 - stripLeft < 2 := by
    have hlo : -(Real.sqrt 2 / 2) ≤ z.re + 1 := by linarith only [ha, hz.1]
    have hhi : z.re + 1 ≤ 1 / 2 := by linarith only [hz.2.1]
    exact ⟨hlo, hhi, abs_le.mpr ⟨hlo, by linarith only [hhi, hrhalf]⟩, hrone, hwlt⟩
  -- Push toward the midpoint and raise the squared height by 5t. The horizontal
  -- loss is at most 4t, leaving a positive t even at simultaneous equalities.
  have perturbation (z : ℂ) (hz : z ∈ F) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    let xt := (1 - t) * z.re + t * m
    let yt := Real.sqrt (z.im ^ 2 + 5 * t)
    let delta := t * (m - z.re)
    let zt : ℂ := ⟨xt, yt⟩
    stripLeft < xt ∧ xt < -1 / 2 ∧ 0 < yt ∧
    xt - z.re = delta ∧
    |delta| ≤ t * (-1 / 2 - stripLeft) ∧
    t * (-1 / 2 - stripLeft) < 2 * t ∧
    |z.re + 1| ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 ∧
    ‖zt + 1‖ ^ 2 = ‖z + 1‖ ^ 2 +
      2 * (z.re + 1) * delta + delta ^ 2 + 5 * t ∧
    ‖z + 1‖ ^ 2 - 2 * |z.re + 1| * |delta| + 5 * t ≤ ‖zt + 1‖ ^ 2 ∧
    ‖z + 1‖ ^ 2 + t ≤ ‖z + 1‖ ^ 2 - 2 * |z.re + 1| * |delta| + 5 * t ∧
    1 + t ≤ ‖z + 1‖ ^ 2 + t ∧ 1 < ‖zt + 1‖ ∧ zt ∈ domain := by
    let xt := (1 - t) * z.re + t * m
    let yt := Real.sqrt (z.im ^ 2 + 5 * t)
    let delta := t * (m - z.re)
    let zt : ℂ := ⟨xt, yt⟩
    have hxleft : stripLeft < xt := by
      dsimp [xt]
      nlinarith only [mul_nonneg (le_of_lt (sub_pos.mpr ht1)) (sub_nonneg.mpr hz.1),
        mul_pos ht (sub_pos.mpr hmleft)]
    have hxright : xt < -1 / 2 := by
      dsimp [xt]
      nlinarith only [mul_nonneg (le_of_lt (sub_pos.mpr ht1)) (sub_nonneg.mpr hz.2.1),
        mul_pos ht (sub_pos.mpr hmright)]
    have hrad : 0 < z.im ^ 2 + 5 * t := by nlinarith only [ht, sq_nonneg z.im]
    have hypos : 0 < yt := Real.sqrt_pos.mpr hrad
    have hysq : yt ^ 2 = z.im ^ 2 + 5 * t := Real.sq_sqrt (le_of_lt hrad)
    have hdelta : xt - z.re = delta := by dsimp [xt, delta]; ring
    have hdist : |m - z.re| ≤ -1 / 2 - stripLeft := by
      apply abs_le.mpr
      constructor <;> linarith only [hz.1, hz.2.1, hmleft, hmright]
    have hdelta_bound : |delta| ≤ t * (-1 / 2 - stripLeft) := by
      dsimp [delta]
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hdist (le_of_lt ht)
    have hwidth : t * (-1 / 2 - stripLeft) < 2 * t := by nlinarith only [hwlt, ht]
    have hhor := horizontal_bounds z hz
    have hnormz : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, pow_two]
    have hnormzt : ‖zt + 1‖ ^ 2 = (xt + 1) ^ 2 + yt ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [zt, Complex.normSq_apply, pow_two]
    have hexpand : ‖zt + 1‖ ^ 2 = ‖z + 1‖ ^ 2 +
        2 * (z.re + 1) * delta + delta ^ 2 + 5 * t := by
      rw [hnormzt, hnormz, hysq]
      dsimp [xt, delta]
      ring
    have hcross : -( |z.re + 1| * |delta| ) ≤ (z.re + 1) * delta := by
      simpa only [abs_mul] using neg_abs_le ((z.re + 1) * delta)
    have hlower : ‖z + 1‖ ^ 2 - 2 * |z.re + 1| * |delta| + 5 * t ≤
        ‖zt + 1‖ ^ 2 := by nlinarith only [hexpand, hcross, sq_nonneg delta]
    have hdelta_two : |delta| ≤ 2 * t := le_trans hdelta_bound (le_of_lt hwidth)
    have hprod : |z.re + 1| * |delta| ≤ 2 * t := by
      calc
        |z.re + 1| * |delta| ≤ 1 * |delta| :=
          mul_le_mul_of_nonneg_right (le_trans hhor.2.2.1 (le_of_lt hrone))
            (abs_nonneg delta)
        _ ≤ 2 * t := by simpa using hdelta_two
    have hloss : ‖z + 1‖ ^ 2 + t ≤
        ‖z + 1‖ ^ 2 - 2 * |z.re + 1| * |delta| + 5 * t := by nlinarith only [hprod]
    have hbase : 1 + t ≤ ‖z + 1‖ ^ 2 + t := by nlinarith only [hz.2.2.2]
    have hstrict : 1 < ‖zt + 1‖ := by
      nlinarith only [ht, hlower, hloss, hbase, norm_nonneg (zt + 1)]
    have hmem : zt ∈ domain := ⟨hxleft, hxright, hypos, hstrict⟩
    exact ⟨hxleft, hxright, hypos, hdelta, hdelta_bound, hwidth,
      hhor.2.2.1, hrone, hexpand, hlower, hloss, hbase, hstrict, hmem⟩
  -- A finite point outside the weak region has an open ambient neighborhood
  -- disjoint from the source. The unbounded finite image is not claimed closed.
  have finite_necessary (z : ℂ) (hz : (z : OnePoint ℂ) ∈ compactClosure) : z ∈ F := by
    by_contra hnot
    have ho : IsOpen (((↑) : ℂ → OnePoint ℂ) '' Fᶜ) :=
      OnePoint.isOpenEmbedding_coe.isOpenMap _ weak_region_data.1.isOpen_compl
    obtain ⟨q, hqO, hqT⟩ := mem_closure_iff.mp hz _ ho ⟨z, hnot, rfl⟩
    obtain ⟨u, hu, huq⟩ := hqO
    obtain ⟨v, hv, hvq⟩ := hqT
    have huv : u = v := OnePoint.coe_injective (huq.trans hvq.symm)
    exact hu (huv ▸ weak_region_data.2 hv)
  -- The exact positive parameters 1/(n+2) tend to zero.
  have time_parameters :
    (∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1) ∧
    Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    constructor
    · intro n
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor
      · positivity
      · exact (div_lt_one (by positivity)).2 (by linarith)
    · simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        ((tendsto_add_atTop_iff_nat 1).2
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  -- Continuity of the square root recovers y, using y >= 0, then continuity
  -- of the finite embedding puts every weak finite point in the closure.
  have finite_sufficient (z : ℂ) (hz : z ∈ F) : (z : OnePoint ℂ) ∈ compactClosure := by
    let q : ℝ → ℂ := fun t => ⟨(1 - t) * z.re + t * m, Real.sqrt (z.im ^ 2 + 5 * t)⟩
    have hq : Tendsto q (𝓝 0) (𝓝 z) := by
      have hc : Continuous (fun t : ℝ =>
          (((1 - t) * z.re + t * m : ℝ) : ℂ) +
            (Real.sqrt (z.im ^ 2 + 5 * t) : ℂ) * I) := by fun_prop
      convert hc.continuousAt.tendsto using 1 <;>
        simp [q, Real.sqrt_sq hz.2.2.1]
      funext t
      apply Complex.ext <;> simp
    have hseq := hq.comp time_parameters.2
    have hcoe : Tendsto (fun n : ℕ => (q (1 / ((n : ℝ) + 2)) : OnePoint ℂ))
        atTop (𝓝 (z : OnePoint ℂ)) := OnePoint.continuous_coe.continuousAt.tendsto.comp hseq
    apply mem_closure_of_tendsto hcoe
    apply Filter.Eventually.of_forall
    intro n
    apply RiemannBoundary.coe_mem_onePointDomain.mpr
    exact (perturbation z hz _ (time_parameters.1 n).1 (time_parameters.1 n).2).2.2.2.2.2.2.2.2.2.2.2.2.2
  -- The midpoint points at height n+2 stay in the source and escape every
  -- compact set, whose imaginary coordinates have an upper bound.
  have infinity_points (n : ℕ) :
      (⟨m, (n : ℝ) + 2⟩ : ℂ) ∈ domain ∧
      (n : ℝ) + 2 ≤ ‖(⟨m, (n : ℝ) + 2⟩ : ℂ) + 1‖ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnorm : (n : ℝ) + 2 ≤ ‖(⟨m, (n : ℝ) + 2⟩ : ℂ) + 1‖ := by
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2)] using
        Complex.abs_im_le_norm ((⟨m, (n : ℝ) + 2⟩ : ℂ) + 1)
    exact ⟨⟨hmleft, hmright, by positivity, by linarith⟩, hnorm⟩
  have infinity_mem : (OnePoint.infty : OnePoint ℂ) ∈ compactClosure := by
    let u : ℕ → ℂ := fun n => ⟨m, (n : ℝ) + 2⟩
    have hescape (C : Set ℂ) (hC : IsCompact C) : ∀ᶠ n in atTop, u n ∉ C := by
      obtain ⟨M, hM⟩ := hC.bddAbove_image Complex.continuous_im.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_gt M
      filter_upwards [eventually_ge_atTop N] with n hn
      intro hmem
      have hbound : (u n).im ≤ M := hM ⟨u n, hmem, rfl⟩
      have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
      change (n : ℝ) + 2 ≤ M at hbound
      linarith
    have hco : Tendsto u atTop (cocompact ℂ) :=
      Filter.hasBasis_cocompact.tendsto_right_iff.mpr hescape
    exact (RiemannBoundary.infty_mem_frontier_onePointDomain_of_cocompact hco
      (Filter.Eventually.of_forall (fun n => (infinity_points n).1))).1
  -- Unique finite-or-infinite representation joins the two finite directions
  -- and infinity into the full set formula.
  have hf : ∀ z : ℂ, (z : OnePoint ℂ) ∈ compactClosure ↔ z ∈ F :=
    fun z => ⟨finite_necessary z, finite_sufficient z⟩
  refine ⟨hf, infinity_mem, ?_⟩
  ext x
  induction x using OnePoint.rec with
  | infty => simp [infinity_mem]
  | coe z => simpa only [Set.mem_union, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
      false_or, OnePoint.coe_injective.mem_set_image] using hf z



local notation "cL" => (Complex.mk stripLeft (Real.sqrt 2 / 2))
local notation "FC" => (![
  (Set.ofPred (fun z : ℂ => Complex.re z = stripLeft ∧ 0 < Complex.im z ∧ 1 < ‖z + 1‖)),
  (Set.ofPred (fun z : ℂ => Complex.re z = -1 / 2 ∧ 0 < Complex.im z ∧ 1 < ‖z + 1‖)),
  (Set.ofPred (fun z : ℂ => stripLeft < Complex.re z ∧ Complex.re z < -1 / 2 ∧
    0 < Complex.im z ∧ ‖z + 1‖ = 1)),
  (Set.ofPred (fun z : ℂ => z = cL)), (Set.ofPred (fun z : ℂ => z = corner))] : Fin 5 → Set ℂ)
local notation "SC" => (Fin.cases (Set.ofPred (fun x : OnePoint ℂ => x = OnePoint.infty))
  (fun i : Fin 5 => ((↑) : ℂ → OnePoint ℂ) '' FC i) : Fin 6 → Set (OnePoint ℂ))
local notation "FW" => (![(Complex.mk stripLeft 2), (Complex.mk (-1 / 2) 2),
  (-1 + I : ℂ), cL, corner] : Fin 5 → ℂ)
local notation "SW" => (Fin.cases (OnePoint.infty : OnePoint ℂ)
  (fun i : Fin 5 => (FW i : OnePoint ℂ)) : Fin 6 → OnePoint ℂ)

/-- Full six-case boundary geometry (canonical P30–42, P127–168).
The uniform positive-height bound excludes a real-axis piece. Exact endpoint
intersections, both ambient and nested equivalences, pairwise disjointness and
all six prescribed witnesses are retained. No analytic realization is asserted. -/
theorem boundary_classification :
  (∀ z : ℂ, z ∈ F → Real.sqrt 2 / 2 ≤ z.im ∧ 0 < Real.sqrt 2 / 2 ∧ 0 < z.im) ∧
  (∀ z : ℂ, z ∈ F → (z ∉ domain ↔ z.re = stripLeft ∨ z.re = -1 / 2 ∨ ‖z + 1‖ = 1)) ∧
  (∀ z : ℂ, z ∈ F →
    ((z.re = stripLeft ∧ ‖z + 1‖ = 1) ↔ z = cL) ∧
    ((z.re = -1 / 2 ∧ ‖z + 1‖ = 1) ↔ z = corner)) ∧
  (cL ∈ F ∧ cL ∉ domain ∧ 0 < (Complex.im cL) ∧ ‖cL + 1‖ = 1) ∧
  (corner ∈ F ∧ corner ∉ domain ∧ 0 < corner.im ∧ ‖corner + 1‖ = 1) ∧
  (∀ x : OnePoint ℂ, (x ∈ compactClosure ∧ x ∉ RiemannBoundary.onePointDomain domain) ↔
    ∃ i : Fin 6, x ∈ SC i) ∧
  (∀ x : compactClosure, x ∉ finiteDomain ↔ ∃ i : Fin 6, (x : OnePoint ℂ) ∈ SC i) ∧
  Pairwise (fun i j : Fin 6 => Disjoint (SC i) (SC j)) ∧
  (∀ i : Fin 6, SW i ∈ SC i) := by
  obtain ⟨hhalf, hrhalf, hrone, hrsq, hspos, hssq, ha, haone, hd, hw, hwpos, hwlt⟩ :=
    numerical_data
  have hrpos : 0 < Real.sqrt 2 / 2 := lt_trans hhalf hrhalf
  have had : stripLeft < (-1 / 2 : ℝ) := lt_trans haone hd
  -- The squared complex norm is the sum of its coordinate squares.
  have norm_square (z : ℂ) : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, pow_two]
  -- The horizontal square is at most one half; the weak circle bound leaves
  -- at least one half for the squared height. Nonnegative height selects the root.
  have height_data (z : ℂ) (hz : z ∈ F) :
    (z.re + 1) ^ 2 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ z.im ^ 2 ∧
    Real.sqrt 2 / 2 ≤ z.im ∧ 0 < Real.sqrt 2 / 2 ∧ 0 < z.im := by
    have hlo : -(Real.sqrt 2 / 2) ≤ z.re + 1 := by linarith only [hz.1, ha]
    have hhi : z.re + 1 ≤ Real.sqrt 2 / 2 := by linarith only [hz.2.1, hrhalf]
    have hx : (z.re + 1) ^ 2 ≤ (1 / 2 : ℝ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo), hrsq]
    have hy : (1 / 2 : ℝ) ≤ z.im ^ 2 := by
      nlinarith only [norm_square z, hz.2.2.2, hx]
    have hrle : Real.sqrt 2 / 2 ≤ z.im := by
      nlinarith only [hy, hrsq, hz.2.2.1, le_of_lt hrpos]
    exact ⟨hx, hy, hrle, hrpos, lt_of_lt_of_le hrpos hrle⟩
  -- Positive height cannot fail: only either endpoint or the unit circle can
  -- prevent a weak point from satisfying the strict source inequalities.
  have failure_data (z : ℂ) (hz : z ∈ F) :
    z ∉ domain ↔ z.re = stripLeft ∨ z.re = -1 / 2 ∨ ‖z + 1‖ = 1 := by
    constructor
    · intro h
      by_contra hnone
      push Not at hnone
      exact h ⟨lt_of_le_of_ne hz.1 (Ne.symm hnone.1),
        lt_of_le_of_ne hz.2.1 hnone.2.1, (height_data z hz).2.2.2.2,
        lt_of_le_of_ne hz.2.2.2 (Ne.symm hnone.2.2)⟩
    · rintro (he | he | he) hs
      · linarith only [he, hs.1]
      · linarith only [he, hs.2.1]
      · linarith only [he, hs.2.2.2]
  -- At the left/right endpoint, norm one forces squared height 1/2 or 3/4.
  -- The weak nonnegative-height condition excludes the negative square root.
  have endpoint_heights (z : ℂ) (hz : z ∈ F) :
    (z.re = stripLeft → ‖z + 1‖ = 1 →
      z.im ^ 2 = (1 / 2 : ℝ) ∧ z.im = Real.sqrt 2 / 2) ∧
    (z.re = -1 / 2 → ‖z + 1‖ = 1 →
      z.im ^ 2 = (3 / 4 : ℝ) ∧ z.im = Real.sqrt 3 / 2) := by
    constructor
    · intro hre hn
      have heq := norm_square z
      rw [hn, hre, ha] at heq
      have hy : z.im ^ 2 = (1 / 2 : ℝ) := by nlinarith only [heq, hrsq]
      exact ⟨hy, by nlinarith only [hy, hrsq, hz.2.2.1, le_of_lt hrpos]⟩
    · intro hre hn
      have heq := norm_square z
      rw [hn, hre] at heq
      have hy : z.im ^ 2 = (3 / 4 : ℝ) := by nlinarith only [heq]
      exact ⟨hy, by nlinarith only [hy, hssq, hz.2.2.1, le_of_lt hspos]⟩
  -- Conversely both exact pairs have norm one and positive height, belong to
  -- the weak region, and violate the strict circle inequality.
  have corner_points :
    (cL ∈ F ∧ cL ∉ domain ∧ 0 < (Complex.im cL) ∧ ‖cL + 1‖ = 1) ∧
    (corner ∈ F ∧ corner ∉ domain ∧ 0 < corner.im ∧ ‖corner + 1‖ = 1) := by
    have hlnorm : ‖cL + 1‖ = 1 := by
      have hsquare : ‖cL + 1‖ ^ 2 = 1 := by
        rw [norm_square]
        change (stripLeft + 1) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1
        rw [ha]
        nlinarith only [hrsq]
      nlinarith only [hsquare, norm_nonneg (cL + 1)]
    have hrnorm : ‖corner + 1‖ = 1 := by
      have hsquare : ‖corner + 1‖ ^ 2 = 1 := by
        rw [norm_square]
        change ((-1 / 2 : ℝ) + 1) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1
        nlinarith only [hssq]
      nlinarith only [hsquare, norm_nonneg (corner + 1)]
    refine ⟨⟨⟨le_rfl, le_of_lt had, le_of_lt hrpos, le_of_eq hlnorm.symm⟩,
      ?_, hrpos, hlnorm⟩,
      ⟨⟨le_of_lt had, le_rfl, le_of_lt hspos, le_of_eq hrnorm.symm⟩,
      ?_, hspos, hrnorm⟩⟩
    · intro h
      linarith only [h.2.2.2, hlnorm]
    · intro h
      linarith only [h.2.2.2, hrnorm]
  -- Coordinate extensionality gives both corner identifications and their converses.
  have corner_data :
    (∀ z : ℂ, z ∈ F →
      ((z.re = stripLeft ∧ ‖z + 1‖ = 1) ↔ z = cL) ∧
      ((z.re = -1 / 2 ∧ ‖z + 1‖ = 1) ↔ z = corner)) ∧
    (cL ∈ F ∧ cL ∉ domain ∧ 0 < (Complex.im cL) ∧ ‖cL + 1‖ = 1) ∧
    (corner ∈ F ∧ corner ∉ domain ∧ 0 < corner.im ∧ ‖corner + 1‖ = 1) := by
    refine ⟨?_, corner_points⟩
    intro z hz
    constructor
    · constructor
      · rintro ⟨hre, hn⟩
        exact Complex.ext hre ((endpoint_heights z hz).1 hre hn).2
      · rintro rfl
        exact ⟨rfl, corner_points.1.2.2.2⟩
    · constructor
      · rintro ⟨hre, hn⟩
        exact Complex.ext hre ((endpoint_heights z hz).2 hre hn).2
      · rintro rfl
        exact ⟨rfl, corner_points.2.2.2.2⟩
  -- Split first by the two real endpoints, then by unit norm versus strict
  -- exterior. In the strict real interior the failure alternative forces the circle.
  have finite_partition (z : ℂ) :
    (z ∈ F ∧ z ∉ domain) ↔ ∃ i : Fin 5, z ∈ FC i := by
    constructor
    · rintro ⟨hz, hnot⟩
      have hy : 0 < z.im := (height_data z hz).2.2.2.2
      by_cases hl : z.re = stripLeft
      · by_cases hn : ‖z + 1‖ = 1
        · exact ⟨3, (corner_data.1 z hz).1.mp ⟨hl, hn⟩⟩
        · exact ⟨0, hl, hy, lt_of_le_of_ne hz.2.2.2 (Ne.symm hn)⟩
      · by_cases hr : z.re = -1 / 2
        · by_cases hn : ‖z + 1‖ = 1
          · exact ⟨4, (corner_data.1 z hz).2.mp ⟨hr, hn⟩⟩
          · exact ⟨1, hr, hy, lt_of_le_of_ne hz.2.2.2 (Ne.symm hn)⟩
        · have hn : ‖z + 1‖ = 1 := by
            rcases (failure_data z hz).mp hnot with h | h | h
            · exact (hl h).elim
            · exact (hr h).elim
            · exact h
          exact ⟨2, lt_of_le_of_ne hz.1 (Ne.symm hl),
            lt_of_le_of_ne hz.2.1 hr, hy, hn⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · change z.re = stripLeft ∧ 0 < z.im ∧ 1 < ‖z + 1‖ at hi
        refine ⟨⟨by linarith only [hi.1], by linarith only [hi.1, had],
          le_of_lt hi.2.1, le_of_lt hi.2.2⟩, ?_⟩
        intro hs
        linarith only [hs.1, hi.1]
      · change z.re = -1 / 2 ∧ 0 < z.im ∧ 1 < ‖z + 1‖ at hi
        refine ⟨⟨by linarith only [hi.1, had], by linarith only [hi.1],
          le_of_lt hi.2.1, le_of_lt hi.2.2⟩, ?_⟩
        intro hs
        linarith only [hs.2.1, hi.1]
      · change stripLeft < z.re ∧ z.re < -1 / 2 ∧ 0 < z.im ∧ ‖z + 1‖ = 1 at hi
        refine ⟨⟨le_of_lt hi.1, le_of_lt hi.2.1,
          le_of_lt hi.2.2.1, le_of_eq hi.2.2.2.symm⟩, ?_⟩
        intro hs
        linarith only [hs.2.2.2, hi.2.2.2]
      · change z = cL at hi
        subst z
        exact ⟨corner_points.1.1, corner_points.1.2.1⟩
      · change z = corner at hi
        subst z
        exact ⟨corner_points.2.1, corner_points.2.2.1⟩
  -- All ten unordered finite pairs are separated by distinct endpoints,
  -- strict interior real coordinates, or norm>1 versus norm=1.
  have finite_disjoint : Pairwise (fun i j : Fin 5 => Disjoint (FC i) (FC j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = stripLeft := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hrj : z.re = -1 / 2 := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = stripLeft := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hlj : stripLeft < z.re := hj.1
      have hrj : z.re < -1 / 2 := hj.2.1
      have hnj : ‖z + 1‖ = 1 := hj.2.2.2
      linarith only [had, hri, hni, hlj, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = stripLeft := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hej : z = cL := hj
      have hrj : z.re = stripLeft := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.1.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = stripLeft := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hej : z = corner := hj
      have hrj : z.re = -1 / 2 := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.2.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = -1 / 2 := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hrj : z.re = stripLeft := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = -1 / 2 := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hlj : stripLeft < z.re := hj.1
      have hrj : z.re < -1 / 2 := hj.2.1
      have hnj : ‖z + 1‖ = 1 := hj.2.2.2
      linarith only [had, hri, hni, hlj, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = -1 / 2 := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hej : z = cL := hj
      have hrj : z.re = stripLeft := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.1.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hri : z.re = -1 / 2 := hi.1
      have hni : 1 < ‖z + 1‖ := hi.2.2
      have hej : z = corner := hj
      have hrj : z.re = -1 / 2 := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.2.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hli : stripLeft < z.re := hi.1
      have hri : z.re < -1 / 2 := hi.2.1
      have hni : ‖z + 1‖ = 1 := hi.2.2.2
      have hrj : z.re = stripLeft := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hli, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hli : stripLeft < z.re := hi.1
      have hri : z.re < -1 / 2 := hi.2.1
      have hni : ‖z + 1‖ = 1 := hi.2.2.2
      have hrj : z.re = -1 / 2 := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hli, hri, hni, hrj, hnj]
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hli : stripLeft < z.re := hi.1
      have hri : z.re < -1 / 2 := hi.2.1
      have hni : ‖z + 1‖ = 1 := hi.2.2.2
      have hej : z = cL := hj
      have hrj : z.re = stripLeft := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.1.2.2.2
      linarith only [had, hli, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hli : stripLeft < z.re := hi.1
      have hri : z.re < -1 / 2 := hi.2.1
      have hni : ‖z + 1‖ = 1 := hi.2.2.2
      have hej : z = corner := hj
      have hrj : z.re = -1 / 2 := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.2.2.2.2
      linarith only [had, hli, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = cL := hi
      have hri : z.re = stripLeft := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.1.2.2.2
      have hrj : z.re = stripLeft := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = cL := hi
      have hri : z.re = stripLeft := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.1.2.2.2
      have hrj : z.re = -1 / 2 := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = cL := hi
      have hri : z.re = stripLeft := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.1.2.2.2
      have hlj : stripLeft < z.re := hj.1
      have hrj : z.re < -1 / 2 := hj.2.1
      have hnj : ‖z + 1‖ = 1 := hj.2.2.2
      linarith only [had, hri, hni, hlj, hrj, hnj]
    · exact (hij rfl).elim
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = cL := hi
      have hri : z.re = stripLeft := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.1.2.2.2
      have hej : z = corner := hj
      have hrj : z.re = -1 / 2 := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.2.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = corner := hi
      have hri : z.re = -1 / 2 := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.2.2.2.2
      have hrj : z.re = stripLeft := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = corner := hi
      have hri : z.re = -1 / 2 := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.2.2.2.2
      have hrj : z.re = -1 / 2 := hj.1
      have hnj : 1 < ‖z + 1‖ := hj.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = corner := hi
      have hri : z.re = -1 / 2 := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.2.2.2.2
      have hlj : stripLeft < z.re := hj.1
      have hrj : z.re < -1 / 2 := hj.2.1
      have hnj : ‖z + 1‖ = 1 := hj.2.2.2
      linarith only [had, hri, hni, hlj, hrj, hnj]
    · apply Set.disjoint_left.mpr
      intro z hi hj
      have hei : z = corner := hi
      have hri : z.re = -1 / 2 := congrArg Complex.re hei
      have hni : ‖z + 1‖ = 1 := by
        rw [hei]
        exact corner_points.2.2.2.2
      have hej : z = cL := hj
      have hrj : z.re = stripLeft := congrArg Complex.re hej
      have hnj : ‖z + 1‖ = 1 := by
        rw [hej]
        exact corner_points.1.2.2.2
      linarith only [had, hri, hni, hrj, hnj]
    · exact (hij rfl).elim
  -- Each finite case has its prescribed witness, not an unspecified choice.
  have finite_witnesses : ∀ i : Fin 5, FW i ∈ FC i := by
    intro i
    fin_cases i
    · have hn : (2 : ℝ) ≤ ‖(Complex.mk stripLeft 2 : ℂ) + 1‖ := by
        simpa using Complex.abs_im_le_norm ((Complex.mk stripLeft 2 : ℂ) + 1)
      exact ⟨rfl, by norm_num, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hn⟩
    · have hn : (2 : ℝ) ≤ ‖(Complex.mk (-1 / 2) 2 : ℂ) + 1‖ := by
        simpa using Complex.abs_im_le_norm ((Complex.mk (-1 / 2) 2 : ℂ) + 1)
      exact ⟨rfl, by norm_num, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hn⟩
    · have hn : ‖(-1 + I : ℂ) + 1‖ = 1 := by
        convert Complex.norm_I using 1 <;> congr 1 <;> ring
      exact ⟨by simpa using haone, by simpa using hd, by norm_num, hn⟩
    · rfl
    · rfl
  -- Actual committed closure and the finite embedding lift the five finite
  -- alternatives to the complete six-case ambient boundary description.
  have ambient_partition (x : OnePoint ℂ) :
      (x ∈ compactClosure ∧ x ∉ RiemannBoundary.onePointDomain domain) ↔
        ∃ i : Fin 6, x ∈ SC i := by
    induction x using OnePoint.rec with
    | infty =>
        simp [Fin.exists_fin_succ, closure_geometry.2.1,
          RiemannBoundary.onePointDomain]
    | coe z =>
        simpa [Fin.exists_fin_succ, RiemannBoundary.coe_mem_onePointDomain,
          OnePoint.coe_injective.mem_set_image] using
          (closure_geometry.1 z).and Iff.rfl |>.trans (finite_partition z)
  -- The nested finite-domain predicate is the same ambient finite-image predicate.
  have nested_partition (x : compactClosure) :
      x ∉ finiteDomain ↔ ∃ i : Fin 6, (x : OnePoint ℂ) ∈ SC i := by
    change (x : OnePoint ℂ) ∉ RiemannBoundary.onePointDomain domain ↔ _
    exact (and_iff_right x.property).symm.trans (ambient_partition x)
  -- Infinity is disjoint from every finite image; injectivity transports
  -- every ordered finite pair. This accounts for all fifteen unordered pairs.
  have ambient_disjoint : Pairwise (fun i j : Fin 6 => Disjoint (SC i) (SC j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    cases i using Fin.cases with
    | zero =>
        have hx : x = OnePoint.infty := hxi
        subst x
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j =>
            obtain ⟨z, hz, he⟩ := hxj
            exact OnePoint.coe_ne_infty z he
    | succ i =>
        cases j using Fin.cases with
        | zero =>
            have hx : x = OnePoint.infty := hxj
            subst x
            obtain ⟨z, hz, he⟩ := hxi
            exact OnePoint.coe_ne_infty z he
        | succ j =>
            obtain ⟨z, hz, rfl⟩ := hxi
            obtain ⟨w, hw, he⟩ := hxj
            have hwz : w = z := OnePoint.coe_injective he
            subst w
            exact Set.disjoint_left.mp (finite_disjoint (fun h => hij (congrArg Fin.succ h))) hz hw
  have ambient_witnesses : ∀ i : Fin 6, SW i ∈ SC i := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ⟨FW i, finite_witnesses i, rfl⟩
  -- Keep the two actual corner boundary-membership receipts visible.
  have corners_in_boundary :
      ((cL : OnePoint ℂ) ∈ compactClosure ∧
        (cL : OnePoint ℂ) ∉ RiemannBoundary.onePointDomain domain) ∧
      ((corner : OnePoint ℂ) ∈ compactClosure ∧
        (corner : OnePoint ℂ) ∉ RiemannBoundary.onePointDomain domain) := by
    exact ⟨⟨(closure_geometry.1 cL).mpr corner_data.2.1.1,
        fun h => corner_data.2.1.2.1 (RiemannBoundary.coe_mem_onePointDomain.mp h)⟩,
      ⟨(closure_geometry.1 corner).mpr corner_data.2.2.1,
        fun h => corner_data.2.2.2.1 (RiemannBoundary.coe_mem_onePointDomain.mp h)⟩⟩
  exact ⟨fun z hz => (height_data z hz).2.2, failure_data, corner_data.1,
    corner_data.2.1, corner_data.2.2, ambient_partition, nested_partition,
    ambient_disjoint, ambient_witnesses⟩


end W4W1.NativeCompactifiedDomain
