/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeCompactifiedDomain
import W4W1.NativeCornerFour
import W4W1.NativeMarkedNormalization
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
namespace W4W1.NativeHalfFord
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => W4W1.NativeCompactifiedDomain.compactClosure
local notation "D" => W4W1.NativeCompactifiedDomain.finiteDomain
local notation "j" => W4W1.NativeCompactifiedDomain.domainHomeomorph
local notation "α" => W4W1.NativeCornerThree.stripLeft
local notation "r" => (Real.sqrt 2 / 2 : ℝ)
local notation "F" => (Set.ofPred (fun z : ℂ => α ≤ Complex.re z ∧ Complex.re z ≤ -1 / 2 ∧ 0 ≤ Complex.im z ∧ 1 ≤ ‖z + 1‖))
local notation "UHP" => (Set.ofPred (fun z : ℂ => 0 < Complex.im z))
local notation "FF" => (Set.ofPred (fun z : ℂ => 0 < Complex.im z ∧ α ≤ Complex.re z ∧ Complex.re z ≤ r ∧ 1 ≤ ‖z + 1‖ ∧ 1 ≤ ‖z‖))
local notation "FFo" => (Set.ofPred (fun z : ℂ => 0 < Complex.im z ∧ α < Complex.re z ∧ Complex.re z < r ∧ 1 < ‖z + 1‖ ∧ 1 < ‖z‖))

-- Essential actual carriers. The strict region is the existing T, not a new carrier.
def Q : Set ℂ := {z | 0 < z.im ∧ α ≤ z.re ∧ z.re ≤ -1 / 2 ∧ 1 ≤ ‖z + 1‖}
def finitePart : Set K := {x | (x : OnePoint ℂ) ≠ OnePoint.infty}

-- C1: real committed positive-height receipt supplies the UHP condition.
private theorem q_weak : Q = F := by
  ext z
  constructor
  · rintro ⟨hy, hl, hr, hn⟩
    exact ⟨hl, hr, le_of_lt hy, hn⟩
  · intro hz
    have hh := W4W1.NativeCompactifiedDomain.boundary_classification.1 z hz
    exact ⟨hh.2.2, hz.1, hz.2.1, hz.2.2.2⟩

private theorem finite_image :
    ((↑) : ℂ → OnePoint ℂ) '' Q =
      {x : OnePoint ℂ | x ∈ K ∧ x ≠ OnePoint.infty} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(W4W1.NativeCompactifiedDomain.closure_geometry.1 z).mpr
      (by change z ∈ F; rw [← q_weak]; exact hz), OnePoint.coe_ne_infty z⟩
  · rintro ⟨hx, hn⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
    exact ⟨z, q_weak.symm ▸
      (W4W1.NativeCompactifiedDomain.closure_geometry.1 z).mp hx, rfl⟩

-- F1/F2 are REAL embedding restrictions; no generic diagnostic contract.
def finiteHomeomorph : Q ≃ₜ finitePart :=
  ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage Q).trans
    (Homeomorph.setCongr finite_image)).trans
      (Topology.IsEmbedding.homeomorphOfSubsetRange
        (Topology.IsEmbedding.subtypeVal :
          Topology.IsEmbedding (Subtype.val : K → OnePoint ℂ))
        (s := {x : OnePoint ℂ | x ∈ K ∧ x ≠ OnePoint.infty})
        (by intro x hx; exact ⟨⟨x, hx.1⟩, rfl⟩)).symm |>.trans
          (Homeomorph.setCongr (by ext x; simp [finitePart, x.property]))

-- C2 (canonical P75–84): the fixed cut makes the extra Ford bounds redundant.
private theorem actual_ford_comparison :
  Q = FF ∩ {z : ℂ | z.re ≤ -1 / 2} ∧
  T = FFo ∩ {z : ℂ | z.re < -1 / 2} := by
  have hr : 0 < r := by positivity
  have hsq (z : ℂ) : ‖z + 1‖ ^ 2 - ‖z‖ ^ 2 = 2 * z.re + 1 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  constructor
  · ext z
    constructor
    · rintro ⟨hy, hl, hrz, hn⟩
      have hnorm : ‖z + 1‖ ≤ ‖z‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [hsq z])
      exact ⟨⟨hy, hl, by linarith, hn, hn.trans hnorm⟩, hrz⟩
    · rintro ⟨⟨hy, hl, _, hn, _⟩, hrz⟩
      exact ⟨hy, hl, hrz, hn⟩
  · ext z
    constructor
    · rintro ⟨hl, hrz, hy, hn⟩
      have hnorm : ‖z + 1‖ < ‖z‖ :=
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [hsq z])
      exact ⟨⟨hy, hl, by linarith, hn, hn.trans hnorm⟩, hrz⟩
    · rintro ⟨⟨hy, hl, _, hn, _⟩, hrz⟩
      exact ⟨hl, hrz, hy, hn⟩

-- C5 (canonical P113–123): all actual boundary perturbations and both ambient topologies.
-- Each explicit curve stays in UHP, is outside Q, and approaches the fixed point.
private theorem actual_boundary_geometry :
  interior Q = T ∧ frontier Q = Q \ T ∧
  interior ((Subtype.val : UHP → ℂ) ⁻¹' Q) =
    (Subtype.val : UHP → ℂ) ⁻¹' T ∧
  frontier ((Subtype.val : UHP → ℂ) ⁻¹' Q) =
    (Subtype.val : UHP → ℂ) ⁻¹' (Q \ T) ∧
  (∀ z ∈ Q, z.re = α →
    (∀ t : ℝ, 0 < t → 0 < (z - (t : ℂ)).im ∧ z - (t : ℂ) ∉ Q) ∧
    Tendsto (fun t : ℝ => z - (t : ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z ∈ Q, z.re = -1 / 2 →
    (∀ t : ℝ, 0 < t → 0 < (z + (t : ℂ)).im ∧ z + (t : ℂ) ∉ Q) ∧
    Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z ∈ Q, ‖z + 1‖ = 1 →
    (∀ t : ℝ, 0 < t → t < 1 →
      (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im = (1 - t) * z.im ∧
      0 < (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im ∧
      ‖(-1 + ((1 - t : ℝ) : ℂ) * (z + 1)) + 1‖ = 1 - t ∧
      -1 + ((1 - t : ℝ) : ℂ) * (z + 1) ∉ Q) ∧
    Tendsto (fun t : ℝ => -1 + ((1 - t : ℝ) : ℂ) * (z + 1))
      (𝓝[>] 0) (𝓝 z)) := by
  -- Each horizontal curve is outside for every positive displacement.
  have hleft (z : ℂ) (hz : z ∈ Q) (he : z.re = α) :
      (∀ t : ℝ, 0 < t → 0 < (z - (t : ℂ)).im ∧ z - (t : ℂ) ∉ Q) ∧
      Tendsto (fun t : ℝ => z - (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    constructor
    · intro t ht
      refine ⟨by simpa using hz.1, ?_⟩
      intro hq
      have hh := hq.2.1
      simp only [Complex.sub_re, Complex.ofReal_re, he] at hh
      linarith
    · have hc : Continuous (fun t : ℝ => z - (t : ℂ)) :=
        continuous_const.sub Complex.continuous_ofReal
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hright (z : ℂ) (hz : z ∈ Q) (he : z.re = -1 / 2) :
      (∀ t : ℝ, 0 < t → 0 < (z + (t : ℂ)).im ∧ z + (t : ℂ) ∉ Q) ∧
      Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    constructor
    · intro t ht
      refine ⟨by simpa using hz.1, ?_⟩
      intro hq
      have hh := hq.2.2.1
      simp only [Complex.add_re, Complex.ofReal_re, he] at hh
      linarith
    · have hc : Continuous (fun t : ℝ => z + (t : ℂ)) :=
        continuous_const.add Complex.continuous_ofReal
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  -- The circle contraction needs precisely 0 < t < 1.
  have hcircle (z : ℂ) (hz : z ∈ Q) (hn : ‖z + 1‖ = 1) :
      (∀ t : ℝ, 0 < t → t < 1 →
        (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im = (1 - t) * z.im ∧
        0 < (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im ∧
        ‖(-1 + ((1 - t : ℝ) : ℂ) * (z + 1)) + 1‖ = 1 - t ∧
        -1 + ((1 - t : ℝ) : ℂ) * (z + 1) ∉ Q) ∧
      Tendsto (fun t : ℝ => -1 + ((1 - t : ℝ) : ℂ) * (z + 1))
        (𝓝[>] 0) (𝓝 z) := by
    constructor
    · intro t ht ht1
      have him : (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im = (1 - t) * z.im := by simp
      have hnorm : ‖(-1 + ((1 - t : ℝ) : ℂ) * (z + 1)) + 1‖ = 1 - t := by
        have heq : (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)) + 1 =
            ((1 - t : ℝ) : ℂ) * (z + 1) := by ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (sub_pos.mpr ht1), hn, mul_one]
      refine ⟨him, by rw [him]; exact mul_pos (sub_pos.mpr ht1) hz.1, hnorm, ?_⟩
      intro hq
      have hh := hq.2.2.2
      rw [hnorm] at hh
      linarith
    · have hc : Continuous (fun t : ℝ => -1 + ((1 - t : ℝ) : ℂ) * (z + 1)) :=
        continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).mul continuous_const)
      simpa using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  -- Apply the checked eventual-neighborhood argument at this actual Q.
  have hnot (z : ℂ) (g : ℝ → ℂ) (hg : Tendsto g (𝓝[>] 0) (𝓝 z))
      (hout : ∀ t : ℝ, 0 < t → t < 1 → g t ∉ Q) : z ∉ interior Q := by
    intro hz
    have he := hg.eventually (mem_interior_iff_mem_nhds.mp hz)
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, hq, ht⟩ := (he.and ht).exists
    exact hout t ht.1 ht.2 hq
  have hTQ : T ⊆ Q := by
    intro z hz
    exact ⟨hz.2.2.1, le_of_lt hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2.2⟩
  have hi : interior Q = T := by
    apply Subset.antisymm
    · intro z hz
      have hq : z ∈ Q := interior_subset hz
      by_contra hn
      have hw : z ∈ F := by rw [← q_weak]; exact hq
      rcases (W4W1.NativeCompactifiedDomain.boundary_classification.2.1 z hw).mp hn with
        hl | hr | hc
      · exact hnot z _ (hleft z hq hl).2 (fun t ht _ => ((hleft z hq hl).1 t ht).2) hz
      · exact hnot z _ (hright z hq hr).2 (fun t ht _ => ((hright z hq hr).1 t ht).2) hz
      · exact hnot z _ (hcircle z hq hc).2
          (fun t ht ht1 => ((hcircle z hq hc).1 t ht ht1).2.2.2) hz
    · exact interior_maximal hTQ W4W1.NativeCompactifiedDomain.topology_properties.1
  have hclosed : IsClosed Q := by
    rw [q_weak]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_const ((continuous_id.add continuous_const).norm))))
  have hf : frontier Q = Q \ T := by rw [hclosed.frontier_eq, hi]
  have hu : IsOpen UHP := isOpen_lt continuous_const Complex.continuous_im
  have ho := hu.isOpenEmbedding_subtypeVal.isOpenMap
  refine ⟨hi, hf, ?_, ?_, hleft, hright, hcircle⟩
  · rw [← ho.preimage_interior_eq_interior_preimage continuous_subtype_val, hi]
  · rw [← ho.preimage_frontier_eq_frontier_preimage continuous_subtype_val, hf]

/-- Finite half-Ford geometry with the prescribed finite embedding and inverse.
All statements concern the fixed region and its compactified closure; no
analytic map, signed normalization or global realization is assumed. -/
theorem geometry :
  Q = F ∧
  (∀ z ∈ F, r ≤ z.im ∧ 0 < r ∧ 0 < z.im) ∧
  IsClosed Q ∧ closure T = Q ∧
  Q = FF ∩ {z : ℂ | z.re ≤ -1 / 2} ∧
  T = FFo ∩ {z : ℂ | z.re < -1 / 2} ∧
  (∀ z : Q, ((finiteHomeomorph z : K) : OnePoint ℂ) = ((z : ℂ) : OnePoint ℂ)) ∧
  (∀ x : finitePart, (((finiteHomeomorph.symm x : Q) : ℂ) : OnePoint ℂ) =
    ((x : K) : OnePoint ℂ)) ∧
  (∀ x : finitePart, ∀ z : ℂ,
    (finiteHomeomorph.symm x : ℂ) = z ↔ ((x : K) : OnePoint ℂ) = (z : OnePoint ℂ)) ∧
  (∀ z : Q, ((finiteHomeomorph z : K) : OnePoint ℂ) ≠ OnePoint.infty) ∧
  (∀ x : finitePart, (finiteHomeomorph.symm x : ℂ) ∈ Q) ∧
  Continuous finiteHomeomorph ∧ Continuous finiteHomeomorph.symm ∧
  (∀ z : Q, finiteHomeomorph.symm (finiteHomeomorph z) = z) ∧
  (∀ x : finitePart, finiteHomeomorph (finiteHomeomorph.symm x) = x) ∧
  (∀ z : Q, (finiteHomeomorph z : K) ∈ D ↔ (z : ℂ) ∈ T) ∧
  (fun z : Q => (finiteHomeomorph z : K)) ⁻¹' D = {z : Q | (z : ℂ) ∈ T} ∧
  (fun z : Q => (finiteHomeomorph z : K)) '' {z : Q | (z : ℂ) ∈ T} = D ∧
  (fun z : Q => (finiteHomeomorph z : K)) '' {z : Q | (z : ℂ) ∉ T} =
    {x : K | x ∉ D ∧ (x : OnePoint ℂ) ≠ OnePoint.infty} ∧
  (∀ z : T, ∃ hz : (z : ℂ) ∈ Q, (finiteHomeomorph ⟨z, hz⟩ : K) = (j z : K)) ∧
  (∃ h₀ : W4W1.NativeCornerThree.corner ∈ Q,
    ∃ h₁ : W4W1.NativeCornerFour.corner ∈ Q,
      ((finiteHomeomorph ⟨_, h₀⟩ : K) : OnePoint ℂ) =
        (W4W1.NativeCornerThree.corner : OnePoint ℂ) ∧
      ((finiteHomeomorph ⟨_, h₁⟩ : K) : OnePoint ℂ) =
        (W4W1.NativeCornerFour.corner : OnePoint ℂ)) ∧
  interior Q = T ∧ frontier Q = Q \ T ∧
  interior ((Subtype.val : UHP → ℂ) ⁻¹' Q) = (Subtype.val : UHP → ℂ) ⁻¹' T ∧
  frontier ((Subtype.val : UHP → ℂ) ⁻¹' Q) = (Subtype.val : UHP → ℂ) ⁻¹' (Q \ T) ∧
  (∀ z ∈ Q, z.re = α →
    (∀ t : ℝ, 0 < t → 0 < (z - (t : ℂ)).im ∧ z - (t : ℂ) ∉ Q) ∧
    Tendsto (fun t : ℝ => z - (t : ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z ∈ Q, z.re = -1 / 2 →
    (∀ t : ℝ, 0 < t → 0 < (z + (t : ℂ)).im ∧ z + (t : ℂ) ∉ Q) ∧
    Tendsto (fun t : ℝ => z + (t : ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z ∈ Q, ‖z + 1‖ = 1 →
    (∀ t : ℝ, 0 < t → t < 1 →
      (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im = (1 - t) * z.im ∧
      0 < (-1 + ((1 - t : ℝ) : ℂ) * (z + 1)).im ∧
      ‖(-1 + ((1 - t : ℝ) : ℂ) * (z + 1)) + 1‖ = 1 - t ∧
      -1 + ((1 - t : ℝ) : ℂ) * (z + 1) ∉ Q) ∧
    Tendsto (fun t : ℝ => -1 + ((1 - t : ℝ) : ℂ) * (z + 1))
      (𝓝[>] 0) (𝓝 z)) := by
  have forward (z : Q) : ((finiteHomeomorph z : K) : OnePoint ℂ) =
      ((z : ℂ) : OnePoint ℂ) := by
    let S : Set (OnePoint ℂ) := {x | x ∈ K ∧ x ≠ OnePoint.infty}
    let h : S ⊆ Set.range (Subtype.val : K → OnePoint ℂ) :=
      fun x hx => ⟨⟨x, hx.1⟩, rfl⟩
    let g := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange h
    let y : S := ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage Q).trans
      (Homeomorph.setCongr finite_image)) z
    change ((g (g.symm y) : S) : OnePoint ℂ) = (y : OnePoint ℂ)
    exact congrArg Subtype.val (g.apply_symm_apply y)
  have inverse (x : finitePart) : (((finiteHomeomorph.symm x : Q) : ℂ) : OnePoint ℂ) =
      ((x : K) : OnePoint ℂ) := by
    rw [← forward, finiteHomeomorph.apply_symm_apply]
  have hclosed : IsClosed Q := by
    rw [q_weak]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        ((isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le continuous_const ((continuous_id.add continuous_const).norm))))
  have hclosure : closure T = Q := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    ext z
    exact (W4W1.NativeCompactifiedDomain.closure_geometry.1 z).trans
      (Set.ext_iff.mp q_weak z).symm
  have hiff (z : Q) : (finiteHomeomorph z : K) ∈ D ↔ (z : ℂ) ∈ T := by
    change ((finiteHomeomorph z : K) : OnePoint ℂ) ∈
      RiemannBoundary.onePointDomain T ↔ (z : ℂ) ∈ T
    rw [forward]
    simp [RiemannBoundary.onePointDomain, OnePoint.coe_injective.mem_set_image]
  have hDfinite (x : K) (hx : x ∈ D) : (x : OnePoint ℂ) ≠ OnePoint.infty := by
    change (x : OnePoint ℂ) ∈ RiemannBoundary.onePointDomain T at hx
    exact fun h => OnePoint.infty_notMem_image_coe (h ▸ hx)
  have himage : (fun z : Q => (finiteHomeomorph z : K)) '' {z : Q | (z : ℂ) ∈ T} = D := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hiff z).mpr hz
    · intro hx
      let y : finitePart := ⟨x, hDfinite x hx⟩
      refine ⟨finiteHomeomorph.symm y, ?_, ?_⟩
      · apply (hiff _).mp
        simpa only [Homeomorph.apply_symm_apply] using hx
      · exact congrArg Subtype.val (finiteHomeomorph.apply_symm_apply y)
  have hboundary : (fun z : Q => (finiteHomeomorph z : K)) '' {z : Q | (z : ℂ) ∉ T} =
      {x : K | x ∉ D ∧ (x : OnePoint ℂ) ≠ OnePoint.infty} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun h => hz ((hiff z).mp h), (finiteHomeomorph z).property⟩
    · rintro ⟨hx, hn⟩
      let y : finitePart := ⟨x, hn⟩
      refine ⟨finiteHomeomorph.symm y, ?_, ?_⟩
      · intro hz
        have hh := (hiff (finiteHomeomorph.symm y)).mpr hz
        exact hx (by simpa only [Homeomorph.apply_symm_apply] using hh)
      · exact congrArg Subtype.val (finiteHomeomorph.apply_symm_apply y)
  have hj (z : T) : ∃ hz : (z : ℂ) ∈ Q,
      (finiteHomeomorph ⟨z, hz⟩ : K) = (j z : K) := by
    have hz : (z : ℂ) ∈ Q :=
      ⟨z.property.2.2.1, le_of_lt z.property.1, le_of_lt z.property.2.1,
        le_of_lt z.property.2.2.2⟩
    refine ⟨hz, ?_⟩
    apply Subtype.ext
    exact (forward ⟨z, hz⟩).trans
      (W4W1.NativeCompactifiedDomain.domainHomeomorph_coordinates.1 z).symm
  have hmarks := W4W1.NativeCompactifiedDomain.boundary_classification
  have h₀ : W4W1.NativeCornerThree.corner ∈ Q := q_weak.symm ▸ hmarks.2.2.2.2.1.1
  have h₁ : W4W1.NativeCornerFour.corner ∈ Q := q_weak.symm ▸ hmarks.2.2.2.1.1
  refine ⟨q_weak, W4W1.NativeCompactifiedDomain.boundary_classification.1,
    hclosed, hclosure, actual_ford_comparison.1, actual_ford_comparison.2,
    forward, inverse, ?_, (fun z => (finiteHomeomorph z).property),
    (fun x => (finiteHomeomorph.symm x).property), finiteHomeomorph.continuous,
    finiteHomeomorph.symm.continuous, finiteHomeomorph.symm_apply_apply,
    finiteHomeomorph.apply_symm_apply, hiff, ?_, himage, hboundary, hj,
    ⟨h₀, h₁, forward _, forward _⟩, actual_boundary_geometry⟩
  · intro x z
    constructor
    · intro h; rw [← inverse x, h]
    · intro h; exact OnePoint.coe_injective ((inverse x).trans h)
  · ext z; exact hiff z

end W4W1.NativeHalfFord

namespace W4W1.NativeHalfFord
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => W4W1.NativeCompactifiedDomain.compactClosure
local notation "D" => W4W1.NativeCompactifiedDomain.finiteDomain
local notation "j" => W4W1.NativeCompactifiedDomain.domainHomeomorph
local notation "B" => Metric.closedBall (0 : ℂ) 1
local notation "Δ" => Metric.ball (0 : ℂ) 1
local notation "UHP" => (Set.ofPred (fun z : ℂ => 0 < Complex.im z))

/-- The actual infinity mark identifies the finite compactified region with its puncture. -/
private def punctureIdentification (pInf : K)
    (hpInf : (pInf : OnePoint ℂ) = OnePoint.infty) :
    finitePart ≃ₜ {x : K | x ≠ pInf} :=
  Homeomorph.setCongr (by
    ext x
    change ((x : OnePoint ℂ) ≠ OnePoint.infty) ↔ x ≠ pInf
    constructor
    · intro hx he; exact hx (congrArg Subtype.val he |>.trans hpInf)
    · intro hx he
      apply hx
      apply Subtype.ext
      exact he.trans hpInf.symm)

/-- C6: compose the finite identification with the supplied closed-disc normalization.
The map and ordered marks are unchanged; the half-plane retains its actual orientation. -/
def finiteNormalization (H : K ≃ₜ B) (p₀ p₁ pInf : K)
    (hpInf : (pInf : OnePoint ℂ) = OnePoint.infty)
    (h01 : p₀ ≠ p₁) (h0i : p₀ ≠ pInf) (h1i : p₁ ≠ pInf)
    (hu₀ : ‖(H p₀ : ℂ)‖ = 1) (hu₁ : ‖(H p₁ : ℂ)‖ = 1)
    (huInf : ‖(H pInf : ℂ)‖ = 1) :
    Q ≃ₜ RiemannSphere.closedOrientedHalfPlane
      (RiemannSphere.MobiusCircle.orientation (H p₀) (H p₁) (H pInf)) :=
  (finiteHomeomorph.trans (punctureIdentification pInf hpInf)).trans
    (TriangleRiemannNormalization.normalizationHomeomorph
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf)

/-- C6–C11: the same supplied e/f/H determine the full finite signed-map receipt.
Properness and the zero-extension properties are scoped to Q; differentiability
uses the original f only on T. No global analytic realization is asserted. -/
theorem supplied_signed_map
    (e : T ≃ₜ Δ) (f : ℂ → ℂ)
    (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T)
    (H : K ≃ₜ B)
    (hHf : ∀ z : T, (H (j z) : ℂ) = f z)
    (hHlt : ∀ x : K, ‖(H x : ℂ)‖ < 1 ↔ x ∈ D)
    (hHeq : ∀ x : K, ‖(H x : ℂ)‖ = 1 ↔ x ∉ D)
    (p₀ p₁ pInf : K)
    (hp₀ : (p₀ : OnePoint ℂ) = (W4W1.NativeCornerThree.corner : OnePoint ℂ))
    (hp₁ : (p₁ : OnePoint ℂ) = (W4W1.NativeCornerFour.corner : OnePoint ℂ))
    (hpInf : (pInf : OnePoint ℂ) = OnePoint.infty)
    (hb₀ : p₀ ∉ D) (hb₁ : p₁ ∉ D) (hbInf : pInf ∉ D)
    (h01 : p₀ ≠ p₁) (h0i : p₀ ≠ pInf) (h1i : p₁ ≠ pInf)
    (hu₀ : ‖(H p₀ : ℂ)‖ = 1) (hu₁ : ‖(H p₁ : ℂ)‖ = 1)
    (huInf : ‖(H pInf : ℂ)‖ = 1) :
    let a := (H p₀ : ℂ)
    let b := (H p₁ : ℂ)
    let c := (H pInf : ℂ)
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    let k := RiemannSphere.MobiusCircle.orientation a b c
    let M := RiemannSphere.MobiusCircle.crossRatio a b c
    let R := fun w : ℂ => (w * c - d * a) / (w - d)
    let P := RiemannSphere.closedOrientedHalfPlane k
    let V : Set ℂ := {w | 0 < k * w.im}
    let A : Set ℂ := {w | w.im = 0}
    let N := TriangleRiemannNormalization.normalizationHomeomorph
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
    let E := finiteNormalization H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let ε : ℝ := if 0 < k then 1 else -1
    let G : ℂ → ℂ := fun z => @dite ℂ (z ∈ Q) (Classical.propDecidable _) (fun hz => (E ⟨z, hz⟩ : ℂ)) (fun _ => 0)
    let F : UHP → ℂ := fun z => G z
    k ≠ 0 ∧
    (∀ z : Q, ∃ hz : (finiteHomeomorph z : K) ≠ pInf,
      E z = N ⟨finiteHomeomorph z, hz⟩) ∧
    (∀ z : Q, (H (finiteHomeomorph z : K) : ℂ) ≠ c ∧ b - a ≠ 0 ∧
      ((H (finiteHomeomorph z : K) : ℂ) - c) * (b - a) ≠ 0 ∧
      (E z : ℂ) = M (H (finiteHomeomorph z : K)) ∧
      (E z : ℂ) = ((H (finiteHomeomorph z : K) - a) * (b - c)) /
        ((H (finiteHomeomorph z : K) - c) * (b - a))) ∧
    (∀ w : P, (w : ℂ) ≠ d ∧ R w ≠ c ∧ ∃ hr : ‖R w‖ ≤ 1,
      let y : K := H.symm ⟨R w,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩
      ∃ hy : (y : OnePoint ℂ) ≠ OnePoint.infty,
        E.symm w = finiteHomeomorph.symm ⟨y, hy⟩ ∧
        (((E.symm w : Q) : ℂ) : OnePoint ℂ) = (y : OnePoint ℂ) ∧
        (H (finiteHomeomorph (E.symm w) : K) : ℂ) = R w) ∧
    Continuous E ∧ Continuous E.symm ∧
    (∀ z : Q, E.symm (E z) = z) ∧ (∀ w : P, E (E.symm w) = w) ∧
    (∃ h₀ : W4W1.NativeCornerThree.corner ∈ Q,
      ∃ h₁ : W4W1.NativeCornerFour.corner ∈ Q,
        (E ⟨_, h₀⟩ : ℂ) = 0 ∧ (E ⟨_, h₁⟩ : ℂ) = 1) ∧
    (∀ z : Q, (0 < k * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((E z : ℂ).im = 0 ↔ (z : ℂ) ∉ T)) ∧
    (fun z : Q => (E z : ℂ)) ⁻¹' V = {z : Q | (z : ℂ) ∈ T} ∧
    (fun z : Q => (E z : ℂ)) ⁻¹' A = {z : Q | (z : ℂ) ∉ T} ∧
    (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∈ T} = V ∧
    (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∉ T} = A ∧
    (∀ w : P, ((E.symm w : ℂ) ∈ T ↔ (w : ℂ) ∈ V) ∧
      ((E.symm w : ℂ) ∉ T ↔ (w : ℂ) ∈ A)) ∧
    IsClosed P ∧ Continuous (fun z : Q => (E z : ℂ)) ∧
    IsProperMap (fun z : Q => (E z : ℂ)) ∧
    (∀ C : Set ℂ, IsCompact C →
      IsCompact (C ∩ P) ∧ IsCompact ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      (fun z : Q => (E z : ℂ)) ⁻¹' C =
        E.symm '' ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C)) ∧
    (∀ z : T, ∃ hz : (z : ℂ) ∈ Q, ‖f z‖ < 1 ∧ f z ≠ c ∧
      (f z - c) * (b - a) ≠ 0 ∧
      (E ⟨z, hz⟩ : ℂ) = M (f z) ∧
      (E ⟨z, hz⟩ : ℂ) = ((f z - a) * (b - c)) / ((f z - c) * (b - a))) ∧
    DifferentiableOn ℂ (M ∘ f) T ∧ DifferentiableOn ℂ G T ∧
    ε ^ 2 = 1 ∧
    (∀ t : ℝ, (0 ≤ ε * t ↔ 0 ≤ k * t) ∧ (0 < ε * t ↔ 0 < k * t)) ∧
    P = RiemannSphere.closedOrientedHalfPlane ε ∧
    V = {w : ℂ | 0 < ε * w.im} ∧
    Function.Injective (fun z : Q => (E z : ℂ)) ∧
    Set.range (fun z : Q => (E z : ℂ)) = RiemannSphere.closedOrientedHalfPlane ε ∧
    (∀ z : Q, (0 < ε * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((z : ℂ) ∉ T → (E z : ℂ).im = 0)) ∧
    (∀ z : Q, F ⟨z, z.property.1⟩ = (E z : ℂ)) ∧
    IsProperMap (fun z : Q => F ⟨z, z.property.1⟩) ∧
    (∀ z : UHP, (z : ℂ) ∉ Q → F z = 0) ∧
    ContinuousOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) ∧
    Set.InjOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) ∧
    F '' ((Subtype.val : UHP → ℂ) ⁻¹' Q) = RiemannSphere.closedOrientedHalfPlane ε ∧
    (∀ z : UHP, (z : ℂ) ∈ Q →
      ((0 < ε * (F z).im ↔ (z : ℂ) ∈ T) ∧
        ((z : ℂ) ∉ T → (F z).im = 0))) ∧
    (∀ z : T, F ⟨z, z.property.2.2.1⟩ = M (f z)) := by
  classical
  dsimp only
  let a := (H p₀ : ℂ)
  let b := (H p₁ : ℂ)
  let c := (H pInf : ℂ)
  let d := RiemannSphere.MobiusCircle.coefficient a b c
  let k := RiemannSphere.MobiusCircle.orientation a b c
  let M := RiemannSphere.MobiusCircle.crossRatio a b c
  let R := fun w : ℂ => (w * c - d * a) / (w - d)
  let P := RiemannSphere.closedOrientedHalfPlane k
  let V : Set ℂ := {w | 0 < k * w.im}
  let A : Set ℂ := {w | w.im = 0}
  let X := {x : K | x ≠ pInf}
  let L := punctureIdentification pInf hpInf
  let N := TriangleRiemannNormalization.normalizationHomeomorph
    H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
  let E := finiteNormalization H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let ε : ℝ := if 0 < k then 1 else -1
  let G : ℂ → ℂ := fun z => @dite ℂ (z ∈ Q) (Classical.propDecidable _) (fun hz => (E ⟨z, hz⟩ : ℂ)) (fun _ => 0)
  let F : UHP → ℂ := fun z => G z
  obtain ⟨hq, hheight, hqc, hclosure, hFord, hFordo, hJ, hJi, hJu,
    hJpole, hJrange, hJc, hJic, hJl, hJr, hJD, hJpre, hJimage,
    hJboundary, hjj, hmarks, hgeometryRest⟩ := W4W1.NativeHalfFord.geometry
  obtain ⟨hk, hNforward, hNinverse, hNc, hNic, hNl, hNr, hN0, hN1,
    hNstrata, hNpreV, hNpreA, hNimageV, hNimageA, hPint, hPfront, hNf⟩ :=
    W4W1.NativeMarkedNormalization.marked_normalization e f he hf H hHf hHlt hHeq
      p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  have hL (x : finitePart) : (L x : K) = (x : K) := rfl
  have hE (z : Q) : E z = N (L (finiteHomeomorph z)) := rfl
  have hEs (w : P) : (finiteHomeomorph (E.symm w) : K) = (N.symm w : K) := by
    have hh := congrArg (fun x : X => (x : K))
      ((finiteHomeomorph.trans L).apply_symm_apply (N.symm w))
    change (finiteHomeomorph ((finiteHomeomorph.trans L).symm (N.symm w)) : K) = _
    simpa only [Homeomorph.symm_trans_apply,
      Homeomorph.trans_apply, hL] using hh
  have hcompose (z : Q) : ∃ hz : (finiteHomeomorph z : K) ≠ pInf,
      E z = N ⟨finiteHomeomorph z, hz⟩ :=
    ⟨(L (finiteHomeomorph z)).property, hE z⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr
    (TriangleRiemannNormalization.discCoordinate_ne H h01.symm)
  have hforward (z : Q) :
      (H (finiteHomeomorph z : K) : ℂ) ≠ c ∧ b - a ≠ 0 ∧
      ((H (finiteHomeomorph z : K) : ℂ) - c) * (b - a) ≠ 0 ∧
      (E z : ℂ) = M (H (finiteHomeomorph z : K)) ∧
      (E z : ℂ) = ((H (finiteHomeomorph z : K) - a) * (b - c)) /
        ((H (finiteHomeomorph z : K) - c) * (b - a)) := by
    have hh := hNforward (L (finiteHomeomorph z))
    exact ⟨hh.1, hba, hh.2.1, hh.2.2, hh.2.2⟩
  have hinverse (w : P) :
      (w : ℂ) ≠ d ∧ R w ≠ c ∧ ∃ hr : ‖R w‖ ≤ 1,
      let y : K := H.symm ⟨R w,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩
      ∃ hy : (y : OnePoint ℂ) ≠ OnePoint.infty,
        E.symm w = finiteHomeomorph.symm ⟨y, hy⟩ ∧
        (((E.symm w : Q) : ℂ) : OnePoint ℂ) = (y : OnePoint ℂ) ∧
        (H (finiteHomeomorph (E.symm w) : K) : ℂ) = R w := by
    obtain ⟨hw, hrp, hr, hcoord, hne⟩ := hNinverse w
    let y : K := H.symm ⟨R w,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩
    have hy : (y : OnePoint ℂ) ≠ OnePoint.infty := by
      intro heq
      apply hne
      apply Subtype.ext
      exact heq.trans hpInf.symm
    have heq : E.symm w = finiteHomeomorph.symm ⟨y, hy⟩ := by
      apply finiteHomeomorph.injective
      rw [finiteHomeomorph.apply_symm_apply]
      apply Subtype.ext
      exact (hEs w).trans hcoord
    refine ⟨hw, hrp, hr, hy, heq, ?_, ?_⟩
    · rw [heq]; exact hJi ⟨y, hy⟩
    · have hc : (N.symm w : K) = y := hcoord
      rw [hEs, hc]; exact congrArg Subtype.val (H.apply_symm_apply _)
  obtain ⟨hq₀, hq₁, hj₀, hj₁⟩ := hmarks
  have hp0 : (finiteHomeomorph ⟨_, hq₀⟩ : K) = p₀ :=
    Subtype.ext (hj₀.trans hp₀.symm)
  have hp1 : (finiteHomeomorph ⟨_, hq₁⟩ : K) = p₁ :=
    Subtype.ext (hj₁.trans hp₁.symm)
  have hm0 : (E ⟨_, hq₀⟩ : ℂ) = 0 := by
    have hh : L (finiteHomeomorph ⟨_, hq₀⟩) = ⟨p₀, h0i⟩ := Subtype.ext hp0
    rw [hE, hh]; exact hN0
  have hm1 : (E ⟨_, hq₁⟩ : ℂ) = 1 := by
    have hh : L (finiteHomeomorph ⟨_, hq₁⟩) = ⟨p₁, h1i⟩ := Subtype.ext hp1
    rw [hE, hh]; exact hN1
  have hstrata (z : Q) : (0 < k * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((E z : ℂ).im = 0 ↔ (z : ℂ) ∉ T) :=
    ⟨(hNstrata (L (finiteHomeomorph z))).1.trans (hJD z),
      (hNstrata (L (finiteHomeomorph z))).2.trans (not_congr (hJD z))⟩
  have hpreV : (fun z : Q => (E z : ℂ)) ⁻¹' V = {z : Q | (z : ℂ) ∈ T} := by
    ext z; exact (hstrata z).1
  have hpreA : (fun z : Q => (E z : ℂ)) ⁻¹' A = {z : Q | (z : ℂ) ∉ T} := by
    ext z; exact (hstrata z).2
  have himageV : (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∈ T} = V := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hstrata z).1.mpr hz
    · intro hw
      let y : P := ⟨w, show 0 ≤ k * w.im from le_of_lt hw⟩
      refine ⟨E.symm y, ?_, congrArg Subtype.val (E.apply_symm_apply y)⟩
      apply (hstrata _).1.mp
      change 0 < k * w.im at hw
      simpa only [Homeomorph.apply_symm_apply] using hw
  have himageA : (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∉ T} = A := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact (hstrata z).2.mpr hz
    · intro hw
      have hwp : w ∈ P := by change 0 ≤ k * w.im; rw [show w.im = 0 from hw, mul_zero]
      let y : P := ⟨w, hwp⟩
      refine ⟨E.symm y, ?_, congrArg Subtype.val (E.apply_symm_apply y)⟩
      apply (hstrata _).2.mp
      change w.im = 0 at hw
      simpa only [Homeomorph.apply_symm_apply] using hw
  have hinvstrata (w : P) : ((E.symm w : ℂ) ∈ T ↔ (w : ℂ) ∈ V) ∧
      ((E.symm w : ℂ) ∉ T ↔ (w : ℂ) ∈ A) := by
    simpa only [V, A, Set.mem_setOf_eq, Homeomorph.apply_symm_apply] using
      And.intro (hstrata (E.symm w)).1.symm (hstrata (E.symm w)).2.symm
  -- C8/F4: retain actual compact intersection and inverse-image-as-image identity.
  have hclosed : IsClosed P := isClosed_le continuous_const
    (continuous_const.mul Complex.continuous_im)
  have hEC : Continuous (fun z : Q => (E z : ℂ)) := continuous_subtype_val.comp E.continuous
  have hproper : IsProperMap (fun z : Q => (E z : ℂ)) :=
    hclosed.isProperMap_subtypeVal.comp E.isProperMap
  have hcompact (C : Set ℂ) (hC : IsCompact C) :
      IsCompact (C ∩ P) ∧ IsCompact ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      (fun z : Q => (E z : ℂ)) ⁻¹' C =
        E.symm '' ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C) := by
    have hCP : IsCompact (C ∩ P) := hC.inter_right hclosed
    have hPC : IsCompact ((Subtype.val : P → ℂ) ⁻¹' C) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage
        (by simpa using hclosed) hC
    have heq : (fun z : Q => (E z : ℂ)) ⁻¹' C =
        E.symm '' ((Subtype.val : P → ℂ) ⁻¹' C) := by
      ext z
      constructor
      · intro hz; exact ⟨E z, hz, E.symm_apply_apply z⟩
      · rintro ⟨w, hw, rfl⟩
        change (E (E.symm w) : ℂ) ∈ C
        rw [E.apply_symm_apply]
        exact hw
    exact ⟨hCP, hPC, heq, heq.symm ▸ hPC.image E.symm.continuous⟩
  -- C9/F5: the original f, not a new analytic coordinate.
  have htriangle (z : T) : ∃ hz : (z : ℂ) ∈ Q, ‖f z‖ < 1 ∧ f z ≠ c ∧
      (f z - c) * (b - a) ≠ 0 ∧ (E ⟨z, hz⟩ : ℂ) = M (f z) ∧
      (E ⟨z, hz⟩ : ℂ) = ((f z - a) * (b - c)) / ((f z - c) * (b - a)) := by
    obtain ⟨hz, hj⟩ := hjj z
    obtain ⟨_, hfn, hfc, hden, _, _⟩ := hNf z
    have hh := hforward ⟨z, hz⟩
    rw [hj, hHf z] at hh
    exact ⟨hz, hfn, hfc, hden, hh.2.2.2.1, hh.2.2.2.2⟩
  have hden (z : ℂ) (hz : z ∈ T) : (f z - c) * (b - a) ≠ 0 :=
    (htriangle ⟨z, hz⟩).choose_spec.2.2.1
  have hanalytic : DifferentiableOn ℂ (M ∘ f) T := by
    change DifferentiableOn ℂ
      (fun z => ((f z - a) * (b - c)) / ((f z - c) * (b - a))) T
    exact ((hf.sub_const a).mul_const (b - c)).div
      ((hf.sub_const c).mul_const (b - a)) hden
  have hGQ (z : Q) : G z = (E z : ℂ) := by simp [G, z.property]
  have hGT (z : ℂ) (hz : z ∈ T) : G z = M (f z) := by
    obtain ⟨hqz, _, _, _, heq, _⟩ := htriangle ⟨z, hz⟩
    simpa [G, hqz] using heq
  have hGanalytic : DifferentiableOn ℂ G T := hanalytic.congr hGT
  -- C10/F6: sign changes the target description, not E.
  have heps : ε ^ 2 = 1 := by by_cases h : 0 < k <;> simp [ε, h]
  have hsign (t : ℝ) : (0 ≤ ε * t ↔ 0 ≤ k * t) ∧ (0 < ε * t ↔ 0 < k * t) := by
    by_cases h : 0 < k
    · simp [ε, h, mul_nonneg_iff_of_pos_left h, mul_pos_iff_of_pos_left h]
    · have hn : k < 0 := lt_of_le_of_ne (le_of_not_gt h) hk
      simp [ε, h, mul_nonneg_iff, mul_pos_iff, not_le.mpr hn, hn.le, hn]
  have hPeps : P = RiemannSphere.closedOrientedHalfPlane ε := by
    ext w; exact (hsign w.im).1.symm
  have hVeps : V = {w : ℂ | 0 < ε * w.im} := by
    ext w; exact (hsign w.im).2.symm
  have hEinj : Function.Injective (fun z : Q => (E z : ℂ)) :=
    Subtype.coe_injective.comp E.injective
  have hErange : Set.range (fun z : Q => (E z : ℂ)) = RiemannSphere.closedOrientedHalfPlane ε := by
    rw [← hPeps]
    ext w
    constructor
    · rintro ⟨z, rfl⟩; exact (E z).property
    · intro hw; exact ⟨E.symm ⟨w, hw⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩
  have hsigned (z : Q) : (0 < ε * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((z : ℂ) ∉ T → (E z : ℂ).im = 0) :=
    ⟨(hsign _).2.trans (hstrata z).1, (hstrata z).2.mpr⟩
  -- C11/F7: the only totalization is a zero extension; all properties stay scoped.
  have hFQ (z : Q) : F ⟨z, z.property.1⟩ = (E z : ℂ) := hGQ z
  have hFoff (z : UHP) (hz : (z : ℂ) ∉ Q) : F z = 0 := by simp [F, G, hz]
  have hFcontinuous : ContinuousOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun z : ((Subtype.val : UHP → ℂ) ⁻¹' Q) =>
        (E ⟨(z : UHP), z.property⟩ : ℂ)) :=
      hEC.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    convert hc using 1
    funext z
    exact hFQ ⟨(z : UHP), z.property⟩
  have hFinj : Set.InjOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) := by
    intro z hz w hw heq
    apply Subtype.ext
    have hh : (⟨(z : ℂ), hz⟩ : Q) = ⟨(w : ℂ), hw⟩ :=
      hEinj ((hFQ ⟨z, hz⟩).symm.trans (heq.trans (hFQ ⟨w, hw⟩)))
    exact congrArg (fun x : Q => (x : ℂ)) hh
  have hFimage : F '' ((Subtype.val : UHP → ℂ) ⁻¹' Q) = RiemannSphere.closedOrientedHalfPlane ε := by
    rw [← hErange]
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, (hFQ ⟨z, hz⟩).symm⟩
    · rintro ⟨z, rfl⟩; exact ⟨⟨z, z.property.1⟩, z.property, hFQ z⟩
  have hFstrata (z : UHP) (hz : (z : ℂ) ∈ Q) :
      (0 < ε * (F z).im ↔ (z : ℂ) ∈ T) ∧ ((z : ℂ) ∉ T → (F z).im = 0) := by
    simpa [F, G, hz] using hsigned ⟨z, hz⟩
  have hFT (z : T) : F ⟨z, z.property.2.2.1⟩ = M (f z) := hGT z z.property
  exact ⟨hk, hcompose, hforward, hinverse, E.continuous, E.symm.continuous,
    E.symm_apply_apply, E.apply_symm_apply, ⟨hq₀, hq₁, hm0, hm1⟩,
    hstrata, hpreV, hpreA, himageV, himageA, hinvstrata, hclosed, hEC,
    hproper, hcompact, htriangle, hanalytic, hGanalytic, heps, hsign,
    hPeps, hVeps, hEinj, hErange, hsigned, hFQ,
    (by convert hproper using 1; funext z; exact hFQ z), hFoff,
    hFcontinuous, hFinj, hFimage, hFstrata, hFT⟩

-- C12: one existing pair, one extension, then the same supplied-map theorem.
/-- C12: choose the existing native interior pair once, extend it once, and apply
the complete signed-map receipt to that same tuple. This is a scoped finite
receipt, not a reflection, gluing, or global complex-structure assertion. -/
theorem exists_signed_map :
  ∃ (e : T ≃ₜ Δ) (f : ℂ → ℂ),
    ∃ (he : ∀ z : T, f z = (e z : ℂ)) (hf : DifferentiableOn ℂ f T)
      (H : K ≃ₜ B)
      (hHf : ∀ z : T, (H (j z) : ℂ) = f z)
      (hHlt : ∀ x : K, ‖(H x : ℂ)‖ < 1 ↔ x ∈ D)
      (hHeq : ∀ x : K, ‖(H x : ℂ)‖ = 1 ↔ x ∉ D)
      (p₀ p₁ pInf : K)
      (hp₀ : (p₀ : OnePoint ℂ) = (W4W1.NativeCornerThree.corner : OnePoint ℂ))
      (hp₁ : (p₁ : OnePoint ℂ) = (W4W1.NativeCornerFour.corner : OnePoint ℂ))
      (hpInf : (pInf : OnePoint ℂ) = OnePoint.infty)
      (hb₀ : p₀ ∉ D) (hb₁ : p₁ ∉ D) (hbInf : pInf ∉ D)
      (h01 : p₀ ≠ p₁) (h0i : p₀ ≠ pInf) (h1i : p₁ ≠ pInf)
      (hu₀ : ‖(H p₀ : ℂ)‖ = 1) (hu₁ : ‖(H p₁ : ℂ)‖ = 1)
      (huInf : ‖(H pInf : ℂ)‖ = 1),
    let a := (H p₀ : ℂ)
    let b := (H p₁ : ℂ)
    let c := (H pInf : ℂ)
    let d := RiemannSphere.MobiusCircle.coefficient a b c
    let k := RiemannSphere.MobiusCircle.orientation a b c
    let M := RiemannSphere.MobiusCircle.crossRatio a b c
    let R := fun w : ℂ => (w * c - d * a) / (w - d)
    let P := RiemannSphere.closedOrientedHalfPlane k
    let V : Set ℂ := {w | 0 < k * w.im}
    let A : Set ℂ := {w | w.im = 0}
    let N := TriangleRiemannNormalization.normalizationHomeomorph
      H p₀ p₁ pInf h01 h0i h1i hu₀ hu₁ huInf
    let E := finiteNormalization H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let ε : ℝ := if 0 < k then 1 else -1
    let G : ℂ → ℂ := fun z => @dite ℂ (z ∈ Q) (Classical.propDecidable _) (fun hz => (E ⟨z, hz⟩ : ℂ)) (fun _ => 0)
    let F : UHP → ℂ := fun z => G z
    k ≠ 0 ∧
    (∀ z : Q, ∃ hz : (finiteHomeomorph z : K) ≠ pInf,
      E z = N ⟨finiteHomeomorph z, hz⟩) ∧
    (∀ z : Q, (H (finiteHomeomorph z : K) : ℂ) ≠ c ∧ b - a ≠ 0 ∧
      ((H (finiteHomeomorph z : K) : ℂ) - c) * (b - a) ≠ 0 ∧
      (E z : ℂ) = M (H (finiteHomeomorph z : K)) ∧
      (E z : ℂ) = ((H (finiteHomeomorph z : K) - a) * (b - c)) /
        ((H (finiteHomeomorph z : K) - c) * (b - a))) ∧
    (∀ w : P, (w : ℂ) ≠ d ∧ R w ≠ c ∧ ∃ hr : ‖R w‖ ≤ 1,
      let y : K := H.symm ⟨R w,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hr⟩
      ∃ hy : (y : OnePoint ℂ) ≠ OnePoint.infty,
        E.symm w = finiteHomeomorph.symm ⟨y, hy⟩ ∧
        (((E.symm w : Q) : ℂ) : OnePoint ℂ) = (y : OnePoint ℂ) ∧
        (H (finiteHomeomorph (E.symm w) : K) : ℂ) = R w) ∧
    Continuous E ∧ Continuous E.symm ∧
    (∀ z : Q, E.symm (E z) = z) ∧ (∀ w : P, E (E.symm w) = w) ∧
    (∃ h₀ : W4W1.NativeCornerThree.corner ∈ Q,
      ∃ h₁ : W4W1.NativeCornerFour.corner ∈ Q,
        (E ⟨_, h₀⟩ : ℂ) = 0 ∧ (E ⟨_, h₁⟩ : ℂ) = 1) ∧
    (∀ z : Q, (0 < k * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((E z : ℂ).im = 0 ↔ (z : ℂ) ∉ T)) ∧
    (fun z : Q => (E z : ℂ)) ⁻¹' V = {z : Q | (z : ℂ) ∈ T} ∧
    (fun z : Q => (E z : ℂ)) ⁻¹' A = {z : Q | (z : ℂ) ∉ T} ∧
    (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∈ T} = V ∧
    (fun z : Q => (E z : ℂ)) '' {z : Q | (z : ℂ) ∉ T} = A ∧
    (∀ w : P, ((E.symm w : ℂ) ∈ T ↔ (w : ℂ) ∈ V) ∧
      ((E.symm w : ℂ) ∉ T ↔ (w : ℂ) ∈ A)) ∧
    IsClosed P ∧ Continuous (fun z : Q => (E z : ℂ)) ∧
    IsProperMap (fun z : Q => (E z : ℂ)) ∧
    (∀ C : Set ℂ, IsCompact C →
      IsCompact (C ∩ P) ∧ IsCompact ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      (fun z : Q => (E z : ℂ)) ⁻¹' C =
        E.symm '' ((Subtype.val : P → ℂ) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C)) ∧
    (∀ z : T, ∃ hz : (z : ℂ) ∈ Q, ‖f z‖ < 1 ∧ f z ≠ c ∧
      (f z - c) * (b - a) ≠ 0 ∧
      (E ⟨z, hz⟩ : ℂ) = M (f z) ∧
      (E ⟨z, hz⟩ : ℂ) = ((f z - a) * (b - c)) / ((f z - c) * (b - a))) ∧
    DifferentiableOn ℂ (M ∘ f) T ∧ DifferentiableOn ℂ G T ∧
    ε ^ 2 = 1 ∧
    (∀ t : ℝ, (0 ≤ ε * t ↔ 0 ≤ k * t) ∧ (0 < ε * t ↔ 0 < k * t)) ∧
    P = RiemannSphere.closedOrientedHalfPlane ε ∧
    V = {w : ℂ | 0 < ε * w.im} ∧
    Function.Injective (fun z : Q => (E z : ℂ)) ∧
    Set.range (fun z : Q => (E z : ℂ)) = RiemannSphere.closedOrientedHalfPlane ε ∧
    (∀ z : Q, (0 < ε * (E z : ℂ).im ↔ (z : ℂ) ∈ T) ∧
      ((z : ℂ) ∉ T → (E z : ℂ).im = 0)) ∧
    (∀ z : Q, F ⟨z, z.property.1⟩ = (E z : ℂ)) ∧
    IsProperMap (fun z : Q => F ⟨z, z.property.1⟩) ∧
    (∀ z : UHP, (z : ℂ) ∉ Q → F z = 0) ∧
    ContinuousOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) ∧
    Set.InjOn F ((Subtype.val : UHP → ℂ) ⁻¹' Q) ∧
    F '' ((Subtype.val : UHP → ℂ) ⁻¹' Q) = RiemannSphere.closedOrientedHalfPlane ε ∧
    (∀ z : UHP, (z : ℂ) ∈ Q →
      ((0 < ε * (F z).im ↔ (z : ℂ) ∈ T) ∧
        ((z : ℂ) ∉ T → (F z).im = 0))) ∧
    (∀ z : T, F ⟨z, z.property.2.2.1⟩ = M (f z)) := by
  obtain ⟨e, f, hf, he₀⟩ := W4W1.NativeCornerThree.exists_discHomeomorph
  have he : ∀ z : T, f z = (e z : ℂ) := fun z => (he₀ z).symm
  obtain ⟨H, hEu, hHf, hHc, huniq, huniqf, hpre, himage, hHlt, hHeq,
    hany, p₀, p₁, pInf, hp₀, hp₁, hpInf, hb₀, hb₁, hbInf,
    h01, h0i, h1i, hu₀, hu₁, huInf, hab, hac, hbc⟩ :=
    W4W1.NativeClosedDisc.closed_disc_extension e f he hf
  exact ⟨e, f, he, hf, H, hHf, hHlt, hHeq, p₀, p₁, pInf,
    hp₀, hp₁, hpInf, hb₀, hb₁, hbInf, h01, h0i, h1i, hu₀, hu₁, huInf,
    supplied_signed_map e f he hf H hHf hHlt hHeq p₀ p₁ pInf
      hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf⟩

end W4W1.NativeHalfFord
