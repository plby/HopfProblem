/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.NativeHalfFord
noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace W4W1.NativeFordFold
local notation "Q" => W4W1.NativeHalfFord.Q
local notation "T" => W4W1.NativeCornerThree.domain
local notation "α" => W4W1.NativeCornerThree.stripLeft
local notation "r" => (Real.sqrt 2 / 2 : ℝ)
local notation "s" => (Real.sqrt 3 / 2 : ℝ)
local notation "δ" => (-1 / 2 : ℝ)
local notation "U" => (Set.ofPred (fun z : ℂ => 0 < Complex.im z))
local notation "S" => (Set.ofPred (fun z : ℂ => Complex.re z = δ ∧ s ≤ Complex.im z))
local notation "Sp" => (Set.ofPred (fun z : ℂ => Complex.re z = δ ∧ s < Complex.im z))
local notation "q0" => W4W1.NativeCornerThree.corner
local notation "q1" => W4W1.NativeCornerFour.corner

/-- Reflection in the vertical line of real part −1/2. -/
def reflection (z : ℂ) : ℂ := -1 - conj z
/-- The closed finite Ford region in the upper half-plane. -/
def region : Set ℂ := {z | 0 < z.im ∧ α ≤ z.re ∧ z.re ≤ r ∧ 1 ≤ ‖z+1‖ ∧ 1 ≤ ‖z‖}
/-- Its strict inequalities; the upper part of the seam is interior. -/
def strictRegion : Set ℂ := {z | 0 < z.im ∧ α < z.re ∧ z.re < r ∧ 1 < ‖z+1‖ ∧ 1 < ‖z‖}

private theorem actual_reflection_arithmetic :
  (∀ z : ℂ, (reflection z).re = -1-z.re ∧ (reflection z).im = z.im ∧
    ‖reflection z‖ = ‖z+1‖ ∧ ‖reflection z+1‖ = ‖z‖ ∧
    (reflection z = z ↔ z.re = δ)) ∧
  (∀ y : ℝ, (reflection ((α : ℂ)+y*I)).re = r ∧
    (reflection ((r : ℂ)+y*I)).re = α) ∧
  (∀ z : ℂ, (reflection z ∈ region ↔ z ∈ region) ∧
    (reflection z ∈ strictRegion ↔ z ∈ strictRegion))
 := by
  -- C1: reflection preserves height, swaps the two distances and fixes the axis.
  have ha (z : ℂ) :
      (reflection z).re = -1-z.re ∧ (reflection z).im = z.im ∧
      ‖reflection z‖ = ‖z+1‖ ∧ ‖reflection z+1‖ = ‖z‖ ∧
      (reflection z = z ↔ z.re = δ) := by
    have h₁ : reflection z = -conj (z+1) := by simp [reflection]; ring
    have h₂ : reflection z+1 = -conj z := by unfold reflection; ring
    refine ⟨by simp [reflection], by simp [reflection], ?_, ?_, ?_⟩
    · rw [h₁, norm_neg, Complex.norm_conj]
    · rw [h₂, norm_neg, Complex.norm_conj]
    · constructor
      · intro h
        have := congrArg Complex.re h
        simp only [reflection, Complex.sub_re, Complex.neg_re, Complex.one_re,
          Complex.conj_re] at this
        linarith
      · intro h
        apply Complex.ext
        · simp only [reflection, Complex.sub_re, Complex.neg_re, Complex.one_re,
            Complex.conj_re]
          linarith
        · simp [reflection]
  have hα : α = -1-r := by
    unfold W4W1.NativeCornerThree.stripLeft W4W1.NativeCornerThree.width
    ring
  refine ⟨ha, ?_, ?_⟩
  · intro y
    simp only [(ha _).1, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    rw [hα]
    constructor <;> ring
  · intro z
    have hz := ha z
    simp only [region, strictRegion, mem_ofPred_eq, hz.1, hz.2.1,
      hz.2.2.1, hz.2.2.2.1, hα]
    constructor <;> constructor <;>
      rintro ⟨hy, hl, hr, hn₁, hn₀⟩ <;>
      exact ⟨hy, by linarith, by linarith, hn₀, hn₁⟩

private theorem actual_region_arithmetic :
  (∀ z : ℂ, ‖z+1‖^2-‖z‖^2 = 2*z.re+1) ∧
  (∀ z : ℂ, z.re ≤ δ → ‖z+1‖ ≤ ‖z‖) ∧
  Q = region ∩ {z : ℂ | z.re ≤ δ} ∧
  reflection '' Q = region ∩ {z : ℂ | δ ≤ z.re} ∧
  reflection '' Q = {z : ℂ | 0 < z.im ∧ δ ≤ z.re ∧ z.re ≤ r ∧ 1 ≤ ‖z‖} ∧
  region = Q ∪ reflection '' Q ∧
  Q ∩ reflection '' Q = S ∧
  (∀ z ∈ S, reflection z = z ∧ z ∈ Q ∧ z ∉ T) ∧
  strictRegion ∩ {z : ℂ | z.re < δ} = T ∧
  strictRegion ∩ {z : ℂ | δ < z.re} = reflection '' T ∧
  strictRegion ∩ {z : ℂ | z.re = δ} = Sp ∧
  strictRegion = T ∪ Sp ∪ reflection '' T ∧
  Disjoint T Sp ∧ Disjoint T (reflection '' T) ∧ Disjoint Sp (reflection '' T) ∧
  (∀ z ∈ region, z ∉ strictRegion →
    z.re = α ∨ z.re = r ∨ ‖z+1‖ = 1 ∨ ‖z‖ = 1) ∧
  reflection q1 = (r : ℂ) + (r : ℂ)*I ∧ reflection q1 ≠ q1 ∧
  q1 ∈ region \ strictRegion ∧ reflection q1 ∈ region \ strictRegion ∧
  S \ strictRegion = {q0}
 := by
  -- C2–C4: compare the actual circle distances, then split at the fixed axis.
  have hr : 0 < r := by positivity
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = 3/4 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hr2 : r ^ 2 = 1/2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hα : α = -1-r := by
    unfold W4W1.NativeCornerThree.stripLeft W4W1.NativeCornerThree.width
    ring
  have hsq (z : ℂ) : ‖z+1‖^2-‖z‖^2 = 2*z.re+1 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hn (z : ℂ) (hz : z.re ≤ δ) : ‖z+1‖ ≤ ‖z‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [hsq z])
  obtain ⟨ha, _, hinv⟩ := actual_reflection_arithmetic
  have hi (z : ℂ) : reflection (reflection z) = z := by simp [reflection]
  have hleft : Q = region ∩ {z : ℂ | z.re ≤ δ} := by
    ext z
    constructor
    · rintro ⟨hy, hl, hu, hc⟩
      exact ⟨⟨hy, hl, by linarith, hc, hc.trans (hn z hu)⟩, hu⟩
    · rintro ⟨⟨hy, hl, _, hc, _⟩, hu⟩
      exact ⟨hy, hl, hu, hc⟩
  have hright : reflection '' Q = region ∩ {z : ℂ | δ ≤ z.re} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hleft] at hw
      have hx : w.re ≤ δ := hw.2
      exact ⟨(hinv w).1.mpr hw.1, by change δ ≤ (reflection w).re; rw [(ha w).1]; linarith⟩
    · rintro ⟨hz, hx⟩
      refine ⟨reflection z, ?_, hi z⟩
      rw [hleft]
      exact ⟨(hinv z).1.mpr hz, by change (reflection z).re ≤ δ; rw [(ha z).1]; change δ ≤ z.re at hx; linarith⟩
  have hrightlit : reflection '' Q =
      {z : ℂ | 0 < z.im ∧ δ ≤ z.re ∧ z.re ≤ r ∧ 1 ≤ ‖z‖} := by
    ext z
    rw [hright]
    constructor
    · rintro ⟨hz, hx⟩
      exact ⟨hz.1, hx, hz.2.2.1, hz.2.2.2.2⟩
    · rintro ⟨hy, hx, hu, hc⟩
      have hc' : ‖z‖ ≤ ‖z+1‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [hsq z])
      exact ⟨⟨hy, by rw [hα]; linarith, hu, hc.trans hc', hc⟩, hx⟩
  have hcover : region = Q ∪ reflection '' Q := by
    rw [hright, hleft]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union]
    constructor
    · intro hz
      rcases le_total z.re δ with hl | hr
      · exact Or.inl ⟨hz, hl⟩
      · exact Or.inr ⟨hz, hr⟩
    · rintro (h | h) <;> exact h.1
  -- On the axis the squared norm is 1/4+y²; positive height selects y ≥ s.
  have haxis (z : ℂ) (hx : z.re = δ) : ‖z‖^2 = 1/4+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hx]
    ring
  have haxisR (z : ℂ) (hx : z.re = δ) : z ∈ region ↔ s ≤ z.im := by
    constructor
    · intro hz
      have hn0 := hz.2.2.2.2
      have hnpos := norm_nonneg z
      nlinarith [haxis z hx, hz.1]
    · intro hy
      have hn0 : 1 ≤ ‖z‖ := by
        nlinarith [haxis z hx, norm_nonneg z]
      have hn1 : 1 ≤ ‖z+1‖ := by
        nlinarith [hsq z, norm_nonneg (z+1), haxis z hx]
      exact ⟨hs.trans_le hy, by rw [hx,hα]; linarith, by rw [hx]; linarith, hn1, hn0⟩
  have haxisT (z : ℂ) (hx : z.re = δ) : z ∈ strictRegion ↔ s < z.im := by
    constructor
    · intro hz
      have hn0 := hz.2.2.2.2
      nlinarith [haxis z hx, hz.1]
    · intro hy
      have hn0 : 1 < ‖z‖ := by
        nlinarith [haxis z hx, norm_nonneg z]
      have hn1 : 1 < ‖z+1‖ := by
        nlinarith [hsq z, norm_nonneg (z+1), haxis z hx]
      exact ⟨hs.trans hy, by rw [hx,hα]; linarith, by rw [hx]; linarith, hn1, hn0⟩
  have hseam : Q ∩ reflection '' Q = S := by
    rw [hright, hleft]
    ext z
    constructor
    · rintro ⟨⟨hz, hl⟩, _, hr⟩
      have hx : z.re = δ := le_antisymm hl hr
      exact ⟨hx, (haxisR z hx).mp hz⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨(haxisR z hx).mpr hy, hx.le⟩, (haxisR z hx).mpr hy, hx.ge⟩
  have hS (z : ℂ) (hz : z ∈ S) : reflection z = z ∧ z ∈ Q ∧ z ∉ T := by
    refine ⟨(ha z).2.2.2.2.mpr hz.1, ?_, ?_⟩
    · rw [hleft]
      exact ⟨(haxisR z hz.1).mpr hz.2, hz.1.le⟩
    · intro ht
      have := ht.2.1
      linarith [hz.1]
  have hTl : strictRegion ∩ {z : ℂ | z.re < δ} = T := by
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      exact ⟨hz.2.1, hx, hz.1, hz.2.2.2.1⟩
    · rintro ⟨hl, hx, hy, hc⟩
      have hc' : ‖z+1‖ < ‖z‖ :=
        (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [hsq z])
      exact ⟨⟨hy, hl, by linarith, hc, hc.trans hc'⟩, hx⟩
  have hTr : strictRegion ∩ {z : ℂ | δ < z.re} = reflection '' T := by
    ext z
    constructor
    · rintro ⟨hz, hx⟩
      refine ⟨reflection z, ?_, hi z⟩
      rw [← hTl]
      exact ⟨(hinv z).2.mpr hz, by change (reflection z).re < δ; rw [(ha z).1]; change δ < z.re at hx; linarith⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← hTl] at hw
      have hx : w.re < δ := hw.2
      exact ⟨(hinv w).2.mpr hw.1, by change δ < (reflection w).re; rw [(ha w).1]; linarith⟩
  have hTa : strictRegion ∩ {z : ℂ | z.re = δ} = Sp := by
    ext z
    exact ⟨fun h => ⟨h.2, (haxisT z h.2).mp h.1⟩,
      fun h => ⟨(haxisT z h.1).mpr h.2, h.1⟩⟩
  have hsplit : strictRegion = T ∪ Sp ∪ reflection '' T := by
    rw [← hTr, ← hTl, ← hTa]
    ext z
    constructor
    · intro hz
      rcases lt_trichotomy z.re δ with hl | he | hr
      · exact Or.inl (Or.inl ⟨hz, hl⟩)
      · exact Or.inl (Or.inr ⟨hz, he⟩)
      · exact Or.inr ⟨hz, hr⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hd1 : Disjoint T Sp := by
    rw [← hTl, ← hTa, disjoint_left]
    intro z hz hw
    exact (ne_of_lt hz.2) hw.2
  have hd2 : Disjoint T (reflection '' T) := by
    rw [← hTr, ← hTl, disjoint_left]
    intro z hz hw
    have hl : z.re < δ := hz.2
    have hr : δ < z.re := hw.2
    exact (not_lt_of_ge hl.le) hr
  have hd3 : Disjoint Sp (reflection '' T) := by
    rw [← hTa, ← hTr, disjoint_left]
    intro z hz hw
    exact (ne_of_gt hw.2) hz.2
  have hb (z : ℂ) (hz : z ∈ region) (ht : z ∉ strictRegion) :
      z.re = α ∨ z.re = r ∨ ‖z+1‖ = 1 ∨ ‖z‖ = 1 := by
    by_contra h
    simp only [not_or] at h
    exact ht ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1),
      lt_of_le_of_ne hz.2.2.1 h.2.1,
      lt_of_le_of_ne hz.2.2.2.1 (Ne.symm h.2.2.1),
      lt_of_le_of_ne hz.2.2.2.2 (Ne.symm h.2.2.2)⟩
  have hc : reflection q1 = (r : ℂ)+(r : ℂ)*I := by
    apply Complex.ext <;>
      simp [reflection, W4W1.NativeCornerFour.corner, hα] <;> ring
  have hne : reflection q1 ≠ q1 := by
    intro h
    have hx := congrArg Complex.re h
    rw [(ha q1).1] at hx
    change -1-α = α at hx
    rw [hα] at hx
    linarith
  have hq : q1 ∈ region \ strictRegion := by
    have hnorm : ‖q1+1‖ = 1 := by
      have hx : ‖q1+1‖^2 = 1 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
          W4W1.NativeCornerFour.corner, hα]
        nlinarith
      nlinarith [norm_nonneg (q1+1)]
    have hqQ : q1 ∈ Q := ⟨hr, le_rfl, by change α ≤ δ; rw [hα]; linarith, hnorm.ge⟩
    refine ⟨(hleft ▸ hqQ).1, ?_⟩
    intro ht
    exact (lt_irrefl α) ht.2.1
  have hrq : reflection q1 ∈ region \ strictRegion :=
    ⟨(hinv q1).1.mpr hq.1, fun h => hq.2 ((hinv q1).2.mp h)⟩
  have hSq : S \ strictRegion = {q0} := by
    ext z
    constructor
    · rintro ⟨hz, hnz⟩
      have hy : z.im = s := le_antisymm
        (le_of_not_gt (fun h => hnz ((haxisT z hz.1).mpr h))) hz.2
      apply Complex.ext
      · exact hz.1
      · exact hy
    · intro hz
      have he : z = q0 := hz
      subst z
      refine ⟨⟨rfl, le_rfl⟩, ?_⟩
      intro ht
      exact (lt_irrefl s) ((haxisT q0 rfl).mp ht)
  exact ⟨hsq, hn, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hb, hc, hne, hq, hrq, hSq⟩

private theorem actual_outside_arithmetic :
  (∀ z ∈ region, z.re = α → ∀ t : ℝ, 0 < t →
    (z-(t:ℂ)).im = z.im ∧ 0 < (z-(t:ℂ)).im ∧
    (z-(t:ℂ)).re < α ∧ z-(t:ℂ) ∉ region) ∧
  (∀ z ∈ region, z.re = r → ∀ t : ℝ, 0 < t →
    (z+(t:ℂ)).im = z.im ∧ 0 < (z+(t:ℂ)).im ∧
    r < (z+(t:ℂ)).re ∧ z+(t:ℂ) ∉ region) ∧
  (∀ z ∈ region, ‖z+1‖ = 1 → ∀ t : ℝ, 0 < t → t < 1 →
    (-1+((1-t:ℝ):ℂ)*(z+1)).im = (1-t)*z.im ∧
    0 < (-1+((1-t:ℝ):ℂ)*(z+1)).im ∧
    ‖(-1+((1-t:ℝ):ℂ)*(z+1))+1‖ = 1-t ∧
    ‖(-1+((1-t:ℝ):ℂ)*(z+1))+1‖ < 1 ∧
    -1+((1-t:ℝ):ℂ)*(z+1) ∉ region) ∧
  (∀ z ∈ region, ‖z‖ = 1 → ∀ t : ℝ, 0 < t → t < 1 →
    (((1-t:ℝ):ℂ)*z).im = (1-t)*z.im ∧
    0 < (((1-t:ℝ):ℂ)*z).im ∧ ‖((1-t:ℝ):ℂ)*z‖ = 1-t ∧
    ‖((1-t:ℝ):ℂ)*z‖ < 1 ∧ ((1-t:ℝ):ℂ)*z ∉ region)
 := by
  -- C4: horizontal displacements and circle contractions retain positive height.
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz hx t ht
    have him : (z-(t:ℂ)).im = z.im := by simp
    have hre : (z-(t:ℂ)).re < α := by simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    exact ⟨him, him ▸ hz.1, hre, fun h => (not_le_of_gt hre) h.2.1⟩
  · intro z hz hx t ht
    have him : (z+(t:ℂ)).im = z.im := by simp
    have hre : r < (z+(t:ℂ)).re := by simp only [Complex.add_re, Complex.ofReal_re]; linarith
    exact ⟨him, him ▸ hz.1, hre, fun h => (not_le_of_gt hre) h.2.2.1⟩
  · intro z hz hn t ht ht1
    have him : (-1+((1-t:ℝ):ℂ)*(z+1)).im = (1-t)*z.im := by simp
    have hnorm : ‖(-1+((1-t:ℝ):ℂ)*(z+1))+1‖ = 1-t := by
      have he : (-1+((1-t:ℝ):ℂ)*(z+1))+1 = ((1-t:ℝ):ℂ)*(z+1) := by ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht1), hn, mul_one]
    refine ⟨him, by rw [him]; exact mul_pos (sub_pos.mpr ht1) hz.1,
      hnorm, by rw [hnorm]; linarith, ?_⟩
    intro h
    have := h.2.2.2.1
    rw [hnorm] at this
    linarith
  · intro z hz hn t ht ht1
    have him : (((1-t:ℝ):ℂ)*z).im = (1-t)*z.im := by simp
    have hnorm : ‖((1-t:ℝ):ℂ)*z‖ = 1-t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht1), hn, mul_one]
    refine ⟨him, by rw [him]; exact mul_pos (sub_pos.mpr ht1) hz.1,
      hnorm, by rw [hnorm]; linarith, ?_⟩
    intro h
    have := h.2.2.2.2
    rw [hnorm] at this
    linarith

/-- The finite Ford reflection geometry (canonical C1–C4), with both ambient
boundaries and the interior seam retained. This unconditional receipt assumes
no analytic realization, signed map or future reflection action. -/
theorem geometry :
(  (∀ z : ℂ, (reflection z).re = -1-z.re ∧ (reflection z).im = z.im ∧
    ‖reflection z‖ = ‖z+1‖ ∧ ‖reflection z+1‖ = ‖z‖ ∧
    (reflection z = z ↔ z.re = δ)) ∧
  (∀ y : ℝ, (reflection ((α : ℂ)+y*I)).re = r ∧
    (reflection ((r : ℂ)+y*I)).re = α) ∧
  (∀ z : ℂ, (reflection z ∈ region ↔ z ∈ region) ∧
    (reflection z ∈ strictRegion ↔ z ∈ strictRegion))) ∧
(  (∀ z : ℂ, ‖z+1‖^2-‖z‖^2 = 2*z.re+1) ∧
  (∀ z : ℂ, z.re ≤ δ → ‖z+1‖ ≤ ‖z‖) ∧
  Q = region ∩ {z : ℂ | z.re ≤ δ} ∧
  reflection '' Q = region ∩ {z : ℂ | δ ≤ z.re} ∧
  reflection '' Q = {z : ℂ | 0 < z.im ∧ δ ≤ z.re ∧ z.re ≤ r ∧ 1 ≤ ‖z‖} ∧
  region = Q ∪ reflection '' Q ∧
  Q ∩ reflection '' Q = S ∧
  (∀ z ∈ S, reflection z = z ∧ z ∈ Q ∧ z ∉ T) ∧
  strictRegion ∩ {z : ℂ | z.re < δ} = T ∧
  strictRegion ∩ {z : ℂ | δ < z.re} = reflection '' T ∧
  strictRegion ∩ {z : ℂ | z.re = δ} = Sp ∧
  strictRegion = T ∪ Sp ∪ reflection '' T ∧
  Disjoint T Sp ∧ Disjoint T (reflection '' T) ∧ Disjoint Sp (reflection '' T) ∧
  (∀ z ∈ region, z ∉ strictRegion →
    z.re = α ∨ z.re = r ∨ ‖z+1‖ = 1 ∨ ‖z‖ = 1) ∧
  reflection q1 = (r : ℂ) + (r : ℂ)*I ∧ reflection q1 ≠ q1 ∧
  q1 ∈ region \ strictRegion ∧ reflection q1 ∈ region \ strictRegion ∧
  S \ strictRegion = {q0}) ∧
(  (∀ z ∈ region, z.re = α → ∀ t : ℝ, 0 < t →
    (z-(t:ℂ)).im = z.im ∧ 0 < (z-(t:ℂ)).im ∧
    (z-(t:ℂ)).re < α ∧ z-(t:ℂ) ∉ region) ∧
  (∀ z ∈ region, z.re = r → ∀ t : ℝ, 0 < t →
    (z+(t:ℂ)).im = z.im ∧ 0 < (z+(t:ℂ)).im ∧
    r < (z+(t:ℂ)).re ∧ z+(t:ℂ) ∉ region) ∧
  (∀ z ∈ region, ‖z+1‖ = 1 → ∀ t : ℝ, 0 < t → t < 1 →
    (-1+((1-t:ℝ):ℂ)*(z+1)).im = (1-t)*z.im ∧
    0 < (-1+((1-t:ℝ):ℂ)*(z+1)).im ∧
    ‖(-1+((1-t:ℝ):ℂ)*(z+1))+1‖ = 1-t ∧
    ‖(-1+((1-t:ℝ):ℂ)*(z+1))+1‖ < 1 ∧
    -1+((1-t:ℝ):ℂ)*(z+1) ∉ region) ∧
  (∀ z ∈ region, ‖z‖ = 1 → ∀ t : ℝ, 0 < t → t < 1 →
    (((1-t:ℝ):ℂ)*z).im = (1-t)*z.im ∧
    0 < (((1-t:ℝ):ℂ)*z).im ∧ ‖((1-t:ℝ):ℂ)*z‖ = 1-t ∧
    ‖((1-t:ℝ):ℂ)*z‖ < 1 ∧ ((1-t:ℝ):ℂ)*z ∉ region)) ∧
(  (∀ z : ℂ, Tendsto (fun t : ℝ => z-(t:ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z : ℂ, Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z : ℂ, Tendsto (fun t : ℝ => -1+((1-t:ℝ):ℂ)*(z+1)) (𝓝[>] 0) (𝓝 z)) ∧
  (∀ z : ℂ, Tendsto (fun t : ℝ => ((1-t:ℝ):ℂ)*z) (𝓝[>] 0) (𝓝 z))) ∧
(  Function.Involutive reflection ∧ Continuous reflection ∧
  (∃ h : ℂ ≃ₜ ℂ, (∀ z, h z = reflection z) ∧ ∀ z, h.symm z = reflection z) ∧
  (∃ h : U ≃ₜ U, (∀ z, (h z : ℂ) = reflection z) ∧
    ∀ z, (h.symm z : ℂ) = reflection z) ∧
  reflection '' region = region ∧ reflection '' strictRegion = strictRegion ∧
  IsClosed Q ∧ IsClosed (reflection '' Q) ∧ IsClosed region ∧
  IsClosed ((Subtype.val : region → ℂ) ⁻¹' Q) ∧
  IsClosed ((Subtype.val : region → ℂ) ⁻¹' (reflection '' Q)) ∧
  IsOpen strictRegion ∧ interior region = strictRegion ∧
  closure strictRegion = region ∧ frontier region = region \ strictRegion ∧
  interior ((Subtype.val : U → ℂ) ⁻¹' region) = (Subtype.val : U → ℂ) ⁻¹' strictRegion ∧
  closure ((Subtype.val : U → ℂ) ⁻¹' strictRegion) = (Subtype.val : U → ℂ) ⁻¹' region ∧
  frontier ((Subtype.val : U → ℂ) ⁻¹' region) = (Subtype.val : U → ℂ) ⁻¹' (region \ strictRegion) ∧
  q1 ∈ frontier region ∧ reflection q1 ∈ frontier region ∧
  S ∩ frontier region = {q0}) := by
  obtain ⟨ha, he, hinv⟩ := actual_reflection_arithmetic
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary,
    hcorner, hne, hq1, hrq1, hSq0⟩ := actual_region_arithmetic
  obtain ⟨hminus, hplus, hcircle1, hcircle0⟩ := actual_outside_arithmetic
  have hi : Function.Involutive reflection := by
    intro z
    simp [reflection]
  have hc : Continuous reflection := continuous_const.sub Complex.continuous_conj
  let h : ℂ ≃ₜ ℂ :=
    { toFun := reflection
      invFun := reflection
      left_inv := hi
      right_inv := hi
      continuous_toFun := hc
      continuous_invFun := hc }
  let hu : U ≃ₜ U :=
    { toFun := fun z => ⟨reflection z, by change 0 < (reflection z).im; rw [(ha z).2.1]; exact z.property⟩
      invFun := fun z => ⟨reflection z, by change 0 < (reflection z).im; rw [(ha z).2.1]; exact z.property⟩
      left_inv := fun z => Subtype.ext (hi z)
      right_inv := fun z => Subtype.ext (hi z)
      continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk
        (fun z => by change 0 < (reflection z).im; rw [(ha z).2.1]; exact z.property)
      continuous_invFun := (hc.comp continuous_subtype_val).subtype_mk
        (fun z => by change 0 < (reflection z).im; rw [(ha z).2.1]; exact z.property) }
  have hR : reflection '' region = region := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hinv x).1.mpr hx
    · intro hz; exact ⟨reflection z, (hinv z).1.mpr hz, hi z⟩
  have hRo : reflection '' strictRegion = strictRegion := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hinv x).2.mpr hx
    · intro hz; exact ⟨reflection z, (hinv z).2.mpr hz, hi z⟩
  have hQ := W4W1.NativeHalfFord.geometry.2.2.1
  have hT := W4W1.NativeHalfFord.geometry.2.2.2.1
  have hrQ : IsClosed (reflection '' Q) := h.isClosed_image.mpr hQ
  have hclosed : IsClosed region := hcover ▸ hQ.union hrQ
  have ho : IsOpen strictRegion :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_id.add continuous_const).norm)).inter
        (isOpen_lt continuous_const continuous_norm))))
  have hsub : strictRegion ⊆ region := by
    intro z hz
    exact ⟨hz.1, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.le⟩
  have lm (z : ℂ) : Tendsto (fun t : ℝ => z-(t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous (fun t : ℝ => z-(t:ℂ)) := continuous_const.sub Complex.continuous_ofReal
    simpa using c.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have lp (z : ℂ) : Tendsto (fun t : ℝ => z+(t:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous (fun t : ℝ => z+(t:ℂ)) := continuous_const.add Complex.continuous_ofReal
    simpa using c.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have lc1 (z : ℂ) : Tendsto (fun t : ℝ => -1+((1-t:ℝ):ℂ)*(z+1))
      (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous (fun t : ℝ => -1+((1-t:ℝ):ℂ)*(z+1)) :=
      continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const)
    simpa using c.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have lc0 (z : ℂ) : Tendsto (fun t : ℝ => ((1-t:ℝ):ℂ)*z)
      (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous (fun t : ℝ => ((1-t:ℝ):ℂ)*z) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const
    simpa using c.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hnot (z : ℂ) (g : ℝ → ℂ) (hg : Tendsto g (𝓝[>] 0) (𝓝 z))
      (hout : ∀ t : ℝ, 0 < t → t < 1 → g t ∉ region) : z ∉ interior region := by
    intro hz
    have he := hg.eventually (mem_interior_iff_mem_nhds.mp hz)
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, hq, ht⟩ := (he.and ht).exists
    exact hout t ht.1 ht.2 hq
  have hinterior : interior region = strictRegion := by
    apply Subset.antisymm
    · intro z hz
      by_contra hn
      have hzR : z ∈ region := interior_subset hz
      rcases hboundary z hzR hn with hl | hr | h1 | h0
      · exact hnot z _ (lm z) (fun t ht _ => (hminus z hzR hl t ht).2.2.2) hz
      · exact hnot z _ (lp z) (fun t ht _ => (hplus z hzR hr t ht).2.2.2) hz
      · exact hnot z _ (lc1 z) (fun t ht ht1 => (hcircle1 z hzR h1 t ht ht1).2.2.2.2) hz
      · exact hnot z _ (lc0 z) (fun t ht ht1 => (hcircle0 z hzR h0 t ht ht1).2.2.2.2) hz
    · exact interior_maximal hsub ho
  have hTsub : T ⊆ strictRegion := by
    intro z hz
    rw [hsplit]
    exact Or.inl (Or.inl hz)
  have hrTsub : reflection '' T ⊆ strictRegion := by
    intro z hz
    rw [hsplit]
    exact Or.inr hz
  have hclosure : closure strictRegion = region := by
    apply Subset.antisymm (closure_minimal hsub hclosed)
    rw [hcover]
    apply union_subset
    · rw [← hT]
      exact closure_mono hTsub
    · have hh : reflection '' Q = closure (reflection '' T) := by
        rw [← hT]
        exact h.image_closure T
      rw [hh]
      exact closure_mono hrTsub
  have hfrontier : frontier region = region \ strictRegion := by
    rw [hclosed.frontier_eq, hinterior]
  have hopenU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU := hopenU.isOpenEmbedding_subtypeVal.isOpenMap
  have hiU : interior ((Subtype.val : U → ℂ) ⁻¹' region) =
      (Subtype.val : U → ℂ) ⁻¹' strictRegion := by
    rw [← hU.preimage_interior_eq_interior_preimage continuous_subtype_val, hinterior]
  have hcU : closure ((Subtype.val : U → ℂ) ⁻¹' strictRegion) =
      (Subtype.val : U → ℂ) ⁻¹' region := by
    rw [← hU.preimage_closure_eq_closure_preimage continuous_subtype_val, hclosure]
  have hfU : frontier ((Subtype.val : U → ℂ) ⁻¹' region) =
      (Subtype.val : U → ℂ) ⁻¹' (region \ strictRegion) := by
    rw [← hU.preimage_frontier_eq_frontier_preimage continuous_subtype_val, hfrontier]
  have hSq : S ∩ frontier region = {q0} := by
    rw [hfrontier, ← hSq0]
    ext z
    constructor
    · rintro ⟨hz, _, hn⟩; exact ⟨hz, hn⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, (hleft ▸ (hS z hz).2.1).1, hn⟩
  exact ⟨actual_reflection_arithmetic, actual_region_arithmetic,
    actual_outside_arithmetic, ⟨lm, lp, lc1, lc0⟩,
    hi, hc, ⟨h, fun _ => rfl, fun _ => rfl⟩,
    ⟨hu, fun _ => rfl, fun _ => rfl⟩,
    hR, hRo, hQ, hrQ, hclosed, hQ.preimage continuous_subtype_val,
    hrQ.preimage continuous_subtype_val, ho, hinterior, hclosure, hfrontier,
    hiU, hcU, hfU, hfrontier.symm ▸ hq1, hfrontier.symm ▸ hrq1, hSq⟩

end W4W1.NativeFordFold

noncomputable section
set_option autoImplicit false
open Set Filter Topology Complex
open scoped ComplexConjugate
namespace W4W1.NativeFordFold
local notation "Q" => W4W1.NativeHalfFord.Q
local notation "T" => W4W1.NativeCornerThree.domain
local notation "K" => W4W1.NativeCompactifiedDomain.compactClosure
local notation "D" => W4W1.NativeCompactifiedDomain.finiteDomain
local notation "j" => W4W1.NativeCompactifiedDomain.domainHomeomorph
local notation "B" => Metric.closedBall (0 : ℂ) 1
local notation "Δ" => Metric.ball (0 : ℂ) 1
local notation "R" => W4W1.NativeFordFold.region
local notation "R₀" => W4W1.NativeFordFold.strictRegion
local notation "ρ" => W4W1.NativeFordFold.reflection
local notation "δ" => (-1 / 2 : ℝ)
local notation "S" => (Set.ofPred (fun z : ℂ => Complex.re z = δ ∧ Real.sqrt 3 / 2 ≤ Complex.im z))
local notation "Sp" => (Set.ofPred (fun z : ℂ => Complex.re z = δ ∧ Real.sqrt 3 / 2 < Complex.im z))
local notation "q₀" => W4W1.NativeCornerThree.corner
local notation "q₁" => W4W1.NativeCornerFour.corner
local notation "geo" => W4W1.NativeFordFold.geometry
set_option quotPrecheck false in
local notation "ι" => (fun z : Q => (⟨z, by
  have hz := (Set.ext_iff.mp geo.2.1.2.2.1 (z : ℂ)).mp z.property
  exact hz.1⟩ : R))
set_option quotPrecheck false in
local notation "ρR" => (fun z : R => (⟨ρ z, (geo.1.2.2 z).1.mpr z.property⟩ : R))
local notation "ιρ" => (fun z : Q => ρR (ι z))

-- Fixed B1 membership transports: no new geometry hypothesis.
private theorem reflected_mem (z : R) (h : δ ≤ (z : ℂ).re) : ρ z ∈ Q := by
  have hz : (z : ℂ) ∈ ρ '' Q := by
    rw [geo.2.1.2.2.2.1]
    exact ⟨z.property, h⟩
  obtain ⟨w, hw, he⟩ := hz
  rw [← he, geo.2.2.2.2.1 w]
  exact hw

/-- Fold a half-domain map across the fixed axis, evaluating it only at points in its domain. -/
def fold (E : Q → ℂ) (z : R) : ℂ :=
  @dite ℂ ((z : ℂ).re ≤ δ) (Classical.propDecidable _)
    (fun h => E ⟨z, by rw [geo.2.1.2.2.1]; exact ⟨z.property, h⟩⟩)
    (fun h => conj (E ⟨ρ z, reflected_mem z (le_of_not_ge h)⟩))

/-- The two legitimate half-domain evaluations agree because the seam is fixed and its image is real. -/
private theorem actual_agreement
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    ∀ (z : R) (hl : (z : ℂ) ∈ Q) (hr : ρ z ∈ Q),
      (E ⟨z, hl⟩ : ℂ) = conj (E ⟨ρ z, hr⟩ : ℂ) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hk, hcompose, hforward, hinverse, hEC₀, hECinv, hleftinv, hrightinv,
    hmarks, hstrata, hpreV, hpreA, himageV, himageA, hinvstrata, hclosed, hEC,
    hproper, hcompact, htriangle, hanalytic, hGanalytic, heps, hsign,
    hPeps, hVeps, hEinj, hErange, hsigned, hFQ, hFproper, hFoff,
    hFcontinuous, hFinj, hFimage, hFstrata, hFT⟩ :=
    W4W1.NativeHalfFord.supplied_signed_map e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary, hcorner, hne,
    hq1, hrq1, hSq0⟩ := geo.2.1
  intro z hl hr
  have hzright : (z : ℂ) ∈ ρ '' Q :=
    ⟨ρ z, hr, geo.2.2.2.2.1 z⟩
  have hzS : (z : ℂ) ∈ S := hseam ▸ (show (z : ℂ) ∈ Q ∩ ρ '' Q from ⟨hl, hzright⟩)
  obtain ⟨hfix, _, hnT⟩ := hS z hzS
  have hez : (⟨ρ z, hr⟩ : Q) = ⟨z, hl⟩ := Subtype.ext hfix
  change (E ⟨z, hl⟩ : ℂ) = conj (E ⟨ρ z, hr⟩ : ℂ)
  rw [hez]
  exact (Complex.conj_eq_iff_im.mpr ((hstrata ⟨z, hl⟩).2.mpr hnT)).symm


private theorem actual_branches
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    (∀ (z : R) (hl : (z : ℂ) ∈ Q) (hr : ρ z ∈ Q),
      (E ⟨z, hl⟩ : ℂ) = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ (z : R) (hl : (z : ℂ) ∈ Q), F z = (E ⟨z, hl⟩ : ℂ)) ∧
    (∀ (z : R) (hr : ρ z ∈ Q), F z = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ z : Q, F (ι z) = (E z : ℂ)) ∧
    (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) ∧
    (∀ G : R → ℂ,
      (∀ z : Q, G (ι z) = (E z : ℂ)) →
      (∀ z : Q, G (ιρ z) = conj (E z : ℂ)) → G = F) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  have ha := actual_agreement e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  have hl (z : R) (hz : (z : ℂ) ∈ Q) : F z = (E ⟨z, hz⟩ : ℂ) := by
    have hx : (z : ℂ).re ≤ δ := (geo.2.1.2.2.1 ▸ hz).2
    simp only [F, fold, dif_pos hx]
  have hr (z : R) (hz : ρ z ∈ Q) : F z = conj (E ⟨ρ z, hz⟩ : ℂ) := by
    by_cases hx : (z : ℂ).re ≤ δ
    · have hq : (z : ℂ) ∈ Q := by rw [geo.2.1.2.2.1]; exact ⟨z.property, hx⟩
      exact (hl z hq).trans (ha z hq hz)
    · simp only [F, fold, dif_neg hx]
  have hli (z : Q) : F (ι z) = (E z : ℂ) := hl (ι z) z.property
  have hri (z : Q) : F (ιρ z) = conj (E z : ℂ) := by
    have hi : ρ (ρ z) = (z : ℂ) := geo.2.2.2.2.1 z
    have hz : ρ (ρ z) ∈ Q := by rw [hi]; exact z.property
    have he := hr (ιρ z) hz
    have hez : (⟨ρ (ρ z), hz⟩ : Q) = z := Subtype.ext hi
    change F (ιρ z) = conj (E ⟨ρ (ρ z), hz⟩ : ℂ) at he
    rw [hez] at he
    exact he
  refine ⟨ha, hl, hr, hli, hri, ?_⟩
  intro G hG₁ hG₂
  funext z
  have hz : (z : ℂ) ∈ Q ∪ ρ '' Q := geo.2.1.2.2.2.2.2.1 ▸ z.property
  rcases hz with hz | ⟨w, hw, he⟩
  · exact (hG₁ ⟨z, hz⟩).trans (hli ⟨z, hz⟩).symm
  · have he' : ιρ ⟨w, hw⟩ = z := Subtype.ext he
    rw [← he']
    exact (hG₂ ⟨w, hw⟩).trans (hri ⟨w, hw⟩).symm

/-- The opposite half restriction and the two involutions give conjugation equivariance. -/
private theorem actual_equivariance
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    ∀ z : R, F (ρR z) = conj (F z) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨ha, hl, hr, hli, hri, huniq⟩ := actual_branches e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  change (∀ z : Q, F (ι z) = (E z : ℂ)) at hli
  change (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) at hri
  change (∀ (z : R) (hz : (z : ℂ) ∈ Q), F z = (E ⟨z, hz⟩ : ℂ)) at hl
  change (∀ (z : R) (hz : ρ z ∈ Q), F z = conj (E ⟨ρ z, hz⟩ : ℂ)) at hr
  intro z
  have hz : (z : ℂ) ∈ Q ∪ ρ '' Q := geo.2.1.2.2.2.2.2.1 ▸ z.property
  rcases hz with hq | ⟨w, hw, hew⟩
  · exact (hri ⟨z, hq⟩).trans (congrArg conj (hli ⟨z, hq⟩).symm)
  · have hez : ιρ ⟨w, hw⟩ = z := Subtype.ext hew
    have hiR : ρR (ιρ ⟨w, hw⟩) = ι ⟨w, hw⟩ :=
      Subtype.ext (geo.2.2.2.2.1 w)
    change F (ρR z) = conj (F z)
    rw [← hez, hiR, hli, hri, conj_conj]


/-- Reality holds on the full frontier and on the interior seam; the original marks persist. -/
private theorem actual_real_and_marks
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    (∀ z : Q, (F (ι z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    (∀ z : Q, (F (ιρ z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    {z : R | (F z).im = 0} =
      (Subtype.val : R → ℂ) ⁻¹' ((R \ R₀) ∪ S) ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (F z).im = 0) ∧
    (∀ z : R, (z : ℂ) ∈ Sp → (F z).im = 0 ∧ (z : ℂ) ∈ R₀) ∧
    (∃ h₀ : q₀ ∈ R, ∃ h₁ : q₁ ∈ R,
      F ⟨q₀, h₀⟩ = 0 ∧ F ⟨q₁, h₁⟩ = 1 ∧
      F (ρR ⟨q₁, h₁⟩) = 1 ∧ ρR ⟨q₀, h₀⟩ = ⟨q₀, h₀⟩) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨ha, hl, hr, hli, hri, huniq⟩ := actual_branches e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  change (∀ z : Q, F (ι z) = (E z : ℂ)) at hli
  change (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) at hri
  change (∀ (z : R) (hz : (z : ℂ) ∈ Q), F z = (E ⟨z, hz⟩ : ℂ)) at hl
  change (∀ (z : R) (hz : ρ z ∈ Q), F z = conj (E ⟨ρ z, hz⟩ : ℂ)) at hr
  obtain ⟨hk, hcompose, hforward, hinverse, hEC₀, hECinv, hleftinv, hrightinv,
    hmarks, hstrata, hpreV, hpreA, himageV, himageA, hinvstrata, hclosed, hEC,
    hproper, hcompact, htriangle, hanalytic, hGanalytic, heps, hsign,
    hPeps, hVeps, hEinj, hErange, hsigned, hFQ, hFproper, hFoff,
    hFcontinuous, hFinj, hFimage, hFstrata, hFT⟩ :=
    W4W1.NativeHalfFord.supplied_signed_map e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary, hcorner, hne,
    hq1, hrq1, hSq0⟩ := geo.2.1
  have hrealL (z : Q) : (F (ι z)).im = 0 ↔ (z : ℂ) ∉ T := by
    rw [hli]
    exact (hstrata z).2
  have hrealR (z : Q) : (F (ιρ z)).im = 0 ↔ (z : ℂ) ∉ T := by
    rw [hri, Complex.conj_im, neg_eq_zero]
    exact (hstrata z).2
  have hclass (z : Q) : (z : ℂ) ∉ T ↔ (z : ℂ) ∉ R₀ ∨ (z : ℂ) ∈ S := by
    have hz := (Set.ext_iff.mp hleft (z : ℂ)).mp z.property
    by_cases heq : (z : ℂ).re = δ
    · have hs : (z : ℂ) ∈ S := by
        rw [← hseam]
        exact ⟨z.property, (Set.ext_iff.mp hright (z : ℂ)).mpr ⟨hz.1, heq.ge⟩⟩
      exact iff_of_true (hS z hs).2.2 (Or.inr hs)
    · have hlt : (z : ℂ).re < δ := lt_of_le_of_ne hz.2 heq
      constructor
      · intro hn
        left
        intro hi
        exact hn ((Set.ext_iff.mp hTl (z : ℂ)).mp ⟨hi, hlt⟩)
      · rintro (hn | hs)
        · intro ht
          exact hn ((Set.ext_iff.mp hTl (z : ℂ)).mpr ht).1
        · exact (hS z hs).2.2
  have hSiff (z : ℂ) : ρ z ∈ S ↔ z ∈ S := by
    constructor
    · intro hs
      have he := (hS (ρ z) hs).1
      rw [geo.2.2.2.2.1 z] at he
      exact he.symm ▸ hs
    · intro hs
      rw [(hS z hs).1]
      exact hs
  have hreal (z : R) : (F z).im = 0 ↔ (z : ℂ) ∉ R₀ ∨ (z : ℂ) ∈ S := by
    have hz : (z : ℂ) ∈ Q ∪ ρ '' Q := hcover ▸ z.property
    rcases hz with hq | ⟨w, hw, hew⟩
    · exact (hrealL ⟨z, hq⟩).trans (hclass ⟨z, hq⟩)
    · have hez : ιρ ⟨w, hw⟩ = z := Subtype.ext hew
      rw [← hez]
      exact (hrealR ⟨w, hw⟩).trans ((hclass ⟨w, hw⟩).trans
        (or_congr (not_congr (geo.1.2.2 w).2).symm (hSiff w).symm))
  have hlocus : {z : R | (F z).im = 0} =
      (Subtype.val : R → ℂ) ⁻¹' ((R \ R₀) ∪ S) := by
    ext z
    simpa only [Set.mem_ofPred_eq, mem_preimage, mem_union, Set.mem_sdiff, z.property, true_and]
      using hreal z
  have hfront : frontier R = R \ R₀ :=
    geo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨hrealL, hrealR, hlocus, ?_, ?_, ?_⟩
  · intro z hz
    exact (hreal z).mpr (Or.inl ((Set.ext_iff.mp hfront (z : ℂ)).mp hz).2)
  · intro z hz
    exact ⟨(hreal z).mpr (Or.inr ⟨hz.1, hz.2.le⟩),
      ((Set.ext_iff.mp hTa (z : ℂ)).mpr hz).1⟩
  · obtain ⟨hq₀, hq₁, hm₀, hm₁⟩ := hmarks
    have h₀ : q₀ ∈ R := (ι ⟨q₀, hq₀⟩).property
    have h₁ : q₁ ∈ R := (ι ⟨q₁, hq₁⟩).property
    have hf₀ : F ⟨q₀, h₀⟩ = 0 := (hli ⟨q₀, hq₀⟩).trans hm₀
    have hf₁ : F ⟨q₁, h₁⟩ = 1 := (hli ⟨q₁, hq₁⟩).trans hm₁
    refine ⟨h₀, h₁, hf₀, hf₁, ?_, ?_⟩
    · have heq := actual_equivariance e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf ⟨q₁, h₁⟩
      change F (ρR ⟨q₁, h₁⟩) = conj (F ⟨q₁, h₁⟩) at heq
      simpa only [hf₁, map_one] using heq
    · apply Subtype.ext
      exact (geo.1.1 q₀).2.2.2.2.mpr rfl


/-- Each closed half is injective, and their common seam therefore has singleton fibres. -/
private theorem actual_same_half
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' Q) ∧
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)) ∧
    (∀ z : R, (z : ℂ) ∈ S → ∀ w : R, F w = F z ↔ w = z) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨ha, hl, hr, hli, hri, huniq⟩ := actual_branches e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  change (∀ z : Q, F (ι z) = (E z : ℂ)) at hli
  change (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) at hri
  change (∀ (z : R) (hz : (z : ℂ) ∈ Q), F z = (E ⟨z, hz⟩ : ℂ)) at hl
  change (∀ (z : R) (hz : ρ z ∈ Q), F z = conj (E ⟨ρ z, hz⟩ : ℂ)) at hr
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary, hcorner, hne,
    hq1, hrq1, hSq0⟩ := geo.2.1
  have hEinj (z w : Q) (h : (E z : ℂ) = (E w : ℂ)) : z = w :=
    E.injective (Subtype.ext h)
  have hL : Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' Q) := by
    intro z hz w hw heq
    rw [hl z hz, hl w hw] at heq
    exact Subtype.ext (congrArg (fun q : Q => (q : ℂ)) (hEinj ⟨z, hz⟩ ⟨w, hw⟩ heq))
  have hR : Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)) := by
    intro z hz w hw heq
    have hzq := reflected_mem z ((Set.ext_iff.mp hright (z : ℂ)).mp hz).2
    have hwq := reflected_mem w ((Set.ext_iff.mp hright (w : ℂ)).mp hw).2
    rw [hr z hzq, hr w hwq] at heq
    have he := congrArg conj heq
    simp only [conj_conj] at he
    have hzw : ρ z = ρ w :=
      congrArg Subtype.val (hEinj ⟨ρ z, hzq⟩ ⟨ρ w, hwq⟩ he)
    exact Subtype.ext (geo.2.2.2.2.1.injective hzw)
  refine ⟨hL, hR, ?_⟩
  intro z hz w
  have hzs : (z : ℂ) ∈ Q ∩ ρ '' Q := hseam ▸ hz
  constructor
  · intro heq
    have hw : (w : ℂ) ∈ Q ∪ ρ '' Q := hcover ▸ w.property
    rcases hw with hw | hw
    · exact hL hw hzs.1 heq
    · exact hR hw hzs.2 heq
  · rintro rfl
    rfl


/-- Opposite signed imaginary parts cancel only on the real line. Injectivity of the
same normalization then identifies the reflected boundary partner in either order. -/
private theorem actual_opposite_halves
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    (∀ z w : R, (z : ℂ).re < δ → δ < (w : ℂ).re → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀) ∧
    (∀ z w : R, δ < (z : ℂ).re → (w : ℂ).re < δ → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨ha, hl, hr, hli, hri, huniq⟩ := actual_branches e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  change (∀ z : Q, F (ι z) = (E z : ℂ)) at hli
  change (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) at hri
  change (∀ (z : R) (hz : (z : ℂ) ∈ Q), F z = (E ⟨z, hz⟩ : ℂ)) at hl
  change (∀ (z : R) (hz : ρ z ∈ Q), F z = conj (E ⟨ρ z, hz⟩ : ℂ)) at hr
  obtain ⟨hk, hcompose, hforward, hinverse, hEC₀, hECinv, hleftinv, hrightinv,
    hmarks, hstrata, hpreV, hpreA, himageV, himageA, hinvstrata, hclosed, hEC,
    hproper, hcompact, htriangle, hanalytic, hGanalytic, heps, hsign,
    hPeps, hVeps, hEinj, hErange, hsigned, hFQ, hFproper, hFoff,
    hFcontinuous, hFinj, hFimage, hFstrata, hFT⟩ :=
    W4W1.NativeHalfFord.supplied_signed_map e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary, hcorner, hne,
    hq1, hrq1, hSq0⟩ := geo.2.1
  let k := RiemannSphere.MobiusCircle.orientation (H p₀) (H p₁) (H pInf)
  let ε : ℝ := if 0 < k then 1 else -1
  have hε : ε ≠ 0 := by
    change ε ^ 2 = 1 at heps
    intro hzero
    rw [hzero] at heps
    norm_num at heps
  have hLR (z w : R) (hz : (z : ℂ).re < δ) (hw : δ < (w : ℂ).re)
      (heq : F z = F w) :
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀ := by
    have hzq : (z : ℂ) ∈ Q :=
      (Set.ext_iff.mp hleft (z : ℂ)).mpr ⟨z.property, hz.le⟩
    have hwq : ρ w ∈ Q := reflected_mem w hw.le
    have hpos : 0 ≤ ε * (F z).im := by
      rw [hl z hzq]
      exact (hsign (E ⟨z, hzq⟩ : ℂ).im).1.mpr (E ⟨z, hzq⟩).property
    have hneg : ε * (F w).im ≤ 0 := by
      rw [hr w hwq, Complex.conj_im, mul_neg]
      have hh : 0 ≤ ε * (E ⟨ρ w, hwq⟩ : ℂ).im :=
        (hsign (E ⟨ρ w, hwq⟩ : ℂ).im).1.mpr (E ⟨ρ w, hwq⟩).property
      linarith
    have hzero : ε * (F z).im = 0 := le_antisymm (heq ▸ hneg) hpos
    have hzreal : (F z).im = 0 := (mul_eq_zero.mp hzero).resolve_left hε
    have hwreal : (F w).im = 0 := heq ▸ hzreal
    have hureal : (E ⟨ρ w, hwq⟩ : ℂ).im = 0 := by
      rw [hr w hwq, Complex.conj_im] at hwreal
      exact neg_eq_zero.mp hwreal
    have heE : (E ⟨z, hzq⟩ : ℂ) = (E ⟨ρ w, hwq⟩ : ℂ) := by
      rw [hl z hzq, hr w hwq, Complex.conj_eq_iff_im.mpr hureal] at heq
      exact heq
    have hzw : (z : ℂ) = ρ w := congrArg Subtype.val (E.injective (Subtype.ext heE))
    have hwz : w = ρR z := by
      apply Subtype.ext
      change (w : ℂ) = ρ z
      rw [hzw, geo.2.2.2.2.1 w]
    have hnT : (z : ℂ) ∉ T := (hstrata ⟨z, hzq⟩).2.mp (by
      rw [hl z hzq] at hzreal
      exact hzreal)
    exact ⟨hzreal, hwreal, hwz, fun hi =>
      hnT ((Set.ext_iff.mp hTl (z : ℂ)).mp ⟨hi, hz⟩)⟩
  refine ⟨hLR, ?_⟩
  intro z w hz hw heq
  obtain ⟨hwreal, hzreal, hzw, hnot⟩ := hLR w z hw hz heq.symm
  have hwz : w = ρR z := by
    apply Subtype.ext
    have hh := congrArg (fun t : R => ρ (t : ℂ)) hzw
    simpa only [geo.2.2.2.2.1 w] using hh.symm
  refine ⟨hzreal, hwreal, hwz, ?_⟩
  intro hi
  have heval : (z : ℂ) = ρ w := congrArg Subtype.val hzw
  have hh : ρ w ∈ R₀ := heval ▸ hi
  exact hnot ((geo.1.2.2 w).2.mp hh)


/-- The two common-half cases and two strict-opposite cases exhaust all fibres,
including the fixed corner, the distinct quartic corners, and the interior seam. -/
private theorem actual_fibres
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
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    (∀ z w : R, F z = F w ↔ z = w ∨ (w = ρR z ∧ (z : ℂ) ∉ R₀)) ∧
    (∀ z : R, (z : ℂ) ∈ R₀ → F ⁻¹' {F z} = {z}) ∧
    F ⁻¹' {0} = {z : R | (z : ℂ) = q₀} ∧
    F ⁻¹' {1} = {z : R | (z : ℂ) = q₁ ∨ (z : ℂ) = ρ q₁} ∧
    ρ q₁ ≠ q₁ ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (z : ℂ) ≠ q₀ →
      ρR z ≠ z ∧ F ⁻¹' {F z} = {z, ρR z}) ∧
    (∀ z w u : R, F w = F z → F u = F z → w = z ∨ u = z ∨ w = u) := by
  classical
  dsimp only
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨hsq, hnorm, hleft, hright, hrightlit, hcover, hseam, hS,
    hTl, hTr, hTa, hsplit, hd1, hd2, hd3, hboundary, hcorner, hne,
    hq1, hrq1, hSq0⟩ := geo.2.1
  obtain ⟨hL, hR, hseamF⟩ := actual_same_half e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hLR, hRL⟩ := actual_opposite_halves e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨hrealL, hrealR, hlocus, hfrontreal, hSpreal, hmarks⟩ :=
    actual_real_and_marks e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  have hequiv := actual_equivariance e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  change (∀ z : R, F (ρR z) = conj (F z)) at hequiv
  change Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' Q) at hL
  change Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)) at hR
  have hiff (z w : R) : F z = F w ↔ z = w ∨ (w = ρR z ∧ (z : ℂ) ∉ R₀) := by
    constructor
    · intro heq
      by_cases hz : (z : ℂ).re ≤ δ
      · have hzq : (z : ℂ) ∈ Q :=
          (Set.ext_iff.mp hleft (z : ℂ)).mpr ⟨z.property, hz⟩
        by_cases hw : (w : ℂ).re ≤ δ
        · exact Or.inl (hL hzq ((Set.ext_iff.mp hleft (w : ℂ)).mpr ⟨w.property, hw⟩) heq)
        · have hw' : δ < (w : ℂ).re := lt_of_not_ge hw
          by_cases hz' : δ ≤ (z : ℂ).re
          · exact Or.inl (hR ((Set.ext_iff.mp hright (z : ℂ)).mpr ⟨z.property, hz'⟩)
              ((Set.ext_iff.mp hright (w : ℂ)).mpr ⟨w.property, hw'.le⟩) heq)
          · exact Or.inr (hLR z w (lt_of_not_ge hz') hw' heq).2.2
      · have hz' : δ < (z : ℂ).re := lt_of_not_ge hz
        by_cases hw : δ ≤ (w : ℂ).re
        · exact Or.inl (hR ((Set.ext_iff.mp hright (z : ℂ)).mpr ⟨z.property, hz'.le⟩)
            ((Set.ext_iff.mp hright (w : ℂ)).mpr ⟨w.property, hw⟩) heq)
        · exact Or.inr (hRL z w hz' (lt_of_not_ge hw) heq).2.2
    · rintro (rfl | ⟨rfl, hn⟩)
      · rfl
      · have hr : (F z).im = 0 := by
          have hm : z ∈ (Subtype.val : R → ℂ) ⁻¹' ((R \ R₀) ∪ S) :=
            Or.inl ⟨z.property, hn⟩
          exact (Set.ext_iff.mp hlocus z).mpr hm
        exact ((hequiv z).trans (Complex.conj_eq_iff_im.mpr hr)).symm
  have hfront : frontier R = R \ R₀ :=
    geo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hq₀, hq₁, hf₀, hf₁, hfr₁, hfix₀⟩ := hmarks
  change F ⟨q₀, hq₀⟩ = 0 at hf₀
  change F ⟨q₁, hq₁⟩ = 1 at hf₁
  refine ⟨hiff, ?_, ?_, ?_, hne, ?_, ?_⟩
  · intro z hz
    ext w
    change F w = F z ↔ w = z
    constructor
    · intro heq
      rcases (hiff z w).mp heq.symm with he | ⟨_, hn⟩
      · exact he.symm
      · exact False.elim (hn hz)
    · rintro rfl
      rfl
  · ext z
    change F z = 0 ↔ (z : ℂ) = q₀
    rw [← hf₀]
    constructor
    · intro heq
      have hz := (hseamF ⟨q₀, hq₀⟩ (show q₀ ∈ S from ⟨rfl, le_rfl⟩) z).mp heq
      exact congrArg Subtype.val hz
    · intro hz
      exact congrArg F (Subtype.ext hz)
  · ext z
    change F z = 1 ↔ (z : ℂ) = q₁ ∨ (z : ℂ) = ρ q₁
    rw [← hf₁]
    constructor
    · intro heq
      rcases (hiff ⟨q₁, hq₁⟩ z).mp heq.symm with he | ⟨he, _⟩
      · exact Or.inl (congrArg Subtype.val he.symm)
      · exact Or.inr (congrArg Subtype.val he)
    · rintro (hz | hz)
      · exact congrArg F (Subtype.ext hz)
      · exact (hiff ⟨q₁, hq₁⟩ z).mpr (Or.inr ⟨Subtype.ext hz, hq1.2⟩) |>.symm
  · intro z hz hn
    have hznot : (z : ℂ) ∉ R₀ := ((Set.ext_iff.mp hfront (z : ℂ)).mp hz).2
    have hneR : ρR z ≠ z := by
      intro heq
      have haxis : (z : ℂ).re = δ :=
        (geo.1.1 z).2.2.2.2.mp (congrArg Subtype.val heq)
      have hs : (z : ℂ) ∈ S := by
        rw [← hseam]
        exact ⟨(Set.ext_iff.mp hleft (z : ℂ)).mpr ⟨z.property, haxis.le⟩,
          (Set.ext_iff.mp hright (z : ℂ)).mpr ⟨z.property, haxis.ge⟩⟩
      have he : (z : ℂ) ∈ ({q₀} : Set ℂ) := hSq0 ▸ (show (z : ℂ) ∈ S \ R₀ from ⟨hs, hznot⟩)
      exact hn he
    refine ⟨hneR, ?_⟩
    ext w
    change F w = F z ↔ w = z ∨ w = ρR z
    constructor
    · intro heq
      rcases (hiff z w).mp heq.symm with he | ⟨he, _⟩
      · exact Or.inl he.symm
      · exact Or.inr he
    · rintro (rfl | he)
      · rfl
      · exact ((hiff z w).mpr (Or.inr ⟨he, hznot⟩)).symm
  · intro z w u hw hu
    rcases (hiff z w).mp hw.symm with he | ⟨he, _⟩
    · exact Or.inl he.symm
    rcases (hiff z u).mp hu.symm with he' | ⟨he', _⟩
    · exact Or.inr (Or.inl he'.symm)
    · exact Or.inr (Or.inr (he.trans he'.symm))



/-- The full finite Ford fold of the supplied signed normalization. Both orientations,
the exact real locus and fibres, and every compact-preimage component are retained.
This finite topological receipt makes no orbit, quotient or analytic realization claim. -/
theorem supplied_fold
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
    let k := RiemannSphere.MobiusCircle.orientation (H p₀) (H p₁) (H pInf)
    let ε : ℝ := if 0 < k then 1 else -1
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    k ≠ 0 ∧ ε^2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧
    RiemannSphere.closedOrientedHalfPlane k = RiemannSphere.closedOrientedHalfPlane ε ∧
(
    (∀ (z : R) (hl : (z : ℂ) ∈ Q) (hr : ρ z ∈ Q),
      (E ⟨z, hl⟩ : ℂ) = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ (z : R) (hl : (z : ℂ) ∈ Q), F z = (E ⟨z, hl⟩ : ℂ)) ∧
    (∀ (z : R) (hr : ρ z ∈ Q), F z = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ z : Q, F (ι z) = (E z : ℂ)) ∧
    (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) ∧
    (∀ G : R → ℂ,
      (∀ z : Q, G (ι z) = (E z : ℂ)) →
      (∀ z : Q, G (ιρ z) = conj (E z : ℂ)) → G = F)) ∧
    Continuous F ∧ (∀ z : R, F (ρR z) = conj (F z)) ∧
(
    (∀ (v : ℂ) (hv : 0 ≤ ε*v.im),
      ∃ hvk : v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ι (E.symm ⟨v, hvk⟩)) = v) ∧
    (∀ (v : ℂ) (hv : ε*v.im < 0),
      ∃ hvk : conj v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ιρ (E.symm ⟨conj v, hvk⟩)) = v) ∧
    Function.Surjective F) ∧
(
    (∀ z : Q, (F (ι z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    (∀ z : Q, (F (ιρ z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    {z : R | (F z).im = 0} =
      (Subtype.val : R → ℂ) ⁻¹' ((R \ R₀) ∪ S) ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (F z).im = 0) ∧
    (∀ z : R, (z : ℂ) ∈ Sp → (F z).im = 0 ∧ (z : ℂ) ∈ R₀) ∧
    (∃ h₀ : q₀ ∈ R, ∃ h₁ : q₁ ∈ R,
      F ⟨q₀, h₀⟩ = 0 ∧ F ⟨q₁, h₁⟩ = 1 ∧
      F (ρR ⟨q₁, h₁⟩) = 1 ∧ ρR ⟨q₀, h₀⟩ = ⟨q₀, h₀⟩)) ∧
(
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' Q) ∧
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)) ∧
    (∀ z : R, (z : ℂ) ∈ S → ∀ w : R, F w = F z ↔ w = z)) ∧
(
    (∀ z w : R, (z : ℂ).re < δ → δ < (w : ℂ).re → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀) ∧
    (∀ z w : R, δ < (z : ℂ).re → (w : ℂ).re < δ → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀)) ∧
(
    (∀ z w : R, F z = F w ↔ z = w ∨ (w = ρR z ∧ (z : ℂ) ∉ R₀)) ∧
    (∀ z : R, (z : ℂ) ∈ R₀ → F ⁻¹' {F z} = {z}) ∧
    F ⁻¹' {0} = {z : R | (z : ℂ) = q₀} ∧
    F ⁻¹' {1} = {z : R | (z : ℂ) = q₁ ∨ (z : ℂ) = ρ q₁} ∧
    ρ q₁ ≠ q₁ ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (z : ℂ) ≠ q₀ →
      ρR z ≠ z ∧ F ⁻¹' {F z} = {z, ρR z}) ∧
    (∀ z w u : R, F w = F z → F u = F z → w = z ∨ u = z ∨ w = u)) ∧
(
    (∀ C : Set ℂ, F ⁻¹' C =
      ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
      ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
    (∀ C : Set ℂ, conj ⁻¹' C = conj '' C) ∧
    (∀ C : Set ℂ, IsCompact C →
      IsCompact (conj ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C)) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C)) ∧
      IsCompact (ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
        ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (F ⁻¹' C)) ∧
    F ⁻¹' (∅ : Set ℂ) = ∅ ∧ IsProperMap F) := by
  classical
  dsimp only
  let k := RiemannSphere.MobiusCircle.orientation (H p₀) (H p₁) (H pInf)
  let ε : ℝ := if 0 < k then 1 else -1
  let E := W4W1.NativeHalfFord.finiteNormalization
    H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
  let F := fold (fun z : Q => (E z : ℂ))
  obtain ⟨hk, hcompose, hforward, hinverse, hEC₀, hECinv, hleftinv, hrightinv,
    hmarks, hstrata, hpreV, hpreA, himageV, himageA, hinvstrata, hclosed, hEC,
    hproper, hcompact, htriangle, hanalytic, hGanalytic, heps, hsign,
    hPeps, hVeps, hEinj, hErange, hsigned, hFQ, hFproper, hFoff,
    hFcontinuous, hFinj, hFimage, hFstrata, hFT⟩ :=
    W4W1.NativeHalfFord.supplied_signed_map e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  have hbranches := actual_branches e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf
  obtain ⟨ha, hl, hr, hli, hri, huniq⟩ := hbranches
  change (∀ z : Q, F (ι z) = (E z : ℂ)) at hli
  change (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) at hri
  have hρC : Continuous ρ := geo.2.2.2.2.2.1
  have hιC : Continuous ι := continuous_subtype_val.subtype_mk _
  have hιρC : Continuous ιρ :=
    (hρC.comp continuous_subtype_val).subtype_mk _
  -- C6: actual subtype restrictions and the actual two closed pieces.
  let A : Set R := (Subtype.val : R → ℂ) ⁻¹' Q
  let A' : Set R := (Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)
  have hAC : IsClosed A := geo.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA'C : IsClosed A' := geo.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAB : A ∪ A' = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    have hz : (z : ℂ) ∈ Q ∪ ρ '' Q := geo.2.1.2.2.2.2.2.1 ▸ z.property
    exact hz
  have hcontA : ContinuousOn F A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun z : A => (E ⟨(z : R), z.property⟩ : ℂ)) :=
      hEC.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    convert hc using 1
    funext z
    exact hl z z.property
  have hcontA' : ContinuousOn F A' := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmem (z : A') : ρ (z : R) ∈ Q := by
      obtain ⟨w, hw, he⟩ := z.property
      rw [← he, geo.2.2.2.2.1 w]
      exact hw
    have hc : Continuous (fun z : A' => conj (E ⟨ρ (z : R), hmem z⟩ : ℂ)) :=
      Complex.continuous_conj.comp (hEC.comp
        ((hρC.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
    convert hc using 1
    funext z
    exact hr z (hmem z)
  have hFC : Continuous F := by
    have hc := hcontA.union_of_isClosed hcontA' hAC hA'C
    rw [hAB] at hc
    exact continuousOn_univ.mp hc
  -- C8: the SAME inverse, evaluated only at a legal signed-half-plane point.
  have hvleft (v : ℂ) (hv : 0 ≤ ε*v.im) :
      ∃ hvk : v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ι (E.symm ⟨v, hvk⟩)) = v := by
    have hvk : v ∈ RiemannSphere.closedOrientedHalfPlane k :=
      (hsign v.im).1.mp hv
    refine ⟨hvk, ?_⟩
    exact (hli (E.symm ⟨v, hvk⟩)).trans
      (congrArg (fun w : RiemannSphere.closedOrientedHalfPlane k => (w : ℂ))
        (E.apply_symm_apply ⟨v, hvk⟩))
  have hvright (v : ℂ) (hv : ε*v.im < 0) :
      ∃ hvk : conj v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ιρ (E.symm ⟨conj v, hvk⟩)) = v := by
    have hvε : 0 ≤ ε*(conj v).im := by rw [Complex.conj_im, mul_neg]; linarith
    have hvk : conj v ∈ RiemannSphere.closedOrientedHalfPlane k :=
      (hsign (conj v).im).1.mp hvε
    refine ⟨hvk, ?_⟩
    rw [hri]
    have he : (E (E.symm ⟨conj v, hvk⟩) : ℂ) = conj v :=
      congrArg (fun w : RiemannSphere.closedOrientedHalfPlane k => (w : ℂ))
        (E.apply_symm_apply ⟨conj v, hvk⟩)
    rw [he, conj_conj]
  have hsurj : Function.Surjective F := by
    intro v
    by_cases hv : 0 ≤ ε*v.im
    · obtain ⟨hv', he⟩ := hvleft v hv
      exact ⟨ι (E.symm ⟨v, hv'⟩), he⟩
    · obtain ⟨hv', he⟩ := hvright v (lt_of_not_ge hv)
      exact ⟨ιρ (E.symm ⟨conj v, hv'⟩), he⟩
  -- C11: literal subset transports with both branch restrictions.
  have hpre (C : Set ℂ) : F ⁻¹' C =
      ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
      ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C)) := by
    ext z
    constructor
    · intro hz
      have hzR : (z : ℂ) ∈ Q ∪ ρ '' Q := geo.2.1.2.2.2.2.2.1 ▸ z.property
      rcases hzR with hq | ⟨w, hw, he⟩
      · left
        refine ⟨⟨z, hq⟩, ?_, rfl⟩
        change (E ⟨z, hq⟩ : ℂ) ∈ C
        rw [← hl z hq]
        exact hz
      · right
        have he' : ιρ ⟨w, hw⟩ = z := Subtype.ext he
        refine ⟨⟨w, hw⟩, ?_, he'⟩
        change conj (E ⟨w, hw⟩ : ℂ) ∈ C
        rw [← hri, he']
        exact hz
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · change F (ι w) ∈ C
        rw [hli]
        exact hw
      · change F (ιρ w) ∈ C
        rw [hri]
        exact hw
  have hconj (C : Set ℂ) : conj ⁻¹' C = conj '' C := by
    ext v
    constructor
    · intro hv
      exact ⟨conj v, hv, conj_conj v⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  -- C12: both Q-preimages, both images in R, their union and properness.
  have hcomp (C : Set ℂ) (hC : IsCompact C) :
      IsCompact (conj ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C)) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C)) ∧
      IsCompact (ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
        ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (F ⁻¹' C) := by
    have hc : IsCompact (conj ⁻¹' C) := by rw [hconj]; exact hC.image Complex.continuous_conj
    have hq := (hcompact C hC).2.2.2
    have hq' := (hcompact (conj ⁻¹' C) hc).2.2.2
    have hi := hq.image hιC
    have hi' := hq'.image hιρC
    exact ⟨hc, hq, hq', hi, hi', hi.union hi', (hpre C).symm ▸ hi.union hi'⟩
  have hp : IsProperMap F :=
    isProperMap_iff_isCompact_preimage.mpr
      ⟨hFC, fun _ hC => (hcomp _ hC).2.2.2.2.2.2⟩
  exact ⟨hk, heps, (by split_ifs <;> simp), hPeps, ⟨ha, hl, hr, hli, hri, huniq⟩,
    hFC, actual_equivariance e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf,
    ⟨hvleft, hvright, hsurj⟩,
    actual_real_and_marks e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf,
    actual_same_half e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf,
    actual_opposite_halves e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf,
    actual_fibres e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf,
    ⟨hpre, hconj, hcomp, preimage_empty, hp⟩⟩

/-- Apply the finite fold receipt to the same existing native signed-map tuple once. -/
theorem exists_fold :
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
    let k := RiemannSphere.MobiusCircle.orientation (H p₀) (H p₁) (H pInf)
    let ε : ℝ := if 0 < k then 1 else -1
    let E := W4W1.NativeHalfFord.finiteNormalization
      H p₀ p₁ pInf hpInf h01 h0i h1i hu₀ hu₁ huInf
    let F := fold (fun z : Q => (E z : ℂ))
    k ≠ 0 ∧ ε^2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧
    RiemannSphere.closedOrientedHalfPlane k = RiemannSphere.closedOrientedHalfPlane ε ∧
(
    (∀ (z : R) (hl : (z : ℂ) ∈ Q) (hr : ρ z ∈ Q),
      (E ⟨z, hl⟩ : ℂ) = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ (z : R) (hl : (z : ℂ) ∈ Q), F z = (E ⟨z, hl⟩ : ℂ)) ∧
    (∀ (z : R) (hr : ρ z ∈ Q), F z = conj (E ⟨ρ z, hr⟩ : ℂ)) ∧
    (∀ z : Q, F (ι z) = (E z : ℂ)) ∧
    (∀ z : Q, F (ιρ z) = conj (E z : ℂ)) ∧
    (∀ G : R → ℂ,
      (∀ z : Q, G (ι z) = (E z : ℂ)) →
      (∀ z : Q, G (ιρ z) = conj (E z : ℂ)) → G = F)) ∧
    Continuous F ∧ (∀ z : R, F (ρR z) = conj (F z)) ∧
(
    (∀ (v : ℂ) (hv : 0 ≤ ε*v.im),
      ∃ hvk : v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ι (E.symm ⟨v, hvk⟩)) = v) ∧
    (∀ (v : ℂ) (hv : ε*v.im < 0),
      ∃ hvk : conj v ∈ RiemannSphere.closedOrientedHalfPlane k,
        F (ιρ (E.symm ⟨conj v, hvk⟩)) = v) ∧
    Function.Surjective F) ∧
(
    (∀ z : Q, (F (ι z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    (∀ z : Q, (F (ιρ z)).im = 0 ↔ (z : ℂ) ∉ T) ∧
    {z : R | (F z).im = 0} =
      (Subtype.val : R → ℂ) ⁻¹' ((R \ R₀) ∪ S) ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (F z).im = 0) ∧
    (∀ z : R, (z : ℂ) ∈ Sp → (F z).im = 0 ∧ (z : ℂ) ∈ R₀) ∧
    (∃ h₀ : q₀ ∈ R, ∃ h₁ : q₁ ∈ R,
      F ⟨q₀, h₀⟩ = 0 ∧ F ⟨q₁, h₁⟩ = 1 ∧
      F (ρR ⟨q₁, h₁⟩) = 1 ∧ ρR ⟨q₀, h₀⟩ = ⟨q₀, h₀⟩)) ∧
(
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' Q) ∧
    Set.InjOn F ((Subtype.val : R → ℂ) ⁻¹' (ρ '' Q)) ∧
    (∀ z : R, (z : ℂ) ∈ S → ∀ w : R, F w = F z ↔ w = z)) ∧
(
    (∀ z w : R, (z : ℂ).re < δ → δ < (w : ℂ).re → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀) ∧
    (∀ z w : R, δ < (z : ℂ).re → (w : ℂ).re < δ → F z = F w →
      (F z).im = 0 ∧ (F w).im = 0 ∧ w = ρR z ∧ (z : ℂ) ∉ R₀)) ∧
(
    (∀ z w : R, F z = F w ↔ z = w ∨ (w = ρR z ∧ (z : ℂ) ∉ R₀)) ∧
    (∀ z : R, (z : ℂ) ∈ R₀ → F ⁻¹' {F z} = {z}) ∧
    F ⁻¹' {0} = {z : R | (z : ℂ) = q₀} ∧
    F ⁻¹' {1} = {z : R | (z : ℂ) = q₁ ∨ (z : ℂ) = ρ q₁} ∧
    ρ q₁ ≠ q₁ ∧
    (∀ z : R, (z : ℂ) ∈ frontier R → (z : ℂ) ≠ q₀ →
      ρR z ≠ z ∧ F ⁻¹' {F z} = {z, ρR z}) ∧
    (∀ z w u : R, F w = F z → F u = F z → w = z ∨ u = z ∨ w = u)) ∧
(
    (∀ C : Set ℂ, F ⁻¹' C =
      ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
      ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
    (∀ C : Set ℂ, conj ⁻¹' C = conj '' C) ∧
    (∀ C : Set ℂ, IsCompact C →
      IsCompact (conj ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∧
      IsCompact ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C)) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C)) ∧
      IsCompact (ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (ι '' ((fun z : Q => (E z : ℂ)) ⁻¹' C) ∪
        ιρ '' ((fun z : Q => (E z : ℂ)) ⁻¹' (conj ⁻¹' C))) ∧
      IsCompact (F ⁻¹' C)) ∧
    F ⁻¹' (∅ : Set ℂ) = ∅ ∧ IsProperMap F) := by
  obtain ⟨e, f, he, hf, H, hHf, hHlt, hHeq, p₀, p₁, pInf,
    hp₀, hp₁, hpInf, hb₀, hb₁, hbInf, h01, h0i, h1i, hu₀, hu₁, huInf, hsigned⟩ :=
    W4W1.NativeHalfFord.exists_signed_map
  exact ⟨e, f, he, hf, H, hHf, hHlt, hHeq, p₀, p₁, pInf,
    hp₀, hp₁, hpInf, hb₀, hb₁, hbInf, h01, h0i, h1i, hu₀, hu₁, huInf,
    supplied_fold e f he hf H hHf hHlt hHeq p₀ p₁ pInf hp₀ hp₁ hpInf hb₀ hb₁ hbInf h01 h0i h1i hu₀ hu₁ huInf⟩

end W4W1.NativeFordFold
