/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Center.Native.CuspStabilizer

/-!
# The translates of the fundamental quadrilateral cover `ℍ`

The closed quadrilateral `closedTile` (inside both large closed discs, outside both small open
discs; its interior is the free region `pingRegion` of `BaseDiscrete.lean`) is a fundamental
domain for `Γ`: its translates cover `ℍ` (`exists_baseAction_mem_closedTile`).  The proof is the
Dirichlet-domain argument with the base point `p₀ = 2i` on the axis of symmetry: for any `z` an
element `g₀` minimising `dist z (g p₀)` exists by proper discontinuity, and `z' = g₀⁻¹ z`
minimises `dist z' (g p₀)` over all `g`; if `z'` were outside the quadrilateral, one of the four
generators `a₂^{±1}`, `a₁^{±1}` would bring `p₀` strictly closer — the four sides of the
quadrilateral are exactly the perpendicular bisectors of `[p₀, g p₀]` for these `g`
(`dist_lt_of_small_one` …) — a contradiction.

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## The closed quadrilateral -/

/-- The closed fundamental quadrilateral. -/
def closedTile : Set ℍ :=
  {z | normSq ((z : ℂ) - c₁) ≤ r₁ ^ 2 ∧ normSq ((z : ℂ) + c₁) ≤ r₁ ^ 2 ∧
    2 ≤ normSq ((z : ℂ) - 1) ∧ 2 ≤ normSq ((z : ℂ) + 1)}

theorem pingRegion_subset_closedTile : pingRegion ⊆ closedTile :=
  fun _ ⟨h1, h2, h3, h4⟩ => ⟨h1.le, h2.le, h3.le, h4.le⟩

theorem isClosed_closedTile : IsClosed closedTile := by
  have hc : Continuous fun z : ℍ => (z : ℂ) := UpperHalfPlane.continuous_coe
  have h1 : IsClosed {z : ℍ | normSq ((z : ℂ) - c₁) ≤ r₁ ^ 2} :=
    isClosed_le (continuous_normSq.comp (hc.sub continuous_const)) continuous_const
  have h2 : IsClosed {z : ℍ | normSq ((z : ℂ) + c₁) ≤ r₁ ^ 2} :=
    isClosed_le (continuous_normSq.comp (hc.add continuous_const)) continuous_const
  have h3 : IsClosed {z : ℍ | 2 ≤ normSq ((z : ℂ) - 1)} :=
    isClosed_le continuous_const (continuous_normSq.comp (hc.sub continuous_const))
  have h4 : IsClosed {z : ℍ | 2 ≤ normSq ((z : ℂ) + 1)} :=
    isClosed_le continuous_const (continuous_normSq.comp (hc.add continuous_const))
  exact h1.inter (h2.inter (h3.inter h4))

/-! ## Comparing distances through `cosh` -/

/-- `dist z p < dist z q` iff `|z - p|² im q < |z - q|² im p`. -/
theorem dist_lt_dist_iff (z p q : ℍ) :
    dist z p < dist z q ↔ normSq ((z : ℂ) - p) * q.im < normSq ((z : ℂ) - q) * p.im := by
  have h := Real.cosh_lt_cosh (x := dist z p) (y := dist z q)
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h
  rw [← h, cosh_dist, cosh_dist, add_lt_add_iff_left, Complex.dist_eq, Complex.dist_eq,
    Complex.sq_norm, Complex.sq_norm]
  have hz := z.im_pos
  have hp := p.im_pos
  have hq := q.im_pos
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- A point of `ℍ` with given coordinates. -/
def pt (a b : ℝ) (hb : 0 < b) : ℍ := ⟨(a : ℂ) + (b : ℂ) * Complex.I, by simpa using hb⟩

theorem coe_pt (a b : ℝ) (hb : 0 < b) : ((pt a b hb : ℍ) : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := rfl

theorem pt_im (a b : ℝ) (hb : 0 < b) : (pt a b hb).im = b := by simp [pt, UpperHalfPlane.im]

/-! ## The base point `2i` and its four neighbours -/

/-- The base point `p₀ = 2i`. -/
def basePt : ℍ := pt 0 2 (by norm_num)

theorem coe_basePt : ((basePt : ℍ) : ℂ) = 2 * Complex.I := by simp [basePt, coe_pt]

theorem coe_ell₂_basePt : ((ell₂ • basePt : ℍ) : ℂ) = ((pt (-3 / 5) (4 / 5) (by norm_num) : ℍ) : ℂ) := by
  rw [ell₂_smul_coe, coe_basePt, coe_pt]
  have h : (1 : ℂ) - 2 * Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [div_eq_iff h]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem coe_ell₂_cube_basePt :
    ((ell₂ ^ 3 • basePt : ℍ) : ℂ) = ((pt (3 / 5) (4 / 5) (by norm_num) : ℍ) : ℂ) := by
  rw [ell₂_cube_smul_coe, coe_basePt, coe_pt]
  have h : (2 * Complex.I : ℂ) + 1 ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [div_eq_iff h]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem coe_ell₁_basePt :
    ((ell₁ • basePt : ℍ) : ℂ) =
      ((pt ((75 + 43 * √2) / 41) ((104 + 64 * √2) / 41) (by positivity) : ℍ) : ℂ) := by
  rw [ell₁_smul_coe, coe_basePt, coe_pt]
  have hd := t₁_sub_sqrt3_coe_ne basePt
  rw [coe_basePt] at hd
  rw [div_eq_iff hd]
  obtain ⟨h2, _, _⟩ := sqrt2_facts
  obtain ⟨h3, _⟩ := sqrt3_facts
  have ht : (t₁ : ℂ) = (√3 : ℂ) * (1 + (√2 : ℂ)) := by rw [t₁]; push_cast; ring
  have h2c : (√2 : ℂ) ^ 2 = 2 := by rw [sq]; exact_mod_cast h2
  have h3c : (√3 : ℂ) ^ 2 = 3 := by rw [sq]; exact_mod_cast h3
  have h3c3 : (√3 : ℂ) ^ 3 = 3 * √3 := by rw [pow_succ, h3c]
  rw [ht]
  push_cast
  ring_nf
  simp only [h2c, h3c, h3c3, Complex.I_sq]
  ring_nf

theorem coe_ell₁_sq_basePt :
    ((ell₁ ^ 2 • basePt : ℍ) : ℂ) =
      ((pt (-((75 + 43 * √2) / 41)) ((104 + 64 * √2) / 41) (by positivity) : ℍ) : ℂ) := by
  rw [ell₁_sq_smul_coe, coe_basePt, coe_pt]
  have hd := sqrt3_coe_add_t₁_ne basePt
  rw [coe_basePt] at hd
  rw [div_eq_iff hd]
  obtain ⟨h2, _, _⟩ := sqrt2_facts
  obtain ⟨h3, _⟩ := sqrt3_facts
  have ht : (t₁ : ℂ) = (√3 : ℂ) * (1 + (√2 : ℂ)) := by rw [t₁]; push_cast; ring
  have h2c : (√2 : ℂ) ^ 2 = 2 := by rw [sq]; exact_mod_cast h2
  have h3c : (√3 : ℂ) ^ 2 = 3 := by rw [sq]; exact_mod_cast h3
  have h3c3 : (√3 : ℂ) ^ 3 = 3 * √3 := by rw [pow_succ, h3c]
  rw [ht]
  push_cast
  ring_nf
  simp only [h2c, h3c, h3c3, Complex.I_sq]
  ring_nf

/-! ## The four sides are perpendicular bisectors -/

/-- Inside the small circle at `1`, `a₂⁻¹ p₀ = (3 + 4i)/5` is closer than `p₀`. -/
theorem dist_lt_of_small_one (z : ℍ) (hz : normSq ((z : ℂ) - 1) < 2) :
    dist z (ell₂ ^ 3 • basePt) < dist z basePt := by
  rw [dist_lt_dist_iff, coe_ell₂_cube_basePt, coe_pt, coe_basePt,
    show (ell₂ ^ 3 • basePt : ℍ).im = 4 / 5 by
      rw [← UpperHalfPlane.coe_im, coe_ell₂_cube_basePt, coe_pt]; simp,
    show (basePt : ℍ).im = 2 by rw [← UpperHalfPlane.coe_im, coe_basePt]; simp]
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul, sub_self] at hz ⊢
  nlinarith

/-- Inside the small circle at `-1`, `a₂ p₀ = (-3 + 4i)/5` is closer than `p₀`. -/
theorem dist_lt_of_small_neg_one (z : ℍ) (hz : normSq ((z : ℂ) + 1) < 2) :
    dist z (ell₂ • basePt) < dist z basePt := by
  rw [dist_lt_dist_iff, coe_ell₂_basePt, coe_pt, coe_basePt,
    show (ell₂ • basePt : ℍ).im = 4 / 5 by
      rw [← UpperHalfPlane.coe_im, coe_ell₂_basePt, coe_pt]; simp,
    show (basePt : ℍ).im = 2 by rw [← UpperHalfPlane.coe_im, coe_basePt]; simp]
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul, sub_self] at hz ⊢
  nlinarith

/-- Outside the large circle at `-c₁`, `a₁ p₀` is closer than `p₀`. -/
theorem dist_lt_of_large_neg (z : ℍ) (hz : r₁ ^ 2 < normSq ((z : ℂ) + c₁)) :
    dist z (ell₁ • basePt) < dist z basePt := by
  rw [dist_lt_dist_iff, coe_ell₁_basePt, coe_pt, coe_basePt,
    show (ell₁ • basePt : ℍ).im = (104 + 64 * √2) / 41 by
      rw [← UpperHalfPlane.coe_im, coe_ell₁_basePt, coe_pt]; simp,
    show (basePt : ℍ).im = 2 by rw [← UpperHalfPlane.coe_im, coe_basePt]; simp]
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul, sub_self, r₁, c₁] at hz ⊢
  nlinarith [h2, hz]

/-- Outside the large circle at `c₁`, `a₁² p₀` is closer than `p₀`. -/
theorem dist_lt_of_large_pos (z : ℍ) (hz : r₁ ^ 2 < normSq ((z : ℂ) - c₁)) :
    dist z (ell₁ ^ 2 • basePt) < dist z basePt := by
  rw [dist_lt_dist_iff, coe_ell₁_sq_basePt, coe_pt, coe_basePt,
    show (ell₁ ^ 2 • basePt : ℍ).im = (104 + 64 * √2) / 41 by
      rw [← UpperHalfPlane.coe_im, coe_ell₁_sq_basePt, coe_pt]; simp,
    show (basePt : ℍ).im = 2 by rw [← UpperHalfPlane.coe_im, coe_basePt]; simp]
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
    mul_one, sub_zero, add_zero, zero_add, zero_mul, sub_self, r₁, c₁] at hz ⊢
  nlinarith [h2, hz]

/-- Outside the quadrilateral, some generator brings the base point strictly closer. -/
theorem exists_dist_lt_of_not_mem_closedTile (z : ℍ) (hz : z ∉ closedTile) :
    ∃ g : Γ, dist z (g • basePt) < dist z basePt := by
  simp only [closedTile, Set.mem_ofPred_eq, not_and_or, not_le] at hz
  rcases hz with h | h | h | h
  · refine ⟨a₁ ^ 2, ?_⟩
    rw [Γ_smul_def, map_pow, baseAction_a₁, ← map_pow, slToHomeo_apply]
    exact dist_lt_of_large_pos z h
  · refine ⟨a₁, ?_⟩
    rw [Γ_smul_def, baseAction_a₁, slToHomeo_apply]
    exact dist_lt_of_large_neg z h
  · refine ⟨a₂ ^ 3, ?_⟩
    rw [Γ_smul_def, map_pow, baseAction_a₂, ← map_pow, slToHomeo_apply]
    exact dist_lt_of_small_one z h
  · refine ⟨a₂, ?_⟩
    rw [Γ_smul_def, baseAction_a₂, slToHomeo_apply]
    exact dist_lt_of_small_neg_one z h

/-! ## The Dirichlet argument -/

/-- An element minimising the distance from `z` to the orbit of the base point. -/
theorem exists_min_dist_orbit (z : ℍ) :
    ∃ g₀ : Γ, ∀ g : Γ, dist z (g₀ • basePt) ≤ dist z (g • basePt) := by
  classical
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (T := ℍ)
    (isCompact_singleton (x := basePt)) (isCompact_closedBall z (dist z basePt))
  set S := {g : Γ | ((g • ·) '' {basePt} ∩ Metric.closedBall z (dist z basePt)).Nonempty} with hS
  have hmem : ∀ g, g ∈ S ↔ dist z (g • basePt) ≤ dist z basePt := by
    intro g
    simp only [hS, Set.mem_ofPred_eq, Set.image_singleton, Set.singleton_inter_nonempty,
      Metric.mem_closedBall, dist_comm]
  have h1 : (1 : Γ) ∈ S := by rw [hmem, one_smul]
  obtain ⟨g₀, hg₀S, hmin⟩ := hfin.toFinset.exists_min_image (fun g => dist z (g • basePt))
    ⟨1, hfin.mem_toFinset.mpr h1⟩
  rw [hfin.mem_toFinset] at hg₀S
  refine ⟨g₀, fun g => ?_⟩
  by_cases hg : g ∈ S
  · exact hmin g (hfin.mem_toFinset.mpr hg)
  · rw [hmem, not_le] at hg
    exact ((hmem g₀).mp hg₀S).trans hg.le

/-- **The quadrilateral is a fundamental domain**: every point of `ℍ` is moved into it by some
element of `Γ`. -/
theorem exists_baseAction_mem_closedTile (z : ℍ) : ∃ g : Γ, baseAction g z ∈ closedTile := by
  obtain ⟨g₀, hg₀⟩ := exists_min_dist_orbit z
  refine ⟨g₀⁻¹, ?_⟩
  by_contra hz
  obtain ⟨g, hg⟩ := exists_dist_lt_of_not_mem_closedTile _ hz
  -- `dist (g₀⁻¹ z) (g p₀) = dist z (g₀ g p₀)` and `dist (g₀⁻¹ z) p₀ = dist z (g₀ p₀)`
  have e1 : dist (baseAction g₀⁻¹ z) (g • basePt) = dist z ((g₀ * g) • basePt) := by
    rw [← baseAction_dist g₀, Γ_smul_def, Γ_smul_def, map_mul, Homeomorph.mul_apply,
      ← Homeomorph.mul_apply (baseAction g₀) (baseAction g₀⁻¹), ← map_mul, mul_inv_cancel,
      map_one]
    rfl
  have e2 : dist (baseAction g₀⁻¹ z) basePt = dist z (g₀ • basePt) := by
    rw [← baseAction_dist g₀, Γ_smul_def,
      ← Homeomorph.mul_apply (baseAction g₀) (baseAction g₀⁻¹), ← map_mul, mul_inv_cancel,
      map_one]
    rfl
  rw [e1, e2] at hg
  exact absurd (hg₀ (g₀ * g)) (not_le.mpr hg)

end Center.Native
