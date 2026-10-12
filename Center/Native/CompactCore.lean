/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Covering
import Center.Native.BaseCuspEnd

/-!
# The compact core of the open center (P3c)

The complement in `X°` of the image of the horoball `B_{2R}` (`R ≥ 1/2`) is compact.  By the
covering theorem (`Covering.lean`) every point of `ℍ` is a `Γ`-translate of a point of the closed
quadrilateral `closedTile`; a point of the quadrilateral with imaginary part `< 1/(6R)` lies in
the horoball at `c₁` or, after `a₂⁻¹`, in the horoball at `-c₁`, which is also `B_{2R}` in the
horocyclic coordinate (`mem_horoball_of_im_lt`).  So the core is the image of the compact set
`{z ∈ closedTile | 1/(6R) ≤ im z} × [0,1]⁴` (`isCompact_core`).

Everything in this module is proved.
-/

open Complex UpperHalfPlane Topology Set
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## The horocyclic coordinate in closed form -/

theorem coe_cuspCoord (z : ℍ) : ((cuspCoord z : ℍ) : ℂ) = -1 / ((z : ℂ) - c₁) := by
  rw [cuspCoord_apply, coe_specialLinearGroup_apply, cuspCoordMat]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.SpecialLinearGroup.coe_mk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val']
  push_cast
  ring

theorem im_cuspCoord (z : ℍ) : (cuspCoord z).im = z.im / normSq ((z : ℂ) - c₁) := by
  rw [← UpperHalfPlane.coe_im, coe_cuspCoord, neg_div, Complex.neg_im, one_div, Complex.inv_im,
    neg_div, neg_neg, Complex.sub_im, Complex.ofReal_im, sub_zero, UpperHalfPlane.coe_im]

theorem coe_add_c₁_ne (z : ℍ) : (z : ℂ) + c₁ ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact z.im_pos.ne' (by simpa using this)

theorem im_cuspCoord_a₂_cube (z : ℍ) :
    (cuspCoord (baseAction (a₂ ^ 3) z)).im = z.im / normSq ((z : ℂ) + c₁) := by
  rw [map_pow, baseAction_a₂, ← map_pow, slToHomeo_apply, im_cuspCoord]
  have hd := coe_add_one_ne z
  have hc : ((c₁ : ℝ) : ℂ) = 1 + (√2 : ℂ) := by rw [c₁]; push_cast; ring
  have h2 : (√2 : ℂ) * √2 = 2 := by exact_mod_cast sqrt2_facts.1
  have e : ((ell₂ ^ 3 • z : ℍ) : ℂ) - c₁ = -(√2 : ℂ) * ((z : ℂ) + c₁) / ((z : ℂ) + 1) := by
    rw [ell₂_cube_smul_coe, div_sub' hd, div_eq_div_iff hd hd, hc]
    linear_combination ((z : ℂ) + 1) * h2
  have him : (ell₂ ^ 3 • z : ℍ).im = 2 * z.im / normSq ((z : ℂ) + 1) := by
    rw [← UpperHalfPlane.coe_im, ell₂_cube_smul_coe, Complex.div_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, sub_zero, add_zero, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
    ring
  have hn1 : 0 < normSq ((z : ℂ) + 1) := normSq_pos.mpr hd
  have hn2 : 0 < normSq ((z : ℂ) + c₁) := normSq_pos.mpr (coe_add_c₁_ne z)
  have h2r : normSq (-(√2 : ℂ)) = 2 := by
    rw [normSq_neg, normSq_ofReal, sqrt2_facts.1]
  rw [e, him, normSq_div, normSq_mul, h2r]
  field_simp


/-! ## Deep in the cusps of the quadrilateral -/

/-- The inequality behind the deep cusp: for `R ≥ 1/2`, a point `x + iy` of the right half of the
quadrilateral with `y < 1/(6R)` has `2R |z - c₁|² < y`, i.e. lies in the horoball `B_{2R}` at `c₁`
(near the cusp the quadrilateral has `|x - c₁| ≤ y²`). -/
theorem horoball_key {R : ℝ} (hR : 1 / 2 ≤ R) {x' y : ℝ} (hy0 : 0 < y) (hyR : y * (6 * R) < 1)
    (hx0 : 0 ≤ x') (hx3 : 2 ≤ (x' - 1) * (x' - 1) + y * y)
    (hx2 : (x' + (1 + √2)) * (x' + (1 + √2)) + y * y ≤ (2 * (1 + √2)) ^ 2) :
    2 * R * ((x' - (1 + √2)) * (x' - (1 + √2)) + y * y) < y := by
  obtain ⟨hs2, h2l, h2u⟩ := sqrt2_facts
  have hRpos : 0 < R := by linarith
  have hy1 : y < 1 := by nlinarith
  have hx1 : 1 ≤ x' := by
    by_contra h
    rw [not_le] at h
    have : (x' - 1) * (x' - 1) ≤ 1 := by nlinarith
    nlinarith
  have hxc : x' ≤ 1 + √2 := by
    have hsq : (x' + (1 + √2)) ^ 2 ≤ (2 * (1 + √2)) ^ 2 := by nlinarith
    have := abs_le_of_sq_le_sq' hsq (by positivity)
    linarith [this.2]
  have hL : 1 + √2 - x' ≤ y ^ 2 := by
    by_contra h
    rw [not_le] at h
    have h0 : 0 ≤ x' - 1 := by linarith
    have hlt : x' - 1 < √2 - y ^ 2 := by linarith
    have := mul_self_lt_mul_self h0 hlt
    nlinarith
  have hsq : (x' - (1 + √2)) * (x' - (1 + √2)) ≤ y ^ 4 := by
    have h0 : 0 ≤ 1 + √2 - x' := by linarith
    have := mul_self_le_mul_self h0 hL
    nlinarith
  have hy3 : y ^ 3 ≤ y := by nlinarith
  have hR4 : y * (4 * R) < 1 := by nlinarith
  have h1' : 2 * R * ((x' - (1 + √2)) * (x' - (1 + √2)) + y * y) ≤ 2 * R * (y ^ 4 + y ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have h2' : 2 * R * (y ^ 4 + y ^ 2) ≤ 4 * R * y * y := by
    nlinarith [mul_nonneg (mul_nonneg hRpos.le hy0.le) (sub_nonneg.mpr hy3)]
  have h3' : 4 * R * y * y < y := by
    nlinarith [mul_pos hy0 (sub_pos.mpr hR4)]
  linarith

/-- A point of the quadrilateral with imaginary part `< 1/(6R)` lies in `B_{2R}` or is carried
into it by `a₂⁻¹`. -/
theorem mem_horoball_of_im_lt {R : ℝ} (hR : 1 / 2 ≤ R) {z : ℍ} (hz : z ∈ closedTile)
    (hy : z.im < 1 / (6 * R)) :
    z ∈ horoball (2 * R) ∨ baseAction (a₂ ^ 3) z ∈ horoball (2 * R) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hRpos : 0 < R := by linarith
  set x := (z : ℂ).re with hx_def
  set y := (z : ℂ).im with hy_def
  have hy0 : 0 < y := z.im_pos
  have hyim : z.im = y := rfl
  rw [hyim] at hy
  have hyR : y * (6 * R) < 1 := (lt_div_iff₀ (by positivity)).mp hy
  simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero, add_zero,
    r₁, c₁] at h1 h2 h3 h4
  have key : ∀ x' : ℝ, 0 ≤ x' → 2 ≤ (x' - 1) * (x' - 1) + y * y →
      (x' + (1 + √2)) * (x' + (1 + √2)) + y * y ≤ (2 * (1 + √2)) ^ 2 →
      2 * R * ((x' - (1 + √2)) * (x' - (1 + √2)) + y * y) < y :=
    fun x' hx0 hx3 hx2 => horoball_key hR hy0 hyR hx0 hx3 hx2
  rcases le_or_gt 0 x with hx | hx
  · left
    rw [mem_horoball_iff, im_cuspCoord, lt_div_iff₀ (normSq_pos.mpr (sub_ne_zero.mpr ?_))]
    · simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, c₁]
      rw [hyim]
      exact key x hx h3 h2
    · intro h; have := congrArg Complex.im h; simp at this; exact hy0.ne' this
  · right
    rw [mem_horoball_iff, im_cuspCoord_a₂_cube, lt_div_iff₀ (normSq_pos.mpr (coe_add_c₁_ne z))]
    simp only [normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, c₁]
    rw [hyim]
    have := key (-x) (by linarith) (by nlinarith) (by nlinarith)
    nlinarith

/-! ## The compact part of the quadrilateral -/

/-- The part of the quadrilateral with imaginary part at least `ε`. -/
def coreTile (ε : ℝ) : Set ℍ := {z | z ∈ closedTile ∧ ε ≤ z.im}

theorem isCompact_coreTile {ε : ℝ} (hε : 0 < ε) : IsCompact (coreTile ε) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_closedTile.inter (isClosed_le continuous_const UpperHalfPlane.continuous_im)
  · rw [Metric.isBounded_iff_subset_closedBall UpperHalfPlane.I]
    refine ⟨(5 * c₁ + 1) / √ε, ?_⟩
    rintro z ⟨⟨h1, _, _, _⟩, hε'⟩
    rw [Metric.mem_closedBall]
    refine (dist_le_dist_coe_div_sqrt z UpperHalfPlane.I).trans ?_
    rw [UpperHalfPlane.I_im, mul_one]
    have hsε : 0 < √ε := Real.sqrt_pos.mpr hε
    have hsy : √ε ≤ √z.im := Real.sqrt_le_sqrt hε'
    have hc : 0 < c₁ := by rw [c₁]; positivity
    -- `|z - i| ≤ |x| + |y| + 1 ≤ 5 c₁ + 1`
    have hb : dist (z : ℂ) UpperHalfPlane.I ≤ 5 * c₁ + 1 := by
      rw [Complex.dist_eq, UpperHalfPlane.coe_I]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_I]
      have hr : r₁ ^ 2 = (2 * c₁) ^ 2 := by rw [r₁, c₁]
      have h1' := h1
      simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, hr] at h1'
      have hre : |(z : ℂ).re| ≤ 3 * c₁ := by
        have hsq : ((z : ℂ).re - c₁) ^ 2 ≤ (2 * c₁) ^ 2 := by nlinarith
        have := abs_le_of_sq_le_sq' hsq (by positivity)
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      have him : |(z : ℂ).im| ≤ 2 * c₁ := by
        have hsq : ((z : ℂ).im) ^ 2 ≤ (2 * c₁) ^ 2 := by nlinarith
        have := abs_le_of_sq_le_sq' hsq (by positivity)
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      linarith [Complex.norm_le_abs_re_add_abs_im (z : ℂ)]
    calc dist (z : ℂ) UpperHalfPlane.I / √z.im ≤ (5 * c₁ + 1) / √z.im := by
          gcongr
      _ ≤ (5 * c₁ + 1) / √ε := by
          gcongr

/-! ## Lifting elements of `Γ` to the deck group -/

/-- Every element of `Γ` is the base element of a deck transformation. -/
theorem exists_deck_lift (γ : Γ) : ∃ e : DeckGroup, ∃ c, paperData.IsAffineLift e γ c := by
  induction γ using Monoid.Coprod.induction_on with
  | inl m =>
    obtain ⟨c, hc⟩ := paperData.isAffineLift_zpow paperData.liftHomeo₁_isAffineLift
      (m.toAdd.val : ℤ)
    rw [zpow_natCast, zpow_natCast] at hc
    have e : Monoid.Coprod.inl m = a₁ ^ m.toAdd.val := by
      conv_lhs => rw [Multiplicative.zmod_eq_pow m]
      rw [map_pow]; rfl
    rw [e]
    exact ⟨⟨_, pow_mem paperData.liftHomeo₁_mem _⟩, c, hc⟩
  | inr m =>
    obtain ⟨c, hc⟩ := paperData.isAffineLift_zpow paperData.liftHomeo₂_isAffineLift
      (m.toAdd.val : ℤ)
    rw [zpow_natCast, zpow_natCast] at hc
    have e : Monoid.Coprod.inr m = a₂ ^ m.toAdd.val := by
      conv_lhs => rw [Multiplicative.zmod_eq_pow m]
      rw [map_pow]; rfl
    rw [e]
    exact ⟨⟨_, pow_mem paperData.liftHomeo₂_mem _⟩, c, hc⟩
  | mul x y hx hy =>
    obtain ⟨e₁, c₁, h₁⟩ := hx
    obtain ⟨e₂, c₂, h₂⟩ := hy
    exact ⟨e₁ * e₂, _, paperData.isAffineLift_mul h₁ h₂⟩

/-! ## The compact core -/

/-- The unit cube of the fibre. -/
def unitCube : Set (E 4) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

theorem isCompact_unitCube : IsCompact unitCube := isCompact_univ_pi fun _ => isCompact_Icc

/-- Every fibre point is a lattice translate of a point of the unit cube. -/
theorem exists_translation_mem_unitCube (v : E 4) : ∃ l : Fin 4 → ℤ, v + realVec l ∈ unitCube := by
  refine ⟨fun i => -⌊v i⌋, fun i _ => ?_⟩
  simp only [Pi.add_apply, realVec, Int.cast_neg]
  rw [show v i + -(⌊v i⌋ : ℝ) = Int.fract (v i) by rw [Int.fract]; ring]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- **The compact core** (placeholder P3c): for `R ≥ 1/2` the complement in `X°` of the image of
the horoball `B_{2R}` is compact. -/
theorem isCompact_core {R : ℝ} (hR : 1 / 2 ≤ R) :
    IsCompact (openCenterMk '' {p : Total 4 | p.1 ∈ horoball (2 * R)})ᶜ := by
  have hRpos : 0 < R := by linarith
  set ε : ℝ := 1 / (6 * R) with hε
  have hεpos : 0 < ε := by positivity
  -- the core is closed: the image of an open set is open
  have hclosed : IsClosed (openCenterMk '' {p : Total 4 | p.1 ∈ horoball (2 * R)})ᶜ :=
    (paperData.isOpenMap_openCenterMk _ ((isOpen_horoball _).preimage continuous_fst)).isClosed_compl
  -- it lies in the image of the compact set `coreTile ε ×ˢ unitCube`
  refine ((isCompact_coreTile hεpos).prod isCompact_unitCube).image
    paperData.continuous_openCenterMk |>.of_isClosed_subset hclosed ?_
  intro q hq
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
  change openCenterMk p ∉ _ at hq
  -- no deck translate of `p` lies over the horoball
  have hnot : ∀ e : DeckGroup, (e • p).1 ∉ horoball (2 * R) := by
    intro e he
    exact hq ⟨e • p, he, paperData.openCenterMk_smul e p⟩
  obtain ⟨γ, hγ⟩ := exists_baseAction_mem_closedTile p.1
  obtain ⟨e, c, he⟩ := exists_deck_lift γ
  have hfst : (e • p).1 = baseAction γ p.1 := by
    rw [LatticeData.deckGroup_smul_def, he.1]
  -- the translate lies in the core part of the quadrilateral
  have hcore : (e • p).1 ∈ coreTile ε := by
    refine ⟨hfst ▸ hγ, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases mem_horoball_of_im_lt hR (hfst ▸ hγ) hlt with h | h
    · exact hnot e h
    · obtain ⟨e', c', he'⟩ := exists_deck_lift (a₂ ^ 3)
      refine hnot (e' * e) ?_
      rw [mul_smul, LatticeData.deckGroup_smul_def, he'.1]
      exact h
  -- translate the fibre into the unit cube
  obtain ⟨l, hl⟩ := exists_translation_mem_unitCube (e • p).2
  refine ⟨(⟨translationHomeo l, paperData.translationHomeo_mem l⟩ : DeckGroup) • (e • p), ⟨?_, ?_⟩, ?_⟩
  · show (translationHomeo l (e • p)).1 ∈ coreTile ε
    rw [translationHomeo_apply]
    exact hcore
  · show (translationHomeo l (e • p)).2 ∈ unitCube
    rw [translationHomeo_apply]
    exact hl
  · rw [paperData.openCenterMk_smul, paperData.openCenterMk_smul]
    rfl

end Center.Native
