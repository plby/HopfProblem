/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Center.Native.CuspEnd

/-!
# The cusp end is proper: the image of the closed horoball is closed (P3a′ from P3a)

The closed horoball `B̄_{2R} = {im w ≥ 2R}` lies at hyperbolic distance `≥ log 2` from the
complement of `B_R` (`log_two_le_dist_of_mem`: `im (g w) ≤ im w · exp (dist)`, Mathlib's
`im_le_im_mul_exp_dist`, in the horocyclic coordinate, which is an isometry).  Hence if a sequence
`z_n ∈ γ_n⁻¹ B̄_{2R}` converges to `z`, then `γ_n z ∈ B_R` for all large `n`, so by precise
invariance of `B_R` (P3a) all `γ_n` lie in one coset `⟨a₀⟩ γ_N`, and since `B̄_{2R}` is
`⟨a₀⟩`-invariant the sequence lies in the single closed set `γ_N⁻¹ B̄_{2R}` — so the `Γ`-saturation
of the closed horoball is closed (`isClosed_iUnion_preimage_closedHoroball`).  Pulling back to
`ℍ × ℝ⁴` and pushing to the open quotient `X°`, the image of the closed horoball in `X°` is closed
(`isClosed_image_closedHoroball`): the placeholder P3a′ follows from P3a alone.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-- `Γ` acts on `ℍ` by isometries. -/
theorem baseAction_dist (g : Γ) (z w : ℍ) : dist (baseAction g z) (baseAction g w) = dist z w := by
  induction g using Monoid.Coprod.induction_on generalizing z w with
  | inl m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₁, map_pow, baseAction_a₁, ← map_pow,
      slToHomeo_apply, slToHomeo_apply, dist_smul]
  | inr m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₂, map_pow, baseAction_a₂, ← map_pow,
      slToHomeo_apply, slToHomeo_apply, dist_smul]
  | mul x y hx hy =>
    rw [map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, hx, hy]

theorem cuspCoord_dist (z w : ℍ) : dist (cuspCoord z) (cuspCoord w) = dist z w := by
  rw [cuspCoord_apply, cuspCoord_apply, dist_smul]

/-- The closed horoball `{im w ≥ R}`. -/
def closedHoroball (R : ℝ) : Set ℍ := {z | R ≤ (cuspCoord z).im}

theorem mem_closedHoroball_iff (R : ℝ) (z : ℍ) : z ∈ closedHoroball R ↔ R ≤ (cuspCoord z).im :=
  Iff.rfl

theorem isClosed_closedHoroball (R : ℝ) : IsClosed (closedHoroball R) :=
  isClosed_le continuous_const (UpperHalfPlane.continuous_im.comp cuspCoord.continuous)

theorem baseAction_a₀_zpow_mem_closedHoroball_iff (R : ℝ) (k : ℤ) (z : ℍ) :
    baseAction (a₀ ^ k) z ∈ closedHoroball R ↔ z ∈ closedHoroball R := by
  simp only [mem_closedHoroball_iff, im_cuspCoord_a₀_zpow]

/-- The shell: a point of `B̄_{2R}` is at distance at least `log 2` from the complement of
`B_R`. -/
theorem log_two_le_dist_of_mem {R : ℝ} (hR : 0 < R) {u v : ℍ}
    (hu : 2 * R ≤ (cuspCoord u).im) (hv : (cuspCoord v).im ≤ R) : Real.log 2 ≤ dist u v := by
  have h := im_le_im_mul_exp_dist (cuspCoord u) (cuspCoord v)
  rw [cuspCoord_dist] at h
  have hpos := Real.exp_pos (dist u v)
  have h2 : (cuspCoord v).im * Real.exp (dist u v) ≤ R * Real.exp (dist u v) :=
    mul_le_mul_of_nonneg_right hv hpos.le
  have h3 : R * 2 ≤ R * Real.exp (dist u v) := by linarith
  have hexp : 2 ≤ Real.exp (dist u v) := le_of_mul_le_mul_left h3 hR
  calc Real.log 2 ≤ Real.log (Real.exp (dist u v)) := Real.log_le_log (by norm_num) hexp
    _ = dist u v := Real.log_exp _

/-- Under precise invariance of `B_R`, the union of the translates `γ⁻¹ B̄_{2R}` over any set of
`γ` is closed in `ℍ`. -/
theorem isClosed_iUnion_preimage_closedHoroball {R : ℝ} (hR : 0 < R)
    (hP : HoroballPreciselyInvariant R) (T : Set Γ) :
    IsClosed (⋃ γ ∈ T, baseAction γ ⁻¹' closedHoroball (2 * R)) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  choose γ hγT hγ using fun n => Set.mem_iUnion₂.mp (hx n)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (Real.log 2) (Real.log_pos one_lt_two)
  -- for `n ≥ N`, `γ_n z` lies in the open horoball `B_R`
  have key : ∀ n, N ≤ n → baseAction (γ n) z ∈ horoball R := by
    intro n hn
    by_contra hcon
    rw [mem_horoball_iff, not_lt] at hcon
    have := log_two_le_dist_of_mem hR (hγ n) hcon
    rw [baseAction_dist] at this
    exact absurd (hN n hn) (not_lt.mpr this)
  -- hence all `γ_n`, `n ≥ N`, lie in the coset `⟨a₀⟩ γ_N`
  have coset : ∀ n, N ≤ n → ∃ k : ℤ, γ n = a₀ ^ k * γ N := by
    intro n hn
    have h := hP (γ n * (γ N)⁻¹) (baseAction (γ N) z) (key N le_rfl) (by
      rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel_right]
      exact key n hn)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
  -- so the tail of the sequence lies in the closed set `γ_N⁻¹ B̄_{2R}`
  have hmem : ∀ n, N ≤ n → x n ∈ baseAction (γ N) ⁻¹' closedHoroball (2 * R) := by
    intro n hn
    obtain ⟨k, hk⟩ := coset n hn
    have h := hγ n
    rw [Set.mem_preimage, hk, map_mul, Homeomorph.mul_apply,
      baseAction_a₀_zpow_mem_closedHoroball_iff] at h
    exact h
  have hcl : IsClosed (baseAction (γ N) ⁻¹' closedHoroball (2 * R)) :=
    (isClosed_closedHoroball _).preimage (baseAction (γ N)).continuous
  exact Set.mem_iUnion₂.mpr
    ⟨γ N, hγT N, hcl.mem_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hmem⟩)⟩

/-- The base element of a deck transformation. -/
def deckBase (g : DeckGroup) : Γ := Classical.choose (paperData.deckGroup_le_affineLift g.2)

theorem deckBase_spec (g : DeckGroup) :
    ∃ c, paperData.IsAffineLift g (deckBase g) c :=
  Classical.choose_spec (paperData.deckGroup_le_affineLift g.2)

theorem deckGroup_smul_fst (g : DeckGroup) (p : Total 4) :
    (g • p).1 = baseAction (deckBase g) p.1 := by
  obtain ⟨c, hc⟩ := deckBase_spec g
  rw [LatticeData.deckGroup_smul_def, hc.1]

/-- P3a′ from P3a: the image in `X°` of the closed horoball `{im w ≥ 2R}` is closed. -/
theorem isClosed_image_closedHoroball {R : ℝ} (hR : 0 < R) (hP : HoroballPreciselyInvariant R) :
    IsClosed (openCenterMk '' {p : Total 4 | 2 * R ≤ cuspHeight p}) := by
  have hq : IsQuotientMap openCenterMk := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isClosed_preimage]
  have hset : openCenterMk ⁻¹' (openCenterMk '' {p : Total 4 | 2 * R ≤ cuspHeight p}) =
      Prod.fst ⁻¹' (⋃ γ ∈ Set.range deckBase, baseAction γ ⁻¹' closedHoroball (2 * R)) := by
    ext p
    constructor
    · rintro ⟨q, hq, hpq⟩
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hpq)
      refine Set.mem_iUnion₂.mpr ⟨deckBase g, ⟨g, rfl⟩, ?_⟩
      show 2 * R ≤ (cuspCoord (baseAction (deckBase g) p.1)).im
      rw [← deckGroup_smul_fst, hg]
      exact hq
    · intro hp
      obtain ⟨γ, ⟨g, rfl⟩, hg⟩ := Set.mem_iUnion₂.mp hp
      refine ⟨g • p, ?_, paperData.openCenterMk_smul g p⟩
      show 2 * R ≤ (cuspCoord (g • p).1).im
      rw [deckGroup_smul_fst]
      exact hg
  rw [hset]
  exact (isClosed_iUnion_preimage_closedHoroball hR hP _).preimage continuous_fst

end Center.Native
