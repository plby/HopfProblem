/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.CollarParam

/-!
# The action of `Λ̄` on the tube is free

The paper's Construction 2.5: on a fibre `0 < |t| < 1` a nonzero `λ` acts by the translation
`(log t) B₀ λ` in logarithmic coordinates, which is not a period; at `t = 0` it translates every
cone of the periodic fan.  Here: a torus point `u` with `|u₂| < 1` fixed by the twist has
`u₂^{μ₁} = 1`, so `μ₁ = 0` (`|u₂| ≠ 1`), and a point of the central fibre has a nonempty finite set
of zero rays translated onto itself by `(a, b) ↦ (a + μ₁, b + μ₂)`, which forces `μ = 0` by
summing the coordinates.  Hence `Deck` acts on `Tube` with `IsCancelSMul`, and the orbit map
`Tube → N₀` is a quotient covering map in Mathlib's sense (`isQuotientCoveringMap_capMk`).

Everything in this module is proved.
-/

open Topology Filter Set

noncomputable section

namespace Center.Native.ToricCap

/-- A finite nonempty set of height-one vectors translated onto itself is translated by zero. -/
theorem shift_eq_zero_of_image_eq {Z : Finset N} (hne : Z.Nonempty) (hh : ∀ v ∈ Z, v 2 = 1)
    {μ : ℤ × ℤ} (hZ : Z.image (latticeShift μ) = Z) : μ = 0 := by
  have hsum : ∀ k : Fin 3, ∑ v ∈ Z, latticeShift μ v k = ∑ v ∈ Z, v k := fun k => by
    conv_rhs => rw [← hZ]
    rw [Finset.sum_image fun v _ w _ h => latticeShift_injective μ h]
  have h0 := hsum 0
  have h1 := hsum 1
  simp only [latticeShift, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_add_distrib] at h0 h1
  have hc1 : ∑ v ∈ Z, v 2 * μ.1 = Z.card * μ.1 := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hh v hv, one_mul], Finset.sum_const, nsmul_eq_mul]
  have hc2 : ∑ v ∈ Z, v 2 * μ.2 = Z.card * μ.2 := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hh v hv, one_mul], Finset.sum_const, nsmul_eq_mul]
  rw [hc1] at h0
  rw [hc2] at h1
  have hcard : (Z.card : ℤ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  refine Prod.ext ?_ ?_
  · have : (Z.card : ℤ) * μ.1 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcard
  · have : (Z.card : ℤ) * μ.2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcard

/-- The zero rays of a chart point as a finset. -/
def zeroRaysFinset (σ : Tri) (x : Fin 3 → ℂ) : Finset N :=
  (Finset.univ.filter fun i => x i = 0).image (ray σ)

theorem coe_zeroRaysFinset (σ : Tri) (x : Fin 3 → ℂ) :
    (zeroRaysFinset σ x : Set N) = zeroRays (σ, x) := by
  ext v
  simp only [zeroRaysFinset, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_image, Set.mem_ofPred_eq, zeroRays]

/-- A point of the tube fixed by `Φ_μ` has `μ = 0`. -/
theorem deckAct_eq_self_imp {μ : ℤ × ℤ} {y : Threefold} (hy : ‖height y‖ < 1)
    (h : deckAct μ y = y) : μ = 0 := by
  induction y using Threefold.ind with
  | h σ x =>
  rw [deckAct_chart, chart, chart, toric_eq_iff] at h
  by_cases hx : ∀ i, x i ≠ 0
  · -- a torus point: the twist fixes it only for `μ = 0`
    have hy' : height (chart σ x) ≠ 0 := (height_chart_ne_zero_iff σ x).mpr hx
    obtain ⟨u, hu, huy⟩ := exists_torusMk_of_height_ne_zero hy'
    have h' : torusMk (twist μ u) = torusMk u := by
      rw [← deckAct_torusMk μ hu, huy, deckAct_chart]
      exact (toric_eq_iff _ _).mpr h
    have hu' := torusMk_injective (twist_ne_zero hu μ) hu h'
    have hu2 : ‖u 2‖ < 1 := by rw [← height_torusMk hu, huy]; exact hy
    have hu2' : 0 < ‖u 2‖ := norm_pos_iff.mpr (hu 2)
    have key : ∀ n : ℤ, u 2 ^ n = 1 → n = 0 := fun n hn => by
      have : ‖u 2‖ ^ n = 1 := by rw [← norm_zpow, hn, norm_one]
      exact (zpow_eq_one_iff_right₀ hu2'.le hu2.ne).mp this
    have e0 := congrFun hu' 0
    have e1 := congrFun hu' 1
    simp only [twist, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have h0 : u 2 ^ μ.1 = 1 := by
      have := mul_left_cancel₀ (hu 0) (e0.trans (mul_one _).symm); exact this
    have h1 : u 2 ^ μ.2 = 1 := by
      have := mul_left_cancel₀ (hu 1) (e1.trans (mul_one _).symm); exact this
    exact Prod.ext (key _ h0) (key _ h1)
  · -- a point of the central fibre: the zero rays are translated onto themselves
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    simp only [chartInv, Prod.mk.injEq] at h
    have hZ : (zeroRaysFinset σ x).image (latticeShift μ) = zeroRaysFinset σ x := by
      apply Finset.coe_injective
      rw [Finset.coe_image, coe_zeroRaysFinset, ← zeroRays_shift]
      exact h.1
    refine shift_eq_zero_of_image_eq ⟨ray σ i, ?_⟩ ?_ hZ
    · simp only [zeroRaysFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, rfl⟩
    · intro v hv
      simp only [zeroRaysFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨j, -, rfl⟩ := hv
      exact ray_height σ j

/-- The action of `Λ̄` on the tube is free. -/
theorem deck_smul_eq_self_imp (g : Deck) (y : Tube) (h : g • y = y) : g = 1 := by
  have := deckAct_eq_self_imp y.2 (congrArg Subtype.val h)
  exact this

instance : IsCancelSMul Deck Tube := isCancelSMul_iff_eq_one_of_smul_eq.mpr deck_smul_eq_self_imp

/-- The orbit map `Y_{<1} → N₀` is a quotient covering map with group `Λ̄`. -/
theorem isQuotientCoveringMap_capMk : IsQuotientCoveringMap capMk Deck :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

end Center.Native.ToricCap
