/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A supported scalar change of the collar radius

A continuous strictly increasing positive function `φ` on `(0, a]` with `φ r → 0` as `r → 0` and
`φ a < b < 1` extends to an increasing homeomorphism of `(0, 1)` which is `φ` on `(0, a]`, affine
on `[a, b]` and the identity on `[b, 1)`.
-/

noncomputable section
open Set Filter Topology
namespace Collar

/-- The piecewise extension: `φ` up to `a`, affine from `(a, φ a)` to `(b, b)`, then the identity. -/
private def scalarExtension (a b : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ a then φ r else if r ≤ b then φ a + (r - a) * ((b - φ a) / (b - a)) else r

/-- A strictly increasing positive continuous `φ` on `(0, a]` with limit zero at zero and
`φ a < b < 1` extends to an increasing homeomorphism of `(0, 1)` which is `φ` up to `a` and the
identity from `b` on. -/
theorem supported_scalar_homeomorph (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (φ : ℝ → ℝ) (hφ : ContinuousOn φ (Ioc 0 a))
    (hmono : StrictMonoOn φ (Ioc 0 a)) (hpos : ∀ r ∈ Ioc 0 a, 0 < φ r)
    (hbound : φ a < b) (hzero : Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∃ F : Ioo (0:ℝ) 1 ≃ₜ Ioo (0:ℝ) 1,
      (∀ r, r.val ≤ a → (F r).val=φ r.val) ∧
      (∀ r, b ≤ r.val → F r=r) ∧
      StrictMono (fun r => (F r).val) := by
  set ψ := scalarExtension a b φ with hψ
  have hba : 0 < b - a := by linarith
  have hslope : 0 < (b - φ a) / (b - a) := div_pos (by linarith) hba
  have haI : a ∈ Ioc 0 a := ⟨ha, le_rfl⟩
  have hψa : ∀ r, r ≤ a → ψ r = φ r := fun r hr => by simp [hψ, scalarExtension, hr]
  have hψm : ∀ r, a < r → r ≤ b → ψ r = φ a + (r - a) * ((b - φ a) / (b - a)) := fun r h1 h2 => by
    simp [hψ, scalarExtension, not_le.mpr h1, h2]
  have hψb : ∀ r, b < r → ψ r = r := fun r h => by
    simp [hψ, scalarExtension, not_le.mpr (hab.trans h), not_le.mpr h]
  -- the affine piece at `b` is `b`
  have hlinb : φ a + (b - a) * ((b - φ a) / (b - a)) = b := by
    field_simp; ring
  -- values lie in `(0, 1)`
  have hval : ∀ r ∈ Ioo (0:ℝ) 1, ψ r ∈ Ioo (0:ℝ) 1 := by
    intro r hr
    rcases le_or_gt r a with h1 | h1
    · rw [hψa r h1]
      refine ⟨hpos r ⟨hr.1, h1⟩, ?_⟩
      have := hmono.monotoneOn ⟨hr.1, h1⟩ haI h1
      linarith
    rcases le_or_gt r b with h2 | h2
    · rw [hψm r h1 h2]
      have h0 := hpos a haI
      constructor
      · have : 0 ≤ (r - a) * ((b - φ a) / (b - a)) := mul_nonneg (by linarith) hslope.le
        linarith
      · have : (r - a) * ((b - φ a) / (b - a)) ≤ (b - a) * ((b - φ a) / (b - a)) :=
          mul_le_mul_of_nonneg_right (by linarith) hslope.le
        linarith
    · rw [hψb r h2]; exact hr
  -- strict monotonicity on `(0, 1)`
  have hlt : ∀ r s, 0 < r → r < s → ψ r < ψ s := by
    intro r s hr hrs
    have hφa : ∀ t ∈ Ioc 0 a, φ t ≤ φ a := fun t ht => hmono.monotoneOn ht haI ht.2
    rcases le_or_gt s a with hs | hs
    · rw [hψa r (hrs.le.trans hs), hψa s hs]
      exact hmono ⟨hr, hrs.le.trans hs⟩ ⟨hr.trans hrs, hs⟩ hrs
    rcases le_or_gt s b with hs2 | hs2
    · rw [hψm s hs hs2]
      have hspos : 0 < (s - a) * ((b - φ a) / (b - a)) := mul_pos (by linarith) hslope
      rcases le_or_gt r a with hra | hra
      · rw [hψa r hra]; linarith [hφa r ⟨hr, hra⟩]
      · rw [hψm r hra (hrs.le.trans hs2)]
        nlinarith
    · rw [hψb s hs2]
      rcases le_or_gt r a with hra | hra
      · rw [hψa r hra]; linarith [hφa r ⟨hr, hra⟩]
      rcases le_or_gt r b with hrb | hrb
      · rw [hψm r hra hrb]
        have : (r - a) * ((b - φ a) / (b - a)) ≤ (b - a) * ((b - φ a) / (b - a)) :=
          mul_le_mul_of_nonneg_right (by linarith) hslope.le
        linarith
      · rw [hψb r hrb]; exact hrs
  let f : Ioo (0:ℝ) 1 → Ioo (0:ℝ) 1 := fun r => ⟨ψ r.val, hval r.val r.property⟩
  have hf : StrictMono f := fun r s hrs => hlt r.val s.val r.property.1 hrs
  -- surjectivity
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases le_or_gt y (φ a) with h1 | h1
    · -- below `φ a`: intermediate values of `φ` on `[ε, a]`
      obtain ⟨ε, hε, hεy⟩ : ∃ ε ∈ Ioc 0 a, φ ε < y := by
        have hev : ∀ᶠ t in nhdsWithin 0 (Ioi 0), φ t < y :=
          hzero (Iio_mem_nhds hy.1)
        have hev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Ioi 0), t ∈ Ioc 0 a :=
          inter_mem_nhdsWithin (Ioi 0) (Iic_mem_nhds ha)
        obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
        exact ⟨t, ht2, ht1⟩
      have hcont : ContinuousOn φ (Icc ε a) := hφ.mono fun t ht => ⟨hε.1.trans_le ht.1, ht.2⟩
      obtain ⟨r, hr, hry⟩ := intermediate_value_Icc hε.2 hcont ⟨hεy.le, h1⟩
      have hr1 : r < 1 := hr.2.trans_lt (hab.trans hb)
      refine ⟨⟨r, hε.1.trans_le hr.1, hr1⟩, Subtype.ext ?_⟩
      change ψ r = y
      rw [hψa r hr.2, hry]
    rcases le_or_gt y b with h2 | h2
    · -- the affine piece
      set r := a + (y - φ a) / ((b - φ a) / (b - a)) with hr
      have hra : a < r := by
        have : 0 < (y - φ a) / ((b - φ a) / (b - a)) := div_pos (by linarith) hslope
        linarith
      have hrb : r ≤ b := by
        have : (y - φ a) / ((b - φ a) / (b - a)) ≤ b - a := by
          rw [div_le_iff₀ hslope]
          have : (b - a) * ((b - φ a) / (b - a)) = b - φ a := by field_simp
          linarith
        linarith
      refine ⟨⟨r, ha.trans hra, hrb.trans_lt hb⟩, Subtype.ext ?_⟩
      change ψ r = y
      rw [hψm r hra hrb, hr, add_sub_cancel_left, div_mul_cancel₀ _ hslope.ne']
      ring
    · exact ⟨⟨y, hy⟩, Subtype.ext (hψb y h2)⟩
  let e := StrictMono.orderIsoOfSurjective f hf hsurj
  refine ⟨e.toHomeomorph, ?_, ?_, ?_⟩
  · intro r hr
    change ψ r.val = φ r.val
    exact hψa r.val hr
  · intro r hr
    apply Subtype.ext
    change ψ r.val = r.val
    rcases hr.lt_or_eq with h | h
    · exact hψb r.val h
    · rw [← h, hψm b hab le_rfl, hlinb]
  · intro r s hrs
    exact hlt r.val s.val r.property.1 hrs

end Collar
end
