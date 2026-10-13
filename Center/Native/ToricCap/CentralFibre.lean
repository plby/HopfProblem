/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.CuspData

/-!
# The central fibre of the toric cusp cap

The central fibre `W = {t = 0}/Λ̄ ⊆ N₀` of the toric degeneration (the paper's degree-six toric
surface with opposite boundary curves identified) is the fibre of the cap projection over the
cusp point: `capProjection⁻¹ {cusp} = W` (`capProjection_eq_cuspPoint_iff`), it is closed and
compact (the complement of the open collar image, inside the compact inner cap), and it is
exactly the complement of the torus part `range collar`.

This fixes the object of the paper's Lemma 4.4 (`cuspSpecialization` of
`Center/reports/native/ITEM-23.md`, item (ii) of P9 at the cusp): the stalk of `Rᵇ f_* ℤ` at the
cusp point against `Hᵇ(W; ℤ)`.  The statement is recorded in `Center/reports/native/ITEM-26.md`;
nothing consumes it yet.
-/

open Set Topology

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-- The central fibre `W = {t = 0}/Λ̄` of the toric cusp cap. -/
def centralFibre : Set Cap := {p | capHeight p = 0}

theorem isClosed_centralFibre : IsClosed centralFibre :=
  isClosed_singleton.preimage continuous_capHeight

/-- The central fibre is the complement of the torus part (the image of the collar). -/
theorem centralFibre_eq_compl_range_collar : centralFibre = (range collar)ᶜ := by
  ext p
  constructor
  · intro hp hr
    obtain ⟨q, rfl⟩ := hr
    exact capHeight_collar_ne_zero q hp
  · intro hp
    by_contra h
    obtain ⟨q, hq⟩ := exists_collar_eq (p := p) h
    exact hp ⟨q, hq⟩

/-- The central fibre lies in the inner cap. -/
theorem centralFibre_subset_innerCap :
    centralFibre ⊆ (collar '' {q | 1 / 2 < (q.2 : ℝ)})ᶜ := by
  rw [collar_image_compl]
  intro p hp
  show ‖capHeight p‖ ≤ 1 / 2
  rw [show capHeight p = 0 from hp, norm_zero]
  norm_num

/-- **The central fibre is compact.** -/
theorem isCompact_centralFibre : IsCompact centralFibre :=
  isCompact_compl_collar_outer.of_isClosed_subset isClosed_centralFibre
    centralFibre_subset_innerCap

/-- The cap projection sends exactly the central fibre to the cusp point. -/
theorem capProjection_eq_cuspPoint_iff (R : ℝ) (hR : 0 < R) (p : Cap) :
    capProjection R hR p = cuspPoint ↔ p ∈ centralFibre := by
  constructor
  · intro h
    by_contra hp
    rw [capProjection_of_ne hR hp] at h
    exact OnePoint.coe_ne_infty _ h
  · intro hp
    exact capProjection_of_eq hR hp

/-- The fibre of the cap projection over the cusp point is the central fibre. -/
theorem capProjection_preimage_cuspPoint (R : ℝ) (hR : 0 < R) :
    capProjection R hR ⁻¹' {cuspPoint} = centralFibre := by
  ext p
  simp only [mem_preimage, mem_singleton_iff]
  exact capProjection_eq_cuspPoint_iff R hR p

/-- The central fibre is nonempty: the origin of any chart lies on it. -/
theorem centralFibre_nonempty : centralFibre.Nonempty := by
  refine ⟨capMk ⟨chart baseCone 0, ?_⟩, ?_⟩
  · show ‖height (chart baseCone 0)‖ < 1
    rw [height_chart]; simp
  · show height (chart baseCone 0) = 0
    rw [height_chart]; simp

end Center.Native.ToricCap

end
