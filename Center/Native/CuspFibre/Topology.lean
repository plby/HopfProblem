/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.RegularFibre
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre

/-!
# The central fibre inside the closed family

The inclusion of the cap identifies its central fibre with the fibre of the glued projection
over the cusp, for every framing. The two base cones give a cover by six coordinate faces.
-/

noncomputable section

open Set Topology
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre

namespace Center.Native.CuspFibre

/-- The concrete central fibre, with its subspace topology. -/
abbrev W := ToricCap.centralFibre

instance : CompactSpace W := isCompact_iff_compactSpace.mp ToricCap.isCompact_centralFibre

instance : Nonempty W := ToricCap.centralFibre_nonempty.to_subtype

/-- The inclusion of the central fibre in the fibre of the glued projection. -/
def toProjectionFibre (ℓ : ℤ) : W → Fibre (toricCuspCap.projectionHom ℓ) cuspPoint :=
  fun p => ⟨toricCuspCap.capInclusion ℓ p.1,
    (ToricCap.capProjection_eq_cuspPoint_iff _ _ p.1).mpr p.2⟩

theorem continuous_toProjectionFibre (ℓ : ℤ) : Continuous (toProjectionFibre ℓ) :=
  (toricCuspCap.continuous_capInclusion ℓ).comp continuous_subtype_val |>.subtype_mk _

theorem toProjectionFibre_bijective (ℓ : ℤ) : Function.Bijective (toProjectionFibre ℓ) := by
  constructor
  · intro p q h
    apply Subtype.ext
    exact (Glue.isOpenEmbedding_inr toricCuspCap.cuspEnd_isOpenEmbedding
      (toricCuspCap.shearedCollar_isOpenEmbedding ℓ)).injective (congrArg Subtype.val h)
  · intro z
    obtain ⟨v, hv⟩ := Glue.mk_surjective _ _ z.1
    rcases v with x | y
    · have hz := z.2
      rw [← hv] at hz
      exact (OnePoint.coe_ne_infty (baseProjection x) hz).elim
    · have hy : y ∈ ToricCap.centralFibre :=
        (ToricCap.capProjection_eq_cuspPoint_iff _ _ y).mp (by
          change toricProjection ℓ (toricCuspCap.capInclusion ℓ y) = cuspPoint
          rw [show toricCuspCap.capInclusion ℓ y = z.1 from hv]
          exact z.2)
      exact ⟨⟨y, hy⟩, Subtype.ext hv⟩

/-- The cap's central fibre is the literal point fibre of the closed-family projection. -/
def projectionFibreHomeo (ℓ : ℤ) : W ≃ₜ Fibre (toricCuspCap.projectionHom ℓ) cuspPoint :=
  (Equiv.ofBijective (toProjectionFibre ℓ) (toProjectionFibre_bijective ℓ)).toHomeomorphOfContinuousClosed
    (continuous_toProjectionFibre ℓ) (continuous_toProjectionFibre ℓ).isClosedMap

open ToricCap

/-- Every central point is represented in one of the six coordinate faces of the two
base-cone polydiscs. -/
theorem exists_coordinateFace (p : W) :
    ∃ (σ : Tri) (_ : σ ∈ baseCones) (x : Fin 3 → ℂ) (hx : x ∈ polydisc)
      (i : Fin 3), x i = 0 ∧
        capMk ⟨ToricCap.chart σ x, polydisc_subset_tube σ ⟨x, hx, rfl⟩⟩ = p.1 := by
  have hp : p.1 ∈ innerCore := by
    rw [← innerCap_eq_innerCore]
    change ‖capHeight p.1‖ ≤ 1 / 2
    rw [show capHeight p.1 = 0 from p.2, norm_zero]
    norm_num
  obtain ⟨y, hy, hyp⟩ := hp
  obtain ⟨σ, hσ, x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
  have hz : height (ToricCap.chart σ x) = 0 := by
    rw [hxy]
    change capHeight (capMk y) = 0
    rw [hyp]
    exact p.2
  have hex : ∃ i, x i = 0 := by
    by_contra h
    push Not at h
    exact (height_chart_ne_zero_iff σ x).mpr h hz
  obtain ⟨i, hi⟩ := hex
  refine ⟨σ, hσ, x, hx, i, hi, ?_⟩
  exact (congrArg capMk (Subtype.ext hxy)).trans hyp

end Center.Native.CuspFibre
