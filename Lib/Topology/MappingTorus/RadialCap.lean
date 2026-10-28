/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.RadialTranslation

/-!
# Radial caps and cut-off translations

A *radial cap* on a space `C` over a space `A` is a continuous height `t : C → [0, 1)` together
with an open embedding `j : A × (0, 1) → C` onto `{t ≠ 0}` with `t ∘ j = r`. For an affine mapping
torus `A = A_{M,c}`, an exactly covariant `h : ℝ × (0, 1) → E` and a cut-off `χ` vanishing on
`[0, ε)`, the fibre translation by `χ(r) h(s, r)` extends by the identity over the central fibre
`t = 0` to a height-preserving homeomorphism of `C` (`cutoff_extension`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace RadialCap
section
universe u v w

/-- A radial cap on `C` over `A`: a height `C → [0, 1)` and an open embedding of `A × (0, 1)` onto
the locus of nonzero height, along which the height is the radius. -/
structure Data (A : Type u) [TopologicalSpace A] (C : Type v) [TopologicalSpace C] where
  height : C(C,ℝ)
  nonneg : ∀ x, 0 ≤ height x
  lt_one : ∀ x, height x < 1
  collar : A × MappingTorus.RadialTranslation.Radius → C
  embedding : Topology.IsOpenEmbedding collar
  range_collar : Set.range collar = {x | height x ≠ 0}
  height_collar : ∀ z, height (collar z) = z.2

section capMap
variable {A : Type u} [TopologicalSpace A] {C : Type v} [TopologicalSpace C]

/-- Transport of a self-map of `A × (0, 1)` along the collar, extended by the identity. -/
private def capMap (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius → A × MappingTorus.RadialTranslation.Radius) (x : C) : C := by
  classical
  exact if hx : x ∈ Set.range cap.collar then cap.collar (T hx.choose) else x

private theorem capMap_collar (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius → A × MappingTorus.RadialTranslation.Radius) (z : A × MappingTorus.RadialTranslation.Radius) :
    capMap cap T (cap.collar z) = cap.collar (T z) := by
  have hx : cap.collar z ∈ Set.range cap.collar := ⟨z, rfl⟩
  rw [capMap, dif_pos hx, cap.embedding.injective hx.choose_spec]

private theorem capMap_of_not_mem (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius → A × MappingTorus.RadialTranslation.Radius) (x : C)
    (hx : x ∉ Set.range cap.collar) : capMap cap T x = x := by
  rw [capMap, dif_neg hx]

/-- A self-homeomorphism of `A × (0, 1)` which is the identity at radii below `ε` transports to a
continuous self-map of `C`. -/
private theorem continuous_capMap (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius) (eps : ℝ)
    (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z) :
    Continuous (capMap cap T) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Set.range cap.collar
  · have : Nonempty (A × MappingTorus.RadialTranslation.Radius) := ⟨hx.choose⟩
    let P := cap.embedding.toOpenPartialHomeomorph cap.collar
    have htarget : x ∈ P.target := by
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact hx
    have heq : capMap cap T =ᶠ[nhds x] (cap.collar ∘ T ∘ P.symm) := by
      filter_upwards [P.open_target.mem_nhds htarget] with y hy
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
      obtain ⟨z, rfl⟩ := hy
      simp only [Function.comp_apply]
      rw [capMap_collar, cap.embedding.toOpenPartialHomeomorph_left_inv]
    refine ContinuousAt.congr ?_ heq.symm
    exact cap.embedding.continuous.continuousAt.comp
      (T.continuous.continuousAt.comp (P.continuousAt_symm htarget))
  · have h0 : cap.height x = 0 := by
      by_contra h
      exact hx (by rw [cap.range_collar]; exact h)
    have heq : capMap cap T =ᶠ[nhds x] id := by
      have hopen : IsOpen {y | cap.height y < eps} := isOpen_lt cap.height.continuous
        continuous_const
      filter_upwards [hopen.mem_nhds (by simp [h0, heps])] with y hy
      by_cases hy' : y ∈ Set.range cap.collar
      · obtain ⟨z, rfl⟩ := hy'
        rw [capMap_collar, hT z (by simpa [cap.height_collar] using hy)]
        rfl
      · exact capMap_of_not_mem cap T y hy'
    exact ContinuousAt.congr continuousAt_id heq.symm

/-- A self-homeomorphism of `A × (0, 1)` which is the identity at radii below `ε` transports to a
self-homeomorphism of `C`. -/
private def capHomeomorph (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius) (eps : ℝ)
    (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z) : C ≃ₜ C where
  toFun := capMap cap T
  invFun := capMap cap T.symm
  left_inv x := by
    by_cases hx : x ∈ Set.range cap.collar
    · obtain ⟨z, rfl⟩ := hx
      simp only [capMap_collar, Homeomorph.symm_apply_apply]
    · simp only [capMap_of_not_mem cap _ x hx]
  right_inv x := by
    by_cases hx : x ∈ Set.range cap.collar
    · obtain ⟨z, rfl⟩ := hx
      simp only [capMap_collar, Homeomorph.apply_symm_apply]
    · simp only [capMap_of_not_mem cap _ x hx]
  continuous_toFun := continuous_capMap cap T eps heps hT
  continuous_invFun := continuous_capMap cap T.symm eps heps fun z hz => by
    rw [Homeomorph.symm_apply_eq, hT z hz]

private theorem capHomeomorph_collar (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius) (eps : ℝ)
    (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z) (z : A × MappingTorus.RadialTranslation.Radius) :
    capHomeomorph cap T eps heps hT (cap.collar z) = cap.collar (T z) :=
  capMap_collar cap T z

private theorem capHomeomorph_symm_collar (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius)
    (eps : ℝ) (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z)
    (z : A × MappingTorus.RadialTranslation.Radius) :
    (capHomeomorph cap T eps heps hT).symm (cap.collar z) = cap.collar (T.symm z) :=
  capMap_collar cap T.symm z

private theorem capHomeomorph_height (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius) (eps : ℝ)
    (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z)
    (hrad : ∀ z, (T z).2 = z.2) (x : C) :
    cap.height (capHomeomorph cap T eps heps hT x) = cap.height x := by
  by_cases hx : x ∈ Set.range cap.collar
  · obtain ⟨z, rfl⟩ := hx
    rw [capHomeomorph_collar, cap.height_collar, cap.height_collar, hrad]
  · exact congrArg cap.height (capMap_of_not_mem cap T x hx)

private theorem capHomeomorph_small (cap : Data A C) (T : A × MappingTorus.RadialTranslation.Radius ≃ₜ A × MappingTorus.RadialTranslation.Radius) (eps : ℝ)
    (heps : 0 < eps) (hT : ∀ z : A × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z) (x : C)
    (hx : cap.height x < eps) : capHomeomorph cap T eps heps hT x = x := by
  by_cases hx' : x ∈ Set.range cap.collar
  · obtain ⟨z, rfl⟩ := hx'
    rw [capHomeomorph_collar, hT z (by rwa [cap.height_collar] at hx)]
  · exact capMap_of_not_mem cap T x hx'

end capMap

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Type v} [TopologicalSpace C]

/-- A covariant radial family cut off near the central fibre extends by the identity to a
height-preserving homeomorphism of the cap, acting on the collar by the fibre translation
`[x, s] ↦ [x + χ(r) h(s, r), s]` with inverse the subtraction. -/
theorem cutoff_extension (D : MappingTorus.LatticeModel.Data E) (c : E)
    (cap : Data (D.Total c) C) (h : C(ℝ × MappingTorus.RadialTranslation.Radius,E))
    (hh : ∀ s r, h (s+1,r) = D.monodromy (h (s,r)))
    (chi : C(ℝ,ℝ)) (eps r₀ r₁ : ℝ)
    (heps : 0 < eps) (her : eps < r₀) (hrr : r₀ < r₁) (hr1 : r₁ < 1)
    (hz : ∀ r, r < eps → chi r = 0)
    (hone : ∀ r ∈ Set.Icc r₀ r₁, chi r = 1) :
    ∃ b : C ≃ₜ C,
      (∀ x, cap.height (b x) = cap.height x) ∧
      (∀ x, cap.height x < eps → b x = x) ∧
      (∀ x s r, b (cap.collar (D.point c x s,r)) =
        cap.collar (D.point c (x + D.lattice.mkQ (chi r • h (s,r))) s,r)) ∧
      (∀ x s r, b.symm (cap.collar (D.point c x s,r)) =
        cap.collar (D.point c (x - D.lattice.mkQ (chi r • h (s,r))) s,r)) := by
  let g : C(ℝ × MappingTorus.RadialTranslation.Radius, D.Fibre) :=
    ⟨fun p => D.lattice.mkQ (chi p.2 • h p), (Submodule.continuous_mkQ D.lattice).comp
      ((chi.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul h.continuous)⟩
  have hg : ∀ s r, g (s+1,r) = D.fibreMonodromy (g (s,r)) := by
    intro s r
    change D.lattice.mkQ (chi r • h (s+1,r)) = D.fibreMonodromy (D.lattice.mkQ (chi r • h (s,r)))
    rw [D.fibreMonodromy_mk, hh, D.monodromy.map_smul]
  let T := MappingTorus.RadialTranslation.familyTranslation D c g hg
  have hpt : ∀ x s (r : MappingTorus.RadialTranslation.Radius), T (D.point c x s, r) =
      (D.point c (x + D.lattice.mkQ (chi r • h (s,r))) s, r) := fun x s r =>
    MappingTorus.RadialTranslation.familyTranslation_point D c g hg x s r
  have hptsymm : ∀ x s (r : MappingTorus.RadialTranslation.Radius), T.symm (D.point c x s, r) =
      (D.point c (x - D.lattice.mkQ (chi r • h (s,r))) s, r) := fun x s r => by
    rw [Homeomorph.symm_apply_eq, hpt, sub_add_cancel]
  have hT : ∀ z : D.Total c × MappingTorus.RadialTranslation.Radius, (z.2 : ℝ) < eps → T z = z := by
    rintro ⟨w, r⟩ hr
    obtain ⟨x, s, rfl⟩ := D.point_surjective c w
    rw [hpt, hz r hr, zero_smul, map_zero, add_zero]
  have hrad : ∀ z, (T z).2 = z.2 := fun z =>
    MappingTorus.RadialTranslation.familyTranslation_radius D c g hg z
  refine ⟨capHomeomorph cap T eps heps hT, capHomeomorph_height cap T eps heps hT hrad,
    capHomeomorph_small cap T eps heps hT, fun x s r => ?_, fun x s r => ?_⟩
  · rw [capHomeomorph_collar, hpt]
  · rw [capHomeomorph_symm_collar, hptsymm]

end
end RadialCap
