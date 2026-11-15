/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Equivariant.AffineSections

/-!
# Unused affine interpolation of equivariant sections

Affine interpolation of two equivariant sections and of two smooth maps, from
`Lib.Topology.Equivariant.AffineSections`; nothing uses them.  Moved here verbatim.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace EquivariantAffine

open scoped BigOperators

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [Group G]
variable {U : Type w} [TopologicalSpace U] [MulAction G U]

/-- Affine interpolation of two equivariant sections is jointly continuous and equivariant. -/
theorem interpolate (R : G →* (E ≃L[ℝ] E)) (coc : G → E) (h₀ h₁ : C(U, E))
    (he₀ : ∀ g x, h₀ (g • x) = R g (h₀ x) + coc g)
    (he₁ : ∀ g x, h₁ (g • x) = R g (h₁ x) + coc g) :
    Continuous (fun z : ℝ × U => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2) ∧
      ∀ (t : ℝ) g x, (1 - t) • h₀ (g • x) + t • h₁ (g • x) =
        R g ((1 - t) • h₀ x + t • h₁ x) + coc g := by
  refine ⟨((continuous_const.sub continuous_fst).smul (h₀.continuous.comp continuous_snd)).add
    (continuous_fst.smul (h₁.continuous.comp continuous_snd)), fun t g x => ?_⟩
  rw [he₀, he₁, map_add, map_smul, map_smul]
  module

/-- Affine interpolation of two smooth maps is jointly smooth. -/
theorem smooth_interpolation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (h₀ h₁ : U → E) (h₀s : ContMDiff I (𝓘(ℝ, E)) ∞ h₀) (h₁s : ContMDiff I (𝓘(ℝ, E)) ∞ h₁) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E)) ∞
      (fun z : ℝ × U => (1 - z.1) • h₀ z.2 + z.1 • h₁ z.2) := by
  intro z
  obtain ⟨c₀, d₀⟩ := contMDiffAt_iff.1 (h₀s z.2)
  obtain ⟨c₁, d₁⟩ := contMDiffAt_iff.1 (h₁s z.2)
  rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at d₀ d₁
  rw [contMDiffAt_iff, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
    extChartAt_prod, PartialEquiv.prod_symm, ModelWithCorners.range_prod,
    extChartAt_model_space_eq_id]
  refine ⟨((continuousAt_const.sub continuousAt_fst).smul (c₀.comp continuousAt_snd)).add
    (continuousAt_fst.smul (c₁.comp continuousAt_snd)), ?_⟩
  set p := (PartialEquiv.refl ℝ).prod (extChartAt I z.2) z
  have hs : MapsTo Prod.snd (range (𝓘(ℝ, ℝ)) ×ˢ range I) (range I) := fun y hy => hy.2
  have a₀ := d₀.comp p contDiffWithinAt_snd hs
  have a₁ := d₁.comp p contDiffWithinAt_snd hs
  have f₁ : ContDiffWithinAt ℝ ∞ (fun y : ℝ × F => y.1) (range (𝓘(ℝ, ℝ)) ×ˢ range I) p :=
    contDiffWithinAt_fst
  exact ((contDiffWithinAt_const.sub f₁).smul a₀).add (f₁.smul a₁)

end EquivariantAffine

end

#print axioms EquivariantAffine.interpolate
#print axioms EquivariantAffine.smooth_interpolation
