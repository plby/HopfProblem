/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Atlas
import Lib.Geometry.Complex.Quotient
import Center.Native.Smooth.ToricCap

/-!
# The native toric cap as a complex manifold

The toric threefold `Y` with its actual toric charts and monomial transitions is a complex
manifold (`toricThreefold_isManifold`), the deck translations are holomorphic
(`toricDeck_holomorphic`), the open tube `Y_{<1}` is a complex manifold with holomorphic lattice
action (`toricTube_isManifold`, `toricTube_action_holomorphic`), and the cap `N₀ = Y_{<1}/Λ̄` is
the holomorphic quotient with holomorphic local-diffeomorphic quotient map (`toricCap_isManifold`).
`capAtlas` is the same structure read on the model `E₃ = EuclideanSpace ℂ (Fin 3)`
(`cap_isManifold`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N20
open _root_.Center.Native _root_.Center.Native.ToricCap
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The toric threefold is a complex manifold: its transitions are the monomial maps. -/
theorem toricThreefold_isManifold : IsManifold 𝓘(ℂ, ModelSpace) 1 Threefold := by
  apply isManifold_of_contDiffOn 𝓘(ℂ, ModelSpace) 1 Threefold
  rintro c c' ⟨σ, rfl⟩ ⟨σ', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  rw [transition_source]
  refine ((contDiffOn_transition σ σ').of_le (by exact_mod_cast le_top)).congr fun x hx => ?_
  simp only [OpenPartialHomeomorph.trans_apply, coordChart_symm_apply]
  exact coordChart_chart_of_mem σ σ' hx

/-- The chart maps `ℂ³ → Y` are holomorphic. -/
theorem toricChart_holomorphic (σ : Tri) :
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 (chart σ) := by
  have := toricThreefold_isManifold
  have hm : coordChart σ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ModelSpace) 1 Threefold :=
    IsManifold.subset_maximalAtlas (mem_range_self σ)
  have h := contMDiffOn_symm_of_mem_maximalAtlas hm
  rw [coordChart_target, contMDiffOn_univ] at h
  exact h

/-- The coordinate charts of `Y` are holomorphic on their sources. -/
theorem toricCoordChart_holomorphicOn (σ : Tri) :
    ContMDiffOn 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 (coordChart σ) (range (chart σ)) := by
  have := toricThreefold_isManifold
  have hm : coordChart σ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ModelSpace) 1 Threefold :=
    IsManifold.subset_maximalAtlas (mem_range_self σ)
  have h := contMDiffOn_of_mem_maximalAtlas hm
  rwa [coordChart_source] at h

/-- A map out of `Y` is holomorphic when it is holomorphic in every chart. -/
theorem holomorphic_of_chart {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners ℂ F H)
    {g : Threefold → N}
    (hg : ∀ σ, ContMDiff 𝓘(ℂ, ModelSpace) I 1 (g ∘ chart σ)) :
    ContMDiff 𝓘(ℂ, ModelSpace) I 1 g := by
  intro y
  induction y using Threefold.ind with
  | h σ x =>
    have h1 : ContMDiffAt 𝓘(ℂ, ModelSpace) I 1 ((g ∘ chart σ) ∘ coordChart σ) (chart σ x) :=
      (hg σ).contMDiffAt.comp (chart σ x) ((toricCoordChart_holomorphicOn σ).contMDiffAt
        ((chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)]
      with y hy
    obtain ⟨x', rfl⟩ := hy
    simp

/-- The deck translations are holomorphic on `Y` (the identity in charts). -/
theorem toricDeck_holomorphic (μ : ℤ × ℤ) :
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 (deckAct μ) := by
  refine holomorphic_of_chart 𝓘(ℂ, ModelSpace) fun σ => ?_
  refine (toricChart_holomorphic (shift μ σ)).congr fun x => ?_
  simp [deckAct_chart]

/-- The open tube is a complex manifold. -/
theorem toricTube_isManifold : IsManifold 𝓘(ℂ, ModelSpace) 1 Tube := by
  have := toricThreefold_isManifold
  exact inferInstanceAs (IsManifold 𝓘(ℂ, ModelSpace) 1 tubeOpens)

/-- The deck action on the tube is holomorphic. -/
theorem toricTube_action_holomorphic (g : Deck) :
    ContMDiff 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 (fun p : Tube => g • p) := by
  have := toricThreefold_isManifold
  refine (ComplexManifold.holomorphic_into_open_iff tubeOpens _).2 ?_
  exact (toricDeck_holomorphic g.toAdd).comp (contMDiff_subtype_val (U := tubeOpens))

/-- The cap is a complex manifold and the quotient map `Y_{<1} → N₀` is a holomorphic local
diffeomorphism. -/
theorem toricCap_isManifold :
    IsManifold 𝓘(ℂ, ModelSpace) 1 Cap ∧
      IsLocalDiffeomorph 𝓘(ℂ, ModelSpace) 𝓘(ℂ, ModelSpace) 1 capMk := by
  have := toricTube_isManifold
  exact ComplexManifold.quotient_isManifold isQuotientCoveringMap_capMk
    toricTube_action_holomorphic

/-- The complex structure of the cap read on the model `E₃`. -/
@[instance_reducible]
def capAtlas : ChartedSpace E₃ Cap :=
  ComplexManifold.modelChange (M := Cap) (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-- The cap is a complex manifold modelled on `E₃`. -/
theorem cap_isManifold :
    letI := capAtlas
    IsManifold 𝓘(ℂ, E₃) 1 Cap := by
  have := toricCap_isManifold.1
  exact ComplexManifold.modelChange_isManifold (M := Cap) (EuclideanSpace.equiv (Fin 3) ℂ).symm
end N20

end Center.Native.Complex

end
