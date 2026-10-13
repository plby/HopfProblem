/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Center.Native.Smooth.QuotientManifold
import Center.Native.Smooth.OpenCenter
import Center.Native.ToricCap.Freeness

/-!
# The smooth structure of the toric threefold `Y`, its tube and the cap `N₀ = Y_{<1}/Λ̄`

The charts `chart σ : ℂ³ → Y` of `Center/Native/ToricCap/Threefold.lean` are open embeddings
whose transitions are the monomial maps `transition σ σ'` on the open domains `Dom σ σ'`
(`chartInv_eq_iff`); the monomials are holomorphic where their negative exponents allow, so
`Y` is a real-smooth manifold modelled on `ModelSpace = ℂ³` (`Threefold.instIsManifold`).  The
tube `Y_{<1}` is an open subset, the deck translations `deckAct μ` are the identity in charts
(`deckAct_chart`), hence smooth, and the cap is the quotient manifold
(`Center/Native/Smooth/QuotientManifold.lean`, with `Lib`'s `CoveringQuotient.chartedSpace`).

Towards placeholder P4 (`Center/Native/Smooth/ClosedCenter.lean`).
-/

open Set Function Manifold Topology Complex

open scoped ContDiff

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## Monomials are smooth -/

/-- `x ↦ x ^ m` is smooth at nonzero points, and everywhere for `m ≥ 0`. -/
theorem contDiffAt_zpow_complex (m : ℤ) {x : ℂ} (h : x ≠ 0 ∨ 0 ≤ m) (n : ℕ∞ω) :
    ContDiffAt ℂ n (fun x : ℂ => x ^ m) x := by
  rcases m with k | k
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact (contDiff_id.pow k).contDiffAt
  · have hx : x ≠ 0 := h.resolve_right (by omega)
    simp only [zpow_negSucc]
    exact (contDiff_id.pow (k + 1)).contDiffAt.inv (pow_ne_zero _ hx)

/-- The transition maps are holomorphic on their domains. -/
theorem contDiffOn_transition (σ' σ : Tri) : ContDiffOn ℂ ∞ (transition σ' σ) (Dom σ' σ) := by
  refine contDiffOn_pi.mpr fun i => ?_
  intro x' hx'
  refine ContDiffAt.contDiffWithinAt ?_
  simp only [transition_apply]
  refine contDiffAt_prod fun j _ => ?_
  have hzp : x' j ≠ 0 ∨ 0 ≤ pair (dual σ i) (ray σ' j) := by
    by_cases hj : x' j = 0
    · right
      obtain ⟨k, hk⟩ := hx' j hj
      rw [← hk, pair_dual_ray]
      split_ifs <;> decide
    · exact Or.inl hj
  exact (contDiffAt_zpow_complex _ hzp ∞).comp x' (contDiff_apply ℂ ℂ j).contDiffAt

/-! ## The charted structure of `Y` -/

/-- The chart of `σ` as an open partial homeomorphism `ℂ³ → Y`. -/
def chartHomeo (σ : Tri) : OpenPartialHomeomorph (Fin 3 → ℂ) Threefold :=
  (chart_isOpenEmbedding σ).toOpenPartialHomeomorph (chart σ)

/-- The coordinate chart of `Y` on the image of the chart of `σ`. -/
def coordChart (σ : Tri) : OpenPartialHomeomorph Threefold ModelSpace := (chartHomeo σ).symm

@[simp] theorem chartHomeo_apply (σ : Tri) (x : Fin 3 → ℂ) : chartHomeo σ x = chart σ x := rfl

@[simp] theorem coordChart_symm_apply (σ : Tri) (x : Fin 3 → ℂ) :
    (coordChart σ).symm x = chart σ x := rfl

@[simp] theorem coordChart_chart (σ : Tri) (x : Fin 3 → ℂ) : coordChart σ (chart σ x) = x :=
  (chart_isOpenEmbedding σ).toOpenPartialHomeomorph_left_inv

@[simp] theorem coordChart_source (σ : Tri) : (coordChart σ).source = range (chart σ) :=
  (chart_isOpenEmbedding σ).toOpenPartialHomeomorph_target

@[simp] theorem coordChart_target (σ : Tri) : (coordChart σ).target = univ :=
  (chart_isOpenEmbedding σ).toOpenPartialHomeomorph_source

/-- A cone whose chart contains the point. -/
def coneOf (y : Threefold) : Tri := (toric_surjective y).choose.1

theorem chart_coneOf (y : Threefold) :
    chart (coneOf y) (toric_surjective y).choose.2 = y := (toric_surjective y).choose_spec

instance Threefold.instChartedSpace : ChartedSpace ModelSpace Threefold where
  atlas := range coordChart
  chartAt y := coordChart (coneOf y)
  mem_chart_source y := by
    rw [coordChart_source]
    exact ⟨_, chart_coneOf y⟩
  chart_mem_atlas y := mem_range_self _

theorem chartAt_threefold (y : Threefold) : chartAt ModelSpace y = coordChart (coneOf y) := rfl

/-- A point of the chart of `σ` lies in the chart of `σ'` iff its coordinates are in the
transition domain. -/
theorem chart_mem_range_chart_iff (σ σ' : Tri) (x : Fin 3 → ℂ) :
    chart σ x ∈ range (chart σ') ↔ x ∈ Dom σ σ' := by
  constructor
  · rintro ⟨x', hx'⟩
    exact ((chart_eq_chart_iff σ' σ x' x).mp hx').1
  · intro hx
    exact ⟨transition σ σ' x, (chart_eq_chart_iff σ' σ _ x).mpr ⟨hx, rfl⟩⟩

theorem coordChart_chart_of_mem (σ σ' : Tri) {x : Fin 3 → ℂ} (hx : x ∈ Dom σ σ') :
    coordChart σ' (chart σ x) = transition σ σ' x := by
  have h : chart σ x = chart σ' (transition σ σ' x) :=
    ((chart_eq_chart_iff σ' σ _ x).mpr ⟨hx, rfl⟩).symm
  rw [h, coordChart_chart]

theorem transition_source (σ σ' : Tri) :
    ((coordChart σ).symm ≫ₕ coordChart σ').source = Dom σ σ' := by
  ext x
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    coordChart_target, mem_inter_iff, mem_univ, true_and, mem_preimage, coordChart_symm_apply,
    coordChart_source]
  exact chart_mem_range_chart_iff σ σ' x

/-- `Y` is a smooth manifold: the transitions are the monomial maps. -/
instance Threefold.instIsManifold : IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ Threefold := by
  apply isManifold_of_contDiffOn (modelWithCornersSelf ℝ ModelSpace) ∞ Threefold
  rintro c c' ⟨σ, rfl⟩ ⟨σ', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq,
    preimage_id_eq, id_eq, range_id, inter_univ]
  rw [transition_source]
  refine ((contDiffOn_transition σ σ').restrict_scalars ℝ).congr fun x hx => ?_
  simp only [OpenPartialHomeomorph.trans_apply, coordChart_symm_apply]
  exact coordChart_chart_of_mem σ σ' hx

theorem coordChart_mem_maximalAtlas (σ : Tri) :
    coordChart σ ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ ModelSpace) ∞ Threefold :=
  IsManifold.subset_maximalAtlas (mem_range_self σ)

/-- The chart maps `ℂ³ → Y` are smooth. -/
theorem contMDiff_chart (σ : Tri) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (chart σ) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (coordChart_mem_maximalAtlas σ)
  rw [coordChart_target, contMDiffOn_univ] at h
  exact h

/-- The coordinate charts are smooth on their sources. -/
theorem contMDiffOn_coordChart (σ : Tri) :
    ContMDiffOn (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (coordChart σ) (range (chart σ)) := by
  have h := contMDiffOn_of_mem_maximalAtlas (coordChart_mem_maximalAtlas σ)
  rwa [coordChart_source] at h

/-- A map out of `Y` is smooth when it is smooth in every chart. -/
theorem contMDiff_of_chart {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners ℝ F H)
    {g : Threefold → N}
    (hg : ∀ σ, ContMDiff (modelWithCornersSelf ℝ ModelSpace) I ∞ (g ∘ chart σ)) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) I ∞ g := by
  intro y
  induction y using Threefold.ind with
  | h σ x =>
    have h1 : ContMDiffAt (modelWithCornersSelf ℝ ModelSpace) I ∞ ((g ∘ chart σ) ∘ coordChart σ)
        (chart σ x) :=
      (hg σ).contMDiffAt.comp (chart σ x) ((contMDiffOn_coordChart σ).contMDiffAt
        ((chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)]
      with y hy
    obtain ⟨x', rfl⟩ := hy
    simp

/-- The deck translations are smooth on `Y` (the identity in charts). -/
theorem contMDiff_deckAct (μ : ℤ × ℤ) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (deckAct μ) := by
  refine contMDiff_of_chart (modelWithCornersSelf ℝ ModelSpace) fun σ => ?_
  refine (contMDiff_chart (shift μ σ)).congr fun x => ?_
  simp [deckAct_chart]

/-! ## The tube and the cap -/

/-- The tube as an open subset. -/
def tubeOpens : TopologicalSpace.Opens Threefold := ⟨tubeSet, isOpen_tubeSet⟩

instance Tube.instChartedSpace : ChartedSpace ModelSpace Tube :=
  inferInstanceAs (ChartedSpace ModelSpace tubeOpens)

instance Tube.instIsManifold : IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ Tube :=
  inferInstanceAs (IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ tubeOpens)

theorem contMDiff_tube_val :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (Subtype.val : Tube → Threefold) :=
  contMDiff_subtype_val (U := tubeOpens)

/-- A map into the tube is smooth iff its composite with the inclusion is. -/
theorem contMDiff_into_tube_iff {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners ℝ F H)
    {g : N → Tube} :
    ContMDiff I (modelWithCornersSelf ℝ ModelSpace) ∞ g ↔
      ContMDiff I (modelWithCornersSelf ℝ ModelSpace) ∞ (Subtype.val ∘ g) := by
  constructor
  · intro hg
    exact contMDiff_tube_val.comp hg
  · intro hg y
    have := (ContMDiffWithinAt.subtypeVal_comp_iff (I := I) (I' := modelWithCornersSelf ℝ ModelSpace)
      tubeOpens g univ y).mp (contMDiffWithinAt_univ.mpr (hg y))
    exact contMDiffWithinAt_univ.mp this

/-- The deck action on the tube is smooth. -/
theorem contMDiff_tube_smul (g : Deck) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (fun y : Tube => g • y) := by
  rw [contMDiff_into_tube_iff]
  exact (contMDiff_deckAct g.toAdd).comp contMDiff_tube_val

/-- The charted structure of the cap: the covering quotient of the tube. -/
instance Cap.instChartedSpace : ChartedSpace ModelSpace Cap :=
  CoveringQuotient.chartedSpace (E := ModelSpace) isQuotientCoveringMap_capMk

instance Cap.instIsManifold : IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ Cap :=
  QuotientManifold.isManifold isQuotientCoveringMap_capMk ∞ contMDiff_tube_smul

theorem contMDiff_capMk :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞ capMk :=
  QuotientManifold.contMDiff_project isQuotientCoveringMap_capMk ∞ contMDiff_tube_smul

end Center.Native.ToricCap

end
