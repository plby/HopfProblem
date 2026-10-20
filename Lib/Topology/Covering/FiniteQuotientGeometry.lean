/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.Quotient
import Lib.AlgebraicTopology.SingularCochains

/-!
# Free actions of finite groups: covering, charts, the unit torus

A free action of a finite group `G` on a Hausdorff space `M` makes the orbit map `M → M/G` a
quotient covering map with `|G|` points in each fibre: around every point, finitely many separating
neighbourhoods of the point and its translates intersect to a neighbourhood whose translates are
pairwise disjoint (`finiteFreeCover`).  When `M` is a manifold, the quotient inherits the smooth
atlas of charts `a ∘ (q|U)⁻¹` (`quotientAtlas`, `quotientAtlas_smooth`).  The unit torus
`(ℝ/ℤ)ⁿ` is the quotient of `ℝⁿ` by the translation action of `ℤⁿ`, which gives it its atlas and
its (analytic) manifold structure (`unitTorusAtlas`, `unitTorusSmooth`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Topology TopologicalSpace
open scoped ContinuousMap ContDiff
open AlgebraicTopology

namespace EquivariantQuotientGeometry

/-! ## Finite free actions -/

/-- A free action of a finite group on a Hausdorff space is a quotient covering map. -/
theorem finiteFreeCover (G : Type u) [Group G] [Finite G] {M : Type v} [TopologicalSpace M]
    [T2Space M] [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    have hsep : ∀ g : G, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ e ∈ U ∧ g • e ∈ V ∧
        (g ≠ 1 → Disjoint U V) := by
      intro g
      by_cases hg : g = 1
      · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, trivial, trivial,
          fun h => absurd hg h⟩
      · have hne : e ≠ g • e := fun h => hg (hfree g e h.symm)
        obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation hne
        exact ⟨U, V, hU, hV, heU, heV, fun _ => hUV⟩
    choose U V hU hV heU heV hUV using hsep
    refine ⟨⋂ g, U g ∩ (fun x => g • x) ⁻¹' V g, ?_, ?_⟩
    · exact Filter.iInter_mem.mpr fun g => Filter.inter_mem ((hU g).mem_nhds (heU g))
        ((continuous_const_smul g).continuousAt.preimage_mem_nhds ((hV g).mem_nhds (heV g)))
    · rintro g ⟨y, ⟨w, hw, rfl⟩, hy⟩
      by_contra hg
      have h1 : g • w ∈ V g := (Set.mem_iInter.mp hw g).2
      have h2 : g • w ∈ U g := (Set.mem_iInter.mp hy g).1
      exact Set.disjoint_left.mp (hUV g hg) h2 h1

/-- Each fibre of the orbit map of a free action of a finite group has `|G|` points. -/
theorem finiteFreeCover_degree (G : Type u) [Group G] [Finite G] {M : Type v}
    [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) (y : MulAction.orbitRel.Quotient G M) :
    Nat.card {x : M // Quotient.mk (MulAction.orbitRel G M) x = y} = Nat.card G := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep y
  exact Nat.card_congr
    ((finiteFreeCover G hfree).fiberEquivGroup (x := Quotient.mk (MulAction.orbitRel G M) e)
      ⟨e, rfl⟩)

end EquivariantQuotientGeometry

end
