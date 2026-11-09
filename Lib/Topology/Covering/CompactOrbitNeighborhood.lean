/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.StabilizerNeighborhood

/-!
# Separating a compact set from its translates

For a properly discontinuous action by homeomorphisms on a locally compact Hausdorff space, a
compact set disjoint from each of its nonidentity translates has an open neighbourhood with the
same property (`exists_compactOrbitNeighborhood`): only finitely many translates of a compact
neighbourhood meet it, and these are separated simultaneously. The orbit map saturates a set to
the union of its translates (`orbitMap_saturation`) and is open (`orbitMap_isOpen`).
-/

open Set Topology

universe u v

theorem exists_compactOrbitNeighborhood
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (K : Set X) (hK : IsCompact K)
    (hd : ∀ g : G, g ≠ 1 → Disjoint K ((g • ·) '' K)) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ ∀ g : G, g ≠ 1 → Disjoint W ((g • ·) '' W) := by
  classical
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hL hL
  set F := {γ : G | ((γ • ·) '' L ∩ L).Nonempty}
  have hsep : ∀ g : G, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ (g ≠ 1 → K ⊆ U ∧ (g • ·) '' K ⊆ V ∧
      Disjoint U V) := fun g => by
    by_cases hg : g = 1
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, fun h => absurd hg h⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact hK (hK.image (continuous_const_smul g)) (hd g hg)
      exact ⟨U, V, hU, hV, fun _ => ⟨hKU, hKV, hUV⟩⟩
  choose U V hU hV hUV using hsep
  let T := hfin.toFinset.filter (· ≠ 1)
  let W : Set X := interior L ∩ ⋂ g ∈ T, (U g ∩ (g • ·) ⁻¹' V g)
  have hWL : W ⊆ L := fun x hx => interior_subset hx.1
  refine ⟨W, ?_, ?_, ?_⟩
  · exact isOpen_interior.inter (isOpen_biInter_finset fun g _ => (hU g).inter
      ((hV g).preimage (continuous_const_smul g)))
  · intro x hx
    refine ⟨hKL hx, mem_iInter₂.2 fun g hg => ?_⟩
    have h1 : g ≠ 1 := (Finset.mem_filter.1 hg).2
    exact ⟨(hUV g h1).1 hx, (hUV g h1).2.1 ⟨x, hx, rfl⟩⟩
  · intro g hg
    rw [Set.disjoint_left]
    rintro x hxW ⟨y, hyW, rfl⟩
    by_cases hF : g ∈ F
    · have hgT : g ∈ T := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hF, hg⟩
      have hy := mem_iInter₂.1 hyW.2 g hgT
      have hx := mem_iInter₂.1 hxW.2 g hgT
      exact Set.disjoint_left.1 (hUV g hg).2.2 hx.1 hy.2
    · exact hF ⟨g • y, ⟨y, hWL hyW, rfl⟩, hWL hxW⟩

theorem orbitMap_saturation
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
    [MulAction G X] (U : Set X) :
    (Quotient.mk (MulAction.orbitRel G X)) ⁻¹'
      ((Quotient.mk (MulAction.orbitRel G X)) '' U) = ⋃ g : G, (g • ·) '' U := by
  ext x
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨u, hu, hux⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact hux)
    exact ⟨g⁻¹, u, hu, by rw [← hg, inv_smul_smul]⟩
  · rintro ⟨g, u, hu, rfl⟩
    exact ⟨u, hu, Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g⁻¹, by simp⟩)⟩

theorem orbitMap_isOpen
    {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) :=
  isOpenMap_quotient_mk'_mul
