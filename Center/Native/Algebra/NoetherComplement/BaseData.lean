/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MappingTorusTranslations
import Lib.Topology.Equivariant.AffineSections

/-!
# The base data of the Noether complement

The action of `Γ = ℤ/3 * ℤ/4` on the upper half-plane is faithful and properly discontinuous.
Hence every point has a finite stabilizer and an open slice: a stabilizer-invariant neighbourhood
disjoint from its translates by the other elements, and the orbit space is Hausdorff and
paracompact (`base_geometry`). The finite cap data are `A₁³ = 1`, `A₂⁴ = 1`, `A₁ v₁ = v₁`,
`A₂ v₂ = v₂` (`finite_input`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- A properly discontinuous action by homeomorphisms of a locally compact Hausdorff space has
precise slices. -/
private theorem preciseSlices_of_properlyDiscontinuous {G U : Type*} [Group G] [TopologicalSpace U]
    [T2Space U] [LocallyCompactSpace U] [MulAction G U] [ContinuousConstSMul G U]
    [ProperlyDiscontinuousSMul G U] : EquivariantAffine.PreciseSlices G U := by
  intro x
  obtain ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
  have hF : {g : G | ((fun y => g • y) '' K ∩ K).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hKc hKc
  have hstabF : (MulAction.stabilizer G x : Set G) ⊆
      {g : G | ((fun y => g • y) '' K ∩ K).Nonempty} := fun g hg =>
    ⟨x, ⟨x, mem_of_mem_nhds hKx, hg⟩, mem_of_mem_nhds hKx⟩
  have hfin : Finite (MulAction.stabilizer G x) := (hF.subset hstabF).to_subtype
  -- separating neighbourhoods for the elements moving `x`
  have hsep : ∀ g : G, ∃ W : Set U, IsOpen W ∧ x ∈ W ∧
      (g • x ≠ x → Disjoint ((fun y => g • y) '' W) W) := by
    intro g
    by_cases hg : g • x = x
    · exact ⟨univ, isOpen_univ, mem_univ x, fun h => absurd hg h⟩
    · obtain ⟨u, v, hu, hv, hgu, hxv, huv⟩ := t2_separation hg
      refine ⟨v ∩ (fun y => g • y) ⁻¹' u, hv.inter (hu.preimage (continuous_const_smul g)),
        ⟨hxv, hgu⟩, fun _ => ?_⟩
      refine huv.mono ?_ inter_subset_left
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
  choose W hWo hWx hWd using hsep
  let W₀ : Set U := interior K ∩ ⋂ g ∈ {g : G | ((fun y => g • y) '' K ∩ K).Nonempty}, W g
  have hW₀o : IsOpen W₀ := isOpen_interior.inter (hF.isOpen_biInter fun g _ => hWo g)
  have hW₀x : x ∈ W₀ := ⟨mem_interior_iff_mem_nhds.mpr hKx, mem_iInter₂.mpr fun g _ => hWx g⟩
  let V : Set U := ⋂ h : MulAction.stabilizer G x, (fun y => (h : G) • y) ⁻¹' W₀
  have hVW : V ⊆ W₀ := fun y hy => by
    simpa using mem_iInter.mp hy 1
  refine ⟨hfin, V, isOpen_iInter_of_finite fun h => hW₀o.preimage (continuous_const_smul _),
    mem_iInter.mpr fun h => by
      change (h : G) • x ∈ W₀
      rw [h.2]
      exact hW₀x, fun h => ?_, fun g hg => ?_⟩
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine mem_iInter.mpr fun h' => ?_
      change (h' : G) • (h : G) • y ∈ W₀
      rw [smul_smul]
      exact mem_iInter.mp hy (h' * h)
    · intro hz
      refine ⟨(h : G)⁻¹ • z, mem_iInter.mpr fun h' => ?_, smul_inv_smul _ _⟩
      change (h' : G) • (h : G)⁻¹ • z ∈ W₀
      rw [smul_smul]
      exact mem_iInter.mp hz (h' * h⁻¹)
  · have hgx : g • x ≠ x := hg
    by_cases hgF : g ∈ {g : G | ((fun y => g • y) '' K ∩ K).Nonempty}
    · refine (hWd g hgx).mono (image_mono fun y hy => ?_) fun y hy => ?_
      · exact mem_iInter₂.mp (hVW hy).2 g hgF
      · exact mem_iInter₂.mp (hVW hy).2 g hgF
    · rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      refine hgF ((Set.nonempty_iff_ne_empty.mpr hne).mono (inter_subset_inter
        (image_mono fun y hy => interior_subset (hVW hy).1) fun y hy => interior_subset (hVW hy).1))

/-- The base action is faithful, has precise slices, and has a Hausdorff paracompact orbit
space. -/
theorem base_geometry : Function.Injective baseAction ∧
    EquivariantAffine.PreciseSlices Γ UpperHalfPlane ∧
    T2Space (MulAction.orbitRel.Quotient Γ UpperHalfPlane) ∧
    ParacompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) := by
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := UpperHalfPlane)
  have : LocallyCompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    hq.locallyCompactSpace
  have : SecondCountableTopology (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    hq.isQuotientMap.secondCountableTopology hq.isOpenMap
  exact ⟨baseAction_injective, preciseSlices_of_properlyDiscontinuous, inferInstance,
    paracompact_of_locallyCompact_sigmaCompact⟩

/-- The orders and invariant vectors of the two finite caps. -/
theorem finite_input : (0 < (3 : ℕ)) ∧ (0 < (4 : ℕ)) ∧
    A₁ ^ 3 = 1 ∧ A₂ ^ 4 = 1 ∧ A₁.mulVec v₁ = v₁ ∧ A₂.mulVec v₂ = v₂ :=
  ⟨by norm_num, by norm_num, A₁_pow_three, A₂_pow_four, A₁_mulVec_v₁, A₂_mulVec_v₂⟩

end
end Center.Native.Algebra.NoetherComplement
