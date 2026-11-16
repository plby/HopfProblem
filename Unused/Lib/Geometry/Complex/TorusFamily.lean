/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.TorusFamily

/-!
# Unused declarations of `Lib.Geometry.Complex.TorusFamily`

Moved here verbatim from `Lib/Geometry/Complex/TorusFamily.lean`: the image of a discrete subgroup
under a real-linear isomorphism is discrete (`map_discreteTopology`), and the induced
homeomorphism of quotients with its additivity (`quotientHomeomorph`, `quotientHomeomorph_add`,
`quotientHomeomorph_neg`). The fibre torus was first the transport of `F ⧸ L_b Λ` along this
homeomorphism; it is now the quotient of the fibre `V` by the translations of `Λ`. The old
definition of `fibreTorusAtlas` and the old proofs of `torus_fibres` and `fibre_uniformization`
through the transport are kept verbatim below as text.

The doubled period family was built from the doubled injective frames (`pair_localFrame`); it is
now built from the doubled quotient matrices. `pair_localFrame` and the old definition of
`HolomorphicPeriodFamily.pair` are kept verbatim below as text, since they use the old
injective-frame field of the period families.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {B : Type uB} [TopologicalSpace B]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The image of a discrete subgroup under a real-linear isomorphism is discrete. -/
theorem map_discreteTopology (χ : V ≃L[ℝ] F) (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    DiscreteTopology (Λ.map ((χ.toLinearEquiv.restrictScalars ℤ).toLinearMap)) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun k : Λ.map ((χ.toLinearEquiv.restrictScalars ℤ).toLinearMap) =>
      (⟨χ.symm k, ?_⟩ : Λ)) ?_ ?_
  · obtain ⟨l, hl, hk⟩ := k.2
    rw [← hk]
    simpa using hl
  · exact (χ.symm.continuous.comp continuous_subtype_val).subtype_mk _
  · intro k k' h
    exact Subtype.ext (χ.symm.injective (congrArg Subtype.val h))

/-- The homeomorphism `V ⧸ Λ ≅ F ⧸ χ Λ` induced by a real-linear isomorphism `χ`. -/
def quotientHomeomorph (χ : V ≃L[ℝ] F) (Λ : Submodule ℤ V) :
    (V ⧸ Λ) ≃ₜ (F ⧸ Λ.map ((χ.toLinearEquiv.restrictScalars ℤ).toLinearMap)) where
  toEquiv := (Submodule.Quotient.equiv Λ _ (χ.toLinearEquiv.restrictScalars ℤ) rfl).toEquiv
  continuous_toFun := by
    refine (Submodule.isQuotientMap_mkQ Λ).continuous_iff.2 ?_
    exact (Submodule.continuous_mkQ _).comp χ.continuous
  continuous_invFun := by
    refine (Submodule.isQuotientMap_mkQ _).continuous_iff.2 ?_
    exact (Submodule.continuous_mkQ Λ).comp χ.symm.continuous

theorem quotientHomeomorph_add (χ : V ≃L[ℝ] F) (Λ : Submodule ℤ V) (x y : V ⧸ Λ) :
    quotientHomeomorph χ Λ (x + y) = quotientHomeomorph χ Λ x + quotientHomeomorph χ Λ y :=
  map_add (Submodule.Quotient.equiv Λ _ (χ.toLinearEquiv.restrictScalars ℤ) rfl) x y

theorem quotientHomeomorph_neg (χ : V ≃L[ℝ] F) (Λ : Submodule ℤ V) (x : V ⧸ Λ) :
    quotientHomeomorph χ Λ (-x) = -quotientHomeomorph χ Λ x :=
  map_neg (Submodule.Quotient.equiv Λ _ (χ.toLinearEquiv.restrictScalars ℤ) rfl) x

end

end ComplexGeometry

end

/-
`ComplexGeometry.pair_localFrame` (section with variables `B E V W F`, `{a} {R} (P : HolomorphicPeriodFamily F a R)`):

theorem pair_localFrame (b : B) : ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ M : B → (F × F →L[ℂ] W × W),
      HolOn a.charts (inferInstance : ChartedSpace (F × F →L[ℂ] W × W) (F × F →L[ℂ] W × W)) M U ∧
      ∀ z ∈ U, Function.Injective (M z) ∧
        (M z).toLinearMap.range = (P.plane z).prod (P.plane z) := by
  obtain ⟨U, hbU, M, hM, hMU⟩ := P.localFrame b
  refine ⟨U, hbU, fun z => (M z).prodMap (M z), holOn_prodMap hM, fun z hz => ?_⟩
  refine ⟨(hMU z hz).1.prodMap (hMU z hz).1, ?_⟩
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.range_prodMap, (hMU z hz).2]
-/

/-
The old `ComplexGeometry.HolomorphicPeriodFamily.pair` (same section):

/-- The doubled period family `b ↦ P_b × P_b` in `W × W`. -/
def HolomorphicPeriodFamily.pair : HolomorphicPeriodFamily (F × F) a R.pair where
  plane b := (P.plane b).prod (P.plane b)
  transverse b := by
    rw [conjugate_pair]
    refine isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [Submodule.prod_inf_prod, (P.transverse b).inf_eq_bot, Submodule.prod_bot]
    · rw [Submodule.prod_sup_prod, (P.transverse b).sup_eq_top, Submodule.prod_top]
  rank b := by
    obtain ⟨U, hbU, M, -, hMU⟩ := pair_localFrame P b
    rw [← (hMU b hbU).2, LinearMap.finrank_range_of_inj (hMU b hbU).1]
  localFrame := pair_localFrame P
-/

/-
The old `ComplexGeometry.fibreTorusAtlas` (torus-family section, then with `[IsZLattice ℝ Λ]`):

/-- The complex structure on the fibre `V ⧸ Λ` over `b`, transported from `F ⧸ L_b Λ` along the
real isomorphism `L_b : V ≅ F` of the preferred quotient frame. -/
def fibreTorusAtlas (P : HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : B) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas F (V ⧸ Λ) :=
  haveI := map_discreteTopology (frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)) Λ
  { charts := ManifoldAtlasTransport.chartedSpace (H := F)
      (quotientHomeomorph (frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)) Λ).symm
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, F) 1 _ }
-/

/-
The old statement and proof of `ComplexGeometry.torus_fibres`:

/-- The fibres of the torus family are compact connected complex Lie groups, holomorphically
embedded. -/
theorem torus_fibres (b : B) : CompactSpace (V ⧸ Λ) ∧ ConnectedSpace (V ⧸ Λ) ∧
    (letI := (fibreTorusAtlas P Λ b).charts; LieAddGroup 𝓘(ℂ, F) 1 (V ⧸ Λ)) ∧
    Hol (fibreTorusAtlas P Λ b).charts (torusAtlas P Λ).charts (fun x => (b,x)) := by
  let χ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let K := Λ.map ((χ.toLinearEquiv.restrictScalars ℤ).toLinearMap)
  haveI : DiscreteTopology K := map_discreteTopology χ Λ
  let h : (F ⧸ K) ≃ₜ (V ⧸ Λ) := (quotientHomeomorph χ Λ).symm
  have hcharts : (fibreTorusAtlas P Λ b).charts =
      ManifoldAtlasTransport.chartedSpace (H := F) h := rfl
  let _f := (fibreTorusAtlas P Λ b).charts
  have _jf := (fibreTorusAtlas P Λ b).manifold
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := F) (M := F ⧸ K) h
  have hDs : ∀ x, D.symm x = quotientHomeomorph χ Λ x := fun x => by
    rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    rfl
  have hDa : ∀ x, D x = h x := fun x => by
    rw [← Diffeomorph.coe_toHomeomorph, hD]
  refine ⟨lattice_compactSpace Λ,
    (Submodule.mkQ_surjective Λ).connectedSpace (Submodule.continuous_mkQ Λ), ?_, ?_⟩
  · refine { _jf with contMDiff_add := ?_, contMDiff_neg := ?_ }
    · have hadd : (fun p : (V ⧸ Λ) × (V ⧸ Λ) => p.1 + p.2) =
          D ∘ (fun p : (F ⧸ K) × (F ⧸ K) => p.1 + p.2) ∘ Prod.map D.symm D.symm := by
        funext p
        show p.1 + p.2 = D (D.symm p.1 + D.symm p.2)
        rw [hDs, hDs, ← quotientHomeomorph_add, hDa]
        exact ((quotientHomeomorph χ Λ).symm_apply_apply _).symm
      rw [hadd]
      exact D.contMDiff.comp (contMDiff_add (𝓘(ℂ, F)) 1 |>.comp
        (D.symm.contMDiff.prodMap D.symm.contMDiff))
    · have hneg : (fun x : V ⧸ Λ => -x) = D ∘ (fun x : F ⧸ K => -x) ∘ D.symm := by
        funext x
        show -x = D (-D.symm x)
        rw [hDs, ← quotientHomeomorph_neg, hDa]
        exact ((quotientHomeomorph χ Λ).symm_apply_apply _).symm
      rw [hneg]
      exact D.contMDiff.comp ((contMDiff_neg (𝓘(ℂ, F)) 1).comp D.symm.contMDiff)
  · have hcov := torus_cover_holomorphic P Λ
    have hι := (vector_sections_fibres P).2 b
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    let _fa := (fibreAtlas P b).charts
    have _jfa := (fibreAtlas P b).manifold
    have hχ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (chartAt F (0 : V)).symm := by
      have h₀ := contMDiffOn_symm_of_mem_maximalAtlas
        (StructureGroupoid.chart_mem_maximalAtlas (G := contDiffGroupoid 1 𝓘(ℂ, F)) (0 : V))
      exact contMDiffOn_univ.1 h₀
    have hlift : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun x : V => (b, x)) ∘ (chartAt F (0 : V)).symm) :=
      hcov.comp (hι.comp hχ)
    have hD' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × F) 1 ((fun x : V ⧸ Λ => (b, x)) ∘ D) := by
      refine DiscreteQuotient.contMDiff_of_comp_mkQ K 𝓘(ℂ, E × F) 1 ?_
      convert hlift using 1
      funext w
      simp only [Function.comp_apply, hDa]
      rfl
    have hfin := hD'.comp D.symm.contMDiff
    show ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × F) 1 (fun x : V ⧸ Λ => (b, x))
    convert hfin using 1
    funext x
    simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]
-/

/-
The old statement and proof of `ComplexGeometry.fibre_uniformization`:

/-- Every quotient frame identifies the fibre torus biholomorphically with `F ⧸ L_b Λ`. -/
theorem fibre_uniformization (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) :
    letI := frameLattice_discrete P Λ Q b hb
    ∃ e : (V ⧸ Λ) ≃ₜ (F ⧸ frameLattice P Λ Q b hb),
      Bihol (fibreTorusAtlas P Λ b).charts (DiscreteQuotient.chartedSpace (frameLattice P Λ Q b hb)) e ∧
      ∀ x, e (Λ.mkQ x) = (frameLattice P Λ Q b hb).mkQ (Q.matrix b (R.embed x)) := by
  letI := frameLattice_discrete P Λ Q b hb
  let χ₀ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let χ := frameRealEquiv P Q b hb
  let K₀ := Λ.map ((χ₀.toLinearEquiv.restrictScalars ℤ).toLinearMap)
  let K := frameLattice P Λ Q b hb
  haveI : DiscreteTopology K₀ := map_discreteTopology χ₀ Λ
  let h₀ : (F ⧸ K₀) ≃ₜ (V ⧸ Λ) := (quotientHomeomorph χ₀ Λ).symm
  let e : (V ⧸ Λ) ≃ₜ (F ⧸ K) := quotientHomeomorph χ Λ
  let _f := (fibreTorusAtlas P Λ b).charts
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := F) (M := F ⧸ K₀) h₀
  have hDa : ∀ x, D x = h₀ x := fun x => by rw [← Diffeomorph.coe_toHomeomorph, hD]
  have hDs : ∀ x, D.symm x = quotientHomeomorph χ₀ Λ x := fun x => by
    rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    rfl
  let C := frameChange P (frameAt P b) Q b ⟨mem_frameAt_domain P b, hb⟩
  have hC : ∀ w, χ (χ₀.symm w) = C w := by
    intro w
    have h₁ := χ₀.apply_symm_apply w
    have h₂ : χ₀ (χ₀.symm w) = (frameAt P b).matrix b (R.embed (χ₀.symm w)) :=
      frameRealEquiv_apply P (frameAt P b) b (mem_frameAt_domain P b) _
    have h₃ : χ (χ₀.symm w) = Q.matrix b (R.embed (χ₀.symm w)) :=
      frameRealEquiv_apply P Q b hb _
    rw [h₃, ← frameChange_apply P (frameAt P b) Q b ⟨mem_frameAt_domain P b, hb⟩, ← h₂, h₁]
  have hCs : ∀ w, χ₀ (χ.symm w) = C.symm w := by
    intro w
    rw [ContinuousLinearEquiv.eq_symm_apply, ← hC, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨e, ⟨?_, ?_⟩, fun x => ?_⟩
  · have h₁ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (e ∘ D) := by
      refine DiscreteQuotient.contMDiff_of_comp_mkQ K₀ 𝓘(ℂ, F) 1 ?_
      have h₂ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (K.mkQ ∘ C) :=
        (DiscreteQuotient.contMDiff_mkQ K 1).comp C.contDiff.contMDiff
      convert h₂ using 1
      funext w
      simp only [Function.comp_apply, hDa]
      show K.mkQ (χ (χ₀.symm w)) = K.mkQ (C w)
      rw [hC]
    have h₃ := h₁.comp D.symm.contMDiff
    have hfun : (e : V ⧸ Λ → F ⧸ K) = (e ∘ D) ∘ D.symm := by
      funext x
      simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]
    show ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e
    rw [hfun]
    exact h₃
  · have h₁ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (D.symm ∘ e.symm) := by
      refine DiscreteQuotient.contMDiff_of_comp_mkQ K 𝓘(ℂ, F) 1 ?_
      have h₂ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (K₀.mkQ ∘ C.symm) :=
        (DiscreteQuotient.contMDiff_mkQ K₀ 1).comp C.symm.contDiff.contMDiff
      convert h₂ using 1
      funext w
      simp only [Function.comp_apply, hDs]
      show K₀.mkQ (χ₀ (χ.symm w)) = K₀.mkQ (C.symm w)
      rw [hCs]
    have h₃ := D.contMDiff.comp h₁
    have hfun : (e.symm : F ⧸ K → V ⧸ Λ) = D ∘ (D.symm ∘ e.symm) := by
      funext x
      simp only [Function.comp_apply, Diffeomorph.apply_symm_apply]
    show ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e.symm
    rw [hfun]
    exact h₃
  · show K.mkQ (χ x) = _
    rw [frameRealEquiv_apply]
-/

#print axioms ComplexGeometry.map_discreteTopology
#print axioms ComplexGeometry.quotientHomeomorph
#print axioms ComplexGeometry.quotientHomeomorph_add
#print axioms ComplexGeometry.quotientHomeomorph_neg
