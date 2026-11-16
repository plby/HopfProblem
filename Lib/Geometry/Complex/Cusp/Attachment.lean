/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Lib.Geometry.Complex.Gluing
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

/-!
# Holomorphic attachment over a curve

Let `X` and `N` be complex manifolds over a Riemann surface `S`, let `p ∈ S` lie in a
coordinate disc `e`, suppose the projection of `X` misses `p` and that of `N` lies in the disc.
A biholomorphism over `S` between the part of `X` over the disc and the part of `N` off the
central fibre glues `X` and `N` to a Hausdorff, second-countable complex manifold with a
holomorphic projection to `S`. The projection is proper when the projection of `N` to the disc
is proper and `X` is proper over the compact subsets of `S` avoiding `p`.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff

namespace ComplexGeometry.CuspFilling

universe u v w z t

/-- The model `ℂ × ℂⁿ ≅ ℂⁿ⁺¹`, putting the first factor first. -/
def productFinModel (n : ℕ) : (ℂ × (Fin n → ℂ)) ≃L[ℂ] EuclideanSpace ℂ (Fin (n+1)) :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => Fin.cases x.1 x.2
      invFun := fun w => (w 0, fun i => w i.succ)
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      map_smul' := fun c x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      left_inv := fun x => rfl
      right_inv := fun w => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl }).trans
    (EuclideanSpace.equiv (Fin (n+1)) ℂ).symm

/-- The coordinates of `productFinModel n x` are `x.1` followed by `x.2`. -/
theorem productFinModel_apply (n : ℕ) (x : ℂ × (Fin n → ℂ)) :
    EuclideanSpace.equiv (Fin (n+1)) ℂ (productFinModel n x)=Fin.cases x.1 x.2 :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The atlas obtained by composing every chart with a continuous linear equivalence of models. -/
def changeModelAtlas {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type w} [TopologicalSpace X] (L : E ≃L[ℂ] F) (a : Atlas E X) : Atlas F X :=
  letI := a.charts
  haveI := a.manifold
  ⟨ComplexManifold.modelChange (M := X) L, ComplexManifold.modelChange_isManifold L⟩

/-- Changing the model does not change the complex structure. -/
theorem changeModelAtlas_identity {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type w} [TopologicalSpace X] (L : E ≃L[ℂ] F) (a : Atlas E X) :
    Bihol a.charts (changeModelAtlas L a).charts (Homeomorph.refl X) := by
  let _ := a.charts
  have := a.manifold
  let _ := ComplexManifold.modelChange (M := X) L
  obtain ⟨d,hd⟩ := ComplexManifold.modelChange_identity (M := X) L
  have h1 : ⇑d = id := congrArg (fun φ : X ≃ₜ X => (φ : X → X)) hd
  have h2 : ⇑d.symm = id := by
    funext x
    have h := congrFun h1 (d.symm x)
    exact h.symm.trans (d.apply_symm_apply x)
  have hd1 := d.contMDiff
  have hd2 := d.symm.contMDiff
  rw [h1] at hd1
  rw [h2] at hd2
  exact ⟨hd1,hd2⟩

/-- Gluing a complex exterior to a filled local model along a biholomorphism over a punctured
coordinate disc of the base curve. -/
theorem holomorphic_attachment {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {X : Type v} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {N : Type w} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    {S : Type z} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    (aX : Atlas E X) (aN : Atlas E N) (aS : Atlas ℂ S)
    (pX : X → S) (pN : N → S) (hpX : Hol aX.charts aS.charts pX)
    (hpN : Hol aN.charts aS.charts pN) (p : S)
    (e : OpenPartialHomeomorph S ℂ) (hep : p ∈ e.source)
    (hezero : e p=0) (hehol : HolOn aS.charts complexCharts e e.source)
    (heinv : HolOn complexCharts aS.charts e.symm e.target)
    (hX : ∀ x, pX x ≠ p) (hN : ∀ x, pN x ∈ e.source)
    (U : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens N)
    (hU : (U:Set X)=pX ⁻¹' e.source) (hV : (V:Set N)={x | pN x ≠ p})
    (G : U ≃ₜ V)
    (hG : letI := aX.charts; letI := aN.charts;
      Bihol (inferInstance : ChartedSpace E U) (inferInstance : ChartedSpace E V) G)
    (hover : ∀ x : U, pX x.val=pN (G x).val) :
    let f := fun x : U => (G x).val
    T2Space (Glue (Subtype.val : U → X) f) ∧
    SecondCountableTopology (Glue (Subtype.val : U → X) f) ∧
    ∃ A : Atlas E (Glue (Subtype.val : U → X) f),
      Hol aX.charts A.charts (Glue.inl _ _) ∧
      Hol aN.charts A.charts (Glue.inr _ _) ∧
      Hol A.charts aS.charts (Glue.lift pX pN hover) ∧
      ((IsProperMap (fun x : N => (⟨pN x,hN x⟩ : e.source))) →
       (∀ K : Set S, IsCompact K → p ∉ K → IsCompact (pX ⁻¹' K)) →
       IsProperMap (Glue.lift pX pN hover)) := by
  intro f
  let _ := aX.charts
  have := aX.manifold
  let _ := aN.charts
  have := aN.manifold
  let _ := aS.charts
  have := aS.manifold
  have he : IsOpenEmbedding (Subtype.val : U → X) := U.isOpen.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding f := V.isOpen.isOpenEmbedding_subtypeVal.comp G.isOpenEmbedding
  have hrange_f (y : N) (hy : y ∈ (V : Set N)) : f (G.symm ⟨y,hy⟩) = y := by
    simp only [f,Homeomorph.apply_symm_apply]
  -- Hausdorffness: points outside the overlap are separated by the projections
  have hsep : Glue.Separated (Subtype.val : U → X) f := by
    intro x _ y hy
    have hyp : pN y = p := by
      by_contra hne
      exact hy ⟨G.symm ⟨y,show y ∈ (V : Set N) by rw [hV]; exact hne⟩,hrange_f y _⟩
    obtain ⟨W₁,W₂,hW₁,hW₂,hxW,hpW,hW⟩ := t2_separation (hX x)
    refine ⟨pX ⁻¹' W₁,hW₁.preimage hpX.continuous,hxW,pN ⁻¹' W₂,
      hW₂.preimage hpN.continuous,by rw [mem_preimage,hyp]; exact hpW,fun q hq hq' => ?_⟩
    have hq'' : pX q.val ∈ W₂ := by rw [hover q]; exact hq'
    exact Set.disjoint_left.1 hW hq hq''
  -- the overlap is biholomorphic
  have hhol : ComplexManifold.overlapHolomorphic (E := E) he hf := by
    classical
    by_cases hA : Nonempty U
    · have := hA
      have : Nonempty X := hA.map Subtype.val
      have : Nonempty N := hA.map f
      rw [ComplexManifold.overlapHolomorphic_iff]
      constructor
      · have hr : range (Subtype.val : U → X) = (U : Set X) := Subtype.range_coe
        rw [hr,ComplexManifold.holomorphic_on_open_iff]
        have h : (fun x : U => Glue.transitionLR he f (x : X)) = fun x => (G x).val := by
          funext x
          exact Glue.transitionLR_apply he x
        rw [h]
        exact contMDiff_subtype_val.comp hG.1
      · have hr : range f = (V : Set N) := by
          ext y
          constructor
          · rintro ⟨a,rfl⟩
            exact (G a).2
          · intro hy
            exact ⟨_,hrange_f y hy⟩
        rw [hr,ComplexManifold.holomorphic_on_open_iff]
        have h : (fun y : V => Glue.transitionRL hf (Subtype.val : U → X) (y : N)) =
            fun y => (G.symm y).val := by
          funext y
          have hy : (y : N) = f (G.symm y) := by simp only [f,Homeomorph.apply_symm_apply]
          rw [hy,Glue.transitionRL_apply hf]
        rw [h]
        exact contMDiff_subtype_val.comp hG.2
    · have : IsEmpty U := not_nonempty_iff.1 hA
      refine ⟨fun x => ?_,fun y => ?_⟩
      · exact absurd x.2 (by rintro ⟨a,-⟩; exact isEmptyElim a)
      · exact absurd y.2 (by rintro ⟨a,-⟩; exact isEmptyElim a)
  obtain ⟨hman,hL,hR⟩ := ComplexManifold.holomorphic_gluing he hf hhol
  let _ := ComplexManifold.glueAtlas (E := E) he hf
  have hlift : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (Glue.lift pX pN hover) :=
    ComplexManifold.holomorphic_glue_lift he hf hhol pX pN hover hpX hpN
  refine ⟨Glue.t2Space he hf hsep,Glue.secondCountableTopology he hf,
    ⟨ComplexManifold.glueAtlas (E := E) he hf,hman⟩,hL.contMDiff,hR.contMDiff,hlift,
    fun hprop hext => ?_⟩
  -- properness: split a compact set into its part near `p` and its part away from `p`
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hlift.continuous,fun K hK => ?_⟩
  obtain ⟨D,hD,hpD,hDe⟩ := exists_compact_subset e.open_source hep
  let K₁ := K ∩ D
  let K₂ := K \ interior D
  have hK₁ : IsCompact K₁ := hK.inter_right hD.isClosed
  have hK₂ : IsCompact K₂ := hK.diff isOpen_interior
  have hN₁ : IsCompact (pN ⁻¹' K₁) := by
    have hc : IsCompact (Subtype.val ⁻¹' K₁ : Set e.source) := by
      rw [Subtype.isCompact_iff,image_preimage_eq_of_subset]
      · exact hK₁
      · intro s hs
        exact ⟨⟨s,hDe hs.2⟩,rfl⟩
    exact hprop.isCompact_preimage hc
  have hX₂ : IsCompact (pX ⁻¹' K₂) := hext K₂ hK₂ fun h => h.2 hpD
  refine ((hN₁.image (Glue.continuous_inr _ f)).union
    (hX₂.image (Glue.continuous_inl _ f))).of_isClosed_subset
    (hK.isClosed.preimage hlift.continuous) ?_
  intro w hw
  rcases Glue.exists_rep w with ⟨x,rfl⟩ | ⟨y,hy,rfl⟩
  · have hx : pX x ∈ K := hw
    by_cases hxD : pX x ∈ interior D
    · have hxU : x ∈ (U : Set X) := by
        rw [hU]
        exact hDe (interior_subset hxD)
      refine Or.inl ⟨f ⟨x,hxU⟩,⟨?_,?_⟩,?_⟩
      · change pN (G ⟨x,hxU⟩).val ∈ K
        rw [← hover]
        exact hx
      · change pN (G ⟨x,hxU⟩).val ∈ D
        rw [← hover]
        exact interior_subset hxD
      · exact (Glue.inl_eq_inr (Subtype.val : U → X) f ⟨x,hxU⟩).symm
    · exact Or.inr ⟨x,⟨hx,hxD⟩,rfl⟩
  · have hy' : pN y ∈ K := hw
    have hyp : pN y = p := by
      by_contra hne
      exact hy ⟨G.symm ⟨y,show y ∈ (V : Set N) by rw [hV]; exact hne⟩,hrange_f y _⟩
    refine Or.inl ⟨y,⟨hy',?_⟩,rfl⟩
    rw [hyp]
    exact interior_subset hpD

end ComplexGeometry.CuspFilling
end
