/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupport
public import Lib.AlgebraicTopology.SingularCochains.RelativeMayerVietoris

/-!
# Extension maps and the Mayer–Vietoris sequence of compactly supported cohomology

For an open embedding `f : X → Y` of Hausdorff spaces and a compact `J ⊆ X`, excision identifies
`H^k(Y, Y ∖ f(J))` with `H^k(X, X ∖ J)` through `f^*`; the inverse identifications assemble to the
covariant **extension map** `f_! : H^k_c(X) → H^k_c(Y)` (`compactSupportMap`), functorial in `f`
(Hatcher, §3.3, before Lemma 3.36; the accepted textbook P26).  An orientation of a manifold `Y`
pulls back along open embeddings (`pullbackOrientation`), in particular restricts to open subsets
(`restrictOrientation`).

For an open cover `M = U ∪ V` of a Hausdorff space the sequence

  `H^k_c(U ∩ V) → H^k_c(U) ⊕ H^k_c(V) → H^k_c(M) → H^{k+1}_c(U ∩ V) → ⋯`

with the two extensions, their difference, and the connecting map assembled from the relative
Mayer–Vietoris sequences of `(M; M ∖ K, M ∖ L)` for compact `K ⊆ U`, `L ⊆ V`, is exact (P27,
P28): the sets `K ∪ L` are cofinal among the compact subsets of `M`, and exactness passes to the
direct limit.

## Main definitions and results

* `PoincareDuality.compactSupportMap`, `compactSupportMap_ofCompact`, `compactSupportMap_comp`.
* `PoincareDuality.pullbackOrientation`, `PoincareDuality.restrictOrientation`,
  `restrictOrientation_cls`.
* `PoincareDuality.extendCompactSupport`, `intersectionLeft`, `intersectionRight`,
  `compactSupportMVLeft`, `compactSupportMVRight`, `compactSupportConnecting`,
  `compactSupportConnecting_ofCompact`.
* `PoincareDuality.compactSupport_exact_at_pair`, `compactSupport_exact_at_ambient`,
  `compactSupport_exact_at_intersection`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3 (cohomology with compact supports)

## Tags

compact support, Mayer–Vietoris, excision, orientation
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-! ### Functoriality of relative cohomology -/

section Functoriality

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Equal maps of pairs induce equal maps on relative cohomology. -/
theorem relCohomologyMap_congr {f g : C(X, Y)} (hfg : f = g) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) (hg : MapsTo g A B) (q : ℕ) :
    relativeCohomologyMap f hf q = relativeCohomologyMap g hg q := by
  subst hfg
  rfl

/-- Relative cohomology is contravariantly functorial. -/
theorem relCohomologyMap_comp (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y} {C : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B C) (hgf : MapsTo (g.comp f) A C) (q : ℕ) :
    relativeCohomologyMap (g.comp f) hgf q =
      (relativeCohomologyMap f hf q).comp (relativeCohomologyMap g hg q) := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeChainMap (g.comp f) hgf)) q = _
  rw [← relativeChainMap_comp f g hf hg hgf, dualMap_comp, CohomologyLongExact.cohomologyHom_comp]

theorem relCohomologyMap_comp_apply (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y}
    {C : Set Z} (hf : MapsTo f A B) (hg : MapsTo g B C) (hgf : MapsTo (g.comp f) A C) (q : ℕ)
    (x : RelativeCohomology Z C q) :
    relativeCohomologyMap f hf q (relativeCohomologyMap g hg q x) =
      relativeCohomologyMap (g.comp f) hgf q x := by
  rw [relCohomologyMap_comp f g hf hg hgf]
  rfl

/-- The identity induces the identity on relative cohomology. -/
theorem relCohomologyMap_id {A : Set X} (hf : MapsTo (ContinuousMap.id X) A A) (q : ℕ) :
    relativeCohomologyMap (ContinuousMap.id X) hf q = AddMonoidHom.id _ := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeChainMap (ContinuousMap.id X) hf)) q = _
  rw [relativeChainMap_id, dualMap_id, CohomologyLongExact.cohomologyHom,
    HomologicalComplex.homologyMap_id]
  rfl

/-- Restriction in cohomology is the map of the identity as a map of pairs. -/
theorem cohomologyRestriction_eq_map {A A' : Set X} (h : A ⊆ A')
    (h' : MapsTo (ContinuousMap.id X) A A') (q : ℕ) :
    cohomologyRestriction h q = relativeCohomologyMap (ContinuousMap.id X) h' q := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (restrictionChainMap h)) q = _
  rw [restrictionChainMap_eq h h']

/-- Restriction commutes with the maps induced by maps of pairs. -/
theorem cohomologyRestriction_relCohomologyMap (f : C(X, Y)) {A A' : Set X} {B B' : Set Y}
    (hA : A ⊆ A') (hB : B ⊆ B') (hf : MapsTo f A B) (hf' : MapsTo f A' B') (q : ℕ)
    (x : RelativeCohomology Y B' q) :
    cohomologyRestriction hA q (relativeCohomologyMap f hf' q x) =
      relativeCohomologyMap f hf q (cohomologyRestriction hB q x) := by
  have hA' : MapsTo (ContinuousMap.id X) A A' := fun _ h => hA h
  have hB' : MapsTo (ContinuousMap.id Y) B B' := fun _ h => hB h
  rw [cohomologyRestriction_eq_map hA hA', cohomologyRestriction_eq_map hB hB',
    relCohomologyMap_comp_apply _ _ hA' hf' (fun x hx => hf' (hA hx)),
    relCohomologyMap_comp_apply _ _ hf hB' (fun x hx => hB (hf hx))]
  rfl

/-- A homeomorphism of pairs induces isomorphisms on relative cohomology. -/
theorem relCohomologyMap_bijective_of_homeomorph (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (he : ∀ x, x ∈ A ↔ e x ∈ B) (q : ℕ) :
    Function.Bijective (relativeCohomologyMap (e : C(X, Y)) (fun x hx => (he x).mp hx) q) := by
  have hmap : MapsTo (e : C(X, Y)) A B := fun x hx => (he x).mp hx
  have hinv : MapsTo (e.symm : C(Y, X)) B A := fun y hy => by
    rw [he]
    simpa using hy
  have hXX : MapsTo ((e.symm : C(Y, X)).comp (e : C(X, Y))) A A := fun x hx => by simpa using hx
  have hYY : MapsTo ((e : C(X, Y)).comp (e.symm : C(Y, X))) B B := fun y hy => by simpa using hy
  have hidX : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by ext; simp
  have hidY : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by ext; simp
  have h₁ : ∀ x, relativeCohomologyMap (e : C(X, Y)) hmap q
      (relativeCohomologyMap (e.symm : C(Y, X)) hinv q x) = x := by
    intro x
    rw [relCohomologyMap_comp_apply _ _ hmap hinv hXX,
      relCohomologyMap_congr hidX hXX (mapsTo_contId A), relCohomologyMap_id]
    rfl
  have h₂ : ∀ y, relativeCohomologyMap (e.symm : C(Y, X)) hinv q
      (relativeCohomologyMap (e : C(X, Y)) hmap q y) = y := by
    intro y
    rw [relCohomologyMap_comp_apply _ _ hinv hmap hYY,
      relCohomologyMap_congr hidY hYY (mapsTo_contId B), relCohomologyMap_id]
    rfl
  exact ⟨fun a b hab => by rw [← h₂ a, hab, h₂ b], fun x => ⟨_, h₁ x⟩⟩

end Functoriality

/-! ### Excision along open embeddings -/

section OpenEmbedding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- An injective map carries complements to complements of images. -/
theorem mapsTo_compl_image {f : X → Y} (hf : Function.Injective f) (K : Set X) :
    MapsTo f Kᶜ (f '' K)ᶜ := fun _ hx ⟨_, hy, he⟩ => hx (hf he ▸ hy)

/-- The homeomorphism of `X` onto the range of an open embedding, as a factor of the map. -/
theorem subtypeInclusion_comp_toHomeomorph (f : C(X, Y)) (hf : IsOpenEmbedding f) :
    (subtypeInclusion (range f)).comp (hf.toIsEmbedding.toHomeomorph : C(X, range f)) = f := by
  ext x
  rfl

theorem mem_compl_iff_toHomeomorph_mem_trace (f : C(X, Y)) (hf : IsOpenEmbedding f) {K : Set X}
    {L : Set Y} (hKL : f '' K = L) (x : X) :
    x ∈ Kᶜ ↔ hf.toIsEmbedding.toHomeomorph x ∈ trace Lᶜ (range f) := by
  rw [mem_trace, ← hKL]
  change x ∉ K ↔ f x ∉ f '' K
  rw [hf.injective.mem_set_image]

/-- **Excision along an open embedding** in cohomology: for `f : X → Y` an open embedding and a
set `K ⊆ X` with closed image `L = f(K)`, `f^* : H^q(Y, Y ∖ L) → H^q(X, X ∖ K)` is bijective. -/
theorem relCohomologyMap_bijective_of_isOpenEmbedding (f : C(X, Y)) (hf : IsOpenEmbedding f)
    {K : Set X} {L : Set Y} (hKL : f '' K = L) (hL : IsClosed L) (hmap : MapsTo f Kᶜ Lᶜ)
    (q : ℕ) : Function.Bijective (relativeCohomologyMap f hmap q) := by
  have hgmap : MapsTo (hf.toIsEmbedding.toHomeomorph : C(X, range f)) Kᶜ (trace Lᶜ (range f)) :=
    fun x hx => (mem_compl_iff_toHomeomorph_mem_trace f hf hKL x).mp hx
  have hg : Function.Bijective (relativeCohomologyMap
      (hf.toIsEmbedding.toHomeomorph : C(X, range f)) hgmap q) :=
    relCohomologyMap_bijective_of_homeomorph _ (mem_compl_iff_toHomeomorph_mem_trace f hf hKL) q
  have hcover : Lᶜ ∪ range f = univ := by
    rw [← hKL]
    exact ManifoldOrientation.compl_union_eq_univ_of_subset (image_subset_range f K)
  have hexc := cohomology_excision_bijective Lᶜ (range f) hL.isOpen_compl hf.isOpen_range hcover q
  have hcomp : MapsTo ((subtypeInclusion (range f)).comp
      (hf.toIsEmbedding.toHomeomorph : C(X, range f))) Kᶜ Lᶜ := fun x hx => hmap hx
  have heq : relativeCohomologyMap f hmap q =
      (relativeCohomologyMap (hf.toIsEmbedding.toHomeomorph : C(X, range f)) hgmap q).comp
        (relativeCohomologyMap (subtypeInclusion (range f))
          (mapsTo_subtypeInclusion_trace Lᶜ (range f)) q) := by
    rw [← relCohomologyMap_comp _ _ hgmap (mapsTo_subtypeInclusion_trace Lᶜ (range f)) hcomp]
    exact relCohomologyMap_congr (subtypeInclusion_comp_toHomeomorph f hf).symm _ _ q
  rw [heq]
  exact hg.comp hexc

/-- **Excision along an open embedding** in homology. -/
theorem relHomologyMap_bijective_of_isOpenEmbedding (f : C(X, Y)) (hf : IsOpenEmbedding f)
    {K : Set X} {L : Set Y} (hKL : f '' K = L) (hL : IsClosed L) (hmap : MapsTo f Kᶜ Lᶜ)
    (n : ℕ) : Function.Bijective (relativeHomologyMap f hmap n) := by
  have hgmap : MapsTo (hf.toIsEmbedding.toHomeomorph : C(X, range f)) Kᶜ (trace Lᶜ (range f)) :=
    fun x hx => (mem_compl_iff_toHomeomorph_mem_trace f hf hKL x).mp hx
  have hg : Function.Bijective (relativeHomologyMap
      (hf.toIsEmbedding.toHomeomorph : C(X, range f)) hgmap n) :=
    relativeHomologyMap_bijective_of_homeomorph _ (mem_compl_iff_toHomeomorph_mem_trace f hf hKL) n
  have hcover : Lᶜ ∪ range f = univ := by
    rw [← hKL]
    exact ManifoldOrientation.compl_union_eq_univ_of_subset (image_subset_range f K)
  have hexc := excision_bijective Lᶜ (range f) hL.isOpen_compl hf.isOpen_range hcover n
  have hcomp : MapsTo ((subtypeInclusion (range f)).comp
      (hf.toIsEmbedding.toHomeomorph : C(X, range f))) Kᶜ Lᶜ := fun x hx => hmap hx
  have heq : relativeHomologyMap f hmap n =
      (relativeHomologyMap (subtypeInclusion (range f))
          (mapsTo_subtypeInclusion_trace Lᶜ (range f)) n).comp
        (relativeHomologyMap (hf.toIsEmbedding.toHomeomorph : C(X, range f)) hgmap n) := by
    rw [relativeHomologyMap_comp _ _ hgmap (mapsTo_subtypeInclusion_trace Lᶜ (range f)) hcomp]
    exact relativeHomologyMap_congr (subtypeInclusion_comp_toHomeomorph f hf).symm _ _ n
  rw [heq]
  exact hexc.comp hg

end OpenEmbedding

/-! ### The extension map of an open embedding -/

section Extension

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The excision isomorphism `f^* : H^k(Y, Y ∖ f(J)) ≅ H^k(X, X ∖ J)` of an open embedding at a
compact set. -/
def compactPull [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ) (J : Compacts X) :
    RelativeCohomology Y ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ k ≃+
      RelativeCohomology X (J : Set X)ᶜ k :=
  AddEquiv.ofBijective (relativeCohomologyMap f (mapsTo_compl_image hf.injective (J : Set X)) k)
    (relCohomologyMap_bijective_of_isOpenEmbedding f hf rfl
      (J.map f f.continuous).isCompact.isClosed _ k)

theorem compactPull_apply [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ)
    (J : Compacts X) (hmap : MapsTo f (J : Set X)ᶜ ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ)
    (φ : RelativeCohomology Y ((J.map f f.continuous : Compacts Y) : Set Y)ᶜ k) :
    compactPull f hf k J φ = relativeCohomologyMap f hmap k φ := rfl

/-- The component `H^k(X, X ∖ J) → H^k_c(Y)` of the extension map. -/
def compactSupportComponent [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ)
    (J : Compacts X) : RelativeCohomology X (J : Set X)ᶜ k →+ CompactlySupportedCohomology Y k :=
  (ofCompact Y k (J.map f f.continuous)).comp (compactPull f hf k J).symm.toAddMonoidHom

theorem compactSupportComponent_compat [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ)
    (J J' : Compacts X) (h : J ≤ J') (φ : RelativeCohomology X (J : Set X)ᶜ k) :
    compactSupportComponent f hf k J φ =
      compactSupportComponent f hf k J' (compactRestriction X k J J' h φ) := by
  obtain ⟨ψ, rfl⟩ := (compactPull f hf k J).surjective φ
  have hJJ' : J.map f f.continuous ≤ J'.map f f.continuous := image_mono h
  have key : compactRestriction X k J J' h (compactPull f hf k J ψ) =
      compactPull f hf k J' (compactRestriction Y k _ _ hJJ' ψ) :=
    cohomologyRestriction_relCohomologyMap f _ _ _ _ k ψ
  change ofCompact Y k _ ((compactPull f hf k J).symm (compactPull f hf k J ψ)) =
    ofCompact Y k _ ((compactPull f hf k J').symm (compactRestriction X k J J' h (compactPull f hf k J ψ)))
  rw [key, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ofCompact_compactRestriction]

/-- **The extension map** `f_! : H^k_c(X) → H^k_c(Y)` of an open embedding of Hausdorff spaces:
on the component at a compact `J ⊆ X` it is the inverse of the excision isomorphism
`H^k(Y, Y ∖ f(J)) ≅ H^k(X, X ∖ J)` followed by the canonical map. -/
def compactSupportMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ) :
    CompactlySupportedCohomology X k →+ CompactlySupportedCohomology Y k :=
  AddMonoidHom.mk'
    (DirectLimit.lift (compactRestriction X k) (fun J => compactSupportComponent f hf k J)
      (fun J J' h φ => compactSupportComponent_compat f hf k J J' h φ))
    (DirectLimit.lift_add (f := compactRestriction X k)
      (fun J => compactSupportComponent f hf k J) _)

variable [T2Space X] [T2Space Y] [T2Space Z]

theorem compactSupportMap_ofCompact_eq (f : C(X, Y)) (hf : IsOpenEmbedding f) (k : ℕ)
    (J : Compacts X) (φ : RelativeCohomology X (J : Set X)ᶜ k) :
    compactSupportMap f hf k (ofCompact X k J φ) = compactSupportComponent f hf k J φ := rfl

/-- The extension map on representatives: `f_! [f^* φ at J] = [φ at f(J)]`. -/
theorem compactSupportMap_ofCompact (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (J : Compacts X) (K : Compacts Y) (hJK : f '' (J : Set X) = (K : Set Y))
    (hmap : MapsTo f (J : Set X)ᶜ (K : Set Y)ᶜ) (k : ℕ) (φ : RelativeCohomology Y (K : Set Y)ᶜ k) :
    compactSupportMap f hf k (ofCompact X k J (relativeCohomologyMap f hmap k φ)) =
      ofCompact Y k K φ := by
  have hK : J.map f f.continuous = K := Compacts.ext hJK
  subst hK
  rw [compactSupportMap_ofCompact_eq]
  change ofCompact Y k _ ((compactPull f hf k J).symm (compactPull f hf k J φ)) = _
  rw [AddEquiv.symm_apply_apply]

/-- Equal open embeddings have equal extension maps. -/
theorem compactSupportMap_congr {f g : C(X, Y)} (hfg : f = g) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (k : ℕ) : compactSupportMap f hf k = compactSupportMap g hg k := by
  subst hfg
  rfl

/-- The extension maps are functorial: `(g ∘ f)_! = g_! ∘ f_!`. -/
theorem compactSupportMap_comp (f : C(X, Y)) (g : C(Y, Z)) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (k : ℕ) (x : CompactlySupportedCohomology X k) :
    compactSupportMap (g.comp f) (hg.comp hf) k x =
      compactSupportMap g hg k (compactSupportMap f hf k x) := by
  obtain ⟨J, φ, rfl⟩ := exists_ofCompact_eq X k x
  set K₁ : Compacts Y := J.map f f.continuous
  set K₂ : Compacts Z := K₁.map g g.continuous
  have hJK₂ : (g.comp f) '' (J : Set X) = (K₂ : Set Z) := by
    simp only [K₂, K₁, Compacts.coe_map, ContinuousMap.coe_comp, image_comp]
  have hgfmap : MapsTo (g.comp f) (J : Set X)ᶜ (K₂ : Set Z)ᶜ := by
    rw [← hJK₂]
    exact mapsTo_compl_image (hg.comp hf).injective _
  have hf₁ : MapsTo f (J : Set X)ᶜ (K₁ : Set Y)ᶜ := mapsTo_compl_image hf.injective _
  have hg₁ : MapsTo g (K₁ : Set Y)ᶜ (K₂ : Set Z)ᶜ := mapsTo_compl_image hg.injective _
  obtain ⟨ψ, rfl⟩ := (relCohomologyMap_bijective_of_isOpenEmbedding (g.comp f) (hg.comp hf) hJK₂
    K₂.isCompact.isClosed hgfmap k).surjective φ
  have e₁ : compactSupportMap (g.comp f) (hg.comp hf) k
      (ofCompact X k J (relativeCohomologyMap (g.comp f) hgfmap k ψ)) = ofCompact Z k K₂ ψ :=
    compactSupportMap_ofCompact (g.comp f) (hg.comp hf) J K₂ hJK₂ hgfmap k ψ
  have e₂ : relativeCohomologyMap (g.comp f) hgfmap k ψ =
      relativeCohomologyMap f hf₁ k (relativeCohomologyMap g hg₁ k ψ) :=
    (relCohomologyMap_comp_apply f g hf₁ hg₁ hgfmap k ψ).symm
  have e₃ : compactSupportMap f hf k (ofCompact X k J (relativeCohomologyMap f hf₁ k
      (relativeCohomologyMap g hg₁ k ψ))) = ofCompact Y k K₁ (relativeCohomologyMap g hg₁ k ψ) :=
    compactSupportMap_ofCompact f hf J K₁ rfl hf₁ k _
  have e₄ : compactSupportMap g hg k (ofCompact Y k K₁ (relativeCohomologyMap g hg₁ k ψ)) =
      ofCompact Z k K₂ ψ :=
    compactSupportMap_ofCompact g hg K₁ K₂ rfl hg₁ k ψ
  rw [e₁, e₂, e₃, e₄]

/-- The identity has the identity extension map. -/
theorem compactSupportMap_id (k : ℕ) (x : CompactlySupportedCohomology X k) :
    compactSupportMap (ContinuousMap.id X) IsOpenEmbedding.id k x = x := by
  obtain ⟨J, φ, rfl⟩ := exists_ofCompact_eq X k x
  have h := compactSupportMap_ofCompact (ContinuousMap.id X) IsOpenEmbedding.id J J (image_id _)
    (mapsTo_contId _) k φ
  rw [relCohomologyMap_id] at h
  exact h

/-- The extension map of a homeomorphism is bijective. -/
theorem compactSupportMap_bijective_of_homeomorph (e : X ≃ₜ Y) (k : ℕ) :
    Function.Bijective (compactSupportMap (e : C(X, Y)) e.isOpenEmbedding k) := by
  have h₁ : ∀ x, compactSupportMap (e.symm : C(Y, X)) e.symm.isOpenEmbedding k
      (compactSupportMap (e : C(X, Y)) e.isOpenEmbedding k x) = x := by
    intro x
    rw [← compactSupportMap_comp, compactSupportMap_congr (show (e.symm : C(Y, X)).comp (e : C(X, Y)) =
      ContinuousMap.id X by ext; simp) _ IsOpenEmbedding.id, compactSupportMap_id]
  have h₂ : ∀ y, compactSupportMap (e : C(X, Y)) e.isOpenEmbedding k
      (compactSupportMap (e.symm : C(Y, X)) e.symm.isOpenEmbedding k y) = y := by
    intro y
    rw [← compactSupportMap_comp, compactSupportMap_congr (show (e : C(X, Y)).comp (e.symm : C(Y, X)) =
      ContinuousMap.id Y by ext; simp) _ IsOpenEmbedding.id, compactSupportMap_id]
  exact ⟨fun a b hab => by rw [← h₁ a, hab, h₁ b], fun y => ⟨_, h₂ y⟩⟩

end Extension

/-! ### Pulling back orientations along open embeddings -/

section Orientation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- An injective map carries the complement of a point to the complement of its image. -/
theorem mapsTo_compl_singleton_of_injective {f : X → Y} (hf : Function.Injective f) (x : X) :
    MapsTo f {x}ᶜ {f x}ᶜ := fun _ hy h => hy (hf h)

/-- The local homology isomorphism `H_n(X, X ∖ x) ≅ H_n(Y, Y ∖ f(x))` of an open embedding. -/
def localPull [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) (n : ℕ) :
    localHomology X x n ≃ₗ[ℤ] localHomology Y (f x) n :=
  LinearEquiv.ofBijective
    (relativeHomologyMap f (mapsTo_compl_singleton_of_injective hf.injective x) n)
    (relHomologyMap_bijective_of_isOpenEmbedding f hf (image_singleton) isClosed_singleton _ n)

theorem localPull_apply [T2Space Y] (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) (n : ℕ)
    (hmap : MapsTo f {x}ᶜ {f x}ᶜ) (a : localHomology X x n) :
    localPull f hf x n a = relativeHomologyMap f hmap n a := rfl

variable {n : ℕ}

/-- The pulled-back local orientations are locally consistent. -/
theorem isLocallyConsistent_pullback [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (μ : Orientation Y n) :
    IsLocallyConsistent (fun x => (localPull f hf x n).symm (μ.cls (f x))) := by
  intro x
  obtain ⟨K, -, -, hxK, β, hβ⟩ := μ.isLocallyConsistent (f x)
  have hnhds : range f ∩ interior K ∈ 𝓝 (f x) :=
    Filter.inter_mem (hf.isOpen_range.mem_nhds ⟨x, rfl⟩) (isOpen_interior.mem_nhds hxK)
  obtain ⟨L, hL, hLsub, hxL, hLb⟩ := exists_isHomologyBall (n := n) (f x) hnhds n
  have hLr : L ⊆ range f := hLsub.trans inter_subset_left
  have hLK : L ⊆ K := hLsub.trans (inter_subset_right.trans interior_subset)
  have himg : f '' (f ⁻¹' L) = L := image_preimage_eq_of_subset hLr
  have hK' : IsCompact (f ⁻¹' L) := (hf.isInducing.isCompact_preimage_iff hLr).mpr hL
  have hmapK' : MapsTo f (f ⁻¹' L)ᶜ Lᶜ := fun _ hy h => hy h
  have hbijK' := relHomologyMap_bijective_of_isOpenEmbedding f hf himg hL.isClosed hmapK' n
  have hK'b : IsHomologyBall X n (f ⁻¹' L) :=
    (isHomologyBall_iff_of_bijective f (fun _ => Iff.rfl) hLr n hmapK'
      (mapsTo_compl_singleton_of_injective hf.injective) hbijK'
      (fun y _ => (localPull f hf y n).bijective)).mpr hLb
  have hxK' : x ∈ interior (f ⁻¹' L) :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage f.continuous) hxL
  set e := LinearEquiv.ofBijective _ hbijK'
  refine ⟨f ⁻¹' L, hK', hK'b, hxK', e.symm (restriction (compl_subset_compl.mpr hLK) n β),
    fun y hy => ?_⟩
  apply (localPull f hf y n).injective
  rw [LinearEquiv.apply_symm_apply, hβ (f y) (hLK hy)]
  have hnat := LinearMap.congr_fun (restriction_comp_relativeHomologyMap f
    (compl_subset_compl_singleton hy) (compl_subset_compl_singleton (show f y ∈ L from hy)) hmapK'
    (mapsTo_compl_singleton_of_injective hf.injective y) n)
    (e.symm (restriction (compl_subset_compl.mpr hLK) n β))
  set r := restriction (compl_subset_compl.mpr hLK) n β
  symm
  rw [localPull_apply f hf y n (mapsTo_compl_singleton_of_injective hf.injective y)]
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hnat
  rw [← hnat]
  change restriction _ n (e (e.symm r)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (localRestriction_comp_restriction hLK hy n) β

/-- **The pullback of an orientation** along an open embedding `f : X → Y` into a manifold: the
local orientation at `x` corresponds to that at `f(x)` under the excision isomorphism. -/
def pullbackOrientation [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y] (f : C(X, Y))
    (hf : IsOpenEmbedding f) (μ : Orientation Y n) : Orientation X n where
  cls x := (localPull f hf x n).symm (μ.cls (f x))
  isGenerator x := by
    change Submodule.span ℤ {(localPull f hf x n).symm (μ.cls (f x))} = ⊤
    rw [← span_singleton_eq_top_iff_of_linearEquiv (localPull f hf x n), LinearEquiv.apply_symm_apply]
    exact μ.isGenerator (f x)
  isLocallyConsistent := isLocallyConsistent_pullback f hf μ

theorem pullbackOrientation_cls [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (μ : Orientation Y n) (x : X)
    (hmap : MapsTo f {x}ᶜ {f x}ᶜ) :
    relativeHomologyMap f hmap n ((pullbackOrientation f hf μ).cls x) = μ.cls (f x) :=
  (localPull f hf x n).apply_symm_apply (μ.cls (f x))

/-- An orientation of `X` is the pullback of an orientation of `Y` along `f` as soon as the local
orientations correspond. -/
theorem eq_pullbackOrientation [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]
    (f : C(X, Y)) (hf : IsOpenEmbedding f) (μ : Orientation Y n) (ν : Orientation X n)
    (h : ∀ x, localPull f hf x n (ν.cls x) = μ.cls (f x)) : ν = pullbackOrientation f hf μ := by
  have hcls : ν.cls = (pullbackOrientation f hf μ).cls := by
    funext x
    apply (localPull f hf x n).injective
    rw [h x]
    exact ((localPull f hf x n).apply_symm_apply (μ.cls (f x))).symm
  cases ν
  cases hp : pullbackOrientation f hf μ
  rw [hp] at hcls
  simp only at hcls
  subst hcls
  rfl

end Orientation

/-- **The restriction of an orientation** to an open subset. -/
def restrictOrientation {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (μ : Orientation M n)
    (U : TopologicalSpace.Opens M) : Orientation U n :=
  pullbackOrientation (subtypeInclusion (U : Set M)) U.isOpen.isOpenEmbedding_subtypeVal μ

/-- The restricted orientation corresponds to the given one under excision. -/
theorem restrictOrientation_cls {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (μ : Orientation M n)
    (U : TopologicalSpace.Opens M) (x : U) :
    localHomologyOpenEquiv U.isOpen x n ((restrictOrientation μ U).cls x) = μ.cls x.val :=
  (localPull _ U.isOpen.isOpenEmbedding_subtypeVal x n).apply_symm_apply _

/-! ### The relative Mayer–Vietoris sequence in product form -/

section ProductForm

variable {X : Type} [TopologicalSpace X]

theorem dualMap_add {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f g : K ⟶ L) :
    dualMap intCoeff (f + g) = dualMap intCoeff f + dualMap intCoeff g := by
  ext n φ
  exact AddMonoidHom.ext fun c =>
    (cochainAddHom intCoeff L n φ).map_add ((f.f n).hom c) ((g.f n).hom c)

theorem dualMap_zero {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} :
    dualMap intCoeff (0 : K ⟶ L) = 0 := by
  have h := dualMap_add (0 : K ⟶ L) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

theorem dualMap_neg {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : K ⟶ L) :
    dualMap intCoeff (-f) = -dualMap intCoeff f := by
  have h := dualMap_add (-f) f
  rw [neg_add_cancel, dualMap_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem cohomologyHom_add {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f g : K ⟶ L) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (f + g) n =
      CohomologyLongExact.cohomologyHom f n + CohomologyLongExact.cohomologyHom g n := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_add]
  rfl

theorem cohomologyHom_zero {K L : CochainComplex AddCommGrpCat.{0} ℕ} (n : ℕ) :
    CohomologyLongExact.cohomologyHom (0 : K ⟶ L) n = 0 := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_zero]
  rfl

theorem cohomologyHom_neg {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (-f) n = -CohomologyLongExact.cohomologyHom f n := by
  have h := cohomologyHom_add (-f) f n
  rw [neg_add_cancel, cohomologyHom_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem cohomologyHom_id (K : CochainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (𝟙 K) n = AddMonoidHom.id _ := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_id]
  rfl

theorem cohomologyHom_comp_apply {K L M : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L)
    (g : L ⟶ M) (n : ℕ) (x : K.homology n) :
    CohomologyLongExact.cohomologyHom (f ≫ g) n x =
      CohomologyLongExact.cohomologyHom g n (CohomologyLongExact.cohomologyHom f n x) := by
  rw [CohomologyLongExact.cohomologyHom_comp]
  rfl

/-- The first projection `H^q((C(X, A) ⊞ C(X, B))^∨) → H^q(X, A)`. -/
abbrev pairFst (A B : Set X) (q : ℕ) : PairCohomology A B q →+ RelativeCohomology X A q :=
  CohomologyLongExact.cohomologyHom (dualMap intCoeff
    (Limits.biprod.inl : relativeComplex X A ⟶ relativeComplex X A ⊞ relativeComplex X B)) q

/-- The second projection `H^q((C(X, A) ⊞ C(X, B))^∨) → H^q(X, B)`. -/
abbrev pairSnd (A B : Set X) (q : ℕ) : PairCohomology A B q →+ RelativeCohomology X B q :=
  CohomologyLongExact.cohomologyHom (dualMap intCoeff
    (Limits.biprod.inr : relativeComplex X B ⟶ relativeComplex X A ⊞ relativeComplex X B)) q

/-- The first inclusion `H^q(X, A) → H^q((C(X, A) ⊞ C(X, B))^∨)`. -/
abbrev pairInl (A B : Set X) (q : ℕ) : RelativeCohomology X A q →+ PairCohomology A B q :=
  CohomologyLongExact.cohomologyHom (dualMap intCoeff
    (Limits.biprod.fst : relativeComplex X A ⊞ relativeComplex X B ⟶ relativeComplex X A)) q

/-- The second inclusion `H^q(X, B) → H^q((C(X, A) ⊞ C(X, B))^∨)`. -/
abbrev pairInr (A B : Set X) (q : ℕ) : RelativeCohomology X B q →+ PairCohomology A B q :=
  CohomologyLongExact.cohomologyHom (dualMap intCoeff
    (Limits.biprod.snd : relativeComplex X A ⊞ relativeComplex X B ⟶ relativeComplex X B)) q

theorem cohomologyHom_comp₃_apply {K L M N : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L)
    (g : L ⟶ M) (h : M ⟶ N) (n : ℕ) (x : K.homology n) :
    CohomologyLongExact.cohomologyHom h n (CohomologyLongExact.cohomologyHom g n
      (CohomologyLongExact.cohomologyHom f n x)) =
      CohomologyLongExact.cohomologyHom (f ≫ g ≫ h) n x := by
  rw [cohomologyHom_comp_apply, cohomologyHom_comp_apply]

theorem pairFst_pairInl (A B : Set X) (q : ℕ) (a : RelativeCohomology X A q) :
    pairFst A B q (pairInl A B q a) = a := by
  have hmor : dualMap intCoeff (Limits.biprod.fst : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X A) ≫ dualMap intCoeff Limits.biprod.inl = 𝟙 _ := by
    rw [← dualMap_comp, Limits.biprod.inl_fst, dualMap_id]
  refine ((cohomologyHom_comp_apply _ _ q a).symm.trans ?_)
  rw [hmor, cohomologyHom_id]
  rfl

theorem pairFst_pairInr (A B : Set X) (q : ℕ) (b : RelativeCohomology X B q) :
    pairFst A B q (pairInr A B q b) = 0 := by
  have hmor : dualMap intCoeff (Limits.biprod.snd : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X B) ≫ dualMap intCoeff Limits.biprod.inl = 0 := by
    rw [← dualMap_comp, Limits.biprod.inl_snd, dualMap_zero]
  refine ((cohomologyHom_comp_apply _ _ q b).symm.trans ?_)
  rw [hmor, cohomologyHom_zero]
  rfl

theorem pairSnd_pairInl (A B : Set X) (q : ℕ) (a : RelativeCohomology X A q) :
    pairSnd A B q (pairInl A B q a) = 0 := by
  have hmor : dualMap intCoeff (Limits.biprod.fst : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X A) ≫ dualMap intCoeff Limits.biprod.inr = 0 := by
    rw [← dualMap_comp, Limits.biprod.inr_fst, dualMap_zero]
  refine ((cohomologyHom_comp_apply _ _ q a).symm.trans ?_)
  rw [hmor, cohomologyHom_zero]
  rfl

theorem pairSnd_pairInr (A B : Set X) (q : ℕ) (b : RelativeCohomology X B q) :
    pairSnd A B q (pairInr A B q b) = b := by
  have hmor : dualMap intCoeff (Limits.biprod.snd : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X B) ≫ dualMap intCoeff Limits.biprod.inr = 𝟙 _ := by
    rw [← dualMap_comp, Limits.biprod.inr_snd, dualMap_id]
  refine ((cohomologyHom_comp_apply _ _ q b).symm.trans ?_)
  rw [hmor, cohomologyHom_id]
  rfl

theorem pairInl_add_pairInr (A B : Set X) (q : ℕ) (z : PairCohomology A B q) :
    pairInl A B q (pairFst A B q z) + pairInr A B q (pairSnd A B q z) = z := by
  have hmor : dualMap intCoeff (Limits.biprod.inl : relativeComplex X A ⟶
        relativeComplex X A ⊞ relativeComplex X B) ≫ dualMap intCoeff Limits.biprod.fst +
      dualMap intCoeff (Limits.biprod.inr : relativeComplex X B ⟶
        relativeComplex X A ⊞ relativeComplex X B) ≫ dualMap intCoeff Limits.biprod.snd = 𝟙 _ := by
    rw [← dualMap_comp, ← dualMap_comp, ← dualMap_add, Limits.biprod.total, dualMap_id]
  have hhom : (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.fst :
        relativeComplex X A ⊞ relativeComplex X B ⟶ relativeComplex X A)) q).comp
        (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inl :
          relativeComplex X A ⟶ relativeComplex X A ⊞ relativeComplex X B)) q) +
      (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.snd :
        relativeComplex X A ⊞ relativeComplex X B ⟶ relativeComplex X B)) q).comp
        (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inr :
          relativeComplex X B ⟶ relativeComplex X A ⊞ relativeComplex X B)) q) =
      AddMonoidHom.id _ := by
    rw [← CohomologyLongExact.cohomologyHom_comp, ← CohomologyLongExact.cohomologyHom_comp,
      ← cohomologyHom_add, hmor, cohomologyHom_id]
  exact DFunLike.congr_fun hhom z

theorem pair_ext {A B : Set X} {q : ℕ} {z z' : PairCohomology A B q}
    (h₁ : pairFst A B q z = pairFst A B q z') (h₂ : pairSnd A B q z = pairSnd A B q z') : z = z' := by
  rw [← pairInl_add_pairInr A B q z, ← pairInl_add_pairInr A B q z', h₁, h₂]

theorem pairFst_cohomologyMVLeft (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (q : ℕ)
    (φ : RelativeCohomology X (A ∪ B) q) :
    pairFst A B q (cohomologyMVLeft A B hA hB q φ) = cohomologyRestriction subset_union_left q φ := by
  have hmor : dualMap intCoeff (unionComparison A B) ≫
      dualMap intCoeff (Limits.biprod.desc (leftToSup A B) (rightToSup A B)) ≫
        dualMap intCoeff Limits.biprod.inl =
      dualMap intCoeff (restrictionChainMap (subset_union_left : A ⊆ A ∪ B)) := by
    rw [← dualMap_comp, ← dualMap_comp, Limits.biprod.inl_desc, ChainSubmodule.quotientMap_comp]
  exact (cohomologyHom_comp₃_apply _ _ _ q φ).trans
    (congrArg (fun F => CohomologyLongExact.cohomologyHom F q φ) hmor)

theorem pairSnd_cohomologyMVLeft (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (q : ℕ)
    (φ : RelativeCohomology X (A ∪ B) q) :
    pairSnd A B q (cohomologyMVLeft A B hA hB q φ) = cohomologyRestriction subset_union_right q φ := by
  have hmor : dualMap intCoeff (unionComparison A B) ≫
      dualMap intCoeff (Limits.biprod.desc (leftToSup A B) (rightToSup A B)) ≫
        dualMap intCoeff Limits.biprod.inr =
      dualMap intCoeff (restrictionChainMap (subset_union_right : B ⊆ A ∪ B)) := by
    rw [← dualMap_comp, ← dualMap_comp, Limits.biprod.inr_desc, ChainSubmodule.quotientMap_comp]
  exact (cohomologyHom_comp₃_apply _ _ _ q φ).trans
    (congrArg (fun F => CohomologyLongExact.cohomologyHom F q φ) hmor)

theorem cohomologyMVRight_pairInl (A B : Set X) (q : ℕ) (a : RelativeCohomology X A q) :
    cohomologyMVRight A B q (pairInl A B q a) = cohomologyRestriction inter_subset_left q a := by
  have hmor : dualMap intCoeff (Limits.biprod.fst : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X A) ≫
      dualMap intCoeff (Limits.biprod.lift (interToLeft A B) (-interToRight A B)) =
      dualMap intCoeff (restrictionChainMap (inter_subset_left : A ∩ B ⊆ A)) := by
    rw [← dualMap_comp, Limits.biprod.lift_fst]
  exact (cohomologyHom_comp_apply _ _ q a).symm.trans
    (congrArg (fun F => CohomologyLongExact.cohomologyHom F q a) hmor)

theorem cohomologyMVRight_pairInr (A B : Set X) (q : ℕ) (b : RelativeCohomology X B q) :
    cohomologyMVRight A B q (pairInr A B q b) = -cohomologyRestriction inter_subset_right q b := by
  have hmor : dualMap intCoeff (Limits.biprod.snd : relativeComplex X A ⊞ relativeComplex X B ⟶
      relativeComplex X B) ≫
      dualMap intCoeff (Limits.biprod.lift (interToLeft A B) (-interToRight A B)) =
      -dualMap intCoeff (restrictionChainMap (inter_subset_right : A ∩ B ⊆ B)) := by
    rw [← dualMap_comp, Limits.biprod.lift_snd, dualMap_neg]
  refine (cohomologyHom_comp_apply _ _ q b).symm.trans
    ((congrArg (fun F => CohomologyLongExact.cohomologyHom F q b) hmor).trans ?_)
  rw [cohomologyHom_neg]
  rfl

/-- The relative Mayer–Vietoris sequence of `(X; A, B)` in product form, exactness at the pair:
classes on `(X, A)` and `(X, B)` agreeing on `(X, A ∩ B)` come from `(X, A ∪ B)`. -/
theorem exists_of_restriction_eq (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (q : ℕ)
    (a : RelativeCohomology X A q) (b : RelativeCohomology X B q)
    (h : cohomologyRestriction inter_subset_left q a = cohomologyRestriction inter_subset_right q b) :
    ∃ φ : RelativeCohomology X (A ∪ B) q,
      cohomologyRestriction subset_union_left q φ = a ∧
        cohomologyRestriction subset_union_right q φ = b := by
  have hz : pairInl A B q a + pairInr A B q b ∈ AddMonoidHom.ker (cohomologyMVRight A B q) := by
    rw [AddMonoidHom.mem_ker, map_add, cohomologyMVRight_pairInl, cohomologyMVRight_pairInr, h,
      add_neg_cancel]
  rw [← cohomologyMV_exact_at_pair A B hA hB q] at hz
  obtain ⟨φ, hφ⟩ := hz
  refine ⟨φ, ?_, ?_⟩
  · rw [← pairFst_cohomologyMVLeft A B hA hB, hφ, map_add, pairFst_pairInl, pairFst_pairInr,
      add_zero]
  · rw [← pairSnd_cohomologyMVLeft A B hA hB, hφ, map_add, pairSnd_pairInl, pairSnd_pairInr,
      zero_add]

/-- Exactness at the intersection, in product form: the connecting map kills exactly the
differences of restrictions. -/
theorem cohomologyMVConnecting_eq_zero_iff (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (q : ℕ)
    (ψ : RelativeCohomology X (A ∩ B) q) :
    cohomologyMVConnecting A B hA hB q ψ = 0 ↔
      ∃ (a : RelativeCohomology X A q) (b : RelativeCohomology X B q),
        cohomologyRestriction inter_subset_left q a - cohomologyRestriction inter_subset_right q b = ψ := by
  rw [← AddMonoidHom.mem_ker, ← cohomologyMV_exact_at_inter A B hA hB q]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨pairFst A B q z, pairSnd A B q z, ?_⟩
    conv_rhs => rw [← pairInl_add_pairInr A B q z]
    rw [map_add, cohomologyMVRight_pairInl, cohomologyMVRight_pairInr, sub_eq_add_neg]
  · rintro ⟨a, b, rfl⟩
    refine ⟨pairInl A B q a + pairInr A B q b, ?_⟩
    rw [map_add, cohomologyMVRight_pairInl, cohomologyMVRight_pairInr, sub_eq_add_neg]

/-- Exactness at the union, in product form: a class of `(X, A ∪ B)` restricting to zero on
`(X, A)` and on `(X, B)` is a connecting image. -/
theorem mem_range_cohomologyMVConnecting_iff (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (q : ℕ)
    (φ : RelativeCohomology X (A ∪ B) (q + 1)) :
    (∃ ψ, cohomologyMVConnecting A B hA hB q ψ = φ) ↔
      cohomologyRestriction subset_union_left (q + 1) φ = 0 ∧
        cohomologyRestriction subset_union_right (q + 1) φ = 0 := by
  have h := cohomologyMV_exact_at_union A B hA hB q
  constructor
  · rintro ⟨ψ, rfl⟩
    have hk : cohomologyMVConnecting A B hA hB q ψ ∈
        AddMonoidHom.ker (cohomologyMVLeft A B hA hB (q + 1)) := h ▸ ⟨ψ, rfl⟩
    rw [AddMonoidHom.mem_ker] at hk
    rw [← pairFst_cohomologyMVLeft A B hA hB, ← pairSnd_cohomologyMVLeft A B hA hB, hk, map_zero,
      map_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    have hk : φ ∈ AddMonoidHom.ker (cohomologyMVLeft A B hA hB (q + 1)) := by
      rw [AddMonoidHom.mem_ker]
      apply pair_ext
      · rw [pairFst_cohomologyMVLeft, h₁, map_zero]
      · rw [pairSnd_cohomologyMVLeft, h₂, map_zero]
    rw [← h] at hk
    exact hk

/-- In degree zero, a class of `(X, A ∪ B)` restricting to zero on `(X, A)` and on `(X, B)` is
zero. -/
theorem eq_zero_of_restrictions_eq_zero (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : RelativeCohomology X (A ∪ B) 0)
    (h₁ : cohomologyRestriction subset_union_left 0 φ = 0)
    (h₂ : cohomologyRestriction subset_union_right 0 φ = 0) : φ = 0 := by
  have hinj : Function.Injective (cohomologyMVLeft A B hA hB 0) :=
    (CohomologyLongExact.cohomologyHom_f_zero_injective (dualRelativeChainSequence_shortExact A B)).comp
      (unionComparisonCohomologyEquiv A B hA hB 0).injective
  apply hinj
  rw [map_zero]
  apply pair_ext
  · rw [pairFst_cohomologyMVLeft, h₁, map_zero]
  · rw [pairSnd_cohomologyMVLeft, h₂, map_zero]

/-! ### Naturality of the relative connecting map -/

theorem supportedSubmodule_sup_mono {A A' B B' : Set X} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    supportedSubmodule A' ⊔ supportedSubmodule B' ≤ supportedSubmodule A ⊔ supportedSubmodule B :=
  ChainSubmodule.sup_le
    (ChainSubmodule.le_trans (supportedSubmodule_mono hA) (ChainSubmodule.le_sup_left _ _))
    (ChainSubmodule.le_trans (supportedSubmodule_mono hB) (ChainSubmodule.le_sup_right _ _))

/-- The map of relative Mayer–Vietoris chain sequences along `A' ⊆ A`, `B' ⊆ B`. -/
def relativeChainSequenceMap {A A' B B' : Set X} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    relativeChainSequence A' B' ⟶ relativeChainSequence A B where
  τ₁ := restrictionChainMap (inter_subset_inter hA hB)
  τ₂ := Limits.biprod.map (restrictionChainMap hA) (restrictionChainMap hB)
  τ₃ := ChainSubmodule.quotientMap (supportedSubmodule_sup_mono hA hB)
  comm₁₂ := by
    change restrictionChainMap (inter_subset_inter hA hB) ≫
        Limits.biprod.lift (interToLeft A B) (-interToRight A B) =
      Limits.biprod.lift (interToLeft A' B') (-interToRight A' B') ≫
        Limits.biprod.map (restrictionChainMap hA) (restrictionChainMap hB)
    apply Limits.biprod.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.biprod.map_fst, Limits.biprod.lift_fst_assoc,
        Limits.biprod.lift_fst, ChainSubmodule.quotientMap_comp, ChainSubmodule.quotientMap_comp]
    · rw [Category.assoc, Category.assoc, Limits.biprod.map_snd, Limits.biprod.lift_snd_assoc,
        Limits.biprod.lift_snd, Preadditive.neg_comp, Preadditive.comp_neg,
        ChainSubmodule.quotientMap_comp, ChainSubmodule.quotientMap_comp]
  comm₂₃ := by
    change Limits.biprod.map (restrictionChainMap hA) (restrictionChainMap hB) ≫
        Limits.biprod.desc (leftToSup A B) (rightToSup A B) =
      Limits.biprod.desc (leftToSup A' B') (rightToSup A' B') ≫
        ChainSubmodule.quotientMap (supportedSubmodule_sup_mono hA hB)
    apply Limits.biprod.hom_ext'
    · rw [Limits.biprod.inl_desc_assoc, Limits.biprod.inl_map_assoc, Limits.biprod.inl_desc,
        ChainSubmodule.quotientMap_comp, ChainSubmodule.quotientMap_comp]
    · rw [Limits.biprod.inr_desc_assoc, Limits.biprod.inr_map_assoc, Limits.biprod.inr_desc,
        ChainSubmodule.quotientMap_comp, ChainSubmodule.quotientMap_comp]

/-- The relative Mayer–Vietoris connecting map is natural for shrinking `A` and `B`. -/
theorem cohomologyMVConnecting_restriction {A A' B B' : Set X} (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hAo : IsOpen A) (hBo : IsOpen B) (hA'o : IsOpen A') (hB'o : IsOpen B') (q : ℕ)
    (φ : RelativeCohomology X (A ∩ B) q) :
    cohomologyMVConnecting A' B' hA'o hB'o q (cohomologyRestriction (inter_subset_inter hA hB) q φ) =
      cohomologyRestriction (union_subset_union hA hB) (q + 1)
        (cohomologyMVConnecting A B hAo hBo q φ) := by
  have hnat := DFunLike.congr_fun (CohomologyLongExact.connectingHom_naturality
    (dualRelativeChainSequence_shortExact A B)
    (dualShortComplexMap intCoeff (relativeChainSequenceMap hA hB))
    (dualRelativeChainSequence_shortExact A' B') q) φ
  have hmor : dualMap intCoeff (unionComparison A B) ≫
      dualMap intCoeff (ChainSubmodule.quotientMap (supportedSubmodule_sup_mono hA hB)) =
      dualMap intCoeff (restrictionChainMap (union_subset_union hA hB)) ≫
        dualMap intCoeff (unionComparison A' B') := by
    rw [← dualMap_comp, ← dualMap_comp, ChainSubmodule.quotientMap_comp,
      ChainSubmodule.quotientMap_comp]
  have hcomp : ∀ x : RelativeCohomology X (A ∪ B) (q + 1),
      unionComparisonCohomologyEquiv A' B' hA'o hB'o (q + 1)
        (cohomologyRestriction (union_subset_union hA hB) (q + 1) x) =
      CohomologyLongExact.cohomologyHom
        (dualMap intCoeff (ChainSubmodule.quotientMap (supportedSubmodule_sup_mono hA hB))) (q + 1)
        (unionComparisonCohomologyEquiv A B hAo hBo (q + 1) x) := by
    intro x
    rw [unionComparisonCohomologyEquiv_apply, unionComparisonCohomologyEquiv_apply]
    exact (cohomologyHom_comp_apply _ _ (q + 1) x).symm.trans
      ((congrArg (fun F => CohomologyLongExact.cohomologyHom F (q + 1) x) hmor.symm).trans
        (cohomologyHom_comp_apply _ _ (q + 1) x))
  apply (unionComparisonCohomologyEquiv A' B' hA'o hB'o (q + 1)).injective
  rw [hcomp]
  change unionComparisonCohomologyEquiv A' B' hA'o hB'o (q + 1)
      ((unionComparisonCohomologyEquiv A' B' hA'o hB'o (q + 1)).symm
        (CohomologyLongExact.connectingHom (dualRelativeChainSequence_shortExact A' B') q
          (cohomologyRestriction (inter_subset_inter hA hB) q φ))) =
    CohomologyLongExact.cohomologyHom
      (dualMap intCoeff (ChainSubmodule.quotientMap (supportedSubmodule_sup_mono hA hB))) (q + 1)
      (unionComparisonCohomologyEquiv A B hAo hBo (q + 1)
        ((unionComparisonCohomologyEquiv A B hAo hBo (q + 1)).symm
          (CohomologyLongExact.connectingHom (dualRelativeChainSequence_shortExact A B) q φ)))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact hnat.symm

end ProductForm

/-! ### The maps of the compact-support Mayer–Vietoris sequence -/

section MayerVietoris

variable {M : Type} [TopologicalSpace M]

/-- The extension `H^k_c(U) → H^k_c(M)` for an open `U ⊆ M`. -/
def extendCompactSupport {M : Type} [TopologicalSpace M] [T2Space M]
    (U : TopologicalSpace.Opens M) (k : ℕ) :
    CompactlySupportedCohomology U k →+ CompactlySupportedCohomology M k :=
  compactSupportMap (subtypeInclusion (U : Set M)) U.isOpen.isOpenEmbedding_subtypeVal k

/-- The inclusion `U ∩ V → U`. -/
def intersectionLeft {M : Type} [TopologicalSpace M] (U V : TopologicalSpace.Opens M) :
    C(↥(U ⊓ V), U) :=
  ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion `U ∩ V → V`. -/
def intersectionRight {M : Type} [TopologicalSpace M] (U V : TopologicalSpace.Opens M) :
    C(↥(U ⊓ V), V) :=
  ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem intersectionLeft_isOpenEmbedding {M : Type} [TopologicalSpace M]
    (U V : TopologicalSpace.Opens M) : IsOpenEmbedding (intersectionLeft U V) :=
  IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal

theorem intersectionRight_isOpenEmbedding {M : Type} [TopologicalSpace M]
    (U V : TopologicalSpace.Opens M) : IsOpenEmbedding (intersectionRight U V) :=
  IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal

/-- The first map of the compact-support Mayer–Vietoris sequence: the two extensions. -/
def compactSupportMVLeft {M : Type} [TopologicalSpace M] [T2Space M] (U V : TopologicalSpace.Opens M)
    (k : ℕ) : CompactlySupportedCohomology ↥(U ⊓ V) k →+
      (CompactlySupportedCohomology U k × CompactlySupportedCohomology V k) :=
  (compactSupportMap (intersectionLeft U V) (intersectionLeft_isOpenEmbedding U V) k).prod
    (compactSupportMap (intersectionRight U V) (intersectionRight_isOpenEmbedding U V) k)

/-- The second map of the compact-support Mayer–Vietoris sequence: the difference of the two
extensions. -/
def compactSupportMVRight {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (k : ℕ) :
    (CompactlySupportedCohomology U k × CompactlySupportedCohomology V k) →+
      CompactlySupportedCohomology M k :=
  (extendCompactSupport U k).coprod (-(extendCompactSupport V k))

/-! ### Compact supports inside an open subset -/

/-- A class of `H^k_c(X)` represented at `K` vanishes iff it restricts to zero at some larger
compact set. -/
theorem ofCompact_eq_zero_iff (X : Type) [TopologicalSpace X] (k : ℕ) (K : Compacts X)
    (φ : RelativeCohomology X (K : Set X)ᶜ k) :
    ofCompact X k K φ = 0 ↔ ∃ K' : Compacts X, ∃ h : K ≤ K', compactRestriction X k K K' h φ = 0 := by
  constructor
  · intro h
    rw [ofCompact_apply, DirectLimit.zero_def K] at h
    obtain ⟨K', hK, hK', heq⟩ := Quotient.exact h
    refine ⟨K', hK, ?_⟩
    change compactRestriction X k K K' hK φ = compactRestriction X k K K' hK' 0 at heq
    rw [heq, map_zero]
  · rintro ⟨K', h, h0⟩
    rw [← ofCompact_compactRestriction X k K K' h, h0, map_zero]

/-- The compact subset of an open `W ⊆ M` given by a compact `C ⊆ W` of `M`. -/
def compactsIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) :
    Compacts W :=
  ⟨Subtype.val ⁻¹' (C : Set M), (W.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
    (by rw [Subtype.range_coe]; exact hC)).mpr C.isCompact⟩

theorem coe_compactsIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) :
    ((compactsIn W C hC : Compacts W) : Set W) = Subtype.val ⁻¹' (C : Set M) := rfl

theorem image_compactsIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) :
    Subtype.val '' ((compactsIn W C hC : Compacts W) : Set W) = C := by
  rw [coe_compactsIn, image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hC)]

theorem mapsTo_compactsIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) :
    MapsTo (subtypeInclusion (W : Set M)) ((compactsIn W C hC : Compacts W) : Set W)ᶜ (C : Set M)ᶜ :=
  fun _ hx h => hx h

variable [T2Space M]

/-- The excision isomorphism `H^k(M, M ∖ C) ≅ H^k(W, W ∖ C)` for a compact `C ⊆ W`. -/
def pullIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) (k : ℕ) :
    RelativeCohomology M (C : Set M)ᶜ k ≃+ RelativeCohomology W ((compactsIn W C hC : Compacts W) : Set W)ᶜ k :=
  AddEquiv.ofBijective (relativeCohomologyMap (subtypeInclusion (W : Set M)) (mapsTo_compactsIn W C hC) k)
    (relCohomologyMap_bijective_of_isOpenEmbedding _ W.isOpen.isOpenEmbedding_subtypeVal
      (image_compactsIn W C hC) C.isCompact.isClosed _ k)

/-- The class in `H^k_c(W)` of a class of `H^k(M, M ∖ C)`, `C ⊆ W` compact. -/
def ofCompactIn (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W) (k : ℕ) :
    RelativeCohomology M (C : Set M)ᶜ k →+ CompactlySupportedCohomology W k :=
  (ofCompact W k (compactsIn W C hC)).comp (pullIn W C hC k).toAddMonoidHom

theorem ofCompactIn_apply (W : TopologicalSpace.Opens M) (C : Compacts M) (hC : (C : Set M) ⊆ W)
    (k : ℕ) (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    ofCompactIn W C hC k φ = ofCompact W k (compactsIn W C hC)
      (relativeCohomologyMap (subtypeInclusion (W : Set M)) (mapsTo_compactsIn W C hC) k φ) := rfl

/-- Every class of `H^k_c(W)` comes from some `H^k(M, M ∖ C)`, `C ⊆ W` compact. -/
theorem exists_ofCompactIn_eq (W : TopologicalSpace.Opens M) (k : ℕ)
    (x : CompactlySupportedCohomology W k) :
    ∃ (C : Compacts M) (hC : (C : Set M) ⊆ W) (φ : RelativeCohomology M (C : Set M)ᶜ k),
      ofCompactIn W C hC k φ = x := by
  obtain ⟨J, ψ, rfl⟩ := exists_ofCompact_eq W k x
  set C : Compacts M := J.map Subtype.val continuous_subtype_val
  have hC : (C : Set M) ⊆ W := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hJ : compactsIn W C hC = J := by
    apply Compacts.ext
    rw [coe_compactsIn]
    exact preimage_image_eq _ Subtype.val_injective
  revert ψ
  rw [← hJ]
  intro ψ
  obtain ⟨φ, rfl⟩ := (pullIn W C hC k).surjective ψ
  exact ⟨C, hC, φ, rfl⟩

/-- The extension of `[φ at C]` from `W` to `M` is `[φ at C]`. -/
theorem extendCompactSupport_ofCompactIn (W : TopologicalSpace.Opens M) (C : Compacts M)
    (hC : (C : Set M) ⊆ W) (k : ℕ) (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    extendCompactSupport W k (ofCompactIn W C hC k φ) = ofCompact M k C φ :=
  compactSupportMap_ofCompact (subtypeInclusion (W : Set M)) W.isOpen.isOpenEmbedding_subtypeVal
    (compactsIn W C hC) C (image_compactsIn W C hC) (mapsTo_compactsIn W C hC) k φ

/-- The extension along an inclusion `W₁ → W₂` of open subsets carries `[φ at C]` to
`[φ at C]`. -/
theorem compactSupportMap_ofCompactIn {W₁ W₂ : TopologicalSpace.Opens M} (i : C(W₁, W₂))
    (hi : IsOpenEmbedding i) (hval : ∀ x, (i x : M) = x) (C : Compacts M)
    (hC₁ : (C : Set M) ⊆ W₁) (hC₂ : (C : Set M) ⊆ W₂) (k : ℕ)
    (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    compactSupportMap i hi k (ofCompactIn W₁ C hC₁ k φ) = ofCompactIn W₂ C hC₂ k φ := by
  have hcomp : (subtypeInclusion (W₂ : Set M)).comp i = subtypeInclusion (W₁ : Set M) := by
    ext x
    exact hval x
  have himg : i '' ((compactsIn W₁ C hC₁ : Compacts W₁) : Set W₁) = (compactsIn W₂ C hC₂ : Compacts W₂) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ((i x : W₂) : M) ∈ (C : Set M)
      rw [hval]
      exact hx
    · intro hy
      have hy' : (y : M) ∈ (W₁ : Set M) := hC₁ hy
      refine ⟨⟨y, hy'⟩, hy, ?_⟩
      apply Subtype.ext
      exact hval _
  have hmap : MapsTo i ((compactsIn W₁ C hC₁ : Compacts W₁) : Set W₁)ᶜ
      ((compactsIn W₂ C hC₂ : Compacts W₂) : Set W₂)ᶜ := by
    rw [← himg]
    exact mapsTo_compl_image hi.injective _
  have e : relativeCohomologyMap (subtypeInclusion (W₁ : Set M)) (mapsTo_compactsIn W₁ C hC₁) k φ =
      relativeCohomologyMap i hmap k (relativeCohomologyMap (subtypeInclusion (W₂ : Set M))
        (mapsTo_compactsIn W₂ C hC₂) k φ) := by
    rw [relCohomologyMap_comp_apply i _ hmap (mapsTo_compactsIn W₂ C hC₂)
      (fun x hx => mapsTo_compactsIn W₂ C hC₂ (hmap hx))]
    exact DFunLike.congr_fun (relCohomologyMap_congr hcomp.symm _ _ k) φ
  rw [ofCompactIn_apply, ofCompactIn_apply, e]
  exact compactSupportMap_ofCompact i hi _ _ himg hmap k _

/-- Enlarging the support does not change the class. -/
theorem ofCompactIn_restriction (W : TopologicalSpace.Opens M) {C C' : Compacts M} (h : C ≤ C')
    (hC : (C : Set M) ⊆ W) (hC' : (C' : Set M) ⊆ W) (k : ℕ)
    (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    ofCompactIn W C' hC' k (cohomologyRestriction (compl_subset_compl.mpr h) k φ) =
      ofCompactIn W C hC k φ := by
  have hJ : compactsIn W C hC ≤ compactsIn W C' hC' := fun _ hx => h hx
  rw [ofCompactIn_apply, ofCompactIn_apply, ← ofCompact_compactRestriction W k _ _ hJ]
  congr 1
  exact (cohomologyRestriction_relCohomologyMap _ _ _ _ _ k φ).symm

/-- A class `[φ at C]` of `H^k_c(W)` vanishes iff `φ` restricts to zero at some larger compact
`C' ⊆ W`. -/
theorem ofCompactIn_eq_zero_iff (W : TopologicalSpace.Opens M) (C : Compacts M)
    (hC : (C : Set M) ⊆ W) (k : ℕ) (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    ofCompactIn W C hC k φ = 0 ↔ ∃ (C' : Compacts M) (h : C ≤ C') (_ : (C' : Set M) ⊆ W),
      cohomologyRestriction (compl_subset_compl.mpr h) k φ = 0 := by
  constructor
  · intro h0
    rw [ofCompactIn_apply, ofCompact_eq_zero_iff] at h0
    obtain ⟨J', hJ', h0⟩ := h0
    set C' : Compacts M := J'.map Subtype.val continuous_subtype_val
    have hC' : (C' : Set M) ⊆ W := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hCC' : C ≤ C' := fun x hx => ⟨⟨x, hC hx⟩, hJ' hx, rfl⟩
    have hJ'eq : compactsIn W C' hC' = J' := by
      apply Compacts.ext
      rw [coe_compactsIn]
      exact preimage_image_eq _ Subtype.val_injective
    have key : ∀ (J'' : Compacts W) (hJ'' : compactsIn W C hC ≤ J''), J'' = J' →
        compactRestriction W k _ J'' hJ''
          (relativeCohomologyMap (subtypeInclusion (W : Set M)) (mapsTo_compactsIn W C hC) k φ) = 0 := by
      rintro J'' hJ'' rfl
      exact h0
    have h1 := key (compactsIn W C' hC') (fun _ hx => hCC' hx) hJ'eq
    refine ⟨C', hCC', hC', (pullIn W C' hC' k).injective ?_⟩
    rw [map_zero, ← h1]
    exact (cohomologyRestriction_relCohomologyMap _ _ _ _ _ k φ).symm
  · rintro ⟨C', h, hC', h0⟩
    rw [← ofCompactIn_restriction W h hC hC' k φ, h0, map_zero]

/-! ### The connecting map -/

/-- A compact subset of `U ∪ V = M` is the union of compact subsets of `U` and of `V`. -/
theorem exists_compacts_decomposition (U V : TopologicalSpace.Opens M)
    (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (C : Compacts M) :
    ∃ K L : Compacts M, (K : Set M) ⊆ U ∧ (L : Set M) ⊆ V ∧ K ⊔ L = C := by
  obtain ⟨K, L, hK, hL, hKU, hLV, hC⟩ :=
    C.isCompact.binary_compact_cover U.isOpen V.isOpen (by rw [hcover]; exact subset_univ _)
  exact ⟨⟨K, hK⟩, ⟨L, hL⟩, hKU, hLV, Compacts.ext hC.symm⟩

theorem inf_subset_inf_opens (U V : TopologicalSpace.Opens M) {K L : Compacts M}
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) :
    ((K ⊓ L : Compacts M) : Set M) ⊆ ((U ⊓ V : TopologicalSpace.Opens M) : Set M) :=
  fun _ hx => ⟨hKU hx.1, hLV hx.2⟩

/-- The connecting map at the supports `K ⊆ U`, `L ⊆ V`: the relative Mayer–Vietoris connecting
map of `(M; M ∖ K, M ∖ L)` followed by excision into `U ∩ V`. -/
def connectingComponent (U V : TopologicalSpace.Opens M) (K L : Compacts M)
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) (k : ℕ) :
    RelativeCohomology M ((K : Set M)ᶜ ∩ (L : Set M)ᶜ) k →+
      CompactlySupportedCohomology ↥(U ⊓ V) (k + 1) :=
  ((ofCompactIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) (k + 1)).comp
    (cohomologyRestriction (compl_inter (K : Set M) L).subset (k + 1))).comp
    (cohomologyMVConnecting (K : Set M)ᶜ (L : Set M)ᶜ K.isCompact.isClosed.isOpen_compl
      L.isCompact.isClosed.isOpen_compl k)

theorem connectingComponent_apply (U V : TopologicalSpace.Opens M) (K L : Compacts M)
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) (k : ℕ)
    (φ : RelativeCohomology M ((K : Set M)ᶜ ∩ (L : Set M)ᶜ) k) :
    connectingComponent U V K L hKU hLV k φ =
      ofCompactIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) (k + 1)
        (cohomologyRestriction (compl_inter (K : Set M) L).subset (k + 1)
          (cohomologyMVConnecting (K : Set M)ᶜ (L : Set M)ᶜ K.isCompact.isClosed.isOpen_compl
            L.isCompact.isClosed.isOpen_compl k φ)) := rfl

/-- The connecting maps at finite supports are compatible with enlarging the supports. -/
theorem connectingComponent_mono (U V : TopologicalSpace.Opens M) {K K' L L' : Compacts M}
    (hK : K ≤ K') (hL : L ≤ L') (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V)
    (hK'U : (K' : Set M) ⊆ U) (hL'V : (L' : Set M) ⊆ V) (k : ℕ)
    (φ : RelativeCohomology M ((K : Set M)ᶜ ∩ (L : Set M)ᶜ) k) :
    connectingComponent U V K' L' hK'U hL'V k
        (cohomologyRestriction (inter_subset_inter (compl_subset_compl.mpr hK)
          (compl_subset_compl.mpr hL)) k φ) =
      connectingComponent U V K L hKU hLV k φ := by
  rw [connectingComponent_apply, connectingComponent_apply,
    cohomologyMVConnecting_restriction (compl_subset_compl.mpr hK) (compl_subset_compl.mpr hL),
    cohomologyRestriction_trans,
    ← ofCompactIn_restriction (U ⊓ V) (inf_le_inf hK hL) (inf_subset_inf_opens U V hKU hLV)
      (inf_subset_inf_opens U V hK'U hL'V), cohomologyRestriction_trans]

/-- A chosen decomposition of a compact set of `M = U ∪ V`. -/
theorem decomposition_spec (U V : TopologicalSpace.Opens M)
    (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (C : Compacts M) :
    ((exists_compacts_decomposition U V hcover C).choose : Set M) ⊆ U ∧
      ((exists_compacts_decomposition U V hcover C).choose_spec.choose : Set M) ⊆ V ∧
      (exists_compacts_decomposition U V hcover C).choose ⊔
        (exists_compacts_decomposition U V hcover C).choose_spec.choose = C :=
  (exists_compacts_decomposition U V hcover C).choose_spec.choose_spec

omit [T2Space M] in
theorem compl_inter_subset_of_sup_eq {K L C : Compacts M} (h : K ⊔ L = C) :
    (K : Set M)ᶜ ∩ (L : Set M)ᶜ ⊆ (C : Set M)ᶜ := by
  rw [← h, Compacts.coe_sup, compl_union]

/-- The connecting map at a compact `C ⊆ M`, through a chosen decomposition `C = K ∪ L`. -/
def connectingAt (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ)
    (k : ℕ) (C : Compacts M) :
    RelativeCohomology M (C : Set M)ᶜ k →+ CompactlySupportedCohomology ↥(U ⊓ V) (k + 1) :=
  (connectingComponent U V _ _ (decomposition_spec U V hcover C).1
      (decomposition_spec U V hcover C).2.1 k).comp
    (cohomologyRestriction (compl_inter_subset_of_sup_eq (decomposition_spec U V hcover C).2.2) k)

/-- The connecting map at `C` may be computed with any decomposition `C = K ∪ L`. -/
theorem connectingAt_eq (U V : TopologicalSpace.Opens M)
    (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) (C K L : Compacts M)
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) (hKL : K ⊔ L = C)
    (ψ : RelativeCohomology M (C : Set M)ᶜ k) :
    connectingAt U V hcover k C ψ =
      connectingComponent U V K L hKU hLV k
        (cohomologyRestriction (compl_inter_subset_of_sup_eq hKL) k ψ) := by
  obtain ⟨hK₀, hL₀, hKL₀⟩ := decomposition_spec U V hcover C
  set K₀ := (exists_compacts_decomposition U V hcover C).choose
  set L₀ := (exists_compacts_decomposition U V hcover C).choose_spec.choose
  have hK₁ : ((K ⊔ K₀ : Compacts M) : Set M) ⊆ U := by
    rw [Compacts.coe_sup]
    exact union_subset hKU hK₀
  have hL₁ : ((L ⊔ L₀ : Compacts M) : Set M) ⊆ V := by
    rw [Compacts.coe_sup]
    exact union_subset hLV hL₀
  have hKL₁ : (K ⊔ K₀) ⊔ (L ⊔ L₀) = C := by
    rw [sup_sup_sup_comm, hKL]
    exact (congrArg (C ⊔ ·) hKL₀).trans (sup_idem C)
  change connectingComponent U V K₀ L₀ hK₀ hL₀ k
      (cohomologyRestriction (compl_inter_subset_of_sup_eq hKL₀) k ψ) = _
  rw [← connectingComponent_mono U V (le_sup_right : K₀ ≤ K ⊔ K₀) (le_sup_right : L₀ ≤ L ⊔ L₀)
      hK₀ hL₀ hK₁ hL₁, ← connectingComponent_mono U V (le_sup_left : K ≤ K ⊔ K₀)
      (le_sup_left : L ≤ L ⊔ L₀) hKU hLV hK₁ hL₁, cohomologyRestriction_trans,
    cohomologyRestriction_trans]

theorem connectingAt_compat (U V : TopologicalSpace.Opens M)
    (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) (C C' : Compacts M) (h : C ≤ C')
    (ψ : RelativeCohomology M (C : Set M)ᶜ k) :
    connectingAt U V hcover k C ψ = connectingAt U V hcover k C' (compactRestriction M k C C' h ψ) := by
  obtain ⟨hK₀, hL₀, hKL₀⟩ := decomposition_spec U V hcover C
  obtain ⟨hK', hL', hKL'⟩ := decomposition_spec U V hcover C'
  set K₀ := (exists_compacts_decomposition U V hcover C).choose
  set L₀ := (exists_compacts_decomposition U V hcover C).choose_spec.choose
  set K' := (exists_compacts_decomposition U V hcover C').choose
  set L' := (exists_compacts_decomposition U V hcover C').choose_spec.choose
  have hK₁ : ((K₀ ⊔ K' : Compacts M) : Set M) ⊆ U := by
    rw [Compacts.coe_sup]
    exact union_subset hK₀ hK'
  have hL₁ : ((L₀ ⊔ L' : Compacts M) : Set M) ⊆ V := by
    rw [Compacts.coe_sup]
    exact union_subset hL₀ hL'
  have hKL₁ : (K₀ ⊔ K') ⊔ (L₀ ⊔ L') = C' := by
    rw [sup_sup_sup_comm]
    have e₁ : K₀ ⊔ L₀ = C := hKL₀
    have e₂ : K' ⊔ L' = C' := hKL'
    rw [e₁, e₂]
    exact sup_eq_right.mpr h
  rw [connectingAt_eq U V hcover k C' _ _ hK₁ hL₁ hKL₁]
  change connectingComponent U V K₀ L₀ hK₀ hL₀ k
      (cohomologyRestriction (compl_inter_subset_of_sup_eq hKL₀) k ψ) = _
  rw [← connectingComponent_mono U V (le_sup_left : K₀ ≤ K₀ ⊔ K') (le_sup_left : L₀ ≤ L₀ ⊔ L')
      hK₀ hL₀ hK₁ hL₁, cohomologyRestriction_trans]
  change _ = connectingComponent U V _ _ hK₁ hL₁ k (cohomologyRestriction _ k
    (cohomologyRestriction (compl_subset_compl.mpr h) k ψ))
  rw [cohomologyRestriction_trans]

/-- **The connecting map** `δ : H^k_c(M) → H^{k+1}_c(U ∩ V)` of the compact-support
Mayer–Vietoris sequence. -/
def compactSupportConnecting {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) :
    CompactlySupportedCohomology M k →+ CompactlySupportedCohomology ↥(U ⊓ V) (k + 1) :=
  AddMonoidHom.mk'
    (DirectLimit.lift (compactRestriction M k) (fun C => connectingAt U V hcover k C)
      (fun C C' h ψ => connectingAt_compat U V hcover k C C' h ψ))
    (DirectLimit.lift_add (f := compactRestriction M k) (fun C => connectingAt U V hcover k C) _)

theorem compactSupportConnecting_ofCompact_eq (U V : TopologicalSpace.Opens M)
    (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) (C : Compacts M)
    (ψ : RelativeCohomology M (C : Set M)ᶜ k) :
    compactSupportConnecting U V hcover k (ofCompact M k C ψ) = connectingAt U V hcover k C ψ := rfl

/-- The connecting map on representatives at supports `K ⊆ U`, `L ⊆ V`. -/
theorem compactSupportConnecting_ofCompact {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ)
    (K L : TopologicalSpace.Compacts M) (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V)
    (J : TopologicalSpace.Compacts ↥(U ⊓ V))
    (hJ : Subtype.val '' (J : Set ↥(U ⊓ V)) = (K : Set M) ∩ (L : Set M))
    (hmap : MapsTo (subtypeInclusion (↑(U ⊓ V) : Set M)) (J : Set ↥(U ⊓ V))ᶜ
      ((K : Set M)ᶜ ∪ (L : Set M)ᶜ)) (k : ℕ)
    (φ : RelativeCohomology M ((K : Set M)ᶜ ∩ (L : Set M)ᶜ) k) :
    compactSupportConnecting U V hcover k (ofCompact M k (K ⊔ L)
        (cohomologyRestriction (Set.compl_union (K : Set M) (L : Set M)).subset k φ)) =
      ofCompact ↥(U ⊓ V) (k + 1) J (relativeCohomologyMap (subtypeInclusion (↑(U ⊓ V) : Set M)) hmap
        (k + 1) (cohomologyMVConnecting (K : Set M)ᶜ (L : Set M)ᶜ K.isCompact.isClosed.isOpen_compl
          L.isCompact.isClosed.isOpen_compl k φ)) := by
  rw [compactSupportConnecting_ofCompact_eq, connectingAt_eq U V hcover k (K ⊔ L) K L hKU hLV rfl,
    cohomologyRestriction_trans, cohomologyRestriction_refl, AddMonoidHom.id_apply,
    connectingComponent_apply, ofCompactIn_apply]
  have hJeq : compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) = J := by
    apply Compacts.ext
    rw [coe_compactsIn, Compacts.coe_inf, ← hJ]
    exact preimage_image_eq _ Subtype.val_injective
  subst hJeq
  congr 1
  rw [← cohomologyRestriction_relCohomologyMap (subtypeInclusion _) (subset_refl _)
    (compl_inter (K : Set M) L).subset _ hmap (k + 1), cohomologyRestriction_refl]
  rfl

/-! ### Exactness -/

theorem extendCompactSupport_intersectionLeft (U V : TopologicalSpace.Opens M) (k : ℕ)
    (x : CompactlySupportedCohomology ↥(U ⊓ V) k) :
    extendCompactSupport U k (compactSupportMap (intersectionLeft U V)
      (intersectionLeft_isOpenEmbedding U V) k x) = extendCompactSupport (U ⊓ V) k x := by
  exact (compactSupportMap_comp (intersectionLeft U V) (subtypeInclusion (U : Set M))
    (intersectionLeft_isOpenEmbedding U V) U.isOpen.isOpenEmbedding_subtypeVal k x).symm.trans
    (DFunLike.congr_fun (compactSupportMap_congr (by ext; rfl) _ _ k) x)

theorem extendCompactSupport_intersectionRight (U V : TopologicalSpace.Opens M) (k : ℕ)
    (x : CompactlySupportedCohomology ↥(U ⊓ V) k) :
    extendCompactSupport V k (compactSupportMap (intersectionRight U V)
      (intersectionRight_isOpenEmbedding U V) k x) = extendCompactSupport (U ⊓ V) k x := by
  exact (compactSupportMap_comp (intersectionRight U V) (subtypeInclusion (V : Set M))
    (intersectionRight_isOpenEmbedding U V) V.isOpen.isOpenEmbedding_subtypeVal k x).symm.trans
    (DFunLike.congr_fun (compactSupportMap_congr (by ext; rfl) _ _ k) x)

theorem intersectionLeft_ofCompactIn (U V : TopologicalSpace.Opens M) (C : Compacts M)
    (hC : (C : Set M) ⊆ ((U ⊓ V : TopologicalSpace.Opens M) : Set M)) (k : ℕ)
    (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    compactSupportMap (intersectionLeft U V) (intersectionLeft_isOpenEmbedding U V) k
      (ofCompactIn (U ⊓ V) C hC k φ) = ofCompactIn U C (hC.trans inter_subset_left) k φ :=
  compactSupportMap_ofCompactIn _ _ (fun _ => rfl) C hC _ k φ

theorem intersectionRight_ofCompactIn (U V : TopologicalSpace.Opens M) (C : Compacts M)
    (hC : (C : Set M) ⊆ ((U ⊓ V : TopologicalSpace.Opens M) : Set M)) (k : ℕ)
    (φ : RelativeCohomology M (C : Set M)ᶜ k) :
    compactSupportMap (intersectionRight U V) (intersectionRight_isOpenEmbedding U V) k
      (ofCompactIn (U ⊓ V) C hC k φ) = ofCompactIn V C (hC.trans inter_subset_right) k φ :=
  compactSupportMap_ofCompactIn _ _ (fun _ => rfl) C hC _ k φ

omit [T2Space M] in
theorem compactRestriction_eq (X : Type) [TopologicalSpace X] (k : ℕ) (K K' : Compacts X)
    (h : K ≤ K') (φ : RelativeCohomology X (K : Set X)ᶜ k) :
    compactRestriction X k K K' h φ = cohomologyRestriction (compl_subset_compl.mpr h) k φ := rfl

omit [T2Space M] in
/-- A difference of two compactly supported classes, represented at the union of the supports. -/
theorem ofCompact_sub_ofCompact (k : ℕ) (K L : Compacts M) (α : RelativeCohomology M (K : Set M)ᶜ k)
    (β : RelativeCohomology M (L : Set M)ᶜ k) :
    ofCompact M k K α - ofCompact M k L β = ofCompact M k (K ⊔ L)
      (cohomologyRestriction (compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ L)) k α -
        cohomologyRestriction (compl_subset_compl.mpr (le_sup_right : L ≤ K ⊔ L)) k β) := by
  rw [map_sub, ← ofCompact_compactRestriction M k K (K ⊔ L) le_sup_left,
    ← ofCompact_compactRestriction M k L (K ⊔ L) le_sup_right]
  rfl

/-- **Exactness at `H^k_c(U) ⊕ H^k_c(V)`.** -/
theorem compactSupport_exact_at_pair {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) :
    Function.Exact (compactSupportMVLeft U V k) (compactSupportMVRight U V k) := by
  rintro ⟨a, b⟩
  constructor
  · intro h
    obtain ⟨K, hKU, α, rfl⟩ := exists_ofCompactIn_eq U k a
    obtain ⟨L, hLV, β, rfl⟩ := exists_ofCompactIn_eq V k b
    have h' : ofCompact M k K α - ofCompact M k L β = 0 := by
      rw [← extendCompactSupport_ofCompactIn U K hKU k α,
        ← extendCompactSupport_ofCompactIn V L hLV k β]
      rw [compactSupportMVRight, AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply] at h
      rw [sub_eq_add_neg]
      exact h
    rw [ofCompact_sub_ofCompact, ofCompact_eq_zero_iff] at h'
    obtain ⟨C, hC, h0⟩ := h'
    obtain ⟨K₁, L₁, hK₁U, hL₁V, hKL₁⟩ := exists_compacts_decomposition U V hcover C
    have hK₂U : ((K ⊔ K₁ : Compacts M) : Set M) ⊆ U := by
      rw [Compacts.coe_sup]; exact union_subset hKU hK₁U
    have hL₂V : ((L ⊔ L₁ : Compacts M) : Set M) ⊆ V := by
      rw [Compacts.coe_sup]; exact union_subset hLV hL₁V
    have hKL₂ : (K ⊔ K₁) ⊔ (L ⊔ L₁) = C := by
      rw [sup_sup_sup_comm, hKL₁]
      exact sup_eq_right.mpr hC
    set α₂ := cohomologyRestriction (compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ K₁)) k α
    set β₂ := cohomologyRestriction (compl_subset_compl.mpr (le_sup_left : L ≤ L ⊔ L₁)) k β
    have hagree : cohomologyRestriction inter_subset_left k α₂ =
        cohomologyRestriction inter_subset_right k β₂ := by
      rw [compactRestriction_eq] at h0
      have h1 := congrArg (cohomologyRestriction (compl_inter_subset_of_sup_eq hKL₂) k) h0
      rw [map_zero, map_sub, map_sub, cohomologyRestriction_trans, cohomologyRestriction_trans,
        cohomologyRestriction_trans, cohomologyRestriction_trans, sub_eq_zero] at h1
      rw [cohomologyRestriction_trans, cohomologyRestriction_trans]
      exact h1
    obtain ⟨φ, hφα, hφβ⟩ := exists_of_restriction_eq _ _ (K ⊔ K₁).isCompact.isClosed.isOpen_compl
      (L ⊔ L₁).isCompact.isClosed.isOpen_compl k α₂ β₂ hagree
    have hD : (((K ⊔ K₁) ⊓ (L ⊔ L₁) : Compacts M) : Set M) ⊆ ((U ⊓ V : TopologicalSpace.Opens M) : Set M) :=
      inf_subset_inf_opens U V hK₂U hL₂V
    refine ⟨ofCompactIn (U ⊓ V) ((K ⊔ K₁) ⊓ (L ⊔ L₁)) hD k
      (cohomologyRestriction (compl_inter _ _).subset k φ), ?_⟩
    change (compactSupportMap (intersectionLeft U V) _ k _,
      compactSupportMap (intersectionRight U V) _ k _) = (ofCompactIn U K hKU k α, ofCompactIn V L hLV k β)
    rw [intersectionLeft_ofCompactIn, intersectionRight_ofCompactIn]
    congr 1
    · rw [← ofCompactIn_restriction U (inf_le_left : (K ⊔ K₁) ⊓ (L ⊔ L₁) ≤ K ⊔ K₁) _ hK₂U,
        ← ofCompactIn_restriction U (le_sup_left : K ≤ K ⊔ K₁) hKU hK₂U, cohomologyRestriction_trans]
      exact congrArg _ hφα
    · rw [← ofCompactIn_restriction V (inf_le_right : (K ⊔ K₁) ⊓ (L ⊔ L₁) ≤ L ⊔ L₁) _ hL₂V,
        ← ofCompactIn_restriction V (le_sup_left : L ≤ L ⊔ L₁) hLV hL₂V, cohomologyRestriction_trans]
      exact congrArg _ hφβ
  · rintro ⟨x, hx⟩
    rw [← hx, compactSupportMVRight, compactSupportMVLeft, AddMonoidHom.coprod_apply,
      AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, extendCompactSupport_intersectionLeft,
      extendCompactSupport_intersectionRight, add_neg_cancel]

/-- **Exactness at `H^k_c(M)`.** -/
theorem compactSupport_exact_at_ambient {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) :
    Function.Exact (compactSupportMVRight U V k) (compactSupportConnecting U V hcover k) := by
  intro z
  constructor
  · intro h
    obtain ⟨C, ψ, rfl⟩ := exists_ofCompact_eq M k z
    obtain ⟨K, L, hKU, hLV, hKL⟩ := exists_compacts_decomposition U V hcover C
    rw [compactSupportConnecting_ofCompact_eq, connectingAt_eq U V hcover k C K L hKU hLV hKL,
      connectingComponent_apply, ofCompactIn_eq_zero_iff] at h
    obtain ⟨D, hD, hDUV, h0⟩ := h
    have hDU : (D : Set M) ⊆ U := hDUV.trans inter_subset_left
    have hDV : (D : Set M) ⊆ V := hDUV.trans inter_subset_right
    have hK'U : ((K ⊔ D : Compacts M) : Set M) ⊆ U := by
      rw [Compacts.coe_sup]; exact union_subset hKU hDU
    have hL'V : ((L ⊔ D : Compacts M) : Set M) ⊆ V := by
      rw [Compacts.coe_sup]; exact union_subset hLV hDV
    set φ := cohomologyRestriction (compl_inter_subset_of_sup_eq hKL) k ψ
    set φ' := cohomologyRestriction (inter_subset_inter
      (compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ D))
      (compl_subset_compl.mpr (le_sup_left : L ≤ L ⊔ D))) k φ
    have hδ : cohomologyMVConnecting _ _ (K ⊔ D).isCompact.isClosed.isOpen_compl
        (L ⊔ D).isCompact.isClosed.isOpen_compl k φ' = 0 := by
      rw [cohomologyMVConnecting_restriction (compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ D))
        (compl_subset_compl.mpr (le_sup_left : L ≤ L ⊔ D))]
      have hsub : ((K ⊔ D : Compacts M) : Set M)ᶜ ∪ ((L ⊔ D : Compacts M) : Set M)ᶜ ⊆ (D : Set M)ᶜ := by
        rw [Compacts.coe_sup, Compacts.coe_sup]
        exact union_subset (compl_subset_compl.mpr subset_union_right)
          (compl_subset_compl.mpr subset_union_right)
      have h1 := congrArg (cohomologyRestriction hsub (k + 1)) h0
      rw [map_zero, cohomologyRestriction_trans, cohomologyRestriction_trans] at h1
      exact h1
    obtain ⟨α, β, hαβ⟩ := (cohomologyMVConnecting_eq_zero_iff _ _ _ _ k φ').mp hδ
    refine ⟨(ofCompactIn U (K ⊔ D) hK'U k α, ofCompactIn V (L ⊔ D) hL'V k β), ?_⟩
    have hKL' : (K ⊔ D) ⊔ (L ⊔ D) = C ⊔ D := by
      rw [sup_sup_sup_comm, hKL, sup_idem]
    rw [compactSupportMVRight, AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply,
      extendCompactSupport_ofCompactIn, extendCompactSupport_ofCompactIn, ← sub_eq_add_neg,
      ofCompact_sub_ofCompact, ← ofCompact_compactRestriction M k C ((K ⊔ D) ⊔ (L ⊔ D))
        (hKL' ▸ le_sup_left)]
    congr 1
    have hsub2 : (((K ⊔ D) ⊔ (L ⊔ D) : Compacts M) : Set M)ᶜ ⊆
        ((K ⊔ D : Compacts M) : Set M)ᶜ ∩ ((L ⊔ D : Compacts M) : Set M)ᶜ := by
      rw [Compacts.coe_sup, compl_union]
    have h2 := congrArg (cohomologyRestriction hsub2 k) hαβ
    rw [map_sub, cohomologyRestriction_trans, cohomologyRestriction_trans] at h2
    rw [h2, compactRestriction_eq]
    simp only [φ', φ]
    rw [cohomologyRestriction_trans, cohomologyRestriction_trans]
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨K, hKU, α, rfl⟩ := exists_ofCompactIn_eq U k a
    obtain ⟨L, hLV, β, rfl⟩ := exists_ofCompactIn_eq V k b
    rw [compactSupportMVRight, AddMonoidHom.coprod_apply, AddMonoidHom.neg_apply,
      extendCompactSupport_ofCompactIn, extendCompactSupport_ofCompactIn, ← sub_eq_add_neg,
      ofCompact_sub_ofCompact]
    set φ := cohomologyRestriction (inter_subset_left : (K : Set M)ᶜ ∩ (L : Set M)ᶜ ⊆ (K : Set M)ᶜ) k α -
      cohomologyRestriction (inter_subset_right : (K : Set M)ᶜ ∩ (L : Set M)ᶜ ⊆ (L : Set M)ᶜ) k β
    have hφ : cohomologyRestriction (compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ L)) k α -
        cohomologyRestriction (compl_subset_compl.mpr (le_sup_right : L ≤ K ⊔ L)) k β =
        cohomologyRestriction (Set.compl_union (K : Set M) (L : Set M)).subset k φ := by
      simp only [φ]
      rw [map_sub, cohomologyRestriction_trans, cohomologyRestriction_trans]
    have hJ := image_compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV)
    have hmap : MapsTo (subtypeInclusion (((U ⊓ V : TopologicalSpace.Opens M)) : Set M))
        ((compactsIn (U ⊓ V) (K ⊓ L) (inf_subset_inf_opens U V hKU hLV) : Compacts ↥(U ⊓ V)) :
          Set ↥(U ⊓ V))ᶜ ((K : Set M)ᶜ ∪ (L : Set M)ᶜ) := fun x hx =>
      (compl_inter (K : Set M) L).subset (mapsTo_compactsIn _ _ _ hx)
    rw [hφ, compactSupportConnecting_ofCompact U V hcover K L hKU hLV _ hJ hmap,
      (cohomologyMVConnecting_eq_zero_iff _ _ _ _ k φ).mpr ⟨α, β, rfl⟩, map_zero, map_zero]

/-- If a class `[ψ at D]` of `H^q_c(U ∩ V)` dies in `H^q_c(U)` and in `H^q_c(V)`, then `ψ` restricts
to zero on `(M, M ∖ K)` and `(M, M ∖ L)` for compact `D ⊆ K ⊆ U`, `D ⊆ L ⊆ V`. -/
theorem exists_supports_of_compactSupportMVLeft_eq_zero (U V : TopologicalSpace.Opens M) (q : ℕ)
    (D : Compacts M) (hD : (D : Set M) ⊆ ((U ⊓ V : TopologicalSpace.Opens M) : Set M))
    (ψ : RelativeCohomology M (D : Set M)ᶜ q)
    (h : compactSupportMVLeft U V q (ofCompactIn (U ⊓ V) D hD q ψ) = 0) :
    ∃ (K L : Compacts M) (hK : D ≤ K) (hL : D ≤ L), (K : Set M) ⊆ U ∧ (L : Set M) ⊆ V ∧
      cohomologyRestriction (compl_subset_compl.mpr hK) q ψ = 0 ∧
      cohomologyRestriction (compl_subset_compl.mpr hL) q ψ = 0 := by
  rw [compactSupportMVLeft, AddMonoidHom.prod_apply, Prod.mk_eq_zero, intersectionLeft_ofCompactIn,
    intersectionRight_ofCompactIn, ofCompactIn_eq_zero_iff, ofCompactIn_eq_zero_iff] at h
  obtain ⟨⟨K, hK, hKU, hK0⟩, ⟨L, hL, hLV, hL0⟩⟩ := h
  exact ⟨K, L, hK, hL, hKU, hLV, hK0, hL0⟩

/-- **Exactness at `H^{k+1}_c(U ∩ V)`.** -/
theorem compactSupport_exact_at_intersection {M : Type} [TopologicalSpace M] [T2Space M]
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ) (k : ℕ) :
    Function.Exact (compactSupportConnecting U V hcover k) (compactSupportMVLeft U V (k + 1)) := by
  intro x
  constructor
  · intro h
    obtain ⟨D, hD, ψ, rfl⟩ := exists_ofCompactIn_eq (U ⊓ V) (k + 1) x
    obtain ⟨K, L, hK, hL, hKU, hLV, hK0, hL0⟩ :=
      exists_supports_of_compactSupportMVLeft_eq_zero U V (k + 1) D hD ψ h
    have hsub : (K : Set M)ᶜ ∪ (L : Set M)ᶜ ⊆ (D : Set M)ᶜ :=
      union_subset (compl_subset_compl.mpr hK) (compl_subset_compl.mpr hL)
    set ψ' := cohomologyRestriction hsub (k + 1) ψ
    have hψ' : ∃ φ, cohomologyMVConnecting _ _ K.isCompact.isClosed.isOpen_compl
        L.isCompact.isClosed.isOpen_compl k φ = ψ' := by
      rw [mem_range_cohomologyMVConnecting_iff]
      simp only [ψ']
      rw [cohomologyRestriction_trans, cohomologyRestriction_trans]
      exact ⟨hK0, hL0⟩
    obtain ⟨φ, hφ⟩ := hψ'
    refine ⟨ofCompact M k (K ⊔ L) (cohomologyRestriction (Set.compl_union (K : Set M) (L : Set M)).subset k φ), ?_⟩
    rw [compactSupportConnecting_ofCompact_eq, connectingAt_eq U V hcover k (K ⊔ L) K L hKU hLV rfl,
      cohomologyRestriction_trans, cohomologyRestriction_refl, AddMonoidHom.id_apply,
      connectingComponent_apply, hφ]
    simp only [ψ']
    rw [cohomologyRestriction_trans, ← ofCompactIn_restriction (U ⊓ V)
      (show D ≤ K ⊓ L from le_inf hK hL) hD (inf_subset_inf_opens U V hKU hLV)]
  · rintro ⟨z, rfl⟩
    obtain ⟨C, ψ, rfl⟩ := exists_ofCompact_eq M k z
    obtain ⟨K, L, hKU, hLV, hKL⟩ := exists_compacts_decomposition U V hcover C
    rw [compactSupportConnecting_ofCompact_eq, connectingAt_eq U V hcover k C K L hKU hLV hKL,
      connectingComponent_apply]
    set φ := cohomologyRestriction (compl_inter_subset_of_sup_eq hKL) k ψ
    obtain ⟨h₁, h₂⟩ := (mem_range_cohomologyMVConnecting_iff _ _ K.isCompact.isClosed.isOpen_compl
      L.isCompact.isClosed.isOpen_compl k _).mp ⟨φ, rfl⟩
    rw [compactSupportMVLeft, AddMonoidHom.prod_apply, intersectionLeft_ofCompactIn,
      intersectionRight_ofCompactIn, Prod.mk_eq_zero]
    constructor
    · rw [← ofCompactIn_restriction U (inf_le_left : K ⊓ L ≤ K) _ hKU, cohomologyRestriction_trans,
        h₁, map_zero]
    · rw [← ofCompactIn_restriction V (inf_le_right : K ⊓ L ≤ L) _ hLV, cohomologyRestriction_trans,
        h₂, map_zero]

/-- In degree zero the first map of the compact-support Mayer–Vietoris sequence is injective. -/
theorem compactSupportMVLeft_zero_injective (U V : TopologicalSpace.Opens M) :
    Function.Injective (compactSupportMVLeft U V 0) := by
  rw [injective_iff_map_eq_zero]
  intro x h
  obtain ⟨D, hD, ψ, rfl⟩ := exists_ofCompactIn_eq (U ⊓ V) 0 x
  obtain ⟨K, L, hK, hL, hKU, hLV, hK0, hL0⟩ :=
    exists_supports_of_compactSupportMVLeft_eq_zero U V 0 D hD ψ h
  have hsub : (K : Set M)ᶜ ∪ (L : Set M)ᶜ ⊆ (D : Set M)ᶜ :=
    union_subset (compl_subset_compl.mpr hK) (compl_subset_compl.mpr hL)
  have hzero : cohomologyRestriction hsub 0 ψ = 0 := by
    apply eq_zero_of_restrictions_eq_zero _ _ K.isCompact.isClosed.isOpen_compl
      L.isCompact.isClosed.isOpen_compl
    · rw [cohomologyRestriction_trans]; exact hK0
    · rw [cohomologyRestriction_trans]; exact hL0
  rw [← ofCompactIn_restriction (U ⊓ V) (show D ≤ K ⊓ L from le_inf hK hL) hD
    (inf_subset_inf_opens U V hKU hLV)]
  have : cohomologyRestriction (compl_subset_compl.mpr (show D ≤ K ⊓ L from le_inf hK hL)) 0 ψ =
      cohomologyRestriction (compl_inter (K : Set M) L).subset 0 (cohomologyRestriction hsub 0 ψ) := by
    rw [cohomologyRestriction_trans]
  rw [this, hzero, map_zero, map_zero]

end MayerVietoris

end PoincareDuality
