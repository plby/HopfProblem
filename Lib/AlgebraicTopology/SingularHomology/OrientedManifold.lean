/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.CellularCohomology.Basic
import Lib.Topology.Covering.FiniteQuotientGeometry
import Mathlib.Geometry.Manifold.Instances.Real
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences
import Lib.AlgebraicTopology.SingularHomology.Orientation.IntersectionForm
import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupport

/-!
# Orientations of manifolds and their descent along finite free quotients

An orientation of a space `X` in dimension `n` is a family of generators
`ℤ ≃ H_n(X, X ∖ {x})` of the local homology groups which is locally consistent: every point has
an open neighbourhood `U` and a class in `H_n(X, X ∖ U)` restricting to the local generators at
all points of `U` (Hatcher, *Algebraic Topology*, §3.3).  Local homology is computed through the
relative chains as a cokernel (`IntegralCellularCohomology.relativeHomology`); the comparison
`relativeHomologyEquiv` identifies it with the quotient-by-supported-chains presentation of
`RelativeSingularHomology`, through which excision and the local homology of open subsets and
homeomorphisms are available.

A covering map `p : X → Y` of T1 spaces is a local homeomorphism, so it identifies the local
homology at `x` with the local homology at `p x`: `localCoverMapAt`, `localCoverMapOfT1`, defined
through a sheet `V ∋ x` on which `p` is injective as the excision isomorphism
`H_n(V, V ∖ x) ≅ H_n(X, X ∖ x)` followed by the map induced by `p|V`; it does not depend on the
sheet (`localCoverMapAt_apply`, `sheetLocalMap_eq`) and is natural under homeomorphisms over `Y`
(`sheetLocalMap_homeomorph`).  For a free action of a finite group `G` on a manifold `X`
preserving an orientation `o` (`actionOrientation`), the orientation descends to the quotient
`X/G`: the local generator at `q x` is the image of the local generator at `x`
(`quotientOrientation`, `quotientOrientation_localOfT1`), well defined because the local map is
natural under the deck transformations; the compatible class near `q x` is a compatible class of
`X` restricted to a closed neighbourhood of `x` inside a sheet and pushed forward through
excision.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open SingularIntegralCohomology IntegralCellularCohomology
open Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace OrientedManifoldCohomology

open CategoryTheory.Limits RelativeSingularHomology SingularMayerVietoris SingularChains
open AlgebraicTopology

/-! ## Comparison with the quotient presentation of relative chains -/

/-- The singular chain complex functor with integer coefficients. -/
abbrev chainFunctor : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

theorem chainFunctor_map {X Y : TopCat.{0}} (f : X ⟶ Y) :
    chainFunctor.map f = singularChainMap f.hom := rfl

theorem chainFunctor_map_inclusion (X : TopCat.{0}) (A : Set X) :
    chainFunctor.map (inclusion X A) = subspaceInclusion X A := rfl

/-- The relative chains as a cokernel are the quotient by the supported chains. -/
def relativeChainsIso (X : TopCat.{0}) (A : Set X) :
    relativeChains X A ≅ relativeComplex X A :=
  haveI : Epi (pairSequence (X := X) A).g := (pairSequence_shortExact (X := X) A).epi_g
  (cokernelIsCokernel (chainFunctor.map (inclusion X A))).coconePointUniqueUpToIso
    (pairSequence_shortExact (X := X) A).exact.gIsCokernel

theorem π_relativeChainsIso_hom (X : TopCat.{0}) (A : Set X) :
    cokernel.π (chainFunctor.map (inclusion X A)) ≫ (relativeChainsIso X A).hom =
      relativeProjection X A :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

/-- The comparison is natural for maps of pairs. -/
theorem relativeMap_relativeChainsIso_hom {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) :
    relativeMap A B f hf ≫ (relativeChainsIso Y B).hom =
      (relativeChainsIso X A).hom ≫ relativeChainMap f.hom hf := by
  refine (cancel_epi (cokernel.π (chainFunctor.map (inclusion X A)))).mp ?_
  rw [← Category.assoc, relativeMap_projection, Category.assoc, π_relativeChainsIso_hom,
    ← Category.assoc, π_relativeChainsIso_hom, chainFunctor_map]
  exact (relativeProjection_relativeChainMap f.hom hf).symm

/-- The comparison on homology. -/
def relativeHomologyEquiv (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relativeHomology X A n ≃ₗ[ℤ] RelativeHomology X A n :=
  homologyEquivOfIso (relativeChainsIso X A) n

theorem relativeHomologyEquiv_relativeMap {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (f : X ⟶ Y)
    (hf : Set.MapsTo f A B) (n : ℕ) (a : relativeHomology X A n) :
    relativeHomologyEquiv Y B n ((HomologicalComplex.homologyMap (relativeMap A B f hf) n).hom a) =
      relativeHomologyMap f.hom hf n (relativeHomologyEquiv X A n a) := by
  simp only [relativeHomologyEquiv, homologyEquivOfIso_apply, homologyLinearMap]
  change ((HomologicalComplex.homologyMap (relativeMap A B f hf) n) ≫
    (HomologicalComplex.homologyMap (relativeChainsIso Y B).hom n)).hom a =
    ((HomologicalComplex.homologyMap (relativeChainsIso X A).hom n) ≫
      (HomologicalComplex.homologyMap (relativeChainMap f.hom hf) n)).hom a
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    relativeMap_relativeChainsIso_hom]

/-! ## Restriction and orientations -/

/-- The restriction `H_n(X, A) → H_n(X, B)` along `A ⊆ B`. -/
def relativeRestriction (X : TopCat.{0}) (A B : Set X) (h : A ⊆ B) (n : ℕ) :
    relativeHomology X A n →ₗ[ℤ] relativeHomology X B n :=
  (HomologicalComplex.homologyMap (relativeMap A B (𝟙 X) h) n).hom

theorem relativeHomologyEquiv_relativeRestriction (X : TopCat.{0}) (A B : Set X) (h : A ⊆ B)
    (n : ℕ) (a : relativeHomology X A n) :
    relativeHomologyEquiv X B n (relativeRestriction X A B h n a) =
      restriction h n (relativeHomologyEquiv X A n a) := by
  have := relativeHomologyEquiv_relativeMap A B (𝟙 X) h n a
  rw [restriction_eq h h]
  exact this

/-- An orientation of `X` in dimension `n`: generators of the local homology groups
`H_n(X, X ∖ {x})`, locally consistent in the sense that every point has an open neighbourhood
`U` and a class in `H_n(X, X ∖ U)` restricting to the local generators at all points of `U`. -/
structure Orientation (X : TopCat.{0}) (n : ℕ) where
  localGenerator : ∀ x : X, ℤ ≃ₗ[ℤ] relativeHomology X ({x}ᶜ) n
  compatible : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
    ∃ c : relativeHomology X (U : Set X)ᶜ n, ∀ y : U,
      relativeRestriction X (U : Set X)ᶜ ({y.val}ᶜ)
        (by intro z hz hzy; exact hz (hzy ▸ y.property)) n c = localGenerator y.val 1

/-! ## Local homology along a sheet of a local homeomorphism -/

section Sheet

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map `V → Y`, `v ↦ p v`, on a subset `V`. -/
def sheetMap (p : C(X, Y)) (V : Set X) : C(V, Y) :=
  p.comp (subtypeInclusion V)

theorem sheetMap_apply (p : C(X, Y)) (V : Set X) (v : V) : sheetMap p V v = p v := rfl

theorem sheetMap_mapsTo (p : C(X, Y)) {V : Set X} (hinj : Set.InjOn p V) (x : V) {y : Y}
    (hxy : p x = y) : Set.MapsTo (sheetMap p V) ({x}ᶜ) ({y}ᶜ) := by
  intro v hv hpv
  apply hv
  rw [Set.mem_singleton_iff] at hpv ⊢
  exact Subtype.ext (hinj v.property x.property (hpv.trans hxy.symm))

/-- The inclusion `W → V` of subsets. -/
def inclusionMap {W V : Set X} (h : W ⊆ V) : C(W, V) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

theorem subtypeInclusion_comp_inclusionMap {W V : Set X} (h : W ⊆ V) :
    (subtypeInclusion V).comp (inclusionMap h) = subtypeInclusion W := by
  ext; rfl

theorem sheetMap_comp_inclusionMap (p : C(X, Y)) {W V : Set X} (h : W ⊆ V) :
    (sheetMap p V).comp (inclusionMap h) = sheetMap p W := by
  ext; rfl

theorem inclusionMap_mapsTo {W V : Set X} (h : W ⊆ V) (x : W) :
    Set.MapsTo (inclusionMap h) ({x}ᶜ) ({(⟨x, h x.property⟩ : V)}ᶜ) := by
  intro w hw hw'
  apply hw
  rw [Set.mem_singleton_iff] at hw' ⊢
  have := congrArg Subtype.val hw'
  exact Subtype.ext this

/-- The map `H_n(V, V ∖ x) → H_n(X, X ∖ x)` of an open subset `V ∋ x` (an isomorphism by
excision). -/
abbrev sheetInclusionMap (V : Set X) (x : V) (n : ℕ) :
    RelativeHomology V ({x}ᶜ) n →ₗ[ℤ] RelativeHomology X ({(x : X)}ᶜ) n :=
  relativeHomologyMap (subtypeInclusion V)
    (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton x) n

theorem sheetInclusionMap_bijective [T1Space X] {V : Set X} (hV : IsOpen V) (x : V) (n : ℕ) :
    Function.Bijective (sheetInclusionMap V x n) :=
  ManifoldOrientation.localHomology_subtypeInclusion_bijective hV x n

/-- The excision isomorphism `H_n(V, V ∖ x) ≃ H_n(X, X ∖ x)`. -/
def sheetInclusionEquiv [T1Space X] {V : Set X} (hV : IsOpen V) (x : V) (n : ℕ) :
    RelativeHomology V ({x}ᶜ) n ≃ₗ[ℤ] RelativeHomology X ({(x : X)}ᶜ) n :=
  LinearEquiv.ofBijective _ (sheetInclusionMap_bijective hV x n)

theorem sheetInclusionMap_inclusionMap {W V : Set X} (h : W ⊆ V) (x : W) (n : ℕ)
    (b : RelativeHomology W ({x}ᶜ) n) :
    sheetInclusionMap V ⟨x, h x.property⟩ n
        (relativeHomologyMap (inclusionMap h) (inclusionMap_mapsTo h x) n b) =
      sheetInclusionMap W x n b := by
  have hc : Set.MapsTo ((subtypeInclusion V).comp (inclusionMap h)) ({x}ᶜ) ({(x : X)}ᶜ) :=
    (subtypeInclusion_comp_inclusionMap h).symm ▸
      ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton x
  rw [relativeHomologyMap_comp_apply _ _ _ _ hc]
  exact LinearMap.congr_fun (relativeHomologyMap_congr (subtypeInclusion_comp_inclusionMap h) hc
    (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton x) n) b

/-- The local map `H_n(X, X ∖ x) → H_n(Y, Y ∖ y)` of `p` through a sheet `V ∋ x` on which `p`
is injective: the inverse of the excision isomorphism followed by the map of pairs
`(V, V ∖ x) → (Y, Y ∖ y)` induced by `p`. -/
def sheetLocalMap [T1Space X] (p : C(X, Y)) {V : Set X} (hV : IsOpen V) (hinj : Set.InjOn p V)
    (x : V) {y : Y} (hxy : p x = y) (n : ℕ) :
    RelativeHomology X ({(x : X)}ᶜ) n →ₗ[ℤ] RelativeHomology Y ({y}ᶜ) n :=
  (relativeHomologyMap (sheetMap p V) (sheetMap_mapsTo p hinj x hxy) n).comp
    (sheetInclusionEquiv hV x n).symm.toLinearMap

theorem sheetLocalMap_sheetInclusionMap [T1Space X] (p : C(X, Y)) {V : Set X} (hV : IsOpen V)
    (hinj : Set.InjOn p V) (x : V) {y : Y} (hxy : p x = y) (n : ℕ)
    (b : RelativeHomology V ({x}ᶜ) n) :
    sheetLocalMap p hV hinj x hxy n (sheetInclusionMap V x n b) =
      relativeHomologyMap (sheetMap p V) (sheetMap_mapsTo p hinj x hxy) n b := by
  simp only [sheetLocalMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  congr 1
  exact (sheetInclusionEquiv hV x n).symm_apply_apply b

/-- The local map through a sheet, evaluated on classes coming from a smaller sheet. -/
theorem sheetLocalMap_of_subset [T1Space X] (p : C(X, Y)) {W V : Set X} (hV : IsOpen V)
    (hinj : Set.InjOn p V) (hWV : W ⊆ V) (x : W) {y : Y} (hxy : p x = y) (n : ℕ)
    (b : RelativeHomology W ({x}ᶜ) n) :
    sheetLocalMap p hV hinj ⟨x, hWV x.property⟩ hxy n (sheetInclusionMap W x n b) =
      relativeHomologyMap (sheetMap p W) (sheetMap_mapsTo p (hinj.mono hWV) x hxy) n b := by
  have hc : Set.MapsTo ((sheetMap p V).comp (inclusionMap hWV)) ({x}ᶜ) ({y}ᶜ) :=
    (sheetMap_comp_inclusionMap p hWV).symm ▸ sheetMap_mapsTo p (hinj.mono hWV) x hxy
  rw [← sheetInclusionMap_inclusionMap hWV x n b, sheetLocalMap_sheetInclusionMap,
    relativeHomologyMap_comp_apply _ _ _ _ hc]
  exact LinearMap.congr_fun (relativeHomologyMap_congr (sheetMap_comp_inclusionMap p hWV) hc
    (sheetMap_mapsTo p (hinj.mono hWV) x hxy) n) b

/-- The local map does not depend on the sheet. -/
theorem sheetLocalMap_eq [T1Space X] (p : C(X, Y)) {V V' : Set X} (hV : IsOpen V)
    (hV' : IsOpen V') (hinj : Set.InjOn p V) (hinj' : Set.InjOn p V') (x : X) (hx : x ∈ V)
    (hx' : x ∈ V') {y : Y} (hxy : p x = y) (n : ℕ) :
    sheetLocalMap p hV hinj ⟨x, hx⟩ hxy n = sheetLocalMap p hV' hinj' ⟨x, hx'⟩ hxy n := by
  ext a
  obtain ⟨b, rfl⟩ := (sheetInclusionMap_bijective (hV.inter hV') (⟨x, hx, hx'⟩ : ↥(V ∩ V')) n).2 a
  rw [sheetLocalMap_of_subset p hV hinj Set.inter_subset_left ⟨x, hx, hx'⟩ hxy n b,
    sheetLocalMap_of_subset p hV' hinj' Set.inter_subset_right ⟨x, hx, hx'⟩ hxy n b]

theorem homeomorph_mapsTo_compl_singleton (g : X ≃ₜ X) (x : X) :
    Set.MapsTo g ({x}ᶜ) ({g x}ᶜ) := fun _ hz hz' =>
  hz (Set.mem_singleton_iff.mpr (g.injective (Set.mem_singleton_iff.mp hz')))

/-- The local map is natural under a homeomorphism `g` of `X` over `Y` (`p ∘ g = p`). -/
theorem sheetLocalMap_homeomorph [T1Space X] (p : C(X, Y)) (g : X ≃ₜ X)
    (hg : ∀ x, p (g x) = p x) {V : Set X} (hV : IsOpen V) (hinj : Set.InjOn p V)
    (hgV : IsOpen (g '' V)) (hinj' : Set.InjOn p (g '' V)) (x : X) (hx : x ∈ V) (x' : X)
    (hx' : g x = x') (hmaps : Set.MapsTo g ({x}ᶜ) ({x'}ᶜ)) {y : Y}
    (hxy : p x = y) (hxy' : p x' = y) (n : ℕ) (a : RelativeHomology X ({x}ᶜ) n) :
    sheetLocalMap p hgV hinj' ⟨x', ⟨x, hx, hx'⟩⟩ hxy' n
        (relativeHomologyMap (g : C(X, X)) hmaps n a) =
      sheetLocalMap p hV hinj ⟨x, hx⟩ hxy n a := by
  subst hx'
  obtain ⟨b, rfl⟩ := (sheetInclusionMap_bijective hV ⟨x, hx⟩ n).2 a
  -- the restriction of `g` to the sheet
  let gV : C(V, g '' V) := ⟨fun v => ⟨g v, ⟨v, v.property, rfl⟩⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgV_mapsTo : Set.MapsTo gV ({(⟨x, hx⟩ : V)}ᶜ) ({(⟨g x, ⟨x, hx, rfl⟩⟩ : g '' V)}ᶜ) := by
    intro v hv hv'
    apply hv
    rw [Set.mem_singleton_iff] at hv' ⊢
    exact Subtype.ext (g.injective (congrArg Subtype.val hv'))
  have h1 : (g : C(X, X)).comp (subtypeInclusion V) = (subtypeInclusion (g '' V)).comp gV := by
    ext; rfl
  have h2 : (sheetMap p (g '' V)).comp gV = sheetMap p V := by
    ext v; exact hg v
  have hc1 : Set.MapsTo ((g : C(X, X)).comp (subtypeInclusion V)) ({(⟨x, hx⟩ : V)}ᶜ) ({g x}ᶜ) :=
    hmaps.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton ⟨x, hx⟩)
  have hc2 : Set.MapsTo ((subtypeInclusion (g '' V)).comp gV) ({(⟨x, hx⟩ : V)}ᶜ) ({g x}ᶜ) :=
    h1 ▸ hc1
  have hc3 : Set.MapsTo ((sheetMap p (g '' V)).comp gV) ({(⟨x, hx⟩ : V)}ᶜ) ({y}ᶜ) :=
    h2.symm ▸ sheetMap_mapsTo p hinj ⟨x, hx⟩ hxy
  have stepA : relativeHomologyMap (g : C(X, X)) hmaps n
      (sheetInclusionMap V ⟨x, hx⟩ n b) =
      sheetInclusionMap (g '' V) ⟨g x, ⟨x, hx, rfl⟩⟩ n (relativeHomologyMap gV hgV_mapsTo n b) := by
    rw [relativeHomologyMap_comp_apply _ _ _ _ hc1, relativeHomologyMap_comp_apply _ _ _ _ hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr h1 hc1 hc2 n) b
  rw [stepA, sheetLocalMap_sheetInclusionMap, sheetLocalMap_sheetInclusionMap,
    relativeHomologyMap_comp_apply _ _ _ _ hc3]
  exact LinearMap.congr_fun (relativeHomologyMap_congr h2 hc3 (sheetMap_mapsTo p hinj ⟨x, hx⟩ hxy) n) b

end Sheet

/-! ## The local map of a covering -/

section Cover

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A chosen sheet of a covering at `x`: an open partial homeomorphism agreeing with `p`. -/
def coverSheet {p : X → Y} (hp : IsCoveringMap p) (x : X) : OpenPartialHomeomorph X Y :=
  (hp.isLocalHomeomorph x).choose

theorem mem_coverSheet {p : X → Y} (hp : IsCoveringMap p) (x : X) :
    x ∈ (coverSheet hp x).source :=
  (hp.isLocalHomeomorph x).choose_spec.1

theorem coverSheet_eq {p : X → Y} (hp : IsCoveringMap p) (x : X) : p = ⇑(coverSheet hp x) :=
  (hp.isLocalHomeomorph x).choose_spec.2

theorem coverSheet_injOn {p : X → Y} (hp : IsCoveringMap p) (x : X) :
    Set.InjOn p (coverSheet hp x).source := fun a ha b hb hab =>
  (coverSheet hp x).injOn ha hb
    ((congrFun (coverSheet_eq hp x) a).symm.trans (hab.trans (congrFun (coverSheet_eq hp x) b)))

/-- The map of pairs `(V, V ∖ x) → (Y, Y ∖ p x)` along a chosen sheet induces an isomorphism:
`p` restricts to a homeomorphism of the sheet onto an open subset of `Y`. -/
theorem sheetMap_coverSheet_bijective [T1Space Y] (p : C(X, Y)) (hp : IsCoveringMap p) (x : X)
    {y : Y} (hxy : p x = y) (n : ℕ) :
    Function.Bijective (relativeHomologyMap (sheetMap p (coverSheet hp x).source)
      (sheetMap_mapsTo p (coverSheet_injOn hp x) ⟨x, mem_coverSheet hp x⟩ hxy) n) := by
  set e := coverSheet hp x with he
  have hpe : ⇑p = ⇑e := coverSheet_eq hp x
  have hx : x ∈ e.source := mem_coverSheet hp x
  -- the homeomorphism of the sheet onto its image
  let φ : e.source ≃ₜ e.target := e.toHomeomorphSourceTarget
  have hy : y ∈ e.target := by rw [← hxy, hpe]; exact e.map_source hx
  have hφ : ∀ v : e.source, v ∈ ({(⟨x, hx⟩ : e.source)}ᶜ : Set e.source) ↔
      φ v ∈ ({(⟨y, hy⟩ : e.target)}ᶜ : Set e.target) := by
    intro v
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_iff_not]
    constructor
    · rintro rfl
      exact Subtype.ext (by simp [φ, ← hxy, hpe])
    · intro h
      have h' : e v = y := congrArg Subtype.val h
      exact Subtype.ext (e.injOn v.property hx (by rw [h', ← hxy, hpe]))
  have hcomp : sheetMap p e.source = (subtypeInclusion e.target).comp (φ : C(e.source, e.target)) := by
    ext v
    simp [sheetMap, subtypeInclusion, φ, hpe]
  have hc : Set.MapsTo ((subtypeInclusion e.target).comp (φ : C(e.source, e.target)))
      ({(⟨x, hx⟩ : e.source)}ᶜ) ({y}ᶜ) :=
    hcomp ▸ sheetMap_mapsTo p (coverSheet_injOn hp x) ⟨x, mem_coverSheet hp x⟩ hxy
  rw [relativeHomologyMap_congr hcomp _ hc n,
    ← relativeHomologyMap_comp (φ : C(e.source, e.target)) (subtypeInclusion e.target)
      (fun v hv => (hφ v).mp hv) (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton
        (⟨y, hy⟩ : e.target)) hc n]
  exact (sheetInclusionMap_bijective e.open_target ⟨y, hy⟩ n).comp
    (relativeHomologyMap_bijective_of_homeomorph φ hφ n)

theorem sheetLocalMap_coverSheet_bijective [T1Space X] [T1Space Y] (p : C(X, Y))
    (hp : IsCoveringMap p) (x : X) {y : Y} (hxy : p x = y) (n : ℕ) :
    Function.Bijective (sheetLocalMap p (coverSheet hp x).open_source (coverSheet_injOn hp x)
      ⟨x, mem_coverSheet hp x⟩ hxy n) :=
  (sheetMap_coverSheet_bijective p hp x hxy n).comp (sheetInclusionEquiv _ _ n).symm.bijective

end Cover

section CoverMap

/-- The local map `H_n(X, X ∖ x) ≃ H_n(Y, Y ∖ y)` of a covering `p` at `x`, `y = p x`: the
inverse of the excision isomorphism onto a sheet followed by the map induced by `p` on the
sheet. -/
def localCoverMapAt (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y)
    (hp : IsCoveringMap p) (x : X) (y : Y) (hxy : p x = y) :
    relativeHomology X ({x}ᶜ) n ≃ₗ[ℤ] relativeHomology Y ({y}ᶜ) n :=
  (relativeHomologyEquiv X ({x}ᶜ) n).trans
    ((LinearEquiv.ofBijective _ (sheetLocalMap_coverSheet_bijective p.hom hp x hxy n)).trans
      (relativeHomologyEquiv Y ({y}ᶜ) n).symm)

/-- The local map of a covering, through any sheet. -/
theorem localCoverMapAt_apply (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y)
    (hp : IsCoveringMap p) (x : X) (y : Y) (hxy : p x = y) {V : Set X} (hV : IsOpen V)
    (hinj : Set.InjOn p V) (hx : x ∈ V) (a : relativeHomology X ({x}ᶜ) n) :
    localCoverMapAt n p hp x y hxy a =
      (relativeHomologyEquiv Y ({y}ᶜ) n).symm
        (sheetLocalMap p.hom hV hinj ⟨x, hx⟩ hxy n (relativeHomologyEquiv X ({x}ᶜ) n a)) := by
  simp only [localCoverMapAt, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [sheetLocalMap_eq p.hom (coverSheet hp x).open_source hV (coverSheet_injOn hp x) hinj x
    (mem_coverSheet hp x) hx hxy n]

/-- The local map of a covering `p : X → Y` at `x` (for Hausdorff `X`, `Y`). -/
def localCoverMapOfT1 (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y)
    (hp : IsCoveringMap p) (x : X) :
    relativeHomology X ({x}ᶜ) n ≃ₗ[ℤ] relativeHomology Y ({p x}ᶜ) n :=
  localCoverMapAt n p hp x (p x) rfl

set_option linter.unusedVariables false in
/-- The local map of a covering between compact oriented manifolds, as a linear map. -/
def coverLocalMap (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (oX : Orientation X n) (oY : Orientation Y n) (p : X ⟶ Y)
    (m : ℕ) (hp : IsCoveringMap p) (hm : ∀ y, Nat.card {x : X // p x = y} = m) (x : X) :
    relativeHomology X ({x}ᶜ) n →ₗ[ℤ] relativeHomology Y ({p x}ᶜ) n :=
  (localCoverMapOfT1 n p hp x).toLinearMap

/-- A covering of oriented manifolds preserves the local orientations. -/
def localDegreePreserving (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (oX : Orientation X n) (oY : Orientation Y n) (p : X ⟶ Y)
    (m : ℕ) (hp : IsCoveringMap p) (hm : ∀ y, Nat.card {x : X // p x = y} = m) : Prop :=
  ∀ x : X, coverLocalMap n X Y oX oY p m hp hm x (oX.localGenerator x 1) = oY.localGenerator (p x) 1

end CoverMap

/-! ## Descent of an orientation along a finite free quotient -/

section RestrictionNaturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem restriction_restriction {A A' A'' : Set X} (h : A ⊆ A') (h' : A' ⊆ A'') (n : ℕ)
    (a : RelativeHomology X A n) :
    restriction h' n (restriction h n a) = restriction (h.trans h') n a :=
  LinearMap.congr_fun (restriction_comp h h' n) a

/-- Restriction commutes with the maps of pairs. -/
theorem restriction_relativeHomologyMap (f : C(X, Y)) {A A' : Set X} {B B' : Set Y}
    (hA : A ⊆ A') (hB : B ⊆ B') (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f A' B') (n : ℕ)
    (a : RelativeHomology X A n) :
    restriction hB n (relativeHomologyMap f hf n a) =
      relativeHomologyMap f hf' n (restriction hA n a) := by
  rw [restriction_eq hB hB, restriction_eq hA hA,
    relativeHomologyMap_comp_apply f (ContinuousMap.id Y) hf hB (hf'.comp hA),
    relativeHomologyMap_comp_apply (ContinuousMap.id X) f hA hf' (hf'.comp hA)]
  exact LinearMap.congr_fun (relativeHomologyMap_congr (by ext; rfl) _ _ n) a

end RestrictionNaturality

section Quotient

set_option linter.unusedVariables false in
/-- An orientation is invariant under the action when every `g` carries the local generator at
`x` to the local generator at `g • x`. -/
def actionOrientation (G : Type) [Group G] [Finite G] (n : ℕ) (X : TopCat.{0})
    [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin n → ℝ) X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x=x → g=1) (o : Orientation X n) : Prop :=
  ∀ (g : G) (x : X), (HomologicalComplex.homologyMap
      (relativeMap ({x}ᶜ) ({g • x}ᶜ)
        (TopCat.ofHom ⟨fun y : X => g • y,continuous_const_smul g⟩)
        (by intro y hy h; exact hy ((MulAction.injective g) h))) n).hom (o.localGenerator x 1) =
        o.localGenerator (g • x) 1

/-- The orbit map of an action, as a morphism to the orbit space. -/
abbrev orbitMorphism (G : Type) [Group G] (X : TopCat.{0}) [MulAction G X] :
    X ⟶ TopCat.of (MulAction.orbitRel.Quotient G X) :=
  TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel G X), continuous_quotient_mk'⟩

theorem orbitMorphism_smul (G : Type) [Group G] (X : TopCat.{0}) [MulAction G X] (g : G) (x : X) :
    orbitMorphism G X (g • x) = orbitMorphism G X x :=
  Quotient.sound (MulAction.mem_orbit x g)

theorem locallyCompactSpace_of_charted (n : ℕ) (X : TopCat.{0}) [ChartedSpace (Fin n → ℝ) X] :
    LocallyCompactSpace X :=
  ChartedSpace.locallyCompactSpace (Fin n → ℝ) X

theorem t2Space_orbitQuotient (G : Type) [Group G] [Finite G] (n : ℕ) (X : TopCat.{0})
    [T2Space X] [ChartedSpace (Fin n → ℝ) X] [MulAction G X] [ContinuousConstSMul G X] :
    T2Space (TopCat.of (MulAction.orbitRel.Quotient G X)) :=
  haveI := locallyCompactSpace_of_charted n X
  (inferInstance : T2Space (MulAction.orbitRel.Quotient G X))

variable (G : Type) [Group G] [Finite G] (n : ℕ) (X : TopCat.{0})
    [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin n → ℝ) X]
    [MulAction G X] [ContinuousConstSMul G X]

omit [SecondCountableTopology X] in
/-- The local map of the orbit map is natural under the deck transformations. -/
theorem localCoverMapAt_orbitMorphism_smul (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (g : G) (x : X) (y : MulAction.orbitRel.Quotient G X) (hxy : orbitMorphism G X x = y)
    (a : relativeHomology X ({x}ᶜ) n) :
    haveI := t2Space_orbitQuotient G n X
    localCoverMapAt n (orbitMorphism G X)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap (g • x) y
        ((orbitMorphism_smul G X g x).trans hxy)
        ((HomologicalComplex.homologyMap
          (relativeMap ({x}ᶜ) ({g • x}ᶜ)
            (TopCat.ofHom ⟨fun y : X => g • y, continuous_const_smul g⟩)
            (by intro y hy h; exact hy ((MulAction.injective g) h))) n).hom a) =
      localCoverMapAt n (orbitMorphism G X)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x y hxy a := by
  have := t2Space_orbitQuotient G n X
  set q := orbitMorphism G X
  set hq := (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap
  set V := (coverSheet hq x).source
  have hV : IsOpen V := (coverSheet hq x).open_source
  have hxV : x ∈ V := mem_coverSheet hq x
  have hinj : Set.InjOn q V := coverSheet_injOn hq x
  let γ : X ≃ₜ X := Homeomorph.smul g
  have hγ : ∀ z, q.hom (γ z) = q.hom z := fun z => orbitMorphism_smul G X g z
  have hgV : IsOpen (γ '' V) := (isOpenMap_smul g) V hV
  have hinj' : Set.InjOn q (γ '' V) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg γ (hinj hv hw ((hγ v).symm.trans (h.trans (hγ w))))
  have hA := relativeHomologyEquiv_relativeMap ({x}ᶜ) ({g • x}ᶜ)
    (TopCat.ofHom ⟨fun y : X => g • y, continuous_const_smul g⟩)
    (by intro y hy h; exact hy ((MulAction.injective g) h)) n a
  rw [localCoverMapAt_apply n q hq (g • x) y _ hgV hinj' ⟨x, hxV, Homeomorph.smul_apply g x⟩,
    localCoverMapAt_apply n q hq x y hxy hV hinj hxV, hA]
  congr 1
  have hf : (TopCat.ofHom ⟨fun y : X => g • y, continuous_const_smul g⟩ : X ⟶ X).hom =
      (γ : C(X, X)) := by ext; rfl
  have hmaps : Set.MapsTo (γ : C(X, X)) ({x}ᶜ) ({g • x}ᶜ) := by
    intro z hz h; exact hz ((MulAction.injective g) h)
  refine Eq.trans ?_ (sheetLocalMap_homeomorph q.hom γ hγ hV hinj hgV hinj' x hxV (g • x)
    (Homeomorph.smul_apply g x) hmaps hxy ((orbitMorphism_smul G X g x).trans hxy) n
    (relativeHomologyEquiv X ({x}ᶜ) n a))
  exact congrArg (fun b => sheetLocalMap q.hom hgV hinj' ⟨g • x, ⟨x, hxV, Homeomorph.smul_apply g x⟩⟩
    ((orbitMorphism_smul G X g x).trans hxy) n b)
    (LinearMap.congr_fun (relativeHomologyMap_congr hf _ hmaps n) _)

/-- The local generator of the orbit space at `y`: the image of the local generator at a
representative of `y` under the local map of the orbit covering. -/
def quotientLocalGenerator (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (o : Orientation X n)
    (y : MulAction.orbitRel.Quotient G X) :
    ℤ ≃ₗ[ℤ] relativeHomology (TopCat.of (MulAction.orbitRel.Quotient G X)) ({y}ᶜ) n :=
  haveI := t2Space_orbitQuotient G n X
  (o.localGenerator y.out).trans
    (localCoverMapAt n (orbitMorphism G X)
      (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap y.out y
      (Quotient.out_eq y))

/-- For an invariant orientation, the image of the local generator at `x` under the local map of
the orbit covering depends only on the orbit of `x`. -/
theorem localCoverMapAt_localGenerator_smul (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (o : Orientation X n) (ho : actionOrientation G n X hfree o) (g : G) (x x' : X)
    (hx' : g • x = x') (y : MulAction.orbitRel.Quotient G X) (hxy : orbitMorphism G X x = y)
    (hx'y : orbitMorphism G X x' = y) :
    haveI := t2Space_orbitQuotient G n X
    localCoverMapAt n (orbitMorphism G X)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x' y hx'y
        (o.localGenerator x' 1) =
      localCoverMapAt n (orbitMorphism G X)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x y hxy
        (o.localGenerator x 1) := by
  have := t2Space_orbitQuotient G n X
  subst hx'
  rw [← ho g x]
  exact localCoverMapAt_orbitMorphism_smul G n X hfree g x y hxy (o.localGenerator x 1)

/-- The local generator of the orbit space at `q x` is the image of the local generator at
`x`. -/
theorem quotientLocalGenerator_eq (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (o : Orientation X n) (ho : actionOrientation G n X hfree o) (x : X)
    (y : MulAction.orbitRel.Quotient G X) (hxy : orbitMorphism G X x = y) :
    haveI := t2Space_orbitQuotient G n X
    quotientLocalGenerator G n X hfree o y 1 =
      localCoverMapAt n (orbitMorphism G X)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x y hxy
        (o.localGenerator x 1) := by
  have := t2Space_orbitQuotient G n X
  have hrel : (MulAction.orbitRel G X) y.out x :=
    Quotient.exact ((Quotient.out_eq y).trans hxy.symm)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hrel
  exact localCoverMapAt_localGenerator_smul G n X hfree o ho g x y.out hg y hxy (Quotient.out_eq y)

/-- The descended orientation of the orbit space `X/G`: the local generator at `q x` is the image
of the local generator at `x` under the local map of the orbit covering, and the compatible
class near `q x` is the image of a compatible class of `X` restricted to a closed neighbourhood
of `x` inside a sheet, through excision. -/
def quotientOrientation (hfree : ∀ (g : G) (x : X), g • x=x → g=1) (o : Orientation X n)
    (ho : actionOrientation G n X hfree o) :
    Orientation (TopCat.of (MulAction.orbitRel.Quotient G X)) n where
  localGenerator := quotientLocalGenerator G n X hfree o
  compatible y := by
    have hT2 := t2Space_orbitQuotient G n X
    have hLC := locallyCompactSpace_of_charted n X
    set q := orbitMorphism G X with hq_def
    set hq := (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap with hhq
    set x := y.out with hx_def
    have hxy : q x = y := Quotient.out_eq y
    obtain ⟨U, hxU, c, hc⟩ := o.compatible x
    set V := (coverSheet hq x).source with hV_def
    have hV : IsOpen V := (coverSheet hq x).open_source
    have hxV : x ∈ V := mem_coverSheet hq x
    have hinj : Set.InjOn q V := coverSheet_injOn hq x
    -- a closed neighbourhood of `x` inside `U ∩ V`
    obtain ⟨K, hK, hKc, hKUV⟩ :=
      exists_mem_nhds_isClosed_subset ((U.isOpen.inter hV).mem_nhds ⟨hxU, hxV⟩)
    have hKU : K ⊆ U := fun z hz => (hKUV hz).1
    have hKV : K ⊆ V := fun z hz => (hKUV hz).2
    have hqopen : IsOpenMap q := hq.isOpenMap
    refine ⟨⟨q '' interior K, hqopen _ isOpen_interior⟩,
      ⟨x, mem_interior_iff_mem_nhds.mpr hK, hxy⟩, ?_⟩
    -- the class
    have hUK : (U : Set X)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hKU
    set c' := relativeHomologyEquiv X (U : Set X)ᶜ n c with hc'
    set c₁ := restriction hUK n c' with hc₁
    have hcover : Kᶜ ∪ V = Set.univ := ManifoldOrientation.compl_union_eq_univ_of_subset hKV
    set exc := excisionEquiv Kᶜ V hKc.isOpen_compl hV hcover n with hexc
    set c₂ := exc.symm c₁ with hc₂
    have hmapsK : Set.MapsTo (sheetMap q.hom V) (trace Kᶜ V) ((q '' K)ᶜ) := by
      intro v hv hv'
      obtain ⟨k, hk, hkv⟩ := hv'
      exact hv ((hinj (hKV hk) v.property hkv) ▸ hk)
    set c₃ := relativeHomologyMap (sheetMap q.hom V) hmapsK n c₂ with hc₃
    have hKint : (q '' K)ᶜ ⊆ (q '' interior K)ᶜ :=
      Set.compl_subset_compl.mpr (Set.image_mono interior_subset)
    refine ⟨(relativeHomologyEquiv _ _ n).symm (restriction hKint n c₃), ?_⟩
    rintro ⟨z, w, hw, rfl⟩
    have hwK : w ∈ K := interior_subset hw
    have hwV : w ∈ V := hKV hwK
    have hwU : w ∈ U := hKU hwK
    have hz : (q '' interior K)ᶜ ⊆ ({q w}ᶜ : Set _) := by
      intro z hz hz'
      exact hz ⟨w, hw, (Set.mem_singleton_iff.mp hz').symm⟩
    change relativeRestriction _ _ _ hz n _ = quotientLocalGenerator G n X hfree o (q w) 1
    rw [quotientLocalGenerator_eq G n X hfree o ho w (q w) rfl,
      localCoverMapAt_apply n q hq w (q w) rfl hV hinj hwV]
    apply (relativeHomologyEquiv _ ({q w}ᶜ) n).injective
    rw [relativeHomologyEquiv_relativeRestriction, LinearEquiv.apply_symm_apply]
    simp only [TopologicalSpace.Opens.coe_mk]
    rw [LinearEquiv.apply_symm_apply, restriction_restriction hKint hz n c₃]
    -- the local generator at `w` as a restriction of `c`
    have hUw : (U : Set X)ᶜ ⊆ {w}ᶜ := fun z hz hz' => hz (Set.mem_singleton_iff.mp hz' ▸ hwU)
    have hw1 : relativeHomologyEquiv X ({w}ᶜ) n (o.localGenerator w 1) = restriction hUw n c' :=
      (congrArg (relativeHomologyEquiv X ({w}ᶜ) n) (hc ⟨w, hwU⟩).symm).trans
        (relativeHomologyEquiv_relativeRestriction X (U : Set X)ᶜ ({w}ᶜ) hUw n c)
    rw [hw1]
    have hKw : trace Kᶜ V ⊆ {(⟨w, hwV⟩ : V)}ᶜ := fun v hv hv' =>
      hv (by rw [Set.mem_singleton_iff] at hv'; rw [hv']; exact hwK)
    have hKw' : Kᶜ ⊆ {w}ᶜ := fun z hz hz' => hz (Set.mem_singleton_iff.mp hz' ▸ hwK)
    rw [hc₃, restriction_relativeHomologyMap (sheetMap q.hom V) hKw (hKint.trans hz) hmapsK
      (sheetMap_mapsTo q.hom hinj ⟨w, hwV⟩ rfl) n c₂,
      ← restriction_restriction hUK hKw' n c', ← hc₁,
      ← exc.apply_symm_apply c₁, ← hc₂, hexc, excisionEquiv_apply,
      restriction_relativeHomologyMap (subtypeInclusion V) hKw hKw' _
        (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton (⟨w, hwV⟩ : V)) n c₂]
    exact (sheetLocalMap_sheetInclusionMap q.hom hV hinj ⟨w, hwV⟩ rfl n _).symm

/-- The local generator of the descended orientation at `q x` is the image of the local
generator at `x` under the local map of the orbit covering. -/
theorem quotientOrientation_localOfT1 (hfree : ∀ (g : G) (x : X), g • x=x → g=1)
    (o : Orientation X n) (ho : actionOrientation G n X hfree o) (x : X) :
    haveI := t2Space_orbitQuotient G n X
    (quotientOrientation G n X hfree o ho).localGenerator (Quotient.mk (MulAction.orbitRel G X) x) 1 =
      localCoverMapOfT1 n (TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel G X),continuous_quotient_mk'⟩)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x (o.localGenerator x 1) :=
  quotientLocalGenerator_eq G n X hfree o ho x _ rfl

end Quotient

end OrientedManifoldCohomology

end
