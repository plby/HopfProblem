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
import Lib.AlgebraicTopology.CellularCohomology.FreeAction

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

A closed connected oriented manifold modelled on `Fin n → ℝ` has a fundamental class
(`fundamentalClass`, `fundamentalClass_local`, `fundamentalClass_unique`; Hatcher, Theorem 3.26),
in every dimension: Lemma 3.27 holds as soon as the local homology vanishes above `n`
(`localToGlobal_of_isCompact`), which it does for every `n` (`localVanishing_of_charted`).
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

/-- The local map `H_n(X, X ∖ x) ≃ H_n(Y, Y ∖ p x)` of a covering of Hausdorff spaces. -/
def localCoverMap (n : ℕ) {X Y : TopCat.{0}} [T2Space X] [T2Space Y] (p : X ⟶ Y) (hp : IsCoveringMap p) (x : X) :
    relativeHomology X ({x}ᶜ) n ≃ₗ[ℤ] relativeHomology Y ({p x}ᶜ) n :=
  _root_.OrientedManifoldCohomology.localCoverMapOfT1 n p hp x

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

/-- The local generator of the descended orientation at `q x` is the image of the local
generator at `x` under the local map of the orbit covering. -/
theorem quotientOrientation_local (G : Type) [Group G] [Finite G] (n : ℕ) (X : TopCat.{0})
    [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin n → ℝ) X]
    [MulAction G X] [ContinuousConstSMul G X]
    [T2Space (MulAction.orbitRel.Quotient G X)]
    (hfree : ∀ (g : G) (x : X), g • x=x → g=1) (o : Orientation X n) (ho : actionOrientation G n X hfree o) (x : X) :
    (quotientOrientation G n X hfree o ho).localGenerator (Quotient.mk (MulAction.orbitRel G X) x) 1 =
      localCoverMap n (TopCat.ofHom ⟨Quotient.mk (MulAction.orbitRel G X),continuous_quotient_mk'⟩)
        (EquivariantQuotientGeometry.finiteFreeCover G hfree).isCoveringMap x (o.localGenerator x 1) :=
  quotientOrientation_localOfT1 G n X hfree o ho x

/-! ## The fundamental class of a closed oriented manifold

Lemma 3.27 of Hatcher for a compact `T₂` manifold modelled on `ℝⁿ` holds in every dimension once
the local homology `H_i(M, M ∖ {x})` vanishes above `n` (`LocalVanishing`); the proof of
`ManifoldOrientation.LocalToGlobal.of_isCompact` uses nothing else of its hypothesis `2 ≤ n`.  The
local vanishing holds in every dimension: for `n ≥ 2` it is
`ManifoldOrientation.localHomologyEuclidean_subsingleton`, for `n = 0` the punctured model space is
empty, and for `n = 1` the punctured line is the disjoint union of two convex pieces. -/

section FundamentalClass

open ManifoldOrientation

/-- The local homology of `M` vanishes above degree `n`. -/
def LocalVanishing (M : Type) [TopologicalSpace M] (n : ℕ) : Prop :=
  ∀ (x : M) (i : ℕ), n < i → Subsingleton (localHomology M x i)

/-- The homology of a space with a clopen subset is that of the two pieces. -/
theorem homology_subsingleton_of_isClopen {Z : Type} [TopologicalSpace Z] {s : Set Z}
    (hs : IsClopen s) (k : ℕ) (h₁ : Subsingleton (SingularHomology s k))
    (h₂ : Subsingleton (SingularHomology (sᶜ : Set Z) k)) : Subsingleton (SingularHomology Z k) := by
  let e : (s ⊕ (sᶜ : Set Z)) ≃ₜ Z :=
    (Equiv.Set.sumCompl s).toHomeomorphOfContinuousOpen
      (continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩)
      (isOpenMap_sum.mpr ⟨hs.isOpen.isOpenMap_subtype_val, hs.compl.isOpen.isOpenMap_subtype_val⟩)
  exact ((SingularHomology.homeomorphHomologyEquiv e k).symm.trans
    (SingularHomology.sumHomologyEquiv s (sᶜ : Set Z) k)).injective.subsingleton

/-- The points of `{y}ᶜ` lying in a set `T` not containing `y` form a copy of `T`. -/
def complSingletonTraceHomeomorph {E : Type} [TopologicalSpace E] {y : E} {T : Set E} (hT : y ∉ T) :
    {z : ({y}ᶜ : Set E) | (z : E) ∈ T} ≃ₜ T where
  toFun z := ⟨z.1.1, z.2⟩
  invFun w := ⟨⟨w.1, fun h => hT (Set.mem_singleton_iff.mp h ▸ w.2)⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A nonempty convex set of a real normed space has no homology in positive degrees. -/
theorem convex_homology_subsingleton {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set E}
    (hT : Convex ℝ T) (hne : T.Nonempty) (k : ℕ) (hk : k ≠ 0) : Subsingleton (SingularHomology T k) :=
  haveI := hT.contractibleSpace hne
  SingularHomology.contractible_homology_subsingleton T k hk

/-- The punctured line has no homology in positive degrees. -/
theorem euclideanOne_punctured_homology_subsingleton (y : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (hk : k ≠ 0) : Subsingleton (SingularHomology ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) k) := by
  let π : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap
  have hπ : ∀ z : EuclideanSpace ℝ (Fin 1), π z = z 0 := fun _ => rfl
  have hne : ∀ z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))), (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ y 0 := by
    intro z h
    apply z.2
    rw [Set.mem_singleton_iff]
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  set T₁ : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 < y 0}
  set T₂ : Set (EuclideanSpace ℝ (Fin 1)) := {z | y 0 < z 0}
  have hT₁ : Convex ℝ T₁ := (convex_Iio (y 0)).linear_preimage π
  have hT₂ : Convex ℝ T₂ := (convex_Ioi (y 0)).linear_preimage π
  have hc : Continuous fun z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) => (z : EuclideanSpace ℝ (Fin 1)) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  set s : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := {z | (z : EuclideanSpace ℝ (Fin 1)) ∈ T₁}
  have hsc : (sᶜ : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) = {z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) | (z : EuclideanSpace ℝ (Fin 1)) ∈ T₂} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, s, T₁, T₂]
    exact ⟨fun h => lt_of_le_of_ne h (hne z).symm, le_of_lt⟩
  have hs : IsClopen s := by
    refine ⟨?_, isOpen_lt hc continuous_const⟩
    rw [← isOpen_compl_iff, hsc]
    exact isOpen_lt continuous_const hc
  have hpt : ∀ a : ℝ, ∃ z : EuclideanSpace ℝ (Fin 1), z 0 = a := fun a => ⟨EuclideanSpace.single 0 a, by simp⟩
  obtain ⟨z₁, hz₁⟩ := hpt (y 0 - 1)
  obtain ⟨z₂, hz₂⟩ := hpt (y 0 + 1)
  have h₁ : Subsingleton (SingularHomology s k) := by
    have := convex_homology_subsingleton hT₁ ⟨z₁, by simp [T₁, hz₁]⟩ k hk
    exact (SingularHomology.homeomorphHomologyEquiv
      (complSingletonTraceHomeomorph (show y ∉ T₁ from fun h => lt_irrefl (y 0) h)) k).injective.subsingleton
  have h₂ : Subsingleton (SingularHomology (sᶜ : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) k) := by
    rw [hsc]
    have := convex_homology_subsingleton hT₂ ⟨z₂, by simp [T₂, hz₂]⟩ k hk
    exact (SingularHomology.homeomorphHomologyEquiv
      (complSingletonTraceHomeomorph (show y ∉ T₂ from fun h => lt_irrefl (y 0) h)) k).injective.subsingleton
  exact homology_subsingleton_of_isClopen hs k h₁ h₂

/-- The local homology of the model space `ℝⁿ` vanishes above degree `n`. -/
theorem euclidean_localVanishing (n : ℕ) : LocalVanishing (EuclideanSpace ℝ (Fin n)) n := by
  intro y i hi
  rcases n with _ | _ | m
  · -- the model space is a point and `{y}ᶜ = ∅`
    have hy : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Subsingleton.elim z y
    show Subsingleton (RelativeHomology _ ({y}ᶜ) i)
    rw [hy]
    have := SingularHomology.contractible_homology_subsingleton (EuclideanSpace ℝ (Fin 0)) i (by omega)
    exact (relativeHomologyEquivOfEmpty (EuclideanSpace ℝ (Fin 0)) i).symm.injective.subsingleton
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    apply relativeHomology_succ_subsingleton ({y}ᶜ) k
      (SingularHomology.contractible_homology_subsingleton _ _ (by omega))
    have := euclideanOne_punctured_homology_subsingleton y k (by omega)
    intro a b _
    exact Subsingleton.elim a b
  · exact localHomologyEuclidean_subsingleton m y i (by omega)

/-- The local homology of a `T₂` manifold modelled on `ℝⁿ` vanishes above degree `n`. -/
theorem localVanishing_of_charted (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] : LocalVanishing M n := by
  intro x i hi
  have := euclidean_localVanishing n (chartAt (EuclideanSpace ℝ (Fin n)) x x) i hi
  exact (localHomologyChartEquiv (n := n) x i).injective.subsingleton

section LocalToGlobal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- Lemma 3.27 for a chart-convex set, in every dimension. -/
theorem localToGlobal_of_isChartConvex {Q : Set M} (hQ : IsChartConvex e Q) :
    LocalToGlobal M n Qᶜ := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact LocalToGlobal.univ.congr (by simp)
  · have hball : ∀ i, IsHomologyBall M i Q := hQ.isHomologyBall
    refine ⟨fun i hi => ?_, fun α hα => ?_, fun s hs => ?_⟩
    · have := localVanishing_of_charted n M x₀ i hi
      exact (LinearEquiv.ofBijective _ (hball i x₀ hx₀)).injective.subsingleton
    · exact (hball n x₀ hx₀).1 (by rw [map_zero]; exact hα x₀ (not_not.mpr hx₀))
    · obtain ⟨α, hα⟩ := (hball n x₀ hx₀).2 (s x₀)
      refine ⟨α, fun x hx => ?_⟩
      exact eqOn_of_agree hQ.meetsBallsInBalls hQ.isPreconnected α hs hx₀ hα x (not_not.mp hx)

/-- Lemma 3.27 for a finite union of chart-convex sets of one chart, in every dimension. -/
theorem localToGlobal_of_isChartConvex_list (l : List (Set M)) (hl : ∀ Q ∈ l, IsChartConvex e Q) :
    LocalToGlobal M n (listUnion l)ᶜ :=
  LocalToGlobal.of_list {Q | IsChartConvex e Q}
    (fun _ hQ => ⟨hQ.isCompact, localToGlobal_of_isChartConvex hQ⟩)
    (fun _ hA _ hB => hA.inter hB) l.length l rfl hl

/-- Lemma 3.27 for a compact set inside a chart-convex set, in every dimension. -/
theorem localToGlobal_of_isCompact_subset {A D : Set M} (hA : IsCompact A)
    (hD : IsChartConvex e D) (hAD : A ⊆ D) : LocalToGlobal M n Aᶜ := by
  have hAs : A ⊆ e.source := hAD.trans hD.subset_source
  refine ⟨fun i hi => ?_, fun α hα => ?_, fun s hs => ?_⟩
  · refine ⟨fun α β => ?_⟩
    suffices h : ∀ α : RelativeHomology M Aᶜ i, α = 0 by rw [h α, h β]
    intro α
    obtain ⟨c, hc, rfl⟩ := relativeHomologyClass_surjective Aᶜ i α
    set C := chainSupport (((singularComplex M).d i (i - 1)).hom c) with hCdef
    have hCA : C ⊆ Aᶜ := chainSupport_subset_of_mem hc
    have hW : IsOpen Cᶜ := (isCompact_chainSupport _).isClosed.isOpen_compl
    obtain ⟨l, hl, hAl, hlW⟩ := exists_chartBall_list hA hAs hW (fun a ha h => hCA h ha)
    have hcK := boundary_mem_supported_compl_of_disjoint c hlW
    have hK := localToGlobal_of_isChartConvex_list l hl
    have hK0 : relativeHomologyClass (listUnion l)ᶜ i c hcK = 0 := (hK.vanish i hi).elim _ _
    rw [← restriction_relativeHomologyClass (Set.compl_subset_compl.mpr hAl) i c hcK, hK0, map_zero]
  · obtain ⟨c, hc, rfl⟩ := relativeHomologyClass_surjective Aᶜ n α
    set C := chainSupport (((singularComplex M).d n (n - 1)).hom c) with hCdef
    have hCA : C ⊆ Aᶜ := chainSupport_subset_of_mem hc
    have hCclosed : IsClosed C := (isCompact_chainSupport _).isClosed
    let W : Set M := {y | ∃ (_ : y ∈ e.source)
      (hyC : ((singularComplex M).d n (n - 1)).hom c ∈ supportedChainSubmodule {y}ᶜ (n - 1)),
        relativeHomologyClass {y}ᶜ n c hyC = 0}
    have hWC : W ⊆ Cᶜ := by
      rintro y ⟨_, hyC, _⟩ hyC'
      exact chainSupport_subset_of_mem hyC hyC' rfl
    have hWopen : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hys, hyC, hy0⟩
      have hyCc : y ∈ Cᶜ := hWC ⟨hys, hyC, hy0⟩
      obtain ⟨r, _, hrt, hrW, hyr⟩ := exists_chartBall hys
        (Filter.inter_mem (e.open_source.mem_nhds hys) (hCclosed.isOpen_compl.mem_nhds hyCc))
      set L := e.symm '' Metric.closedBall (e y) r with hLdef
      have hL : IsChartConvex e L := isChartConvex_symm_image_closedBall hrt
      have hLC : L ⊆ Cᶜ := hrW.trans Set.inter_subset_right
      have hcL := boundary_mem_supported_compl_of_disjoint c hLC
      have hyL : y ∈ L := interior_subset hyr
      have hL0 : relativeHomologyClass Lᶜ n c hcL = 0 := by
        apply (hL.isHomologyBall n y hyL).1
        rw [map_zero, ← pointRestriction_eq_localRestriction, pointRestriction,
          restriction_relativeHomologyClass]
        exact hy0
      apply Filter.mem_of_superset (isOpen_interior.mem_nhds hyr)
      intro z hz
      have hzL : z ∈ L := interior_subset hz
      refine ⟨hL.subset_source hzL, supportedChainSubmodule_mono
        (compl_subset_compl_singleton hzL) (n - 1) hcL, ?_⟩
      rw [← restriction_relativeHomologyClass (compl_subset_compl_singleton hzL) n c hcL, hL0, map_zero]
    have hAW : A ⊆ W := fun x hx => by
      refine ⟨hAs hx, supportedChainSubmodule_mono (compl_subset_compl_singleton hx) (n - 1) hc, ?_⟩
      rw [← restriction_relativeHomologyClass (compl_subset_compl_singleton hx) n c hc]
      exact hα x (not_not.mpr hx)
    obtain ⟨l, hl, hAl, hlW⟩ := exists_chartBall_list hA hAs hWopen hAW
    have hcK := boundary_mem_supported_compl_of_disjoint c (hlW.trans hWC)
    have hK := localToGlobal_of_isChartConvex_list l hl
    have hK0 : relativeHomologyClass (listUnion l)ᶜ n c hcK = 0 := by
      apply hK.unique
      intro x hx
      obtain ⟨_, hxC, hx0⟩ := hlW (not_not.mp hx)
      rw [pointRestriction, restriction_relativeHomologyClass]
      exact hx0
    rw [← restriction_relativeHomologyClass (Set.compl_subset_compl.mpr hAl) n c hcK, hK0, map_zero]
  · obtain ⟨α, hα⟩ := (localToGlobal_of_isChartConvex hD).exists_of_consistent s hs
    refine ⟨restriction (Set.compl_subset_compl.mpr hAD) n α, fun x hx => ?_⟩
    rw [pointRestriction_restriction]
    exact hα x fun h => hx (fun hxA => h (hAD hxA))

/-- **Lemma 3.27** (Hatcher, §3.3) for a compact set of a `T₂` manifold modelled on `ℝⁿ`, in
every dimension. -/
theorem localToGlobal_of_isCompact {A : Set M} (hA : IsCompact A) : LocalToGlobal M n Aᶜ := by
  have hball : ∀ a (_ : a ∈ A), ∃ D : Set M,
      IsChartConvex (chartAt (EuclideanSpace ℝ (Fin n)) a) D ∧ a ∈ interior D := by
    intro a _
    obtain ⟨r, _, hrt, _, har⟩ := exists_chartBall (mem_chart_source (EuclideanSpace ℝ (Fin n)) a)
      (Filter.univ_mem (f := 𝓝 a))
    exact ⟨_, isChartConvex_symm_image_closedBall hrt, har⟩
  choose D hD haD using hball
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun a ha => interior (D a ha))
    (fun a ha => isOpen_interior.mem_nhds (haD a ha))
  set l : List (Set M) := t.toList.map fun a => A ∩ D a.1 a.2 with hldef
  have hl : ∀ B ∈ l, B ∈ ChartCompact M n := by
    intro B hB
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨hA.inter_right (hD a.1 a.2).isCompact.isClosed, _, _, hD a.1 a.2, Set.inter_subset_right⟩
  have hAl : listUnion l = A := by
    apply Set.Subset.antisymm
    · exact listUnion_subset fun B hB => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
        exact Set.inter_subset_left
    · intro a ha
      obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (ht ha)
      exact subset_listUnion_of_mem (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩)
        ⟨ha, interior_subset hab⟩
  have h := LocalToGlobal.of_list (ChartCompact M n)
    (fun B hB => by
      obtain ⟨hBc, e, D', hD', hBD⟩ := hB
      exact ⟨hBc, localToGlobal_of_isCompact_subset hBc hD' hBD⟩)
    (fun B hB B' hB' => by
      obtain ⟨hBc, e, D', hD', hBD⟩ := hB
      exact ⟨hBc.inter_right hB'.1.isClosed, e, D', hD', Set.inter_subset_left.trans hBD⟩)
    l.length l rfl hl
  rw [hAl] at h
  exact h

/-- Lemma 3.27 for `A = M`, in every dimension. -/
theorem localToGlobal_empty [CompactSpace M] : LocalToGlobal M n (∅ : Set M) :=
  (localToGlobal_of_isCompact (isCompact_univ : IsCompact (Set.univ : Set M))).congr Set.compl_univ

end LocalToGlobal

/-! ### Transport to the quotient presentation and to Euclidean charts -/

/-- The restriction `H_n(X) → H_n(X, A)`. -/
def absoluteRestriction (X : TopCat.{0}) (A : Set X) (n : ℕ) : Hom X n →ₗ[ℤ] relativeHomology X A n :=
  (HomologicalComplex.homologyMap (CategoryTheory.Limits.cokernel.π
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (inclusion X A))) n).hom

/-- In the quotient presentation, the absolute restriction is the restriction from `H_n(X, ∅)`. -/
theorem relativeHomologyEquiv_absoluteRestriction (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (z : Hom X n) :
    relativeHomologyEquiv X A n (absoluteRestriction X A n z) =
      restriction (Set.empty_subset A) n (relativeHomologyEquivOfEmpty X n z) := by
  have hl : relativeHomologyEquiv X A n (absoluteRestriction X A n z) =
      relativeProjectionHomologyMap A n z := by
    simp only [relativeHomologyEquiv, homologyEquivOfIso_apply, absoluteRestriction]
    change ((HomologicalComplex.homologyMap (CategoryTheory.Limits.cokernel.π
      (chainFunctor.map (inclusion X A))) n) ≫
        HomologicalComplex.homologyMap (relativeChainsIso X A).hom n).hom z = _
    rw [← HomologicalComplex.homologyMap_comp, π_relativeChainsIso_hom]
    rfl
  refine hl.trans ?_
  have h := LinearMap.congr_fun (relativeHomologyMap_relativeProjectionHomologyMap
    (ContinuousMap.id X) (Set.mapsTo_empty _ A) n) z
  simp only [LinearMap.coe_comp, SingularHomology.singularHomologyMap_id] at h
  rw [restriction_eq _ (Set.mapsTo_empty _ A)]
  exact h.symm

/-- The Euclidean charts of a manifold modelled on `Fin n → ℝ`. -/
@[instance_reducible]
def euclideanChartedSpace (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.isOpenEmbedding.singletonChartedSpace
  ChartedSpace.comp (EuclideanSpace ℝ (Fin n)) (Fin n → ℝ) M

/-- The local generators of an orientation, in the quotient presentation. -/
def orientationClass {X : TopCat.{0}} {n : ℕ} (o : Orientation X n) (x : X) : localHomology X x n :=
  relativeHomologyEquiv X ({x}ᶜ) n (o.localGenerator x 1)

theorem isGenerator_orientationClass {X : TopCat.{0}} {n : ℕ} (o : Orientation X n) (x : X) :
    IsGenerator (orientationClass o x) := by
  have h := span_singleton_symm_one_eq_top ((o.localGenerator x).trans (relativeHomologyEquiv X ({x}ᶜ) n)).symm
  rw [LinearEquiv.symm_symm] at h
  exact h

/-- The local generators of an orientation are locally consistent. -/
theorem isLocallyConsistent_orientationClass {X : TopCat.{0}} {n : ℕ} [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] (o : Orientation X n) :
    IsLocallyConsistent (orientationClass o) := by
  intro x
  obtain ⟨U, hxU, c, hc⟩ := o.compatible x
  obtain ⟨K, hK, hKU, hxK, hKb⟩ := exists_isHomologyBall (n := n) x (U.isOpen.mem_nhds hxU) n
  have hUK : (U : Set X)ᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hKU
  refine ⟨K, hK, hKb, hxK, restriction hUK n (relativeHomologyEquiv X _ n c), fun y hy => ?_⟩
  rw [localRestriction, restriction_restriction, orientationClass, ← hc ⟨y, hKU hy⟩]
  exact relativeHomologyEquiv_relativeRestriction X _ _ _ n c

/-- **The fundamental class** of a closed connected oriented `n`-manifold (Hatcher, Theorem 3.26):
the class of `H_n(X; ℤ)` restricting to the local generator at every point. -/
def fundamentalClass (n : ℕ) (X : TopCat.{0}) [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X] [ConnectedSpace X] (o : Orientation X n) : Hom X n :=
  letI := euclideanChartedSpace n X
  (relativeHomologyEquivOfEmpty X n).symm
    (Classical.choose ((localToGlobal_empty (n := n) (M := X)).exists_of_consistent
      (orientationClass o) (isLocallyConsistent_orientationClass o)))

theorem fundamentalClass_local (n : ℕ) (X : TopCat.{0}) [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X] [ConnectedSpace X] (o : Orientation X n) (x : X) :
    absoluteRestriction X ({x}ᶜ) n (fundamentalClass n X o) = o.localGenerator x 1 := by
  let := euclideanChartedSpace n X
  apply (relativeHomologyEquiv X ({x}ᶜ) n).injective
  rw [relativeHomologyEquiv_absoluteRestriction, fundamentalClass, LinearEquiv.apply_symm_apply]
  exact Classical.choose_spec ((localToGlobal_empty (n := n) (M := X)).exists_of_consistent
    (orientationClass o) (isLocallyConsistent_orientationClass o)) x (Set.notMem_empty x)

theorem fundamentalClass_unique (n : ℕ) (X : TopCat.{0}) [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X] [ConnectedSpace X] (o : Orientation X n) (z : Hom X n)
    (hz : ∀ x, absoluteRestriction X ({x}ᶜ) n z = o.localGenerator x 1) :
    z = fundamentalClass n X o := by
  let := euclideanChartedSpace n X
  apply (relativeHomologyEquivOfEmpty X n).injective
  apply (localToGlobal_empty (n := n) (M := X)).eq_of_pointRestriction_eq
  intro x hx
  have h₁ := relativeHomologyEquiv_absoluteRestriction X ({x}ᶜ) n z
  have h₂ := relativeHomologyEquiv_absoluteRestriction X ({x}ᶜ) n (fundamentalClass n X o)
  rw [hz x] at h₁
  rw [fundamentalClass_local] at h₂
  exact h₁.symm.trans h₂

end FundamentalClass

/-! ## The degree of a covering on fundamental classes

For a covering `p : X → Y` of degree `m` of closed connected oriented manifolds preserving the
local orientations, `p_*[X] = m [Y]`: over `y`, the fibre `F = p⁻¹(y)` is finite, the class
`[X]|_(X, X ∖ F)` is the sum of the images of the local generators at the points of `F` through
sheets (Lemma 3.27 for the compact set `F`), and each of them maps to the local generator at `y`. -/

section CoverDegree

open ManifoldOrientation

/-- Restriction after a map of pairs is the map of pairs into the smaller pair. -/
theorem restriction_relativeHomologyMap_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B B' : Set Y} (hB : B ⊆ B') (hf : Set.MapsTo f A B) (n : ℕ)
    (a : RelativeHomology X A n) :
    restriction hB n (relativeHomologyMap f hf n a) = relativeHomologyMap f (hf.mono_right hB) n a := by
  rw [restriction_relativeHomologyMap f (subset_refl A) hB hf (hf.mono_right hB) n a,
    restriction_refl, LinearMap.id_apply]

/-- The class of `H_n(X, ∅)` of the fundamental class restricts to the local generators. -/
theorem restriction_fundamentalClass (n : ℕ) (X : TopCat.{0}) [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin n → ℝ) X] [CompactSpace X] [ConnectedSpace X] (o : Orientation X n) (x : X) :
    restriction (Set.empty_subset ({x}ᶜ)) n (relativeHomologyEquivOfEmpty X n (fundamentalClass n X o)) =
      orientationClass o x := by
  rw [← relativeHomologyEquiv_absoluteRestriction, fundamentalClass_local]
  rfl

theorem relativeHomologyEquivOfEmpty_nsmul (X : TopCat.{0}) (n m : ℕ) (z : Hom X n) :
    relativeHomologyEquivOfEmpty X n (m • z) = m • relativeHomologyEquivOfEmpty X n z :=
  map_nsmul (relativeHomologyEquivOfEmpty X n) m z

/-- Two classes of a closed oriented manifold with the same local restrictions are equal. -/
theorem eq_of_restriction_eq (n : ℕ) (X : TopCat.{0}) [T2Space X] [ChartedSpace (Fin n → ℝ) X]
    [CompactSpace X] (z w : Hom X n)
    (h : ∀ x : X, restriction (Set.empty_subset ({x}ᶜ)) n (relativeHomologyEquivOfEmpty X n z) =
      restriction (Set.empty_subset ({x}ᶜ)) n (relativeHomologyEquivOfEmpty X n w)) : z = w := by
  let := euclideanChartedSpace n X
  apply (relativeHomologyEquivOfEmpty X n).injective
  exact (localToGlobal_empty (n := n) (M := X)).eq_of_pointRestriction_eq fun x _ => h x

/-- A covering map from a compact space to a `T₁` space has finite fibres. -/
theorem finite_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T1Space Y] {p : X → Y} (hp : IsCoveringMap p) (y : Y) : {x | p x = y}.Finite := by
  have hc : IsCompact {x | p x = y} := (isClosed_singleton.preimage hp.continuous).isCompact
  exact hc.finite (IsDiscrete.of_openPartialHomeomorph p (fun _ h => h)
    fun x _ => ⟨coverSheet hp x, mem_coverSheet hp x, (coverSheet_eq hp x).symm⟩)

variable (n : ℕ) {X Y : TopCat.{0}} [T2Space X] (p : X ⟶ Y) (hp : IsCoveringMap p)

omit [T2Space X] in
/-- A sheet at a point of the fibre over `y` meets the fibre only in that point. -/
theorem coverSheet_mapsTo_compl_fiber {y : Y} (x : X) (hx : p x = y) :
    Set.MapsTo (subtypeInclusion (coverSheet hp x).source)
      ({(⟨x, mem_coverSheet hp x⟩ : (coverSheet hp x).source)}ᶜ) ({z : X | p z = y}ᶜ) := by
  intro v hv hpv
  apply hv
  rw [Set.mem_singleton_iff]
  exact Subtype.ext (coverSheet_injOn hp x v.2 (mem_coverSheet hp x) (hpv.trans hx.symm))

/-- The local class at `x` of the fibre, carried to `H_n(X, X ∖ F)` through the sheet at `x`. -/
def fiberClass {y : Y} (c : ∀ x : X, RelativeHomology X ({x}ᶜ) n) (x : X) (hx : p x = y) :
    RelativeHomology X ({z : X | p z = y}ᶜ) n :=
  relativeHomologyMap (subtypeInclusion (coverSheet hp x).source)
    (coverSheet_mapsTo_compl_fiber p hp x hx) n
    ((sheetInclusionEquiv (coverSheet hp x).open_source ⟨x, mem_coverSheet hp x⟩ n).symm (c x))

theorem pointRestriction_fiberClass_self {y : Y} (c : ∀ x : X, RelativeHomology X ({x}ᶜ) n)
    (x : X) (hx : p x = y) (hx' : x ∉ ({z : X | p z = y}ᶜ)) :
    pointRestriction hx' n (fiberClass n p hp c x hx) = c x := by
  rw [fiberClass, pointRestriction, restriction_relativeHomologyMap_apply]
  exact (sheetInclusionEquiv (coverSheet hp x).open_source ⟨x, mem_coverSheet hp x⟩ n).apply_symm_apply _

theorem pointRestriction_fiberClass_ne {y : Y} (c : ∀ x : X, RelativeHomology X ({x}ᶜ) n)
    (x : X) (hx : p x = y) (x' : X) (hx' : x' ∉ ({z : X | p z = y}ᶜ)) (hne : x ≠ x') :
    pointRestriction hx' n (fiberClass n p hp c x hx) = 0 := by
  have hx'' : p x' = y := not_not.mp hx'
  have hV : Set.MapsTo (subtypeInclusion (coverSheet hp x).source) Set.univ ({x'}ᶜ) := by
    intro v _ hv
    apply hne
    rw [Set.mem_singleton_iff] at hv
    have hvx := coverSheet_injOn hp x v.2 (mem_coverSheet hp x)
      (by rw [show (v : X) = x' from hv, hx'', hx])
    rw [← hvx, show (v : X) = x' from hv]
  rw [fiberClass, pointRestriction, restriction_relativeHomologyMap_apply]
  have := relativeHomology_subsingleton_of_univ (X := (coverSheet hp x).source) n
  refine (relativeHomologyMap_comp_apply (ContinuousMap.id _) (subtypeInclusion _)
    (Set.mapsTo_univ _ _) hV (fun v _ => hV (Set.mem_univ v)) n _).symm.trans ?_
  rw [Subsingleton.elim (relativeHomologyMap (ContinuousMap.id _) (Set.mapsTo_univ _ _) n _) 0,
    map_zero]

theorem relativeHomologyMap_fiberClass {y : Y} (c : ∀ x : X, RelativeHomology X ({x}ᶜ) n) (x : X)
    (hx : p x = y) (hmaps : Set.MapsTo p.hom ({z : X | p z = y}ᶜ) ({y}ᶜ)) :
    relativeHomologyMap p.hom hmaps n (fiberClass n p hp c x hx) =
      sheetLocalMap p.hom (coverSheet hp x).open_source (coverSheet_injOn hp x)
        ⟨x, mem_coverSheet hp x⟩ hx n (c x) := by
  rw [fiberClass, relativeHomologyMap_comp_apply _ _ _ _
    (sheetMap_mapsTo p.hom (coverSheet_injOn hp x) ⟨x, mem_coverSheet hp x⟩ hx)]
  rfl

variable [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
  [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]

/-- Through a sheet, a covering preserving the local orientations carries the local generator at
`x` to the local generator at `p x`. -/
theorem sheetLocalMap_orientationClass (oX : Orientation X n) (oY : Orientation Y n)
    (m : ℕ) (hm : ∀ y, Nat.card {x : X // p x = y} = m)
    (ho : localDegreePreserving n X Y oX oY p m hp hm) (x : X) {y : Y} (hx : p x = y) :
    sheetLocalMap p.hom (coverSheet hp x).open_source (coverSheet_injOn hp x)
        ⟨x, mem_coverSheet hp x⟩ hx n (orientationClass oX x) = orientationClass oY y := by
  subst hx
  have h := congrArg (relativeHomologyEquiv Y ({p x}ᶜ) n) (ho x)
  simp only [coverLocalMap, localCoverMapOfT1, localCoverMapAt, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearEquiv.apply_symm_apply] at h
  exact h

end CoverDegree

open ManifoldOrientation in
/-- **The degree of a covering on fundamental classes**: a covering `p : X → Y` of degree `m` of
closed connected oriented manifolds which preserves the local orientations satisfies
`p_*[X] = m [Y]`. -/
theorem cover_fundamentalClass (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (oX : Orientation X n) (oY : Orientation Y n) (p : X ⟶ Y)
    (m : ℕ) (hp : IsCoveringMap p) (hm : ∀ y, Nat.card {x : X // p x = y} = m) (ho : localDegreePreserving n X Y oX oY p m hp hm) :
    pushforward p n (fundamentalClass n X oX) = m • fundamentalClass n Y oY := by
  apply eq_of_restriction_eq n Y
  intro y
  have hFfin := finite_fiber hp y
  have : Fintype {z : X | p z = y} := hFfin.fintype
  let := euclideanChartedSpace n X
  have hβ : restriction (Set.empty_subset ({z : X | p z = y}ᶜ)) n
      (relativeHomologyEquivOfEmpty X n (fundamentalClass n X oX)) =
        ∑ x : {z : X | p z = y}, fiberClass n p hp (orientationClass oX) x.1 x.2 := by
    apply (localToGlobal_of_isCompact (n := n) (M := X)
      (by simpa using hFfin.isCompact)).eq_of_pointRestriction_eq
    intro x hx
    rw [pointRestriction_restriction, map_sum,
      Finset.sum_eq_single (⟨x, not_not.mp hx⟩ : {z : X | p z = y})]
    · rw [pointRestriction_fiberClass_self]
      exact restriction_fundamentalClass n X oX x
    · intro b _ hb
      exact pointRestriction_fiberClass_ne n p hp _ b.1 b.2 x hx fun h => hb (Subtype.ext h)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hmaps : Set.MapsTo p.hom ({z : X | p z = y}ᶜ) ({y}ᶜ) := fun z hz hzy => hz hzy
  have hpush : relativeHomologyEquivOfEmpty Y n (pushforward p n (fundamentalClass n X oX)) =
      relativeHomologyMap p.hom (Set.mapsTo_empty _ _) n
        (relativeHomologyEquivOfEmpty X n (fundamentalClass n X oX)) :=
    (LinearMap.congr_fun (relativeHomologyMap_relativeProjectionHomologyMap p.hom
      (Set.mapsTo_empty _ _) n) (fundamentalClass n X oX)).symm
  rw [hpush, restriction_relativeHomologyMap p.hom (Set.empty_subset _) (Set.empty_subset _) _ hmaps,
    hβ, map_sum, relativeHomologyEquivOfEmpty_nsmul, map_nsmul, restriction_fundamentalClass]
  have hterm : ∀ x : {z : X | p z = y},
      relativeHomologyMap p.hom hmaps n (fiberClass n p hp (orientationClass oX) x.1 x.2) =
        orientationClass oY y := fun x =>
    (relativeHomologyMap_fiberClass n p hp _ x.1 x.2 hmaps).trans
      (sheetLocalMap_orientationClass n p hp oX oY m hm ho x.1 x.2)
  have hcard : Fintype.card {z : X | p z = y} = m := by
    rw [← hm y]
    exact (Nat.card_eq_fintype_card (α := {z : X | p z = y})).symm
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_const, Finset.card_univ, hcard]

/-- **The cup pairing of a covering**: for a covering `p : X → Y` of degree `m` preserving the
local orientations, `⟨p^*a ∪ p^*b, [X]⟩ = m ⟨a ∪ b, [Y]⟩`. -/
theorem cover_pairing (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (oX : Orientation X n) (oY : Orientation Y n) (p : X ⟶ Y)
    (m : ℕ) (hp : IsCoveringMap p) (hm : ∀ y, Nat.card {x : X // p x = y} = m) (ho : localDegreePreserving n X Y oX oY p m hp hm)
    (r s : ℕ) (hrs : r+s=n) (a : Coh Y r) (b : Coh Y s) :
    evaluation X n (cast (by rw [hrs]) (cup X r s (pullback p r a) (pullback p s b)))
      (fundamentalClass n X oX) =
    m * evaluation Y n (cast (by rw [hrs]) (cup Y r s a b)) (fundamentalClass n Y oY) := by
  subst hrs
  simp only [cast_eq]
  rw [cup_pullback, evaluation_pullback,
    cover_fundamentalClass (r + s) X Y oX oY p m hp hm ho, map_nsmul, nsmul_eq_mul]

end OrientedManifoldCohomology

end
