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
import Lib.AlgebraicTopology.SingularHomology.Orientation.AllDimensions
import Lib.AlgebraicTopology.SingularHomology.Orientation.SimplexGenerator
import Lib.AlgebraicTopology.SingularHomology.LinearSphereAction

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

/-! ## The specified orientation of `ℝ⁴`

The positive coordinate generator `σ ∈ H₃(S³)` is the radial image of the boundary of the
simplex `[a₀, …, a₄]`, `a₀ = (-1, -1, -1, -1)`, `aⱼ = eⱼ`; it generates because the simplex is an
affine image of the standard simplex, whose class generates the local homology at the
barycentre (`SimplexGenerator.span_stdClass`).  The local generators of `ℝ⁴` are
`Ψₓ⁻¹(kσ)`, `Ψₓ` the connecting map followed by the radial retraction. -/

section EuclideanOrientation

/-- `ℝ⁴` in product coordinates. -/
abbrev Euclidean4 : Type :=
  Fin 4 → ℝ

/-- The identity on coordinates between the Euclidean and the product presentation of `ℝ⁴`. -/
def euclideanCoordinates : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Euclidean4 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

theorem euclideanCoordinates_apply (z : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) : euclideanCoordinates z j = z j :=
  rfl

/-- The local map of a homeomorphism. -/
def homeomorphLocalMap (n : ℕ) {X Y : TopCat.{0}} (F : X ≃ₜ Y) (x : X) : relativeHomology X ({x}ᶜ) n →ₗ[ℤ] relativeHomology Y ({F x}ᶜ) n :=
  (HomologicalComplex.homologyMap (relativeMap ({x}ᶜ) ({F x}ᶜ) (TopCat.ofHom ⟨F, F.continuous⟩) (by intro y hy h; exact hy (F.injective h))) n).hom

/-- The vertices `a₀ = (-1, -1, -1, -1)`, `aⱼ = eⱼ`. -/
def coordinateVertex (j : Fin 5) : EuclideanSpace ℝ (Fin 4) :=
  euclideanCoordinates.symm (fun k => if j.val = 0 then -1 else if j.val = k.val + 1 then 1 else 0)

/-- The point of the `j`-th face with barycentric coordinates `s`. -/
def coordinateFaceVector (j : Fin 5) (s : SingularChains.Simplex 3) : EuclideanSpace ℝ (Fin 4) :=
  ∑ k : Fin 4, (s k : ℝ) • coordinateVertex (j.succAbove k)

/-- The affine map `x ↦ x + (Σ xᵢ - 1)(1, 1, 1, 1)` carrying the standard simplex to
`[a₀, …, a₄]`. -/
def vertexAffine : SimplexGenerator.E 4 ≃ₜ SimplexGenerator.E 4 where
  toFun x := x + (∑ i, x i - 1) • euclideanCoordinates.symm (fun _ => 1)
  invFun z := z - ((∑ i, z i - 1) / 5) • euclideanCoordinates.symm (fun _ => 1)
  left_inv x := by
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp [euclideanCoordinates, Fin.sum_univ_four]
    ring
  right_inv z := by
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp [euclideanCoordinates, Fin.sum_univ_four]
    ring
  continuous_toFun := by
    have hs : Continuous fun x : SimplexGenerator.E 4 => ∑ i, x i - 1 :=
      (continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj i : SimplexGenerator.E 4 →L[ℝ] ℝ).continuous).sub continuous_const
    exact continuous_id.add (hs.smul continuous_const)
  continuous_invFun := by
    have hs : Continuous fun x : SimplexGenerator.E 4 => (∑ i, x i - 1) / 5 :=
      ((continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj i : SimplexGenerator.E 4 →L[ℝ] ℝ).continuous).sub continuous_const).div_const _
    exact continuous_id.sub (hs.smul continuous_const)

theorem vertexAffine_bary : vertexAffine (SimplexGenerator.bary 4) = 0 := by
  ext j
  simp [vertexAffine, SimplexGenerator.bary, euclideanCoordinates, Fin.sum_univ_four]
  norm_num

theorem vertexAffine_stdMap_face (j : Fin 5) (s : SingularChains.Simplex 3) :
    vertexAffine (SimplexGenerator.stdMap 4 (SingularChains.simplexFace 3 j s)) =
      coordinateFaceVector j s := by
  set t := SingularChains.simplexFace 3 j s
  have key : coordinateFaceVector j s = ∑ m : Fin 5, (t m : ℝ) • coordinateVertex m := by
    rw [Fin.sum_univ_succAbove _ j]
    simp only [t, SingularChains.simplexFace_apply_self, zero_smul, zero_add,
      SingularChains.simplexFace_apply_succAbove]
    rfl
  have hsum : ∑ l : Fin 4, (t l.succ : ℝ) = 1 - t 0 := by
    have h1 := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succ] at h1
    linarith
  rw [key]
  ext i
  have hl : vertexAffine (SimplexGenerator.stdMap 4 t) i = t i.succ + (1 - t 0 - 1) := by
    show (SimplexGenerator.stdMap 4 t) i + (∑ l, (SimplexGenerator.stdMap 4 t) l - 1) * 1 = _
    simp only [SimplexGenerator.stdMap_apply, hsum, mul_one]
  rw [hl]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp [coordinateVertex, euclideanCoordinates, Fin.sum_univ_five] <;> ring

theorem vertexAffine_ne {z : SimplexGenerator.E 4} (hz : z ≠ SimplexGenerator.bary 4) :
    vertexAffine z ≠ 0 := fun h => hz (vertexAffine.injective (h.trans vertexAffine_bary.symm))

/-- `vertexAffine` on the punctured spaces. -/
def vertexAffinePunctured : ({SimplexGenerator.bary 4}ᶜ : Set (SimplexGenerator.E 4)) ≃ₜ
    ({0}ᶜ : Set (SimplexGenerator.E 4)) where
  toFun z := ⟨vertexAffine z, vertexAffine_ne z.2⟩
  invFun z := ⟨vertexAffine.symm z, fun h => z.2 (by
    rw [Set.mem_singleton_iff] at h ⊢
    rw [← vertexAffine.apply_symm_apply z.1, h, vertexAffine_bary])⟩
  left_inv z := Subtype.ext (vertexAffine.symm_apply_apply z.1)
  right_inv z := Subtype.ext (vertexAffine.apply_symm_apply z.1)
  continuous_toFun := (vertexAffine.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (vertexAffine.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The radial projection of the boundary of `[a₀, …, a₄]` to the sphere. -/
def sphereFaceMap : C(({SimplexGenerator.bary 4}ᶜ : Set (SimplexGenerator.E 4)),
    SphereHomology.UnitSphere 3) :=
  (SimplexGenerator.radial 3 0).comp (⟨vertexAffinePunctured, vertexAffinePunctured.continuous⟩ : C(_, _))

theorem sphereFaceMap_bijective (n : ℕ) :
    Function.Bijective (singularHomologyMap sphereFaceMap n) := by
  have h := SingularHomology.singularHomologyMap_comp (⟨vertexAffinePunctured, vertexAffinePunctured.continuous⟩ : C(_, _))
    (SimplexGenerator.radial 3 0) n
  have h' : ⇑(singularHomologyMap sphereFaceMap n) =
      ⇑(singularHomologyMap (SimplexGenerator.radial 3 0) n) ∘
        ⇑(SingularHomology.homeomorphHomologyEquiv vertexAffinePunctured n) := by
    rw [sphereFaceMap, h]
    rfl
  rw [h']
  exact (SimplexGenerator.radial_bijective 2 0 n).comp (LinearEquiv.bijective _)

/-- The radially projected `j`-th face of `[a₀, …, a₄]`. -/
def coordinateRadialFace (j : Fin 5) : C(SingularChains.Simplex 3, SphereHomology.UnitSphere 3) :=
  sphereFaceMap.comp (SimplexGenerator.faceIn 3 j)

theorem coordinateRadialFace_apply (j : Fin 5) (s : SingularChains.Simplex 3) : (coordinateRadialFace j s).val = ‖coordinateFaceVector j s‖⁻¹ • coordinateFaceVector j s := by
  show ‖vertexAffine (SimplexGenerator.stdMap 4 (SingularChains.simplexFace 3 j s)) - 0‖⁻¹ •
    (vertexAffine (SimplexGenerator.stdMap 4 (SingularChains.simplexFace 3 j s)) - 0) = _
  rw [sub_zero, vertexAffine_stdMap_face]

/-- The coordinate cycle `Σ (-1)ʲ [a₀, …, âⱼ, …, a₄]` on `S³`. -/
def coordinateSphereCycle : SingularChains.Chains (SphereHomology.UnitSphere 3) 3 :=
  ∑ j : Fin 5, ((-1 : ℤ) ^ j.val) • SingularChains.simplexChain (SphereHomology.UnitSphere 3) 3 (coordinateRadialFace j)

theorem coordinateSphereCycle_eq :
    coordinateSphereCycle = inducedChain sphereFaceMap 3 (SimplexGenerator.liftedBoundary 3) := by
  rw [SimplexGenerator.liftedBoundary, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, inducedChain_simplex]
  rfl

theorem coordinateSphereCycle_closed : ((SingularChains.singularComplex (SphereHomology.UnitSphere 3)).d 3 2).hom coordinateSphereCycle = 0 := by
  rw [coordinateSphereCycle_eq, ← SimplexGenerator.inducedChain_boundary]
  have := SimplexGenerator.liftedBoundary_cycle 3
  change ((singularComplex _).d 3 2).hom (SimplexGenerator.liftedBoundary 3) = 0 at this
  rw [this, map_zero]

/-- The positive coordinate generator `σ ∈ H₃(S³)`. -/
def coordinateSphereGenerator : SingularMayerVietoris.SingularHomology (SphereHomology.UnitSphere 3) 3 :=
  SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex (SphereHomology.UnitSphere 3)) 3 (SingularMayerVietoris.ModuleHomology.mkCycle _ 3 coordinateSphereCycle coordinateSphereCycle_closed)

theorem coordinateSphereGenerator_eq :
    coordinateSphereGenerator = singularHomologyMap sphereFaceMap 3
      (pairConnecting (SimplexGenerator.E 4) ({SimplexGenerator.bary 4}ᶜ) 3
        (SimplexGenerator.stdClass 3)) := by
  rw [SimplexGenerator.pairConnecting_stdClass, SimplexGenerator.singularHomologyMap_cycleClass']
  unfold coordinateSphereGenerator
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  exact coordinateSphereCycle_eq

theorem span_coordinateSphereGenerator : Submodule.span ℤ {coordinateSphereGenerator} = ⊤ := by
  have hpc : Function.Bijective (pairConnecting (SimplexGenerator.E 4)
      ({SimplexGenerator.bary 4}ᶜ : Set (SimplexGenerator.E 4)) 3) :=
    ⟨pairConnecting_injective _ 3
      (SingularHomology.contractible_homology_subsingleton _ (3 + 1) (by omega)),
     pairConnecting_surjective _ 3
      (SingularHomology.contractible_homology_subsingleton _ 3 (by omega))⟩
  rw [coordinateSphereGenerator_eq]
  apply SimplexGenerator.span_map_equiv (LinearEquiv.ofBijective _ (sphereFaceMap_bijective 3))
  exact SimplexGenerator.span_map_equiv (LinearEquiv.ofBijective _ hpc) _
    (SimplexGenerator.span_stdClass 3)

theorem toSpanSingleton_coordinateSphereGenerator_bijective :
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ coordinateSphereGenerator) := by
  set e := SphereHomology.unitSphereHomologyTopEquiv 2
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hne : e coordinateSphereGenerator ≠ 0 := by
      intro h0
      have h1 : coordinateSphereGenerator = 0 := e.injective (h0.trans e.map_zero.symm)
      have htop := span_coordinateSphereGenerator
      rw [h1, Submodule.span_singleton_eq_bot.mpr rfl] at htop
      have := congrArg (fun S : Submodule ℤ _ => e.symm 1 ∈ S) htop
      simp only [Submodule.mem_bot, Submodule.mem_top, eq_iff_iff, iff_true] at this
      have := congrArg e this
      simp at this
    have := congrArg e hc
    rw [LinearMap.toSpanSingleton_apply, LinearEquiv.map_smul, map_zero, smul_eq_mul] at this
    exact (mul_eq_zero.mp this).resolve_right hne
  · intro y
    have hy : y ∈ Submodule.span ℤ {coordinateSphereGenerator} :=
      span_coordinateSphereGenerator ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, hc⟩

/-- The marking `k ↦ kσ` of `H₃(S³)`. -/
def coordinateSphereMarking : ℤ ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology (SphereHomology.UnitSphere 3) 3 :=
  LinearEquiv.ofBijective _ toSpanSingleton_coordinateSphereGenerator_bijective

theorem coordinateSphereMarking_apply (k : ℤ) : coordinateSphereMarking k = k • coordinateSphereGenerator :=
  (LinearMap.toSpanSingleton_apply _ _ _ _).trans (int_smul_eq_zsmul _ k _)

/-- The coordinate identification of the punctured spaces. -/
def coordinatesPunctured (x : Euclidean4) : ({x}ᶜ : Set Euclidean4) ≃ₜ
    ({euclideanCoordinates.symm x}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) where
  toFun z := ⟨euclideanCoordinates.symm z, fun h => z.2 (euclideanCoordinates.symm.injective h)⟩
  invFun z := ⟨euclideanCoordinates z, fun h => z.2 (by
    rw [Set.mem_singleton_iff] at h ⊢
    exact (euclideanCoordinates.symm_apply_apply z.1).symm.trans (congrArg _ h))⟩
  left_inv z := rfl
  right_inv z := rfl
  continuous_toFun := (euclideanCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (euclideanCoordinates.continuous.comp continuous_subtype_val).subtype_mk _

/-- The radial retraction `r_x(z) = (z - x)/‖z - x‖` of the punctured `ℝ⁴` onto `S³`. -/
def euclideanRadial (x : Euclidean4) : C(({x}ᶜ : Set Euclidean4), SphereHomology.UnitSphere 3) :=
  (SimplexGenerator.radial 3 (euclideanCoordinates.symm x)).comp
    (⟨coordinatesPunctured x, (coordinatesPunctured x).continuous⟩ : C(_, _))

theorem euclideanRadial_apply (x : Euclidean4) (z : ({x}ᶜ : Set Euclidean4)) : (euclideanRadial x z).val = ‖euclideanCoordinates.symm (z.val - x)‖⁻¹ • euclideanCoordinates.symm (z.val - x) := by
  show ‖euclideanCoordinates.symm z.val - euclideanCoordinates.symm x‖⁻¹ •
    (euclideanCoordinates.symm z.val - euclideanCoordinates.symm x) = _
  rw [← map_sub]

theorem euclideanRadial_bijective (x : Euclidean4) (n : ℕ) :
    Function.Bijective (singularHomologyMap (euclideanRadial x) n) := by
  have h := SingularHomology.singularHomologyMap_comp
    (⟨coordinatesPunctured x, (coordinatesPunctured x).continuous⟩ : C(_, _))
    (SimplexGenerator.radial 3 (euclideanCoordinates.symm x)) n
  have h' : ⇑(singularHomologyMap (euclideanRadial x) n) =
      ⇑(singularHomologyMap (SimplexGenerator.radial 3 (euclideanCoordinates.symm x)) n) ∘
        ⇑(SingularHomology.homeomorphHomologyEquiv (coordinatesPunctured x) n) := by
    rw [euclideanRadial, h]
    rfl
  rw [h']
  exact (SimplexGenerator.radial_bijective 2 _ n).comp (LinearEquiv.bijective _)

/-- `Ψₓ : H₄(ℝ⁴, ℝ⁴ ∖ x) ≅ H₃(S³)`, the connecting map followed by the radial retraction. -/
def euclideanPsi (x : Euclidean4) : relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4 ≃ₗ[ℤ] SingularMayerVietoris.SingularHomology (SphereHomology.UnitSphere 3) 3 :=
  (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({x}ᶜ) 4).trans
    ((RelativeSingularHomology.pairConnectingEquiv ({x}ᶜ : Set Euclidean4) 3
      (SingularHomology.contractible_homology_subsingleton _ (3 + 1) (by omega))
      (SingularHomology.contractible_homology_subsingleton _ 3 (by omega))).trans
      (LinearEquiv.ofBijective _ (euclideanRadial_bijective x 3)))

theorem euclideanPsi_apply (x : Euclidean4) (a : relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4) : euclideanPsi x a = SingularMayerVietoris.singularHomologyMap (euclideanRadial x) 3 (RelativeSingularHomology.pairConnecting Euclidean4 ({x}ᶜ) 3 (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({x}ᶜ) 4 a)) :=
  rfl

/-- The local generators `θ(x)(k) = Ψₓ⁻¹(kσ)` of `ℝ⁴`. -/
def euclideanLocalGenerator (x : Euclidean4) : ℤ ≃ₗ[ℤ] relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4 :=
  coordinateSphereMarking.trans (euclideanPsi x).symm

theorem euclideanLocalGenerator_normalization (x : Euclidean4) (k : ℤ) : euclideanPsi x (euclideanLocalGenerator x k) = k • coordinateSphereGenerator := by
  rw [euclideanLocalGenerator, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    coordinateSphereMarking_apply]

/-! ### Compatibility on Euclidean balls -/

/-- The Euclidean ball, in product coordinates. -/
def euclideanBall (c : Euclidean4) (R : ℝ) : Opens Euclidean4 :=
  ⟨euclideanCoordinates.symm ⁻¹' Metric.ball (euclideanCoordinates.symm c) R, Metric.isOpen_ball.preimage euclideanCoordinates.symm.continuous⟩

theorem mem_euclideanBall (c : Euclidean4) (R : ℝ) (z : Euclidean4) :
    z ∈ (euclideanBall c R : Set Euclidean4) ↔ ‖euclideanCoordinates.symm (z - c)‖ < R := by
  show dist (euclideanCoordinates.symm z) (euclideanCoordinates.symm c) < R ↔ _
  rw [dist_eq_norm, ← map_sub]

/-- The boundary sphere `u ↦ c + R u` of the ball. -/
def euclideanBallBoundary (c : Euclidean4) (R : ℝ) (hR : 0 < R) : C(SphereHomology.UnitSphere 3, ↥((euclideanBall c R : Set Euclidean4)ᶜ)) :=
  ⟨fun u => ⟨c + R • euclideanCoordinates u.val, by
    rw [Set.mem_compl_iff, mem_euclideanBall, add_sub_cancel_left, map_smul,
      ContinuousLinearEquiv.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
    exact lt_irrefl R⟩, by
    have : Continuous fun u : SphereHomology.UnitSphere 3 =>
        c + R • euclideanCoordinates (u : EuclideanSpace ℝ (Fin 4)) :=
      continuous_const.add ((euclideanCoordinates.continuous.comp continuous_subtype_val).const_smul R)
    exact this.subtype_mk _⟩

theorem euclideanBallBoundary_apply (c : Euclidean4) (R : ℝ) (hR : 0 < R) (u : SphereHomology.UnitSphere 3) : (euclideanBallBoundary c R hR u).val = c + R • euclideanCoordinates u.val :=
  rfl

/-- The connecting isomorphism of the pair `(ℝ⁴, ℝ⁴ ∖ U)`. -/
def ballConnectingEquiv (c : Euclidean4) (R : ℝ) :
    RelativeHomology Euclidean4 ((euclideanBall c R : Set Euclidean4)ᶜ) (3 + 1) ≃ₗ[ℤ]
      SingularHomology ↥((euclideanBall c R : Set Euclidean4)ᶜ) 3 :=
  RelativeSingularHomology.pairConnectingEquiv _ 3
    (SingularHomology.contractible_homology_subsingleton _ (3 + 1) (by omega))
    (SingularHomology.contractible_homology_subsingleton _ 3 (by omega))

theorem ball_compl_subset {c y : Euclidean4} {R : ℝ} (hy : y ∈ (euclideanBall c R : Set Euclidean4)) :
    (euclideanBall c R : Set Euclidean4)ᶜ ⊆ {y}ᶜ := by
  intro z hz h
  apply hz
  rw [Set.mem_singleton_iff.mp h]
  exact hy

theorem ballVector_ne (c y : Euclidean4) (R : ℝ) (hR : 0 < R)
    (hy : y ∈ (euclideanBall c R : Set Euclidean4)) (t : unitInterval)
    (u : SphereHomology.UnitSphere 3) :
    (1 - (t : ℝ)) • euclideanCoordinates.symm (c - y) + R • (u : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
  intro h
  have hw : ‖euclideanCoordinates.symm (c - y)‖ < R := by
    rw [← norm_neg, ← map_neg, neg_sub]
    exact (mem_euclideanBall c R y).mp hy
  have hu : ‖R • (u : EuclideanSpace ℝ (Fin 4))‖ = R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  have h2 : R • (u : EuclideanSpace ℝ (Fin 4)) = -((1 - (t : ℝ)) • euclideanCoordinates.symm (c - y)) :=
    eq_neg_of_add_eq_zero_right h
  have ht0 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  have ht1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
  have : ‖R • (u : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖euclideanCoordinates.symm (c - y)‖ := by
    rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  linarith

theorem ballVector_continuous (c y : Euclidean4) (R : ℝ) :
    Continuous fun p : unitInterval × SphereHomology.UnitSphere 3 =>
      (1 - (p.1 : ℝ)) • euclideanCoordinates.symm (c - y) + R • (p.2 : EuclideanSpace ℝ (Fin 4)) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
    ((continuous_subtype_val.comp continuous_snd).const_smul R)

/-- The homotopy `u ↦ ((1 - t)(c - y) + R u)/‖(1 - t)(c - y) + R u‖`, for `y` in the ball. -/
def ballSphereHomotopy (c y : Euclidean4) (R : ℝ) (hR : 0 < R)
    (hy : y ∈ (euclideanBall c R : Set Euclidean4)) :
    ContinuousMap.Homotopy ((euclideanRadial y).comp
        ((ContinuousMap.inclusion (ball_compl_subset hy)).comp (euclideanBallBoundary c R hR)))
      (ContinuousMap.id _) where
  toFun p := ⟨‖(1 - (p.1 : ℝ)) • euclideanCoordinates.symm (c - y) + R • (p.2 : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
      ((1 - (p.1 : ℝ)) • euclideanCoordinates.symm (c - y) + R • (p.2 : EuclideanSpace ℝ (Fin 4))), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ballVector_ne c y R hR hy p.1 p.2))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((ballVector_continuous c y R).norm.inv₀ fun p =>
      norm_ne_zero_iff.mpr (ballVector_ne c y R hR hy p.1 p.2)).smul (ballVector_continuous c y R)
  map_zero_left u := by
    apply Subtype.ext
    show _ = (euclideanRadial y ⟨c + R • euclideanCoordinates (u : EuclideanSpace ℝ (Fin 4)), _⟩ :
      EuclideanSpace ℝ (Fin 4))
    rw [euclideanRadial_apply]
    have : euclideanCoordinates.symm (c + R • euclideanCoordinates (u : EuclideanSpace ℝ (Fin 4)) - y) =
        (1 - ((0 : unitInterval) : ℝ)) • euclideanCoordinates.symm (c - y) +
          R • (u : EuclideanSpace ℝ (Fin 4)) := by
      rw [Set.Icc.coe_zero, sub_zero, one_smul, add_sub_right_comm, map_add, map_smul,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [this]
  map_one_left u := by
    apply Subtype.ext
    show ‖(1 - ((1 : unitInterval) : ℝ)) • euclideanCoordinates.symm (c - y) +
        R • (u : EuclideanSpace ℝ (Fin 4))‖⁻¹ • ((1 - ((1 : unitInterval) : ℝ)) •
        euclideanCoordinates.symm (c - y) + R • (u : EuclideanSpace ℝ (Fin 4))) = u
    rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      mem_sphere_zero_iff_norm.mp u.2, mul_one, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

theorem ballSphere_identity (c y : Euclidean4) (R : ℝ) (hR : 0 < R)
    (hy : y ∈ (euclideanBall c R : Set Euclidean4)) (h' : Set.MapsTo (ContinuousMap.id Euclidean4)
      ((euclideanBall c R : Set Euclidean4)ᶜ) ({y}ᶜ)) (σ : SingularHomology (SphereHomology.UnitSphere 3) 3) :
    singularHomologyMap (euclideanRadial y) 3
        (singularHomologyMap (RelativeSingularHomology.pairRestrict (ContinuousMap.id Euclidean4) h') 3
          (singularHomologyMap (euclideanBallBoundary c R hR) 3 σ)) = σ := by
  have hcomp := SingularHomology.homotopy_homologyMap (ballSphereHomotopy c y R hR hy) 3
  rw [SingularHomology.singularHomologyMap_comp, SingularHomology.singularHomologyMap_comp,
    SingularHomology.singularHomologyMap_id] at hcomp
  exact LinearMap.congr_fun hcomp σ

theorem ballClass_compatible (c y : Euclidean4) (R : ℝ) (hR : 0 < R)
    (hy : y ∈ (euclideanBall c R : Set Euclidean4))
    (h : (euclideanBall c R : Set Euclidean4)ᶜ ⊆ {y}ᶜ)
    (b : relativeHomology (TopCat.of Euclidean4) (euclideanBall c R : Set Euclidean4)ᶜ 4)
    (hb : b = (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4)
      ((euclideanBall c R : Set Euclidean4)ᶜ) 4).symm
      ((ballConnectingEquiv c R).symm
        (singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator))) :
    euclideanPsi y (relativeRestriction (TopCat.of Euclidean4) _ _ h 4 b) =
      coordinateSphereGenerator := by
  subst hb
  rw [euclideanPsi_apply, relativeHomologyEquiv_relativeRestriction, LinearEquiv.apply_symm_apply,
    RelativeSingularHomology.restriction_eq h h]
  have hnat := LinearMap.congr_fun (RelativeSingularHomology.pairConnecting_naturality
    (ContinuousMap.id Euclidean4) (h : Set.MapsTo (ContinuousMap.id Euclidean4)
      ((euclideanBall c R : Set Euclidean4)ᶜ) ({y}ᶜ)) 3)
    ((ballConnectingEquiv c R).symm
      (singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator))
  simp only [LinearMap.comp_apply] at hnat
  have hb : RelativeSingularHomology.pairConnecting Euclidean4 ((euclideanBall c R : Set Euclidean4)ᶜ) 3
      ((ballConnectingEquiv c R).symm
        (singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator)) =
      singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator :=
    (ballConnectingEquiv c R).apply_symm_apply _
  rw [hb] at hnat
  change singularHomologyMap (euclideanRadial y) 3 (RelativeSingularHomology.pairConnecting
    Euclidean4 ({y}ᶜ) 3 (RelativeSingularHomology.relativeHomologyMap (ContinuousMap.id Euclidean4)
      h (3 + 1) _)) = _
  rw [← hnat]
  exact ballSphere_identity c y R hR hy h _

/-- The class of `H₄(ℝ⁴, ℝ⁴ ∖ U)` on a Euclidean ball `U`, compatible with all local generators. -/
def euclideanBallClass (c : Euclidean4) (R : ℝ) (hR : 0 < R) : {a : relativeHomology (TopCat.of Euclidean4) (euclideanBall c R : Set Euclidean4)ᶜ 4 // ∀ y : euclideanBall c R, relativeRestriction (TopCat.of Euclidean4) (euclideanBall c R : Set Euclidean4)ᶜ ({y.val}ᶜ) (by intro z hz hzy; exact hz (hzy ▸ y.property)) 4 a = euclideanLocalGenerator y.val 1} :=
  ⟨(_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4)
      ((euclideanBall c R : Set Euclidean4)ᶜ) 4).symm
      ((ballConnectingEquiv c R).symm
        (singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator)), by
    intro y
    apply (euclideanPsi y.val).injective
    rw [euclideanLocalGenerator_normalization, one_smul]
    exact ballClass_compatible c y.val R hR y.property _ _ rfl
⟩

theorem euclideanBallClass_boundary (c : Euclidean4) (R : ℝ) (hR : 0 < R) : RelativeSingularHomology.pairConnecting Euclidean4 (euclideanBall c R : Set Euclidean4)ᶜ 3 (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) (euclideanBall c R : Set Euclidean4)ᶜ 4 (euclideanBallClass c R hR).val) = SingularMayerVietoris.singularHomologyMap (euclideanBallBoundary c R hR) 3 coordinateSphereGenerator := by
  show RelativeSingularHomology.pairConnecting Euclidean4 _ 3
    (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) _ 4
      ((_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) _ 4).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (ballConnectingEquiv c R).apply_symm_apply _

/-- The orientation of `ℝ⁴` given by the local generators `θ(x)`. -/
def euclideanOrientation : Orientation (TopCat.of Euclidean4) 4 :=
  { localGenerator := euclideanLocalGenerator
    compatible := by
      intro x
      refine ⟨euclideanBall x 1, ?_, (euclideanBallClass x 1 (by norm_num)).val, ?_⟩
      · change dist (euclideanCoordinates.symm x) (euclideanCoordinates.symm x) < 1
        simp
      · exact (euclideanBallClass x 1 (by norm_num)).property }

theorem euclideanOrientation_local (x : Euclidean4) (k : ℤ) : euclideanOrientation.localGenerator x k = euclideanLocalGenerator x k :=
  rfl

theorem euclideanPsi_translation (a x : Euclidean4) (b : relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4) :
    euclideanPsi (x + a) (homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4)
      (Homeomorph.addRight a) x b) = euclideanPsi x b := by
  have hf : Set.MapsTo (⟨Homeomorph.addRight a, (Homeomorph.addRight a).continuous⟩ : C(Euclidean4, Euclidean4))
      ({x}ᶜ) ({x + a}ᶜ) := by
    intro y hy h
    exact hy ((Homeomorph.addRight a).injective h)
  rw [euclideanPsi_apply]
  change singularHomologyMap (euclideanRadial (x + a)) 3 (RelativeSingularHomology.pairConnecting Euclidean4
    ({x + a}ᶜ) 3 (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({x + a}ᶜ) 4
      ((HomologicalComplex.homologyMap (relativeMap (X := TopCat.of Euclidean4)
        (Y := TopCat.of Euclidean4) ({x}ᶜ) ({x + a}ᶜ) (TopCat.ofHom ⟨Homeomorph.addRight a, (Homeomorph.addRight a).continuous⟩) hf) 4).hom b))) = _
  rw [relativeHomologyEquiv_relativeMap]
  have hnat := LinearMap.congr_fun (RelativeSingularHomology.pairConnecting_naturality
    (⟨Homeomorph.addRight a, (Homeomorph.addRight a).continuous⟩ : C(Euclidean4, Euclidean4)) hf 3)
    (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({x}ᶜ) 4 b)
  simp only [LinearMap.comp_apply] at hnat
  change singularHomologyMap (euclideanRadial (x + a)) 3 (RelativeSingularHomology.pairConnecting Euclidean4
    ({x + a}ᶜ) 3 (RelativeSingularHomology.relativeHomologyMap _ hf (3 + 1) _)) = _
  rw [← hnat, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  congr 2
  ext z
  rw [ContinuousMap.comp_apply, euclideanRadial_apply, euclideanRadial_apply,
    RelativeSingularHomology.pairRestrict_apply_coe]
  have hz : (⟨Homeomorph.addRight a, (Homeomorph.addRight a).continuous⟩ : C(Euclidean4, Euclidean4))
      z.val - (x + a) = z.val - x := add_sub_add_right_eq_sub _ _ _
  rw [hz]

/-- The Euclidean local generators are invariant under all translations. -/
theorem euclideanOrientation_translation (a x : Euclidean4) (k : ℤ) : homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4) (Homeomorph.addRight a) x (euclideanOrientation.localGenerator x k) = euclideanOrientation.localGenerator (x + a) k := by
  apply (euclideanPsi (x + a)).injective
  rw [euclideanPsi_translation, euclideanOrientation_local, euclideanOrientation_local,
    euclideanLocalGenerator_normalization, euclideanLocalGenerator_normalization]

/-! ### Positive affine maps preserve the Euclidean orientation -/

theorem positiveSphereAction (A : Euclidean4 ≃L[ℝ] Euclidean4) (hA : 0 < A.toLinearEquiv.toLinearMap.det) (a : SingularMayerVietoris.SingularHomology (SphereHomology.UnitSphere 3) 3) : SingularMayerVietoris.singularHomologyMap (LinearSphereAction.sphereMap ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).toContinuousLinearMap ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).injective) 3 a = a := by
  refine LinearSphereAction.homology_of_det_pos 2 ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm) ?_ 3 a
  have hdet : ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).toLinearEquiv.toLinearMap =
      euclideanCoordinates.symm.toLinearEquiv.toLinearMap ∘ₗ A.toLinearEquiv.toLinearMap ∘ₗ
        euclideanCoordinates.symm.toLinearEquiv.symm.toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [hdet, LinearMap.det_conj A.toLinearEquiv.toLinearMap euclideanCoordinates.symm.toLinearEquiv]
  exact hA

theorem normalize_smul_of_pos (v : EuclideanSpace ℝ (Fin 4)) {c : ℝ} (hc : 0 < c) :
    ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul, mul_inv, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc.ne', mul_one]

/-- The square relating `Ψ` at `x` and at `F x` for a homeomorphism `F` whose radial projections
are related by a map `g` of spheres. -/
theorem euclideanPsi_homeomorph (F : Euclidean4 ≃ₜ Euclidean4) (x : Euclidean4)
    (g : C(SphereHomology.UnitSphere 3, SphereHomology.UnitSphere 3))
    (hg : ∀ z : ({x}ᶜ : Set Euclidean4),
      (euclideanRadial (F x) ⟨F z, fun h => z.property (F.injective h)⟩ : EuclideanSpace ℝ (Fin 4)) =
        g (euclideanRadial x z))
    (b : relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4) :
    euclideanPsi (F x) (homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4)
      F x b) = singularHomologyMap g 3 (euclideanPsi x b) := by
  have hf : Set.MapsTo (⟨F, F.continuous⟩ : C(Euclidean4, Euclidean4)) ({x}ᶜ) ({F x}ᶜ) := by
    intro y hy h
    exact hy (F.injective h)
  rw [euclideanPsi_apply]
  change singularHomologyMap (euclideanRadial (F x)) 3 (RelativeSingularHomology.pairConnecting Euclidean4
    ({F x}ᶜ) 3 (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({F x}ᶜ) 4
      ((HomologicalComplex.homologyMap (relativeMap (X := TopCat.of Euclidean4)
        (Y := TopCat.of Euclidean4) ({x}ᶜ) ({F x}ᶜ) (TopCat.ofHom ⟨F, F.continuous⟩) hf) 4).hom b))) = _
  rw [relativeHomologyEquiv_relativeMap]
  have hnat := LinearMap.congr_fun (RelativeSingularHomology.pairConnecting_naturality
    (⟨F, F.continuous⟩ : C(Euclidean4, Euclidean4)) hf 3)
    (_root_.OrientedManifoldCohomology.relativeHomologyEquiv (TopCat.of Euclidean4) ({x}ᶜ) 4 b)
  simp only [LinearMap.comp_apply] at hnat
  change singularHomologyMap (euclideanRadial (F x)) 3 (RelativeSingularHomology.pairConnecting Euclidean4
    ({F x}ᶜ) 3 (RelativeSingularHomology.relativeHomologyMap _ hf (3 + 1) _)) = _
  rw [← hnat, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp,
    euclideanPsi_apply x b, ← LinearMap.comp_apply (singularHomologyMap g 3), ← SingularHomology.singularHomologyMap_comp]
  congr 2
  exact ContinuousMap.ext fun z => Subtype.ext (hg z)

/-- The square for a homeomorphism whose differences are given by a linear automorphism. -/
theorem euclideanPsi_of_linear_difference (F : Euclidean4 ≃ₜ Euclidean4) (A : Euclidean4 ≃L[ℝ] Euclidean4)
    (hF : ∀ z x, F z - F x = A (z - x)) (x : Euclidean4)
    (b : relativeHomology (TopCat.of Euclidean4) ({x}ᶜ) 4) :
    euclideanPsi (F x) (homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4)
      F x b) = singularHomologyMap (LinearSphereAction.sphereMap
        ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).toContinuousLinearMap
        ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).injective) 3 (euclideanPsi x b) := by
  refine euclideanPsi_homeomorph F x _ (fun z => ?_) b
  rw [euclideanRadial_apply]
  set w := euclideanCoordinates.symm (z.val - x)
  have hw : w ≠ 0 := by
    intro h
    apply z.property
    rw [Set.mem_singleton_iff, ← sub_eq_zero]
    exact euclideanCoordinates.symm.injective (h.trans (map_zero _).symm)
  have hB : ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm) w =
      euclideanCoordinates.symm (A (z.val - x)) := by
    show euclideanCoordinates.symm (A (euclideanCoordinates (euclideanCoordinates.symm (z.val - x)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  change _ = ‖((euclideanCoordinates.trans A).trans euclideanCoordinates.symm)
      (euclideanRadial x z : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
    ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm)
      (euclideanRadial x z : EuclideanSpace ℝ (Fin 4))
  rw [euclideanRadial_apply, map_smul, normalize_smul_of_pos _ (inv_pos.mpr (norm_pos_iff.mpr hw)),
    hB, hF]

theorem euclideanPsi_linear (A : Euclidean4 ≃L[ℝ] Euclidean4) (a : relativeHomology (TopCat.of Euclidean4) ({(0 : Euclidean4)}ᶜ) 4) : euclideanPsi (A 0) (homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4) A.toHomeomorph 0 a) = SingularMayerVietoris.singularHomologyMap (LinearSphereAction.sphereMap ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).toContinuousLinearMap ((euclideanCoordinates.trans A).trans euclideanCoordinates.symm).injective) 3 (euclideanPsi 0 a) :=
  euclideanPsi_of_linear_difference A.toHomeomorph A (fun z x => (map_sub A z x).symm) 0 a

/-- The affine homeomorphism `z ↦ A z + b`. -/
def affineHomeomorph (A : Euclidean4 ≃L[ℝ] Euclidean4) (b : Euclidean4) : Euclidean4 ≃ₜ Euclidean4 :=
  A.toHomeomorph.trans (Homeomorph.addRight b)

theorem affineHomeomorph_apply (A : Euclidean4 ≃L[ℝ] Euclidean4) (b z : Euclidean4) : affineHomeomorph A b z = A z + b :=
  rfl

theorem affineRecentered (A : Euclidean4 ≃L[ℝ] Euclidean4) (b x z : Euclidean4) (t : unitInterval) : affineHomeomorph A ((t : ℝ) • b) (z + x) - affineHomeomorph A ((t : ℝ) • b) x = A z := by
  rw [affineHomeomorph_apply, affineHomeomorph_apply, map_add]
  abel

theorem affineRecentered_nonzero (A : Euclidean4 ≃L[ℝ] Euclidean4) (b x z : Euclidean4) (t : unitInterval) (hz : z ≠ 0) : affineHomeomorph A ((t : ℝ) • b) (z + x) - affineHomeomorph A ((t : ℝ) • b) x ≠ 0 := by
  rw [affineRecentered]
  intro h
  exact hz (A.injective (h.trans (map_zero A).symm))

set_option linter.unusedVariables false in
/-- The recentred affine family `z ↦ F_t(z + x) - F_t(x)`, `F_t(z) = A z + t b`: pointwise the
constant linear map `A`. -/
def affineRecenteredHomotopy (A : Euclidean4 ≃L[ℝ] Euclidean4) (b x : Euclidean4) : ContinuousMap.Homotopy (⟨A, A.continuous⟩ : C(Euclidean4, Euclidean4)) (⟨A, A.continuous⟩ : C(Euclidean4, Euclidean4)) :=
  ContinuousMap.Homotopy.refl (⟨A, A.continuous⟩ : C(Euclidean4, Euclidean4))

theorem affineRecenteredHomotopy_apply (A : Euclidean4 ≃L[ℝ] Euclidean4) (b x z : Euclidean4) (t : unitInterval) : affineRecenteredHomotopy A b x (t,z) = affineHomeomorph A ((t : ℝ) • b) (z + x) - affineHomeomorph A ((t : ℝ) • b) x :=
  (affineRecentered A b x z t).symm

theorem euclideanOrientation_affine (A : Euclidean4 ≃L[ℝ] Euclidean4) (hA : 0 < A.toLinearEquiv.toLinearMap.det) (b x : Euclidean4) (k : ℤ) : homeomorphLocalMap 4 (X := TopCat.of Euclidean4) (Y := TopCat.of Euclidean4) (affineHomeomorph A b) x (euclideanOrientation.localGenerator x k) = euclideanOrientation.localGenerator (affineHomeomorph A b x) k := by
  apply (euclideanPsi (affineHomeomorph A b x)).injective
  rw [euclideanPsi_of_linear_difference (affineHomeomorph A b) A
      (fun z x => by rw [affineHomeomorph_apply, affineHomeomorph_apply, map_sub]; abel) x,
    euclideanOrientation_local, euclideanOrientation_local, euclideanLocalGenerator_normalization,
    euclideanLocalGenerator_normalization, positiveSphereAction A hA]

end EuclideanOrientation

/-! ### The local map of a covering and its naturality -/

section CoveringLocal

/-- The local map through a sheet is natural for homeomorphisms `F`, `H` with `p ∘ F = H ∘ p`. -/
theorem sheetLocalMap_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X]
    (p : C(X, Y)) (F : X ≃ₜ X) (H : Y ≃ₜ Y) (h : ∀ x, p (F x) = H (p x)) {V : Set X}
    (hV : IsOpen V) (hinj : Set.InjOn p V) (hFV : IsOpen (F '' V)) (hinj' : Set.InjOn p (F '' V))
    (x : X) (hx : x ∈ V) {y y' : Y} (hxy : p x = y) (hxy' : p (F x) = y')
    (hmF : Set.MapsTo (F : C(X, X)) ({x}ᶜ) ({F x}ᶜ)) (hmH : Set.MapsTo (H : C(Y, Y)) ({y}ᶜ) ({y'}ᶜ))
    (n : ℕ) (a : RelativeHomology X ({x}ᶜ) n) :
    sheetLocalMap p hFV hinj' ⟨F x, ⟨x, hx, rfl⟩⟩ hxy' n (relativeHomologyMap (F : C(X, X)) hmF n a) =
      relativeHomologyMap (H : C(Y, Y)) hmH n (sheetLocalMap p hV hinj ⟨x, hx⟩ hxy n a) := by
  obtain ⟨b, rfl⟩ := (sheetInclusionMap_bijective hV ⟨x, hx⟩ n).2 a
  let FV : C(V, F '' V) := ⟨fun v => ⟨F v, ⟨v, v.property, rfl⟩⟩,
    (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hFV_mapsTo : Set.MapsTo FV ({(⟨x, hx⟩ : V)}ᶜ) ({(⟨F x, ⟨x, hx, rfl⟩⟩ : F '' V)}ᶜ) := by
    intro v hv hv'
    apply hv
    rw [Set.mem_singleton_iff] at hv' ⊢
    exact Subtype.ext (F.injective (congrArg Subtype.val hv'))
  have h1 : (F : C(X, X)).comp (subtypeInclusion V) = (subtypeInclusion (F '' V)).comp FV := by
    ext; rfl
  have h2 : (sheetMap p (F '' V)).comp FV = (H : C(Y, Y)).comp (sheetMap p V) := by
    ext v; exact h v
  have hc1 : Set.MapsTo ((F : C(X, X)).comp (subtypeInclusion V)) ({(⟨x, hx⟩ : V)}ᶜ) ({F x}ᶜ) :=
    hmF.comp (ManifoldOrientation.mapsTo_subtypeInclusion_compl_singleton ⟨x, hx⟩)
  have hc2 : Set.MapsTo ((subtypeInclusion (F '' V)).comp FV) ({(⟨x, hx⟩ : V)}ᶜ) ({F x}ᶜ) :=
    h1 ▸ hc1
  have hc4 : Set.MapsTo ((H : C(Y, Y)).comp (sheetMap p V)) ({(⟨x, hx⟩ : V)}ᶜ) ({y'}ᶜ) :=
    hmH.comp (sheetMap_mapsTo p hinj ⟨x, hx⟩ hxy)
  have hc3 : Set.MapsTo ((sheetMap p (F '' V)).comp FV) ({(⟨x, hx⟩ : V)}ᶜ) ({y'}ᶜ) :=
    h2.symm ▸ hc4
  have stepA : relativeHomologyMap (F : C(X, X)) hmF n
      (sheetInclusionMap V ⟨x, hx⟩ n b) =
      sheetInclusionMap (F '' V) ⟨F x, ⟨x, hx, rfl⟩⟩ n (relativeHomologyMap FV hFV_mapsTo n b) := by
    rw [relativeHomologyMap_comp_apply _ _ _ _ hc1, relativeHomologyMap_comp_apply _ _ _ _ hc2]
    exact LinearMap.congr_fun (relativeHomologyMap_congr h1 hc1 hc2 n) b
  rw [stepA, sheetLocalMap_sheetInclusionMap, sheetLocalMap_sheetInclusionMap,
    relativeHomologyMap_comp_apply _ _ _ _ hc3, relativeHomologyMap_comp_apply _ _ _ _ hc4]
  exact LinearMap.congr_fun (relativeHomologyMap_congr h2 hc3 hc4 n) b

/-- The local map `H_n(X, X ∖ x) ≃ H_n(Y, Y ∖ p x)` of a covering, through a sheet. -/
def coveringLocalEquiv (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y) (hp : IsCoveringMap p) (x : X) : relativeHomology X ({x}ᶜ) n ≃ₗ[ℤ] relativeHomology Y ({p x}ᶜ) n :=
  _root_.OrientedManifoldCohomology.localCoverMapOfT1 n p hp x

theorem coveringLocalEquiv_sheet (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y) (hp : IsCoveringMap p) (x : X) {V : Set X} (hV : IsOpen V) (hinj : Set.InjOn p V) (hx : x ∈ V) (a : relativeHomology X ({x}ᶜ) n) : coveringLocalEquiv n p hp x a = (_root_.OrientedManifoldCohomology.relativeHomologyEquiv Y ({p x}ᶜ) n).symm (_root_.OrientedManifoldCohomology.sheetLocalMap p.hom hV hinj ⟨x,hx⟩ rfl n (_root_.OrientedManifoldCohomology.relativeHomologyEquiv X ({x}ᶜ) n a)) :=
  localCoverMapAt_apply n p hp x (p x) rfl hV hinj hx a

theorem localCoverMapAt_heq (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y)
    (hp : IsCoveringMap p) (x : X) {M : Type} [AddCommGroup M] [Module ℤ M] (f : M →ₗ[ℤ] relativeHomology X ({x}ᶜ) n)
    (y y' : Y) (e : y = y') (hxy : p x = y) (hxy' : p x = y') :
    HEq ((localCoverMapAt n p hp x y hxy).toLinearMap.comp f)
      ((localCoverMapAt n p hp x y' hxy').toLinearMap.comp f) := by
  subst e
  rfl

theorem coveringLocalEquiv_naturality (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y) (hp : IsCoveringMap p) (F : X ≃ₜ X) (H : Y ≃ₜ Y) (h : ∀ x, p (F x) = H (p x)) (x : X) : (coveringLocalEquiv n p hp (F x)).toLinearMap.comp (homeomorphLocalMap n F x) = cast (congrArg (fun y => relativeHomology X ({x}ᶜ) n →ₗ[ℤ] relativeHomology Y ({y}ᶜ) n) (h x).symm) ((homeomorphLocalMap n H (p x)).comp (coveringLocalEquiv n p hp x).toLinearMap) := by
  rw [eq_comm, cast_eq_iff_heq]
  refine HEq.trans ?_ (localCoverMapAt_heq n p hp (F x) (homeomorphLocalMap n F x) _ _ (h x).symm
    (h x) rfl)
  apply heq_of_eq
  ext a
  -- the sheets at `x` and `F x`
  set V := (coverSheet hp x).source
  have hV : IsOpen V := (coverSheet hp x).open_source
  have hinj : Set.InjOn p V := coverSheet_injOn hp x
  have hx : x ∈ V := mem_coverSheet hp x
  have hFV : IsOpen (F '' V) := F.isOpenMap V hV
  have hinj' : Set.InjOn p (F '' V) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
    rw [h, h] at hvw
    exact congrArg F (hinj hv hw (H.injective hvw))
  have hmF : Set.MapsTo (⟨F, F.continuous⟩ : C(X, X)) ({x}ᶜ) ({F x}ᶜ) :=
    homeomorph_mapsTo_compl_singleton F x
  have hmH : Set.MapsTo (⟨H, H.continuous⟩ : C(Y, Y)) ({p x}ᶜ) ({H (p x)}ᶜ) :=
    homeomorph_mapsTo_compl_singleton H (p x)
  apply (_root_.OrientedManifoldCohomology.relativeHomologyEquiv Y ({H (p x)}ᶜ) n).injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [localCoverMapAt_apply n p hp (F x) (H (p x)) (h x) hFV hinj' ⟨x, hx, rfl⟩,
    LinearEquiv.apply_symm_apply]
  change relativeHomologyEquiv Y ({H (p x)}ᶜ) n
    ((HomologicalComplex.homologyMap (relativeMap ({p x}ᶜ) ({H (p x)}ᶜ)
      (TopCat.ofHom ⟨H, H.continuous⟩) hmH) n).hom (coveringLocalEquiv n p hp x a)) = _
  rw [relativeHomologyEquiv_relativeMap, coveringLocalEquiv_sheet n p hp x hV hinj hx,
    LinearEquiv.apply_symm_apply]
  change _ = sheetLocalMap p.hom hFV hinj' ⟨F x, ⟨x, hx, rfl⟩⟩ (h x) n (relativeHomologyEquiv X ({F x}ᶜ) n
    ((HomologicalComplex.homologyMap (relativeMap ({x}ᶜ) ({F x}ᶜ)
      (TopCat.ofHom ⟨F, F.continuous⟩) hmF) n).hom a))
  rw [relativeHomologyEquiv_relativeMap]
  exact (sheetLocalMap_naturality p.hom F H h hV hinj hFV hinj' x hx rfl (h x) hmF hmH n _).symm

/-- The local map of a covering is invariant under deck homeomorphisms. -/
theorem localCoverMapAt_deck (n : ℕ) {X Y : TopCat.{0}} [T1Space X] [T1Space Y] (p : X ⟶ Y)
    (hp : IsCoveringMap p) (F : X ≃ₜ X) (hF : ∀ x, p (F x) = p x) (x : X) (y : Y) (hxy : p x = y)
    (a : relativeHomology X ({x}ᶜ) n) :
    localCoverMapAt n p hp (F x) y ((hF x).trans hxy) (homeomorphLocalMap n F x a) =
      localCoverMapAt n p hp x y hxy a := by
  set V := (coverSheet hp x).source
  have hV : IsOpen V := (coverSheet hp x).open_source
  have hxV : x ∈ V := mem_coverSheet hp x
  have hinj : Set.InjOn p V := coverSheet_injOn hp x
  have hgV : IsOpen (F '' V) := F.isOpenMap V hV
  have hinj' : Set.InjOn p (F '' V) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg F (hinj hv hw ((hF v).symm.trans (h.trans (hF w))))
  have hmaps : Set.MapsTo (F : C(X, X)) ({x}ᶜ) ({F x}ᶜ) := homeomorph_mapsTo_compl_singleton F x
  have hA := relativeHomologyEquiv_relativeMap ({x}ᶜ) ({F x}ᶜ)
    (TopCat.ofHom ⟨F, F.continuous⟩) hmaps n a
  rw [localCoverMapAt_apply n p hp (F x) y _ hgV hinj' ⟨x, hxV, rfl⟩,
    localCoverMapAt_apply n p hp x y hxy hV hinj hxV, homeomorphLocalMap, hA]
  congr 1
  exact sheetLocalMap_homeomorph p.hom F hF hV hinj hgV hinj' x hxV (F x) rfl hmaps hxy _ n _

section CoveringOrientation

variable (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (Γ : Type) [Group Γ] (ρ : Γ →* (X ≃ₜ X))
    (hdeck : ∀ g x, p (ρ g x) = p x)
    (horbit : ∀ x x', p x = p x' → ∃ g, ρ g x = x')
    (oX : Orientation X n)
    (hpres : ∀ g x, homeomorphLocalMap n (ρ g) x (oX.localGenerator x 1) = oX.localGenerator (ρ g x) 1)

omit [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y] in
include hpres horbit hdeck in
/-- The image of a local generator under the local map of the covering does not depend on the
lift. -/
theorem localCoverMapAt_generator (x x' : X) (y : Y) (hxy : p x = y) (hx'y : p x' = y) (k : ℤ) :
    localCoverMapAt n p hp x' y hx'y (oX.localGenerator x' k) =
      localCoverMapAt n p hp x y hxy (oX.localGenerator x k) := by
  obtain ⟨g, rfl⟩ := horbit x x' (hxy.trans hx'y.symm)
  have hk : ∀ z : X, oX.localGenerator z k = k • oX.localGenerator z 1 := by
    intro z
    rw [← map_zsmul, smul_eq_mul, mul_one]
  rw [hk, hk, map_zsmul, map_zsmul, ← hpres g x]
  congr 1
  exact localCoverMapAt_deck n p hp (ρ g) (hdeck g) x y hxy _

/-- The local generators of the descended orientation, through a chosen lift. -/
def coveringLocalGenerator (y : Y) : ℤ ≃ₗ[ℤ] relativeHomology Y ({y}ᶜ) n :=
  (oX.localGenerator (hs y).choose).trans (localCoverMapAt n p hp _ y (hs y).choose_spec)

omit [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y] in
include hpres horbit hdeck in
theorem coveringLocalGenerator_eq (x : X) (y : Y) (hxy : p x = y) (k : ℤ) :
    coveringLocalGenerator n X Y p hp hs oX y k =
      localCoverMapAt n p hp x y hxy (oX.localGenerator x k) :=
  localCoverMapAt_generator n X Y p hp Γ ρ hdeck horbit oX hpres x _ y hxy _ k

/-- The orientation of the base of a covering by a group of deck homeomorphisms transitive on the
fibres, descended from an invariant orientation of the total space. -/
def coveringOrientation (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (Γ : Type) [Group Γ] (ρ : Γ →* (X ≃ₜ X))
    (hdeck : ∀ g x, p (ρ g x) = p x)
    (horbit : ∀ x x', p x = p x' → ∃ g, ρ g x = x')
    (oX : Orientation X n)
    (hpres : ∀ g x, homeomorphLocalMap n (ρ g) x (oX.localGenerator x 1) = oX.localGenerator (ρ g x) 1) : Orientation Y n where
  localGenerator := coveringLocalGenerator n X Y p hp hs oX
  compatible y := by
    have hLC := locallyCompactSpace_of_charted n X
    set q := p with hq_def
    set x := (hs y).choose with hx_def
    have hxy : q x = y := (hs y).choose_spec
    obtain ⟨U, hxU, c, hc⟩ := oX.compatible x
    set V := (coverSheet hp x).source with hV_def
    have hV : IsOpen V := (coverSheet hp x).open_source
    have hxV : x ∈ V := mem_coverSheet hp x
    have hinj : Set.InjOn q V := coverSheet_injOn hp x
    obtain ⟨K, hK, hKc, hKUV⟩ :=
      exists_mem_nhds_isClosed_subset ((U.isOpen.inter hV).mem_nhds ⟨hxU, hxV⟩)
    have hKU : K ⊆ U := fun z hz => (hKUV hz).1
    have hKV : K ⊆ V := fun z hz => (hKUV hz).2
    have hqopen : IsOpenMap q := hp.isOpenMap
    refine ⟨⟨q '' interior K, hqopen _ isOpen_interior⟩,
      ⟨x, mem_interior_iff_mem_nhds.mpr hK, hxy⟩, ?_⟩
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
    change relativeRestriction _ _ _ hz n _ = coveringLocalGenerator n X Y p hp hs oX (q w) 1
    rw [coveringLocalGenerator_eq n X Y p hp hs Γ ρ hdeck horbit oX hpres w (q w) rfl,
      localCoverMapAt_apply n q hp w (q w) rfl hV hinj hwV]
    apply (relativeHomologyEquiv _ ({q w}ᶜ) n).injective
    rw [relativeHomologyEquiv_relativeRestriction, LinearEquiv.apply_symm_apply]
    simp only [TopologicalSpace.Opens.coe_mk]
    rw [LinearEquiv.apply_symm_apply, restriction_restriction hKint hz n c₃]
    have hUw : (U : Set X)ᶜ ⊆ {w}ᶜ := fun z hz hz' => hz (Set.mem_singleton_iff.mp hz' ▸ hwU)
    have hw1 : relativeHomologyEquiv X ({w}ᶜ) n (oX.localGenerator w 1) = restriction hUw n c' :=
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

end CoveringOrientation

theorem coveringOrientation_local (n : ℕ) (X Y : TopCat.{0}) [T2Space X] [T2Space Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (Γ : Type) [Group Γ] (ρ : Γ →* (X ≃ₜ X))
    (hdeck : ∀ g x, p (ρ g x) = p x)
    (horbit : ∀ x x', p x = p x' → ∃ g, ρ g x = x')
    (oX : Orientation X n)
    (hpres : ∀ g x, homeomorphLocalMap n (ρ g) x (oX.localGenerator x 1) = oX.localGenerator (ρ g x) 1) (x : X) (k : ℤ) : (coveringOrientation n X Y p hp hs Γ ρ hdeck horbit oX hpres).localGenerator (p x) k = coveringLocalEquiv n p hp x (oX.localGenerator x k) :=
  coveringLocalGenerator_eq n X Y p hp hs Γ ρ hdeck horbit oX hpres x (p x) rfl k

end CoveringLocal

/-! ### The torus orientation from the lattice covering -/

section TorusOrientation

attribute [local instance] _root_.EquivariantQuotientGeometry.latticeTranslation

/-- The integer translations of `ℝ⁴`. -/
def integerTranslations : Multiplicative (Fin 4 → ℤ) →* (Euclidean4 ≃ₜ Euclidean4) where
  toFun g := Homeomorph.addRight (fun j => ((Multiplicative.toAdd g) j : ℝ))
  map_one' := by
    ext x j
    simp
  map_mul' g h := by
    ext x j
    simp only [Homeomorph.coe_addRight, Homeomorph.mul_apply, toAdd_mul, Pi.add_apply,
      Int.cast_add]
    ring

theorem integerTranslations_apply (g : Multiplicative (Fin 4 → ℤ)) (x : Euclidean4) : integerTranslations g x = x + (fun j => ((Multiplicative.toAdd g) j : ℝ)) :=
  rfl

/-- The projection `ℝ⁴ → T⁴`. -/
def euclideanTorusProjection : TopCat.of Euclidean4 ⟶ torus 4 :=
  TopCat.ofHom ⟨_root_.EquivariantQuotientGeometry.unitTorusMk 4, _root_.EquivariantQuotientGeometry.continuous_unitTorusMk 4⟩

theorem euclideanTorusCover : IsCoveringMap euclideanTorusProjection :=
  (_root_.EquivariantQuotientGeometry.unitTorusCover 4).isCoveringMap

theorem euclideanTorusSurjective : Function.Surjective euclideanTorusProjection :=
  _root_.EquivariantQuotientGeometry.unitTorusMk_surjective 4

theorem euclideanTorusDeck (g : Multiplicative (Fin 4 → ℤ)) (x : Euclidean4) : euclideanTorusProjection (integerTranslations g x) = euclideanTorusProjection x :=
  (_root_.EquivariantQuotientGeometry.unitTorusMk_eq_iff 4 _ _).mpr
    ⟨Multiplicative.toAdd g, add_comm _ _⟩

theorem euclideanTorusOrbit (x y : Euclidean4) : euclideanTorusProjection x = euclideanTorusProjection y ↔ ∃ g, integerTranslations g x = y := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (_root_.EquivariantQuotientGeometry.unitTorusMk_eq_iff 4 y x).mp h.symm
    exact ⟨Multiplicative.ofAdd m, by rw [integerTranslations_apply, hm, add_comm]; rfl⟩
  · rintro ⟨g, rfl⟩
    exact (euclideanTorusDeck g x).symm

/-- The orientation of `T⁴` descended from the Euclidean orientation along the lattice
covering. -/
def torusOrientation : Orientation (torus 4) 4 :=
  by
    letI : ChartedSpace (Fin 4 → ℝ) (torus 4) := _root_.EquivariantQuotientGeometry.unitTorusAtlas 4
    exact coveringOrientation 4 (TopCat.of Euclidean4) (torus 4)
      euclideanTorusProjection euclideanTorusCover euclideanTorusSurjective
      (Multiplicative (Fin 4 → ℤ)) integerTranslations euclideanTorusDeck
      (fun x y h => (euclideanTorusOrbit x y).mp h) euclideanOrientation
      (fun _ x => euclideanOrientation_translation _ x 1)

theorem torusOrientation_local (x : Euclidean4) (k : ℤ) : torusOrientation.localGenerator (euclideanTorusProjection x) k = coveringLocalEquiv 4 euclideanTorusProjection euclideanTorusCover x (euclideanOrientation.localGenerator x k) :=
  coveringOrientation_local 4 (TopCat.of Euclidean4) (torus 4)
    euclideanTorusProjection euclideanTorusCover euclideanTorusSurjective
    (Multiplicative (Fin 4 → ℤ)) integerTranslations euclideanTorusDeck
    (fun x y h => (euclideanTorusOrbit x y).mp h) euclideanOrientation
    (fun _ x => euclideanOrientation_translation _ x 1) x k

end TorusOrientation

/-! ### Orientations of `ℝⁿ` under isotopies, and the legacy orientations -/

section EuclideanIsotopy

open Set ManifoldOrientation

/-- Maps of pairs `(X, A) → (Y, B)` whose restrictions `A → B` are homotopic induce the same map on
relative homology in positive degree when the homology of `Y` vanishes there (the connecting map
of `(Y, B)` is then injective). -/
theorem relativeHomologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B) (hg : MapsTo g A B)
    (H : (pairRestrict f hf).Homotopy (pairRestrict g hg)) (m : ℕ)
    (hY : Subsingleton (SingularHomology Y (m + 1))) :
    relativeHomologyMap f hf (m + 1) = relativeHomologyMap g hg (m + 1) := by
  apply LinearMap.ext
  intro a
  apply pairConnecting_injective B m hY
  have e1 := LinearMap.congr_fun (pairConnecting_naturality f hf m) a
  have e2 := LinearMap.congr_fun (pairConnecting_naturality g hg m) a
  simp only [LinearMap.comp_apply] at e1 e2
  rw [← e1, ← e2, SingularHomology.homotopy_homologyMap H m]

/-- **Homeomorphisms of `ℝⁿ` isotopic to the identity through maps of pairs preserve every
orientation**: if `F` is a homotopy from the identity to `e` carrying the complement of a compact
`K₁` into the complement of `K₂ ⊆ K₁`, with `x ∈ K₁` and `e x ∈ K₂`, then `e` carries `μ` at `x`
to `μ` at `e x`. -/
theorem homeomorph_cls_of_homotopy {n : ℕ} (hn : 2 ≤ n)
    (μ : ManifoldOrientation.Orientation (EuclideanSpace ℝ (Fin n)) n)
    (e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))} (hK₁ : IsCompact K₁) (hK : K₂ ⊆ K₁) (hx : x ∈ K₁)
    (hex : e x ∈ K₂) (F : C(unitInterval × EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)))
    (hF0 : ∀ y, F (0, y) = y) (hF1 : ∀ y, F (1, y) = e y)
    (hF : ∀ t y, y ∉ K₁ → F (t, y) ∉ K₂) :
    localHomologyHomeomorphEquiv e x n (μ.cls x) = μ.cls (e x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨α, hα⟩ := (LocalToGlobal.of_isCompact hn hK₁).exists_of_consistent μ.cls
    μ.isLocallyConsistent
  have hmap : MapsTo
      (e : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1)))) K₁ᶜ K₂ᶜ :=
    fun y hy => by
      have := hF 1 y hy
      rw [hF1] at this
      exact this
  have hid : MapsTo (ContinuousMap.id _) K₁ᶜ K₂ᶜ := fun y hy => compl_subset_compl.mpr hK hy
  let H : (pairRestrict (ContinuousMap.id _) hid).Homotopy
      (pairRestrict (e : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1)))) hmap) :=
    { toFun := fun p => ⟨F (p.1, p.2), hF p.1 p.2 p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (hF0 y)
      map_one_left := fun y => Subtype.ext (hF1 y) }
  have hsub : Subsingleton (SingularHomology (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :=
    SingularHomology.contractible_homology_subsingleton _ (m + 1) (by omega)
  have heq := relativeHomologyMap_eq_of_homotopy _ _ hid hmap H m hsub
  have hxc : x ∉ K₁ᶜ := not_not.mpr hx
  have hexc : e x ∉ K₁ᶜ := not_not.mpr (hK hex)
  have hpt : MapsTo (e : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1))))
      ({x}ᶜ) ({e x}ᶜ) := fun y hy h => hy (e.injective h)
  have hnat := LinearMap.congr_fun (restriction_comp_relativeHomologyMap
    (e : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1))))
    (subset_compl_singleton_of_notMem hxc)
    (subset_compl_singleton_of_notMem (show e x ∉ K₂ᶜ from not_not.mpr hex)) hmap hpt (m + 1)) α
  simp only [LinearMap.comp_apply] at hnat
  rw [← hα x hxc, ← hα (e x) hexc]
  change relativeHomologyMap
    (e : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1)))) hpt (m + 1) _ = _
  rw [← hnat, ← heq, ← restriction_eq (compl_subset_compl.mpr hK) hid]
  exact LinearMap.congr_fun (restriction_comp _ _ (m + 1)) α

/-- **Translations preserve every orientation of `ℝⁿ`.** -/
theorem translation_preserves_orientation {n : ℕ} (hn : 2 ≤ n)
    (μ : ManifoldOrientation.Orientation (EuclideanSpace ℝ (Fin n)) n)
    (v x : EuclideanSpace ℝ (Fin n)) :
    localHomologyHomeomorphEquiv (Homeomorph.addRight v) x n (μ.cls x) = μ.cls (x + v) := by
  have hv := norm_nonneg v
  refine homeomorph_cls_of_homotopy hn μ (Homeomorph.addRight v) x
    (K₁ := Metric.closedBall x (2 * ‖v‖ + 1)) (K₂ := Metric.closedBall x (‖v‖ + 1))
    (isCompact_closedBall _ _) (Metric.closedBall_subset_closedBall (by linarith))
    (Metric.mem_closedBall_self (by linarith)) ?_
    ⟨fun p => p.2 + ((p.1 : ℝ)) • v, by fun_prop⟩ (fun y => by simp) (fun y => by simp) ?_
  · change dist (x + v) x ≤ ‖v‖ + 1
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  · intro t y hy
    simp only [Metric.mem_closedBall, not_le, ContinuousMap.coe_mk] at hy ⊢
    have ht : ‖((t : ℝ)) • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left hv t.2.2
    have := dist_triangle y (y + ((t : ℝ)) • v) x
    rw [dist_self_add_right] at this
    linarith

/-- **Linear isomorphisms joined to the identity by a path of linear isomorphisms preserve every
orientation of `ℝⁿ`.** -/
theorem linearPath_preserves_orientation {n : ℕ} (hn : 2 ≤ n)
    (μ : ManifoldOrientation.Orientation (EuclideanSpace ℝ (Fin n)) n)
    (A : (EuclideanSpace ℝ (Fin n)) ≃L[ℝ] (EuclideanSpace ℝ (Fin n)))
    (P : Path (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A.toContinuousLinearMap)
    (hP : ∀ t, Function.Bijective (P t)) (x : EuclideanSpace ℝ (Fin n)) :
    localHomologyHomeomorphEquiv A.toHomeomorph x n (μ.cls x) = μ.cls (A x) := by
  -- a uniform lower bound `‖P t y‖ ≥ c ‖y‖`
  have hcont : Continuous fun p : unitInterval × EuclideanSpace ℝ (Fin n) => P p.1 p.2 :=
    (P.continuous.comp continuous_fst).clm_apply continuous_snd
  have hS : IsCompact
      ((Set.univ : Set unitInterval) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  have hne : ((Set.univ : Set unitInterval) ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty := by
    refine ⟨(0, EuclideanSpace.single ⟨0, by omega⟩ 1), mem_univ _, ?_⟩
    simp
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne (hcont.norm.continuousOn)
  set c := ‖P p₀.1 p₀.2‖ with hc
  have hc0 : 0 < c := by
    rw [hc, norm_pos_iff]
    intro h0
    have h1 : P p₀.1 p₀.2 = P p₀.1 0 := by rw [h0, map_zero]
    have h2 := (hP p₀.1).1 h1
    have : ‖p₀.2‖ = 1 := by simpa using hp₀.2
    rw [h2, norm_zero] at this
    exact zero_ne_one this
  have hbound : ∀ t (y : EuclideanSpace ℝ (Fin n)), c * ‖y‖ ≤ ‖P t y‖ := by
    intro t y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : (t, ‖y‖⁻¹ • y) ∈ (Set.univ : Set unitInterval) ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      refine ⟨mem_univ _, ?_⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn.ne']
    have h3 := isMinOn_iff.mp hmin _ hu
    dsimp only at h3
    rw [map_smul, norm_smul, norm_inv, norm_norm] at h3
    calc c * ‖y‖ ≤ (‖y‖⁻¹ * ‖P t y‖) * ‖y‖ := by gcongr
      _ = ‖P t y‖ := by field_simp
  set R₂ := ‖A x‖ + 1
  set R₁ := max (max (R₂ / c) R₂) ‖x‖
  refine homeomorph_cls_of_homotopy hn μ A.toHomeomorph x
    (K₁ := Metric.closedBall 0 R₁) (K₂ := Metric.closedBall 0 R₂)
    (isCompact_closedBall _ _) (Metric.closedBall_subset_closedBall (le_max_of_le_left
      (le_max_right _ _))) (by simp [R₁]) (by simp [R₂]) ⟨fun p => P p.1 p.2, hcont⟩
    (fun y => by simp) (fun y => by simp) ?_
  intro t y hy
  simp only [Metric.mem_closedBall, dist_zero_right, not_le, ContinuousMap.coe_mk] at hy ⊢
  have h1 : R₂ / c < ‖y‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have h2 : R₂ < c * ‖y‖ := by
    rw [div_lt_iff₀ hc0] at h1
    linarith
  exact lt_of_lt_of_le h2 (hbound t y)

/-- A legacy orientation (by local generators) as an orientation by local homology classes. -/
def orientationFromLegacy (M : Type) [TopologicalSpace M] (n : ℕ) [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (o : OrientedManifoldCohomology.Orientation (TopCat.of M) n) :
    ManifoldOrientation.Orientation M n :=
  { cls := OrientedManifoldCohomology.orientationClass o,
    isGenerator := OrientedManifoldCohomology.isGenerator_orientationClass o,
    isLocallyConsistent := OrientedManifoldCohomology.isLocallyConsistent_orientationClass o }

end EuclideanIsotopy

end OrientedManifoldCohomology

end
