/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Complex.Quotient

/-!
# Orbit spaces of holomorphic actions with an invariant height

For a group acting on a complex manifold freely, properly discontinuously and by holomorphic
maps, the orbit space carries the quotient complex structure
(`RealizationFunctor.QuotientGeometry.atlas`), for which the orbit map is a holomorphic local
diffeomorphism (`atlas_local`); any two structures with this property agree
(`atlas_unique`). An invariant function descends to the orbit space (`height`, unique by
`height_unique`), and the orbit space of its nonvanishing locus is the nonvanishing locus of the
descended function (`punctureQuotient`).
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace QuotientGeometry

open ComplexGeometry

/-- The orbit space of an action. -/
abbrev Space (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X] :=
  MulAction.orbitRel.Quotient G X

/-- An invariant function on the space, read on the orbit space. -/
def height {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    (h : X → ℂ) (hi : ∀ (g : G) x, h (g • x) = h x) : Space G X → ℂ :=
  Quotient.lift h (by rintro x y ⟨g,rfl⟩; exact hi g y)

theorem height_mk {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    (h : X → ℂ) (hi : ∀ (g : G) x, h (g • x) = h x) (x : X) :
    height h hi (Quotient.mk _ x) = h x := rfl

/-- The quotient complex structure on the orbit space of a free, properly discontinuous,
holomorphic action. -/
def atlas {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [ProperlyDiscontinuousSMul G X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Atlas E X) (ha : ∀ g : G, Hol a.charts a.charts (fun x : X => g • x)) :
    Atlas E (Space G X) :=
  letI := a.charts
  haveI := a.manifold
  ⟨CoveringQuotient.chartedSpace (E := E)
      (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)),
    (ComplexManifold.quotient_isManifold
      (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)) ha).1⟩

/-- The orbit map is a holomorphic local diffeomorphism for the quotient structure. -/
theorem atlas_local {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X]
    [LocallyCompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsCancelSMul G X] [ProperlyDiscontinuousSMul G X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Atlas E X) (ha : ∀ g : G, Hol a.charts a.charts (fun x : X => g • x)) :
    letI := a.charts; letI := (atlas a ha).charts
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel G X)) := by
  letI := a.charts
  haveI := a.manifold
  exact (ComplexManifold.quotient_isManifold
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)) ha).2

/-- Two complex structures on the orbit space for which the orbit map is a holomorphic local
diffeomorphism are biholomorphic through the identity. -/
theorem atlas_unique {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Atlas E X) (b c : Atlas E (Space G X))
    (hb : letI := a.charts; letI := b.charts
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel G X)))
    (hc : letI := a.charts; letI := c.charts
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel G X))) :
    Bihol b.charts c.charts (Homeomorph.refl (Space G X)) := by
  letI := a.charts
  have hbc : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) X _ _ E _ _ E _ 𝓘(ℂ, E) (Space G X) _ b.charts 1
      (Quotient.mk (MulAction.orbitRel G X)) := by
    letI := b.charts; exact IsLocalDiffeomorph.contMDiff hb
  have hcc : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) X _ _ E _ _ E _ 𝓘(ℂ, E) (Space G X) _ c.charts 1
      (Quotient.mk (MulAction.orbitRel G X)) := by
    letI := c.charts; exact IsLocalDiffeomorph.contMDiff hc
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    exact @ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ X _ _
      (Space G X) _ b.charts 1 E _ _ (Space G X) _ c.charts _ id x (hb x) (hcc x)
  · obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    exact @ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ X _ _
      (Space G X) _ c.charts 1 E _ _ (Space G X) _ b.charts _ id x (hc x) (hbc x)

/-- The action restricted to the nonvanishing locus of an invariant function. -/
def puncturedAction {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    (h : X → ℂ) (hi : ∀ (g : G) x, h (g • x) = h x) : MulAction G {x : X // h x ≠ 0} where
  smul g x := ⟨g • x.val,by simpa only [hi] using x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g k x := Subtype.ext (mul_smul g k x.val)

/-- The orbit space of the nonvanishing locus of an invariant continuous function is the
nonvanishing locus of the descended function. -/
def punctureQuotient {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (h : X → ℂ) (hh : Continuous h)
    (hi : ∀ (g : G) x, h (g • x) = h x) :
    letI := puncturedAction h hi
    Space G {x : X // h x ≠ 0} ≃ₜ {q : Space G X // height h hi q ≠ 0} :=
  letI := puncturedAction h hi
  haveI : ContinuousConstSMul G {x : X // h x ≠ 0} :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  ComplexManifold.orbitHomeomorph (G := G)
    (fun x : {x : X // h x ≠ 0} =>
      (⟨Quotient.mk (MulAction.orbitRel G X) x.val, x.property⟩ :
        {q : Space G X // height h hi q ≠ 0}))
    ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk fun x => x.property)
    (by
      have hS : IsOpen {x : X | h x ≠ 0} := isOpen_ne_fun hh continuous_const
      have hmk : IsOpenMap (Quotient.mk (MulAction.orbitRel G X)) :=
        isOpenMap_quotient_mk'_mul
      intro U hU
      obtain ⟨V, hV, rfl⟩ := hU
      refine ⟨Quotient.mk (MulAction.orbitRel G X) '' (V ∩ {x | h x ≠ 0}),
        hmk _ (hV.inter hS), ?_⟩
      ext ⟨q, hq⟩
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, ⟨hxV, hx0⟩, rfl⟩
        exact ⟨⟨x, hx0⟩, hxV, rfl⟩
      · rintro ⟨x, hxV, hx⟩
        exact ⟨x.val, ⟨hxV, x.property⟩, congrArg Subtype.val hx⟩)
    (by
      rintro ⟨q, hq⟩
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact ⟨⟨x, hq⟩, rfl⟩)
    (by
      intro x y
      constructor
      · intro hxy
        have := Quotient.exact (congrArg Subtype.val hxy)
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 this)
        exact ⟨g⁻¹, Subtype.ext (by
          change y.val = g⁻¹ • x.val
          rw [← hg, inv_smul_smul])⟩
      · rintro ⟨g, rfl⟩
        refine Subtype.ext (Quotient.sound ?_)
        exact MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g⁻¹, by
          change g⁻¹ • g • x.val = x.val
          rw [inv_smul_smul]⟩))

theorem punctureQuotient_mk {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (h : X → ℂ) (hh : Continuous h)
    (hi : ∀ (g : G) x, h (g • x) = h x) (x : {x : X // h x ≠ 0}) :
    letI := puncturedAction h hi
    (punctureQuotient h hh hi (Quotient.mk _ x)).val = Quotient.mk _ x.val := rfl

/-- The descended function is the only function on the orbit space restricting to the given
one. -/
theorem height_unique {G X : Type u} [Group G] [TopologicalSpace X] [MulAction G X]
    (h : X → ℂ) (hi : ∀ (g : G) x, h (g • x) = h x) (f : Space G X → ℂ)
    (hf : ∀ x : X, f (Quotient.mk _ x) = h x) : f = height h hi := by
  funext q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact hf x

end QuotientGeometry

end RealizationFunctor
