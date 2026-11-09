/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.FreeProductDiagonal
import Lib.Geometry.Complex.PeriodBasics

/-!
# Complex quotients by free products acting over a properly discontinuous base

A free product acting holomorphically on a Hausdorff second-countable complex manifold `X`,
over a properly discontinuous action on a locally compact Hausdorff base, with every factor
acting freely, has a Hausdorff second-countable complex quotient for which the orbit map is a
holomorphic local diffeomorphism
(`RealizationFunctor.PeriodRealization.complexQuotient_of_biholomorphic_action`): the orbit map
is a quotient covering, and the quotient charts are the local inverses composed with the charts
of `X`.
-/

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace PeriodRealization

open ComplexGeometry

section Separation

variable {G : Type*} [Group G] {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  [MulAction G B] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyCompactSpace B] [ProperlyDiscontinuousSMul G B] [T2Space X]

/-- The orbit space of an action on a Hausdorff space is Hausdorff when the action covers a
properly discontinuous action on a locally compact space: two points in different orbits are
separated by excluding the finitely many group elements moving a compact neighbourhood of one
image to meet a compact neighbourhood of the other. -/
private theorem t2_orbit_of_proper_base (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : G) (x : X), p (g • x) = g • p x) :
    T2Space (MulAction.orbitRel.Quotient G X) := by
  rw [t2Space_iff_nhds]
  intro qx qy hne
  induction qx using Quotient.inductionOn with
  | h x =>
  induction qy using Quotient.inductionOn with
  | h y =>
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (p x)
  obtain ⟨V', hV'c, hV'⟩ := exists_compact_mem_nhds (p y)
  let Γ₀ := {γ : G | ((γ • ·) '' V ∩ V').Nonempty}
  have hfin : Γ₀.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hVc hV'c
  have : Finite Γ₀ := hfin.to_subtype
  have hsep : ∀ γ : Γ₀, γ.1 • x ≠ y := fun γ h =>
    hne (Quotient.sound ⟨γ.1⁻¹, by subst h; exact inv_smul_smul γ.1 x⟩)
  choose U W hU hW hUW using fun γ : Γ₀ => t2_separation_nhds (hsep γ)
  let U₀ : Set X := p ⁻¹' V ∩ ⋂ γ : Γ₀, (γ.1 • ·) ⁻¹' U γ
  let W₀ : Set X := p ⁻¹' V' ∩ ⋂ γ : Γ₀, W γ
  have hU₀ : U₀ ∈ 𝓝 x := Filter.inter_mem (hp.continuousAt hV)
    (Filter.iInter_mem.2 fun γ => (continuous_const_smul γ.1).continuousAt (hU γ))
  have hW₀ : W₀ ∈ 𝓝 y := Filter.inter_mem (hp.continuousAt hV')
    (Filter.iInter_mem.2 fun γ => hW γ)
  have hdisj : Disjoint (Quotient.mk (MulAction.orbitRel G X) '' U₀)
      (Quotient.mk (MulAction.orbitRel G X) '' W₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact hwu
    change γ • u = w at hγ
    have hγ₀ : γ ∈ Γ₀ := ⟨p w, ⟨p u, hu.1, by show γ • p u = p w; rw [← heq, hγ]⟩, hw.1⟩
    have h1 : γ • u ∈ U ⟨γ, hγ₀⟩ := (Set.mem_iInter.1 hu.2) ⟨γ, hγ₀⟩
    have h2 : w ∈ W ⟨γ, hγ₀⟩ := (Set.mem_iInter.1 hw.2) ⟨γ, hγ₀⟩
    rw [hγ] at h1
    exact (hUW ⟨γ, hγ₀⟩).le_bot ⟨h1, h2⟩
  have ho := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap
  exact ⟨_, ho.image_mem_nhds hU₀, _, ho.image_mem_nhds hW₀, hdisj⟩

end Separation

/-- The orbit map of a quotient covering by holomorphic deck transformations is a holomorphic
local diffeomorphism for the quotient charts. -/
private theorem covering_project_holomorphic {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    [IsManifold 𝓘(ℂ,E) 1 M]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  let Φ : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) M Q 1 :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (CoveringQuotient.localInverse hq x).symm
          (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq 1 hG).contMDiffOn
      contMDiffOn_invFun := CoveringQuotient.localInverse_holomorphic hq 1 hG x }
  refine ⟨Φ, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
  intro y _
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

theorem complexQuotient_of_biholomorphic_action
    {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
    {B X : Type w} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MulAction (Monoid.CoprodI H) B] [MulAction (Monoid.CoprodI H) X]
    [ContinuousConstSMul (Monoid.CoprodI H) B]
    [ContinuousConstSMul (Monoid.CoprodI H) X]
    [ProperlyDiscontinuousSMul (Monoid.CoprodI H) B]
    {d : ℕ} (a : Atlas (Fin d → ℂ) X)
    (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : Monoid.CoprodI H) (x : X), p (g • x) = g • p x)
    (hfactor : ∀ i (h : H i) (x : X), Monoid.CoprodI.of (M := H) h • x = x → h = 1)
    (hhol : ∀ g : Monoid.CoprodI H, Hol a.charts a.charts (fun x : X => g • x)) :
    ∃ b : Atlas (Fin d → ℂ) (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X),
      letI := a.charts
      letI := b.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ) 1
        (Quotient.mk (MulAction.orbitRel (Monoid.CoprodI H) X)) ∧
      T2Space (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X) := by
  letI := a.charts
  haveI := a.manifold
  have hq := FreeProductDiagonal.quotient_cover p hp heq hfactor
  have hG : ∀ g : Monoid.CoprodI H,
      ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin d → ℂ) 1 (fun x : X => g • x) := hhol
  refine ⟨⟨CoveringQuotient.chartedSpace (E := Fin d → ℂ) hq,
    CoveringQuotient.isManifold hq 1 hG⟩, covering_project_holomorphic hq hG,
    t2_orbit_of_proper_base p hp heq, ?_⟩
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := Monoid.CoprodI H) (T := X)).isQuotientMap
    |>.secondCountableTopology
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Monoid.CoprodI H) (T := X)).isOpenMap

end PeriodRealization

end RealizationFunctor
