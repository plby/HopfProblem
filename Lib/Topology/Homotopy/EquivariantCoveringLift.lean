/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Topology.Homotopy.QuotientCoveringSpace
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Equivariance of maps between principal covering spaces

A continuous map between principal covering spaces which covers a map of the bases is determined
by its value at one point.  Consequently, if the map intertwines one deck transformation at that
point, it intertwines that deck transformation everywhere.  An intertwining relation for all deck
transformations at one point therefore makes the map equivariant globally.

Existence and uniqueness of a based lift from a simply connected, locally path-connected source
are already supplied by `IsCoveringMap.existsUnique_continuousMap_lifts` in Mathlib.  The results
below are the complementary deck-equivariance step.

`IsCoveringMap.liftHomotopy_equivariant`: the lift of an invariant homotopy starting at an
equivariant map is equivariant at every time, by uniqueness of homotopy lifting.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 1.34 (unique lifting) and §1.3 (normal covering
  spaces and deck transformations)
-/

@[expose] public section

noncomputable section

open Function

namespace IsQuotientCoveringMap

universe uG uH uE uE' uX uY

variable {G : Type uG} {H : Type uH} {E : Type uE} {E' : Type uE'}
  {X : Type uX} {Y : Type uY}
  [Group G] [Group H]
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G E] [MulAction H E']
  {p : E → X} {q : E' → Y}

/-- If a map between principal covering spaces intertwines a deck transformation at one point,
then it intertwines that deck transformation everywhere.

The source and target covers may have different bases.  The map `r` relates them through
`q (F e) = r (p e)`; no continuity hypothesis on `r` is needed for this uniqueness argument
(Hatcher, *Algebraic Topology*, Prop. 1.34). -/
theorem lift_eq_smul_of_eq_at
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q H)
    [PreconnectedSpace E]
    (r : X → Y) (F : C(E, E')) (hF : ∀ e, q (F e) = r (p e))
    (rho : G →* H) (g : G) (e₀ e : E)
    (h₀ : F (g • e₀) = rho g • F e₀) :
    F (g • e) = rho g • F e := by
  have hleft : Continuous (fun x : E ↦ F (g • x)) :=
    F.continuous.comp (hp.continuous_const_smul g)
  have hright : Continuous (fun x : E ↦ rho g • F x) :=
    (hq.continuous_const_smul (rho g)).comp F.continuous
  have hproj : q ∘ (fun x : E ↦ F (g • x)) = q ∘ (fun x : E ↦ rho g • F x) := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, hF, hq.map_smul, hF, hp.map_smul]
  exact congrFun (hq.isCoveringMap.eq_of_comp_eq hleft hright hproj e₀ h₀) e

/-- A based map between principal covering spaces is globally equivariant if it intertwines every
deck transformation at the chosen basepoint. -/
theorem lift_equivariant_of_eq_at
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q H)
    [PreconnectedSpace E]
    (r : X → Y) (F : C(E, E')) (hF : ∀ e, q (F e) = r (p e))
    (rho : G →* H) (e₀ : E)
    (h₀ : ∀ g, F (g • e₀) = rho g • F e₀)
    (g : G) (e : E) :
    F (g • e) = rho g • F e :=
  hp.lift_eq_smul_of_eq_at hq r F hF rho g e₀ e (h₀ g)

end IsQuotientCoveringMap

namespace IsCoveringMap
universe u v w g h

set_option linter.unusedVariables false in
/-- **Equivariance of lifted homotopies.** Let `p : E → X` be a covering map on which `Γ` acts by
deck transformations, `Δ` act on `A`, and `d : Δ →* Γ`.  If `f : A → E` is `d`-equivariant and
the homotopy `K` of `p ∘ f` is `Δ`-invariant, then its lift starting at `f` is `d`-equivariant at
every time: both sides are lifts of `K` starting at `f (δ • a) = d δ • f a`. -/
theorem liftHomotopy_equivariant {E : Type u} {X : Type v} {A : Type w}
    [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
    {Γ : Type g} {Δ : Type h} [Group Γ] [Group Δ]
    [MulAction Γ E] [MulAction Δ A]
    (hΓ : ∀ γ : Γ, Continuous (fun e : E => γ • e))
    (hΔ : ∀ δ : Δ, Continuous (fun a : A => δ • a))
    {p : E → X} (cov : IsCoveringMap p)
    (deck : ∀ (γ : Γ) (e : E), p (γ • e)=p e) (d : Δ →* Γ)
    (f : C(A,E)) (hf : ∀ (δ : Δ) (a : A), f (δ • a)=d δ • f a)
    (K : C(unitInterval × A,X)) (hzero : ∀ a, K (0,a)=p (f a))
    (hK : ∀ (s : unitInterval) (δ : Δ) (a : A), K (s,δ • a)=K (s,a)) (s : unitInterval)
    (δ : Δ) (a : A) :
    cov.liftHomotopy K f hzero (s,δ • a) = d δ • cov.liftHomotopy K f hzero (s,a) := by
  set L := cov.liftHomotopy K f hzero
  let H' : unitInterval × A → E := fun sa => (d δ)⁻¹ • L (sa.1, δ • sa.2)
  have hH' : H' = L := by
    refine (cov.eq_liftHomotopy_iff hzero H').2 ⟨fun a => ?_, ?_, fun a => ?_⟩
    · exact (hΓ (d δ)⁻¹).comp (L.continuous.comp
        (continuous_id.prodMk (continuous_const (y := δ • a))))
    · funext sa
      simp only [Function.comp_apply, H', deck]
      rw [← Function.comp_apply (f := p), cov.liftHomotopy_lifts, hK]
    · simp only [H', L, cov.liftHomotopy_zero, hf, inv_smul_smul]
  have := congrFun hH' (s, a)
  simp only [H'] at this
  rw [← this, smul_inv_smul]

end IsCoveringMap
