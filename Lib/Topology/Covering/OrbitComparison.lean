/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.ContMDiff.Descent
import Mathlib.Topology.Homeomorph.Quotient
import Lib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Basic

/-!
# Descent of an orbit conjugacy

A homeomorphism `b : X ≃ₜ Y` carrying an equivalence relation `r` exactly onto `s`
(`r x y ↔ s (b x) (b y)`) descends to a homeomorphism `Quotient r ≃ₜ Quotient s` with
`[x] ↦ [b x]` (`relationHomeomorph`), the unique map with this formula. When both quotient maps
are local diffeomorphisms and `b` is a diffeomorphism, the descended map is a diffeomorphism.

Comparison maps of quotients: a map of quotient manifolds covered, through surjective local
diffeomorphisms, by a local diffeomorphism is a local diffeomorphism
(`RealizationFunctor.AffineQuotient.local_quotient_comparison`); a homeomorphism so covered is a
diffeomorphism (`RealizationFunctor.AffineQuotient.smooth_quotient_comparison`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace OrbitComparison
section
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homeomorphism of quotients induced by a relation-preserving homeomorphism. -/
def relationHomeomorph (r : Setoid X) (s : Setoid Y) (b : X ≃ₜ Y)
    (hb : ∀ x y, r.r x y ↔ s.r (b x) (b y)) : Quotient r ≃ₜ Quotient s :=
  Homeomorph.Quotient.congr b hb

theorem relationHomeomorph_mk (r : Setoid X) (s : Setoid Y) (b : X ≃ₜ Y)
    (hb : ∀ x y, r.r x y ↔ s.r (b x) (b y)) (x : X) :
    relationHomeomorph r s b hb (Quotient.mk r x) = Quotient.mk s (b x) := rfl

theorem relationHomeomorph_unique (r : Setoid X) (s : Setoid Y) (b : X ≃ₜ Y)
    (hb : ∀ x y, r.r x y ↔ s.r (b x) (b y)) (f : Quotient r → Quotient s)
    (hf : ∀ x, f (Quotient.mk r x) = Quotient.mk s (b x)) :
    f = relationHomeomorph r s b hb := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact hf x

open scoped ContDiff Manifold

theorem relationHomeomorph_smooth
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H J : Type*} [TopologicalSpace H] [TopologicalSpace J]
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ F J)
    [ChartedSpace H X] [ChartedSpace J Y]
    (r : Setoid X) (s : Setoid Y) [ChartedSpace H (Quotient r)] [ChartedSpace J (Quotient s)]
    (b : X ≃ₜ Y) (hb : ∀ x y, r.r x y ↔ s.r (b x) (b y))
    (hqr : IsLocalDiffeomorph I I ∞ (Quotient.mk r))
    (hqs : IsLocalDiffeomorph I' I' ∞ (Quotient.mk s))
    (hforward : ContMDiff I I' ∞ b) (hinverse : ContMDiff I' I ∞ b.symm) :
    ContMDiff I I' ∞ (relationHomeomorph r s b hb) ∧
    ContMDiff I' I ∞ (relationHomeomorph r s b hb).symm := by
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph I I I' hqr Quotient.mk_surjective ?_
    have : (relationHomeomorph r s b hb) ∘ Quotient.mk r = Quotient.mk s ∘ b := rfl
    rw [this]
    exact hqs.contMDiff.comp hforward
  · refine contMDiff_of_comp_surjective_localDiffeomorph I' I' I hqs Quotient.mk_surjective ?_
    have : (relationHomeomorph r s b hb).symm ∘ Quotient.mk s = Quotient.mk r ∘ b.symm := rfl
    rw [this]
    exact hqr.contMDiff.comp hinverse

end
end OrbitComparison

namespace RealizationFunctor

namespace AffineQuotient

open Topology Manifold
open scoped ContDiff

universe u v

/-- A map which agrees near a point with a local diffeomorphism at that point is a local
diffeomorphism there: restrict the partial diffeomorphism to the open set of agreement. -/
private theorem isLocalDiffeomorphAt_of_eventuallyEq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    [ChartedSpace F N] {n : WithTop ℕ∞} {f g : M → N} {y : M}
    (hg : IsLocalDiffeomorphAt 𝓘(𝕜,E) 𝓘(𝕜,F) n g y) (hfg : f =ᶠ[𝓝 y] g) :
    IsLocalDiffeomorphAt 𝓘(𝕜,E) 𝓘(𝕜,F) n f y := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := hg
  obtain ⟨O, hOf, hO, hyO⟩ := eventually_nhds_iff.1 hfg
  let Ψ : PartialDiffeomorph 𝓘(𝕜,E) 𝓘(𝕜,F) M N n :=
    { toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen O hO).toPartialEquiv
      open_source := (Φ.toOpenPartialHomeomorph.restrOpen O hO).open_source
      open_target := (Φ.toOpenPartialHomeomorph.restrOpen O hO).open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun z hz => hz.1
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun z hz => hz.1 }
  refine ⟨Ψ, ⟨hyΦ, hyO⟩, fun z hz => ?_⟩
  exact (hOf z hz.2).trans (hΦ hz.1)

/-- A map of quotients covered, through surjective local diffeomorphisms `p`, `q`, by a local
diffeomorphism `u` is locally `q ∘ u ∘ p⁻¹`, hence a local diffeomorphism. -/
private theorem isLocalDiffeomorph_of_square {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {X Y Q R : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace R]
    [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace E Q] [ChartedSpace E R]
    {n : WithTop ℕ∞} (p : X → Q) (q : Y → R) (u : X → Y) (e : Q → R)
    (hp : Function.Surjective p)
    (hp' : IsLocalDiffeomorph 𝓘(𝕜,E) 𝓘(𝕜,E) n p)
    (hq' : IsLocalDiffeomorph 𝓘(𝕜,E) 𝓘(𝕜,E) n q)
    (hu : IsLocalDiffeomorph 𝓘(𝕜,E) 𝓘(𝕜,E) n u)
    (hsquare : ∀ x, e (p x) = q (u x)) :
    IsLocalDiffeomorph 𝓘(𝕜,E) 𝓘(𝕜,E) n e := by
  intro y
  obtain ⟨x, rfl⟩ := hp y
  let pinv := (hp' x).localInverse
  have hinv : IsLocalDiffeomorphAt 𝓘(𝕜,E) 𝓘(𝕜,E) n pinv (p x) :=
    (hp' x).localInverse_isLocalDiffeomorphAt
  have hx : pinv (p x) = x := (hp' x).localInverse_left_inv (hp' x).localInverse_mem_target
  have h2 : IsLocalDiffeomorphAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (q ∘ u) (pinv (p x)) := by
    rw [hx]
    exact (hu x).comp (hg := hq' (u x))
  have hcomp : IsLocalDiffeomorphAt 𝓘(𝕜,E) 𝓘(𝕜,E) n (q ∘ u ∘ pinv) (p x) :=
    hinv.comp (hg := h2)
  refine isLocalDiffeomorphAt_of_eventuallyEq hcomp ?_
  filter_upwards [(hp' x).localInverse_eventuallyEq_right] with z hz
  change e z = q (u (pinv z))
  rw [← hsquare]
  exact congrArg e hz.symm

/-- A homeomorphism of quotient manifolds covered, through surjective local diffeomorphisms, by a
local diffeomorphism is a diffeomorphism. -/
theorem smooth_quotient_comparison {X Y Q R : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace R]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace E Q] [ChartedSpace E R]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [IsManifold 𝓘(ℝ,E) ∞ Q] [IsManifold 𝓘(ℝ,E) ∞ R]
    (p : X → Q) (q : Y → R) (u : X → Y) (e : Q ≃ₜ R)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hp' : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p)
    (hq' : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q)
    (hu : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u)
    (hsquare : ∀ x, e (p x) = q (u x)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e ∧
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm := by
  have he : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e :=
    isLocalDiffeomorph_of_square p q u e hp hp' hq' hu hsquare
  let Φ := he.diffeomorphOfBijective' e.bijective
  have hsymm : (⇑e.symm) = ⇑Φ.symm := funext fun r => by
    apply e.injective
    change e (e.symm r) = Φ (Φ.symm r)
    rw [e.apply_symm_apply, Φ.apply_symm_apply]
  exact ⟨Φ.contMDiff, hsymm ▸ Φ.symm.contMDiff⟩

/-- A map of complex quotient manifolds covered, through surjective local biholomorphisms, by a
local biholomorphism is a local biholomorphism. -/
theorem local_quotient_comparison {X Y Q R : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q] [TopologicalSpace R]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace E Q] [ChartedSpace E R]
    [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,E) 1 Y]
    [IsManifold 𝓘(ℂ,E) 1 Q] [IsManifold 𝓘(ℂ,E) 1 R]
    (p : X → Q) (q : Y → R) (u : X → Y) (e : Q → R)
    (hp : Function.Surjective p)
    (hp' : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 p)
    (hq' : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 q)
    (hu : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 u)
    (hsquare : ∀ x, e (p x) = q (u x)) :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 e :=
  isLocalDiffeomorph_of_square p q u e hp hp' hq' hu hsquare

end AffineQuotient

end RealizationFunctor
