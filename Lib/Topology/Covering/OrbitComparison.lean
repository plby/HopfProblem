/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.ContMDiff.Descent
import Mathlib.Topology.Homeomorph.Quotient
import Lib.Geometry.Manifold.LocalDiffeomorph

/-!
# Descent of an orbit conjugacy

A homeomorphism `b : X ≃ₜ Y` carrying an equivalence relation `r` exactly onto `s`
(`r x y ↔ s (b x) (b y)`) descends to a homeomorphism `Quotient r ≃ₜ Quotient s` with
`[x] ↦ [b x]` (`relationHomeomorph`), the unique map with this formula. When both quotient maps
are local diffeomorphisms and `b` is a diffeomorphism, the descended map is a diffeomorphism.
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
