/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.Gluing.OpenEmbedding
import Lib.Topology.MappingTorus.TranslationRestriction

/-!
# Diffeomorphisms of gluings from compatible piece maps

Two gluings `O ∪_{e,f} C` and `O' ∪_{e',f'} C'` with smooth charts for which both inclusions are
local diffeomorphisms are diffeomorphic as soon as diffeomorphisms `K : O → O'`, `L : C → C'` of
the pieces are compatible with a bijection `a` of the overlaps: `K ∘ e = e' ∘ a` and
`L ∘ f = f' ∘ a`.  The piece maps and their inverses glue to mutually inverse maps, which are
smooth because they are smooth after composition with the two inclusions.  A map constant on the
orbits of a group action identifies orbit-equivalent points.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace Glue

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A A' O O' C C' : Type v}
variable [TopologicalSpace O] [TopologicalSpace O'] [TopologicalSpace C] [TopologicalSpace C']
variable [ChartedSpace E O] [ChartedSpace E O'] [ChartedSpace E C] [ChartedSpace E C']

/-- The diffeomorphism of gluings induced by compatible diffeomorphisms of the pieces. -/
def pieceDiffeomorph (e : A → O) (f : A → C) (e' : A' → O') (f' : A' → C')
    (K : O ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ O') (L : C ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ C')
    (a : A ≃ A') (he : ∀ x, K (e x)=e' (a x)) (hf : ∀ x, L (f x)=f' (a x))
    (S : _root_.Glue.SmoothCharts (𝓘(ℝ,E)) e f) (S' : _root_.Glue.SmoothCharts (𝓘(ℝ,E)) e' f') :
  letI := S.charts
  letI := S'.charts
  _root_.Glue e f ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ _root_.Glue e' f' :=
  letI := S.charts
  letI := S'.charts
  have he' : ∀ y, K.symm (e' y) = e (a.symm y) := fun y => by
    rw [← K.symm_apply_apply (e (a.symm y)), he, a.apply_symm_apply]
  have hf' : ∀ y, L.symm (f' y) = f (a.symm y) := fun y => by
    rw [← L.symm_apply_apply (f (a.symm y)), hf, a.apply_symm_apply]
  { toFun := _root_.Glue.lift (fun x => _root_.Glue.inl e' f' (K x))
      (fun y => _root_.Glue.inr e' f' (L y)) fun q => by
        rw [he, hf, _root_.Glue.inl_eq_inr]
    invFun := _root_.Glue.lift (fun x => _root_.Glue.inl e f (K.symm x))
      (fun y => _root_.Glue.inr e f (L.symm y)) fun q => by
        rw [he', hf', _root_.Glue.inl_eq_inr]
    left_inv := fun z => by
      obtain ⟨z, rfl⟩ := _root_.Glue.mk_surjective e f z
      rcases z with x | y
      · change _root_.Glue.inl e f (K.symm (K x)) = _root_.Glue.inl e f x
        rw [K.symm_apply_apply]
      · change _root_.Glue.inr e f (L.symm (L y)) = _root_.Glue.inr e f y
        rw [L.symm_apply_apply]
    right_inv := fun z => by
      obtain ⟨z, rfl⟩ := _root_.Glue.mk_surjective e' f' z
      rcases z with x | y
      · change _root_.Glue.inl e' f' (K (K.symm x)) = _root_.Glue.inl e' f' x
        rw [K.apply_symm_apply]
      · change _root_.Glue.inr e' f' (L (L.symm y)) = _root_.Glue.inr e' f' y
        rw [L.apply_symm_apply]
    contMDiff_toFun :=
      smooth_of_piecewise (𝓘(ℝ,E)) e f S.left S.right _
        (S'.left.contMDiff.comp K.contMDiff) (S'.right.contMDiff.comp L.contMDiff)
    contMDiff_invFun :=
      smooth_of_piecewise (𝓘(ℝ,E)) e' f' S'.left S'.right _
        (S.left.contMDiff.comp K.symm.contMDiff) (S.right.contMDiff.comp L.symm.contMDiff) }

/-- The glued diffeomorphism restricts to the piece maps. -/
theorem pieceDiffeomorph_values (e : A → O) (f : A → C) (e' : A' → O') (f' : A' → C')
    (K : O ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ O') (L : C ≃ₘ^∞⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ C')
    (a : A ≃ A') (he : ∀ x, K (e x)=e' (a x)) (hf : ∀ x, L (f x)=f' (a x))
    (S : _root_.Glue.SmoothCharts (𝓘(ℝ,E)) e f) (S' : _root_.Glue.SmoothCharts (𝓘(ℝ,E)) e' f') :
  letI := S.charts
  letI := S'.charts
  (∀ x, pieceDiffeomorph e f e' f' K L a he hf S S' (_root_.Glue.inl e f x)=_root_.Glue.inl e' f' (K x)) ∧
  ∀ y, pieceDiffeomorph e f e' f' K L a he hf S S' (_root_.Glue.inr e f y)=_root_.Glue.inr e' f' (L y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- A map constant on the orbits of a group action takes equal values at orbit-equivalent
points. -/
theorem orbit_invariant {G X Q : Type*} [Group G] [MulAction G X] (sigma : X → Q)
    (hs : ∀ (g : G) (x : X), sigma (g • x)=sigma x) (x y : X)
    (hxy : MulAction.orbitRel G X x y) : sigma x=sigma y := by
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hxy
  exact hs g y

end Glue
