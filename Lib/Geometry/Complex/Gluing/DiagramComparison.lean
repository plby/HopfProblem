/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Topology.Gluing.DiagramComparison

/-!
# Holomorphic comparison of gluings

An isomorphism of holomorphic gluing diagrams `O ← A → C` and `O' ← A' → C'`, given by a bijection
of the overlaps and biholomorphisms of the pieces commuting with the attaching maps, induces a
biholomorphism of the glued complex manifolds (`RealizationFunctor.Glue.diagramHomeomorph_bihol`):
on each piece the comparison is the given biholomorphism followed by the inclusion.
-/

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace Glue

/-- An isomorphism of holomorphic gluing diagrams by biholomorphisms of the pieces induces a
biholomorphism of the glued complex manifolds. -/
theorem diagramHomeomorph_bihol {A A' O O' C C' : Type u}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace O] [TopologicalSpace O']
    [TopologicalSpace C] [TopologicalSpace C']
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (aO : ComplexGeometry.Atlas E O) (aO' : ComplexGeometry.Atlas E O')
    (aC : ComplexGeometry.Atlas E C) (aC' : ComplexGeometry.Atlas E C')
    (e : A → O) (j : A → C) (e' : A' → O') (j' : A' → C')
    (he : IsOpenEmbedding e) (hj : IsOpenEmbedding j)
    (he' : IsOpenEmbedding e') (hj' : IsOpenEmbedding j')
    (hs : letI := aO.charts; letI := aC.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) he hj)
    (ht : letI := aO'.charts; letI := aC'.charts
      _root_.ComplexManifold.overlapHolomorphic (E := E) he' hj')
    (bA : A ≃ A') (bO : O ≃ₜ O') (bC : C ≃ₜ C')
    (hsqe : ∀ a, bO (e a) = e' (bA a)) (hsqj : ∀ a, bC (j a) = j' (bA a))
    (ho : ComplexGeometry.Bihol aO.charts aO'.charts bO)
    (hc : ComplexGeometry.Bihol aC.charts aC'.charts bC) :
    letI := aO.charts; letI := aC.charts
    let src := _root_.ComplexManifold.glueAtlas (E := E) he hj
    letI := aO'.charts; letI := aC'.charts
    let tgt := _root_.ComplexManifold.glueAtlas (E := E) he' hj'
    ComplexGeometry.Bihol src tgt (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj) := by
  letI := aO.charts
  letI := aC.charts
  letI := aO'.charts
  letI := aC'.charts
  haveI := aO.manifold
  haveI := aC.manifold
  haveI := aO'.manifold
  haveI := aC'.manifold
  have hsqe' : ∀ a, bO.symm (e' a) = e (bA.symm a) := fun a => by
    rw [Homeomorph.symm_apply_eq, hsqe, Equiv.apply_symm_apply]
  have hsqj' : ∀ a, bC.symm (j' a) = j (bA.symm a) := fun a => by
    rw [Homeomorph.symm_apply_eq, hsqj, Equiv.apply_symm_apply]
  have hsymm : (_root_.Glue.diagramHomeomorph e j e' j' bA bO bC hsqe hsqj).symm =
      _root_.Glue.diagramHomeomorph e' j' e j bA.symm bO.symm bC.symm hsqe' hsqj' := by
    ext z
    induction z using Quot.ind with
    | mk z => rcases z with x | y <;> rfl
  obtain ⟨hmS, hlS, hrS⟩ := _root_.ComplexManifold.holomorphic_gluing (E := E) he hj hs
  obtain ⟨hmT, hlT, hrT⟩ := _root_.ComplexManifold.holomorphic_gluing (E := E) he' hj' ht
  letI src := _root_.ComplexManifold.glueAtlas (E := E) he hj
  letI tgt := _root_.ComplexManifold.glueAtlas (E := E) he' hj'
  constructor
  · change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 _
    rw [_root_.ComplexManifold.holomorphic_glue_iff he hj hs]
    exact ⟨hlT.contMDiff.comp ho.1, hrT.contMDiff.comp hc.1⟩
  · change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 _
    rw [hsymm, _root_.ComplexManifold.holomorphic_glue_iff he' hj' ht]
    exact ⟨hlS.contMDiff.comp ho.2, hrS.contMDiff.comp hc.2⟩

end Glue

end RealizationFunctor
