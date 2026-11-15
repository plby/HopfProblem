/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.LocalInverse
import Lib.Topology.Covering.CompactOrbitNeighborhood

/-!
# Sheets of a holomorphic orbit quotient

If the orbit map of a group action on a complex manifold, followed by a homeomorphism onto a complex
manifold of the same dimension, is holomorphic, then on an open set disjoint from its nonidentity
translates it is a biholomorphism onto an open subset (`compactOrbitSheet_biholomorphic`): it is
injective there, and an injective holomorphic map in equal dimensions is a biholomorphism onto its
open image.
-/

open Set Topology Manifold

universe u v w t

namespace ComplexGeometry

theorem compactOrbitSheet_biholomorphic
    {G : Type u} [Group G] {E : Type v} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [MulAction G M] [ContinuousConstSMul G M]
    {Q : Type t} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
    (a : Atlas E M) (b : Atlas E Q)
    (q : MulAction.orbitRel.Quotient G M ≃ₜ Q)
    (hq : Hol a.charts b.charts (q ∘ Quotient.mk (MulAction.orbitRel G M)))
    (W : TopologicalSpace.Opens M)
    (hW : ∀ g : G, g ≠ 1 → Disjoint (W : Set M) ((g • ·) '' (W : Set M))) :
    letI := a.charts
    letI := b.charts
    ∃ V : TopologicalSpace.Opens Q, ∃ e : Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) W V 1,
      ∀ x : W, (e x).val = q (Quotient.mk (MulAction.orbitRel G M) x.val) := by
  let _ := a.charts
  let _ := b.charts
  have := a.manifold
  have := b.manifold
  have hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1
      (fun x : W => q (Quotient.mk (MulAction.orbitRel G M) x.val)) :=
    (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1 _).comp contMDiff_subtype_val
  have hi : Function.Injective (fun x : W => q (Quotient.mk (MulAction.orbitRel G M) x.val)) := by
    intro x y hxy
    have h1 := Quotient.exact (q.injective hxy)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 h1
    by_cases h : g = 1
    · subst h; apply Subtype.ext; rw [← hg, one_smul]
    · exact absurd (Set.disjoint_left.1 (hW g h) x.property ⟨y.val, y.property, hg⟩) (by simp)
  exact inverseActualImage rfl _ hf hi
