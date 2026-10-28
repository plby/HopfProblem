/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Collar.Extension
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending smooth isotopies by the identity

If `e : A → Y` is an open embedding and a local diffeomorphism, and a jointly smooth family of
diffeomorphisms of `A` is the identity off a set `S` whose image is closed in `Y`, then extending
by the identity gives a jointly smooth family on `Y`: near the image of `e` it is conjugated by
the smooth local inverses of `e`, and off `e '' S` it is the identity.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace Collar

/-- The extension by the identity of a jointly smooth family of maps is jointly smooth. -/
private theorem contMDiff_extendMap {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HA : Type v} [TopologicalSpace HA] {HY : Type w} [TopologicalSpace HY]
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] [ChartedSpace HA A]
    [ChartedSpace HY Y] (IA : ModelWithCorners ℝ F HA) (IY : ModelWithCorners ℝ F HY)
    (e : A → Y) (he : IsOpenEmbedding e) (hes : IsLocalDiffeomorph IA IY ∞ e)
    (S : Set A) (hS : IsClosed (e '' S)) (J : ℝ → A → A)
    (hJ : ContMDiff ((𝓘(ℝ, ℝ)).prod IA) IA ∞ (fun z : ℝ × A => J z.1 z.2))
    (hs : ∀ t x, x ∉ S → J t x = x) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod IY) IY ∞ (fun z : ℝ × Y => extendMap e he (J z.1) z.2) := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    have hloc := hes x
    set L := hloc.localInverse
    have hL : ContMDiffAt ((𝓘(ℝ, ℝ)).prod IY) ((𝓘(ℝ, ℝ)).prod IA) ∞
        (fun z : ℝ × Y => (z.1, L z.2)) (t, e x) :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp (f := fun z : ℝ × Y => z.2) (t, e x)
        hloc.localInverse_contMDiffAt contMDiffAt_snd)
    have hG : ContMDiffAt ((𝓘(ℝ, ℝ)).prod IY) IY ∞
        (fun z : ℝ × Y => e (J z.1 (L z.2))) (t, e x) :=
      (hes.contMDiff _).comp _ ((hJ _).comp _ hL)
    apply hG.congr_of_eventuallyEq
    have hopen : IsOpen (Prod.snd ⁻¹' L.source : Set (ℝ × Y)) := L.open_source.preimage continuous_snd
    filter_upwards [hopen.mem_nhds (show (t, e x) ∈ Prod.snd ⁻¹' L.source from
      hloc.localInverse_mem_source)] with z hz
    have h1 : e (L z.2) = z.2 := hloc.localInverse_right_inv hz
    change extendMap e he (J z.1) z.2 = e (J z.1 (L z.2))
    conv_lhs => rw [← h1]
    exact extendMap_apply e he _ _
  · have hy' : y ∉ e '' S := fun h => hy (Set.image_subset_range e S h)
    have hopen : IsOpen (Set.univ ×ˢ (e '' S)ᶜ : Set (ℝ × Y)) := isOpen_univ.prod hS.isOpen_compl
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t, hy'⟩] with z hz
    exact extendMap_of_not_mem_image e he (J z.1) S (hs z.1) hz.2

/-- A jointly smooth family of diffeomorphisms of `A`, the identity off a set whose image under a
smooth open embedding `e : A → Y` is closed, extends by the identity to a jointly smooth family of
diffeomorphisms of `Y`. -/
theorem smooth_extension {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {HA : Type v} [TopologicalSpace HA] {HY : Type w} [TopologicalSpace HY]
    {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] [ChartedSpace HA A]
    [ChartedSpace HY Y]
    (IA : ModelWithCorners ℝ F HA) (IY : ModelWithCorners ℝ F HY)
    (e : A → Y) (he : IsOpenEmbedding e) (hes : IsLocalDiffeomorph IA IY ∞ e)
    (S : Set A) (hS : IsClosed (e '' S)) (J : ℝ → A ≃ₜ A)
    (hJ : ContMDiff ((𝓘(ℝ, ℝ)).prod IA) IA ∞ (fun z : ℝ × A => J z.1 z.2))
    (hJi : ContMDiff ((𝓘(ℝ, ℝ)).prod IA) IA ∞ (fun z : ℝ × A => (J z.1).symm z.2))
    (hs : ∀ t x, x ∉ S → J t x = x) :
    ∃ K : ℝ → Y ≃ₜ Y,
      ContMDiff ((𝓘(ℝ, ℝ)).prod IY) IY ∞ (fun z : ℝ × Y => K z.1 z.2) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod IY) IY ∞ (fun z : ℝ × Y => (K z.1).symm z.2) ∧
      (∀ t x, K t (e x) = e (J t x)) ∧ (∀ t y, y ∉ Set.range e → K t y = y) :=
  ⟨fun t => extendHomeomorph e he S hS (J t) (hs t),
    contMDiff_extendMap IA IY e he hes S hS (fun t => J t) hJ hs,
    contMDiff_extendMap IA IY e he hes S hS (fun t => (J t).symm) hJi
      (fun t => symm_apply_of_not_mem (J t) (hs t)),
    fun t x => extendMap_apply e he _ x,
    fun t y hy => extendMap_of_not_mem e he _ hy⟩

end Collar

end
