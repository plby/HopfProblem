/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences
import Lib.AlgebraicTopology.SingularHomology.Orientation.IntersectionForm
import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupport

/-!
# Lemma 3.27 in every dimension

Lemma 3.27 of Hatcher for a compact `T₂` manifold modelled on `ℝⁿ` holds in every dimension once
the local homology `H_i(M, M ∖ {x})` vanishes above `n` (`LocalVanishing`); the proof of
`ManifoldOrientation.LocalToGlobal.of_isCompact` uses nothing else of its hypothesis `2 ≤ n`.  The
local vanishing holds in every dimension: for `n ≥ 2` it is
`ManifoldOrientation.localHomologyEuclidean_subsingleton`, for `n = 0` the punctured model space is
empty, and for `n = 1` the punctured line is the disjoint union of two convex pieces
(`localVanishing_of_charted`).  Consequently a class of a compact connected manifold is determined
by its restriction to one point (`absoluteRestriction_injective_all`).
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Topology TopologicalSpace

namespace OrientedManifoldCohomology

open CategoryTheory.Limits RelativeSingularHomology SingularMayerVietoris SingularChains
open ManifoldOrientation

/-- The local homology of `M` vanishes above degree `n`. -/
def LocalVanishing (M : Type) [TopologicalSpace M] (n : ℕ) : Prop :=
  ∀ (x : M) (i : ℕ), n < i → Subsingleton (localHomology M x i)

/-- The homology of a space with a clopen subset is that of the two pieces. -/
theorem homology_subsingleton_of_isClopen {Z : Type} [TopologicalSpace Z] {s : Set Z}
    (hs : IsClopen s) (k : ℕ) (h₁ : Subsingleton (SingularHomology s k))
    (h₂ : Subsingleton (SingularHomology (sᶜ : Set Z) k)) : Subsingleton (SingularHomology Z k) := by
  let e : (s ⊕ (sᶜ : Set Z)) ≃ₜ Z :=
    (Equiv.Set.sumCompl s).toHomeomorphOfContinuousOpen
      (continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩)
      (isOpenMap_sum.mpr ⟨hs.isOpen.isOpenMap_subtype_val, hs.compl.isOpen.isOpenMap_subtype_val⟩)
  exact ((SingularHomology.homeomorphHomologyEquiv e k).symm.trans
    (SingularHomology.sumHomologyEquiv s (sᶜ : Set Z) k)).injective.subsingleton

/-- The points of `{y}ᶜ` lying in a set `T` not containing `y` form a copy of `T`. -/
def complSingletonTraceHomeomorph {E : Type} [TopologicalSpace E] {y : E} {T : Set E} (hT : y ∉ T) :
    {z : ({y}ᶜ : Set E) | (z : E) ∈ T} ≃ₜ T where
  toFun z := ⟨z.1.1, z.2⟩
  invFun w := ⟨⟨w.1, fun h => hT (Set.mem_singleton_iff.mp h ▸ w.2)⟩, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A nonempty convex set of a real normed space has no homology in positive degrees. -/
theorem convex_homology_subsingleton {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set E}
    (hT : Convex ℝ T) (hne : T.Nonempty) (k : ℕ) (hk : k ≠ 0) : Subsingleton (SingularHomology T k) :=
  haveI := hT.contractibleSpace hne
  SingularHomology.contractible_homology_subsingleton T k hk

/-- The punctured line has no homology in positive degrees. -/
theorem euclideanOne_punctured_homology_subsingleton (y : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (hk : k ≠ 0) : Subsingleton (SingularHomology ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) k) := by
  let π : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).toLinearMap
  have hπ : ∀ z : EuclideanSpace ℝ (Fin 1), π z = z 0 := fun _ => rfl
  have hne : ∀ z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))), (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ y 0 := by
    intro z h
    apply z.2
    rw [Set.mem_singleton_iff]
    ext i
    rw [Subsingleton.elim i 0]
    exact h
  set T₁ : Set (EuclideanSpace ℝ (Fin 1)) := {z | z 0 < y 0}
  set T₂ : Set (EuclideanSpace ℝ (Fin 1)) := {z | y 0 < z 0}
  have hT₁ : Convex ℝ T₁ := (convex_Iio (y 0)).linear_preimage π
  have hT₂ : Convex ℝ T₂ := (convex_Ioi (y 0)).linear_preimage π
  have hc : Continuous fun z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) => (z : EuclideanSpace ℝ (Fin 1)) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  set s : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := {z | (z : EuclideanSpace ℝ (Fin 1)) ∈ T₁}
  have hsc : (sᶜ : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) = {z : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) | (z : EuclideanSpace ℝ (Fin 1)) ∈ T₂} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, s, T₁, T₂]
    exact ⟨fun h => lt_of_le_of_ne h (hne z).symm, le_of_lt⟩
  have hs : IsClopen s := by
    refine ⟨?_, isOpen_lt hc continuous_const⟩
    rw [← isOpen_compl_iff, hsc]
    exact isOpen_lt continuous_const hc
  have hpt : ∀ a : ℝ, ∃ z : EuclideanSpace ℝ (Fin 1), z 0 = a := fun a => ⟨EuclideanSpace.single 0 a, by simp⟩
  obtain ⟨z₁, hz₁⟩ := hpt (y 0 - 1)
  obtain ⟨z₂, hz₂⟩ := hpt (y 0 + 1)
  have h₁ : Subsingleton (SingularHomology s k) := by
    have := convex_homology_subsingleton hT₁ ⟨z₁, by simp [T₁, hz₁]⟩ k hk
    exact (SingularHomology.homeomorphHomologyEquiv
      (complSingletonTraceHomeomorph (show y ∉ T₁ from fun h => lt_irrefl (y 0) h)) k).injective.subsingleton
  have h₂ : Subsingleton (SingularHomology (sᶜ : Set ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))) k) := by
    rw [hsc]
    have := convex_homology_subsingleton hT₂ ⟨z₂, by simp [T₂, hz₂]⟩ k hk
    exact (SingularHomology.homeomorphHomologyEquiv
      (complSingletonTraceHomeomorph (show y ∉ T₂ from fun h => lt_irrefl (y 0) h)) k).injective.subsingleton
  exact homology_subsingleton_of_isClopen hs k h₁ h₂

/-- The local homology of the model space `ℝⁿ` vanishes above degree `n`. -/
theorem euclidean_localVanishing (n : ℕ) : LocalVanishing (EuclideanSpace ℝ (Fin n)) n := by
  intro y i hi
  rcases n with _ | _ | m
  · -- the model space is a point and `{y}ᶜ = ∅`
    have hy : ({y}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact Subsingleton.elim z y
    show Subsingleton (RelativeHomology _ ({y}ᶜ) i)
    rw [hy]
    have := SingularHomology.contractible_homology_subsingleton (EuclideanSpace ℝ (Fin 0)) i (by omega)
    exact (relativeHomologyEquivOfEmpty (EuclideanSpace ℝ (Fin 0)) i).symm.injective.subsingleton
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    apply relativeHomology_succ_subsingleton ({y}ᶜ) k
      (SingularHomology.contractible_homology_subsingleton _ _ (by omega))
    have := euclideanOne_punctured_homology_subsingleton y k (by omega)
    intro a b _
    exact Subsingleton.elim a b
  · exact localHomologyEuclidean_subsingleton m y i (by omega)

/-- The local homology of a `T₂` manifold modelled on `ℝⁿ` vanishes above degree `n`. -/
theorem localVanishing_of_charted (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] : LocalVanishing M n := by
  intro x i hi
  have := euclidean_localVanishing n (chartAt (EuclideanSpace ℝ (Fin n)) x x) i hi
  exact (localHomologyChartEquiv (n := n) x i).injective.subsingleton

section LocalToGlobal

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- Lemma 3.27 for a chart-convex set, in every dimension. -/
theorem localToGlobal_of_isChartConvex {Q : Set M} (hQ : IsChartConvex e Q) :
    LocalToGlobal M n Qᶜ := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact LocalToGlobal.univ.congr (by simp)
  · have hball : ∀ i, IsHomologyBall M i Q := hQ.isHomologyBall
    refine ⟨fun i hi => ?_, fun α hα => ?_, fun s hs => ?_⟩
    · have := localVanishing_of_charted n M x₀ i hi
      exact (LinearEquiv.ofBijective _ (hball i x₀ hx₀)).injective.subsingleton
    · exact (hball n x₀ hx₀).1 (by rw [map_zero]; exact hα x₀ (not_not.mpr hx₀))
    · obtain ⟨α, hα⟩ := (hball n x₀ hx₀).2 (s x₀)
      refine ⟨α, fun x hx => ?_⟩
      exact eqOn_of_agree hQ.meetsBallsInBalls hQ.isPreconnected α hs hx₀ hα x (not_not.mp hx)

/-- Lemma 3.27 for a finite union of chart-convex sets of one chart, in every dimension. -/
theorem localToGlobal_of_isChartConvex_list (l : List (Set M)) (hl : ∀ Q ∈ l, IsChartConvex e Q) :
    LocalToGlobal M n (listUnion l)ᶜ :=
  LocalToGlobal.of_list {Q | IsChartConvex e Q}
    (fun _ hQ => ⟨hQ.isCompact, localToGlobal_of_isChartConvex hQ⟩)
    (fun _ hA _ hB => hA.inter hB) l.length l rfl hl

/-- Lemma 3.27 for a compact set inside a chart-convex set, in every dimension. -/
theorem localToGlobal_of_isCompact_subset {A D : Set M} (hA : IsCompact A)
    (hD : IsChartConvex e D) (hAD : A ⊆ D) : LocalToGlobal M n Aᶜ := by
  have hAs : A ⊆ e.source := hAD.trans hD.subset_source
  refine ⟨fun i hi => ?_, fun α hα => ?_, fun s hs => ?_⟩
  · refine ⟨fun α β => ?_⟩
    suffices h : ∀ α : RelativeHomology M Aᶜ i, α = 0 by rw [h α, h β]
    intro α
    obtain ⟨c, hc, rfl⟩ := relativeHomologyClass_surjective Aᶜ i α
    set C := chainSupport (((singularComplex M).d i (i - 1)).hom c) with hCdef
    have hCA : C ⊆ Aᶜ := chainSupport_subset_of_mem hc
    have hW : IsOpen Cᶜ := (isCompact_chainSupport _).isClosed.isOpen_compl
    obtain ⟨l, hl, hAl, hlW⟩ := exists_chartBall_list hA hAs hW (fun a ha h => hCA h ha)
    have hcK := boundary_mem_supported_compl_of_disjoint c hlW
    have hK := localToGlobal_of_isChartConvex_list l hl
    have hK0 : relativeHomologyClass (listUnion l)ᶜ i c hcK = 0 := (hK.vanish i hi).elim _ _
    rw [← restriction_relativeHomologyClass (Set.compl_subset_compl.mpr hAl) i c hcK, hK0, map_zero]
  · obtain ⟨c, hc, rfl⟩ := relativeHomologyClass_surjective Aᶜ n α
    set C := chainSupport (((singularComplex M).d n (n - 1)).hom c) with hCdef
    have hCA : C ⊆ Aᶜ := chainSupport_subset_of_mem hc
    have hCclosed : IsClosed C := (isCompact_chainSupport _).isClosed
    let W : Set M := {y | ∃ (_ : y ∈ e.source)
      (hyC : ((singularComplex M).d n (n - 1)).hom c ∈ supportedChainSubmodule {y}ᶜ (n - 1)),
        relativeHomologyClass {y}ᶜ n c hyC = 0}
    have hWC : W ⊆ Cᶜ := by
      rintro y ⟨_, hyC, _⟩ hyC'
      exact chainSupport_subset_of_mem hyC hyC' rfl
    have hWopen : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hys, hyC, hy0⟩
      have hyCc : y ∈ Cᶜ := hWC ⟨hys, hyC, hy0⟩
      obtain ⟨r, _, hrt, hrW, hyr⟩ := exists_chartBall hys
        (Filter.inter_mem (e.open_source.mem_nhds hys) (hCclosed.isOpen_compl.mem_nhds hyCc))
      set L := e.symm '' Metric.closedBall (e y) r with hLdef
      have hL : IsChartConvex e L := isChartConvex_symm_image_closedBall hrt
      have hLC : L ⊆ Cᶜ := hrW.trans Set.inter_subset_right
      have hcL := boundary_mem_supported_compl_of_disjoint c hLC
      have hyL : y ∈ L := interior_subset hyr
      have hL0 : relativeHomologyClass Lᶜ n c hcL = 0 := by
        apply (hL.isHomologyBall n y hyL).1
        rw [map_zero, ← pointRestriction_eq_localRestriction, pointRestriction,
          restriction_relativeHomologyClass]
        exact hy0
      apply Filter.mem_of_superset (isOpen_interior.mem_nhds hyr)
      intro z hz
      have hzL : z ∈ L := interior_subset hz
      refine ⟨hL.subset_source hzL, supportedChainSubmodule_mono
        (compl_subset_compl_singleton hzL) (n - 1) hcL, ?_⟩
      rw [← restriction_relativeHomologyClass (compl_subset_compl_singleton hzL) n c hcL, hL0, map_zero]
    have hAW : A ⊆ W := fun x hx => by
      refine ⟨hAs hx, supportedChainSubmodule_mono (compl_subset_compl_singleton hx) (n - 1) hc, ?_⟩
      rw [← restriction_relativeHomologyClass (compl_subset_compl_singleton hx) n c hc]
      exact hα x (not_not.mpr hx)
    obtain ⟨l, hl, hAl, hlW⟩ := exists_chartBall_list hA hAs hWopen hAW
    have hcK := boundary_mem_supported_compl_of_disjoint c (hlW.trans hWC)
    have hK := localToGlobal_of_isChartConvex_list l hl
    have hK0 : relativeHomologyClass (listUnion l)ᶜ n c hcK = 0 := by
      apply hK.unique
      intro x hx
      obtain ⟨_, hxC, hx0⟩ := hlW (not_not.mp hx)
      rw [pointRestriction, restriction_relativeHomologyClass]
      exact hx0
    rw [← restriction_relativeHomologyClass (Set.compl_subset_compl.mpr hAl) n c hcK, hK0, map_zero]
  · obtain ⟨α, hα⟩ := (localToGlobal_of_isChartConvex hD).exists_of_consistent s hs
    refine ⟨restriction (Set.compl_subset_compl.mpr hAD) n α, fun x hx => ?_⟩
    rw [pointRestriction_restriction]
    exact hα x fun h => hx (fun hxA => h (hAD hxA))

/-- **Lemma 3.27** (Hatcher, §3.3) for a compact set of a `T₂` manifold modelled on `ℝⁿ`, in
every dimension. -/
theorem localToGlobal_of_isCompact {A : Set M} (hA : IsCompact A) : LocalToGlobal M n Aᶜ := by
  have hball : ∀ a (_ : a ∈ A), ∃ D : Set M,
      IsChartConvex (chartAt (EuclideanSpace ℝ (Fin n)) a) D ∧ a ∈ interior D := by
    intro a _
    obtain ⟨r, _, hrt, _, har⟩ := exists_chartBall (mem_chart_source (EuclideanSpace ℝ (Fin n)) a)
      (Filter.univ_mem (f := 𝓝 a))
    exact ⟨_, isChartConvex_symm_image_closedBall hrt, har⟩
  choose D hD haD using hball
  obtain ⟨t, ht⟩ := hA.elim_nhds_subcover' (fun a ha => interior (D a ha))
    (fun a ha => isOpen_interior.mem_nhds (haD a ha))
  set l : List (Set M) := t.toList.map fun a => A ∩ D a.1 a.2 with hldef
  have hl : ∀ B ∈ l, B ∈ ChartCompact M n := by
    intro B hB
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
    exact ⟨hA.inter_right (hD a.1 a.2).isCompact.isClosed, _, _, hD a.1 a.2, Set.inter_subset_right⟩
  have hAl : listUnion l = A := by
    apply Set.Subset.antisymm
    · exact listUnion_subset fun B hB => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hB
        exact Set.inter_subset_left
    · intro a ha
      obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp (ht ha)
      exact subset_listUnion_of_mem (List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩)
        ⟨ha, interior_subset hab⟩
  have h := LocalToGlobal.of_list (ChartCompact M n)
    (fun B hB => by
      obtain ⟨hBc, e, D', hD', hBD⟩ := hB
      exact ⟨hBc, localToGlobal_of_isCompact_subset hBc hD' hBD⟩)
    (fun B hB B' hB' => by
      obtain ⟨hBc, e, D', hD', hBD⟩ := hB
      exact ⟨hBc.inter_right hB'.1.isClosed, e, D', hD', Set.inter_subset_left.trans hBD⟩)
    l.length l rfl hl
  rw [hAl] at h
  exact h

/-- Lemma 3.27 for `A = M`, in every dimension. -/
theorem localToGlobal_empty [CompactSpace M] : LocalToGlobal M n (∅ : Set M) :=
  (localToGlobal_of_isCompact (isCompact_univ : IsCompact (Set.univ : Set M))).congr Set.compl_univ

end LocalToGlobal

/-- On a compact connected manifold modelled on `ℝⁿ`, the restriction of `H_n(M)` to the local
homology at a point is injective, in every dimension. -/
theorem absoluteRestriction_injective_all {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (x : M) : Function.Injective (ManifoldOrientation.absoluteRestriction x n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro α hα
  apply (relativeHomologyEquivOfEmpty M n).injective
  rw [map_zero]
  apply (localToGlobal_empty (n := n) (M := M)).unique
  intro y _
  exact absoluteRestriction_eq_zero_of_eq_zero α hα y

end OrientedManifoldCohomology

end
