/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unused existence of a smooth positive tangent metric

A smooth positive Riemannian tangent metric on a finite-dimensional second-countable Hausdorff
smooth manifold, by convex gluing of positive bilinear forms.  Proved towards a radial lift that
was retired before it was finished; nothing uses it.  Moved here verbatim.
-/

noncomputable section
open Set Function Topology Manifold Bundle
open scoped ContDiff

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
private theorem smooth_positive_metric
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hBs : ∀ v w, B v w = B w v) (hBp : ∀ v, v ≠ 0 → 0 < B v v) :
    Nonempty (Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ,E) x)) := by
  let T := fun x : M => TangentSpace 𝓘(ℝ,E) x
  let t : (x : M) → Set (T x →L[ℝ] T x →L[ℝ] ℝ) := fun x =>
    {G | (∀ v w, G v w = G w v) ∧ ∀ v, v ≠ 0 → 0 < G v v}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x G hG H hH a b ha hb hab
    constructor
    · intro v w
      simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hG.1 v w, hH.1 v w]
    · intro v hv
      simp only [add_apply, smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le ha with ha' | ha'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hG.2 v hv))
          (mul_nonneg hb (hH.2 v hv).le)
      · have hb' : b = 1 := by linarith
        simp [← ha', hb', hH.2 v hv]
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := 𝓘(ℝ,E)) (n := ⊤) (F_fiber := E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M => T x →L[ℝ] T x →L[ℝ] ℝ) t ht (by
      intro x
      let e := trivializationAt E T x
      let eR := trivializationAt ℝ (Bundle.Trivial M ℝ) x
      let eB := e.continuousLinearMap (RingHom.id ℝ)
        (e.continuousLinearMap (RingHom.id ℝ) eR)
      let G : (y : M) → T y →L[ℝ] T y →L[ℝ] ℝ := fun y => eB.symmL ℝ y B
      have heB : eB.baseSet = e.baseSet := by
        simp [eB, eR]
      refine ⟨e.baseSet, e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E T x),
        G, ?_, ?_⟩
      · rw [← heB, eB.contMDiffOn_section_baseSet_iff]
        apply (contMDiffOn_const (c := B)).congr
        intro y hy
        simp only [G, eB.symmL_apply hy, eB.mk_symm hy]
        exact congrArg Prod.snd (eB.apply_symm_apply' hy)
      · intro y hy
        have hG (v w : T y) : G y v w = B (e.continuousLinearMapAt ℝ y v) (e.continuousLinearMapAt ℝ y w) := by
          have hyB : y ∈ eB.baseSet := heB.symm ▸ hy
          rw [show G y = eB.symm y B from eB.symmL_apply hyB B]
          change (((Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) e
            (e.continuousLinearMap (RingHom.id ℝ) eR)).symm y B) v) w = _
          rw [Bundle.Pretrivialization.continuousLinearMap_symm_apply' _ _ _
            (by simp [hy, eR])]
          simp only [ContinuousLinearMap.comp_apply]
          rw [(e.continuousLinearMap (RingHom.id ℝ) eR).symmL_apply (by simp [hy, eR])]
          change ((Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) e eR).symm y
            (B (e.continuousLinearMapAt ℝ y v))) w = _
          rw [Bundle.Pretrivialization.continuousLinearMap_symm_apply' _ _ _
            (by simp [hy, eR])]
          simp [ContinuousLinearMap.comp_apply, eR]
        refine ⟨fun v w => by rw [hG, hG]; exact hBs _ _, fun v hv => ?_⟩
        rw [hG]
        apply hBp
        rw [← e.coe_continuousLinearEquivAt_eq hy]
        exact (e.continuousLinearEquivAt ℝ y hy).map_ne_zero_iff.mpr hv)
  have : ∀ x : M, T2Space (T x) := fun x =>
    FiberBundle.t2Space E T x
  exact ⟨Bundle.smoothMetricOfPositive (fun x => s x)
    (fun x => (hs x).1) (fun x => (hs x).2) s.contMDiff⟩

private theorem exists_smooth_positive_metric
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M] :
    Nonempty (Bundle.ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E
      (fun x : M => TangentSpace 𝓘(ℝ,E) x)) := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  apply smooth_positive_metric B
  · intro v w
    change inner ℝ (L v) (L w) = inner ℝ (L w) (L v)
    exact real_inner_comm _ _
  · intro v hv
    change 0 < inner ℝ (L v) (L v)
    exact real_inner_self_pos.mpr (L.map_ne_zero_iff.mpr hv)

#print axioms smooth_positive_metric
#print axioms exists_smooth_positive_metric
