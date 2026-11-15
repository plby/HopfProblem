/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodPlane

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodPlane`

Moved here verbatim from `Lib/Geometry/Complex/PeriodPlane.lean`: graph planes `graphPlane e A`,
the complex subspaces transverse to the second summand of a splitting `e : W ≃ D × C`, are the
graphs of linear maps `A : D → C`, uniquely so (`graphPlane_unique`), and the graph parameters
whose plane is a period plane form an open set (`period_graph_open`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {D : Type u} [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {C : Type v} [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- The graph of `A : D → C` as a complex subspace of `W`, through the splitting `e`. -/
def graphPlane (e : W ≃L[ℂ] (D × C)) (A : D →L[ℂ] C) : Submodule ℂ W :=
  (((LinearMap.id : D →ₗ[ℂ] D).prod A.toLinearMap).range).map e.symm.toLinearMap

theorem graphPlane_mem (e : W ≃L[ℂ] (D × C)) (A : D →L[ℂ] C) (w : W) :
    w ∈ graphPlane e A ↔ (e w).2 = A (e w).1 := by
  simp only [graphPlane, Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  constructor
  · rintro ⟨y, ⟨d, rfl⟩, rfl⟩
    simp
  · intro h
    exact ⟨e w, ⟨(e w).1, by show ((e w).1, A (e w).1) = e w; rw [← h]⟩, e.symm_apply_apply w⟩

theorem graphPlane_unique [FiniteDimensional ℂ W] [FiniteDimensional ℂ D] [FiniteDimensional ℂ C]
    (e : W ≃L[ℂ] (D × C)) (P : Submodule ℂ W)
    (h : Function.Bijective (fun w : P => (e w.val).1)) :
    ∃! A : D →L[ℂ] C, graphPlane e A = P := by
  let f : P →ₗ[ℂ] D :=
    { toFun := fun w : P => (e w.val).1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let g : P ≃ₗ[ℂ] D := LinearEquiv.ofBijective f h
  let A₀ : D →ₗ[ℂ] C :=
    { toFun := fun d => (e (g.symm d).val).2
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  let A : D →L[ℂ] C := LinearMap.toContinuousLinearMap A₀
  have hA : ∀ d, A d = (e (g.symm d).val).2 := fun d => rfl
  have hg : ∀ d, (e (g.symm d).val).1 = d := fun d => g.apply_symm_apply d
  have hgw : ∀ w : P, g.symm (e w.val).1 = w := fun w => g.symm_apply_apply w
  refine ⟨A, ?_, ?_⟩
  · ext w
    rw [graphPlane_mem]
    constructor
    · intro hw
      have h₁ : (e (g.symm (e w).1).val).1 = (e w).1 := hg _
      have h₂ : (e (g.symm (e w).1).val).2 = (e w).2 := by rw [hw, hA]
      have h₃ : (g.symm (e w).1).val = w := e.injective (Prod.ext h₁ h₂)
      rw [← h₃]
      exact (g.symm (e w).1).2
    · intro hw
      rw [hA, hgw ⟨w, hw⟩]
  · intro A' hA'
    ext d
    have hmem : (g.symm d).val ∈ graphPlane e A' := hA' ▸ (g.symm d).2
    rw [graphPlane_mem, hg] at hmem
    rw [hA]
    exact hmem.symm

theorem period_graph_open [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ D] [FiniteDimensional ℂ C]
    (R : RealForm V W) (e : W ≃L[ℂ] (D × C)) :
    IsOpen {A : D →L[ℂ] C | IsCompl (graphPlane e A) (conjugate R (graphPlane e A))} := by
  -- the section of the graph plane over the first summand
  let s : (D →L[ℂ] C) → (D →L[ℂ] W) := fun A =>
    (e.symm : D × C →L[ℂ] W).comp ((ContinuousLinearMap.id ℂ D).prod A)
  have hs_apply : ∀ A u, s A u = e.symm (u, A u) := fun A u => rfl
  have hs_mem : ∀ A u, s A u ∈ graphPlane e A := by
    intro A u
    rw [graphPlane_mem, hs_apply]
    simp
  have hs_fst : ∀ A u, (e (s A u)).1 = u := by
    intro A u
    rw [hs_apply]
    simp
  have hs_inj : ∀ A, Function.Injective (s A) := fun A u u' huu' => by
    rw [← hs_fst A u, huu', hs_fst]
  have hmem : ∀ A w, w ∈ graphPlane e A ↔ ∃ u, s A u = w := by
    intro A w
    constructor
    · intro hw
      refine ⟨(e w).1, ?_⟩
      rw [graphPlane_mem] at hw
      rw [hs_apply, ← hw]
      simp
    · rintro ⟨u, rfl⟩
      exact hs_mem A u
  -- the real-linear map `(u, u') ↦ s_A u + conj (s_A u')`, bijective exactly for period planes
  let Φ : (D →L[ℂ] C) → (D × D →L[ℝ] W) := fun A =>
    ((s A).restrictScalars ℝ).coprod (R.conjMap.comp ((s A).restrictScalars ℝ))
  have hΦ_apply : ∀ A u u', Φ A (u, u') = s A u + R.conjMap (s A u') := fun A u u' => rfl
  have hΦ_cont : Continuous Φ := by
    rw [continuous_clm_apply]
    rintro ⟨u, u'⟩
    simp only [hΦ_apply, hs_apply]
    have h₁ : Continuous fun A : D →L[ℂ] C => A u := (ContinuousLinearMap.apply ℂ C u).continuous
    have h₂ : Continuous fun A : D →L[ℂ] C => A u' :=
      (ContinuousLinearMap.apply ℂ C u').continuous
    exact (e.symm.continuous.comp (continuous_const.prodMk h₁)).add
      (R.conjMap.continuous.comp (e.symm.continuous.comp (continuous_const.prodMk h₂)))
  have key : ∀ A, IsCompl (graphPlane e A) (conjugate R (graphPlane e A)) ↔
      Function.Bijective (Φ A) := by
    intro A
    rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    constructor
    · rintro ⟨hdisj, hsup⟩
      constructor
      · rw [injective_iff_map_eq_zero]
        rintro ⟨u, u'⟩ huu'
        rw [hΦ_apply] at huu'
        have h₁ : s A u ∈ conjugate R (graphPlane e A) := by
          rw [mem_conjugate_iff, eq_neg_of_add_eq_zero_left huu', map_neg, R.conjMap_conjMap]
          exact (graphPlane e A).neg_mem (hs_mem A u')
        have h₀ : s A u = 0 := hdisj _ (hs_mem A u) h₁
        have hu : u = 0 := hs_inj A (by rw [h₀, map_zero])
        rw [hu, map_zero, zero_add] at huu'
        have hu' : u' = 0 := by
          apply hs_inj A
          rw [map_zero]
          apply R.conjMap_injective
          rw [huu', map_zero]
        exact Prod.mk_eq_zero.2 ⟨hu, hu'⟩
      · intro w
        obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (hsup w)
        obtain ⟨u, rfl⟩ := (hmem A p).1 hp
        obtain ⟨u', hu'⟩ := (hmem A _).1 ((mem_conjugate_iff R _ q).1 hq)
        exact ⟨(u, u'), by rw [hΦ_apply, hu', R.conjMap_conjMap]⟩
    · rintro ⟨hinj, hsurj⟩
      constructor
      · intro w hw hw'
        obtain ⟨u, rfl⟩ := (hmem A w).1 hw
        obtain ⟨u', hu'⟩ := (hmem A _).1 ((mem_conjugate_iff R _ _).1 hw')
        have h₀ : Φ A (u, -u') = 0 := by
          rw [hΦ_apply, map_neg, map_neg, hu', R.conjMap_conjMap, add_neg_cancel]
        have h₁ : (u, -u') = (0 : D × D) := hinj (h₀.trans (map_zero _).symm)
        rw [Prod.mk_eq_zero] at h₁
        rw [h₁.1, map_zero]
      · intro w
        obtain ⟨⟨u, u'⟩, rfl⟩ := hsurj w
        rw [hΦ_apply]
        exact Submodule.add_mem_sup (hs_mem A u)
          ((mem_conjugate_iff R _ _).2 (by rw [R.conjMap_conjMap]; exact hs_mem A u'))
  have hset : {A : D →L[ℂ] C | IsCompl (graphPlane e A) (conjugate R (graphPlane e A))} =
      Φ ⁻¹' {f : D × D →L[ℝ] W | Function.Bijective f} := by
    ext A
    exact key A
  rw [hset]
  refine hΦ_cont.isOpen_preimage _ ?_
  convert ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := D × D) (F := W) using 1
  ext f
  constructor
  · intro hf
    exact ⟨(LinearEquiv.ofBijective f.toLinearMap hf).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  · rintro ⟨g, rfl⟩
    exact g.bijective

end

end ComplexGeometry

end

#print axioms ComplexGeometry.graphPlane
#print axioms ComplexGeometry.graphPlane_mem
#print axioms ComplexGeometry.graphPlane_unique
#print axioms ComplexGeometry.period_graph_open
