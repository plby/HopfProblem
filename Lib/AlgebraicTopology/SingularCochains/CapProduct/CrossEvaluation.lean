/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing

/-!
# Cup products against edge cross products

A degree-one cocycle vanishes on every constant edge, and every formal simplex of the recursive
edge cross product `E_q(v, w)` starts at a vertex with first coordinate `v₀`.  These two
normalizations give the cup–cross evaluation `(pr_X^* a ∪ pr_Y^* b)(u × z) = a(u) b(z)` for a
degree-one cocycle `a`, on chains and on homology.

## Main results

* `SingularIntegralCohomology.oneCocycle_constantEdge`
* `SingularIntegralCohomology.formalEdgeCrossProduct_firstVertex`
-/

noncomputable section
universe u v w
open CategoryTheory AlgebraicTopology
open scoped BigOperators Matrix DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology
open _root_.SingularIntegralCohomology AlgebraicTopology.SingularCochains

/-- A degree-one cocycle vanishes on a constant edge: its coboundary on the constant triangle is
`a(e) - a(e) + a(e)`. -/
theorem oneCocycle_constantEdge (X : TopCat.{0})
    (a : SingularCapProduct.Cochain X 1) (ha : SingularCapProduct.coboundary 1 a = 0)
    (x : X) : a (TopCat.SingularSmallChains.simplexChain X 1 (ContinuousMap.const _ x)) = 0 := by
  have h := LinearMap.congr_fun ha (SingularChains.simplexChain X 2 (ContinuousMap.const _ x))
  rw [SingularCapProduct.coboundary_apply, LinearMap.zero_apply] at h
  have hb := SingularChains.boundaryTwo_simplex X (ContinuousMap.const _ x)
  erw [hb] at h
  simp only [ContinuousMap.const_comp, map_add, map_sub, sub_self, zero_add] at h
  exact h

open Classical in
/-- Every formal simplex of the recursive edge cross product starts at a vertex whose first
coordinate is the first vertex of the edge. -/
theorem formalEdgeCrossProduct_firstVertex {V : Type u} {W : Type v} (q : ℕ)
    (v : Fin 2 → V) (w : Fin (q+1) → W) (s : Fin (q+2) → V × W)
    (hs : s ∈ (SingularHomology.formalEdgeCrossProduct q
      (SingularMayerVietoris.formalSimplex v) (SingularMayerVietoris.formalSimplex w)).support) :
    (s 0).1 = v 0 := by
  cases q with
  | zero =>
    rw [SingularHomology.formalEdgeCrossProduct_zero_simplex_right,
      SingularMayerVietoris.formalMap_simplex] at hs
    have hs' : s = (fun x => (x, w 0)) ∘ v := by
      simpa [SingularMayerVietoris.formalSimplex] using hs
    subst hs'
    rfl
  | succ q =>
    rw [SingularHomology.formalEdgeCrossProduct_simplex_succ] at hs
    have hmem := Finsupp.mapDomain_support hs
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hmem
    rfl

/-! ## The cup–cross evaluation -/

/-- The affine map of a vertex map is the affine simplex on the image vertices. -/
theorem simplexMap_eq_affineSimplex {a b : ℕ} (f : Fin (a+1) → Fin (b+1)) :
    SingularCapProduct.simplexMap f =
      SingularMayerVietoris.affineSimplex (fun j => SingularMayerVietoris.stdVertices b (f j)) := by
  ext t i
  rw [SingularCapProduct.simplexMap_apply]
  change FunOnFinite.linearMap ℝ ℝ f t i = SingularMayerVietoris.affineSimplex _ t i
  rw [FunOnFinite.linearMap_apply_apply, SingularMayerVietoris.affineSimplex_coordinate,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = t j * (Pi.single (f j) (1 : ℝ) : Fin (b+1) → ℝ) i
  rw [Pi.single_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

/-- An affine simplex composed with the affine map of a vertex map. -/
theorem affineSimplex_comp_simplexMap {a b p : ℕ} (v : Fin (b+1) → SingularChains.Simplex p)
    (f : Fin (a+1) → Fin (b+1)) :
    (SingularMayerVietoris.affineSimplex v).comp (SingularCapProduct.simplexMap f) =
      SingularMayerVietoris.affineSimplex (v ∘ f) := by
  rw [simplexMap_eq_affineSimplex, SingularMayerVietoris.affineSimplex_comp]
  congr 1
  funext j
  exact SingularMayerVietoris.affineSimplex_vertex v (f j)

/-- A linear functional vanishing on all simplices of the support of a formal chain vanishes on
the chain. -/
theorem formalChain_eq_zero_of_support {V : Type*} {n : ℕ}
    (L : SingularMayerVietoris.FormalChains V n →ₗ[ℤ] ℤ) (c : SingularMayerVietoris.FormalChains V n)
    (h : ∀ t ∈ c.support, L (SingularMayerVietoris.formalSimplex t) = 0) : L c = 0 := by
  rw [← Finsupp.sum_single c, map_finsuppSum]
  apply Finset.sum_eq_zero
  intro t ht
  have hs : Finsupp.single t (c t) = c t • SingularMayerVietoris.formalSimplex t := by
    simp [SingularMayerVietoris.formalSimplex, Finsupp.smul_single]
  show L (Finsupp.single t (c t)) = 0
  rw [hs, map_zsmul, h t ht, smul_zero]

/-- The functional `u × z ↦ (pr_X^* a ∪ pr_Y^* b)(σ × ρ)` on formal prism chains, on a formal
simplex: `a` on the first edge of its first coordinates times `b` on the back face of its
second coordinates. -/
theorem cupCross_formalSimplex {X Y : TopCat.{0}} (q : ℕ) (a : SingularCapProduct.Cochain X 1)
    (b : SingularCapProduct.Cochain Y q) (σ : SingularChains.SingularSimplex X 1)
    (ρ : SingularChains.SingularSimplex Y q)
    (s : Fin (q+2) → SingularChains.Simplex 1 × SingularChains.Simplex q) :
    SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)
      (SingularChains.inducedChain (σ.prodMap ρ) (q+1)
        (SingularHomology.productAffineChainMap 1 q (q+1) (SingularMayerVietoris.formalSimplex s))) =
    a (SingularChains.simplexChain X 1 (σ.comp (SingularMayerVietoris.affineSimplex
        (fun j => (s (SingularCapProduct.frontFun 1 q (q+1) (Nat.add_comm 1 q) j)).1)))) *
      b (SingularChains.simplexChain Y q (ρ.comp (SingularMayerVietoris.affineSimplex
        (fun j => (s (SingularCapProduct.backFun 1 q (q+1) (Nat.add_comm 1 q) j)).2)))) := by
  rw [SingularHomology.productAffineChainMap_simplex, SingularChains.inducedChain_simplex,
    SingularCapProduct.cupChain_simplexChain, SingularCapProduct.pullback_apply,
    SingularCapProduct.pullback_apply, SingularChains.inducedChain_simplex,
    SingularChains.inducedChain_simplex]
  congr 3
  · refine Eq.trans ?_ (congrArg σ.comp (affineSimplex_comp_simplexMap (fun i => (s i).1)
      (SingularCapProduct.frontFun 1 q (q+1) (Nat.add_comm 1 q))))
    rfl
  · refine Eq.trans ?_ (congrArg ρ.comp (affineSimplex_comp_simplexMap (fun i => (s i).2)
      (SingularCapProduct.backFun 1 q (q+1) (Nat.add_comm 1 q))))
    rfl

/-- The cup–cross functional vanishes on a formal simplex whose first edge has constant first
coordinate. -/
theorem cupCross_formalSimplex_eq_zero {X Y : TopCat.{0}} (q : ℕ) (a : SingularCapProduct.Cochain X 1)
    (ha : SingularCapProduct.coboundary 1 a = 0)
    (b : SingularCapProduct.Cochain Y q) (σ : SingularChains.SingularSimplex X 1)
    (ρ : SingularChains.SingularSimplex Y q)
    (s : Fin (q+2) → SingularChains.Simplex 1 × SingularChains.Simplex q) (hs : (s 1).1 = (s 0).1) :
    SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)
      (SingularChains.inducedChain (σ.prodMap ρ) (q+1)
        (SingularHomology.productAffineChainMap 1 q (q+1) (SingularMayerVietoris.formalSimplex s))) =
      0 := by
  rw [cupCross_formalSimplex]
  have e : (fun j => (s (SingularCapProduct.frontFun 1 q (q+1) (Nat.add_comm 1 q) j)).1) =
      fun _ => (s 0).1 := by
    funext j
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rfl
    · have h1 : SingularCapProduct.frontFun 1 q (q+1) (Nat.add_comm 1 q) 1 = 1 :=
        Fin.ext (by simp [SingularCapProduct.frontFun])
      rw [h1, hs]
  rw [e, SingularHomology.affineSimplex_constant, ContinuousMap.comp_const]
  have h0 : a (SingularChains.simplexChain X 1
      (ContinuousMap.const (stdSimplex ℝ (Fin (1 + 1))) (σ (s 0).1))) = 0 :=
    oneCocycle_constantEdge X a ha (σ (s 0).1)
  rw [h0, zero_mul]

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
/-- The cup–cross evaluation on simplex generators (P023): the cone on `(v₁, w)` contributes
`a(σ) b(ρ)`, the cone on `(v₀, w)` and the cone on the correction term start with constant
first edges. -/
theorem cup_cross_simplex (X Y : TopCat.{0}) (q : ℕ)
    (a : SingularCapProduct.Cochain X 1) (ha : SingularCapProduct.coboundary 1 a = 0)
    (b : SingularCapProduct.Cochain Y q)
    (σ : SingularChains.SingularSimplex X 1) (ρ : SingularChains.SingularSimplex Y q) :
    SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)
      (SingularHomology.crossProductEdge X Y q (SingularChains.simplexChain X 1 σ)
        (SingularChains.simplexChain Y q ρ)) =
      a (SingularChains.simplexChain X 1 σ) * b (SingularChains.simplexChain Y q ρ) := by
  rw [SingularHomology.crossProductEdge_simplex]
  let Φ : SingularMayerVietoris.FormalChains (SingularChains.Simplex 1 × SingularChains.Simplex q)
      (q+2) →ₗ[ℤ] ℤ :=
    (SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)).comp
      ((SingularChains.inducedChain (σ.prodMap ρ) (q+1)).comp
        (SingularHomology.productAffineChainMap 1 q (q+1)))
  have hΦ : ∀ s, Φ (SingularMayerVietoris.formalSimplex s) =
      a (SingularChains.simplexChain X 1 (σ.comp (SingularMayerVietoris.affineSimplex
        (fun j => (s (SingularCapProduct.frontFun 1 q (q+1) (Nat.add_comm 1 q) j)).1)))) *
      b (SingularChains.simplexChain Y q (ρ.comp (SingularMayerVietoris.affineSimplex
        (fun j => (s (SingularCapProduct.backFun 1 q (q+1) (Nat.add_comm 1 q) j)).2)))) :=
    fun s => cupCross_formalSimplex q a b σ ρ s
  have hΦ0 : ∀ s : Fin (q+2) → SingularChains.Simplex 1 × SingularChains.Simplex q,
      (s 1).1 = (s 0).1 → Φ (SingularMayerVietoris.formalSimplex s) = 0 :=
    fun s hs => cupCross_formalSimplex_eq_zero q a ha b σ ρ s hs
  change Φ (SingularHomology.formalEdgeCrossProduct q
    (SingularMayerVietoris.formalSimplex (SingularMayerVietoris.stdVertices 1))
    (SingularMayerVietoris.formalSimplex (SingularMayerVietoris.stdVertices q))) = _
  rcases q with _ | q
  · rw [SingularHomology.formalEdgeCrossProduct_zero_simplex_right,
      SingularMayerVietoris.formalMap_simplex, hΦ]
    have e1 : (fun j => (((fun x => (x, SingularMayerVietoris.stdVertices 0 0)) ∘
        SingularMayerVietoris.stdVertices 1) (SingularCapProduct.frontFun 1 0 (0+1)
          (Nat.add_comm 1 0) j)).1) = SingularMayerVietoris.stdVertices 1 := rfl
    have e2 : (fun j => (((fun x => (x, SingularMayerVietoris.stdVertices 0 0)) ∘
        SingularMayerVietoris.stdVertices 1) (SingularCapProduct.backFun 1 0 (0+1)
          (Nat.add_comm 1 0) j)).2) = SingularMayerVietoris.stdVertices 0 := by
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj]
      rfl
    rw [e1, e2, SingularMayerVietoris.affineSimplex_stdVertices,
      SingularMayerVietoris.affineSimplex_stdVertices]
    rfl
  · rw [SingularHomology.formalEdgeCrossProduct_simplex_succ, SingularHomology.formalBoundary_edge_simplex]
    simp only [map_sub, LinearMap.sub_apply, SingularHomology.formalPointCrossProduct_simplex,
      SingularMayerVietoris.formalCone_simplex]
    rw [hΦ0 (Fin.cons (SingularMayerVietoris.stdVertices 1 0, SingularMayerVietoris.stdVertices (q + 1) 0)
      (fun i => (SingularMayerVietoris.stdVertices 1 0, SingularMayerVietoris.stdVertices (q + 1) i)))
      rfl, sub_zero]
    have hcorr : Φ (SingularMayerVietoris.formalCone (SingularMayerVietoris.stdVertices 1 0,
        SingularMayerVietoris.stdVertices (q+1) 0) (q+2)
        (SingularHomology.formalEdgeCrossProduct q
          (SingularMayerVietoris.formalSimplex (SingularMayerVietoris.stdVertices 1))
          (SingularMayerVietoris.formalBoundary (q+1)
            (SingularMayerVietoris.formalSimplex (SingularMayerVietoris.stdVertices (q+1)))))) = 0 := by
      rw [SingularMayerVietoris.formalBoundary_simplex, map_sum, map_sum, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_zsmul, map_zsmul, map_zsmul]
      refine (congrArg _ ?_).trans (smul_zero _)
      exact formalChain_eq_zero_of_support (Φ.comp (SingularMayerVietoris.formalCone _ (q+2))) _
        (fun t ht => by
          rw [LinearMap.comp_apply, SingularMayerVietoris.formalCone_simplex]
          apply hΦ0
          exact formalEdgeCrossProduct_firstVertex q _ _ t ht)
    rw [hcorr, sub_zero, hΦ]
    have e1 : (fun j => ((Fin.cons (SingularMayerVietoris.stdVertices 1 0,
        SingularMayerVietoris.stdVertices (q + 1) 0)
        (fun i => (SingularMayerVietoris.stdVertices 1 1, SingularMayerVietoris.stdVertices (q + 1) i)) :
          Fin (q+1+2) → SingularChains.Simplex 1 × SingularChains.Simplex (q+1))
          (SingularCapProduct.frontFun 1 (q+1) (q+1+1) (Nat.add_comm 1 (q+1)) j)).1) =
        SingularMayerVietoris.stdVertices 1 := by
      funext j
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · rfl
      · have h1 : SingularCapProduct.frontFun 1 (q+1) (q+1+1) (Nat.add_comm 1 (q+1)) 1 = Fin.succ 0 :=
          Fin.ext (by simp [SingularCapProduct.frontFun])
        rw [h1, Fin.cons_succ]
    have e2 : (fun j => ((Fin.cons (SingularMayerVietoris.stdVertices 1 0,
        SingularMayerVietoris.stdVertices (q + 1) 0)
        (fun i => (SingularMayerVietoris.stdVertices 1 1, SingularMayerVietoris.stdVertices (q + 1) i)) :
          Fin (q+1+2) → SingularChains.Simplex 1 × SingularChains.Simplex (q+1))
          (SingularCapProduct.backFun 1 (q+1) (q+1+1) (Nat.add_comm 1 (q+1)) j)).2) =
        SingularMayerVietoris.stdVertices (q+1) := by
      funext j
      have h1 : SingularCapProduct.backFun 1 (q+1) (q+1+1) (Nat.add_comm 1 (q+1)) j = Fin.succ j :=
        Fin.ext (by simp [SingularCapProduct.backFun]; omega)
      rw [h1, Fin.cons_succ]
    rw [e1, e2, SingularMayerVietoris.affineSimplex_stdVertices,
      SingularMayerVietoris.affineSimplex_stdVertices]
    rfl

attribute [local instance] SingularHomology.integerLinearMapModule
    SingularHomology.integerTensorModule in
/-- The cup–cross evaluation lemma (P023): `(pr_X^* a ∪ pr_Y^* b)(u × z) = a(u) b(z)` for a
degree-one cocycle `a`. -/
theorem cup_cross_cochain (X Y : TopCat.{0}) (q : ℕ)
    (a : SingularCapProduct.Cochain X 1) (ha : SingularCapProduct.coboundary 1 a = 0)
    (b : SingularCapProduct.Cochain Y q)
    (u : SingularChains.Chains X 1) (z : SingularChains.Chains Y q) :
    SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)
      (SingularHomology.crossProductEdge X Y q u z) = a u * b z := by
  have key : (SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
      (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
      (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)).comp
        (SingularHomology.integerBilinearRightApply (SingularHomology.crossProductEdge X Y q) z) =
      b z • a := by
    refine SingularChains.chainMap_ext X 1 fun σ => ?_
    rw [LinearMap.comp_apply, SingularHomology.integerBilinearRightApply_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_comm]
    have key2 : (SingularCapProduct.cupChain 1 q (q+1) (Nat.add_comm 1 q)
        (SingularCapProduct.pullback (ContinuousMap.fst : C(X × Y, X)) 1 a)
        (SingularCapProduct.pullback (ContinuousMap.snd : C(X × Y, Y)) q b)).comp
          (SingularHomology.crossProductEdge X Y q (SingularChains.simplexChain X 1 σ)) =
        a (SingularChains.simplexChain X 1 σ) • b := by
      refine SingularChains.chainMap_ext Y q fun ρ => ?_
      rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
      exact cup_cross_simplex X Y q a ha b σ ρ
    exact LinearMap.congr_fun key2 z
  have := LinearMap.congr_fun key u
  rw [LinearMap.comp_apply, SingularHomology.integerBilinearRightApply_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm] at this
  exact this

/-- The cup–cross evaluation on homology: `⟨pr_X^*a ∪ pr_Y^*b, u × z⟩ = ⟨a, u⟩⟨b, z⟩`. -/
theorem cup_cross_evaluation (X Y : TopCat.{0}) (q : ℕ)
    (a : Coh X 1) (b : Coh Y q) (u : Hom X 1) (z : Hom Y q) :
    evaluation (TopCat.of (X × Y)) (q+1)
      (Nat.add_comm 1 q ▸ cup (TopCat.of (X × Y)) 1 q
        (pullback (TopCat.ofHom ContinuousMap.fst) 1 a)
        (pullback (TopCat.ofHom ContinuousMap.snd) q b))
      (SingularHomology.crossProductHomology X Y q u z) =
      evaluation X 1 a u * evaluation Y q b z := by
  obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 1 a
  obtain ⟨ψ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ q b
  obtain ⟨c, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ 1 u
  obtain ⟨d, rfl⟩ := HomologicalComplex.ChainCycleLift.cycleClass_surjective _ q z
  rw [pullback_cocycleClass, pullback_cocycleClass, cup_cocycleClass, cast_cocycleClass,
    evaluation_cocycleClass, evaluation_cocycleClass]
  have hx := SingularHomology.crossProductHomology_cycleClass X Y q c d
  erw [hx, evaluation_cocycleClass]
  erw [SingularHomology.crossProductCycles_val]
  change SingularCapProduct.toCochain (q+1) (Nat.add_comm 1 q ▸ cupCocycleOf _ 1 q _ _).1 _ = _
  rw [cast_cocycle_val]
  exact (LinearMap.congr_fun (toCochain_cast_cupCochain (TopCat.of (X × Y)) (Nat.add_comm 1 q)
    (CochainCocycle.mapCocycle 1 (SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (TopCat.Hom.hom (TopCat.ofHom ContinuousMap.fst))) φ).1
    (CochainCocycle.mapCocycle q (SingularCochains.pullback (AddCommGrpCat.of ℤ)
      (TopCat.Hom.hom (TopCat.ofHom ContinuousMap.snd))) ψ).1)
    (SingularHomology.crossProductEdge X Y q c.1 d.1)).trans
    (cup_cross_cochain X Y q (SingularCapProduct.toCochain 1 φ.1)
      (SingularCapProduct.coboundary_toCochain 1 φ) (SingularCapProduct.toCochain q ψ.1) c.1 d.1)

end SingularIntegralCohomology

end
