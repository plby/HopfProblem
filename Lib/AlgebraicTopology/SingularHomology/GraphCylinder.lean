/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.AlgebraicTopology.SingularHomology.CrossProduct.Naturality
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder
import Lib.AlgebraicTopology.SingularHomology.Relative.Disconnected
import Lib.AlgebraicTopology.SingularHomology.Relative.Support

/-!
# Graph cylinders

Let `Γ` be a finite graph, `T = (S¹)ᵐ` a torus and `f : Γ × T → X` a map which is constant on
each vertex fibre, with values in a finite discrete set `V ⊆ X`, and which on each edge fibre
is a collapsed cylinder `(t, y) ↦ Sₑ(Φ₁(t, θₑ(y)))` onto a sphere `Sₑ : ℙ¹ → X` with poles in
`V`, `θₑ` an integral character of `T`.  For a graph cycle `a = ∑ aₑ e` and `v ∈ H₁(T)`,

  `f_*([a] × v) = ∑ aₑ θₑ(v) Sₑ_*[ℙ¹]`   (`mixed_cycle`).

The proof computes in `H₂(X, V)`, where each edge contributes a relative cylinder class, and
returns to `H₂(X)` because `H₂(X) → H₂(X, V)` is injective for discrete `V`.  The cross product
is natural in the base (`replace_base_cycle`), and a loop of the torus has the class of the
integral displacement of any lift (`loop_class_of_lift`).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], Theorem 2.10 and Theorem 3B.6
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.GraphCylinder
open _root_.SingularChains _root_.SingularMayerVietoris
open SingularHomology.ProjectiveLineCylinder

/-- A finite graph: injective vertices, edges covering the space, disjoint injective open edges
and no vertex in an open edge, in a Hausdorff space. -/
def IsFiniteGraph {E Γ : Type} [Fintype E] [TopologicalSpace Γ]
    (n : ℕ) (vertex : Fin n → Γ) (source target : E → Fin n)
    (edge : ∀ e, Path (vertex (source e)) (vertex (target e))) : Prop :=
  T2Space Γ ∧ Function.Injective vertex ∧
  (∀ x : Γ, (∃ j, vertex j = x) ∨ ∃ e t, edge e t = x) ∧
  (∀ (e e' : E) (s t : unitInterval), s ≠ 0 → s ≠ 1 →
    edge e s = edge e' t → e = e' ∧ s = t) ∧
  (∀ (e : E) (t : unitInterval) (j : Fin n), t ≠ 0 → t ≠ 1 → edge e t ≠ vertex j)

/-- The class of a sum of relative cycles is the sum of their classes. -/
private theorem relativeHomologyClass_sum {X E : Type} [TopologicalSpace X] [Fintype E] (A : Set X)
    (n : ℕ) (a : E → ℤ) (c : E → Chains X n)
    (hc : ∀ e, ((singularComplex X).d n (n - 1)).hom (c e) ∈
      supportedChainSubmodule A (n - 1))
    (hs : ((singularComplex X).d n (n - 1)).hom (∑ e, a e • c e) ∈
      supportedChainSubmodule A (n - 1)) :
    _root_.RelativeSingularHomology.relativeHomologyClass A n (∑ e, a e • c e) hs =
      ∑ e, a e • _root_.RelativeSingularHomology.relativeHomologyClass A n (c e) (hc e) := by
  unfold _root_.RelativeSingularHomology.relativeHomologyClass
  have hcyc : _root_.RelativeSingularHomology.relativeCycle A n (∑ e, a e • c e) hs =
      ∑ e, a e • _root_.RelativeSingularHomology.relativeCycle A n (c e) (hc e) := by
    apply Subtype.ext
    rw [_root_.RelativeSingularHomology.relativeCycle_val, Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower, _root_.RelativeSingularHomology.relativeCycle_val]
    rw [_root_.RelativeSingularHomology.relativeClass]
    change (supportedChainSubmodule A n).mkQ (∑ e, a e • c e) = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  rw [hcyc, map_sum]
  simp only [map_zsmul]

/-- The chain of a path is the pushforward of the chain of the interval. -/
private theorem pathChain_eq_inducedChain {Γ : Type} [TopologicalSpace Γ] {x y : Γ} (p : Path x y) :
    pathChain p = inducedChain p.toContinuousMap 1 (pathChain intervalPath) := by
  have h : intervalPath = Path.id := Path.ext rfl
  rw [h, ← _root_.Hurewicz.DegreeTwo.intervalChain, _root_.Hurewicz.DegreeTwo.induced_intervalChain]

private theorem relativeHomologyClass_eq_of_eq {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    {c c' : Chains X n} (h : c = c') (hc) (hc') :
    _root_.RelativeSingularHomology.relativeHomologyClass A n c hc =
      _root_.RelativeSingularHomology.relativeHomologyClass A n c' hc' := by
  subst h; rfl

/-- On an edge, the graph cylinder chain is the pushforward of the cylinder chain. -/
private theorem crossProductEdge_pathChain {Γ Y : Type} [TopologicalSpace Γ] [TopologicalSpace Y]
    {x y : Γ} (p : Path x y) (b : Chains Y 1) :
    _root_.SingularHomology.crossProductEdge Γ Y 1 (pathChain p) b =
      inducedChain (p.toContinuousMap.prodMap (ContinuousMap.id Y)) 2
        (_root_.SingularHomology.crossProductEdge unitInterval Y 1 (pathChain intervalPath) b) := by
  rw [_root_.SingularHomology.crossProductEdge_natural, ← pathChain_eq_inducedChain,
    SingularChains.inducedChain_id]
  rfl

/-- A collapsed cylinder in `X` with poles in `V` has class `k j(S_*[ℙ¹])`. -/
private theorem sphere_cylinder_class {X : Type} [TopologicalSpace X] (V : Set X) (sphere : C(Line, X))
    (hmaps : Set.MapsTo sphere poles V) (k : ℤ)
    (h : ((singularComplex X).d 2 (2 - 1)).hom (inducedChain (sphere.comp (polarMap k)) 2 cylinderChain) ∈
      supportedChainSubmodule V (2 - 1)) :
    _root_.RelativeSingularHomology.relativeHomologyClass V 2
        (inducedChain (sphere.comp (polarMap k)) 2 cylinderChain) h =
      k • _root_.RelativeSingularHomology.relativeProjectionHomologyMap V 2
        (singularHomologyMap sphere 2 positiveClass) := by
  have h1 := _root_.RelativeSingularHomology.relativeHomologyMap_relativeHomologyClass
    (sphere.comp (polarMap k)) (hmaps.comp (polarMap_boundary k)) 2 cylinderChain
    cylinderChain_boundary_mem
  rw [← cylinderClass_eq] at h1
  rw [← h1, ← _root_.RelativeSingularHomology.relativeHomologyMap_comp_apply (polarMap k) sphere
    (polarMap_boundary k) hmaps, polarMap_degree, map_zsmul]
  congr 1
  exact LinearMap.congr_fun
    (_root_.RelativeSingularHomology.relativeHomologyMap_relativeProjectionHomologyMap sphere hmaps 2)
    positiveClass

set_option linter.unusedVariables false in
theorem mixed_cycle {E Γ X : Type} [Fintype E] [TopologicalSpace Γ] [TopologicalSpace X]
    (m : ℕ) (V : Set X) [Finite V] [DiscreteTopology V]
    (n : ℕ) (vertex : Fin n → Γ) (source target : E → Fin n)
    (edge : ∀ e, Path (vertex (source e)) (vertex (target e)))
    (hgraph : IsFiniteGraph n vertex source target edge)
    (a : E → ℤ) (ha : ((singularComplex Γ).d 1 0).hom (∑ e, a e • pathChain (edge e)) = 0)
    (f : C(Γ × _root_.PeriodTorusHigherHomology.ProductTorus m, X))
    (hvertex : ∀ j : Fin n, ∃ p : V, ∀ y, f (vertex j,y) = p.val)
    (sphere : E → C(Line,X))
    (hsphere : ∀ e, Topology.IsEmbedding (sphere e))
    (hdistinct : ∀ e, sphere e zeroPole ≠ sphere e infinityPole)
    (character : E → Fin m → ℤ)
    (hzero : ∀ e, sphere e zeroPole ∈ V) (hinfty : ∀ e, sphere e infinityPole ∈ V)
    (hstrip : ∀ (e : E) (t : unitInterval) (y : _root_.PeriodTorusHigherHomology.ProductTorus m),
      f (edge e t,y) = sphere e (polarMap 1 (t,torusCharacter m (character e) y)))
    (v : Fin m → ℤ) :
    singularHomologyMap f 2
      (_root_.SingularHomology.crossProductHomology Γ (_root_.PeriodTorusHigherHomology.ProductTorus m) 1
        (ModuleHomology.cycleClass (singularComplex Γ) 1
          (ModuleHomology.mkCycle (singularComplex Γ) 1 (∑ e, a e • pathChain (edge e)) ha))
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv m v)) =
      ∑ e, (a e * ∑ i, character e i * v i) • singularHomologyMap (sphere e) 2 positiveClass := by
  classical
  let T := _root_.PeriodTorusHigherHomology.ProductTorus m
  let L := _root_.PeriodTorusHigherHomology.CirclePaths.positiveLoop
  let g : C(ProjectiveLineCylinder.Circle, T) := _root_.PeriodTorusHigherHomology.coordinateCircleMap v
  let F : C(Γ × ProjectiveLineCylinder.Circle, X) := f.comp ((ContinuousMap.id Γ).prodMap g)
  let k : E → ℤ := fun e => ∑ i, character e i * v i
  let zΓ := ModuleHomology.mkCycle (singularComplex Γ) 1 (∑ e, a e • pathChain (edge e)) ha
  -- the torus class is the image of the circle generator
  have hv : _root_.PeriodTorusHigherHomology.coordinateH1Equiv m v =
      singularHomologyMap g 1 circleClass := by
    change _root_.PeriodTorusHigherHomology.coordinateH1 m v = _
    rw [_root_.PeriodTorusHigherHomology.coordinateH1_apply]
    exact (_root_.PeriodTorusHigherHomology.coordinateCircleMap_positiveHomology v).symm
  have hcross : singularHomologyMap f 2
      (_root_.SingularHomology.crossProductHomology Γ T 1 (ModuleHomology.cycleClass _ 1 zΓ)
        (_root_.PeriodTorusHigherHomology.coordinateH1Equiv m v)) =
      singularHomologyMap F 2 (_root_.SingularHomology.crossProductHomology Γ ProjectiveLineCylinder.Circle 1
        (ModuleHomology.cycleClass _ 1 zΓ) circleClass) := by
    rw [hv, singularHomologyMap_comp_apply]
    congr 1
    have hn := _root_.SingularHomology.crossProductHomology_natural (ContinuousMap.id Γ) g 1
      (ModuleHomology.cycleClass _ 1 zΓ) circleClass
    have hid : (HomologicalComplex.homologyMap (singularChainMap (ContinuousMap.id Γ)) 1).hom
        (ModuleHomology.cycleClass _ 1 zΓ) = ModuleHomology.cycleClass _ 1 zΓ := by
      change singularHomologyMap (ContinuousMap.id Γ) 1 _ = _
      rw [_root_.SingularHomology.singularHomologyMap_id]; rfl
    rw [hid] at hn
    exact hn.symm
  -- each edge contributes a collapsed cylinder
  have hmaps : ∀ e, Set.MapsTo (sphere e) poles V := by
    rintro e x (hx | hx)
    · rw [hx]; exact hzero e
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hinfty e
  have hedge : ∀ e, F.comp ((edge e).toContinuousMap.prodMap (ContinuousMap.id ProjectiveLineCylinder.Circle)) =
      (sphere e).comp (polarMap (k e)) := by
    intro e
    ext1 ⟨t, s⟩
    change f (edge e t, g s) = sphere e (polarMap (k e) (t, s))
    rw [hstrip, torusCharacter_loop, polarMap_eq_comp (k e)]
    rfl
  have hchain : inducedChain F 2 (_root_.SingularHomology.crossProductEdge Γ ProjectiveLineCylinder.Circle 1
      (∑ e, a e • pathChain (edge e)) (pathChain L)) =
      ∑ e, a e • inducedChain ((sphere e).comp (polarMap (k e))) 2 cylinderChain := by
    rw [map_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_zsmul]
    change inducedChain F 2 (a e • _root_.SingularHomology.crossProductEdge Γ
      ProjectiveLineCylinder.Circle 1 (pathChain (edge e)) (pathChain L)) = _
    rw [map_zsmul, crossProductEdge_pathChain, ← hedge e,
      SingularChains.inducedChain_comp ((edge e).toContinuousMap.prodMap
        (ContinuousMap.id ProjectiveLineCylinder.Circle)) F, LinearMap.comp_apply]
    rfl
  have hsupp : ∀ e, ((singularComplex X).d 2 (2 - 1)).hom
      (inducedChain ((sphere e).comp (polarMap (k e))) 2 cylinderChain) ∈
        supportedChainSubmodule V (2 - 1) := by
    intro e
    change ((singularComplex X).d 2 1).hom _ ∈ supportedChainSubmodule V 1
    rw [← SingularChains.inducedChain_boundary]
    exact _root_.RelativeSingularHomology.inducedChain_mem_supported_of_mapsTo
      ((sphere e).comp (polarMap (k e))) ((hmaps e).comp (polarMap_boundary (k e))) 1 _
      cylinderChain_boundary_mem
  rw [hcross]
  apply (_root_.RelativeSingularHomology.absoluteRelativeTwoEquiv V).injective
  rw [_root_.RelativeSingularHomology.absoluteRelativeTwoEquiv_apply,
    _root_.RelativeSingularHomology.absoluteRelativeTwoEquiv_apply]
  have hL : circleClass = ModuleHomology.cycleClass (singularComplex ProjectiveLineCylinder.Circle) 1
      (ModuleHomology.mkCycle _ 1 (pathChain L) (boundaryOne_loop L)) := rfl
  rw [hL, _root_.SingularHomology.crossProductHomology_cycleClass]
  change _root_.RelativeSingularHomology.relativeProjectionHomologyMap V 2
    ((HomologicalComplex.homologyMap (singularChainMap F) 2).hom (ModuleHomology.cycleClass _ 2 _)) = _
  rw [ModuleHomology.homologyMap_cycleClass,
    _root_.RelativeSingularHomology.relativeProjectionHomologyMap_cycleClass]
  rw [relativeHomologyClass_eq_of_eq V 2 (c' := ∑ e, a e • inducedChain ((sphere e).comp
      (polarMap (k e))) 2 cylinderChain) (by rw [ModuleHomology.mapCycles_val]; exact hchain) _
      (by
        rw [map_sum]
        exact Submodule.sum_mem _ fun e _ => by
          rw [map_zsmul]; exact Submodule.smul_of_tower_mem _ _ (hsupp e)),
    relativeHomologyClass_sum V 2 a _ hsupp]
  simp only [sphere_cylinder_class V (sphere _) (hmaps _), map_sum, map_zsmul, mul_zsmul]
  rfl

theorem replace_base_cycle {Γ B T X : Type} [TopologicalSpace Γ] [TopologicalSpace B]
    [TopologicalSpace T] [TopologicalSpace X] (i : C(Γ,B)) (c : C(B × T,X))
    (a : SingularHomology Γ 1) (β : SingularHomology B 1) (v : SingularHomology T 1)
    (hβ : singularHomologyMap i 1 a = β) :
    singularHomologyMap c 2 (_root_.SingularHomology.crossProductHomology B T 1 β v) =
      singularHomologyMap (c.comp (i.prodMap (ContinuousMap.id T))) 2
        (_root_.SingularHomology.crossProductHomology Γ T 1 a v) := by
  rw [← hβ, singularHomologyMap_comp_apply]
  congr 1
  have hn := _root_.SingularHomology.crossProductHomology_natural i (ContinuousMap.id T) 1 a v
  have hid : (HomologicalComplex.homologyMap (singularChainMap (ContinuousMap.id T)) 1).hom v = v := by
    change singularHomologyMap (ContinuousMap.id T) 1 v = v
    rw [_root_.SingularHomology.singularHomologyMap_id]; rfl
  rw [hid] at hn
  exact hn.symm

theorem loop_class_of_lift (m : ℕ) (z : _root_.PeriodTorusHigherHomology.ProductTorus m)
    (l : Path z z) (lift : C(unitInterval, Fin m → ℝ)) (v : Fin m → ℤ)
    (hl : ∀ t, _root_.PeriodTorusHigherHomology.coordinateProjection m (lift t) = l t)
    (hv : lift 1 - lift 0 = fun i => (v i : ℝ)) :
    loopHomologyClass l = _root_.PeriodTorusHigherHomology.coordinateH1Equiv m v := by
  classical
  let π := _root_.PeriodTorusHigherHomology.coordinateProjection m
  have hπ : Continuous π := _root_.PeriodTorusHigherHomology.coordinateProjection_continuous m
  let vr : Fin m → ℝ := fun i => (v i : ℝ)
  have h1 : lift 1 = lift 0 + vr := by
    have : vr = lift 1 - lift 0 := hv.symm
    rw [this]; abel
  let P₁ : Path (lift 0) (lift 1) := ⟨lift, rfl, rfl⟩
  let P₂ : Path (lift 0) (lift 1) :=
    { toFun := fun t => lift 0 + (t : ℝ) • vr
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [h1] }
  have hz0 : z = π (lift 0) := by rw [hl 0, l.source]
  have hz1 : z = π (lift 1) := by rw [hl 1, l.target]
  -- translation by `z`, homotopic to the identity
  let τ : C(_root_.PeriodTorusHigherHomology.ProductTorus m,
      _root_.PeriodTorusHigherHomology.ProductTorus m) :=
    ⟨fun y => z + y, continuous_const.add continuous_id⟩
  have hτ : (ContinuousMap.id _).Homotopic τ := by
    refine ⟨{ toFun := fun p => π ((p.1 : ℝ) • lift 0) + p.2
              continuous_toFun := by
                refine (hπ.comp ?_).add continuous_snd
                exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
              map_zero_left := fun y => by simp
              map_one_left := fun y => by simp [τ, hz0] }⟩
  have hper : loopHomologyClass ((_root_.PeriodTorusHigherHomology.coordinatePeriodLoop m v).map
      τ.continuous) = _root_.PeriodTorusHigherHomology.coordinateH1Equiv m v := by
    rw [← inducedHomology_loopHomologyClass]
    change singularHomologyMap τ 1 _ = _
    rw [← _root_.SingularHomology.homotopic_homologyMap hτ, _root_.SingularHomology.singularHomologyMap_id]
    change _ = _root_.PeriodTorusHigherHomology.coordinateH1 m v
    rw [_root_.PeriodTorusHigherHomology.coordinateH1_apply]
    rfl
  rw [← hper]
  apply homologyToChainClass_injective
  rw [homologyToChainClass_loopHomologyClass, homologyToChainClass_loopHomologyClass]
  have hl₁ : l = (P₁.map hπ).cast hz0 hz1 := Path.ext (funext fun t => (hl t).symm)
  have hτ0 : π (lift 0) = τ 0 := by simp [τ, hz0]
  have hτ1 : π (lift 1) = τ 0 := by simp [τ, ← hz1]
  have hl₂ : P₂.map hπ = ((_root_.PeriodTorusHigherHomology.coordinatePeriodLoop m v).map
      τ.continuous).cast hτ0 hτ1 := by
    apply Path.ext
    funext t
    change π (lift 0 + (t : ℝ) • vr) = z + _root_.PeriodTorusHigherHomology.coordinatePeriodLoop m v t
    rw [map_add, _root_.PeriodTorusHigherHomology.coordinatePeriodLoop_eq_projection, ← hz0]
  rw [hl₁, pathClass_cast,
    pathClass_homotopic ((SimplyConnectedSpace.paths_homotopic P₁ P₂).map ⟨π, hπ⟩), hl₂,
    pathClass_cast]

end SingularHomology.GraphCylinder
