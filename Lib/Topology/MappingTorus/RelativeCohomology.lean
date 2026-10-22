/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.RelativeCup
import Lib.Topology.MappingTorus.Basic

/-!
# The oriented relative cylinder and the cut of a mapping torus

For a space `X` put `D = [0,1] × X` and `E = {0,1} × X`. The cohomology of `E` is the product of
two copies of the cohomology of `X` (a singular simplex has connected domain), and restriction
`H^r(D) → H^r(E)` is the diagonal, because each end inclusion is a homotopy inverse of the
projection. Exactness of the pair sequence therefore makes the connecting homomorphism an
isomorphism

  `S_X : H^r(X) ≅ H^{r+1}(D, E)`, `S_X(v) = ∂(0, v)`, with `∂(a, b) = S_X(b - a)`,

and `H^0(D, E) = 0`. With `ε = ∂(0, 1) ∈ H^1(D, E)` one has `S_X(v) = ε ∪ pr₂^* v` (relative cup
product), and `S_X` is natural in `X`.

For a self-homeomorphism `f` of `X` the cut `c : (D, E) → (M_f, F)`, `c(s, x) = [s, x]`, onto the
mapping torus and its fibre `F = [0, X]` induces an isomorphism on relative cohomology (excision
of `F` from a collar, which retracts onto `F`; on the cylinder the two end collars retract onto
`E`).

## Main definitions and results

* `MappingTorusCohomology.endpointsEquiv`, `suspension`, `connecting_endpoints`, `cylinder_zero`,
  `suspension_cup`, `suspension_natural`.
* `MappingTorusCohomology.cut`, `cut_bijective`, `cutEquiv`, `mappingTorus_relative_zero`,
  `fibreHomeomorph`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.1, §3.2
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace MappingTorusCohomology

open SingularMayerVietoris RelativeSingularHomology CochainCocycle SingularCapProduct
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-! ### Cohomology of a binary sum -/

section Sum

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

theorem dualMap_add {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f g : K ⟶ L) :
    dualMap intCoeff (f + g) = dualMap intCoeff f + dualMap intCoeff g := by
  ext n φ
  exact AddMonoidHom.ext fun c => (cochainAddHom intCoeff L n φ).map_add ((f.f n).hom c) ((g.f n).hom c)

theorem dualMap_zero {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} :
    dualMap intCoeff (0 : K ⟶ L) = 0 := by
  have h := dualMap_add (0 : K ⟶ L) 0
  rw [add_zero] at h
  exact add_eq_left.mp h.symm

theorem cohomologyHom_add {K L : CochainComplex AddCommGrpCat.{0} ℕ} (f g : K ⟶ L) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (f + g) n =
      CohomologyLongExact.cohomologyHom f n + CohomologyLongExact.cohomologyHom g n := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_add]
  rfl

theorem cohomologyHom_zero {K L : CochainComplex AddCommGrpCat.{0} ℕ} (n : ℕ) :
    CohomologyLongExact.cohomologyHom (0 : K ⟶ L) n = 0 := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_zero]
  rfl

theorem cohomologyHom_id (K : CochainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    CohomologyLongExact.cohomologyHom (𝟙 K) n = AddMonoidHom.id _ := by
  unfold CohomologyLongExact.cohomologyHom
  rw [HomologicalComplex.homologyMap_id]
  rfl

theorem cohomologyHom_comp_apply {K L M : CochainComplex AddCommGrpCat.{0} ℕ} (f : K ⟶ L)
    (g : L ⟶ M) (n : ℕ) (x : K.homology n) :
    CohomologyLongExact.cohomologyHom (f ≫ g) n x =
      CohomologyLongExact.cohomologyHom g n (CohomologyLongExact.cohomologyHom f n x) := by
  rw [CohomologyLongExact.cohomologyHom_comp]
  rfl

/-- The two restrictions out of the cohomology of the dual of a biproduct are jointly bijective. -/
theorem dualBiprod_bijective (K L : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    Function.Bijective (fun x : (dualComplex intCoeff (K ⊞ L)).homology n =>
      (CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inl : K ⟶ K ⊞ L)) n x,
        CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inr : L ⟶ K ⊞ L)) n x)) := by
  set u := CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inl : K ⟶ K ⊞ L)) n
  set v := CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.inr : L ⟶ K ⊞ L)) n
  set s := CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.fst : K ⊞ L ⟶ K)) n
  set t := CohomologyLongExact.cohomologyHom (dualMap intCoeff (Limits.biprod.snd : K ⊞ L ⟶ L)) n
  have hus : ∀ a, u (s a) = a := fun a => by
    rw [← cohomologyHom_comp_apply, ← dualMap_comp, Limits.biprod.inl_fst, dualMap_id,
      cohomologyHom_id]
    rfl
  have hvt : ∀ b, v (t b) = b := fun b => by
    rw [← cohomologyHom_comp_apply, ← dualMap_comp, Limits.biprod.inr_snd, dualMap_id,
      cohomologyHom_id]
    rfl
  have hut : ∀ b, u (t b) = 0 := fun b => by
    rw [← cohomologyHom_comp_apply, ← dualMap_comp, Limits.biprod.inl_snd, dualMap_zero,
      cohomologyHom_zero]
    rfl
  have hvs : ∀ a, v (s a) = 0 := fun a => by
    rw [← cohomologyHom_comp_apply, ← dualMap_comp, Limits.biprod.inr_fst, dualMap_zero,
      cohomologyHom_zero]
    rfl
  have htot : ∀ x, s (u x) + t (v x) = x := fun x => by
    change CohomologyLongExact.cohomologyHom _ n (CohomologyLongExact.cohomologyHom _ n x) +
      CohomologyLongExact.cohomologyHom _ n (CohomologyLongExact.cohomologyHom _ n x) = x
    rw [← cohomologyHom_comp_apply, ← cohomologyHom_comp_apply, ← dualMap_comp, ← dualMap_comp,
      ← AddMonoidHom.add_apply, ← cohomologyHom_add, ← dualMap_add, Limits.biprod.total,
      dualMap_id, cohomologyHom_id]
    rfl
  constructor
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← htot x, ← htot y, hxy.1, hxy.2]
  · rintro ⟨a, b⟩
    refine ⟨s a + t b, ?_⟩
    simp only [map_add, hus, hvt, hut, hvs, add_zero, zero_add]

theorem cohomologyHom_sumInl (n : ℕ)
    (z : (dualComplex intCoeff (SingularChains.singularComplex (P ⊕ Q))).homology n) :
    CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (SingularHomology.sumInlMap P Q))) n z =
      CohomologyLongExact.cohomologyHom (dualMap intCoeff Limits.biprod.inl) n
        (CohomologyLongExact.cohomologyHom
          (dualMap intCoeff (SingularHomology.sumChainComplexMap P Q)) n z) := by
  rw [← cohomologyHom_comp_apply, ← dualMap_comp]
  unfold SingularHomology.sumChainComplexMap
  rw [Limits.biprod.inl_desc]

theorem cohomologyHom_sumInr (n : ℕ)
    (z : (dualComplex intCoeff (SingularChains.singularComplex (P ⊕ Q))).homology n) :
    CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (SingularHomology.sumInrMap P Q))) n z =
      CohomologyLongExact.cohomologyHom (dualMap intCoeff Limits.biprod.inr) n
        (CohomologyLongExact.cohomologyHom
          (dualMap intCoeff (SingularHomology.sumChainComplexMap P Q)) n z) := by
  rw [← cohomologyHom_comp_apply, ← dualMap_comp]
  unfold SingularHomology.sumChainComplexMap
  rw [Limits.biprod.inr_desc]

/-- **Cohomology of a binary sum**: the restrictions to the two summands are jointly bijective. -/
theorem sum_cohomology_bijective (n : ℕ) :
    Function.Bijective (fun z : Coh (TopCat.of (P ⊕ Q)) n =>
      (pullback (TopCat.ofHom (SingularHomology.sumInlMap P Q)) n z,
        pullback (TopCat.ofHom (SingularHomology.sumInrMap P Q)) n z)) := by
  have hiso : IsIso (dualMap intCoeff (SingularHomology.sumChainComplexMap P Q)) := by
    have : IsIso (SingularHomology.sumChainComplexMap P Q) :=
      (SingularHomology.sumChainComplexIso P Q).isIso_hom
    infer_instance
  have hφ : Function.Bijective (CohomologyLongExact.cohomologyHom
      (dualMap intCoeff (SingularHomology.sumChainComplexMap P Q)) n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have hcomp := (dualBiprod_bijective (SingularChains.singularComplex P)
    (SingularChains.singularComplex Q) n).comp hφ
  have heq : (fun z : (dualComplex intCoeff (SingularChains.singularComplex (P ⊕ Q))).homology n =>
      (CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (SingularHomology.sumInlMap P Q))) n z,
        CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap
        (SingularHomology.sumInrMap P Q))) n z)) =
      (fun x : (dualComplex intCoeff (SingularChains.singularComplex P ⊞
          SingularChains.singularComplex Q)).homology n =>
        (CohomologyLongExact.cohomologyHom (dualMap intCoeff Limits.biprod.inl) n x,
          CohomologyLongExact.cohomologyHom (dualMap intCoeff Limits.biprod.inr) n x)) ∘
        (CohomologyLongExact.cohomologyHom
          (dualMap intCoeff (SingularHomology.sumChainComplexMap P Q)) n) :=
    funext fun z => Prod.ext (cohomologyHom_sumInl n z) (cohomologyHom_sumInr n z)
  exact heq ▸ hcomp

end Sum


/-! ### The cylinder and its ends -/

/-- The cylinder `[0,1] × X`. -/
abbrev cylinder (X : Type) := unitInterval × X

/-- The two ends `{0,1} × X` of the cylinder. -/
def endpoints (X : Type) : Set (cylinder X) := {p | p.1 = 0 ∨ p.1 = 1}

/-- The inclusion `x ↦ (0, x)` (for `j = 0`) or `x ↦ (1, x)` (for `j = 1`) of `X` as an end. -/
def endpoint (X : Type) [TopologicalSpace X] (j : Fin 2) : C(X, endpoints X) :=
  ⟨fun x => ⟨(if j = 0 then 0 else 1, x), by
      by_cases hj : j = 0
      · simp [endpoints, hj]
      · simp [endpoints, hj]⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

theorem endpoint_val (X : Type) [TopologicalSpace X] (j : Fin 2) (x : X) :
    (endpoint X j x).val = (if j = 0 then 0 else 1, x) :=
  rfl

theorem endpoints_lt_iff_le {X : Type} (p : endpoints X) :
    ((p.1.1 : ℝ) < 1 / 2) ↔ ((p.1.1 : ℝ) ≤ 1 / 2) := by
  rcases p.2 with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

theorem endpoints_isClopen (X : Type) [TopologicalSpace X] :
    IsClopen {p : endpoints X | (p.1.1 : ℝ) < 1 / 2} := by
  have hc : Continuous fun p : endpoints X => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  refine ⟨?_, isOpen_lt hc continuous_const⟩
  have : {p : endpoints X | (p.1.1 : ℝ) < 1 / 2} = {p : endpoints X | (p.1.1 : ℝ) ≤ 1 / 2} :=
    Set.ext fun p => endpoints_lt_iff_le p
  rw [this]
  exact isClosed_le hc continuous_const

open Classical in
/-- The ends of the cylinder are two copies of `X`. -/
def endpointsHomeomorph (X : Type) [TopologicalSpace X] : X ⊕ X ≃ₜ endpoints X where
  toFun := Sum.elim (endpoint X 0) (endpoint X 1)
  invFun p := if (p.1.1 : ℝ) < 1 / 2 then Sum.inl p.1.2 else Sum.inr p.1.2
  left_inv := by
    rintro (x | x)
    · simp [endpoint]
    · simp [endpoint]
      norm_num
  right_inv := by
    rintro ⟨⟨t, x⟩, ht⟩
    rcases ht with ht | ht
    · have ht' : t = 0 := ht
      subst ht'
      apply Subtype.ext
      simp [endpoint]
    · have ht' : t = 1 := ht
      subst ht'
      apply Subtype.ext
      simp [endpoint]
      norm_num
  continuous_toFun := (endpoint X 0).continuous.sumElim (endpoint X 1).continuous
  continuous_invFun := by
    apply Continuous.if
    · intro a ha
      rw [(endpoints_isClopen X).frontier_eq] at ha
      exact absurd ha (Set.notMem_empty a)
    · exact continuous_inl.comp (continuous_snd.comp continuous_subtype_val)
    · exact continuous_inr.comp (continuous_snd.comp continuous_subtype_val)

theorem endpointsHomeomorph_inl (X : Type) [TopologicalSpace X] (x : X) :
    endpointsHomeomorph X (Sum.inl x) = endpoint X 0 x := rfl

theorem endpointsHomeomorph_inr (X : Type) [TopologicalSpace X] (x : X) :
    endpointsHomeomorph X (Sum.inr x) = endpoint X 1 x := rfl

/-- Pullback along a homeomorphism is bijective on cohomology. -/
theorem pullback_homeomorph_bijective {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
    (e : P ≃ₜ Q) (n : ℕ) :
    Function.Bijective (pullback (TopCat.ofHom (e : C(P, Q))) n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pullback (TopCat.ofHom (e.symm : C(Q, P))) n, ?_, ?_⟩
  · intro a
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
    have : TopCat.ofHom (e.symm : C(Q, P)) ≫ TopCat.ofHom (e : C(P, Q)) = 𝟙 (TopCat.of Q) := by
      ext q; exact e.apply_symm_apply q
    rw [this, SingularIntegralCohomology.pullback_id]
    rfl
  · intro a
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
    have : TopCat.ofHom (e : C(P, Q)) ≫ TopCat.ofHom (e.symm : C(Q, P)) = 𝟙 (TopCat.of P) := by
      ext p; exact e.symm_apply_apply p
    rw [this, SingularIntegralCohomology.pullback_id]
    rfl

theorem endpointsEquiv_bijective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (fun a : Coh (TopCat.of (endpoints X)) n =>
      (pullback (TopCat.ofHom (endpoint X 0)) n a, pullback (TopCat.ofHom (endpoint X 1)) n a)) := by
  have h := (sum_cohomology_bijective (P := X) (Q := X) n).comp
    (pullback_homeomorph_bijective (endpointsHomeomorph X) n)
  have heq : (fun a : Coh (TopCat.of (endpoints X)) n =>
      (pullback (TopCat.ofHom (endpoint X 0)) n a, pullback (TopCat.ofHom (endpoint X 1)) n a)) =
      (fun z : Coh (TopCat.of (X ⊕ X)) n =>
        (pullback (TopCat.ofHom (SingularHomology.sumInlMap X X)) n z,
          pullback (TopCat.ofHom (SingularHomology.sumInrMap X X)) n z)) ∘
        pullback (TopCat.ofHom ((endpointsHomeomorph X : X ⊕ X ≃ₜ endpoints X) :
          C(X ⊕ X, endpoints X))) n := by
    funext a
    simp only [Function.comp_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← SingularIntegralCohomology.pullback_comp, ← SingularIntegralCohomology.pullback_comp]
    rfl
  rw [heq]
  exact h

/-- The cohomology of the ends is two copies of the cohomology of `X`. -/
def endpointsEquiv (X : Type) [TopologicalSpace X] (n : ℕ) :
    Coh (TopCat.of (endpoints X)) n ≃ₗ[ℤ] (Coh (TopCat.of X) n × Coh (TopCat.of X) n) :=
  LinearEquiv.ofBijective
    ((pullback (TopCat.ofHom (endpoint X 0)) n).prod (pullback (TopCat.ofHom (endpoint X 1)) n))
    (endpointsEquiv_bijective X n)

theorem endpointsEquiv_apply (X : Type) [TopologicalSpace X] (n : ℕ)
    (a : Coh (TopCat.of (endpoints X)) n) :
    endpointsEquiv X n a =
      (pullback (TopCat.ofHom (endpoint X 0)) n a, pullback (TopCat.ofHom (endpoint X 1)) n a) :=
  rfl


/-! ### Restriction to the ends is the diagonal -/

section Diagonal

variable {X : Type} [TopologicalSpace X]

/-- The homotopy `(s, x) ↦ (s, x)` between the two end inclusions. -/
def cylinderEndHomotopy (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopy (cylinderEnd 0 : C(X, cylinder X)) (cylinderEnd 1) where
  toFun p := (p.1, p.2)
  continuous_toFun := continuous_fst.prodMk continuous_snd
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem pullback_cylinderEnd_eq (n : ℕ) :
    pullback (TopCat.ofHom (cylinderEnd 0 : C(X, cylinder X))) n =
      pullback (TopCat.ofHom (cylinderEnd 1 : C(X, cylinder X))) n :=
  pullback_homotopy (f := TopCat.ofHom (cylinderEnd 0 : C(X, cylinder X)))
    (g := TopCat.ofHom (cylinderEnd 1 : C(X, cylinder X))) (cylinderEndHomotopy X) n

theorem pullback_snd_bijective (n : ℕ) :
    Function.Bijective (pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n) := by
  have h := (homotopyEquivCohomologyIso intCoeff
    (SingularHomology.CircleTopology.contractibleProdHomotopyEquiv unitInterval X) n).isIso_hom
  exact (ConcreteCategory.isIso_iff_bijective _).mp h

theorem pullback_cylinderEnd_snd (t : unitInterval) (n : ℕ) (a : Coh (TopCat.of X) n) :
    pullback (TopCat.ofHom (cylinderEnd t : C(X, cylinder X))) n
      (pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n a) = a := by
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have : TopCat.ofHom (cylinderEnd t : C(X, cylinder X)) ≫
      TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X)) = 𝟙 (TopCat.of X) := by
    ext x; rfl
  rw [this, SingularIntegralCohomology.pullback_id]
  rfl

theorem pullback_cylinderEnd_bijective (t : unitInterval) (n : ℕ) :
    Function.Bijective (pullback (TopCat.ofHom (cylinderEnd t : C(X, cylinder X))) n) := by
  refine ⟨fun u u' h => ?_, fun a => ⟨_, pullback_cylinderEnd_snd t n a⟩⟩
  obtain ⟨a, rfl⟩ := (pullback_snd_bijective (X := X) n).2 u
  obtain ⟨a', rfl⟩ := (pullback_snd_bijective (X := X) n).2 u'
  rw [pullback_cylinderEnd_snd, pullback_cylinderEnd_snd] at h
  rw [h]

theorem pullback_endpoint_subspace (j : Fin 2) (n : ℕ) (u : SingularCohomology (cylinder X) n) :
    pullback (TopCat.ofHom (endpoint X j)) n (cohomologySubspace (endpoints X) n u) =
      pullback (TopCat.ofHom (cylinderEnd (if j = 0 then 0 else 1) : C(X, cylinder X))) n u := by
  change (pullback (TopCat.ofHom (endpoint X j)) n).comp
    (pullback (TopCat.ofHom (subtypeInclusion (endpoints X))) n) u = _
  rw [← SingularIntegralCohomology.pullback_comp]
  rfl

/-- Restriction to the ends is the diagonal. -/
theorem endpointsEquiv_subspace (n : ℕ) (u : SingularCohomology (cylinder X) n) :
    endpointsEquiv X n (cohomologySubspace (endpoints X) n u) =
      (pullback (TopCat.ofHom (cylinderEnd 0 : C(X, cylinder X))) n u,
        pullback (TopCat.ofHom (cylinderEnd 0 : C(X, cylinder X))) n u) := by
  rw [endpointsEquiv_apply, pullback_endpoint_subspace, pullback_endpoint_subspace,
    pullback_cylinderEnd_eq]

theorem cohomologySubspace_injective (n : ℕ) :
    Function.Injective (cohomologySubspace (endpoints X) n) := by
  intro u u' h
  have h' := congrArg (fun y => (endpointsEquiv X n y).1) h
  simp only [endpointsEquiv_subspace] at h'
  exact (pullback_cylinderEnd_bijective 0 n).1 h'

theorem mem_range_cohomologySubspace_iff (n : ℕ) (y : SingularCohomology (endpoints X) n) :
    y ∈ AddMonoidHom.range (cohomologySubspace (endpoints X) n) ↔
      (endpointsEquiv X n y).1 = (endpointsEquiv X n y).2 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [endpointsEquiv_subspace]
  · intro h
    refine ⟨pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n
      (endpointsEquiv X n y).1, ?_⟩
    apply (endpointsEquiv X n).injective
    rw [endpointsEquiv_subspace, pullback_cylinderEnd_snd]
    exact Prod.ext rfl h

theorem pairCoconnecting_diagonal (n : ℕ) (a : Coh (TopCat.of X) n) :
    pairCoconnecting (endpoints X) n ((endpointsEquiv X n).symm (a, a)) = 0 := by
  have hmem : (endpointsEquiv X n).symm (a, a) ∈
      AddMonoidHom.range (cohomologySubspace (endpoints X) n) := by
    rw [mem_range_cohomologySubspace_iff, LinearEquiv.apply_symm_apply]
  rw [cohomology_exact_at_subspace] at hmem
  exact hmem

end Diagonal

/-! ### The suspension isomorphism of the relative cylinder -/

/-- The connecting homomorphism on classes supported on the end `{1} × X`. -/
def suspensionMap (X : Type) [TopologicalSpace X] (n : ℕ) :
    Coh (TopCat.of X) n →ₗ[ℤ] RelativeCohomology (cylinder X) (endpoints X) (n + 1) :=
  (pairCoconnecting (endpoints X) n).toIntLinearMap ∘ₗ (endpointsEquiv X n).symm.toLinearMap ∘ₗ
    LinearMap.inr ℤ _ _

theorem suspensionMap_apply (X : Type) [TopologicalSpace X] (n : ℕ) (v : Coh (TopCat.of X) n) :
    suspensionMap X n v = pairCoconnecting (endpoints X) n ((endpointsEquiv X n).symm (0, v)) :=
  rfl

theorem pairCoconnecting_endpoints (X : Type) [TopologicalSpace X] (n : ℕ)
    (a b : Coh (TopCat.of X) n) :
    pairCoconnecting (endpoints X) n ((endpointsEquiv X n).symm (a, b)) =
      suspensionMap X n (b - a) := by
  have hab : (a, b) = (a, a) + (0, b - a) := by simp
  rw [hab, map_add, map_add, pairCoconnecting_diagonal, zero_add, suspensionMap_apply]

theorem suspensionMap_bijective (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Bijective (suspensionMap X n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [suspensionMap_apply] at hv
    have hmem : (endpointsEquiv X n).symm (0, v) ∈
        AddMonoidHom.ker (pairCoconnecting (endpoints X) n) := hv
    rw [← cohomology_exact_at_subspace, mem_range_cohomologySubspace_iff,
      LinearEquiv.apply_symm_apply] at hmem
    exact hmem.symm
  · intro w
    have hproj : cohomologyProjection (endpoints X) (n + 1) w = 0 := by
      have hmem : cohomologyProjection (endpoints X) (n + 1) w ∈
          AddMonoidHom.range (cohomologyProjection (endpoints X) (n + 1)) := ⟨w, rfl⟩
      rw [cohomology_exact_at_space] at hmem
      apply cohomologySubspace_injective (n + 1)
      rw [hmem, map_zero]
    have hw : w ∈ AddMonoidHom.range (pairCoconnecting (endpoints X) n) := by
      rw [cohomology_exact_at_relative]
      exact hproj
    obtain ⟨y, rfl⟩ := hw
    refine ⟨(endpointsEquiv X n y).2 - (endpointsEquiv X n y).1, ?_⟩
    rw [← pairCoconnecting_endpoints]
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]


/-- **The suspension isomorphism** `S_X : H^n(X) ≅ H^{n+1}([0,1] × X, {0,1} × X)`,
`S_X(v) = ∂(0, v)`. -/
def suspension (X : Type) [TopologicalSpace X] (n : ℕ) :
    Coh (TopCat.of X) n ≃ₗ[ℤ] RelativeCohomology (cylinder X) (endpoints X) (n+1) :=
  LinearEquiv.ofBijective (suspensionMap X n) (suspensionMap_bijective X n)

theorem suspension_apply (X : Type) [TopologicalSpace X] (n : ℕ) (v : Coh (TopCat.of X) n) :
    suspension X n v = pairCoconnecting (endpoints X) n ((endpointsEquiv X n).symm (0,v)) :=
  rfl

theorem connecting_endpoints (X : Type) [TopologicalSpace X] (n : ℕ)
    (a b : Coh (TopCat.of X) n) :
    pairCoconnecting (endpoints X) n ((endpointsEquiv X n).symm (a,b)) = suspension X n (b-a) :=
  pairCoconnecting_endpoints X n a b

theorem cylinder_zero (X : Type) [TopologicalSpace X] :
    Subsingleton (RelativeCohomology (cylinder X) (endpoints X) 0) := by
  have hzero : ∀ w : RelativeCohomology (cylinder X) (endpoints X) 0, w = 0 := by
    intro w
    apply cohomologyProjection_zero_injective (endpoints X)
    have hmem : cohomologyProjection (endpoints X) 0 w ∈
        AddMonoidHom.range (cohomologyProjection (endpoints X) 0) := ⟨w, rfl⟩
    rw [cohomology_exact_at_space] at hmem
    rw [map_zero]
    apply cohomologySubspace_injective 0
    rw [hmem, map_zero]
  exact ⟨fun w w' => (hzero w).trans (hzero w').symm⟩

/-- The orientation class `ε = ∂(0, 1) ∈ H^1([0,1] × X, {0,1} × X)`. -/
def cylinderUnit (X : Type) [TopologicalSpace X] : RelativeCohomology (cylinder X) (endpoints X) 1 :=
    suspension X 0 GradedMonoid.GOne.one


/-! ### The connecting homomorphism on representatives and the cup product -/

section ConnectingCup

/-- The identity functor as the forgetful functor of abelian groups to abelian groups (used only
to read the connecting homomorphism on elements). -/
@[reducible] def abSelfForget : HasForget₂ AddCommGrpCat.{0} AddCommGrpCat.{0} where
  forget₂ := 𝟭 _
  forget_comp := rfl

attribute [local instance] abSelfForget

theorem abSelfForget_additive : (forget₂ AddCommGrpCat.{0} AddCommGrpCat.{0}).Additive :=
  inferInstanceAs (𝟭 AddCommGrpCat.{0}).Additive

attribute [local instance] abSelfForget_additive

theorem abSelfForget_preservesHomology :
    (forget₂ AddCommGrpCat.{0} AddCommGrpCat.{0}).PreservesHomology :=
  inferInstanceAs (𝟭 AddCommGrpCat.{0}).PreservesHomology

attribute [local instance] abSelfForget_preservesHomology

theorem cocycleClass_eq_homologyπ (L : CochainComplex AddCommGrpCat.{0} ℕ) (q : ℕ)
    (z : Cocycle L q) :
    cocycleClass L q z =
      (L.homologyπ q) (L.cyclesMk (C := AddCommGrpCat.{0}) z.1 (q + 1) (by simp) z.2) := by
  rw [cocycleClass_apply]
  unfold ShortComplex.shortCycleClass
  congr 1
  apply (AddCommGrpCat.mono_iff_injective (L.sc q).iCycles).mp inferInstance
  rw [(L.sc q).abCyclesIso_inv_apply_iCycles]
  exact (HomologicalComplex.i_cyclesMk L (C := AddCommGrpCat.{0}) z.1 (q + 1) (by simp) z.2).symm

/-- The connecting homomorphism of a short exact sequence of cochain complexes on
representatives: lift, differentiate, and pull back. -/
theorem connectingHom_cocycleClass {S : ShortComplex (CochainComplex AddCommGrpCat.{0} ℕ)}
    (hS : S.ShortExact) (n : ℕ) (z₃ : Cocycle S.X₃ n) (x₂ : S.X₂.X n) (hx₂ : S.g.f n x₂ = z₃.1)
    (z₁ : Cocycle S.X₁ (n + 1)) (hx₁ : S.f.f (n + 1) z₁.1 = S.X₂.d n (n + 1) x₂) :
    CohomologyLongExact.connectingHom hS n (cocycleClass _ n z₃) = cocycleClass _ (n + 1) z₁ := by
  rw [cocycleClass_eq_homologyπ, cocycleClass_eq_homologyπ]
  exact hS.δ_apply n (n + 1) (by simp) z₃.1 z₃.2 x₂ hx₂ z₁.1 hx₁ (n + 1 + 1) (by simp)

variable {X : Type} [TopologicalSpace X]

theorem toCochain_injective (k : ℕ) {ψ ψ' : (complex X intCoeff).X k}
    (h : toCochain k ψ = toCochain k ψ') : ψ = ψ' := by
  rw [← ofCochain_toCochain k ψ, h, ofCochain_toCochain]

theorem toCochain_subspaceInclusion (A : Set X) (k : ℕ) (ψ : (complex X intCoeff).X k) :
    toCochain k ((dualMap intCoeff (subspaceInclusion X A)).f k ψ) =
      SingularCapProduct.pullback (subtypeInclusion A) k (toCochain k ψ) :=
  LinearMap.ext fun _ => rfl

/-- The connecting homomorphism of the pair on representatives. -/
theorem pairCoconnecting_cocycleClass (A : Set X) (p : ℕ) (z : Cocycle (complex A intCoeff) p)
    (zt : (complex X intCoeff).X p)
    (hzt : SingularCapProduct.pullback (subtypeInclusion A) p (toCochain p zt) = toCochain p z.1)
    (c : Cocycle (relativeCochains X A) (p + 1))
    (hc : liftedCochain A (p + 1) c.1 = coboundary p (toCochain p zt)) :
    pairCoconnecting A p (cocycleClass _ p z) = cocycleClass _ (p + 1) c := by
  refine connectingHom_cocycleClass (dualPairSequence_shortExact A) p z zt ?_ c ?_
  · apply toCochain_injective
    exact (toCochain_subspaceInclusion A p zt).trans hzt
  · apply toCochain_injective
    change toCochain (p + 1) ((dualMap intCoeff (relativeProjection X A)).f (p + 1) c.1) =
      toCochain (p + 1) ((complex X intCoeff).d p (p + 1) zt)
    rw [toCochain_relativeProjection, toCochain_d, hc]

/-- A cochain whose restriction to `A` vanishes vanishes on the chains supported in `A`. -/
theorem vanishes_of_pullback_eq_zero (A : Set X) (k : ℕ) (φ : Cochain X k)
    (hφ : SingularCapProduct.pullback (subtypeInclusion A) k φ = 0) :
    ∀ c ∈ supportedChainSubmodule A k, φ c = 0 := by
  intro c hc
  have hle : supportedChainSubmodule A k ≤ LinearMap.ker φ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change φ (SingularChains.simplexChain X k σ) = 0
    rw [← subtypeInclusion_comp_restrictSimplex A k σ hσ, ← SingularChains.inducedChain_simplex]
    exact LinearMap.congr_fun hφ _
  exact hle hc

theorem pullback_coboundary {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (k : ℕ)
    (φ : Cochain Y k) :
    SingularCapProduct.pullback f (k + 1) (coboundary k φ) =
      coboundary k (SingularCapProduct.pullback f k φ) := by
  ext c
  simp only [SingularCapProduct.pullback_apply, coboundary_apply]
  congr 1
  exact (SingularChains.inducedChain_boundary f (k + 1) k c).symm

theorem coboundary_coboundary (k : ℕ) (φ : Cochain X k) :
    coboundary (k + 1) (coboundary k φ) = 0 := by
  rw [← toCochain_ofCochain k φ, ← toCochain_d, ← toCochain_d]
  have : (complex X intCoeff).d (k + 1) (k + 1 + 1) ((complex X intCoeff).d k (k + 1) (ofCochain k φ)) = 0 := by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  rw [this, toCochain_zero]

/-- The extension of a cochain on `A` by zero off `A`, through the retraction of chains. -/
def extendCochain (A : Set X) (k : ℕ) (z : (complex A intCoeff).X k) : (complex X intCoeff).X k :=
  ofCochain k ((toCochain k z).comp (subtypeChainRetraction A k))

theorem pullback_extendCochain (A : Set X) (k : ℕ) (z : (complex A intCoeff).X k) :
    SingularCapProduct.pullback (subtypeInclusion A) k (toCochain k (extendCochain A k z)) =
      toCochain k z := by
  rw [extendCochain, toCochain_ofCochain]
  ext c
  change toCochain k z (subtypeChainRetraction A k (SingularChains.inducedChain (subtypeInclusion A) k c)) = _
  rw [← LinearMap.comp_apply (subtypeChainRetraction A k), subtypeChainRetraction_comp]
  rfl

/-- The relative cocycle `δ z̃` of the extension of a cocycle on `A`. -/
def extendCoboundary (A : Set X) (p : ℕ) (z : Cocycle (complex A intCoeff) p) :
    Cocycle (relativeCochains X A) (p + 1) :=
  mkCocycle _ (p + 1)
    (relativeCochainOf A (p + 1) (coboundary p (toCochain p (extendCochain A p z.1)))
      (vanishes_of_pullback_eq_zero A (p + 1) _ (by
        rw [pullback_coboundary, pullback_extendCochain, coboundary_toCochain])))
    (by
      rw [← liftedCochain_eq_zero_iff, liftedCochain_d, liftedCochain_relativeCochainOf,
        coboundary_coboundary])

theorem liftedCochain_extendCoboundary (A : Set X) (p : ℕ) (z : Cocycle (complex A intCoeff) p) :
    liftedCochain A (p + 1) (extendCoboundary A p z).1 =
      coboundary p (toCochain p (extendCochain A p z.1)) :=
  liftedCochain_relativeCochainOf _ _ _ _

theorem pairCoconnecting_cocycleClass_extend (A : Set X) (p : ℕ)
    (z : Cocycle (complex A intCoeff) p) :
    pairCoconnecting A p (cocycleClass _ p z) = cocycleClass _ (p + 1) (extendCoboundary A p z) :=
  pairCoconnecting_cocycleClass A p z _ (pullback_extendCochain A p z.1) _
    (liftedCochain_extendCoboundary A p z)

/-- **The connecting homomorphism is linear over the absolute cohomology**:
`∂(y ∪ w|_A) = ∂y ∪ w`. -/
theorem pairCoconnecting_cupProduct (A : Set X) (p q m : ℕ) (hm : p + q = m)
    (y : SingularCohomology A p) (w : SingularCohomology X q) :
    pairCoconnecting A m (cupProduct A p q m hm y (cohomologySubspace A q w)) =
      relativeCup A (p + 1) q (m + 1) (by omega) (pairCoconnecting A p y) w := by
  subst hm
  obtain ⟨z, rfl⟩ := cocycleClass_surjective _ p y
  obtain ⟨ω, rfl⟩ := cocycleClass_surjective _ q w
  rw [pairCoconnecting_cocycleClass_extend]
  have hres : cohomologySubspace A q (cocycleClass _ q ω) =
      cocycleClass (complex A intCoeff) q (mapCocycle q (dualMap intCoeff (subspaceInclusion X A)) ω) :=
    cohomologyHom_cocycleClass q (dualMap intCoeff (subspaceInclusion X A)) ω
  rw [hres, cupProduct_cocycleClass, relativeCup_class]
  refine pairCoconnecting_cocycleClass A (p + q) _
    (ofCochain (p + q) (cupChain p q (p + q) rfl (toCochain p (extendCochain A p z.1))
      (toCochain q ω.1))) ?_ _ ?_
  · rw [toCochain_ofCochain, pullback_cupChain, pullback_extendCochain, cupCocycle_val,
      toCochain_ofCochain]
    rfl
  · rw [relativeCupCocycle_lift, toCochain_ofCochain, coboundary_cupChain, coboundary_toCochain,
      cupChain_zero_right, smul_zero, add_zero, liftedCochain_extendCoboundary]


/-- Naturality of the cup product under pullback. -/
theorem pullback_cupProduct {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (f : C(P, Q))
    (p q m : ℕ) (h : p + q = m) (a : Coh (TopCat.of Q) p) (b : Coh (TopCat.of Q) q) :
    pullback (TopCat.ofHom f) m (cupProduct Q p q m h a b) =
      cupProduct P p q m h (pullback (TopCat.ofHom f) p a) (pullback (TopCat.ofHom f) q b) := by
  obtain ⟨a, rfl⟩ := cocycleClass_surjective _ p a
  obtain ⟨b, rfl⟩ := cocycleClass_surjective _ q b
  rw [cupProduct_cocycleClass, pullback_cocycleClass, pullback_cocycleClass, pullback_cocycleClass]
  erw [cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  apply toCochain_injective
  rw [mapCocycle_val, cupCocycle_val, cupCocycle_val, toCochain_ofCochain]
  erw [toCochain_pullback_f, toCochain_ofCochain, pullback_cupChain]
  rfl

theorem backFun_zero (q : ℕ) (h : 0 + q = q) : backFun 0 q q h = id :=
  funext fun i => Fin.ext (by rw [val_backFun]; simp)

theorem backFace_zero (q : ℕ) (h : 0 + q = q) : backFace 0 q q h = ContinuousMap.id _ := by
  rw [SingularCapProduct.backFace, backFun_zero, simplexMap_id]

/-- The unit class is a left unit for the cup product. -/
theorem cupProduct_one {P : Type} [TopologicalSpace P] (q : ℕ) (h : 0 + q = q)
    (v : Coh (TopCat.of P) q) :
    cupProduct P 0 q q h (GradedMonoid.GOne.one : Coh (TopCat.of P) 0) v = v := by
  obtain ⟨v, rfl⟩ := cocycleClass_surjective _ q v
  change cupProduct P 0 q q h (unitClass (TopCat.of P)) _ = _
  rw [unitClass_representative]
  erw [cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  apply toCochain_injective
  rw [cupCocycle_val, toCochain_ofCochain]
  apply SingularChains.chainMap_ext
  intro σ
  rw [cupChain_simplexChain, backFace_zero, ContinuousMap.comp_id]
  have h1 : toCochain 0 (mkCocycle _ 0 (unitCochain (TopCat.of P)) (unitCochain_closed _)).1
      (SingularChains.simplexChain P 0 (σ.comp (frontFace 0 q q h))) = 1 :=
    unitCochain_simplex (TopCat.of P) _
  rw [h1, one_mul]

end ConnectingCup

/-- **The suspension is the relative cup product with the orientation class**:
`S_X(v) = ε ∪ pr₂^* v`. -/
theorem suspension_cup (X : Type) [TopologicalSpace X] (n : ℕ) (v : Coh (TopCat.of X) n) :
    suspension X n v = relativeCup (endpoints X) 1 n (n+1) (Nat.add_comm 1 n)
      (cylinderUnit X) (pullback (TopCat.ofHom ContinuousMap.snd) n v) := by
  set y : Coh (TopCat.of (endpoints X)) 0 :=
    (endpointsEquiv X 0).symm (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0)) with hy
  have key := pairCoconnecting_cupProduct (endpoints X) 0 n n (Nat.zero_add n) y
    (pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n v)
  refine Eq.trans ?_ key
  rw [suspension_apply]
  congr 1
  apply (endpointsEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply, endpointsEquiv_apply]
  have hy0 : pullback (TopCat.ofHom (endpoint X 0)) 0 y = 0 := by
    have := congrArg Prod.fst ((endpointsEquiv X 0).apply_symm_apply
      (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0)))
    exact this
  have hy1 : pullback (TopCat.ofHom (endpoint X 1)) 0 y = GradedMonoid.GOne.one := by
    have := congrArg Prod.snd ((endpointsEquiv X 0).apply_symm_apply
      (0, (GradedMonoid.GOne.one : Coh (TopCat.of X) 0)))
    exact this
  have hv : ∀ j : Fin 2, pullback (TopCat.ofHom (endpoint X j)) n (cohomologySubspace (endpoints X) n
      (pullback (TopCat.ofHom (ContinuousMap.snd : C(cylinder X, X))) n v)) = v := by
    intro j
    rw [pullback_endpoint_subspace, pullback_cylinderEnd_snd]
  rw [pullback_cupProduct, pullback_cupProduct, hy0, hy1, hv, hv, map_zero, AddMonoidHom.zero_apply,
    cupProduct_one]


/-! ### Naturality of the suspension -/

/-- The cylinder of a map, `id × h`. -/
def cylinderMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : C(X,Y)) :
    C(cylinder X,cylinder Y) := (ContinuousMap.id unitInterval).prodMap h

theorem cylinderMap_endpoints {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : C(X,Y)) :
    Set.MapsTo (cylinderMap h) (endpoints X) (endpoints Y) :=
  fun _ hp => hp

/-- The connecting homomorphism of pairs is natural in maps of pairs. -/
theorem pairCoconnecting_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (n : ℕ)
    (y : SingularCohomology B n) :
    relativeCohomologyMap f hf (n + 1) (pairCoconnecting B n y) =
      pairCoconnecting A n (pullback (TopCat.ofHom (pairRestrict f hf)) n y) := by
  have nat := CohomologyLongExact.connectingHom_naturality (dualPairSequence_shortExact B)
    (dualShortComplexMap intCoeff (pairSequenceMap f hf)) (dualPairSequence_shortExact A) n
  exact congrArg (fun F => F y) nat

theorem suspension_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : C(X,Y)) (n : ℕ) (v : Coh (TopCat.of Y) n) :
    relativeCohomologyMap (cylinderMap h) (cylinderMap_endpoints h) (n+1) (suspension Y n v) =
      suspension X n (pullback (TopCat.ofHom h) n v) := by
  rw [suspension_apply, pairCoconnecting_natural, suspension_apply]
  congr 1
  apply (endpointsEquiv X n).injective
  rw [LinearEquiv.apply_symm_apply, endpointsEquiv_apply]
  have hcomm : ∀ j : Fin 2, TopCat.ofHom (endpoint X j) ≫
      TopCat.ofHom (pairRestrict (cylinderMap h) (cylinderMap_endpoints h)) =
      TopCat.ofHom h ≫ TopCat.ofHom (endpoint Y j) := by
    intro j
    ext x <;> rfl
  have hj : ∀ j : Fin 2, pullback (TopCat.ofHom (endpoint X j)) n
      (pullback (TopCat.ofHom (pairRestrict (cylinderMap h) (cylinderMap_endpoints h))) n
        ((endpointsEquiv Y n).symm (0, v))) =
      pullback (TopCat.ofHom h) n (pullback (TopCat.ofHom (endpoint Y j)) n
        ((endpointsEquiv Y n).symm (0, v))) := by
    intro j
    rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp, hcomm,
      SingularIntegralCohomology.pullback_comp]
    rfl
  have h0 : pullback (TopCat.ofHom (endpoint Y 0)) n ((endpointsEquiv Y n).symm (0, v)) = 0 :=
    congrArg Prod.fst ((endpointsEquiv Y n).apply_symm_apply (0, v))
  have h1 : pullback (TopCat.ofHom (endpoint Y 1)) n ((endpointsEquiv Y n).symm (0, v)) = v :=
    congrArg Prod.snd ((endpointsEquiv Y n).apply_symm_apply (0, v))
  rw [hj, hj, h0, h1, map_zero]


/-! ### The fibre and the cut of a mapping torus -/

section Cut

open MappingTorus MappingTorus.HomologyCover

variable {X : Type} [TopologicalSpace X]

/-- The fibre `F = [0, X]` of the mapping torus. -/
def fibre {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) : Set (MappingTorus.Torus f) :=
    Set.range (MappingTorus.HomologyCover.fibreInclusion f)

/-- The cut `c(s, x) = [s, x]` of the mapping torus along its fibre. -/
def cut {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) : C(cylinder X,MappingTorus.Torus f) :=
  ⟨fun p => MappingTorus.mk f ((p.1 : ℝ), p.2),
    (MappingTorus.mk_continuous f).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

theorem cut_apply {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (p : cylinder X) :
    cut f p = MappingTorus.mk f (p.1,p.2) :=
  rfl

theorem cut_endpoints {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    Set.MapsTo (cut f) (endpoints X) (fibre f) := by
  rintro ⟨t, x⟩ ht
  rcases ht with ht | ht
  · have ht' : t = 0 := ht
    subst ht'
    exact ⟨x, rfl⟩
  · have ht' : t = 1 := ht
    subst ht'
    refine ⟨f x, ?_⟩
    change MappingTorus.mk f (0, f x) = MappingTorus.mk f (((1 : unitInterval) : ℝ), x)
    have h := MappingTorus.mk_add_one f 0 x
    rw [zero_add] at h
    exact h.symm

/-- A point `[t, x]` with `t ∈ [0, 1]` lies off the fibre over `0` iff `0 < t < 1`. -/
theorem base_mk_ne_zero_iff (f : X ≃ₜ X) (t : unitInterval) (x : X) :
    MappingTorus.base f (MappingTorus.mk f ((t : ℝ), x)) ≠ ((0 : ℝ) : MappingTorus.Circle) ↔
      0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
  rw [MappingTorus.base_mk]
  change ¬ ((((t : ℝ)) : MappingTorus.Circle) = ((0 : ℝ) : MappingTorus.Circle)) ↔ _
  rw [MappingTorus.circle_coe_eq_iff]
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne h0 fun he => h ⟨0, by rw [← he]; simp⟩,
      lt_of_le_of_ne h1 fun he => h ⟨-1, by rw [he]; simp⟩⟩
  · rintro ⟨hpos, hlt⟩ ⟨n, hn⟩
    have hn1 : (n : ℝ) < 0 := by linarith
    have hn2 : (-1 : ℝ) < n := by linarith
    have hn1' : n < 0 := by exact_mod_cast hn1
    have hn2' : -1 < n := by exact_mod_cast hn2
    omega

/-- A point `[t, x]` with `t ∈ [0, 1]` lies off the fibre over `1/2` iff `t ≠ 1/2`. -/
theorem base_mk_ne_half_iff (f : X ≃ₜ X) (t : unitInterval) (x : X) :
    MappingTorus.base f (MappingTorus.mk f ((t : ℝ), x)) ≠ ((-(1 / 2 : ℝ)) : MappingTorus.Circle) ↔
      (t : ℝ) ≠ 1 / 2 := by
  rw [MappingTorus.base_mk, ← AddCircle.coe_neg, Ne, Ne, MappingTorus.circle_coe_eq_iff]
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · intro h he
    exact h ⟨-1, by rw [he]; norm_num⟩
  · rintro h ⟨n, hn⟩
    have hn1 : (n : ℝ) < 0 := by linarith
    have hn2 : (-2 : ℝ) < n := by linarith
    have hn1' : n < 0 := by exact_mod_cast hn1
    have hn2' : -2 < n := by exact_mod_cast hn2
    have hn' : n = -1 := by omega
    subst hn'
    apply h
    push_cast at hn
    linarith

theorem fibre_subset_V (f : X ≃ₜ X) : fibre f ⊆ MappingTorus.HomologyCover.V f := by
  rintro _ ⟨x, rfl⟩
  change MappingTorus.base f (MappingTorus.mk f (0, x)) ≠ _
  rw [MappingTorus.base_mk]
  exact fun h => negativeHalf_coe_ne_zero h.symm

theorem chartV_fibreInclusion (f : X ≃ₜ X) (x : X)
    (hx : MappingTorus.HomologyCover.fibreInclusion f x ∈ MappingTorus.HomologyCover.V f) :
    chartV f ⟨MappingTorus.HomologyCover.fibreInclusion f x, hx⟩ =
      (⟨0, by norm_num, by norm_num⟩, x) :=
  chartV_mk f _ _ rfl

/-- The fibre of the mapping torus is a copy of `X`. -/
def fibreHomeomorph {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) : X ≃ₜ fibre f where
  toFun x := ⟨MappingTorus.HomologyCover.fibreInclusion f x, x, rfl⟩
  invFun q := (chartV f ⟨q.1, fibre_subset_V f q.2⟩).2
  left_inv x := by
    simp only [chartV_fibreInclusion]
  right_inv := by
    rintro ⟨_, x, rfl⟩
    apply Subtype.ext
    simp only [chartV_fibreInclusion]
  continuous_toFun := (MappingTorus.HomologyCover.fibreInclusion f).continuous.subtype_mk _
  continuous_invFun := continuous_snd.comp ((chartV f).continuous.comp
    (continuous_subtype_val.subtype_mk _))

theorem fibreHomeomorph_val {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (x : X) :
    (fibreHomeomorph f x).val = MappingTorus.HomologyCover.fibreInclusion f x :=
  rfl


/-! #### The collar of the ends retracts onto the ends -/

/-- The complement `{t ≠ 1/2}` of the middle slice of the cylinder: two collars of the ends. -/
def collar (X : Type) : Set (cylinder X) := {p | (p.1 : ℝ) ≠ 1 / 2}

omit [TopologicalSpace X] in
theorem endpoints_subset_collar : endpoints X ⊆ collar X := by
  rintro ⟨t, x⟩ ht
  rcases ht with ht | ht
  · have ht' : t = 0 := ht
    subst ht'
    change ((0 : unitInterval) : ℝ) ≠ 1 / 2
    norm_num
  · have ht' : t = 1 := ht
    subst ht'
    change ((1 : unitInterval) : ℝ) ≠ 1 / 2
    norm_num

theorem collar_isClopen (X : Type) [TopologicalSpace X] :
    IsClopen {p : collar X | (p.1.1 : ℝ) < 1 / 2} := by
  have hc : Continuous fun p : collar X => (p.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  refine ⟨?_, isOpen_lt hc continuous_const⟩
  have : {p : collar X | (p.1.1 : ℝ) < 1 / 2} = {p : collar X | (p.1.1 : ℝ) ≤ 1 / 2} :=
    Set.ext fun p => ⟨fun (h : (p.1.1 : ℝ) < 1 / 2) => (le_of_lt h : (p.1.1 : ℝ) ≤ 1 / 2),
      fun (h : (p.1.1 : ℝ) ≤ 1 / 2) => (lt_of_le_of_ne h p.2 : (p.1.1 : ℝ) < 1 / 2)⟩
  rw [this]
  exact isClosed_le hc continuous_const

open Classical in
/-- The end `0` or `1` nearer to a point of the collar. -/
def collarSide (p : collar X) : unitInterval := if (p.1.1 : ℝ) < 1 / 2 then 0 else 1

theorem continuous_collarSide : Continuous (collarSide (X := X)) := by
  apply Continuous.if
  · intro a ha
    rw [(collar_isClopen X).frontier_eq] at ha
    exact absurd ha (Set.notMem_empty a)
  · exact continuous_const
  · exact continuous_const

/-- The retraction of the collar onto the ends. -/
def collarRetraction (X : Type) [TopologicalSpace X] : C(collar X, endpoints X) :=
  ⟨fun p => ⟨(collarSide p, p.1.2), by
      unfold collarSide
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl⟩,
    (continuous_collarSide.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

/-- The inclusion of the ends into the collar. -/
abbrev endpointsToCollar (X : Type) [TopologicalSpace X] : C(endpoints X, collar X) :=
  pairRestrict (ContinuousMap.id (cylinder X)) endpoints_subset_collar

theorem collarRetraction_comp :
    (collarRetraction X).comp (endpointsToCollar X) = ContinuousMap.id _ := by
  ext ⟨⟨t, x⟩, ht⟩
  · rcases ht with ht | ht
    · have ht' : t = 0 := ht
      subst ht'
      simp [collarRetraction, collarSide, endpointsToCollar]
      show ((0 : unitInterval) : ℝ) < 2⁻¹
      norm_num
    · have ht' : t = 1 := ht
      subst ht'
      simp [collarRetraction, collarSide, endpointsToCollar]
      show (2⁻¹ : ℝ) ≤ ((1 : unitInterval) : ℝ)
      norm_num
  · rfl

omit [TopologicalSpace X] in
theorem collarHomotopy_mem (s : unitInterval) (p : collar X) :
    (1 - (s : ℝ)) * (collarSide p : ℝ) + s * (p.1.1 : ℝ) ∈ unitInterval ∧
      (1 - (s : ℝ)) * (collarSide p : ℝ) + s * (p.1.1 : ℝ) ≠ 1 / 2 := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := p.1.1.2.1
  have ht1 := p.1.1.2.2
  have hne : (p.1.1 : ℝ) ≠ 1 / 2 := p.2
  unfold collarSide
  split_ifs with h
  · simp only [Set.Icc.coe_zero, mul_zero, zero_add]
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    intro he
    nlinarith
  · simp only [Set.Icc.coe_one, mul_one]
    have h' : 1 / 2 < (p.1.1 : ℝ) := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    intro he
    nlinarith

/-- The straight-line deformation of the collar onto the ends. -/
def collarHomotopy (X : Type) [TopologicalSpace X] :
    ((endpointsToCollar X).comp (collarRetraction X)).Homotopy (ContinuousMap.id (collar X)) where
  toFun q := ⟨(⟨(1 - (q.1 : ℝ)) * (collarSide q.2 : ℝ) + q.1 * (q.2.1.1 : ℝ),
      (collarHomotopy_mem q.1 q.2).1⟩, q.2.1.2), (collarHomotopy_mem q.1 q.2).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))) _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_collarSide.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
  map_zero_left p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp [collarRetraction, endpointsToCollar]
      rfl
    · rfl
  map_one_left p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp
    · rfl

/-- The ends are a deformation retract of the collar. -/
def endpointsCollarEquiv (X : Type) [TopologicalSpace X] : endpoints X ≃ₕ collar X where
  toFun := endpointsToCollar X
  invFun := collarRetraction X
  left_inv := by
    rw [collarRetraction_comp]
  right_inv := ⟨collarHomotopy X⟩


/-! #### Excision of the fibre -/

/-- The interior `{0 < t < 1}` of the cylinder. -/
def cylinderInterior (X : Type) : Set (cylinder X) := {p | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}

theorem isOpen_collar : IsOpen (collar X) :=
  isOpen_ne_fun (continuous_subtype_val.comp continuous_fst) continuous_const

theorem isOpen_cylinderInterior : IsOpen (cylinderInterior X) :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)

omit [TopologicalSpace X] in
theorem collar_union_cylinderInterior : collar X ∪ cylinderInterior X = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : (p.1 : ℝ) = 1 / 2
  · right
    change 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1
    rw [h]
    norm_num
  · exact Or.inl h

theorem cut_mapsTo_V (f : X ≃ₜ X) :
    Set.MapsTo (cut f) (collar X) (MappingTorus.HomologyCover.V f) :=
  fun p hp => (base_mk_ne_half_iff f p.1 p.2).2 hp

theorem cut_mapsTo_U (f : X ≃ₜ X) :
    Set.MapsTo (cut f) (cylinderInterior X) (MappingTorus.HomologyCover.U f) :=
  fun p hp => (base_mk_ne_zero_iff f p.1 p.2).2 hp

/-- The interior of the cylinder is a copy of `(0,1) × X`. -/
def cylinderInteriorHomeomorph (X : Type) [TopologicalSpace X] :
    cylinderInterior X ≃ₜ Set.Ioo (0 : ℝ) 1 × X where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(⟨q.1, le_of_lt q.1.2.1, le_of_lt q.1.2.2⟩, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun :=
    ((((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd).subtype_mk _)

/-- The cut restricted to the interior of the cylinder: a homeomorphism onto `M_f ∖ F`. -/
def interiorHomeomorph (f : X ≃ₜ X) : cylinderInterior X ≃ₜ MappingTorus.HomologyCover.U f :=
  (cylinderInteriorHomeomorph X).trans (chartU f).symm

theorem interiorHomeomorph_eq (f : X ≃ₜ X) :
    ((interiorHomeomorph f : cylinderInterior X ≃ₜ MappingTorus.HomologyCover.U f) :
      C(cylinderInterior X, MappingTorus.HomologyCover.U f)) =
      pairRestrict (cut f) (cut_mapsTo_U f) := by
  ext x
  exact chartU_symm_coe f _

/-- A homeomorphism of pairs induces an isomorphism on relative cohomology. -/
theorem relativeCohomologyMap_homeomorph_bijective {P Q : Type} [TopologicalSpace P]
    [TopologicalSpace Q] (e : P ≃ₜ Q) {A : Set P} {B : Set Q} (hA : Set.MapsTo e A B)
    (hB : Set.MapsTo e.symm B A) (n : ℕ) :
    Function.Bijective (relativeCohomologyMap (e : C(P, Q)) hA n) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨relativeCohomologyMap (e.symm : C(Q, P)) hB n, fun x => ?_, fun x => ?_⟩
  · rw [relativeCohomologyMap_comp_apply (e.symm : C(Q, P)) (e : C(P, Q)) hB hA (hA.comp hB),
      relativeCohomologyMap_congr (g := ContinuousMap.id Q) (by ext; simp) _ (mapsTo_contId B),
      relativeCohomologyMap_id]
    rfl
  · rw [relativeCohomologyMap_comp_apply (e : C(P, Q)) (e.symm : C(Q, P)) hA hB (hB.comp hA),
      relativeCohomologyMap_congr (g := ContinuousMap.id P) (by ext; simp) _ (mapsTo_contId A),
      relativeCohomologyMap_id]
    rfl

theorem interior_trace_mapsTo (f : X ≃ₜ X) :
    Set.MapsTo (pairRestrict (cut f) (cut_mapsTo_U f)) (trace (collar X) (cylinderInterior X))
      (trace (MappingTorus.HomologyCover.V f) (MappingTorus.HomologyCover.U f)) :=
  fun _ hp => cut_mapsTo_V f hp

theorem interior_trace_mapsTo_symm (f : X ≃ₜ X) :
    Set.MapsTo (interiorHomeomorph f).symm
      (trace (MappingTorus.HomologyCover.V f) (MappingTorus.HomologyCover.U f))
      (trace (collar X) (cylinderInterior X)) := by
  intro q hq
  have hq' : (cut f ((interiorHomeomorph f).symm q).1) ∈ MappingTorus.HomologyCover.V f := by
    have h := congrArg (fun g : C(cylinderInterior X, MappingTorus.HomologyCover.U f) =>
      (g ((interiorHomeomorph f).symm q) : MappingTorus.Torus f)) (interiorHomeomorph_eq f)
    simp only [ContinuousMap.coe_coe, Homeomorph.apply_symm_apply] at h
    rw [← pairRestrict_apply_coe (cut f) (cut_mapsTo_U f), ← h]
    exact hq
  exact (base_mk_ne_half_iff f _ _).1 hq'

theorem quasiIso_fibre_V (f : X ≃ₜ X) :
    QuasiIso (dualMap intCoeff (SingularChains.singularChainMap
      (pairRestrict (ContinuousMap.id (MappingTorus.Torus f)) (fibre_subset_V f)))) := by
  have : ContractibleSpace (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) :=
    SingularHomology.CircleTopology.intervalContractible _ _ (by norm_num)
  set gV : C(MappingTorus.HomologyCover.V f, X) :=
    ContinuousMap.snd.comp ((chartV f : MappingTorus.HomologyCover.V f ≃ₜ _) :
      C(MappingTorus.HomologyCover.V f, Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) × X))
  have hg : QuasiIso (dualMap intCoeff (SingularChains.singularChainMap gV)) :=
    dualMap_quasiIso_of_eq_homotopyEquiv gV ((chartV f).toHomotopyEquiv.trans
      (SingularHomology.CircleTopology.contractibleProdHomotopyEquiv _ X)) (by ext; rfl)
  have hcomp : QuasiIso (dualMap intCoeff (SingularChains.singularChainMap
      (gV.comp (pairRestrict (ContinuousMap.id (MappingTorus.Torus f)) (fibre_subset_V f))))) :=
    dualMap_quasiIso_of_eq_homotopyEquiv _ (fibreHomeomorph f).symm.toHomotopyEquiv (by ext; rfl)
  rw [singularChainMap_comp, dualMap_comp] at hcomp
  exact (quasiIso_iff_comp_left _ _).mp hcomp

theorem quasiIso_id {P : Type} [TopologicalSpace P] :
    QuasiIso (dualMap intCoeff (SingularChains.singularChainMap (ContinuousMap.id P))) :=
  dualMap_quasiIso_of_eq_homotopyEquiv _ (ContinuousMap.HomotopyEquiv.refl P) rfl

theorem cut_bijective {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Function.Bijective (relativeCohomologyMap (cut f) (cut_endpoints f) n) := by
  -- restriction to the collars
  have hrT := relativeCohomologyMap_bijective (ContinuousMap.id (MappingTorus.Torus f))
    (fibre_subset_V f) quasiIso_id (quasiIso_fibre_V f) n
  have hrD := relativeCohomologyMap_bijective (ContinuousMap.id (cylinder X))
    endpoints_subset_collar quasiIso_id
    (dualMap_quasiIso_of_homotopyEquiv (endpointsCollarEquiv X)) n
  -- excision
  have heT := cohomology_excision_bijective (MappingTorus.HomologyCover.V f)
    (MappingTorus.HomologyCover.U f) (V_open f) (U_open f)
    (by rw [Set.union_comm]; exact cover f) n
  have heD := cohomology_excision_bijective (collar X) (cylinderInterior X) isOpen_collar
    isOpen_cylinderInterior collar_union_cylinderInterior n
  -- the homeomorphism of the interiors
  have hc : Function.Bijective (relativeCohomologyMap (pairRestrict (cut f) (cut_mapsTo_U f))
      (interior_trace_mapsTo f) n) := by
    have hA : Set.MapsTo (interiorHomeomorph f) (trace (collar X) (cylinderInterior X))
        (trace (MappingTorus.HomologyCover.V f) (MappingTorus.HomologyCover.U f)) := by
      intro p hp
      have := interior_trace_mapsTo f hp
      rw [← interiorHomeomorph_eq f] at this
      exact this
    have h := relativeCohomologyMap_homeomorph_bijective (interiorHomeomorph f)
      hA (interior_trace_mapsTo_symm f) n
    rwa [relativeCohomologyMap_congr (interiorHomeomorph_eq f) _ (interior_trace_mapsTo f)] at h
  -- the collar map
  have hb : Function.Bijective (relativeCohomologyMap (cut f) (cut_mapsTo_V f) n) := by
    refine (Function.Bijective.of_comp_iff' heD _).mp ?_
    have hsq : (relativeCohomologyMap (subtypeInclusion (cylinderInterior X))
        (mapsTo_subtypeInclusion_trace (collar X) (cylinderInterior X)) n) ∘
          (relativeCohomologyMap (cut f) (cut_mapsTo_V f) n) =
        (relativeCohomologyMap (pairRestrict (cut f) (cut_mapsTo_U f)) (interior_trace_mapsTo f) n) ∘
          (relativeCohomologyMap (subtypeInclusion (MappingTorus.HomologyCover.U f))
            (mapsTo_subtypeInclusion_trace (MappingTorus.HomologyCover.V f)
              (MappingTorus.HomologyCover.U f)) n) := by
      funext x
      simp only [Function.comp_apply]
      rw [relativeCohomologyMap_comp_apply (subtypeInclusion (cylinderInterior X)) (cut f)
          (mapsTo_subtypeInclusion_trace (collar X) (cylinderInterior X)) (cut_mapsTo_V f)
          ((cut_mapsTo_V f).comp (mapsTo_subtypeInclusion_trace (collar X) (cylinderInterior X))),
        relativeCohomologyMap_comp_apply (pairRestrict (cut f) (cut_mapsTo_U f))
          (subtypeInclusion (MappingTorus.HomologyCover.U f)) (interior_trace_mapsTo f)
          (mapsTo_subtypeInclusion_trace (MappingTorus.HomologyCover.V f)
            (MappingTorus.HomologyCover.U f))
          ((mapsTo_subtypeInclusion_trace (MappingTorus.HomologyCover.V f)
            (MappingTorus.HomologyCover.U f)).comp (interior_trace_mapsTo f))]
      exact DFunLike.congr_fun (relativeCohomologyMap_congr
        (f := (cut f).comp (subtypeInclusion (cylinderInterior X)))
        (g := (subtypeInclusion (MappingTorus.HomologyCover.U f)).comp
          (pairRestrict (cut f) (cut_mapsTo_U f))) (by ext; rfl) _ _ n) x
    rw [hsq]
    exact hc.comp heT
  -- the square with the restrictions
  have hsq : (relativeCohomologyMap (cut f) (cut_endpoints f) n) ∘
      (relativeCohomologyMap (ContinuousMap.id (MappingTorus.Torus f)) (fibre_subset_V f) n) =
      (relativeCohomologyMap (ContinuousMap.id (cylinder X)) endpoints_subset_collar n) ∘
        (relativeCohomologyMap (cut f) (cut_mapsTo_V f) n) := by
    funext x
    simp only [Function.comp_apply]
    rw [relativeCohomologyMap_comp_apply (cut f) (ContinuousMap.id (MappingTorus.Torus f))
        (cut_endpoints f) (fibre_subset_V f) (fun x hx => fibre_subset_V f (cut_endpoints f hx)),
      relativeCohomologyMap_comp_apply (ContinuousMap.id (cylinder X)) (cut f)
        endpoints_subset_collar (cut_mapsTo_V f)
        (fun x hx => cut_mapsTo_V f (endpoints_subset_collar hx))]
    exact DFunLike.congr_fun (relativeCohomologyMap_congr
      (f := (ContinuousMap.id (MappingTorus.Torus f)).comp (cut f))
      (g := (cut f).comp (ContinuousMap.id (cylinder X))) (by ext; rfl) _ _ n) x
  refine (Function.Bijective.of_comp_iff _ hrT).mp ?_
  rw [hsq]
  exact hrD.comp hb

/-- The cut induces an isomorphism `H^n(M_f, F) ≅ H^n([0,1] × X, {0,1} × X)`. -/
def cutEquiv {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    RelativeCohomology (MappingTorus.Torus f) (fibre f) n ≃ₗ[ℤ]
      RelativeCohomology (cylinder X) (endpoints X) n :=
    LinearEquiv.ofBijective (relativeCohomologyMap (cut f) (cut_endpoints f) n).toIntLinearMap (cut_bijective f n)

theorem mappingTorus_relative_zero {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    Subsingleton (RelativeCohomology (MappingTorus.Torus f) (fibre f) 0) := by
  have := cylinder_zero X
  exact (cutEquiv f 0).toEquiv.subsingleton

end Cut

end MappingTorusCohomology
