/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.RelativeCohomology

/-!
# The cohomological Wang sequence of a mapping torus

For a self-homeomorphism `f` of `X` with mapping torus `M_f` and fibre `ι : X → M_f`,
`ι(x) = [0, x]`, the long exact sequence of the pair `(M_f, F)`, transported through the cut
isomorphism `H^*(M_f, F) ≅ H^*([0,1] × X, {0,1} × X)` and the suspension
`S_X : H^{r-1}(X) ≅ H^r([0,1] × X, {0,1} × X)`, is the Wang sequence

  `⋯ → H^{r-1}(X) --(f^* - 1)--> H^{r-1}(X) --J--> H^r(M_f) --ι^*--> H^r(X) --(f^* - 1)--> ⋯`,

with `J = forget ∘ (c^*)⁻¹ ∘ S_X`: the endpoint map of the cut is `(x ↦ x, x ↦ f x)`, so
`c^* ∂ v = S_X(f^* v - v)`. It gives the short exact sequences
`0 → coker(f^* - 1) → H^r(M_f) → ker(f^* - 1) → 0`, natural in maps `h` with `h f' = f h`.
No finiteness hypothesis is needed.

## Main definitions and results

* `MappingTorusCohomology.difference`, `restriction`, `connecting`, `cut_connecting`.
* `MappingTorusCohomology.wang_exact`, `wang_shortExact`, `restriction_zero_injective`.
* `MappingTorusCohomology.map`, `connecting_natural`, `restriction_natural`.
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology

namespace MappingTorusCohomology

open SingularMayerVietoris RelativeSingularHomology CochainCocycle
open AlgebraicTopology.SingularCochains

/-- The operator `f^* - 1` on `H^n(X)`. -/
def difference {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Coh (TopCat.of X) n →ₗ[ℤ] Coh (TopCat.of X) n := pullback (TopCat.ofHom (f : C(X,X))) n - LinearMap.id

section Endpoints

variable {X : Type} [TopologicalSpace X] (f : X ≃ₜ X)

theorem fibreHomeomorph_symm_cut_endpoint_zero :
    TopCat.ofHom (endpoint X 0) ≫ TopCat.ofHom (pairRestrict (cut f) (cut_endpoints f)) ≫
      TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X)) = 𝟙 (TopCat.of X) := by
  ext x
  change (fibreHomeomorph f).symm (fibreHomeomorph f x) = x
  exact (fibreHomeomorph f).symm_apply_apply x

theorem fibreHomeomorph_symm_cut_endpoint_one :
    TopCat.ofHom (endpoint X 1) ≫ TopCat.ofHom (pairRestrict (cut f) (cut_endpoints f)) ≫
      TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X)) = TopCat.ofHom (f : C(X, X)) := by
  ext x
  have hx : pairRestrict (cut f) (cut_endpoints f) (endpoint X 1 x) = fibreHomeomorph f (f x) := by
    apply Subtype.ext
    change MappingTorus.mk f (((1 : unitInterval) : ℝ), x) = MappingTorus.mk f (0, f x)
    have h := MappingTorus.mk_add_one f 0 x
    rw [zero_add] at h
    exact h
  change (fibreHomeomorph f).symm (pairRestrict (cut f) (cut_endpoints f) (endpoint X 1 x)) = f x
  rw [hx, Homeomorph.symm_apply_apply]

end Endpoints

theorem cut_connecting {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) (v : Coh (TopCat.of X) n) :
    relativeCohomologyMap (cut f) (cut_endpoints f) (n+1)
      (pairCoconnecting (fibre f) n (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f,X))) n v)) =
      suspension X n (difference f n v) := by
  rw [pairCoconnecting_natural]
  have hpair : endpointsEquiv X n (pullback (TopCat.ofHom (pairRestrict (cut f) (cut_endpoints f))) n
      (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n v)) =
      (v, pullback (TopCat.ofHom (f : C(X, X))) n v) := by
    rw [endpointsEquiv_apply]
    refine Prod.ext ?_ ?_
    · change ((pullback (TopCat.ofHom (endpoint X 0)) n).comp
        ((pullback (TopCat.ofHom (pairRestrict (cut f) (cut_endpoints f))) n).comp
          (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n))) v = v
      rw [← SingularIntegralCohomology.pullback_comp, ← SingularIntegralCohomology.pullback_comp,
        fibreHomeomorph_symm_cut_endpoint_zero, SingularIntegralCohomology.pullback_id]
      rfl
    · change ((pullback (TopCat.ofHom (endpoint X 1)) n).comp
        ((pullback (TopCat.ofHom (pairRestrict (cut f) (cut_endpoints f))) n).comp
          (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n))) v = _
      rw [← SingularIntegralCohomology.pullback_comp, ← SingularIntegralCohomology.pullback_comp,
        fibreHomeomorph_symm_cut_endpoint_one]
  have h := connecting_endpoints X n v (pullback (TopCat.ofHom (f : C(X, X))) n v)
  rw [← hpair, LinearEquiv.symm_apply_apply] at h
  exact h

/-- The classes fixed by `f^*`. -/
abbrev invariants {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) := LinearMap.ker (difference f n)

/-- The coinvariants `H^n(X) / (f^* - 1)`. -/
abbrev coinvariants {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :=
    Coh (TopCat.of X) n ⧸ LinearMap.range (difference f n)

/-- Restriction to the fibre `ι^* : H^n(M_f) → H^n(X)`. -/
def restriction {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Coh (TopCat.of (MappingTorus.Torus f)) n →ₗ[ℤ] Coh (TopCat.of X) n :=
    pullback (TopCat.ofHom (MappingTorus.HomologyCover.fibreInclusion f)) n

/-- The Wang connecting map `J = forget ∘ (c^*)⁻¹ ∘ S_X : H^n(X) → H^{n+1}(M_f)`. -/
def connecting {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Coh (TopCat.of X) n →ₗ[ℤ] Coh (TopCat.of (MappingTorus.Torus f)) (n+1) :=
    (cohomologyProjection (fibre f) (n+1)).toIntLinearMap.comp
      ((cutEquiv f (n+1)).symm.toLinearMap.comp (suspension X n).toLinearMap)

section Exactness

variable {X : Type} [TopologicalSpace X] (f : X ≃ₜ X)

theorem connecting_apply (n : ℕ) (v : Coh (TopCat.of X) n) :
    connecting f n v = cohomologyProjection (fibre f) (n + 1)
      ((cutEquiv f (n + 1)).symm (suspension X n v)) :=
  rfl

theorem cutEquiv_apply (n : ℕ) (w : RelativeCohomology (MappingTorus.Torus f) (fibre f) n) :
    cutEquiv f n w = relativeCohomologyMap (cut f) (cut_endpoints f) n w :=
  rfl

/-- The connecting homomorphism of the fibre pair, read through the cut. -/
theorem pairCoconnecting_fibre (n : ℕ) (v : Coh (TopCat.of X) n) :
    pairCoconnecting (fibre f) n (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n v) =
      (cutEquiv f (n + 1)).symm (suspension X n (difference f n v)) := by
  apply (cutEquiv f (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply, cutEquiv_apply, cut_connecting]

theorem pullback_fibreHomeomorph_symm_bijective (n : ℕ) :
    Function.Bijective (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n) :=
  pullback_homeomorph_bijective (fibreHomeomorph f).symm n

/-- Restriction to the fibre is restriction to the subspace `F` followed by `F ≅ X`. -/
theorem restriction_apply (n : ℕ) (u : Coh (TopCat.of (MappingTorus.Torus f)) n) :
    restriction f n u = pullback (TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f))) n
      (cohomologySubspace (fibre f) n u) := by
  change _ = ((pullback (TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f))) n).comp
    (pullback (TopCat.ofHom (subtypeInclusion (fibre f))) n)) u
  rw [← SingularIntegralCohomology.pullback_comp]
  rfl

theorem pullback_fibreHomeomorph_symm_apply (n : ℕ) (y : Coh (TopCat.of (fibre f)) n) :
    pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n
      (pullback (TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f))) n y) = y := by
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have : TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X)) ≫
      TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f)) = 𝟙 (TopCat.of (fibre f)) := by
    ext q
    exact congrArg Subtype.val ((fibreHomeomorph f).apply_symm_apply q)
  rw [this, SingularIntegralCohomology.pullback_id]
  rfl

theorem pullback_fibreHomeomorph_apply (n : ℕ) (v : Coh (TopCat.of X) n) :
    pullback (TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f))) n
      (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n v) = v := by
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have : TopCat.ofHom ((fibreHomeomorph f : X ≃ₜ fibre f) : C(X, fibre f)) ≫
      TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X)) = 𝟙 (TopCat.of X) := by
    ext x
    exact (fibreHomeomorph f).symm_apply_apply x
  rw [this, SingularIntegralCohomology.pullback_id]
  rfl

theorem mem_ker_connecting_iff (n : ℕ) (v : Coh (TopCat.of X) n) :
    connecting f n v = 0 ↔ v ∈ LinearMap.range (difference f n) := by
  rw [connecting_apply]
  constructor
  · intro h
    have hmem : (cutEquiv f (n + 1)).symm (suspension X n v) ∈
        AddMonoidHom.ker (cohomologyProjection (fibre f) (n + 1)) := h
    rw [← cohomology_exact_at_relative] at hmem
    obtain ⟨y, hy⟩ := hmem
    obtain ⟨u, rfl⟩ := (pullback_fibreHomeomorph_symm_bijective f n).2 y
    rw [pairCoconnecting_fibre] at hy
    exact ⟨u, (suspension X n).injective ((cutEquiv f (n + 1)).symm.injective hy)⟩
  · rintro ⟨u, rfl⟩
    rw [← pairCoconnecting_fibre]
    exact (cohomology_exact_at_relative (fibre f) n).le ⟨_, rfl⟩

theorem mem_range_restriction_iff (n : ℕ) (u : Coh (TopCat.of X) n) :
    u ∈ LinearMap.range (restriction f n) ↔ difference f n u = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [restriction_apply]
    set y := cohomologySubspace (fibre f) n z
    have hy : y ∈ AddMonoidHom.ker (pairCoconnecting (fibre f) n) :=
      (cohomology_exact_at_subspace (fibre f) n).le ⟨z, rfl⟩
    have hy' : pairCoconnecting (fibre f) n y = 0 := hy
    rw [← pullback_fibreHomeomorph_symm_apply f n y, pairCoconnecting_fibre] at hy'
    have := (cutEquiv f (n + 1)).symm.injective (hy'.trans (map_zero _).symm)
    exact (suspension X n).injective (this.trans (map_zero _).symm)
  · intro hu
    have h0 : pairCoconnecting (fibre f) n
        (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n u) = 0 := by
      rw [pairCoconnecting_fibre, hu, map_zero, map_zero]
    have hmem : pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n u ∈
        AddMonoidHom.range (cohomologySubspace (fibre f) n) := by
      rw [cohomology_exact_at_subspace]
      exact h0
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    rw [restriction_apply]
    erw [hz]
    exact pullback_fibreHomeomorph_apply f n u

theorem mem_ker_restriction_iff (n : ℕ) (u : Coh (TopCat.of (MappingTorus.Torus f)) n) :
    restriction f n u = 0 ↔ u ∈ AddMonoidHom.range (cohomologyProjection (fibre f) n) := by
  rw [cohomology_exact_at_space, restriction_apply]
  constructor
  · intro h
    have h' := congrArg (pullback (TopCat.ofHom ((fibreHomeomorph f).symm : C(fibre f, X))) n) h
    rw [pullback_fibreHomeomorph_symm_apply, map_zero] at h'
    exact h'
  · intro h
    have h' : cohomologySubspace (fibre f) n u = 0 := h
    rw [h', map_zero]

end Exactness

theorem wang_exact {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    LinearMap.range (difference f n) = LinearMap.ker (connecting f n) ∧
    LinearMap.range (connecting f n) = LinearMap.ker (restriction f (n+1)) ∧
    LinearMap.range (restriction f n) = invariants f n := by
  refine ⟨?_, ?_, ?_⟩
  · ext v
    rw [LinearMap.mem_ker, mem_ker_connecting_iff]
  · ext u
    rw [LinearMap.mem_ker, mem_ker_restriction_iff]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      refine ⟨(suspension X n).symm (cutEquiv f (n + 1) w), ?_⟩
      rw [connecting_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  · ext u
    rw [mem_range_restriction_iff, LinearMap.mem_ker]

theorem restriction_zero_injective {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    Function.Injective (restriction f 0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨w, rfl⟩ := (mem_ker_restriction_iff f 0 u).1 hu
  have := mappingTorus_relative_zero f
  rw [Subsingleton.elim w 0, map_zero]

/-- The inclusion `coker(f^* - 1) → H^{n+1}(M_f)` induced by `J`. -/
def coinvariantInclusion {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    coinvariants f n →ₗ[ℤ] Coh (TopCat.of (MappingTorus.Torus f)) (n+1) :=
    (LinearMap.range (difference f n)).liftQ (connecting f n) (le_of_eq (wang_exact f n).1)

/-- Restriction to the fibre with values in the invariants. -/
def invariantRestriction {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Coh (TopCat.of (MappingTorus.Torus f)) n →ₗ[ℤ] invariants f n :=
    (restriction f n).codRestrict (invariants f n) (fun x => (wang_exact f n).2.2 ▸ LinearMap.mem_range_self _ x)

/-- **The Wang short exact sequence** `0 → coker(f^* - 1) → H^{n+1}(M_f) → ker(f^* - 1) → 0`. -/
theorem wang_shortExact {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) (n : ℕ) :
    Function.Injective (coinvariantInclusion f n) ∧
    LinearMap.range (coinvariantInclusion f n) = LinearMap.ker (invariantRestriction f (n+1)) ∧
    Function.Surjective (invariantRestriction f (n+1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, coinvariantInclusion, Submodule.ker_liftQ_eq_bot']
    exact (wang_exact f n).1
  · rw [coinvariantInclusion, Submodule.range_liftQ, invariantRestriction, LinearMap.ker_codRestrict]
    exact (wang_exact f n).2.1
  · rintro ⟨u, hu⟩
    have hu' : u ∈ LinearMap.range (restriction f (n + 1)) := by
      rw [(wang_exact f (n + 1)).2.2]
      exact hu
    obtain ⟨z, rfl⟩ := hu'
    exact ⟨z, rfl⟩

/-! ### Naturality -/

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem semiconj_zpow (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : C(X, Y)) (he : ∀ x, h (f x) = g (h x))
    (n : ℤ) (x : X) : h ((f ^ n) x) = (g ^ n) (h x) := by
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih, he]
  | pred k ih =>
    have hinv : ∀ y, h (f⁻¹ y) = g⁻¹ (h y) := by
      intro y
      rw [Homeomorph.inv_apply, Homeomorph.inv_apply]
      apply g.injective
      rw [← he, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Homeomorph.mul_apply,
      Homeomorph.mul_apply, ih, hinv]

end Naturality

/-- The map of mapping tori `[t, x] ↦ [t, h x]` of a map `h` with `h f = g h`. -/
def map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y)
    (h : C(X,Y)) (he : ∀ x, h (f x) = g (h x)) : C(MappingTorus.Torus f, MappingTorus.Torus g) where
  toFun := Quotient.lift (fun p : ℝ × X => MappingTorus.mk g (p.1, h p.2)) (by
    rintro p q ⟨n, rfl⟩
    change MappingTorus.mk g (p.1, h p.2) = MappingTorus.mk g (p.1 + n, h ((f ^ (-n)) p.2))
    rw [semiconj_zpow f g h he]
    exact (MappingTorus.mk_deck g n (p.1, h p.2)).symm)
  continuous_toFun := ((MappingTorus.mk_continuous g).comp
    (continuous_fst.prodMk (h.continuous.comp continuous_snd))).quotient_lift _

theorem map_mk {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ X) (g : Y ≃ₜ Y)
    (h : C(X,Y)) (he : ∀ x, h (f x) = g (h x)) (t : ℝ) (x : X) :
    map f g h he (MappingTorus.mk f (t,x)) = MappingTorus.mk g (t,h x) :=
  rfl

section Naturality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem map_fibre (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : C(X, Y)) (he : ∀ x, h (f x) = g (h x)) :
    Set.MapsTo (map f g h he) (fibre f) (fibre g) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨h x, rfl⟩

theorem map_comp_cut (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : C(X, Y)) (he : ∀ x, h (f x) = g (h x)) :
    (map f g h he).comp (cut f) = (cut g).comp (cylinderMap h) := by
  ext p
  rfl

/-- The projection `H^n(X, A) → H^n(X)` is natural in maps of pairs. -/
theorem cohomologyProjection_natural (φ : C(X, Y)) {A : Set X} {B : Set Y} (hφ : Set.MapsTo φ A B)
    (n : ℕ) (w : RelativeCohomology Y B n) :
    pullback (TopCat.ofHom φ) n (cohomologyProjection B n w) =
      cohomologyProjection A n (relativeCohomologyMap φ hφ n w) := by
  change CohomologyLongExact.cohomologyHom (dualMap intCoeff (SingularChains.singularChainMap φ)) n
      (CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeProjection Y B)) n w) =
    CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeProjection X A)) n
      (CohomologyLongExact.cohomologyHom (dualMap intCoeff (relativeChainMap φ hφ)) n w)
  rw [← cohomologyHom_comp_apply, ← cohomologyHom_comp_apply, ← dualMap_comp, ← dualMap_comp,
    relativeProjection_relativeChainMap]

theorem connecting_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : C(X,Y)) (he : ∀ x, h (f x) = g (h x)) (n : ℕ) :
    (pullback (TopCat.ofHom (map f g h he)) (n+1)).comp (connecting g n) =
      (connecting f n).comp (pullback (TopCat.ofHom h) n) := by
  ext v
  simp only [LinearMap.comp_apply]
  rw [connecting_apply, connecting_apply, cohomologyProjection_natural (map f g h he)
    (map_fibre f g h he)]
  congr 1
  apply (cutEquiv f (n + 1)).injective
  rw [LinearEquiv.apply_symm_apply, cutEquiv_apply,
    relativeCohomologyMap_comp_apply (cut f) (map f g h he) (cut_endpoints f) (map_fibre f g h he)
      ((map_fibre f g h he).comp (cut_endpoints f)),
    relativeCohomologyMap_congr (map_comp_cut f g h he) _
      ((cut_endpoints g).comp (cylinderMap_endpoints h)),
    ← relativeCohomologyMap_comp_apply (cylinderMap h) (cut g) (cylinderMap_endpoints h)
      (cut_endpoints g), ← cutEquiv_apply, LinearEquiv.apply_symm_apply, suspension_natural]

theorem restriction_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X ≃ₜ X) (g : Y ≃ₜ Y) (h : C(X,Y)) (he : ∀ x, h (f x) = g (h x)) (n : ℕ) :
    (restriction f n).comp (pullback (TopCat.ofHom (map f g h he)) n) =
      (pullback (TopCat.ofHom h) n).comp (restriction g n) := by
  unfold restriction
  rw [← SingularIntegralCohomology.pullback_comp, ← SingularIntegralCohomology.pullback_comp]
  rfl

end Naturality

end MappingTorusCohomology
