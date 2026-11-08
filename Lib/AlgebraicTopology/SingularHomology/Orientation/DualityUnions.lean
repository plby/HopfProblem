/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityMayerVietoris
public import Lib.AlgebraicTopology.SingularHomology.Orientation.EuclideanDuality
public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences

/-!
# Poincaré duality by unions

The limit duality map `D_M : H^k_c(M) → H_{n-k}(M)` of an oriented `n`-manifold is bijective
(Hatcher, Theorem 3.35; the accepted textbook P31–P35), and for a closed manifold `M` the cap
product with the fundamental class `H^k(M) → H_{n-k}(M)` is bijective (Theorem 3.30).  The proof:

* duality transports along homeomorphisms whose local orientations correspond, and holds for
  the empty space;
* **finite unions** (`duality_of_union`): the five lemma on the ladder formed by the
  compact-support Mayer–Vietoris sequence of `M = U ∪ V`, the homology Mayer–Vietoris sequence
  and the duality maps, whose squares commute up to the signs fixed in
  `DualityMayerVietoris.lean`;
* **increasing unions** (`duality_of_increasingUnion`): compact supports lie in a stage, so both
  sides are the direct limits of the stages;
* the **base case**: an open subset of a chart domain whose chart image is convex is acyclic and
  path connected, and its chart-convex compact subsets are cofinal homology balls, for which the
  degree computation of the Euclidean case applies;
* open subsets of a chart domain are increasing unions of finite unions of chart-convex open
  subsets (intersections of chart-convex sets of one chart are chart-convex), and a second
  countable manifold is an increasing union of finite unions of chart domains.

## Main results

* `PoincareDuality.duality_of_union`, `PoincareDuality.duality_of_increasingUnion`.
* `PoincareDuality.isCompactSupportDuality`, `PoincareDuality.limitDualityMap_bijective`,
  `PoincareDuality.compactSupport_subsingleton_of_lt`.
* `PoincareDuality.isPoincareDuality`, `isPoincareDuality_of_compactSpace`,
  `PoincareDuality.poincare_structure_constructor`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, Theorems 3.30 and 3.35, Lemma 3.36

## Tags

Poincaré duality, Mayer–Vietoris, five lemma, compact support
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-! ### Corresponding orientations -/

section Compat

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem localPull_comp [T2Space Y] [T2Space Z] (f : C(X, Y)) (g : C(Y, Z)) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (x : X) (n : ℕ) (a : localHomology X x n) :
    localPull (g.comp f) (hg.comp hf) x n a = localPull g hg (f x) n (localPull f hf x n a) :=
  (relativeHomologyMap_comp_apply f g _ _ _ n a).symm

/-- If the local orientations of `X` and `Y` correspond to those of `Z` along `g ∘ f` and `g`, they
correspond along `f`. -/
theorem localPull_cancel {n : ℕ} [T2Space Y] [T2Space Z] (f : C(X, Y)) (g : C(Y, Z))
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (μX : Orientation X n)
    (μY : Orientation Y n) (μZ : Orientation Z n)
    (hX : ∀ x, localPull (g.comp f) (hg.comp hf) x n (μX.cls x) = μZ.cls (g (f x)))
    (hY : ∀ y, localPull g hg y n (μY.cls y) = μZ.cls (g y)) (x : X) :
    localPull f hf x n (μX.cls x) = μY.cls (f x) := by
  apply (localPull g hg (f x) n).injective
  rw [← localPull_comp, hX, hY]

end Compat

/-! ### Transport along homeomorphisms and the empty space -/

section Transport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [T2Space Y]

omit [T2Space X] [T2Space Y] in
theorem singularHomologyMap_bijective_of_homeomorph (e : X ≃ₜ Y) (l : ℕ) :
    Function.Bijective (singularHomologyMap (e : C(X, Y)) l) :=
  (SingularHomology.homeomorphHomologyEquiv e l).bijective

/-- **Duality is invariant under homeomorphisms** with corresponding local orientations. -/
theorem isCompactSupportDuality_iff_of_homeomorph (hn : 2 ≤ n) (e : X ≃ₜ Y)
    (μX : Orientation X n) (μY : Orientation Y n)
    (hμ : ∀ x, localPull (e : C(X, Y)) e.isOpenEmbedding x n (μX.cls x) = μY.cls (e x)) :
    IsCompactSupportDuality hn μX ↔ IsCompactSupportDuality hn μY := by
  have hnat : ∀ k l (h : k + l = n),
      (singularHomologyMap (e : C(X, Y)) l) ∘ (limitDualityMap hn μX k l h) =
        (limitDualityMap hn μY k l h) ∘ (compactSupportMap (e : C(X, Y)) e.isOpenEmbedding k) :=
    fun k l h => funext fun α =>
      (limitDualityMap_compactSupportMap hn _ e.isOpenEmbedding μX μY hμ k l h α).symm
  have hshriek := compactSupportMap_bijective_of_homeomorph e
  have hstar := singularHomologyMap_bijective_of_homeomorph e
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun k l h => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · have hcomp := (hstar l).comp (h₁ k l h)
      rw [hnat k l h] at hcomp
      exact (Function.Bijective.of_comp_iff _ (hshriek k)).mp hcomp
    · have := h₂ q hq
      exact (hshriek q).2.subsingleton
    · have := h₃ q hq
      exact (hstar q).2.subsingleton
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun k l h => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · have hcomp := (h₁ k l h).comp (hshriek k)
      rw [← hnat k l h] at hcomp
      exact (Function.Bijective.of_comp_iff' (hstar l) _).mp hcomp
    · have := h₂ q hq
      exact (hshriek q).1.subsingleton
    · have := h₃ q hq
      exact (hstar q).1.subsingleton

end Transport

section Empty

variable {X : Type} [TopologicalSpace X]

/-- The relative cohomology of `(X, X)` vanishes. -/
theorem relativeCohomology_univ_subsingleton (q : ℕ) :
    Subsingleton (RelativeCohomology X Set.univ q) := by
  have hX : Subsingleton ((relativeCochains X Set.univ).X q) := by
    refine ⟨fun φ ψ => ?_⟩
    have h : cochainAddHom intCoeff (relativeComplex X Set.univ) q φ =
        cochainAddHom intCoeff (relativeComplex X Set.univ) q ψ := by
      ext c
      rw [Subsingleton.elim c 0, map_zero, map_zero]
    exact h
  have hcyc : Subsingleton (Cocycle (relativeCochains X Set.univ) q) := by
    refine ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact (cocycleClass_surjective _ q).subsingleton

theorem chains_subsingleton_of_isEmpty [IsEmpty X] (l : ℕ) : Subsingleton (Chains X l) := by
  have h := simplexChain_span X l
  have hrange : Set.range (simplexChain X l) = ∅ := by
    rw [Set.range_eq_empty_iff]
    refine ⟨fun σ => ?_⟩
    obtain ⟨s⟩ : Nonempty (Simplex l) := inferInstance
    exact isEmptyElim (σ s)
  rw [hrange, Submodule.span_empty] at h
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ (⊥ : Submodule ℤ (Chains X l)) := h ▸ Submodule.mem_top
  have hb : b ∈ (⊥ : Submodule ℤ (Chains X l)) := h ▸ Submodule.mem_top
  rw [Submodule.mem_bot] at ha hb
  rw [ha, hb]

theorem homology_subsingleton_of_isEmpty [IsEmpty X] (l : ℕ) :
    Subsingleton (SingularHomology X l) := by
  have := chains_subsingleton_of_isEmpty (X := X) l
  have hcyc : Subsingleton (ModuleHomology.Cycle (singularComplex X) l) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  exact (ModuleHomology.cycleClass_surjective _ l).subsingleton

theorem compactSupport_subsingleton_of_isEmpty [IsEmpty X] (q : ℕ) :
    Subsingleton (CompactlySupportedCohomology X q) := by
  refine compactSupport_subsingleton_of_cofinal q (fun _ => True) (fun K => ⟨K, le_rfl, trivial⟩)
    (fun K _ => ?_)
  have hK : (K : Set X)ᶜ = Set.univ := by
    rw [compl_eq_univ_sdiff, eq_empty_of_isEmpty (K : Set X), sdiff_empty]
  rw [hK]
  exact relativeCohomology_univ_subsingleton q

/-- **Duality holds for the empty manifold.** -/
theorem isCompactSupportDuality_of_isEmpty {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [T2Space X] [IsEmpty X] (hn : 2 ≤ n) (μ : Orientation X n) : IsCompactSupportDuality hn μ := by
  refine ⟨fun k l h => ?_, fun q _ => compactSupport_subsingleton_of_isEmpty q,
    fun q _ => homology_subsingleton_of_isEmpty q⟩
  have := compactSupport_subsingleton_of_isEmpty (X := X) k
  have := homology_subsingleton_of_isEmpty (X := X) l
  exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Empty

/-! ### Inclusions of open subsets -/

section Inclusions

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

omit [T2Space M] in
theorem inclusion_isOpenEmbedding {W₁ W₂ : TopologicalSpace.Opens M}
    (h : (W₁ : Set M) ⊆ W₂) : IsOpenEmbedding (ContinuousMap.inclusion h) :=
  IsOpenEmbedding.of_comp _ W₂.isOpen.isOpenEmbedding_subtypeVal W₁.isOpen.isOpenEmbedding_subtypeVal

/-- Restricted orientations correspond along inclusions of open subsets. -/
theorem localPull_inclusion_restrictOrientation (μ : Orientation M n)
    {W₁ W₂ : TopologicalSpace.Opens M} (h : (W₁ : Set M) ⊆ W₂) (x : W₁) :
    localPull (ContinuousMap.inclusion h) (inclusion_isOpenEmbedding h) x n
        ((restrictOrientation μ W₁).cls x) =
      (restrictOrientation μ W₂).cls (ContinuousMap.inclusion h x) := by
  apply (localPull (subtypeInclusion (W₂ : Set M)) W₂.isOpen.isOpenEmbedding_subtypeVal _ n).injective
  rw [localPull_restrictOrientation]
  exact (localPull_comp _ _ _ _ x n _).symm.trans (localPull_restrictOrientation μ W₁ x)

omit [T2Space M] in
theorem intersectionLeft_eq (U V : TopologicalSpace.Opens M) :
    intersectionLeft U V = ContinuousMap.inclusion (inter_subset_left : (U : Set M) ∩ V ⊆ U) := rfl

omit [T2Space M] in
theorem intersectionRight_eq (U V : TopologicalSpace.Opens M) :
    intersectionRight U V = ContinuousMap.inclusion (inter_subset_right : (U : Set M) ∩ V ⊆ V) := rfl

theorem limitDualityMap_intersectionLeft (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (k l : ℕ) (h : k + l = n)
    (x : CompactlySupportedCohomology ↥(U ⊓ V) k) :
    limitDualityMap hn (restrictOrientation μ U) k l h
        (compactSupportMap (intersectionLeft U V) (intersectionLeft_isOpenEmbedding U V) k x) =
      singularHomologyMap (ContinuousMap.inclusion (inter_subset_left : (U : Set M) ∩ V ⊆ U)) l
        (limitDualityMap hn (restrictOrientation μ (U ⊓ V)) k l h x) :=
  limitDualityMap_compactSupportMap (X := ↥(U ⊓ V)) (Y := ↥U) hn _ _ _ _
    (localPull_inclusion_restrictOrientation μ (inter_subset_left : (U : Set M) ∩ V ⊆ U)) k l h x

theorem limitDualityMap_intersectionRight (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (k l : ℕ) (h : k + l = n)
    (x : CompactlySupportedCohomology ↥(U ⊓ V) k) :
    limitDualityMap hn (restrictOrientation μ V) k l h
        (compactSupportMap (intersectionRight U V) (intersectionRight_isOpenEmbedding U V) k x) =
      singularHomologyMap (ContinuousMap.inclusion (inter_subset_right : (U : Set M) ∩ V ⊆ V)) l
        (limitDualityMap hn (restrictOrientation μ (U ⊓ V)) k l h x) :=
  limitDualityMap_compactSupportMap (X := ↥(U ⊓ V)) (Y := ↥V) hn _ _ _ _
    (localPull_inclusion_restrictOrientation μ (inter_subset_right : (U : Set M) ∩ V ⊆ V)) k l h x

end Inclusions

/-! ### Finite unions -/

section Union

theorem zsmul_negOnePow_bijective {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Bijective f) (m : ℕ) : Function.Bijective ((-1 : ℤ) ^ m • f) := by
  have hu : ∀ y : B, (-1 : ℤ) ^ m • ((-1 : ℤ) ^ m • y) = y := fun y => by
    rw [← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  constructor
  · intro a b hab
    apply hf.1
    have := congrArg (fun y => (-1 : ℤ) ^ m • y) hab
    simp only [AddMonoidHom.smul_apply, hu] at this
    exact this
  · intro y
    obtain ⟨x, hx⟩ := hf.2 ((-1 : ℤ) ^ m • y)
    exact ⟨x, by rw [AddMonoidHom.smul_apply, hx, hu]⟩

theorem zsmul_negOnePow_injective {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Injective f) (m : ℕ) : Function.Injective ((-1 : ℤ) ^ m • f) := by
  have hu : ∀ y : B, (-1 : ℤ) ^ m • ((-1 : ℤ) ^ m • y) = y := fun y => by
    rw [← mul_zsmul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  intro a b hab
  apply hf
  have := congrArg (fun y => (-1 : ℤ) ^ m • y) hab
  simp only [AddMonoidHom.smul_apply, hu] at this
  exact this

theorem neg_bijective_addMonoidHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (hf : Function.Bijective f) : Function.Bijective (-f) := by
  have : ⇑(-f) = Neg.neg ∘ ⇑f := rfl
  rw [this]
  exact (neg_bijective).comp hf

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

/-- The left square of the duality ladder. -/
theorem leftHomologyMap_limitDualityMap (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (k l : ℕ) (h : k + l = n)
    (x : CompactlySupportedCohomology ↥(U ⊓ V) k) :
    leftHomologyMap (U : Set M) (V : Set M) l (limitDualityMap hn (restrictOrientation μ (U ⊓ V)) k l h x) =
      (limitDualityMap hn (restrictOrientation μ U) k l h
          (compactSupportMap (intersectionLeft U V) (intersectionLeft_isOpenEmbedding U V) k x),
        -limitDualityMap hn (restrictOrientation μ V) k l h
          (compactSupportMap (intersectionRight U V) (intersectionRight_isOpenEmbedding U V) k x)) := by
  rw [leftHomologyMap_apply, limitDualityMap_intersectionLeft, limitDualityMap_intersectionRight]

/-- The middle square of the duality ladder. -/
theorem rightHomologyMap_limitDualityMap (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (k l : ℕ) (h : k + l = n)
    (a : CompactlySupportedCohomology U k) (b : CompactlySupportedCohomology V k) :
    rightHomologyMap (U : Set M) (V : Set M) l (limitDualityMap hn (restrictOrientation μ U) k l h a,
        -limitDualityMap hn (restrictOrientation μ V) k l h b) =
      limitDualityMap hn μ k l h (compactSupportMVRight U V k (a, b)) := by
  rw [rightHomologyMap_apply, compactSupportMVRight, AddMonoidHom.coprod_apply, map_add]
  simp only [AddMonoidHom.neg_apply, map_neg, limitDualityMap_extend]

/-- The duality map in positive homological degree, for `M = U ∪ V`, by the five lemma. -/
theorem union_limitDualityMap_bijective_succ (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ)
    (hU : IsCompactSupportDuality hn (restrictOrientation μ U))
    (hV : IsCompactSupportDuality hn (restrictOrientation μ V))
    (hUV : IsCompactSupportDuality hn (restrictOrientation μ (U ⊓ V))) (k l : ℕ)
    (h : k + (l + 1) = n) : Function.Bijective (limitDualityMap hn μ k (l + 1) h) := by
  have hnext : (k + 1) + l = n := by omega
  refine AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (compactSupportMVLeft U V k) (compactSupportMVRight U V k) (compactSupportConnecting U V hcover k)
    (compactSupportMVLeft U V (k + 1))
    (leftHomologyMap (U : Set M) (V : Set M) (l + 1)).toAddMonoidHom
    (rightHomologyMap (U : Set M) (V : Set M) (l + 1)).toAddMonoidHom
    (connectingHomomorphism (U : Set M) (V : Set M) U.isOpen V.isOpen hcover l).toAddMonoidHom
    (leftHomologyMap (U : Set M) (V : Set M) l).toAddMonoidHom
    (limitDualityMap hn (restrictOrientation μ (U ⊓ V)) k (l + 1) h)
    (AddMonoidHom.prodMap (limitDualityMap hn (restrictOrientation μ U) k (l + 1) h)
      (-limitDualityMap hn (restrictOrientation μ V) k (l + 1) h))
    (limitDualityMap hn μ k (l + 1) h)
    ((-1 : ℤ) ^ (k + 1) • limitDualityMap hn (restrictOrientation μ (U ⊓ V)) (k + 1) l hnext)
    ((-1 : ℤ) ^ (k + 1) • AddMonoidHom.prodMap
      (limitDualityMap hn (restrictOrientation μ U) (k + 1) l hnext)
      (-limitDualityMap hn (restrictOrientation μ V) (k + 1) l hnext))
    ?_ ?_ ?_ ?_ (compactSupport_exact_at_pair U V hcover k)
    (compactSupport_exact_at_ambient U V hcover k) (compactSupport_exact_at_intersection U V hcover k)
    ?_ ?_ ?_ (hUV.1 k (l + 1) h).2 ?_
    (zsmul_negOnePow_bijective _ (hUV.1 (k + 1) l hnext) (k + 1))
    (zsmul_negOnePow_injective _ ?_ (k + 1))
  · refine AddMonoidHom.ext fun x => ?_
    exact leftHomologyMap_limitDualityMap hn μ U V k (l + 1) h x
  · refine AddMonoidHom.ext fun ⟨a, b⟩ => ?_
    exact rightHomologyMap_limitDualityMap hn μ U V k (l + 1) h a b
  · refine AddMonoidHom.ext fun α => ?_
    exact duality_connecting hn μ U V hcover k l h hnext α
  · refine AddMonoidHom.ext fun β => ?_
    change leftHomologyMap (U : Set M) (V : Set M) l
        ((-1 : ℤ) ^ (k + 1) • limitDualityMap hn (restrictOrientation μ (U ⊓ V)) (k + 1) l hnext β) =
      (-1 : ℤ) ^ (k + 1) • AddMonoidHom.prodMap
        (limitDualityMap hn (restrictOrientation μ U) (k + 1) l hnext)
        (-limitDualityMap hn (restrictOrientation μ V) (k + 1) l hnext)
        (compactSupportMVLeft U V (k + 1) β)
    rw [map_zsmul, leftHomologyMap_limitDualityMap]
    rfl
  · exact LinearMap.exact_iff.mpr (exact_at_pair _ _ U.isOpen V.isOpen hcover (l + 1)).symm
  · exact LinearMap.exact_iff.mpr (exact_at_ambient _ _ U.isOpen V.isOpen hcover l).symm
  · exact LinearMap.exact_iff.mpr (exact_at_intersection _ _ U.isOpen V.isOpen hcover l).symm
  · exact (hU.1 k (l + 1) h).prodMap (neg_bijective_addMonoidHom _ (hV.1 k (l + 1) h))
  · exact ((hU.1 (k + 1) l hnext).prodMap
      (neg_bijective_addMonoidHom _ (hV.1 (k + 1) l hnext))).1

/-- The duality map in homological degree zero, for `M = U ∪ V`. -/
theorem union_limitDualityMap_bijective_zero (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ)
    (hU : IsCompactSupportDuality hn (restrictOrientation μ U))
    (hV : IsCompactSupportDuality hn (restrictOrientation μ V))
    (hUV : IsCompactSupportDuality hn (restrictOrientation μ (U ⊓ V))) (k : ℕ)
    (h : k + 0 = n) : Function.Bijective (limitDualityMap hn μ k 0 h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hδ : compactSupportConnecting U V hcover k x = 0 := by
      have := hUV.2.1 (k + 1) (by omega)
      exact Subsingleton.elim _ _
    obtain ⟨⟨a, b⟩, rfl⟩ := (compactSupport_exact_at_ambient U V hcover k x).mp hδ
    rw [← rightHomologyMap_limitDualityMap] at hx
    have hmem : (limitDualityMap hn (restrictOrientation μ U) k 0 h a,
        -limitDualityMap hn (restrictOrientation μ V) k 0 h b) ∈
        LinearMap.range (leftHomologyMap (U : Set M) (V : Set M) 0) := by
      rw [exact_at_pair _ _ U.isOpen V.isOpen hcover 0]
      exact hx
    obtain ⟨w, hw⟩ := hmem
    obtain ⟨γ, rfl⟩ := (hUV.1 k 0 h).2 w
    rw [leftHomologyMap_limitDualityMap, Prod.mk.injEq, neg_inj] at hw
    have ha := (hU.1 k 0 h).1 hw.1
    have hb := (hV.1 k 0 h).1 hw.2
    have hpair : (a, b) = compactSupportMVLeft U V k γ := by
      rw [compactSupportMVLeft, AddMonoidHom.prod_apply, ha, hb]
    rw [hpair]
    exact (compactSupport_exact_at_pair U V hcover k _).mpr ⟨γ, rfl⟩
  · intro y
    obtain ⟨⟨a, b⟩, hab⟩ := rightHomologyMap_zero_surjective _ _ U.isOpen V.isOpen hcover y
    obtain ⟨α, rfl⟩ := (hU.1 k 0 h).2 a
    obtain ⟨β, hβ⟩ := (hV.1 k 0 h).2 (-b)
    refine ⟨compactSupportMVRight U V k (α, β), ?_⟩
    rw [← rightHomologyMap_limitDualityMap, hβ, neg_neg]
    exact hab

/-- **Duality for a union** (Hatcher, Theorem 3.35, step (1); the accepted textbook P31): if
duality holds for `U`, `V` and `U ∩ V` with the restricted orientations, it holds for
`M = U ∪ V`. -/
theorem duality_of_union {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (hcover : (U : Set M) ∪ (V : Set M) = Set.univ)
    (hU : IsCompactSupportDuality hn (restrictOrientation μ U))
    (hV : IsCompactSupportDuality hn (restrictOrientation μ V))
    (hUV : IsCompactSupportDuality hn (restrictOrientation μ (U ⊓ V))) :
    IsCompactSupportDuality hn μ := by
  refine ⟨fun k l h => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · cases l with
    | zero => exact union_limitDualityMap_bijective_zero hn μ U V hcover hU hV hUV k h
    | succ l => exact union_limitDualityMap_bijective_succ hn μ U V hcover hU hV hUV k l h
  · refine ⟨fun x y => ?_⟩
    suffices hz : ∀ z : CompactlySupportedCohomology M q, z = 0 by rw [hz x, hz y]
    intro z
    have hδ : compactSupportConnecting U V hcover q z = 0 := by
      have := hUV.2.1 (q + 1) (by omega)
      exact Subsingleton.elim _ _
    obtain ⟨⟨a, b⟩, rfl⟩ := (compactSupport_exact_at_ambient U V hcover q z).mp hδ
    have ha := hU.2.1 q hq
    have hb := hV.2.1 q hq
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Prod.mk_zero_zero, map_zero]
  · refine ⟨fun x y => ?_⟩
    suffices hz : ∀ z : SingularHomology M q, z = 0 by rw [hz x, hz y]
    intro z
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hδ : connectingHomomorphism (U : Set M) (V : Set M) U.isOpen V.isOpen hcover q' z = 0 := by
      rcases Nat.lt_or_ge n q' with hlt | hge
      · have := hUV.2.2 q' hlt
        exact Subsingleton.elim _ _
      · have hq' : q' = n := by omega
        subst hq'
        set w := connectingHomomorphism (U : Set M) (V : Set M) U.isOpen V.isOpen hcover q' z
        have hw : leftHomologyMap (U : Set M) (V : Set M) q' w = 0 := by
          have := LinearMap.congr_fun
            (connectingHomomorphism_comp_left _ _ U.isOpen V.isOpen hcover q') z
          exact this
        obtain ⟨γ, hγ⟩ := (hUV.1 0 q' (by omega)).2 w
        rw [← hγ, leftHomologyMap_limitDualityMap, Prod.mk_eq_zero, neg_eq_zero] at hw
        have h₁ := (hU.1 0 q' (by omega)).1 (hw.1.trans (map_zero _).symm)
        have h₂ := (hV.1 0 q' (by omega)).1 (hw.2.trans (map_zero _).symm)
        have hγ0 : γ = 0 := compactSupportMVLeft_zero_injective U V (by
          rw [map_zero, compactSupportMVLeft, AddMonoidHom.prod_apply, h₁, h₂]
          rfl)
        rw [← hγ, hγ0, map_zero]
    have hmem : z ∈ LinearMap.range (rightHomologyMap (U : Set M) (V : Set M) (q' + 1)) := by
      rw [exact_at_ambient _ _ U.isOpen V.isOpen hcover q']
      exact hδ
    obtain ⟨⟨a, b⟩, rfl⟩ := hmem
    have ha := hU.2.2 (q' + 1) hq
    have hb := hV.2.2 (q' + 1) hq
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Prod.mk_zero_zero, map_zero]

end Union

/-! ### Increasing unions -/

section Increasing

variable {M : Type} [TopologicalSpace M]

theorem exists_index_of_isCompact (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) {K : Set M} (hK : IsCompact K) :
    ∃ i, K ⊆ U i :=
  hK.elim_directed_cover (fun i => (U i : Set M)) (fun i => (U i).isOpen)
    (by rw [hcover]; exact subset_univ _)
    (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)

theorem cycle_boundary_inducedChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (l : ℕ) (c : Chains X l) :
    ((singularComplex Y).d l (l - 1)).hom (inducedChain f l c) =
      inducedChain f (l - 1) (((singularComplex X).d l (l - 1)).hom c) :=
  congrArg (fun g : Chains X l ⟶ Chains Y (l - 1) => g.hom c) ((singularChainMap f).comm l (l - 1))

/-- Every homology class of an increasing union of open sets comes from a stage. -/
theorem exists_homology_stage (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) (l : ℕ) (y : SingularHomology M l) :
    ∃ i, ∃ w : SingularHomology (U i : Set M) l,
      singularHomologyMap (subtypeInclusion (U i : Set M)) l w = y := by
  obtain ⟨z, rfl⟩ := ModuleHomology.cycleClass_surjective _ l y
  obtain ⟨i, hi⟩ := exists_index_of_isCompact U hmono hcover (isCompact_chainSupport z.1)
  have hz : z.1 ∈ LinearMap.range (inducedChain (subtypeInclusion (U i : Set M)) l) := by
    rw [subtypeInclusion_chain_range, mem_supportedChainSubmodule_iff]
    exact hi
  obtain ⟨z', hz'⟩ := hz
  have hcyc : ((singularComplex ↥(U i : Set M)).d l (l - 1)).hom z' = 0 := by
    apply subtypeInclusion_chain_injective (U i : Set M) (l - 1)
    rw [← cycle_boundary_inducedChain, hz', map_zero]
    exact ModuleHomology.cycle_condition _ l z
  refine ⟨i, ModuleHomology.cycleClass _ l (ModuleHomology.mkCycle _ l z' hcyc), ?_⟩
  change (HomologicalComplex.homologyMap (singularChainMap (subtypeInclusion (U i : Set M))) l).hom
    _ = _
  rw [ModuleHomology.homologyMap_cycleClass]
  congr 1
  apply Subtype.ext
  rw [ModuleHomology.mapCycles_val]
  exact hz'

/-- A homology class of a stage dying in the union dies in a later stage. -/
theorem exists_homology_stage_eq_zero (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) (l i : ℕ) (w : SingularHomology (U i : Set M) l)
    (hw : singularHomologyMap (subtypeInclusion (U i : Set M)) l w = 0) :
    ∃ j, ∃ hij : i ≤ j, singularHomologyMap (ContinuousMap.inclusion (hmono hij)) l w = 0 := by
  obtain ⟨z, rfl⟩ := ModuleHomology.cycleClass_surjective _ l w
  change (HomologicalComplex.homologyMap (singularChainMap (subtypeInclusion (U i : Set M))) l).hom
    _ = 0 at hw
  rw [ModuleHomology.homologyMap_cycleClass, ModuleHomology.cycleClass_eq_zero_iff] at hw
  obtain ⟨e, he⟩ := hw
  obtain ⟨j₀, hj₀⟩ := exists_index_of_isCompact U hmono hcover (isCompact_chainSupport e)
  refine ⟨max i j₀, le_max_left i j₀, ?_⟩
  have hej : e ∈ LinearMap.range (inducedChain (subtypeInclusion (U (max i j₀) : Set M)) (l + 1)) := by
    rw [subtypeInclusion_chain_range, mem_supportedChainSubmodule_iff]
    exact hj₀.trans (hmono (le_max_right i j₀))
  obtain ⟨e', he'⟩ := hej
  have hcomp : (subtypeInclusion (U (max i j₀) : Set M)).comp
      (ContinuousMap.inclusion (hmono (le_max_left i j₀))) = subtypeInclusion (U i : Set M) := by
    ext; rfl
  change (HomologicalComplex.homologyMap
    (singularChainMap (ContinuousMap.inclusion (hmono (le_max_left i j₀)))) l).hom _ = 0
  rw [ModuleHomology.homologyMap_cycleClass, ModuleHomology.cycleClass_eq_zero_iff]
  refine ⟨e', ?_⟩
  apply subtypeInclusion_chain_injective (U (max i j₀) : Set M) l
  rw [ModuleHomology.mapCycles_val, ← boundary_inducedChain, he', he, ModuleHomology.mapCycles_val]
  change _ = (inducedChain (subtypeInclusion (U (max i j₀) : Set M)) l).comp
    (inducedChain (ContinuousMap.inclusion (hmono (le_max_left i j₀))) l) z.1
  rw [← inducedChain_comp, hcomp]

variable [T2Space M]

theorem extendCompactSupport_inclusion {W₁ W₂ : TopologicalSpace.Opens M} (h : (W₁ : Set M) ⊆ W₂)
    (k : ℕ) (x : CompactlySupportedCohomology W₁ k) :
    extendCompactSupport W₂ k (compactSupportMap (ContinuousMap.inclusion h)
      (inclusion_isOpenEmbedding h) k x) = extendCompactSupport W₁ k x :=
  (compactSupportMap_comp (ContinuousMap.inclusion h) (subtypeInclusion (W₂ : Set M))
    (inclusion_isOpenEmbedding h) W₂.isOpen.isOpenEmbedding_subtypeVal k x).symm.trans
    (DFunLike.congr_fun (compactSupportMap_congr (by ext; rfl) _ _ k) x)

/-- Every compactly supported class of an increasing union comes from a stage. -/
theorem exists_compactSupport_stage (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) (k : ℕ) (x : CompactlySupportedCohomology M k) :
    ∃ i, ∃ α : CompactlySupportedCohomology (U i) k, extendCompactSupport (U i) k α = x := by
  obtain ⟨K, φ, rfl⟩ := exists_ofCompact_eq M k x
  obtain ⟨i, hi⟩ := exists_index_of_isCompact U hmono hcover K.isCompact
  exact ⟨i, ofCompactIn (U i) K hi k φ, extendCompactSupport_ofCompactIn _ _ _ k φ⟩

/-- A compactly supported class of a stage vanishing in the union vanishes in a later stage. -/
theorem exists_compactSupport_stage_eq_zero (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ) (k i : ℕ) (α : CompactlySupportedCohomology (U i) k)
    (hα : extendCompactSupport (U i) k α = 0) :
    ∃ j, ∃ hij : i ≤ j, compactSupportMap (ContinuousMap.inclusion (hmono hij))
      (inclusion_isOpenEmbedding (hmono hij)) k α = 0 := by
  obtain ⟨C, hC, φ, rfl⟩ := exists_ofCompactIn_eq (U i) k α
  rw [extendCompactSupport_ofCompactIn, ofCompact_eq_zero_iff] at hα
  obtain ⟨C', hCC', h0⟩ := hα
  obtain ⟨j₀, hj₀⟩ := exists_index_of_isCompact U hmono hcover C'.isCompact
  refine ⟨max i j₀, le_max_left i j₀, ?_⟩
  have hC'j : (C' : Set M) ⊆ U (max i j₀) := hj₀.trans (hmono (le_max_right i j₀))
  rw [compactSupportMap_ofCompactIn _ _ (fun _ => rfl) C hC (Set.Subset.trans hCC' hC'j),
    ← ofCompactIn_restriction (U (max i j₀)) hCC' _ hC'j]
  rw [compactRestriction_eq] at h0
  rw [h0, map_zero]

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Duality for an increasing union** (Hatcher, Theorem 3.35, step (3); the accepted textbook
P32). -/
theorem duality_of_increasingUnion {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U : ℕ → TopologicalSpace.Opens M) (hmono : Monotone U)
    (hcover : (⋃ i, (U i : Set M)) = Set.univ)
    (hU : ∀ i, IsCompactSupportDuality hn (restrictOrientation μ (U i))) :
    IsCompactSupportDuality hn μ := by
  have hnat : ∀ {i j : ℕ} (hij : i ≤ j) k l (h : k + l = n) (α : CompactlySupportedCohomology (U i) k),
      limitDualityMap hn (restrictOrientation μ (U j)) k l h
        (compactSupportMap (ContinuousMap.inclusion (hmono hij))
          (inclusion_isOpenEmbedding (hmono hij)) k α) =
      singularHomologyMap (ContinuousMap.inclusion (hmono hij)) l
        (limitDualityMap hn (restrictOrientation μ (U i)) k l h α) :=
    fun hij k l h α => limitDualityMap_compactSupportMap (X := ↥(U _)) (Y := ↥(U _)) hn _ _ _ _
      (localPull_inclusion_restrictOrientation μ (hmono hij)) k l h α
  refine ⟨fun k l h => ⟨?_, fun y => ?_⟩, fun q hq => ⟨fun x y => ?_⟩, fun q hq => ⟨fun x y => ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨i, α, rfl⟩ := exists_compactSupport_stage U hmono hcover k x
    rw [limitDualityMap_extend] at hx
    obtain ⟨j, hij, hj⟩ := exists_homology_stage_eq_zero U hmono hcover l i _ hx
    rw [← hnat hij] at hj
    have h0 := (hU j).1 k l h |>.1 (hj.trans (map_zero _).symm)
    rw [← extendCompactSupport_inclusion (hmono hij), h0, map_zero]
  · obtain ⟨i, w, rfl⟩ := exists_homology_stage U hmono hcover l y
    obtain ⟨α, rfl⟩ := ((hU i).1 k l h).2 w
    exact ⟨extendCompactSupport (U i) k α, limitDualityMap_extend hn μ (U i) k l h α⟩
  · suffices hz : ∀ z : CompactlySupportedCohomology M q, z = 0 by rw [hz x, hz y]
    intro z
    obtain ⟨i, α, rfl⟩ := exists_compactSupport_stage U hmono hcover q z
    have := (hU i).2.1 q hq
    rw [Subsingleton.elim α 0, map_zero]
  · suffices hz : ∀ z : SingularHomology M q, z = 0 by rw [hz x, hz y]
    intro z
    obtain ⟨i, w, rfl⟩ := exists_homology_stage U hmono hcover q z
    have := (hU i).2.2 q hq
    rw [Subsingleton.elim w 0, map_zero]

end Increasing

/-! ### Duality for open subsets -/

section OpenSubsets

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

/-- An open `U ⊆ M`, as an open subset of an open `W ⊇ U`. -/
def subOpens (W U : TopologicalSpace.Opens M) : TopologicalSpace.Opens W :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩

/-- The open subset `U` of `W` is homeomorphic to `U`. -/
def subOpensHomeomorph (W U : TopologicalSpace.Opens M) (hUW : U ≤ W) : subOpens W U ≃ₜ U where
  toFun x := ⟨x.val.val, x.prop⟩
  invFun y := ⟨⟨y.val, hUW y.prop⟩, y.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- **Duality restricts along inclusions**: duality for `U` (with the orientation restricted from
`M`) is duality for `U` as an open subset of `W ⊇ U` (with the orientation restricted from `W`). -/
theorem duality_subOpens_of_le (hn : 2 ≤ n) (μ : Orientation M n)
    {U W : TopologicalSpace.Opens M} (hUW : U ≤ W)
    (hU : IsCompactSupportDuality hn (restrictOrientation μ U)) :
    IsCompactSupportDuality hn (restrictOrientation (restrictOrientation μ W) (subOpens W U)) := by
  refine (isCompactSupportDuality_iff_of_homeomorph hn (subOpensHomeomorph W U hUW) _ _ ?_).mpr hU
  intro x
  refine localPull_cancel (subOpensHomeomorph W U hUW : C(subOpens W U, U))
    (subtypeInclusion (U : Set M)) (subOpensHomeomorph W U hUW).isOpenEmbedding
    U.isOpen.isOpenEmbedding_subtypeVal _ _ μ (fun x => ?_) (localPull_restrictOrientation μ U) x
  have h1 := localPull_restrictOrientation (restrictOrientation μ W) (subOpens W U) x
  have h2 := localPull_restrictOrientation μ W x.val
  refine (localPull_comp (subtypeInclusion ((subOpens W U : TopologicalSpace.Opens W) : Set W))
    (subtypeInclusion (W : Set M)) (subOpens W U).isOpen.isOpenEmbedding_subtypeVal
    W.isOpen.isOpenEmbedding_subtypeVal x n _).trans ?_
  rw [h1]
  exact h2

/-- **Duality for the union of two open subsets.** -/
theorem dualityOpens_union (hn : 2 ≤ n) (μ : Orientation M n) (U V : TopologicalSpace.Opens M)
    (hU : IsCompactSupportDuality hn (restrictOrientation μ U))
    (hV : IsCompactSupportDuality hn (restrictOrientation μ V))
    (hUV : IsCompactSupportDuality hn (restrictOrientation μ (U ⊓ V))) :
    IsCompactSupportDuality hn (restrictOrientation μ (U ⊔ V)) := by
  have hcover : ((subOpens (U ⊔ V) U : TopologicalSpace.Opens ↥(U ⊔ V)) : Set ↥(U ⊔ V)) ∪
      (subOpens (U ⊔ V) V : TopologicalSpace.Opens ↥(U ⊔ V)) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    exact x.prop
  have hinf : subOpens (U ⊔ V) U ⊓ subOpens (U ⊔ V) V = subOpens (U ⊔ V) (U ⊓ V) := rfl
  refine duality_of_union hn _ (subOpens (U ⊔ V) U) (subOpens (U ⊔ V) V) hcover
    (duality_subOpens_of_le hn μ le_sup_left hU) (duality_subOpens_of_le hn μ le_sup_right hV) ?_
  rw [hinf]
  exact duality_subOpens_of_le hn μ (inf_le_left.trans le_sup_left) hUV

/-- **Duality for an increasing union of open subsets.** -/
theorem dualityOpens_iSup (hn : 2 ≤ n) (μ : Orientation M n) (U : ℕ → TopologicalSpace.Opens M)
    (hmono : Monotone U) (hU : ∀ i, IsCompactSupportDuality hn (restrictOrientation μ (U i))) :
    IsCompactSupportDuality hn (restrictOrientation μ (⨆ i, U i)) := by
  refine duality_of_increasingUnion hn _ (fun i => subOpens (⨆ i, U i) (U i))
    (fun i j hij => fun x hx => hmono hij hx) ?_
    (fun i => duality_subOpens_of_le hn μ (le_iSup U i) (hU i))
  apply eq_univ_of_forall
  intro x
  have hx := x.prop
  change (x : M) ∈ ((⨆ i, U i : TopologicalSpace.Opens M) : Set M) at hx
  rw [TopologicalSpace.Opens.coe_iSup, mem_iUnion] at hx
  rw [mem_iUnion]
  exact hx

/-- Duality for an empty open subset. -/
theorem dualityOpens_of_eq_empty (hn : 2 ≤ n) (μ : Orientation M n) (W : TopologicalSpace.Opens M)
    (hW : (W : Set M) = ∅) : IsCompactSupportDuality hn (restrictOrientation μ W) := by
  have : IsEmpty W := ⟨fun x => by
    have hx := x.prop
    change (x : M) ∈ (W : Set M) at hx
    rw [hW] at hx
    exact hx⟩
  exact isCompactSupportDuality_of_isEmpty hn _

/-- Duality for the whole manifold is duality for `⊤`. -/
theorem duality_of_top (hn : 2 ≤ n) (μ : Orientation M n)
    (h : IsCompactSupportDuality hn (restrictOrientation μ ⊤)) : IsCompactSupportDuality hn μ :=
  (isCompactSupportDuality_iff_of_homeomorph (X := ↥(⊤ : TopologicalSpace.Opens M)) hn
    (Homeomorph.Set.univ M : (⊤ : TopologicalSpace.Opens M) ≃ₜ M) _ μ
    (fun x => localPull_restrictOrientation μ ⊤ x)).mp h

end OpenSubsets

/-! ### Acyclic manifolds and homology balls -/

section Acyclic

variable {X : Type} [TopologicalSpace X] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [T2Space X]

theorem relativeHomology_ball_subsingleton (hn : 2 ≤ n) {C : Set X}
    (hball : ∀ i, IsHomologyBall X i C) {c : X} (hc : c ∈ C) (k : ℕ) (hk : k ≠ n) :
    Subsingleton (RelativeHomology X Cᶜ k) :=
  haveI := localHomology_subsingleton hn c k hk
  (hball k c hc).1.subsingleton

/-- `H_n(X, X ∖ C) ≅ ℤ` for a homology ball `C ∋ c`. -/
def relativeHomologyBallEquiv (hn : 2 ≤ n) {C : Set X} (hball : ∀ i, IsHomologyBall X i C)
    {c : X} (hc : c ∈ C) : RelativeHomology X Cᶜ n ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective _ (hball n c hc)).trans (Classical.choice (localHomology_equiv_int hn c))

theorem relativeHomology_ball_projective (hn : 2 ≤ n) {C : Set X}
    (hball : ∀ i, IsHomologyBall X i C) {c : X} (hc : c ∈ C) (k : ℕ) :
    Module.Projective ℤ (RelativeHomology X Cᶜ k) := by
  by_cases hk : k = n
  · subst hk
    exact projective_of_equiv_int (relativeHomologyBallEquiv hn hball hc)
  · have := relativeHomology_ball_subsingleton hn hball hc k hk
    exact projective_of_subsingleton

theorem relativeCohomology_ball_subsingleton (hn : 2 ≤ n) {C : Set X}
    (hball : ∀ i, IsHomologyBall X i C) {c : X} (hc : c ∈ C) (k : ℕ) (hk : k ≠ n) :
    Subsingleton (RelativeCohomology X Cᶜ k) := by
  cases k with
  | zero =>
    exact relativeCohomology_zero_subsingleton _ (relativeHomology_ball_subsingleton hn hball hc 0 hk)
  | succ q =>
    have := relativeHomology_ball_projective hn hball hc q
    exact relativeCohomology_succ_subsingleton _ q
      (relativeHomology_ball_subsingleton hn hball hc (q + 1) hk)

/-- **The duality map of a homology ball in an acyclic manifold is bijective** (the degree count
of Hatcher's case `M = ℝⁿ`, for a path-connected manifold with the homology of a point). -/
theorem dualityMap_bijective_of_acyclic [PathConnectedSpace X] (hn : 2 ≤ n) (μ : Orientation X n)
    (hacyc : ∀ l, l ≠ 0 → Subsingleton (SingularHomology X l)) {C : Set X} (hC : IsCompact C)
    (hball : ∀ i, IsHomologyBall X i C) (hne : C.Nonempty) (k l : ℕ) (h : k + l = n) :
    Function.Bijective (dualityMap hn μ hC k l h) := by
  obtain ⟨c, hc⟩ := hne
  cases l with
  | zero =>
    have hk : k = n := by omega
    subst hk
    obtain ⟨q, rfl⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
    have hε := (SingularHomology.connectedHomologyZeroEquiv X).bijective
    have := relativeHomology_ball_projective hn hball hc q
    have huct : Function.Bijective (cohomologyEvaluation intCoeff (relativeComplex X Cᶜ) q) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (cohomologyEvaluation_relative_isIso _ q)
    have hspan : Submodule.span ℤ {compactClass hn μ hC} = ⊤ := by
      rw [← isGenerator_localRestriction_iff (hball (q + 1)) hc, ← pointRestriction_eq_localRestriction,
        pointRestriction_compactClass]
      exact μ.isGenerator c
    have hunit : IsUnit (relativeHomologyBallEquiv hn hball hc (compactClass hn μ hC)) :=
      Ideal.span_singleton_eq_top.mp
        ((span_singleton_eq_top_iff_of_linearEquiv (relativeHomologyBallEquiv hn hball hc) _).mpr hspan)
    have hev := evalAt_bijective (relativeHomologyBallEquiv hn hball hc) _ hunit
    have hcomp : ∀ φ, SingularHomology.connectedHomologyZeroEquiv X
        (dualityMap hn μ hC (q + 1) 0 h φ) =
        (fun f : RelativeHomology X Cᶜ (q + 1) →+ ℤ => f (compactClass hn μ hC))
          (cohomologyEvaluation intCoeff (relativeComplex X Cᶜ) q φ) := by
      intro φ
      obtain ⟨ψ, rfl⟩ := cocycleClass_surjective _ (q + 1) φ
      obtain ⟨z, hz, hzc⟩ := relativeHomologyClass_surjective Cᶜ (q + 1) (compactClass hn μ hC)
      rw [dualityMap_apply, ← hzc, augmentation_relativeCap_top]
      change _ = cohomologyEvaluation intCoeff _ q (positiveCocycleClass _ q (ofCocycle _ (q + 1) ψ))
        (HomologicalComplex.ChainCycleLift.cycleClass _ (q + 1) (relativeCycle _ (q + 1) z hz))
      rw [cohomologyEvaluation_cocycle_cycle, positiveCocycleValue_eq_literal_val]
      rfl
    have hcomp' : (SingularHomology.connectedHomologyZeroEquiv X ∘ dualityMap hn μ hC (q + 1) 0 h) =
        (fun f : RelativeHomology X Cᶜ (q + 1) →+ ℤ => f (compactClass hn μ hC)) ∘
          cohomologyEvaluation intCoeff (relativeComplex X Cᶜ) q :=
      funext hcomp
    have hbij := hev.comp huct
    rw [← hcomp'] at hbij
    exact ⟨fun x y hxy => hbij.1 (by simp only [Function.comp_apply, hxy]),
      fun y => by
        obtain ⟨x, hx⟩ := hbij.2 (SingularHomology.connectedHomologyZeroEquiv _ y)
        exact ⟨x, (SingularHomology.connectedHomologyZeroEquiv _).injective hx⟩⟩
  | succ l =>
    have hdom := relativeCohomology_ball_subsingleton hn hball hc k (by omega)
    have hcod := hacyc (l + 1) (by omega)
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

end Acyclic

/-! ### Chart-convex open sets -/

section ChartConvexOpen

/-- A compact subset of an open convex subset of a finite-dimensional space lies in the convex hull
of a finite subset of it. -/
theorem exists_finset_convexHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hW : IsOpen W) {S : Set E} (hS : IsCompact S)
    (hSW : S ⊆ W) : ∃ F : Finset E, (F : Set E) ⊆ W ∧ S ⊆ convexHull ℝ (F : Set E) := by
  classical
  have hb : ∀ y : S, ∃ b : AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E,
      (y : E) ∈ interior (convexHull ℝ (range b)) ∧ convexHull ℝ (range b) ⊆ W :=
    fun y => exists_mem_interior_convexHull_affineBasis (hW.mem_nhds (hSW y.2))
  choose b hby hbW using hb
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun y : S => interior (convexHull ℝ (range (b y))))
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hby ⟨y, hy⟩⟩)
  refine ⟨t.biUnion fun y => Finset.univ.image (b y), ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, image_univ, mem_iUnion] at hx
    obtain ⟨y, -, hxy⟩ := hx
    exact hbW y (subset_convexHull ℝ _ hxy)
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine convexHull_mono ?_ (interior_subset hxy)
    intro z hz
    simp only [Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, image_univ, mem_iUnion]
    exact ⟨y, hyt, hz⟩

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

/-- An open `U ⊆ M` is **chart-convex** for a chart `e` if it is the inverse image of an open
convex subset of `e.target`. -/
def IsChartConvexOpen (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (U : TopologicalSpace.Opens M) : Prop :=
  ∃ W : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ W ∧ IsOpen W ∧ W ⊆ e.target ∧
    (U : Set M) = e.symm '' W

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] in
theorem IsChartConvexOpen.inf {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {U V : TopologicalSpace.Opens M} (hU : IsChartConvexOpen e U) (hV : IsChartConvexOpen e V) :
    IsChartConvexOpen e (U ⊓ V) := by
  obtain ⟨W₁, hc₁, ho₁, ht₁, h₁⟩ := hU
  obtain ⟨W₂, hc₂, ho₂, ht₂, h₂⟩ := hV
  refine ⟨W₁ ∩ W₂, hc₁.inter hc₂, ho₁.inter ho₂, inter_subset_left.trans ht₁, ?_⟩
  change (U : Set M) ∩ V = _
  rw [h₁, h₂, ← e.symm.injOn.image_inter (by rw [e.symm_source]; exact ht₁)
    (by rw [e.symm_source]; exact ht₂)]

/-- **The base case**: duality for a chart-convex open set (Hatcher, Theorem 3.35, the case of a
convex open subset of `ℝⁿ`). -/
theorem duality_of_isChartConvexOpen (hn : 2 ≤ n) (μ : Orientation M n)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {U : TopologicalSpace.Opens M}
    (hU : IsChartConvexOpen e U) : IsCompactSupportDuality hn (restrictOrientation μ U) := by
  obtain ⟨W, hconv, hopen, hWt, hUW⟩ := hU
  rcases W.eq_empty_or_nonempty with hW0 | ⟨p, hp⟩
  · exact dualityOpens_of_eq_empty hn μ U (by rw [hUW, hW0, image_empty])
  -- the chart identifies `U` with the convex set `W`
  have hmemU : ∀ x : U, ∃ w ∈ W, e.symm w = x := by
    intro x
    have hx := x.prop
    change (x : M) ∈ (U : Set M) at hx
    rw [hUW] at hx
    exact hx
  have hsource : ∀ x : U, (x : M) ∈ e.source := by
    intro x
    obtain ⟨w, hw, hwx⟩ := hmemU x
    rw [← hwx]
    exact e.map_target (hWt hw)
  have hmapW : ∀ x : U, e x ∈ W := by
    intro x
    obtain ⟨w, hw, hwx⟩ := hmemU x
    rw [← hwx, e.right_inv (hWt hw)]
    exact hw
  have hmemW : ∀ w : W, e.symm w ∈ (U : Set M) := fun w => by
    rw [hUW]
    exact ⟨w, w.2, rfl⟩
  let φ : U ≃ₜ W :=
    { toFun := fun x => ⟨e x, hmapW x⟩
      invFun := fun w => ⟨e.symm w, hmemW w⟩
      left_inv := fun x => Subtype.ext (e.left_inv (hsource x))
      right_inv := fun w => Subtype.ext (e.right_inv (hWt w.2))
      continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val hsource).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val
        (fun w => hWt w.2)).subtype_mk _ }
  have hcontr : ContractibleSpace W := hconv.contractibleSpace ⟨p, hp⟩
  have hpath : PathConnectedSpace U := φ.symm.surjective.pathConnectedSpace φ.symm.continuous
  have hacyc : ∀ l, l ≠ 0 → Subsingleton (SingularHomology U l) := fun l hl => by
    have := SingularHomology.contractible_homology_subsingleton W l hl
    exact (SingularHomology.homeomorphHomologyEquiv φ l).injective.subsingleton
  -- cofinal chart-convex homology balls
  let P : Compacts U → Prop := fun C => (∀ i, IsHomologyBall U i C) ∧ (C : Set U).Nonempty
  have hcof : ∀ K : Compacts U, ∃ C, K ≤ C ∧ P C := by
    intro K
    have hKc : IsCompact (e '' (Subtype.val '' (K : Set U)) ∪ {e (e.symm p)}) :=
      ((K.isCompact.image continuous_subtype_val).image_of_continuousOn
        (e.continuousOn.mono (by rintro _ ⟨x, -, rfl⟩; exact hsource x))).union isCompact_singleton
    have hKW : e '' (Subtype.val '' (K : Set U)) ∪ {e (e.symm p)} ⊆ W := by
      rintro _ (⟨_, ⟨x, -, rfl⟩, rfl⟩ | h)
      · exact hmapW x
      · rw [mem_singleton_iff] at h
        rw [h, e.right_inv (hWt hp)]
        exact hp
    obtain ⟨F, hFW, hKF⟩ := exists_finset_convexHull hopen hKc hKW
    set Q := convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n)))
    have hQW : Q ⊆ W := convexHull_min hFW hconv
    have hQc : IsCompact Q := F.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hcc : IsChartConvex e (e.symm '' Q) := ⟨Q, convex_convexHull ℝ _, hQc, hQW.trans hWt, rfl⟩
    have hCU : e.symm '' Q ⊆ (U : Set M) := by
      rw [hUW]
      exact image_mono hQW
    refine ⟨compactsIn U ⟨e.symm '' Q, hcc.isCompact⟩ hCU, ?_, ?_, ?_⟩
    · intro x hx
      change (x : M) ∈ e.symm '' Q
      refine ⟨e x, hKF (Or.inl ⟨x, ⟨x, hx, rfl⟩, rfl⟩), e.left_inv (hsource x)⟩
    · intro i
      exact (isHomologyBall_trace_iff U.isOpen hcc.isCompact.isClosed.isOpen_compl hCU i).mpr
        (hcc.isHomologyBall i)
    · refine ⟨⟨e.symm p, hmemW ⟨p, hp⟩⟩, ?_⟩
      change e.symm p ∈ e.symm '' Q
      exact ⟨p, hKF (Or.inr (by rw [e.right_inv (hWt hp)]; rfl)), rfl⟩
  refine ⟨fun k l h => limitDualityMap_bijective_of_cofinal hn _ k l h P hcof
      (fun C hC => dualityMap_bijective_of_acyclic hn _ hacyc C.isCompact hC.1 hC.2 k l h),
    fun q hq => compactSupport_subsingleton_of_cofinal q P hcof (fun C hC => ?_),
    fun q hq => hacyc q (by omega)⟩
  obtain ⟨c, hc⟩ := hC.2
  exact relativeCohomology_ball_subsingleton hn hC.1 hc q (by omega)

end ChartConvexOpen

/-! ### Chart domains and second countable manifolds -/

section Charts

theorem partialSups_inf_right {α : Type} [Order.Frame α] (f : ℕ → α) (b : α) (k : ℕ) :
    partialSups f k ⊓ b = partialSups (fun i => f i ⊓ b) k := by
  induction k with
  | zero => rw [partialSups_zero, partialSups_zero]
  | succ k ih =>
    rw [← Order.succ_eq_add_one, partialSups_succ, partialSups_succ, inf_sup_right, ih]

variable {M : Type} [TopologicalSpace M] {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M]

/-- Duality for finite unions of chart-convex open sets of one chart. -/
theorem duality_partialSups_chartConvex (hn : 2 ≤ n) (μ : Orientation M n)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    ∀ G : ℕ → TopologicalSpace.Opens M, (∀ i, IsChartConvexOpen e (G i)) →
      IsCompactSupportDuality hn (restrictOrientation μ (partialSups G k)) := by
  induction k with
  | zero =>
    intro G hG
    rw [partialSups_zero]
    exact duality_of_isChartConvexOpen hn μ (hG 0)
  | succ k ih =>
    intro G hG
    rw [← Order.succ_eq_add_one, partialSups_succ]
    refine dualityOpens_union hn μ _ _ (ih G hG) (duality_of_isChartConvexOpen hn μ (hG _)) ?_
    rw [partialSups_inf_right]
    exact ih _ (fun i => (hG i).inf (hG _))

omit [T2Space M] in
theorem eq_iSup_partialSups_of_iUnion {W : TopologicalSpace.Opens M}
    (G : ℕ → TopologicalSpace.Opens M) (hG : (⋃ i, (G i : Set M)) = W) :
    W = ⨆ k, partialSups G k := by
  rw [iSup_partialSups_eq]
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_iSup, hG]

/-- **Duality for open subsets of a chart domain** (the accepted textbook P34). -/
theorem duality_of_subset_source [SecondCountableTopology M] (hn : 2 ≤ n) (μ : Orientation M n)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (W : TopologicalSpace.Opens M)
    (hW : (W : Set M) ⊆ e.source) : IsCompactSupportDuality hn (restrictOrientation μ W) := by
  rcases (W : Set M).eq_empty_or_nonempty with h0 | hne
  · exact dualityOpens_of_eq_empty hn μ W h0
  have himg : IsOpen (e '' (W : Set M)) := e.isOpen_image_of_subset_source W.isOpen hW
  have himgt : e '' (W : Set M) ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hW hx)
  have hball : ∀ x : W, ∃ r > 0, Metric.ball (e x) r ⊆ e '' (W : Set M) :=
    fun x => Metric.isOpen_iff.mp himg (e x) ⟨x, x.2, rfl⟩
  choose r hr hrW using hball
  let B : W → TopologicalSpace.Opens M := fun x =>
    ⟨e.symm '' Metric.ball (e x) (r x), e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (by rw [e.symm_source]; exact (hrW x).trans himgt)⟩
  have hB : ∀ x, IsChartConvexOpen e (B x) := fun x =>
    ⟨_, convex_ball _ _, Metric.isOpen_ball, (hrW x).trans himgt, rfl⟩
  have hBW : ∀ x, ((B x : TopologicalSpace.Opens M) : Set M) ⊆ W := by
    intro x
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hrW x hy
    rw [e.left_inv (hW hz)]
    exact hz
  have hxB : ∀ x : W, (x : M) ∈ ((B x : TopologicalSpace.Opens M) : Set M) :=
    fun x => ⟨e x, Metric.mem_ball_self (hr x), e.left_inv (hW x.2)⟩
  have hunion : (⋃ x, ((B x : TopologicalSpace.Opens M) : Set M)) = W :=
    Subset.antisymm (iUnion_subset hBW) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxB ⟨y, hy⟩⟩)
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : W => ((B x : TopologicalSpace.Opens M) : Set M)) (fun x => (B x).isOpen)
  have hTne : T.Nonempty := by
    by_contra hT
    rw [not_nonempty_iff_eq_empty] at hT
    rw [hT, hunion] at hTU
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hTU
    exact hne.ne_empty hTU.symm
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  have hG : (⋃ i, ((B (f i) : TopologicalSpace.Opens M) : Set M)) = W := by
    rw [← hunion, ← hTU, hf, biUnion_range]
  rw [eq_iSup_partialSups_of_iUnion _ hG]
  exact dualityOpens_iSup hn μ (partialSups fun i => B (f i)) (partialSups _).monotone
    (fun k => duality_partialSups_chartConvex hn μ e k _ (fun i => hB _))

end Charts

/-! ### Poincaré duality -/

/-- **Poincaré duality with compact supports** (Hatcher, Theorem 3.35): for a second countable
oriented `n`-manifold, `n ≥ 2`, the limit duality maps `H^k_c(M) → H_{n-k}(M)` are bijective and
`H^q_c(M)`, `H_q(M)` vanish for `q > n`. -/
theorem isCompactSupportDuality {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    (hn : 2 ≤ n) (μ : Orientation M n) : IsCompactSupportDuality hn μ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact isCompactSupportDuality_of_isEmpty hn μ
  let S : M → TopologicalSpace.Opens M := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin n)) x).source, (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source⟩
  have hSU : (⋃ x, ((S x : TopologicalSpace.Opens M) : Set M)) = Set.univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => ((S x : TopologicalSpace.Opens M) : Set M)) (fun x => (S x).isOpen)
  have hTne : T.Nonempty := by
    by_contra hT
    rw [not_nonempty_iff_eq_empty] at hT
    rw [hT, hSU] at hTU
    simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty] at hTU
    obtain ⟨x⟩ := hM
    exact (hTU.symm ▸ mem_univ x : x ∈ (∅ : Set M))
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  set G : ℕ → TopologicalSpace.Opens M := fun i => S (f i) with hGdef
  have hG : (⋃ i, ((G i : TopologicalSpace.Opens M) : Set M)) = (⊤ : TopologicalSpace.Opens M) := by
    rw [TopologicalSpace.Opens.coe_top, ← hSU, ← hTU, hf, biUnion_range]
  have hstage : ∀ k, IsCompactSupportDuality hn (restrictOrientation μ (partialSups G k)) := by
    intro k
    induction k with
    | zero =>
      rw [partialSups_zero]
      exact duality_of_subset_source hn μ (chartAt _ (f 0)) (G 0) subset_rfl
    | succ k ih =>
      rw [← Order.succ_eq_add_one, partialSups_succ]
      exact dualityOpens_union hn μ _ _ ih
        (duality_of_subset_source hn μ (chartAt _ (f (Order.succ k))) _ subset_rfl)
        (duality_of_subset_source hn μ (chartAt _ (f (Order.succ k))) _ inter_subset_right)
  apply duality_of_top hn μ
  rw [eq_iSup_partialSups_of_iUnion _ hG]
  exact dualityOpens_iSup hn μ (partialSups G) (partialSups G).monotone hstage

/-- The limit duality maps of a second countable oriented manifold are bijective. -/
theorem limitDualityMap_bijective {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    (hn : 2 ≤ n) (μ : Orientation M n) (k l : ℕ) (h : k + l = n) :
    Function.Bijective (limitDualityMap hn μ k l h) :=
  (isCompactSupportDuality hn μ).1 k l h

/-- Compactly supported cohomology vanishes above the dimension. -/
theorem compactSupport_subsingleton_of_lt {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [SecondCountableTopology M]
    (hn : 2 ≤ n) (μ : Orientation M n) (q : ℕ) (hq : n < q) :
    Subsingleton (CompactlySupportedCohomology M q) :=
  (isCompactSupportDuality hn μ).2.1 q hq

set_option linter.defProp false in
/-- The structure `IsPoincareDuality` from bijectivity of the absolute duality maps. -/
def poincare_structure_constructor {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M] (hn : 2 ≤ n)
    (μ : Orientation M n)
    (h : ∀ k l (hkl : k + l = n), Function.Bijective (absoluteDualityMap hn μ k l hkl)) :
    IsPoincareDuality hn μ :=
  ⟨h⟩

/-- For a compact space, the canonical map `H^k(M, M ∖ M) → H^k_c(M)` is bijective. -/
theorem ofCompact_top_bijective {M : Type} [TopologicalSpace M] [CompactSpace M] (k : ℕ) :
    Function.Bijective (ofCompact M k ⊤) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro φ hφ
    rw [ofCompact_eq_zero_iff] at hφ
    obtain ⟨K', hK', h0⟩ := hφ
    have hK'top : K' = ⊤ := top_le_iff.mp hK'
    subst hK'top
    rw [compactRestriction_eq, cohomologyRestriction_refl] at h0
    exact h0
  · intro x
    obtain ⟨K, φ, rfl⟩ := exists_ofCompact_eq M k x
    exact ⟨compactRestriction M k K ⊤ le_top φ, ofCompact_compactRestriction M k K ⊤ le_top φ⟩

/-- Restriction along an equality of subsets is bijective in cohomology. -/
theorem cohomologyRestriction_bijective_of_eq {X : Type} [TopologicalSpace X] {A A' : Set X}
    (h : A = A') (q : ℕ) : Function.Bijective (cohomologyRestriction (le_of_eq h) q) := by
  subst h
  rw [cohomologyRestriction_refl]
  exact Function.bijective_id

/-- **Poincaré duality for closed oriented manifolds** (Hatcher, Theorem 3.30): for a closed
second countable oriented `n`-manifold, `n ≥ 2`, the cap product with the fundamental class
`H^k(M) → H_{n-k}(M)` is bijective.  This inhabits the hypothesis structure `IsPoincareDuality`. -/
theorem isPoincareDuality {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] (hn : 2 ≤ n) (μ : Orientation M n) : IsPoincareDuality hn μ := by
  refine poincare_structure_constructor hn μ fun k l h => ?_
  have hfun : ⇑(absoluteDualityMap hn μ k l h) = ⇑(limitDualityMap hn μ k l h) ∘
      ⇑(ofCompact M k ⊤) ∘
      ⇑(cohomologyRestriction (A := (univ : Set M)ᶜ) (A' := ∅) (compl_univ (α := M)).subset k) ∘
      ⇑(cohomologyEquivOfEmpty M k) :=
    funext fun φ => (limitDualityMap_of_univ hn μ k l h φ).symm
  rw [hfun]
  exact (limitDualityMap_bijective hn μ k l h).comp ((ofCompact_top_bijective k).comp
    ((cohomologyRestriction_bijective_of_eq compl_univ k).comp
      (cohomologyEquivOfEmpty M k).bijective))

/-- **Poincaré duality for closed oriented manifolds**, without a separate countability
hypothesis: a compact manifold modelled on `ℝⁿ` is second countable. -/
theorem isPoincareDuality_of_compactSpace {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M] (hn : 2 ≤ n)
    (μ : Orientation M n) : IsPoincareDuality hn μ :=
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  isPoincareDuality hn μ

end PoincareDuality
