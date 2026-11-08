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
* `PoincareDuality.isPoincareDuality`, `PoincareDuality.poincare_structure_constructor`.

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

end PoincareDuality
