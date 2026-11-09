/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.CompactSupportMayerVietoris
public import Lib.AlgebraicTopology.SingularCochains.CapProduct.SmallRelative

/-!
# Representatives of the fundamental class in an intersection

Let `M = U ∪ V`, `K ⊆ U`, `L ⊆ V` compact, and let `c = a + b + d` represent the relative
fundamental class `μ_{K ∪ L} ∈ H_n(M, M ∖ (K ∪ L))` with `a`, `b`, `d` supported in `U ∖ L`,
`U ∩ V`, `V ∖ K` (the accepted textbook P30, P30a; Hatcher, proof of Lemma 3.36).  Then:

* `∂b` lies in `C(M ∖ K) + C(M ∖ L)`, and inside `U ∩ V`
  (`intersection_boundary_support`, through `RelativeSingularHomology.supported_sup_inter`);
* the class of `b` in the small relative quotient of `U ∩ V` represents `μ_{K ∩ L}` for the
  restricted orientation (`intersection_fundamental_representative`): at a point of `K ∩ L` the
  chains `a` and `d` do not matter;
* consequently `b ⌢ ψ` represents `D_{K ∩ L} ψ` in `H_*(U ∩ V)`
  (`intersection_cap_representative`).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, Lemma 3.36

## Tags

Poincaré duality, fundamental class, Mayer–Vietoris
-/

open Set Function CategoryTheory Topology

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-- **The boundary of the middle piece**: for `c = a + b + d` with `a`, `b`, `d` supported in
`U ∖ L`, `U ∩ V`, `V ∖ K` and `∂c` avoiding `K ∪ L`, the boundary `∂b` lies in
`C((U ∩ V) ∖ K) + C((U ∩ V) ∖ L)`. -/
theorem intersection_boundary_support {X : Type} [TopologicalSpace X] (U V K L : Set X) (m : ℕ)
    (a b d c : Chains X (m + 1)) (hc : c = a + b + d)
    (ha : a ∈ supportedChainSubmodule (U \ L) (m + 1))
    (hb : b ∈ supportedChainSubmodule (U ∩ V) (m + 1))
    (hd : d ∈ supportedChainSubmodule (V \ K) (m + 1))
    (hboundary : ((singularComplex X).d (m + 1) m).hom c ∈ supportedChainSubmodule (K ∪ L)ᶜ m) :
    ((singularComplex X).d (m + 1) m).hom b ∈
      supportedChainSubmodule (Kᶜ ∩ (U ∩ V)) m ⊔ supportedChainSubmodule (Lᶜ ∩ (U ∩ V)) m := by
  rw [← supported_sup_inter]
  refine ⟨?_, boundary_mem_supported _ m b hb⟩
  have hb' : ((singularComplex X).d (m + 1) m).hom b =
      ((singularComplex X).d (m + 1) m).hom c - ((singularComplex X).d (m + 1) m).hom a -
        ((singularComplex X).d (m + 1) m).hom d := by
    rw [hc, map_add, map_add]
    abel
  rw [hb']
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · exact Submodule.mem_sup_left (supportedChainSubmodule_mono
      (compl_subset_compl.mpr subset_union_left) m hboundary)
  · exact Submodule.mem_sup_right (supportedChainSubmodule_mono
      (fun x hx => hx.2) m (boundary_mem_supported _ m a ha))
  · exact Submodule.mem_sup_left (supportedChainSubmodule_mono
      (fun x hx => hx.2) m (boundary_mem_supported _ m d hd))

set_option linter.unusedVariables false in
/-- **The middle piece represents the fundamental class of `K ∩ L` in `U ∩ V`.** -/
theorem intersection_fundamental_representative {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (K L : TopologicalSpace.Compacts M)
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) (J : TopologicalSpace.Compacts ↥(U ⊓ V))
    (hJ : Subtype.val '' (J : Set ↥(U ⊓ V)) = (K : Set M) ∩ (L : Set M))
    (hcomp : (J : Set ↥(U ⊓ V))ᶜ = (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) ∪
      (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)))
    (hA : IsOpen (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)))
    (hB : IsOpen (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))) (a d c : Chains M n)
    (b : Chains ↥(U ⊓ V) n)
    (hc : c = a + inducedChain (subtypeInclusion (↑(U ⊓ V) : Set M)) n b + d)
    (ha : a ∈ supportedChainSubmodule ((U : Set M) \ (L : Set M)) n)
    (hd : d ∈ supportedChainSubmodule ((V : Set M) \ (K : Set M)) n)
    (hcbd : ((singularComplex M).d n (n - 1)).hom c ∈
      supportedChainSubmodule (↑(K ⊔ L) : Set M)ᶜ (n - 1))
    (hclass : relativeHomologyClass (↑(K ⊔ L) : Set M)ᶜ n c hcbd = compactClass hn μ (K ⊔ L).isCompact)
    (hb : ((singularComplex ↥(U ⊓ V)).d n (n - 1)).hom b ∈
      supportedChainSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1) ⊔
        supportedChainSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1)) :
    restriction hcomp.symm.subset n (unionComparisonEquiv (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
        (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) hA hB n
        (SingularCapProduct.smallRelativeHomologyClass (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
          (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) n b hb)) =
      compactClass hn (restrictOrientation μ (U ⊓ V)) J.isCompact := by
  have hbu : ((singularComplex ↥(U ⊓ V)).d n (n - 1)).hom b ∈ supportedChainSubmodule
      (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M) ∪ trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1) :=
    sup_le_supportedSubmodule_union (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
      (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1) hb
  rw [smallRelativeHomologyClass_comparison _ _ hA hB n b hb hbu, restriction_relativeHomologyClass]
  apply compactClass_unique (M := ↥(U ⊓ V))
  intro y hy
  have hyJ : y ∈ (J : Set ↥(U ⊓ V)) := not_not.mp hy
  have hyKL : (y : M) ∈ (K : Set M) ∩ (L : Set M) := by
    rw [← hJ]
    exact ⟨y, hyJ, rfl⟩
  apply (localPull (subtypeInclusion (↑(U ⊓ V) : Set M))
    (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal y n).injective
  have hcls : localPull (subtypeInclusion (↑(U ⊓ V) : Set M))
      (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal y n ((restrictOrientation μ (U ⊓ V)).cls y) =
      μ.cls y.val :=
    (localPull _ (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal y n).apply_symm_apply _
  rw [hcls]
  have hyKL' : (y : M) ∉ (↑(K ⊔ L) : Set M)ᶜ := by
    rw [Compacts.coe_sup]
    exact fun h => h (Or.inl hyKL.1)
  rw [← pointRestriction_compactClass hn μ (K ⊔ L).isCompact hyKL', ← hclass, pointRestriction,
    restriction_relativeHomologyClass, pointRestriction, restriction_relativeHomologyClass]
  have hmapy : MapsTo (subtypeInclusion (↑(U ⊓ V) : Set M)) ({y}ᶜ : Set ↥(U ⊓ V)) {y.val}ᶜ :=
    mapsTo_compl_singleton_of_injective Subtype.val_injective y
  refine (relativeHomologyMap_relativeHomologyClass _ hmapy n b _).trans ?_
  apply relativeHomologyClass_eq_of_sub_mem
  have hdiff : inducedChain (subtypeInclusion (↑(U ⊓ V) : Set M)) n b - c = -(a + d) := by
    rw [hc]
    abel
  rw [hdiff]
  refine Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_)
  · refine supportedChainSubmodule_mono (show (U : Set M) \ (L : Set M) ⊆ ({y.val}ᶜ : Set M) from
      fun x hx hxy => hx.2 ?_) n ha
    rw [Set.mem_singleton_iff.mp hxy]
    exact hyKL.2
  · refine supportedChainSubmodule_mono (show (V : Set M) \ (K : Set M) ⊆ ({y.val}ᶜ : Set M) from
      fun x hx hxy => hx.2 ?_) n hd
    rw [Set.mem_singleton_iff.mp hxy]
    exact hyKL.1

/-- **The cap with the middle piece represents the duality map of `U ∩ V`**:
`[b] ⌢ ψ = D_{K ∩ L} ψ` in `H_l(U ∩ V)`. -/
theorem intersection_cap_representative {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] (hn : 2 ≤ n) (μ : Orientation M n)
    (U V : TopologicalSpace.Opens M) (K L : TopologicalSpace.Compacts M)
    (hKU : (K : Set M) ⊆ U) (hLV : (L : Set M) ⊆ V) (J : TopologicalSpace.Compacts ↥(U ⊓ V))
    (hJ : Subtype.val '' (J : Set ↥(U ⊓ V)) = (K : Set M) ∩ (L : Set M))
    (hcomp : (J : Set ↥(U ⊓ V))ᶜ = (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) ∪
      (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)))
    (hA : IsOpen (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)))
    (hB : IsOpen (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M))) (a d c : Chains M n)
    (b : Chains ↥(U ⊓ V) n)
    (hc : c = a + inducedChain (subtypeInclusion (↑(U ⊓ V) : Set M)) n b + d)
    (ha : a ∈ supportedChainSubmodule ((U : Set M) \ (L : Set M)) n)
    (hd : d ∈ supportedChainSubmodule ((V : Set M) \ (K : Set M)) n)
    (hcbd : ((singularComplex M).d n (n - 1)).hom c ∈
      supportedChainSubmodule (↑(K ⊔ L) : Set M)ᶜ (n - 1))
    (hclass : relativeHomologyClass (↑(K ⊔ L) : Set M)ᶜ n c hcbd = compactClass hn μ (K ⊔ L).isCompact)
    (hb : ((singularComplex ↥(U ⊓ V)).d n (n - 1)).hom b ∈
      supportedChainSubmodule (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1) ⊔
        supportedChainSubmodule (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) (n - 1))
    (k l : ℕ) (h : k + l = n) (ψ : RelativeCohomology ↥(U ⊓ V) (J : Set ↥(U ⊓ V))ᶜ k) :
    SingularCapProduct.smallRelativeCap (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
        (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) k l n h
        (unionComparisonCohomologyEquiv (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
          (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) hA hB k (cohomologyRestriction hcomp.symm.subset k ψ))
        (SingularCapProduct.smallRelativeHomologyClass (trace (K : Set M)ᶜ (↑(U ⊓ V) : Set M))
          (trace (L : Set M)ᶜ (↑(U ⊓ V) : Set M)) n b hb) =
      dualityMap hn (restrictOrientation μ (U ⊓ V)) J.isCompact k l h ψ := by
  rw [smallRelativeCap_comparison, relativeCap_cohomologyRestriction,
    intersection_fundamental_representative hn μ U V K L hKU hLV J hJ hcomp hA hB a d c b hc ha hd
      hcbd hclass hb]
  rfl

end PoincareDuality
