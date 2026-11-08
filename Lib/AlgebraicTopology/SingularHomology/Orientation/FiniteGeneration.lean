/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions

/-!
# Finite generation of the homology of closed oriented manifolds

For a closed oriented `n`-manifold `M` the groups `H_q(M; ℤ)` and `H^q(M; ℤ)` are finitely
generated (the accepted textbook P36), without any triangulation: fix a cycle `c` representing
the fundamental class.  Every chain `c ⌢ φ` lies in the span `F` of the finitely many back faces
of the simplices of `c`, a finitely generated subgroup of the chains; the cycles in `F` form a
finitely generated group (`ℤ` is Noetherian), and by Poincaré duality every class of `H_q(M)` is
represented by such a cycle.  Duality, the vanishing above the dimension and the universal
coefficient theorem give the cohomological statement.

## Main results

* `PoincareDuality.homology_finite`, `PoincareDuality.cohomology_finite`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, Corollary A.8 and Theorem 3.30

## Tags

Poincaré duality, finitely generated homology
-/

open Set Function CategoryTheory

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle TopologicalSpace
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

section BackFaces

variable {X : Type} [TopologicalSpace X]

/-- The span of the back `l`-faces of the simplices occurring in an `m`-chain, `k + l = m`. -/
def backFaceSpan (k l m : ℕ) (h : k + l = m) (c : Chains X m) : Submodule ℤ (Chains X l) :=
  Submodule.span ℤ ((fun σ : SingularSimplex X m => simplexChain X l (σ.comp (backFace k l m h))) ''
    (↑(chainsEquivFinsupp X m c).support : Set (SingularSimplex X m)))

theorem backFaceSpan_fg (k l m : ℕ) (h : k + l = m) (c : Chains X m) :
    (backFaceSpan k l m h c).FG :=
  Submodule.fg_span (Set.Finite.image _ (chainsEquivFinsupp X m c).support.finite_toSet)

/-- Every cap `c ⌢ φ` lies in the span of the back faces of `c`. -/
theorem capChain_mem_backFaceSpan (k l m : ℕ) (h : k + l = m) (φ : Cochain X k) (c : Chains X m) :
    capChain k l m h φ c ∈ backFaceSpan k l m h c := by
  set S : Set (SingularSimplex X m) :=
    (↑(chainsEquivFinsupp X m c).support : Set (SingularSimplex X m))
  have hc : c ∈ Submodule.span ℤ (simplexChain X m '' S) :=
    (mem_simplex_span_iff X m S c).mpr subset_rfl
  have hle : Submodule.span ℤ (simplexChain X m '' S) ≤
      (backFaceSpan k l m h c).comap (capChain k l m h φ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change capChain k l m h φ (simplexChain X m σ) ∈ backFaceSpan k l m h c
    rw [capChain_simplexChain, capSimplex]
    exact (backFaceSpan k l m h c).toAddSubgroup.zsmul_mem
      (Submodule.subset_span ⟨σ, hσ, rfl⟩) _
  exact hle hc

end BackFaces

theorem module_finite_of_subsingleton (A : Type) [AddCommGroup A] [Module ℤ A] [Subsingleton A] :
    Module.Finite ℤ A :=
  ⟨⟨∅, by
    apply eq_top_iff.mpr
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _⟩⟩

/-- **The homology of a closed oriented manifold is finitely generated.** -/
theorem homology_finite {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] (hn : 2 ≤ n) (μ : Orientation M n) (q : ℕ) :
    Module.Finite ℤ (SingularHomology M q) := by
  by_cases hq : n < q
  · have := homology_subsingleton_of_lt (M := M) hn q hq
    exact module_finite_of_subsingleton _
  have h : (n - q) + q = n := by omega
  obtain ⟨w, hw⟩ := ModuleHomology.cycleClass_surjective _ n (fundamentalClass hn μ)
  set F := backFaceSpan (n - q) q n h w.1
  set S : Submodule ℤ (Chains M q) := F ⊓ ModuleHomology.Cycle (singularComplex M) q
  let _ : Module ℤ S := Submodule.module S
  have hS : Module.Finite ℤ S := Module.Finite.iff_fg.mpr
    ((backFaceSpan_fg (n - q) q n h w.1).of_le (inf_le_left : S ≤ F))
  refine Module.Finite.of_surjective ((ModuleHomology.cycleClass (singularComplex M) q).comp
    (Submodule.inclusion (inf_le_right : S ≤ ModuleHomology.Cycle (singularComplex M) q)))
    fun y => ?_
  obtain ⟨φ, rfl⟩ := ((isPoincareDuality hn μ).bijective (n - q) q h).2 y
  obtain ⟨ψ, hψ⟩ := cocycleClass_surjective _ (n - q) (cohomologyEquivOfEmpty M (n - q) φ)
  rw [absoluteDualityMap_apply, ← hψ, ← hw, relativeHomologyEquivOfEmpty_apply,
    relativeProjectionHomologyMap_cycleClass, relativeCap_apply]
  generalize hz : ModuleHomology.mkCycle (singularComplex M) q _ _ = z
  refine ⟨⟨z.1, ?_, z.2⟩, rfl⟩
  rw [← hz]
  exact capChain_mem_backFaceSpan (n - q) q n h _ w.1

/-- **The cohomology of a closed oriented manifold is finitely generated.** -/
theorem cohomology_finite {M : Type} [TopologicalSpace M] {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] (hn : 2 ≤ n) (μ : Orientation M n) (q : ℕ) :
    Module.Finite ℤ (SingularCohomology M q) := by
  have hD := isPoincareDuality hn μ
  by_cases hq : q ≤ n
  · have h : q + (n - q) = n := by omega
    have := homology_finite hn μ (n - q)
    exact Module.Finite.equiv (hD.cohomologyEquiv q (n - q) h).symm.toIntLinearEquiv
  · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hproj : Module.Projective ℤ (SingularHomology M q') := by
      by_cases hq' : n < q'
      · have := homology_subsingleton_of_lt (M := M) hn q' hq'
        exact projective_of_subsingleton
      · have hq'n : q' = n := by omega
        subst hq'n
        have := homology_finite hn μ q'
        have htf : Module.IsTorsionFree ℤ (SingularHomology M q') :=
          hD.homology_isTorsionFree 0 q' (by omega) (cohomology_zero_isTorsionFree M)
        have : Module.Free ℤ (SingularHomology M q') := Module.free_of_finite_type_torsion_free'
        infer_instance
    have := cohomology_succ_subsingleton M q'
      (homology_subsingleton_of_lt (M := M) hn (q' + 1) (by omega))
    exact module_finite_of_subsingleton _

end PoincareDuality
