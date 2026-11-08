/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.AlgebraicTopology.SingularHomology.Orientation.FiniteGeneration
public import Lib.AlgebraicTopology.SingularCochains.Generators

/-!
# Closed oriented four-manifolds with free first homology

For a closed oriented `4`-manifold `M` with `H_1(M; ℤ)` free, all integral homology and
cohomology groups are free (the accepted textbook P37): the groups are finitely generated, and the
universal coefficient theorem `H^{q+1} ≅ Hom(H_{q+1}, ℤ)` (for `H_q` projective) together with
duality `H_q ≅ H^{4-q}` propagates torsion-freeness through the degrees, starting from the
torsion-freeness of `H^0` and `H^1` of every space.

If `M` is moreover path-connected with vanishing Euler characteristic, then
`b_2 = 2 b_1 - 2`; in particular `H_1 ≅ ℤ²` forces the Betti numbers `1, 2, 2, 2, 1`.

## Main results

* `PoincareDuality.cohomology_one_isTorsionFree`: `H^1(X; ℤ)` is torsion-free for every space.
* `PoincareDuality.fourManifold_cohomology_free`, `fourManifold_homology_free`.
* `PoincareDuality.fourManifold_rank_two`, `fourManifold_cohomology_ranks`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.1 (Theorem 3.2), §3.3 (Theorem 3.30,
  Corollary 3.37)

## Tags

Poincaré duality, four-manifold, Betti numbers
-/

open Set CategoryTheory

@[expose] public noncomputable section

namespace PoincareDuality

open SingularChains SingularMayerVietoris RelativeSingularHomology RelativeSingularCohomology
open ManifoldOrientation SingularCapProduct CochainCocycle
open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation

/-- **`H^1(X; ℤ)` is torsion-free for every space.**  If `r φ = δψ` for a `1`-cocycle `φ`, then
`ψ` is constant modulo `r` along every `1`-simplex, so the vertexwise quotient `θ = ψ / r` has
`r δθ = δψ = r φ`, whence `φ = δθ`. -/
theorem cohomology_one_isTorsionFree (X : Type) [TopologicalSpace X] :
    Module.IsTorsionFree ℤ (SingularCohomology X 1) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun r x hx => ?_
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective _ 1 x
  rw [← map_zsmul, cocycleClass_eq_zero_iff_succ] at hx
  obtain ⟨ψ, hψ⟩ := hx
  let ψ' : Cochains X intCoeff 0 := ψ
  let φ' : Cochains X intCoeff 1 := φ.1
  let θ : Cochains X intCoeff 0 :=
    cochainFromValues intCoeff 0
      (fun τ => ((ψ' (TopCat.SingularSmallChains.simplexChain X 0 τ) : ℤ) / r : ℤ))
  rw [cocycleClass_eq_zero_iff_succ]
  refine ⟨θ, ?_⟩
  change (show Cochains X intCoeff 1 from (complex X intCoeff).d 0 1 θ) = φ'
  apply cochain_ext intCoeff 1
  intro σ
  have key := congrArg
    (fun c : Cochains X intCoeff 1 => c (TopCat.SingularSmallChains.simplexChain X 1 σ)) hψ
  change ψ' ((chains X).d 1 0 (TopCat.SingularSmallChains.simplexChain X 1 σ)) =
    r • φ' (TopCat.SingularSmallChains.simplexChain X 1 σ) at key
  change θ ((chains X).d 1 0 (TopCat.SingularSmallChains.simplexChain X 1 σ)) =
    φ' (TopCat.SingularSmallChains.simplexChain X 1 σ)
  have hb : (chains X).d 1 0 (TopCat.SingularSmallChains.simplexChain X 1 σ) =
      TopCat.SingularSmallChains.simplexChain X 0
          (σ.comp (TopCat.SingularSmallChains.simplexFace 0 0)) -
        TopCat.SingularSmallChains.simplexChain X 0
          (σ.comp (TopCat.SingularSmallChains.simplexFace 0 1)) := by
    rw [TopCat.SingularSmallChains.boundary_simplex]
    simp [Fin.sum_univ_succ, sub_eq_add_neg]
  rw [hb, map_sub] at key ⊢
  simp only [θ, cochainFromValues_simplex]
  set a : ℤ := ψ' (TopCat.SingularSmallChains.simplexChain X 0
    (σ.comp (TopCat.SingularSmallChains.simplexFace 0 0)))
  set b : ℤ := ψ' (TopCat.SingularSmallChains.simplexChain X 0
    (σ.comp (TopCat.SingularSmallChains.simplexFace 0 1)))
  set c : ℤ := φ' (TopCat.SingularSmallChains.simplexChain X 1 σ)
  have hk : a - b = r * c := key
  have hmod : a % r = b % r := (Int.modEq_iff_dvd.mpr ⟨-c, by linarith⟩ : a ≡ b [ZMOD r])
  have h' : r * (a / r - b / r) = r * c := by
    rw [mul_sub]
    linarith [Int.mul_ediv_add_emod a r, Int.mul_ediv_add_emod b r]
  exact mul_left_cancel₀ hr h'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M]

/-- Torsion-freeness of the homology of a closed oriented `4`-manifold with free `H_1`. -/
theorem fourManifold_homology_isTorsionFree (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1)) (q : ℕ) :
    Module.IsTorsionFree ℤ (SingularHomology M q) := by
  have hD := isPoincareDuality (by norm_num : 2 ≤ 4) μ
  have hc1 := cohomology_one_isTorsionFree M
  have hc2 : Module.IsTorsionFree ℤ (SingularCohomology M 2) := cohomology_succ_isTorsionFree M 1
  have hp2 : Module.Projective ℤ (SingularHomology M 2) := by
    have := homology_finite (by norm_num) μ 2
    have := hD.homology_isTorsionFree 2 2 rfl hc2
    have : Module.Free ℤ (SingularHomology M 2) := Module.free_of_finite_type_torsion_free'
    infer_instance
  have hc3 : Module.IsTorsionFree ℤ (SingularCohomology M 3) := cohomology_succ_isTorsionFree M 2
  have hp3 : Module.Projective ℤ (SingularHomology M 3) := by
    have := homology_finite (by norm_num) μ 3
    have := hD.homology_isTorsionFree 1 3 rfl hc1
    have : Module.Free ℤ (SingularHomology M 3) := Module.free_of_finite_type_torsion_free'
    infer_instance
  have hc4 : Module.IsTorsionFree ℤ (SingularCohomology M 4) := cohomology_succ_isTorsionFree M 3
  rcases Nat.lt_or_ge 4 q with hq | hq
  · have := homology_subsingleton_of_lt (M := M) (by norm_num) q hq
    infer_instance
  obtain rfl | rfl | rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
  · exact hD.homology_isTorsionFree 4 0 rfl hc4
  · infer_instance
  · exact hD.homology_isTorsionFree 2 2 rfl hc2
  · exact hD.homology_isTorsionFree 1 3 rfl hc1
  · exact hD.homology_isTorsionFree 0 4 rfl (cohomology_zero_isTorsionFree M)

/-- **The homology of a closed oriented `4`-manifold with free `H_1` is free.** -/
theorem fourManifold_homology_free (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1)) (q : ℕ) :
    Module.Free ℤ (SingularHomology M q) := by
  have := homology_finite (by norm_num) μ q
  have := fourManifold_homology_isTorsionFree μ h1 q
  exact Module.free_of_finite_type_torsion_free'

/-- **The cohomology of a closed oriented `4`-manifold with free `H_1` is free.** -/
theorem fourManifold_cohomology_free (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1)) (q : ℕ) :
    Module.Free ℤ (SingularCohomology M q) := by
  have := cohomology_finite (by norm_num) μ q
  have : Module.IsTorsionFree ℤ (SingularCohomology M q) := by
    cases q with
    | zero => exact cohomology_zero_isTorsionFree M
    | succ q =>
      have := fourManifold_homology_free μ h1 q
      exact cohomology_succ_isTorsionFree M q
  exact Module.free_of_finite_type_torsion_free'

/-- Additive equivalences between integral modules preserve the rank. -/
theorem finrank_eq_of_addEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A]
    [Module ℤ B] (e : A ≃+ B) : Module.finrank ℤ A = Module.finrank ℤ B := by
  have hA : (inferInstance : Module ℤ A) = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : (inferInstance : Module ℤ B) = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have := e.toIntLinearEquiv.finrank_eq
  convert this

/-- Under duality `b_q = b^{4-q}`. -/
theorem fourManifold_finrank_cohomology (μ : Orientation M 4) (k l : ℕ) (h : k + l = 4) :
    Module.finrank ℤ (SingularCohomology M k) = Module.finrank ℤ (SingularHomology M l) :=
  finrank_eq_of_addEquiv ((isPoincareDuality (by norm_num) μ).cohomologyEquiv k l h)

/-- `b_3 = b_1` for a closed, path-connected, oriented `4`-manifold with free `H_1`
(`H_3 ≅ H^1 ≅ Hom(H_1, ℤ)`). -/
theorem fourManifold_finrank_three [PathConnectedSpace M] (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1)) :
    Module.finrank ℤ (SingularHomology M 3) = Module.finrank ℤ (SingularHomology M 1) := by
  have : Module.Projective ℤ ((chains M).homology 0) :=
    projective_of_equiv_int (SingularHomology.connectedHomologyZeroEquiv M)
  have hiso := LocalUCT.cohomologyEvaluation_isIso_of_free_of_projective intCoeff (chains M) 0
  have hbij : Function.Bijective (cohomologyEvaluation intCoeff (chains M) 0).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp hiso
  have : Module.Finite ℤ ((chains M).homology 1) := homology_finite (by norm_num) μ 1
  have : Module.Free ℤ ((chains M).homology 1) := h1
  have hdual : Module.finrank ℤ ((chains M).homology 1 →+ ℤ) =
      Module.finrank ℤ (SingularHomology M 1) := by
    rw [(addMonoidHomLequivInt (A := (chains M).homology 1) (B := ℤ) ℤ).finrank_eq]
    convert Module.finrank_linearMap_self (R := ℤ) (S := ℤ) (M := (chains M).homology 1) using 3 <;>
      first | rfl | exact Subsingleton.elim _ _
  rw [← fourManifold_finrank_cohomology μ 1 3 rfl, ← hdual]
  exact finrank_eq_of_addEquiv (AddEquiv.ofBijective _ hbij)

omit [SecondCountableTopology M] in
/-- `b_0 = b_4 = 1` for a closed, path-connected, oriented `4`-manifold. -/
theorem fourManifold_finrank_zero_four [PathConnectedSpace M] (μ : Orientation M 4) :
    Module.finrank ℤ (SingularHomology M 0) = 1 ∧ Module.finrank ℤ (SingularHomology M 4) = 1 := by
  obtain ⟨e4⟩ := exists_homology_equiv_int (M := M) (by norm_num) μ
  exact ⟨by rw [(SingularHomology.connectedHomologyZeroEquiv M).finrank_eq, Module.finrank_self],
    by rw [e4.finrank_eq, Module.finrank_self]⟩

/-- **`b_2 = 2 b_1 - 2`** for a closed, path-connected, oriented `4`-manifold with free `H_1` and
vanishing Euler characteristic (`χ = 2 - 2 b_1 + b_2`, using `b_0 = b_4 = 1`, `b_3 = b_1`). -/
theorem fourManifold_rank_two [PathConnectedSpace M] (μ : Orientation M 4)
    (h1 : Module.Free ℤ (SingularHomology M 1))
    (hχ : (∑ j : Fin 5, (-1 : ℤ) ^ j.val * (Module.finrank ℤ (SingularHomology M j.val) : ℤ)) = 0) :
    (Module.finrank ℤ (SingularHomology M 2) : ℤ) =
      2 * (Module.finrank ℤ (SingularHomology M 1) : ℤ) - 2 := by
  obtain ⟨h0, h4⟩ := fourManifold_finrank_zero_four μ
  have h3 := fourManifold_finrank_three μ h1
  simp only [Fin.sum_univ_five] at hχ
  change (-1 : ℤ) ^ 0 * (Module.finrank ℤ (SingularHomology M 0) : ℤ) +
      (-1 : ℤ) ^ 1 * (Module.finrank ℤ (SingularHomology M 1) : ℤ) +
      (-1 : ℤ) ^ 2 * (Module.finrank ℤ (SingularHomology M 2) : ℤ) +
      (-1 : ℤ) ^ 3 * (Module.finrank ℤ (SingularHomology M 3) : ℤ) +
      (-1 : ℤ) ^ 4 * (Module.finrank ℤ (SingularHomology M 4) : ℤ) = 0 at hχ
  rw [h0, h4, h3] at hχ
  norm_num at hχ
  linarith

/-- **The Betti numbers `1, 2, 2, 2, 1`**: a closed, path-connected, oriented `4`-manifold with
`H_1 ≅ ℤ²` and vanishing Euler characteristic has `b^j = 1, 2, 2, 2, 1`. -/
theorem fourManifold_cohomology_ranks [PathConnectedSpace M] (μ : Orientation M 4)
    (h1 : Nonempty (SingularHomology M 1 ≃ₗ[ℤ] (Fin 2 → ℤ)))
    (hχ : (∑ j : Fin 5, (-1 : ℤ) ^ j.val * (Module.finrank ℤ (SingularHomology M j.val) : ℤ)) = 0) :
    ∀ j : Fin 5,
      Module.finrank ℤ (SingularCohomology M j.val) = (![1, 2, 2, 2, 1] : Fin 5 → ℕ) j := by
  obtain ⟨e⟩ := h1
  have hfree : Module.Free ℤ (SingularHomology M 1) := Module.Free.of_equiv e.symm
  have hb1 : Module.finrank ℤ (SingularHomology M 1) = 2 := by
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hb2 : Module.finrank ℤ (SingularHomology M 2) = 2 := by
    have := fourManifold_rank_two μ hfree hχ
    rw [hb1] at this
    omega
  obtain ⟨h0, h4⟩ := fourManifold_finrank_zero_four μ
  have h3 := fourManifold_finrank_three μ hfree
  intro j
  fin_cases j
  · exact (fourManifold_finrank_cohomology μ 0 4 rfl).trans h4
  · exact (fourManifold_finrank_cohomology μ 1 3 rfl).trans (h3.trans hb1)
  · exact (fourManifold_finrank_cohomology μ 2 2 rfl).trans hb2
  · exact (fourManifold_finrank_cohomology μ 3 1 rfl).trans hb1
  · exact (fourManifold_finrank_cohomology μ 4 0 rfl).trans h0

end PoincareDuality
