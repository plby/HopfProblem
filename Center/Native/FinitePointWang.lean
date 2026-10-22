/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointMappingTori
import Center.Native.FinitePointCohomology
import Lib.Topology.MappingTorus.RestrictionCohomology
import Lib.Topology.MappingTorus.ImageCohomology

/-!
# The cohomology of the two finite cone-point quotients by the Wang sequence

The native monodromies `Bᵢ` of the mapping tori `Sᵢ = M_{Bᵢ}` have periods `mᵢ = 3, 4`; their
exterior actions on `H^*(T³)` and the signed norms `N = 1 + Bᵢ^* + ⋯` of the classes `z` and
`-α ∪ z` are computed in the coordinate bases.
-/

noncomputable section
universe u v w
open CategoryTheory TopologicalSpace Opposite AlgebraicTopology Topology
open scoped BigOperators Matrix ContinuousMap
open SingularIntegralCohomology RelativeSingularCohomology
open Center.Native Center.Native.FinitePoint

namespace Center.Native.FinitePoint.Wang

/-! ### The period of the monodromy -/

theorem kernelMatrix_pow_order (i : Fin 2) : Lattice.kernelMatrix i ^ order i = 1 := by
  fin_cases i <;> decide

theorem monodromy_pow_apply (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 3) :
    (MappingTori.monodromy i ^ k) x = torusMap (Lattice.kernelMatrix i ^ k) x := by
  induction k generalizing x with
  | zero => rw [pow_zero, pow_zero, Homeomorph.one_apply, AffineCyclicQuotient.torusMap_one_apply]
  | succ k ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, MappingTori.monodromy_apply,
      AffineCyclicQuotient.torusMap_pow_apply]

theorem monodromy_period (i : Fin 2) : MappingTori.monodromy i ^ order i = 1 := by
  ext x
  rw [monodromy_pow_apply, kernelMatrix_pow_order, AffineCyclicQuotient.torusMap_one_apply,
    Homeomorph.one_apply]

/-! ### The signed norms -/

theorem kernelMatrix_transpose (i : Fin 2) :
    (Lattice.kernelMatrix i).transpose = Lattice.exteriorOne i := by
  fin_cases i <;> decide

theorem pullback_pow_characterClass (B : Matrix (Fin 3) (Fin 3) ℤ) (j : ℕ) (v : Fin 3 → ℤ) :
    ((pullback (torusMap B) 1)^j) (characterClass 3 v) = characterClass 3 ((B.transpose ^ j) *ᵥ v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, characterClass_natural, pow_succ', Matrix.mulVec_mulVec]

theorem norm_z (i : Fin 2) :
    (∑ j ∈ Finset.range (order i), (pullback (torusMap (Lattice.kernelMatrix i)) 1)^j)
      (characterClass 3 ![0,0,1]) =
      (if i = 0 then (1 : ℤ) else 2) • characterClass 3 (Lattice.etaKernel i) := by
  rw [LinearMap.sum_apply]
  simp_rw [pullback_pow_characterClass, kernelMatrix_transpose]
  rw [← map_sum, ← Matrix.sum_mulVec, ← map_zsmul]
  congr 1
  match i with
  | 0 =>
    rw [if_pos rfl, one_smul, Lattice.norm_1_1]
    decide
  | 1 =>
    rw [if_neg (by decide), Lattice.norm_2_1]
    decide

theorem basisOne_eq (j : Fin 3) : Cohomology.basisOne j = characterClass 3 (Pi.single j 1) := by
  rw [Cohomology.basisOne, Module.Basis.map_apply, Pi.basisFun_apply, characterClassEquiv_apply]

theorem pullback_pow_toMatrix (i : Fin 2) (j : ℕ) :
    LinearMap.toMatrix Cohomology.basisTwo Cohomology.basisTwo
      ((pullback (torusMap (Lattice.kernelMatrix i)) 2)^j) = Lattice.exteriorTwo i ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, LinearMap.toMatrix_one]
  | succ j ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih, Cohomology.action_two]

theorem norm_minus_alpha_z (i : Fin 2) :
    (∑ j ∈ Finset.range (order i), (pullback (torusMap (Lattice.kernelMatrix i)) 2)^j)
      (-cup (torus 3) 1 1 (characterClass 3 ![1,0,0]) (characterClass 3 ![0,0,1])) =
      (if i = 0 then (1 : ℤ) else 2) • cup (torus 3) 1 1 (characterClass 3 ![1,0,0]) (characterClass 3 ![0,1,0]) := by
  have hv0 : (![1,0,0] : Fin 3 → ℤ) = Pi.single 0 1 := by decide
  have hv1 : (![0,1,0] : Fin 3 → ℤ) = Pi.single 1 1 := by decide
  have hv2 : (![0,0,1] : Fin 3 → ℤ) = Pi.single 2 1 := by decide
  have h1 : cup (torus 3) 1 1 (characterClass 3 ![1,0,0]) (characterClass 3 ![0,0,1]) =
      Cohomology.basisTwo 1 := by
    rw [hv0, hv2, ← basisOne_eq, ← basisOne_eq, Cohomology.basisTwo_apply]
    rfl
  have h0 : cup (torus 3) 1 1 (characterClass 3 ![1,0,0]) (characterClass 3 ![0,1,0]) =
      Cohomology.basisTwo 0 := by
    rw [hv0, hv1, ← basisOne_eq, ← basisOne_eq, Cohomology.basisTwo_apply]
    rfl
  rw [h1, h0]
  set N := ∑ j ∈ Finset.range (order i), (pullback (torusMap (Lattice.kernelMatrix i)) 2)^j
  have hN : LinearMap.toMatrix Cohomology.basisTwo Cohomology.basisTwo N =
      ∑ j ∈ Finset.range (order i), Lattice.exteriorTwo i ^ j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => pullback_pow_toMatrix i j
  apply Cohomology.basisTwo.equivFun.injective
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr Cohomology.basisTwo Cohomology.basisTwo N, hN, map_neg, map_zsmul, Module.Basis.repr_self,
    Module.Basis.repr_self]
  funext k
  match i with
  | 0 =>
    rw [Lattice.norm_1_2]
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]
  | 1 =>
    rw [Lattice.norm_2_2]
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Finsupp.single_apply]

end Center.Native.FinitePoint.Wang

/-! ## The cohomology of the quotients -/

section LinearAlgebra

variable {V : Type} [AddCommGroup V]

theorem basis_conj {k : ℕ} (b : Module.Basis (Fin k) ℤ V) (φ : V →ₗ[ℤ] V) :
    b.equivFun.toLinearMap ∘ₗ φ ∘ₗ b.equivFun.symm.toLinearMap =
      Matrix.toLin' (LinearMap.toMatrix b b φ) := by
  apply (Pi.basisFun ℤ (Fin k)).ext
  intro j
  funext i
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Pi.basisFun_apply,
    Matrix.toLin'_apply, Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Module.Basis.equivFun_apply]
  rw [Matrix.mulVec_single_one]
  exact (LinearMap.toMatrix_apply b b φ i j).symm

theorem basis_conj_sub {k : ℕ} (b : Module.Basis (Fin k) ℤ V) (φ : V →ₗ[ℤ] V)
    (M : Matrix (Fin k) (Fin k) ℤ) (hM : LinearMap.toMatrix b b φ = M) :
    Matrix.toLin' (M - 1) =
      b.equivFun.toLinearMap ∘ₗ (φ - LinearMap.id) ∘ₗ b.equivFun.symm.toLinearMap := by
  rw [map_sub, Matrix.toLin'_one, ← hM, ← basis_conj, LinearMap.sub_comp, LinearMap.comp_sub]
  congr 1
  ext x
  simp

/-- The invariants of `φ` are the kernel of `M - 1` for the matrix `M` of `φ`. -/
noncomputable def invariantsEquiv {k : ℕ} (b : Module.Basis (Fin k) ℤ V) (φ : V →ₗ[ℤ] V)
    (M : Matrix (Fin k) (Fin k) ℤ) (hM : LinearMap.toMatrix b b φ = M) :
    LinearMap.ker (φ - LinearMap.id) ≃ₗ[ℤ] LinearMap.ker (Matrix.toLin' (M - 1)) :=
  LinearEquiv.ofSubmodules b.equivFun _ _ (by
    rw [basis_conj_sub b φ M hM, LinearEquiv.ker_comp, LinearMap.ker_comp,
      Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm])

/-- The coinvariants of `φ` are the cokernel of `M - 1`. -/
noncomputable def coinvariantsEquiv {k : ℕ} (b : Module.Basis (Fin k) ℤ V) (φ : V →ₗ[ℤ] V)
    (M : Matrix (Fin k) (Fin k) ℤ) (hM : LinearMap.toMatrix b b φ = M) :
    (V ⧸ LinearMap.range (φ - LinearMap.id)) ≃ₗ[ℤ]
      ((Fin k → ℤ) ⧸ LinearMap.range (Matrix.toLin' (M - 1))) :=
  Submodule.Quotient.equiv _ _ b.equivFun (by
    rw [basis_conj_sub b φ M hM, LinearMap.range_comp, LinearEquiv.range_comp])

end LinearAlgebra

namespace Center.Native.FinitePoint.Wang

/-- The native unrolling is the unrolling of the Wang sequence. -/
theorem unrolling_eq_wang (i : Fin 2) : MappingTori.unrolling i =
    MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) := by
  ext ⟨c, y⟩
  induction c using QuotientAddGroup.induction_on with
  | H t => rw [MappingTori.unrolling_real, MappingTorusCohomology.unrolling_real]

theorem pullback_monodromy (i : Fin 2) (r : ℕ) :
    pullback (TopCat.ofHom ((MappingTori.monodromy i : Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3) :
      C(Center.Native.Torus 3, Center.Native.Torus 3))) r =
      pullback (torusMap (Lattice.kernelMatrix i)) r := by
  congr 1
  exact TopCat.ext (MappingTori.monodromy_apply i)

theorem difference_monodromy (i : Fin 2) (r : ℕ) :
    MappingTorusCohomology.difference (MappingTori.monodromy i) r =
      pullback (torusMap (Lattice.kernelMatrix i)) r - LinearMap.id := by
  rw [MappingTorusCohomology.difference, pullback_monodromy]

/-- The degreewise invariant and coinvariant ranks `1, 1, 1, 1, 0, …` of `Bᵢ` on `H^*(T³)`. -/
theorem invariants_coinvariants_int (i : Fin 2) (r : ℕ) (hr : r ≤ 3) :
    Nonempty (MappingTorusCohomology.invariants (MappingTori.monodromy i) r ≃ₗ[ℤ] ℤ) ∧
      Nonempty (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r ≃ₗ[ℤ] ℤ) := by
  have hK : ∀ (k : ℕ) (b : Module.Basis (Fin k) ℤ (Coh (torus 3) r)) (M : Matrix (Fin k) (Fin k) ℤ)
      (hM : LinearMap.toMatrix b b (pullback (torusMap (Lattice.kernelMatrix i)) r) = M)
      (v : Fin k → ℤ) (hv : v ≠ 0) (hker : LinearMap.ker (Matrix.toLin' (M - 1)) = Submodule.span ℤ {v})
      (eQ : ((Fin k → ℤ) ⧸ LinearMap.range (Matrix.toLin' (M - 1))) ≃ₗ[ℤ] ℤ),
      Nonempty (MappingTorusCohomology.invariants (MappingTori.monodromy i) r ≃ₗ[ℤ] ℤ) ∧
        Nonempty (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r ≃ₗ[ℤ] ℤ) := by
    intro k b M hM v hv hker eQ
    refine ⟨⟨?_⟩, ⟨?_⟩⟩
    · exact (LinearEquiv.ofEq _ _ (by rw [MappingTorusCohomology.invariants, difference_monodromy])).trans
        ((invariantsEquiv b _ M hM).trans ((LinearEquiv.ofEq _ _ hker).trans
          (LinearEquiv.toSpanNonzeroSingleton ℤ (Fin k → ℤ) v hv).symm))
    · exact (Submodule.quotEquivOfEq _ _ (by rw [difference_monodromy])).trans
        ((coinvariantsEquiv b _ M hM).trans eQ)
  have hQ1 : ((Fin 1 → ℤ) ⧸ LinearMap.range (Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℤ) - 1))) ≃ₗ[ℤ] ℤ :=
    (Submodule.quotEquivOfEqBot _ (by rw [sub_self, map_zero, LinearMap.range_zero])).trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)
  interval_cases r
  · exact hK 1 Cohomology.basisZero 1 (Cohomology.action_zero i) ![1] (by decide)
      Cohomology.kernel_zero hQ1
  · exact hK 3 Cohomology.basisOne _ (Cohomology.action_one i) (Lattice.etaKernel i)
      (by fin_cases i <;> decide) (Lattice.kernel_exteriorOne i) (Lattice.cokernelOne i)
  · exact hK 3 Cohomology.basisTwo _ (Cohomology.action_two i) ![1,0,0] (by decide)
      (Lattice.kernel_exteriorTwo i) (Lattice.cokernelTwo i)
  · exact hK 1 Cohomology.basisThree 1 (Cohomology.action_three i) ![1] (by decide)
      Cohomology.kernel_three hQ1

theorem torus_coh_subsingleton (r : ℕ) (hr : 4 ≤ r) :
    Subsingleton (Coh (TopCat.of (Center.Native.Torus 3)) r) :=
  torusCoh_subsingleton 3 r (by omega)

theorem invariants_subsingleton (i : Fin 2) (r : ℕ) (hr : 4 ≤ r) :
    Subsingleton (MappingTorusCohomology.invariants (MappingTori.monodromy i) r) := by
  have := torus_coh_subsingleton r hr
  infer_instance

theorem coinvariants_subsingleton (i : Fin 2) (r : ℕ) (hr : 4 ≤ r) :
    Subsingleton (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r) := by
  have := torus_coh_subsingleton r hr
  infer_instance

theorem mk_pow_apply {V : Type} [AddCommGroup V] (C : V →ₗ[ℤ] V) (j : ℕ) (v : V) :
    (Submodule.Quotient.mk ((C ^ j) v) : V ⧸ LinearMap.range (C - LinearMap.id)) =
      Submodule.Quotient.mk v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, pow_succ', Module.End.mul_apply, Submodule.Quotient.eq]
    exact ⟨(C ^ j) v, rfl⟩

/-- `[N v] = m [v]` in the coinvariants. -/
theorem mk_powerNorm {V : Type} [AddCommGroup V] (C : V →ₗ[ℤ] V) (m : ℕ) (v : V) :
    (Submodule.Quotient.mk (CyclicIntegralAlgebra.powerNorm C m v) :
      V ⧸ LinearMap.range (C - LinearMap.id)) = (m : ℤ) • Submodule.Quotient.mk v := by
  rw [CyclicIntegralAlgebra.powerNorm, LinearMap.sum_apply]
  change Submodule.mkQ _ (∑ j ∈ Finset.range m, (C ^ j) v) = _
  rw [map_sum]
  simp_rw [Submodule.mkQ_apply, mk_pow_apply]
  rw [Finset.sum_const, Finset.card_range, natCast_zsmul]

/-- The rank `1` in degrees `≤ 3` and `0` above. -/
def rankZ (r : ℕ) : ℕ := if r ≤ 3 then 1 else 0

theorem invariants_free (i : Fin 2) (r : ℕ) :
    Module.Free ℤ (MappingTorusCohomology.invariants (MappingTori.monodromy i) r) ∧
      Module.Finite ℤ (MappingTorusCohomology.invariants (MappingTori.monodromy i) r) ∧
      Module.finrank ℤ (MappingTorusCohomology.invariants (MappingTori.monodromy i) r) = rankZ r := by
  by_cases hr : r ≤ 3
  · obtain ⟨⟨e⟩, -⟩ := invariants_coinvariants_int i r hr
    refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
    rw [e.finrank_eq, Module.finrank_self, rankZ, if_pos hr]
  · have := invariants_subsingleton i r (by omega)
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton, rankZ, if_neg hr]

theorem coinvariants_free (i : Fin 2) (r : ℕ) :
    Module.Free ℤ (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r) ∧
      Module.Finite ℤ (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r) ∧
      Module.finrank ℤ (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r) = rankZ r := by
  by_cases hr : r ≤ 3
  · obtain ⟨-, ⟨e⟩⟩ := invariants_coinvariants_int i r hr
    refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
    rw [e.finrank_eq, Module.finrank_self, rankZ, if_pos hr]
  · have := coinvariants_subsingleton i r (by omega)
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton, rankZ, if_neg hr]

theorem coinvariants_torsionFree (i : Fin 2) (r : ℕ) (n : ℤ) (hn : n ≠ 0)
    (q : MappingTorusCohomology.coinvariants (MappingTori.monodromy i) r) (hq : n • q = 0) : q = 0 := by
  by_cases hr : r ≤ 3
  · obtain ⟨-, ⟨e⟩⟩ := invariants_coinvariants_int i r hr
    apply e.injective
    have h := congrArg e hq
    rw [map_zsmul, map_zero, smul_eq_mul] at h
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_left hn
  · have := coinvariants_subsingleton i r (by omega)
    exact Subsingleton.elim _ _

/-! ### The cohomology of the mapping tori -/

/-- `H^{n+1}(M_i) ≅ Q^n × K^{n+1}`. -/
def mappingTorusSuccEquiv (i : Fin 2) (n : ℕ) :
    Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) (n + 1) ≃ₗ[ℤ]
      (MappingTorusCohomology.coinvariants (MappingTori.monodromy i) n ×
        MappingTorusCohomology.invariants (MappingTori.monodromy i) (n + 1)) :=
  have := (invariants_free i (n + 1)).1
  CyclicIntegralAlgebra.freeExtensionEquiv _ _ (MappingTorusCohomology.wang_shortExact _ n).1
    (MappingTorusCohomology.wang_shortExact _ n).2.1 (MappingTorusCohomology.wang_shortExact _ n).2.2

/-- `H^0(M_i) ≅ K^0`. -/
def mappingTorusZeroEquiv (i : Fin 2) :
    Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) 0 ≃ₗ[ℤ]
      MappingTorusCohomology.invariants (MappingTori.monodromy i) 0 :=
  (LinearEquiv.ofInjective _ (MappingTorusCohomology.restriction_zero_injective _)).trans
    (LinearEquiv.ofEq _ _ (MappingTorusCohomology.wang_exact _ 0).2.2)

/-- `Sᵢ ≅ M_i` in cohomology. -/
def spaceEquiv (i : Fin 2) (r : ℕ) :
    Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) r ≃ₗ[ℤ] Coh (TopCat.of (Space i)) r :=
  LinearEquiv.ofBijective _ (MappingTorusCohomology.pullback_homeomorph_bijective (MappingTori.mappingEquiv i) r)

theorem space_free_finite_rank (i : Fin 2) (r : ℕ) :
    Module.Free ℤ (Coh (TopCat.of (Space i)) r) ∧ Module.Finite ℤ (Coh (TopCat.of (Space i)) r) ∧
      Module.finrank ℤ (Coh (TopCat.of (Space i)) r) =
        (match r with | 0 => rankZ 0 | n + 1 => rankZ n + rankZ (n + 1)) := by
  cases r with
  | zero =>
    obtain ⟨h1, h2, h3⟩ := invariants_free i 0
    let e := (spaceEquiv i 0).symm.trans (mappingTorusZeroEquiv i)
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, by rw [e.finrank_eq, h3]⟩
  | succ n =>
    obtain ⟨h1, h2, h3⟩ := invariants_free i (n + 1)
    obtain ⟨g1, g2, g3⟩ := coinvariants_free i n
    let e := (spaceEquiv i (n + 1)).symm.trans (mappingTorusSuccEquiv i n)
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm,
      by rw [e.finrank_eq, Module.finrank_prod, g3, h3]⟩

end Center.Native.FinitePoint.Wang

namespace Center.Native.FinitePoint.Cohomology

open Center.Native.FinitePoint.Wang

theorem cohomology_finite_wang (i : Fin 2) (r : ℕ) : Module.Finite ℤ (Coh (TopCat.of (Space i)) r) :=
  (space_free_finite_rank i r).2.1

theorem cohomology_free_N11 (i : Fin 2) (r : ℕ) : Module.Free ℤ (Coh (TopCat.of (Space i)) r) :=
  (space_free_finite_rank i r).1

theorem cohomology_rank_N11_0 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 0) = 1 :=
  (space_free_finite_rank i 0).2.2

theorem cohomology_rank_N11_1 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 1) = 2 :=
  (space_free_finite_rank i 1).2.2

theorem cohomology_rank_N11_2 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 2) = 2 :=
  (space_free_finite_rank i 2).2.2

theorem cohomology_rank_N11_3 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 3) = 2 :=
  (space_free_finite_rank i 3).2.2

theorem cohomology_rank_N11_4 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 4) = 1 :=
  (space_free_finite_rank i 4).2.2

theorem cohomology_vanishing_N11 (i : Fin 2) (r : ℕ) (hr : 4 < r) : Subsingleton (Coh (TopCat.of (Space i)) r) := by
  obtain ⟨h1, h2, h3⟩ := space_free_finite_rank i r
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have h0 : Module.finrank ℤ (Coh (TopCat.of (Space i)) (n + 1)) = 0 := by
    rw [h3]
    simp only [rankZ]
    rw [if_neg (by omega), if_neg (by omega)]
  exact Module.finrank_zero_iff.mp h0

/-- The pullback along the unrolling is injective in every degree. -/
theorem unrolling_pullback_injective (i : Fin 2) (r : ℕ) :
    Function.Injective (pullback (TopCat.ofHom (MappingTori.unrolling i)) r) := by
  rw [unrolling_eq_wang]
  cases r with
  | zero =>
    intro x y h
    apply MappingTorusCohomology.restriction_zero_injective
    rw [← MappingTorusCohomology.unrolling_restriction _ (order i) (order_pos i) (monodromy_period i),
      LinearMap.comp_apply, LinearMap.comp_apply, h]
  | succ n =>
    apply MappingTorusCohomology.unrolling_injective
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hq : (order i : ℤ) • (Submodule.Quotient.mk v :
        MappingTorusCohomology.coinvariants (MappingTori.monodromy i) n) = 0 := by
      have h := mk_powerNorm (pullback (TopCat.ofHom ((MappingTori.monodromy i :
        Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3) : C(Center.Native.Torus 3, Center.Native.Torus 3))) n)
        (order i) v
      have hv' : CyclicIntegralAlgebra.powerNorm (pullback (TopCat.ofHom ((MappingTori.monodromy i :
          Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3) : C(Center.Native.Torus 3, Center.Native.Torus 3))) n)
          (order i) v = 0 := hv
      rw [hv', Submodule.Quotient.mk_zero] at h
      exact h.symm
    have h0 := coinvariants_torsionFree i n (order i) (by exact_mod_cast (order_pos i).ne') _ hq
    exact (Submodule.Quotient.mk_eq_zero _).mp h0

theorem coverPullback_injective_manifold (i : Fin 2) (r : ℕ) : Function.Injective (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i r) := by
  have hsq : ∀ y, coverPullback i r (pullback (TopCat.ofHom ((MappingTori.mappingEquiv i :
      Space i ≃ₜ _) : C(Space i, _))) r y) =
      pullback (TopCat.ofHom ((MappingTori.splitting i : Center.Native.Torus 4 ≃ₜ _) :
        C(Center.Native.Torus 4, AddCircle (1 : ℝ) × Center.Native.Torus 3))) r
        (pullback (TopCat.ofHom (MappingTori.unrolling i)) r y) := by
    intro y
    rw [coverPullback, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp,
      ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
    congr 2
    exact congrArg TopCat.ofHom (MappingTori.cover_square i)
  intro x x' h
  obtain ⟨y, rfl⟩ := (MappingTorusCohomology.pullback_homeomorph_bijective (MappingTori.mappingEquiv i) r).2 x
  obtain ⟨y', rfl⟩ := (MappingTorusCohomology.pullback_homeomorph_bijective (MappingTori.mappingEquiv i) r).2 x'
  rw [hsq, hsq] at h
  have h' := (MappingTorusCohomology.pullback_homeomorph_bijective (MappingTori.splitting i) r).1 h
  rw [unrolling_pullback_injective i r h']

theorem cohomology_free_N32 (i : Fin 2) (r : ℕ) : Module.Free ℤ (Coh (TopCat.of (Space i)) r) :=
  cohomology_free_N11 i r

theorem cohomology_rank_N32_0 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 0) = 1 :=
  cohomology_rank_N11_0 i

theorem cohomology_rank_N32_1 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 1) = 2 :=
  cohomology_rank_N11_1 i

theorem cohomology_rank_N32_2 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 2) = 2 :=
  cohomology_rank_N11_2 i

theorem cohomology_rank_N32_3 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 3) = 2 :=
  cohomology_rank_N11_3 i

theorem cohomology_rank_N32_4 (i : Fin 2) : Module.finrank ℤ (Coh (TopCat.of (Space i)) 4) = 1 :=
  cohomology_rank_N11_4 i

theorem cohomology_vanishing_N32 (i : Fin 2) (r : ℕ) (hr : 4 < r) : Subsingleton (Coh (TopCat.of (Space i)) r) :=
  cohomology_vanishing_N11 i r hr

theorem coverPullback_injective_cellular (i : Fin 2) (r : ℕ) : Function.Injective (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i r) :=
  coverPullback_injective_manifold i r

end Center.Native.FinitePoint.Cohomology

/-! ## The two invariant subtori -/

namespace Center.Native.FinitePoint.Wang

/-- The coefficient `kᵢ` of `α` in `ηᵢ`. -/
def k (i : Fin 2) : ℤ := if i = 0 then 2 else 1

/-- The coefficient `dᵢ` of `z` in `ηᵢ`. -/
def d (i : Fin 2) : ℤ := if i = 0 then 3 else 2

/-- The index `eᵢ = mᵢ / dᵢ`. -/
def e (i : Fin 2) : ℤ := if i = 0 then 1 else 2

theorem order_eq_de (i : Fin 2) : (order i : ℤ) = d i * e i := by
  fin_cases i <;> decide

/-- `α`. -/
def alphaFibre : Coh (torus 3) 1 := characterClass 3 ![1,0,0]

/-- `β`. -/
def betaFibre : Coh (torus 3) 1 := characterClass 3 ![0,1,0]

/-- `z`. -/
def zFibre : Coh (torus 3) 1 := characterClass 3 ![0,0,1]

/-- `ηᵢ`. -/
def etaFibre (i : Fin 2) : Coh (torus 3) 1 := characterClass 3 (Lattice.etaKernel i)

/-- `a = α ∪ β`. -/
def aFibre : Coh (torus 3) 2 := cup (torus 3) 1 1 alphaFibre betaFibre

/-- `θ = a ∪ z`. -/
def thetaFibre : Coh (torus 3) 3 := cup (torus 3) 2 1 aFibre zFibre

/-- The axis `Z₀ = {(0, 0, z)}`. -/
def axis : torus 1 ⟶ torus 3 := torusMap !![0;0;1]

theorem torusMap_comp_apply {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin r) ℤ)
    (x : Fin r → AddCircle (1 : ℝ)) : torusMap A (torusMap B x) = torusMap (A * B) x := by
  change PeriodTorusHigherHomology.torusMatrixMap A (PeriodTorusHigherHomology.torusMatrixMap B x) =
    PeriodTorusHigherHomology.torusMatrixMap (A * B) x
  rw [PeriodTorusHigherHomology.torusMatrixMap_mul]
  rfl

theorem axis_fixed (i : Fin 2) (x : torus 1) : MappingTori.monodromy i (axis x) = axis x := by
  rw [MappingTori.monodromy_apply]
  change torusMap (Lattice.kernelMatrix i) (torusMap !![0;0;1] x) = torusMap !![0;0;1] x
  rw [torusMap_comp_apply]
  have hM : Lattice.kernelMatrix i * (!![0;0;1] : Matrix (Fin 3) (Fin 1) ℤ) = !![0;0;1] := by
    fin_cases i <;> decide
  rw [hM]

theorem axis_restrictions (i : Fin 2) : pullback axis 2 aFibre = 0 ∧
    pullback axis 1 (etaFibre i) = d i • characterClass 1 ![1] := by
  refine ⟨@Subsingleton.elim _ (torusCoh_subsingleton 1 2 (by norm_num)) _ _, ?_⟩
  rw [etaFibre, axis, characterClass_natural, ← map_zsmul]
  congr 1
  fin_cases i <;> decide

/-- The columns `bᵢ = (1, -kᵢ, 0)`, `cᵢ = (0, dᵢ, -1)` of the kernel lattice of `ηᵢ`. -/
def planeMatrix (i : Fin 2) : Matrix (Fin 3) (Fin 2) ℤ :=
    !![1,0; -(k i),d i; 0,-1]

/-- The subtorus `Zᵢ = ker ηᵢ`, parametrized by `bᵢ, cᵢ`. -/
def plane (i : Fin 2) : torus 2 ⟶ torus 3 := torusMap (planeMatrix i)

theorem plane_apply (i : Fin 2) (x : torus 2) :
    plane i x = ![x 0, -(k i) • x 0 + d i • x 1, -x 1] := by
  funext j
  change ∑ l, planeMatrix i j l • x l = _
  fin_cases j <;> simp [planeMatrix, Fin.sum_univ_succ]

theorem character_eta_apply (i : Fin 2) (x : torus 3) :
    character (Lattice.etaKernel i) x = d i • x 2 + k i • x 0 + x 1 := by
  change ∑ j, Lattice.etaKernel i j • x j = _
  fin_cases i <;> simp [Lattice.etaKernel, d, k, Fin.sum_univ_succ] <;> abel

/-- The coordinates `x ↦ (x₀, -x₂)` on the plane. -/
def planeCoordinates : Matrix (Fin 2) (Fin 3) ℤ := !![1,0,0; 0,0,-1]

theorem plane_character (i : Fin 2) (x : torus 2) :
    character (Lattice.etaKernel i) (plane i x) = 0 := by
  rw [character_eta_apply, plane_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, neg_smul, smul_neg]
  abel

/-- The plane is the kernel of `ηᵢ`. -/
def planeKernel (i : Fin 2) : torus 2 ≃ₜ {x : torus 3 | character (Lattice.etaKernel i) x = 0} where
  toFun x := ⟨plane i x, plane_character i x⟩
  invFun x := torusMap planeCoordinates x.1
  left_inv x := by
    change torusMap planeCoordinates (torusMap (planeMatrix i) x) = x
    rw [torusMap_comp_apply]
    have : planeCoordinates * planeMatrix i = 1 := by fin_cases i <;> decide
    rw [this, AffineCyclicQuotient.torusMap_one_apply]
  right_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change character (Lattice.etaKernel i) x = 0 at hx
    rw [character_eta_apply] at hx
    have h1 : x 1 = -(d i • x 2 + k i • x 0) := eq_neg_of_add_eq_zero_right hx
    change plane i (torusMap planeCoordinates x) = x
    rw [plane_apply]
    have hy : torusMap planeCoordinates x = ![x 0, -x 2] := by
      funext j
      change ∑ l, planeCoordinates j l • x l = _
      fin_cases j <;> simp [planeCoordinates, Fin.sum_univ_succ]
    rw [hy]
    funext j
    fin_cases j
    · rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_neg, neg_smul]
      change -(k i • x 0) + -(d i • x 2) = x 1
      rw [h1]
      abel
    · simp
  continuous_toFun := ((plane i).hom.continuous).subtype_mk _
  continuous_invFun := (torusMap planeCoordinates).hom.continuous.comp continuous_subtype_val

theorem planeKernel_val (i : Fin 2) (x : torus 2) : (planeKernel i x).val = plane i x :=
  rfl

/-- The action `Bᵢ|_{Zᵢ}` in the basis `bᵢ, cᵢ`. -/
def planeAction (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
    if i = 0 then !![-2,3;-1,1] else !![1,-2;1,-1]

/-- The inverse of `planeAction`. -/
def planeActionInv (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
    if i = 0 then !![1,-3;1,-2] else !![-1,2;-1,1]

/-- The monodromy of the plane. -/
def planeMonodromy (i : Fin 2) : torus 2 ≃ₜ torus 2 where
  toFun := torusMap (planeAction i)
  invFun := torusMap (planeActionInv i)
  left_inv x := by
    rw [torusMap_comp_apply]
    have : planeActionInv i * planeAction i = 1 := by fin_cases i <;> decide
    rw [this, AffineCyclicQuotient.torusMap_one_apply]
  right_inv x := by
    rw [torusMap_comp_apply]
    have : planeAction i * planeActionInv i = 1 := by fin_cases i <;> decide
    rw [this, AffineCyclicQuotient.torusMap_one_apply]
  continuous_toFun := (torusMap (planeAction i)).hom.continuous
  continuous_invFun := (torusMap (planeActionInv i)).hom.continuous

theorem planeMonodromy_apply (i : Fin 2) (x : torus 2) : planeMonodromy i x = torusMap (planeAction i) x :=
  rfl

theorem plane_intertwines (i : Fin 2) (x : torus 2) :
    plane i (planeMonodromy i x) = MappingTori.monodromy i (plane i x) := by
  rw [MappingTori.monodromy_apply, planeMonodromy_apply]
  change torusMap (planeMatrix i) (torusMap (planeAction i) x) =
    torusMap (Lattice.kernelMatrix i) (torusMap (planeMatrix i) x)
  rw [torusMap_comp_apply, torusMap_comp_apply]
  have hM : planeMatrix i * planeAction i = Lattice.kernelMatrix i * planeMatrix i := by
    fin_cases i <;> decide
  rw [hM]

theorem planeMonodromy_pow_apply (i : Fin 2) (n : ℕ) (x : torus 2) :
    (planeMonodromy i ^ n) x = torusMap (planeAction i ^ n) x := by
  induction n generalizing x with
  | zero => rw [pow_zero, pow_zero, Homeomorph.one_apply, AffineCyclicQuotient.torusMap_one_apply]
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, planeMonodromy_apply, torusMap_comp_apply, ← pow_succ']

theorem plane_period (i : Fin 2) : planeMonodromy i ^ order i = 1 := by
  ext x
  rw [planeMonodromy_pow_apply]
  have : planeAction i ^ order i = 1 := by fin_cases i <;> decide
  rw [this, AffineCyclicQuotient.torusMap_one_apply, Homeomorph.one_apply]

theorem plane_det (i : Fin 2) : (planeAction i).det = 1 := by
  fin_cases i <;> decide

theorem plane_restrictions (i : Fin 2) :
    pullback (plane i) 1 alphaFibre = characterClass 2 ![1,0] ∧
    pullback (plane i) 1 betaFibre = -(k i) • characterClass 2 ![1,0] + d i • characterClass 2 ![0,1] ∧
    pullback (plane i) 1 zFibre = -characterClass 2 ![0,1] ∧
    pullback (plane i) 2 aFibre = d i • cup (torus 2) 1 1 (characterClass 2 ![1,0]) (characterClass 2 ![0,1]) ∧
    pullback (plane i) 3 thetaFibre = 0 := by
  have hα : pullback (plane i) 1 alphaFibre = characterClass 2 ![1,0] := by
    rw [alphaFibre, plane, characterClass_natural]
    congr 1
    fin_cases i <;> decide
  have hβ : pullback (plane i) 1 betaFibre =
      -(k i) • characterClass 2 ![1,0] + d i • characterClass 2 ![0,1] := by
    rw [betaFibre, plane, characterClass_natural, ← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    fin_cases i <;> decide
  refine ⟨hα, hβ, ?_, ?_, @Subsingleton.elim _ (torusCoh_subsingleton 2 3 (by norm_num)) _ _⟩
  · rw [zFibre, plane, characterClass_natural, ← map_neg]
    congr 1
    fin_cases i <;> decide
  · rw [aFibre]
    refine (pullback_cup (plane i) 1 1 alphaFibre betaFibre).trans ?_
    rw [hα, hβ, map_add, map_zsmul, map_zsmul, characterClass_sq, smul_zero, zero_add]

end Center.Native.FinitePoint.Wang
