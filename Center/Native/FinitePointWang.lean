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

/-! ## The product-coordinate images -/

namespace Center.Native.FinitePoint.Wang

/-- `𝕋 × T³`. -/
abbrev product := MappingTorusCohomology.circleProduct (torus 3)

/-- `pr^* : H^r(T³) → H^r(𝕋 × T³)`. -/
def horizontal (r : ℕ) : Coh (torus 3) r →ₗ[ℤ] Coh product r := pullback (TopCat.ofHom ContinuousMap.snd) r

/-- The unrolling pullback `pᵢ^*`. -/
def cover (i : Fin 2) (r : ℕ) : Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) r →ₗ[ℤ] Coh product r :=
    pullback (TopCat.ofHom (MappingTori.unrolling i)) r

/-! ### The fibre classes in the coordinate bases -/

theorem basisOne_repr_characterClass (v : Fin 3 → ℤ) (j : Fin 3) :
    Cohomology.basisOne.repr (characterClass 3 v) j = v j := by
  rw [Cohomology.basisOne, Module.Basis.map_repr, LinearEquiv.trans_apply, Pi.basisFun_repr,
    ← characterClassEquiv_apply, LinearEquiv.symm_apply_apply]

theorem basisOne_equivFun_characterClass (v : Fin 3 → ℤ) :
    Cohomology.basisOne.equivFun (characterClass 3 v) = v := by
  funext j
  rw [Module.Basis.equivFun_apply, basisOne_repr_characterClass]

theorem characterClass_surjective_three (x : Coh (torus 3) 1) : ∃ v, x = characterClass 3 v :=
  ⟨(characterClassEquiv 3).symm x, by rw [← characterClassEquiv_apply, LinearEquiv.apply_symm_apply]⟩

theorem mem_ker_sub_iff {V : Type} [AddCommGroup V] {k : ℕ} (b : Module.Basis (Fin k) ℤ V)
    (φ : V →ₗ[ℤ] V) (M : Matrix (Fin k) (Fin k) ℤ) (hM : LinearMap.toMatrix b b φ = M) (x : V) :
    (φ - LinearMap.id : V →ₗ[ℤ] V) x = 0 ↔ Matrix.toLin' (M - 1) (b.equivFun x) = 0 := by
  rw [basis_conj_sub b φ M hM]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact b.equivFun.injective (h.trans (map_zero _).symm)

theorem mem_invariants_iff (i : Fin 2) (r : ℕ) (x : Coh (torus 3) r) :
    x ∈ MappingTorusCohomology.invariants (MappingTori.monodromy i) r ↔
      (pullback (torusMap (Lattice.kernelMatrix i)) r - LinearMap.id : Coh (torus 3) r →ₗ[ℤ] Coh (torus 3) r) x = 0 := by
  rw [MappingTorusCohomology.invariants, LinearMap.mem_ker, difference_monodromy]

theorem aFibre_eq : aFibre = Cohomology.basisTwo 0 := by
  rw [aFibre, alphaFibre, betaFibre, Cohomology.basisTwo_apply, basisOne_eq, basisOne_eq]
  have hv0 : (![1,0,0] : Fin 3 → ℤ) = Pi.single 0 1 := by decide
  have hv1 : (![0,1,0] : Fin 3 → ℤ) = Pi.single 1 1 := by decide
  rw [hv0, hv1]
  rfl

theorem thetaFibre_eq : thetaFibre = Cohomology.basisThree 0 := by
  rw [thetaFibre, Cohomology.basisThree_apply, ← aFibre_eq, zFibre, basisOne_eq]
  have hv2 : (![0,0,1] : Fin 3 → ℤ) = Pi.single 2 1 := by decide
  rw [hv2]

theorem one_eq_basisZero : (GradedMonoid.GOne.one : Coh (torus 3) 0) = Cohomology.basisZero 0 :=
  (Cohomology.basisZero_apply 0).symm

theorem single_basis_span {V : Type} [AddCommGroup V] (b : Module.Basis (Fin 1) ℤ V) (x : V) :
    x = b.repr x 0 • b 0 := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Fin.sum_univ_one]

/-- On `H^0(T³)` and `H^3(T³)` the monodromy acts trivially. -/
theorem pullback_trivial (i : Fin 2) (r : ℕ) (hr : r = 0 ∨ r = 3) :
    pullback (torusMap (Lattice.kernelMatrix i)) r = LinearMap.id := by
  rcases hr with rfl | rfl
  · apply (LinearMap.toMatrix Cohomology.basisZero Cohomology.basisZero).injective
    rw [Cohomology.action_zero, LinearMap.toMatrix_id]
  · apply (LinearMap.toMatrix Cohomology.basisThree Cohomology.basisThree).injective
    rw [Cohomology.action_three, LinearMap.toMatrix_id]

theorem norm_trivial (i : Fin 2) (r : ℕ) (hr : r = 0 ∨ r = 3) (x : Coh (torus 3) r) :
    MappingTorusCohomology.norm (pullback (TopCat.ofHom ((MappingTori.monodromy i :
      Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3) : C(Center.Native.Torus 3, Center.Native.Torus 3))) r)
      (order i) x = (order i : ℤ) • x := by
  rw [MappingTorusCohomology.norm, CyclicIntegralAlgebra.powerNorm, pullback_monodromy,
    pullback_trivial i r hr, LinearMap.sum_apply]
  have hid : ∀ j : ℕ, ((LinearMap.id : Coh (torus 3) r →ₗ[ℤ] Coh (torus 3) r) ^ j) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Module.End.mul_apply, LinearMap.id_apply, ih]
  simp_rw [hid]
  rw [Finset.sum_const, Finset.card_range, natCast_zsmul]

/-- The monodromy pullback on `H^r(T³)`. -/
abbrev monodromyPullback (i : Fin 2) (r : ℕ) : Coh (TopCat.of (Center.Native.Torus 3)) r →ₗ[ℤ]
    Coh (TopCat.of (Center.Native.Torus 3)) r :=
  pullback (TopCat.ofHom ((MappingTori.monodromy i : Center.Native.Torus 3 ≃ₜ Center.Native.Torus 3) :
    C(Center.Native.Torus 3, Center.Native.Torus 3))) r

theorem mem_invariants_one (i : Fin 2) (x : Coh (torus 3) 1) :
    x ∈ MappingTorusCohomology.invariants (MappingTori.monodromy i) 1 ↔ ∃ c : ℤ, x = c • etaFibre i := by
  rw [mem_invariants_iff, mem_ker_sub_iff Cohomology.basisOne _ _ (Cohomology.action_one i),
    ← LinearMap.mem_ker, Lattice.kernel_exteriorOne, Submodule.mem_span_singleton]
  obtain ⟨v, rfl⟩ := characterClass_surjective_three x
  rw [basisOne_equivFun_characterClass]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [etaFibre, ← map_zsmul, hc]⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply (characterClassEquiv 3).injective
    rw [map_zsmul, characterClassEquiv_apply, characterClassEquiv_apply, hc, etaFibre]

theorem mem_invariants_two (i : Fin 2) (x : Coh (torus 3) 2) :
    x ∈ MappingTorusCohomology.invariants (MappingTori.monodromy i) 2 ↔ ∃ c : ℤ, x = c • aFibre := by
  rw [mem_invariants_iff, mem_ker_sub_iff Cohomology.basisTwo _ _ (Cohomology.action_two i),
    ← LinearMap.mem_ker, Lattice.kernel_exteriorTwo, Submodule.mem_span_singleton, aFibre_eq]
  have hb : Cohomology.basisTwo.equivFun (Cohomology.basisTwo 0) = ![1,0,0] := by
    funext j
    rw [Module.Basis.equivFun_self]
    fin_cases j <;> rfl
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Cohomology.basisTwo.equivFun.injective ?_⟩
    rw [map_zsmul, hb, hc]
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [map_zsmul, hb]⟩

theorem every_zero (x : Coh (torus 3) 0) : ∃ c : ℤ, x = c • (GradedMonoid.GOne.one : Coh (torus 3) 0) :=
  ⟨_, (single_basis_span Cohomology.basisZero x).trans (by rw [one_eq_basisZero])⟩

theorem every_three (x : Coh (torus 3) 3) : ∃ c : ℤ, x = c • thetaFibre :=
  ⟨_, (single_basis_span Cohomology.basisThree x).trans (by rw [thetaFibre_eq])⟩

theorem norm_one_eq (i : Fin 2) (v : Fin 3 → ℤ) :
    MappingTorusCohomology.norm (monodromyPullback i 1) (order i) (characterClass 3 v) =
      (e i * v 2) • etaFibre i := by
  rw [MappingTorusCohomology.norm, CyclicIntegralAlgebra.powerNorm, monodromyPullback,
    pullback_monodromy, LinearMap.sum_apply]
  simp_rw [pullback_pow_characterClass, kernelMatrix_transpose]
  rw [← map_sum, ← Matrix.sum_mulVec, etaFibre, ← map_zsmul]
  congr 1
  match i with
  | 0 =>
    rw [Lattice.norm_1_1]
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, Lattice.etaKernel] <;> ring
  | 1 =>
    rw [Lattice.norm_2_1]
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, Lattice.etaKernel]
    all_goals ring

theorem range_norm_one (i : Fin 2) (w : Coh (torus 3) 1) :
    w ∈ LinearMap.range (MappingTorusCohomology.norm (monodromyPullback i 1) (order i)) ↔
      ∃ c : ℤ, w = c • (e i • etaFibre i) := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := characterClass_surjective_three x
    exact ⟨v 2, by rw [norm_one_eq, smul_smul, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨characterClass 3 ![0,0,c], ?_⟩
    rw [norm_one_eq, smul_smul, mul_comm]
    rfl

theorem norm_trivial_eq (i : Fin 2) (r : ℕ) (hr : r = 0 ∨ r = 3) (x : Coh (torus 3) r) :
    MappingTorusCohomology.norm (monodromyPullback i r) (order i) x = (order i : ℤ) • x :=
  norm_trivial i r hr x

theorem equivFun_norm_two (i : Fin 2) (x : Coh (torus 3) 2) :
    Cohomology.basisTwo.equivFun (MappingTorusCohomology.norm (monodromyPullback i 2) (order i) x) =
      (∑ j ∈ Finset.range (order i), Lattice.exteriorTwo i ^ j) *ᵥ Cohomology.basisTwo.equivFun x := by
  have hN : LinearMap.toMatrix Cohomology.basisTwo Cohomology.basisTwo
      (MappingTorusCohomology.norm (monodromyPullback i 2) (order i)) =
      ∑ j ∈ Finset.range (order i), Lattice.exteriorTwo i ^ j := by
    rw [MappingTorusCohomology.norm, CyclicIntegralAlgebra.powerNorm, monodromyPullback,
      pullback_monodromy, map_sum]
    exact Finset.sum_congr rfl fun j _ => pullback_pow_toMatrix i j
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr Cohomology.basisTwo Cohomology.basisTwo, hN]

theorem equivFun_aFibre (c : ℤ) :
    Cohomology.basisTwo.equivFun (c • aFibre) = ![c, 0, 0] := by
  rw [map_zsmul, aFibre_eq]
  funext j
  rw [Pi.smul_apply, Module.Basis.equivFun_self]
  fin_cases j <;> simp

theorem range_norm_two (i : Fin 2) (w : Coh (torus 3) 2) :
    w ∈ LinearMap.range (MappingTorusCohomology.norm (monodromyPullback i 2) (order i)) ↔
      ∃ c : ℤ, w = c • (e i • aFibre) := by
  constructor
  · rintro ⟨x, rfl⟩
    set u := Cohomology.basisTwo.equivFun x
    refine ⟨if i = 0 then 3 * u 0 - u 1 + 2 * u 2 else 2 * u 0 - u 1 + u 2, ?_⟩
    apply Cohomology.basisTwo.equivFun.injective
    rw [equivFun_norm_two, smul_smul, equivFun_aFibre]
    match i with
    | 0 =>
      rw [Lattice.norm_1_2]
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, u]
      all_goals ring
    | 1 =>
      rw [Lattice.norm_2_2]
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e, u]
      all_goals ring
  · rintro ⟨c, rfl⟩
    refine ⟨-(c • Cohomology.basisTwo 1), ?_⟩
    apply Cohomology.basisTwo.equivFun.injective
    rw [equivFun_norm_two, smul_smul, equivFun_aFibre, map_neg, map_zsmul]
    have hb1 : Cohomology.basisTwo.equivFun (Cohomology.basisTwo 1) = ![0, 1, 0] := by
      funext j
      rw [Module.Basis.equivFun_self]
      fin_cases j <;> rfl
    rw [hb1]
    match i with
    | 0 =>
      rw [Lattice.norm_1_2]
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e]
    | 1 =>
      rw [Lattice.norm_2_2]
      funext j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, e]
      all_goals ring

/-! ### The image of the unrolling from the invariants and the norm -/

open MappingTorusCohomology in
/-- The image of `pᵢ^*` in degree `n + 1`, from the invariants, the norm, and a horizontal class
without offset. -/
theorem range_unrolling_eq_span (i : Fin 2) (n : ℕ) (xh : Coh (TopCat.of (Center.Native.Torus 3)) (n + 1))
    (g : Coh (TopCat.of (Center.Native.Torus 3)) n)
    (hK : ∀ x, x ∈ invariants (MappingTori.monodromy i) (n + 1) → ∃ c : ℤ, x = c • xh)
    (hV : ∀ w, w ∈ LinearMap.range (MappingTorusCohomology.norm (monodromyPullback i n) (order i)) ↔
      ∃ c : ℤ, w = c • g)
    (hoff : (xh, 0) ∈ productImage (MappingTori.monodromy i) (order i) (order_pos i)
      (monodromy_period i) n) :
    LinearMap.range (pullback (TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i)
      (order i) (order_pos i) (monodromy_period i))) (n + 1)) =
      Submodule.span ℤ {pullback (TopCat.ofHom ContinuousMap.snd) (n + 1) xh,
        vertical (Center.Native.Torus 3) n g} := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    set q := productEquiv (Center.Native.Torus 3) n (pullback (TopCat.ofHom
      (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i) (order_pos i)
        (monodromy_period i))) (n + 1) z) with hq
    have hmem : q ∈ productImage (MappingTori.monodromy i) (order i) (order_pos i)
        (monodromy_period i) n := ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := hK _ (image_invariants _ _ _ _ n hmem).1
    have h2 : ((0 : Coh (TopCat.of (Center.Native.Torus 3)) (n + 1)), q.2) ∈
        productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) n := by
      have := Submodule.sub_mem _ hmem (Submodule.smul_mem _ c hoff)
      convert this using 1
      ext
      · simp [hc]
      · simp
    obtain ⟨c', hc'⟩ := (hV _).mp ((image_vertical _ _ _ _ n q.2).mp h2)
    have hz : pullback (TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i)
        (order i) (order_pos i) (monodromy_period i))) (n + 1) z =
        (productEquiv (Center.Native.Torus 3) n).symm (q.1, q.2) := by
      rw [Prod.mk.eta, hq, LinearEquiv.symm_apply_apply]
    rw [hz, productEquiv_symm, hc, hc', map_zsmul, map_zsmul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · obtain ⟨z, hz⟩ := hoff
      refine ⟨z, ?_⟩
      have := congrArg (productEquiv (Center.Native.Torus 3) n).symm hz
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply] at this
      rw [this, productEquiv_symm, map_zero, add_zero]
    · obtain ⟨z, hz⟩ := (image_vertical _ _ _ _ n g).mpr ((hV g).mpr ⟨1, (one_smul _ _).symm⟩)
      refine ⟨z, ?_⟩
      have := congrArg (productEquiv (Center.Native.Torus 3) n).symm hz
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply] at this
      rw [this, productEquiv_symm, map_zero, zero_add]

/-! ### Degree one: the descended character -/

open CochainCocycle SingularCapProduct in
/-- The unit class is a right unit for the cup product. -/
theorem cupProduct_one_right {P : Type} [TopologicalSpace P] (q : ℕ) (h : q + 0 = q)
    (v : Coh (TopCat.of P) q) :
    cupProduct P q 0 q h v (GradedMonoid.GOne.one : Coh (TopCat.of P) 0) = v := by
  obtain ⟨v, rfl⟩ := cocycleClass_surjective _ q v
  change cupProduct P q 0 q h _ (unitClass (TopCat.of P)) = _
  rw [unitClass_representative]
  erw [cupProduct_cocycleClass]
  congr 1
  apply Subtype.ext
  apply MappingTorusCohomology.toCochain_injective
  rw [cupCocycle_val, toCochain_ofCochain]
  apply SingularChains.chainMap_ext
  intro σ
  rw [cupChain_simplexChain, SingularCapProduct.frontFace_top, ContinuousMap.comp_id]
  have h1 : toCochain 0 (mkCocycle _ 0 (unitCochain (TopCat.of P)) (unitCochain_closed _)).1
      (SingularChains.simplexChain P 0 (σ.comp (SingularCapProduct.backFace q 0 q h))) = 1 :=
    unitCochain_simplex (TopCat.of P) _
  rw [h1, mul_one]

theorem vertical_zero_one (c : ℤ) :
    MappingTorusCohomology.vertical (Center.Native.Torus 3) 0
      (c • (GradedMonoid.GOne.one : Coh (TopCat.of (Center.Native.Torus 3)) 0)) =
      c • MappingTorusCohomology.timeClass (torus 3) := by
  rw [map_zsmul, MappingTorusCohomology.vertical_apply]
  congr 1
  have h1 : pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × Center.Native.Torus 3,
      Center.Native.Torus 3))) 0 (GradedMonoid.GOne.one : Coh (TopCat.of (Center.Native.Torus 3)) 0) =
      GradedMonoid.GOne.one := pullback_unitClass _
  rw [h1, cupProduct_one_right]

theorem character_torusMap {n : ℕ} (v : Fin n → ℤ) (L : Matrix (Fin n) (Fin n) ℤ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    character v (torusMap L x) = character (L.transpose *ᵥ v) x := by
  change ∑ j, v j • (∑ l, L j l • x l) = ∑ l, (L.transpose *ᵥ v) l • x l
  simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem character_monodromy (i : Fin 2) (y : Center.Native.Torus 3) :
    character (Lattice.etaKernel i) (MappingTori.monodromy i y) = character (Lattice.etaKernel i) y := by
  rw [MappingTori.monodromy_apply, character_torusMap]
  have hv : (Lattice.kernelMatrix i).transpose *ᵥ Lattice.etaKernel i = Lattice.etaKernel i := by
    fin_cases i <;> decide
  rw [hv]

/-- The character `ηᵢ` descends to the mapping torus: `[s, y] ↦ ηᵢ(y)`. -/
def etaBar (i : Fin 2) : C(MappingTorus.Torus (MappingTori.monodromy i), AddCircle (1 : ℝ)) where
  toFun := Quotient.lift (fun p : ℝ × Center.Native.Torus 3 => character (Lattice.etaKernel i) p.2) (by
    rintro p q ⟨n, rfl⟩
    change _ = character (Lattice.etaKernel i) ((MappingTori.monodromy i ^ (-n)) p.2)
    have h := MappingTorusCohomology.semiconj_zpow (MappingTori.monodromy i)
      (Homeomorph.refl (AddCircle (1 : ℝ))) (character (Lattice.etaKernel i)).hom
      (fun y => character_monodromy i y) (-n) p.2
    rw [h]
    have : (Homeomorph.refl (AddCircle (1 : ℝ))) = 1 := rfl
    rw [this, one_zpow]
    rfl)
  continuous_toFun := Continuous.quotient_lift
    ((character (Lattice.etaKernel i)).hom.continuous.comp continuous_snd) _

theorem etaBar_unrolling (i : Fin 2) :
    (etaBar i).comp (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i)
      (order_pos i) (monodromy_period i)) =
      (character (Lattice.etaKernel i)).hom.comp ContinuousMap.snd := by
  ext ⟨c, y⟩
  induction c using QuotientAddGroup.induction_on with
  | H t => rfl

theorem offset_one (i : Fin 2) :
    (etaFibre i, 0) ∈ MappingTorusCohomology.productImage (MappingTori.monodromy i) (order i)
      (order_pos i) (monodromy_period i) 0 := by
  refine ⟨pullback (TopCat.ofHom (etaBar i)) 1 circleGenerator, ?_⟩
  change MappingTorusCohomology.productEquiv _ 0 (pullback (TopCat.ofHom
    (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i) (order_pos i)
      (monodromy_period i))) 1 (pullback (TopCat.ofHom (etaBar i)) 1 circleGenerator)) = _
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  have hc : TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i)
      (order_pos i) (monodromy_period i)) ≫ TopCat.ofHom (etaBar i) =
      TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × Center.Native.Torus 3,
        Center.Native.Torus 3)) ≫ character (Lattice.etaKernel i) := by
    rw [← TopCat.ofHom_comp, etaBar_unrolling]
    rfl
  rw [hc, SingularIntegralCohomology.pullback_comp, LinearMap.comp_apply, ← characterClass_apply]
  apply (MappingTorusCohomology.productEquiv _ 0).symm.injective
  rw [LinearEquiv.symm_apply_apply, MappingTorusCohomology.productEquiv_symm, map_zero, add_zero]
  rfl

/-! ### Restriction to the invariant subtori -/

section Restriction

variable {Y : Type} [TopologicalSpace Y]

theorem pullback_prodMap_snd (h : C(Y, Center.Native.Torus 3)) (r : ℕ)
    (x : Coh (TopCat.of (Center.Native.Torus 3)) r) :
    pullback (TopCat.ofHom ((ContinuousMap.id MappingTorus.Circle).prodMap h)) r
      (pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × Center.Native.Torus 3,
        Center.Native.Torus 3))) r x) =
      pullback (TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × Y, Y))) r
        (pullback (TopCat.ofHom h) r x) := by
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp, ← LinearMap.comp_apply,
    ← SingularIntegralCohomology.pullback_comp]
  rfl

theorem pullback_prodMap_vertical (h : C(Y, Center.Native.Torus 3)) (n : ℕ)
    (v : Coh (TopCat.of (Center.Native.Torus 3)) n) :
    pullback (TopCat.ofHom ((ContinuousMap.id MappingTorus.Circle).prodMap h)) (n + 1)
      (MappingTorusCohomology.vertical (Center.Native.Torus 3) n v) =
      MappingTorusCohomology.vertical Y n (pullback (TopCat.ofHom h) n v) := by
  rw [MappingTorusCohomology.vertical_apply, MappingTorusCohomology.vertical_apply,
    MappingTorusCohomology.pullback_cupProduct, pullback_prodMap_snd]
  congr 1
  rw [MappingTorusCohomology.timeClass, MappingTorusCohomology.timeClass, ← LinearMap.comp_apply,
    ← SingularIntegralCohomology.pullback_comp]
  rfl

/-- Restriction to an invariant subtorus maps the unrolling image into the unrolling image. -/
theorem restrict_mem_range (i : Fin 2) (f' : Y ≃ₜ Y) (h : C(Y, Center.Native.Torus 3))
    (he : ∀ y, h (f' y) = MappingTori.monodromy i (h y)) (hf' : f' ^ order i = 1) (r : ℕ)
    (z : Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) r) :
    pullback (TopCat.ofHom ((ContinuousMap.id MappingTorus.Circle).prodMap h)) r
      (pullback (TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i)
        (order_pos i) (monodromy_period i))) r z) ∈
      LinearMap.range (pullback (TopCat.ofHom (MappingTorusCohomology.unrolling f' (order i)
        (order_pos i) hf')) r) := by
  refine ⟨pullback (TopCat.ofHom (MappingTorusCohomology.map f' (MappingTori.monodromy i) h he)) r z, ?_⟩
  rw [← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp, ← LinearMap.comp_apply,
    ← SingularIntegralCohomology.pullback_comp]
  congr 2
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, MappingTorusCohomology.unrolling_natural]

end Restriction

theorem orderedCup_one (n : ℕ) (v : Fin 1 → (Fin n → ℤ)) :
    orderedCup n 1 v = characterClass n (v 0) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus n) k) 1
  rw [orderedCup_total]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]

theorem orderedCup_one_single :
    orderedCup 1 1 (fun j => Pi.single j 1) = characterClass 1 ![1] := by
  rw [orderedCup_one]
  congr 1
  decide

theorem orderedCup_two_single :
    orderedCup 2 2 (fun j => Pi.single j 1) =
      cup (torus 2) 1 1 (characterClass 2 ![1,0]) (characterClass 2 ![0,1]) := by
  rw [orderedCup_two]
  have h0 : (Pi.single 0 1 : Fin 2 → ℤ) = ![1,0] := by decide
  have h1 : (Pi.single 1 1 : Fin 2 → ℤ) = ![0,1] := by decide
  rw [h0, h1]

theorem orderedCup_three_single :
    orderedCup 3 3 (fun j => Pi.single j 1) = thetaFibre := by
  rw [orderedCup_three, thetaFibre, aFibre, alphaFibre, betaFibre, zFibre]
  have h0 : (Pi.single 0 1 : Fin 3 → ℤ) = ![1,0,0] := by decide
  have h1 : (Pi.single 1 1 : Fin 3 → ℤ) = ![0,1,0] := by decide
  have h2 : (Pi.single 2 1 : Fin 3 → ℤ) = ![0,0,1] := by decide
  rw [h0, h1, h2]

theorem refl_pow (Z : Type) [TopologicalSpace Z] (m : ℕ) : (Homeomorph.refl Z) ^ m = 1 := by
  have : Homeomorph.refl Z = 1 := rfl
  rw [this, one_pow]

/-! ### Removing the offsets in degrees two and three -/

open MappingTorusCohomology in
theorem lift_decomposition (i : Fin 2) (n : ℕ)
    (q : Coh (TopCat.of (Center.Native.Torus 3)) (n + 1) × Coh (TopCat.of (Center.Native.Torus 3)) n)
    (hq : q ∈ productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) n) :
    ∃ z, pullback (TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i) (order i)
      (order_pos i) (monodromy_period i))) (n + 1) z =
      pullback (TopCat.ofHom ContinuousMap.snd) (n + 1) q.1 + vertical (Center.Native.Torus 3) n q.2 := by
  obtain ⟨z, hz⟩ := hq
  refine ⟨z, ?_⟩
  rw [← productEquiv_symm]
  apply (productEquiv (Center.Native.Torus 3) n).injective
  rw [LinearEquiv.apply_symm_apply]
  exact hz

theorem characterClass_one_smul_injective (a b : ℤ)
    (h : a • characterClass 1 ![1] = b • characterClass 1 ![1]) : a = b := by
  rw [← map_zsmul, ← map_zsmul, ← characterClassEquiv_apply, ← characterClassEquiv_apply] at h
  have := congrFun ((characterClassEquiv 1).injective h) 0
  simpa using this

theorem topCup_two_smul_injective (a b : ℤ)
    (h : a • cup (torus 2) 1 1 (characterClass 2 ![1,0]) (characterClass 2 ![0,1]) =
      b • cup (torus 2) 1 1 (characterClass 2 ![1,0]) (characterClass 2 ![0,1])) : a = b := by
  rw [← orderedCup_two_single, ← MappingTorusCohomology.topClass] at h
  have hb : MappingTorusCohomology.topClass 2 =
      coordinateCohomologyBasis 2 2 ((OrderIso.refl (Fin 2)).toOrderEmbedding) := by
    rw [coordinateCohomologyBasis_apply]
    rfl
  rw [hb] at h
  have := congrArg (fun x => (coordinateCohomologyBasis 2 2).repr x ((OrderIso.refl (Fin 2)).toOrderEmbedding)) h
  simpa using this

theorem d_pos (i : Fin 2) : 0 < d i := by fin_cases i <;> decide

open MappingTorusCohomology in
theorem offset_two (i : Fin 2) :
    (aFibre, 0) ∈ productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 1 := by
  have ha : aFibre ∈ invariants (MappingTori.monodromy i) 2 :=
    (mem_invariants_two i _).mpr ⟨1, (one_smul _ _).symm⟩
  rw [← image_horizontal (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 1] at ha
  obtain ⟨q, hq, hq1⟩ := ha
  obtain ⟨c, hc⟩ := (mem_invariants_one i q.2).mp
    (image_invariants _ _ _ _ 1 hq).2
  obtain ⟨z, hz⟩ := lift_decomposition i 1 q hq
  have hJ := restrict_mem_range i (Homeomorph.refl (torus 1)) axis.hom
    (fun y => (axis_fixed i y).symm) (refl_pow _ _) 2 z
  have hq1' : q.1 = aFibre := hq1
  rw [hz, map_add, pullback_prodMap_snd, pullback_prodMap_vertical, TopCat.ofHom_hom, hq1', hc,
    (axis_restrictions i).1, map_zero, zero_add, map_zsmul, (axis_restrictions i).2,
    top_unrolling 1 one_pos 1 (Homeomorph.refl _)
      (fun x => (AffineCyclicQuotient.torusMap_one_apply x).symm) Matrix.det_one (order i)
      (order_pos i) (refl_pow _ _), Submodule.mem_span_singleton, orderedCup_one_single] at hJ
  obtain ⟨k', hk'⟩ := hJ
  rw [← map_zsmul, ← map_zsmul, smul_smul, smul_smul] at hk'
  have hkc : k' * (order i : ℤ) = c * d i :=
    characterClass_one_smul_injective _ _ (vertical_injective 1 hk')
  have hce : c = k' * e i := by
    rw [order_eq_de] at hkc
    have hd := (d_pos i).ne'
    have : (k' * e i) * d i = c * d i := by rw [← hkc]; ring
    exact (mul_right_cancel₀ hd this).symm
  have hv : ((0 : Coh (TopCat.of (Center.Native.Torus 3)) 2), c • etaFibre i) ∈
      productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 1 :=
    (image_vertical _ _ _ _ 1 _).mpr ((range_norm_one i _).mpr ⟨k', by rw [hce, mul_smul]⟩)
  have := Submodule.sub_mem _ hq hv
  convert this using 1
  ext
  · simp [hq1']
  · simp [hc]

theorem theta_invariant (i : Fin 2) :
    thetaFibre ∈ MappingTorusCohomology.invariants (MappingTori.monodromy i) 3 := by
  rw [mem_invariants_iff, LinearMap.sub_apply, pullback_trivial i 3 (Or.inr rfl), sub_self]

open MappingTorusCohomology in
theorem offset_three (i : Fin 2) :
    (thetaFibre, 0) ∈ productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 2 := by
  have ha := theta_invariant i
  rw [← image_horizontal (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 2] at ha
  obtain ⟨q, hq, hq1⟩ := ha
  obtain ⟨c, hc⟩ := (mem_invariants_two i q.2).mp (image_invariants _ _ _ _ 2 hq).2
  obtain ⟨z, hz⟩ := lift_decomposition i 2 q hq
  have hJ := restrict_mem_range i (planeMonodromy i) (plane i).hom
    (fun y => plane_intertwines i y) (plane_period i) 3 z
  have hq1' : q.1 = thetaFibre := hq1
  rw [hz, map_add, pullback_prodMap_snd, pullback_prodMap_vertical, TopCat.ofHom_hom, hq1', hc,
    (plane_restrictions i).2.2.2.2, map_zero, zero_add, map_zsmul, (plane_restrictions i).2.2.2.1,
    top_unrolling 2 (by norm_num) (planeAction i) (planeMonodromy i) (planeMonodromy_apply i)
      (plane_det i) (order i) (order_pos i) (plane_period i), Submodule.mem_span_singleton,
    orderedCup_two_single] at hJ
  obtain ⟨k', hk'⟩ := hJ
  rw [← map_zsmul, ← map_zsmul, smul_smul, smul_smul] at hk'
  have hkc : k' * (order i : ℤ) = c * d i :=
    topCup_two_smul_injective _ _ (vertical_injective 2 hk')
  have hce : c = k' * e i := by
    rw [order_eq_de] at hkc
    have hd := (d_pos i).ne'
    have : (k' * e i) * d i = c * d i := by rw [← hkc]; ring
    exact (mul_right_cancel₀ hd this).symm
  have hv : ((0 : Coh (TopCat.of (Center.Native.Torus 3)) 3), c • aFibre) ∈
      productImage (MappingTori.monodromy i) (order i) (order_pos i) (monodromy_period i) 2 :=
    (image_vertical _ _ _ _ 2 _).mpr ((range_norm_two i _).mpr ⟨k', by rw [hce, mul_smul]⟩)
  have := Submodule.sub_mem _ hq hv
  convert this using 1
  ext
  · simp [hq1']
  · simp [hc]

/-! ### The images -/

theorem cover_eq (i : Fin 2) (r : ℕ) :
    cover i r = pullback (TopCat.ofHom (MappingTorusCohomology.unrolling (MappingTori.monodromy i)
      (order i) (order_pos i) (monodromy_period i))) r := by
  rw [cover, unrolling_eq_wang]

theorem product_image_zero (i : Fin 2) : LinearMap.range (cover i 0) =
    Submodule.span ℤ ({GradedMonoid.GOne.one} : Set (Coh product 0)) := by
  have hone : cover i 0 (GradedMonoid.GOne.one :
      Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) 0) = GradedMonoid.GOne.one :=
    pullback_unitClass _
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨c, hc⟩ := every_zero (MappingTorusCohomology.restriction (MappingTori.monodromy i) 0 z)
    have hz : z = c • (GradedMonoid.GOne.one :
        Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) 0) := by
      apply MappingTorusCohomology.restriction_zero_injective
      rw [hc, map_zsmul]
      congr 1
      exact (pullback_unitClass _).symm
    rw [hz, map_zsmul, hone]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨_, hone⟩

theorem product_image_one (i : Fin 2) : LinearMap.range (cover i 1) =
    Submodule.span ℤ {(order i : ℤ) • MappingTorusCohomology.timeClass (torus 3), horizontal 1 (etaFibre i)} := by
  rw [cover_eq]
  rw [range_unrolling_eq_span i 0 (etaFibre i)
    ((order i : ℤ) • (GradedMonoid.GOne.one : Coh (TopCat.of (Center.Native.Torus 3)) 0))
    (fun x hx => (mem_invariants_one i x).mp hx)
    (fun w => by
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨c, rfl⟩ := every_zero x
        refine ⟨c, ?_⟩
        rw [map_zsmul, norm_trivial_eq i 0 (Or.inl rfl), smul_comm]
      · rintro ⟨c, rfl⟩
        refine ⟨c • GradedMonoid.GOne.one, ?_⟩
        rw [map_zsmul, norm_trivial_eq i 0 (Or.inl rfl), smul_comm])
    (offset_one i), vertical_zero_one, Set.pair_comm]
  rfl

theorem product_image_two (i : Fin 2) : LinearMap.range (cover i 2) =
    Submodule.span ℤ {horizontal 2 aFibre, e i • MappingTorusCohomology.vertical (torus 3) 1 (etaFibre i)} := by
  rw [cover_eq, range_unrolling_eq_span i 1 aFibre (e i • etaFibre i)
    (fun x hx => (mem_invariants_two i x).mp hx) (fun w => range_norm_one i w) (offset_two i),
    map_zsmul]
  rfl

theorem product_image_three (i : Fin 2) : LinearMap.range (cover i 3) =
    Submodule.span ℤ {horizontal 3 thetaFibre, e i • MappingTorusCohomology.vertical (torus 3) 2 aFibre} := by
  rw [cover_eq, range_unrolling_eq_span i 2 thetaFibre (e i • aFibre)
    (fun x _ => every_three x) (fun w => range_norm_two i w) (offset_three i), map_zsmul]
  rfl

theorem kernelMatrix_det (i : Fin 2) : (Lattice.kernelMatrix i).det = 1 := by
  fin_cases i <;> decide

theorem product_image_four (i : Fin 2) : LinearMap.range (cover i 4) =
    Submodule.span ℤ {(order i : ℤ) • MappingTorusCohomology.vertical (torus 3) 3 thetaFibre} := by
  rw [cover_eq, MappingTorusCohomology.top_unrolling 3 (by norm_num) (Lattice.kernelMatrix i)
    (MappingTori.monodromy i) (MappingTori.monodromy_apply i) (kernelMatrix_det i) (order i)
    (order_pos i) (monodromy_period i), orderedCup_three_single]

end Center.Native.FinitePoint.Wang

/-! ## The native marked images -/

namespace Center.Native.FinitePoint.Wang

/-- The rows `1, 2, 3` of the coordinate matrix: the fibre coordinates of the splitting. -/
def fibreRows (i : Fin 2) : Matrix (Fin 3) (Fin 4) ℤ := fun j k => Lattice.coordinateMatrix i j.succ k

theorem splitting_snd (i : Fin 2) :
    TopCat.ofHom ((MappingTori.splitting i : Center.Native.Torus 4 ≃ₜ _) :
      C(Center.Native.Torus 4, MappingTorus.Circle × Center.Native.Torus 3)) ≫
      TopCat.ofHom (ContinuousMap.snd : C(MappingTorus.Circle × Center.Native.Torus 3,
        Center.Native.Torus 3)) = torusMap (fibreRows i) := by
  apply TopCat.ext
  intro x
  change (MappingTori.splitting i x).2 = torusMap (fibreRows i) x
  rw [MappingTori.splitting_coordinates]
  rfl

theorem splitting_fst (i : Fin 2) :
    TopCat.ofHom ((MappingTori.splitting i : Center.Native.Torus 4 ≃ₜ _) :
      C(Center.Native.Torus 4, MappingTorus.Circle × Center.Native.Torus 3)) ≫
      TopCat.ofHom (ContinuousMap.fst : C(MappingTorus.Circle × Center.Native.Torus 3,
        MappingTorus.Circle)) = character (fun k => -Lattice.coordinateMatrix i 0 k) := by
  apply TopCat.ext
  intro x
  change (MappingTori.splitting i x).1 = ∑ k, (-Lattice.coordinateMatrix i 0 k) • x k
  rw [MappingTori.splitting_coordinates]
  simp only [neg_smul, Finset.sum_neg_distrib]

theorem splitting_horizontal (i : Fin 2) (r : ℕ) (x : Coh (torus 3) r) :
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) r (horizontal r x) =
      pullback (torusMap (fibreRows i)) r x := by
  rw [horizontal, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  congr 2
  exact splitting_snd i

theorem gamma_eq_cc : Cohomology.gamma = characterClass 4 ![1,0,0,0] := by
  rw [Cohomology.gamma_eq]
  congr 1
  decide

theorem splitting_time (i : Fin 2) :
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 1
      (MappingTorusCohomology.timeClass (torus 3)) = -(sign i) • Cohomology.gamma := by
  rw [MappingTorusCohomology.timeClass, ← LinearMap.comp_apply,
    ← SingularIntegralCohomology.pullback_comp]
  rw [show TopCat.ofHom (MappingTori.splitting i : C(torus 4,product)) ≫
    TopCat.ofHom (ContinuousMap.fst : C(MappingTorus.Circle × ↑(torus 3), MappingTorus.Circle)) =
      character (fun k => -Lattice.coordinateMatrix i 0 k) from splitting_fst i,
    ← characterClass_apply, gamma_eq_cc, ← map_zsmul]
  congr 1
  fin_cases i <;> decide

theorem fibre_characterClass (i : Fin 2) (v : Fin 3 → ℤ) :
    pullback (torusMap (fibreRows i)) 1 (characterClass 3 v) =
      characterClass 4 ((fibreRows i).transpose *ᵥ v) :=
  characterClass_natural _ _

theorem cc4_combination (c : Fin 4 → ℤ) :
    characterClass 4 c = c 0 • Cohomology.gamma + c 1 • Cohomology.uClass +
      c 2 • Cohomology.wClass + c 3 • Cohomology.delta := by
  rw [Cohomology.gamma_eq, Cohomology.uClass_eq, Cohomology.wClass_eq, Cohomology.delta_eq,
    ← map_zsmul, ← map_zsmul, ← map_zsmul, ← map_zsmul, ← map_add, ← map_add, ← map_add]
  congr 1
  funext k
  fin_cases k <;> simp

theorem splitting_marking (i : Fin 2) :
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 1
      (MappingTorusCohomology.timeClass (torus 3)) = -(sign i) • Cohomology.gamma ∧
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 1 (horizontal 1 (etaFibre i)) = Cohomology.eta i ∧
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 2 (horizontal 2 aFibre) = Cohomology.a i ∧
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 3 (horizontal 3 thetaFibre) = Cohomology.theta i := by
  have hα : pullback (torusMap (fibreRows i)) 1 alphaFibre = Cohomology.alpha i := by
    rw [alphaFibre, fibre_characterClass, cc4_combination, Cohomology.alpha]
    fin_cases i <;> simp [fibreRows, Lattice.coordinateMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> module
  have hβ : pullback (torusMap (fibreRows i)) 1 betaFibre = Cohomology.beta i := by
    rw [betaFibre, fibre_characterClass, cc4_combination, Cohomology.beta]
    fin_cases i <;> simp [fibreRows, Lattice.coordinateMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> module
  have hz : pullback (torusMap (fibreRows i)) 1 zFibre = Cohomology.delta := by
    rw [zFibre, fibre_characterClass, cc4_combination]
    fin_cases i <;> simp [fibreRows, Lattice.coordinateMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ]
  have ha : pullback (torusMap (fibreRows i)) 2 aFibre = Cohomology.a i := by
    rw [aFibre]
    refine (pullback_cup (torusMap (fibreRows i)) 1 1 alphaFibre betaFibre).trans ?_
    rw [hα, hβ]
    rfl
  refine ⟨splitting_time i, ?_, ?_, ?_⟩
  · rw [splitting_horizontal, etaFibre, fibre_characterClass, cc4_combination, Cohomology.eta]
    fin_cases i <;> simp [fibreRows, Lattice.coordinateMatrix, Lattice.etaKernel, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
  · rw [splitting_horizontal, ha]
  · rw [splitting_horizontal, thetaFibre]
    refine (pullback_cup (torusMap (fibreRows i)) 2 1 aFibre zFibre).trans ?_
    rw [ha, hz]
    rfl

end Center.Native.FinitePoint.Wang

namespace Center.Native.FinitePoint.Wang

theorem coverPullback_mappingEquiv (i : Fin 2) (r : ℕ)
    (y : Coh (TopCat.of (MappingTorus.Torus (MappingTori.monodromy i))) r) :
    Cohomology.coverPullback i r (pullback (TopCat.ofHom ((MappingTori.mappingEquiv i :
      Space i ≃ₜ _) : C(Space i, _))) r y) =
      pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) r (cover i r y) := by
  rw [Cohomology.coverPullback, cover, ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp,
    ← LinearMap.comp_apply, ← SingularIntegralCohomology.pullback_comp]
  congr 2
  exact congrArg TopCat.ofHom (MappingTori.cover_square i)

theorem range_coverPullback_splitting (i : Fin 2) (r : ℕ) :
    LinearMap.range (Cohomology.coverPullback i r) =
      (LinearMap.range (cover i r)).map
        (pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) r) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ :=
      (MappingTorusCohomology.pullback_homeomorph_bijective (MappingTori.mappingEquiv i) r).2 x
    rw [coverPullback_mappingEquiv]
    exact ⟨_, ⟨y, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨_, coverPullback_mappingEquiv i r y⟩

theorem splitting_vertical (i : Fin 2) (n : ℕ) (v : Coh (torus 3) n) :
    pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) (n + 1)
      (MappingTorusCohomology.vertical (torus 3) n v) =
      (-(sign i)) • SingularCapProduct.cupProduct (Center.Native.Torus 4) 1 n (n + 1)
        (Nat.add_comm 1 n) Cohomology.gamma (pullback (torusMap (fibreRows i)) n v) := by
  rw [MappingTorusCohomology.vertical_apply, MappingTorusCohomology.pullback_cupProduct]
  change SingularCapProduct.cupProduct (Center.Native.Torus 4) 1 n (n + 1) (Nat.add_comm 1 n)
      (pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) 1
        (MappingTorusCohomology.timeClass (torus 3)))
      (pullback (TopCat.ofHom (MappingTori.splitting i : C(torus 4,product))) n (horizontal n v)) = _
  rw [splitting_time, splitting_horizontal, map_zsmul]
  rfl

theorem span_pair_eq {M : Type} [AddCommGroup M] {a b a' b' : M}
    (h1 : ∃ c d : ℤ, c • a' + d • b' = a) (h2 : ∃ c d : ℤ, c • a' + d • b' = b)
    (h3 : ∃ c d : ℤ, c • a + d • b = a') (h4 : ∃ c d : ℤ, c • a + d • b = b') :
    Submodule.span ℤ {a, b} = Submodule.span ℤ {a', b'} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_span_pair.mpr h1
    · exact Submodule.mem_span_pair.mpr h2
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact Submodule.mem_span_pair.mpr h3
    · exact Submodule.mem_span_pair.mpr h4

end Center.Native.FinitePoint.Wang

namespace Center.Native.FinitePoint.Cohomology

open Center.Native.FinitePoint.Wang

theorem image_0 (i : Fin 2) : LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 0) =
    Submodule.span ℤ ({GradedMonoid.GOne.one} : Set (Coh (torus 4) 0)) := by
  rw [range_coverPullback_splitting, product_image_zero, Submodule.map_span, Set.image_singleton]
  congr 2
  exact pullback_unitClass _

theorem image_1 (i : Fin 2) : LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 1) =
    Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.gamma,_root_.Center.Native.FinitePoint.Cohomology.eta i} : Set (Coh (torus 4) 1)) := by
  rw [range_coverPullback_splitting, product_image_one, Submodule.map_span, Set.image_pair, map_zsmul,
    (splitting_marking i).1, (splitting_marking i).2.1, smul_smul]
  apply span_pair_eq
  · exact ⟨-(sign i), 0, by rw [smul_smul, zero_smul, add_zero]; ring_nf⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-(sign i), 0, by
      rw [smul_smul, zero_smul, add_zero]
      congr 1
      fin_cases i <;> decide⟩
  · exact ⟨0, 1, by simp⟩

theorem cup_eq_cupProduct' (p q : ℕ) (x : Coh (torus 4) p) (y : Coh (torus 4) q) :
    cup (torus 4) p q x y = SingularCapProduct.cupProduct (Center.Native.Torus 4) p q (p + q) rfl x y :=
  rfl

theorem image_2 (i : Fin 2) : LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 2) =
    Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • cup (torus 4) 1 1 _root_.Center.Native.FinitePoint.Cohomology.gamma (_root_.Center.Native.FinitePoint.Cohomology.eta i),
        if i = 0 then _root_.Center.Native.FinitePoint.Cohomology.q else _root_.Center.Native.FinitePoint.Cohomology.q - (3 : ℤ) • cup (torus 4) 1 1 _root_.Center.Native.FinitePoint.Cohomology.gamma (_root_.Center.Native.FinitePoint.Cohomology.eta i)} : Set (Coh (torus 4) 2)) := by
  rw [range_coverPullback_splitting, product_image_two, Submodule.map_span, Set.image_pair, map_zsmul,
    (splitting_marking i).2.2.1, splitting_vertical]
  have hη : pullback (torusMap (fibreRows i)) 1 (etaFibre i) = eta i := by
    have := (splitting_marking i).2.1
    rwa [splitting_horizontal] at this
  rw [hη, ← cup_eq_cupProduct']
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hs : sign 0 = 1 := rfl
    have he : e 0 = 1 := rfl
    rw [if_pos rfl, if_pos rfl, a_three, hs, he]
    apply span_pair_eq
    · exact ⟨-2, 1, by module⟩
    · exact ⟨-1, 0, by module⟩
    · exact ⟨0, -1, by module⟩
    · exact ⟨1, -2, by module⟩
  · have hs : sign 1 = -1 := rfl
    have he : e 1 = 2 := rfl
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [if_neg h10, if_neg h10, a_four, hs, he]
    apply span_pair_eq
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩

theorem image_3 (i : Fin 2) : LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 3) =
    Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • _root_.Center.Native.FinitePoint.Cohomology.h,_root_.Center.Native.FinitePoint.Cohomology.zeta i} : Set (Coh (torus 4) 3)) := by
  rw [range_coverPullback_splitting, product_image_three, Submodule.map_span, Set.image_pair, map_zsmul,
    (splitting_marking i).2.2.2, splitting_vertical]
  have ha : pullback (torusMap (fibreRows i)) 2 aFibre = a i := by
    have := (splitting_marking i).2.2.1
    rwa [splitting_horizontal] at this
  rw [ha, ← cup_eq_cupProduct', gamma_a, theta_zeta]
  apply span_pair_eq
  · exact ⟨0, -1, by simp⟩
  · exact ⟨-(sign i), 0, by fin_cases i <;> simp [sign, e]⟩
  · exact ⟨0, -(sign i), by fin_cases i <;> simp [sign, e]⟩
  · exact ⟨-1, 0, by simp⟩

theorem image_4 (i : Fin 2) : LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 4) =
    Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.volume} : Set (Coh (torus 4) 4)) := by
  rw [range_coverPullback_splitting, product_image_four, Submodule.map_span, Set.image_singleton, map_zsmul,
    splitting_vertical]
  have hθ : pullback (torusMap (fibreRows i)) 3 thetaFibre = theta i := by
    have := (splitting_marking i).2.2.2
    rwa [splitting_horizontal] at this
  rw [hθ, ← cup_eq_cupProduct', gamma_theta, smul_smul]
  have hu : IsUnit (-(sign i)) := by fin_cases i <;> decide
  rw [mul_comm, ← smul_smul, Submodule.span_singleton_smul_eq hu]

end Center.Native.FinitePoint.Cohomology

/-! ### Invariant bases, indices and common lines -/

namespace Center.Native.FinitePoint.Wang

theorem pair_coords {V : Type} [AddCommGroup V] {p : Submodule ℤ V}
    (e : (Fin 2 → ℤ) ≃ₗ[ℤ] p) (y : Fin 2 → ℤ) :
    ((e y : p) : V) = y 0 • ((e (Pi.single 0 1) : p) : V) + y 1 • ((e (Pi.single 1 1) : p) : V) := by
  have hy : y = y 0 • Pi.single 0 1 + y 1 • Pi.single 1 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hy]
  rw [map_add, map_smul, map_smul]
  rfl

/-- If `w₁, w₂` is a basis of `p`, the span of `k w₁` and `s w₁ + w₂` has index `k` in `p`. -/
theorem index_pair {V : Type} [AddCommGroup V] (p : Submodule ℤ V) (e : (Fin 2 → ℤ) ≃ₗ[ℤ] p)
    (w₁ w₂ : V) (he₁ : ((e (Pi.single 0 1) : p) : V) = w₁)
    (he₂ : ((e (Pi.single 1 1) : p) : V) = w₂) (k : ℕ) (s : ℤ) (T : Submodule ℤ V)
    (hT : T = Submodule.span ℤ {(k : ℤ) • w₁, s • w₁ + w₂}) :
    Nat.card (p ⧸ T.comap p.subtype) = k := by
  subst hT
  have hind : ∀ a b : ℤ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 : e ![a, b] = 0 := by
      apply Subtype.ext
      rw [pair_coords, he₁, he₂]
      simpa using hab
    have h' := congrFun (e.map_eq_zero_iff.mp h0)
    exact ⟨by simpa using h' 0, by simpa using h' 1⟩
  let g : (Fin 2 → ℤ) →ₗ[ℤ] ZMod k :=
    (Int.castAddHom (ZMod k)).toIntLinearMap ∘ₗ (LinearMap.proj 0 - s • LinearMap.proj 1)
  have hg : ∀ y, g y = ((y 0 - s * y 1 : ℤ) : ZMod k) := fun y => by simp [g]
  let f : p →ₗ[ℤ] ZMod k := g ∘ₗ e.symm.toLinearMap
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨e (Pi.single 0 c), ?_⟩
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg]
    simp
  have hker : LinearMap.ker f =
      (Submodule.span ℤ {(k : ℤ) • w₁, s • w₁ + w₂}).comap p.subtype := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, pair_coords, he₁, he₂,
      Submodule.mem_span_pair]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, y 1, ?_⟩
      have hy : y 0 = k * t + s * y 1 := by linarith
      rw [hy]
      module
    · rintro ⟨c, d, hcd⟩
      have hz : (c * k + d * s - y 0) • w₁ + (d - y 1) • w₂ =
          (c • (k : ℤ) • w₁ + d • (s • w₁ + w₂)) - (y 0 • w₁ + y 1 • w₂) := by module
      rw [hcd, sub_self] at hz
      have h := hind _ _ hz
      exact ⟨c, by linear_combination -h.1 + s * h.2⟩
  rw [← hker, Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_zmod]

/-- If `w` is a basis of `p`, the span of `k w` has index `k` in `p`. -/
theorem index_single {V : Type} [AddCommGroup V] (p : Submodule ℤ V) (e : (Fin 1 → ℤ) ≃ₗ[ℤ] p)
    (w : V) (he : ((e (Pi.single 0 1) : p) : V) = w) (k : ℕ) (T : Submodule ℤ V)
    (hT : T = Submodule.span ℤ {(k : ℤ) • w}) :
    Nat.card (p ⧸ T.comap p.subtype) = k := by
  subst hT
  have hco : ∀ y : Fin 1 → ℤ, ((e y : p) : V) = y 0 • w := by
    intro y
    have hy : y = y 0 • Pi.single 0 1 := by
      ext j; fin_cases j; simp
    conv_lhs => rw [hy]
    rw [map_smul, ← he]
    rfl
  have hind : ∀ a : ℤ, a • w = 0 → a = 0 := by
    intro a ha
    have h0 : e ![a] = 0 := by
      apply Subtype.ext
      rw [hco]
      simpa using ha
    simpa using congrFun (e.map_eq_zero_iff.mp h0) 0
  let g : (Fin 1 → ℤ) →ₗ[ℤ] ZMod k :=
    (Int.castAddHom (ZMod k)).toIntLinearMap ∘ₗ LinearMap.proj 0
  have hg : ∀ y, g y = ((y 0 : ℤ) : ZMod k) := fun y => by simp [g]
  let f : p →ₗ[ℤ] ZMod k := g ∘ₗ e.symm.toLinearMap
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    refine ⟨e (Pi.single 0 c), ?_⟩
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg]
    simp
  have hker : LinearMap.ker f = (Submodule.span ℤ {(k : ℤ) • w}).comap p.subtype := by
    ext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, hco,
      Submodule.mem_span_singleton]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hg]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, smul_smul, mul_comm]⟩
    · rintro ⟨c, hc⟩
      have hz : (c * k - y 0) • w = c • (k : ℤ) • w - y 0 • w := by module
      rw [hc, sub_self] at hz
      exact ⟨c, by linarith [hind _ hz]⟩
  rw [← hker, Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_zmod]

/-- With `w₁, w₂` independent, `⟨k w₁, s w₁ + w₂⟩ ∩ ℤ w₁ = ℤ k w₁`. -/
theorem line_pair {V : Type} [AddCommGroup V] (w₁ w₂ : V)
    (hind : ∀ a b : ℤ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0) (k s : ℤ) (T : Submodule ℤ V)
    (hT : T = Submodule.span ℤ {k • w₁, s • w₁ + w₂}) :
    T ⊓ Submodule.span ℤ {w₁} = Submodule.span ℤ {k • w₁} := by
  subst hT
  apply le_antisymm
  · rintro x ⟨hx₁, hx₂⟩
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hx₁
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hx₂
    have hz : (c * k + d * s - t) • w₁ + d • w₂ =
        (c • k • w₁ + d • (s • w₁ + w₂)) - t • w₁ := by module
    rw [← ht, sub_self] at hz
    have h := (hind _ _ hz).2
    subst h
    rw [zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨Submodule.subset_span (by simp), Submodule.mem_span_singleton.mpr ⟨k, rfl⟩⟩

end Center.Native.FinitePoint.Wang

namespace Center.Native.FinitePoint.Cohomology

open Center.Native.FinitePoint.Wang

def imageInvariants (i : Fin 2) (r : ℕ) : Submodule ℤ (_root_.Center.Native.FinitePoint.Cohomology.invariants i r) :=
    (LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i r)).comap (_root_.Center.Native.FinitePoint.Cohomology.invariants i r).subtype

theorem common_line_one : invariants 0 1 ⊓ invariants 1 1 = Submodule.span ℤ {gamma} := by
  apply le_antisymm
  · rintro x ⟨h0, h1⟩
    rw [SetLike.mem_coe, mem_invariants_iff] at h0 h1
    obtain ⟨v, rfl⟩ := (characterClassEquiv 4).surjective x
    rw [characterClassEquiv_apply, characterClass_natural] at h0 h1
    have hv0 := (characterClassEquiv 4).injective h0
    have hv1 := (characterClassEquiv 4).injective h1
    have a0 := congrFun hv0 0
    have a1 := congrFun hv0 1
    have a2 := congrFun hv0 2
    have a3 := congrFun hv0 3
    have b0 := congrFun hv1 0
    have b1 := congrFun hv1 1
    have b2 := congrFun hv1 2
    have b3 := congrFun hv1 3
    simp [matrix, Center.Native.A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a0 a1 a2 a3
    simp [matrix, Center.Native.A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at b0 b1 b2 b3
    refine Submodule.mem_span_singleton.mpr ⟨v 0, ?_⟩
    rw [gamma_eq, characterClassEquiv_apply, ← map_zsmul]
    congr 1
    ext j
    fin_cases j <;> simp <;> omega
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨gamma_mem 0, gamma_mem 1⟩

theorem common_line_two : invariants 0 2 ⊓ invariants 1 2 = Submodule.span ℤ {q} := by
  apply le_antisymm
  · rintro x ⟨h0, h1⟩
    rw [SetLike.mem_coe, mem_invariants_iff] at h0 h1
    have hM0 := LinearMap.toMatrix_mulVec_repr basisTwo4 basisTwo4
      (pullback (torusMap (matrix 0)) 2) x
    have hM1 := LinearMap.toMatrix_mulVec_repr basisTwo4 basisTwo4
      (pullback (torusMap (matrix 1)) 2) x
    rw [h0, actionTwo4] at hM0
    rw [h1, actionTwo4] at hM1
    have hsum := basisTwo4.sum_repr x
    set c : Fin 6 → ℤ := ⇑(basisTwo4.repr x) with hc
    clear_value c
    have a0 := congrFun hM0 0
    have a1 := congrFun hM0 1
    have a2 := congrFun hM0 2
    have a3 := congrFun hM0 3
    have a4 := congrFun hM0 4
    have a5 := congrFun hM0 5
    have b3 := congrFun hM1 3
    have b5 := congrFun hM1 5
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a0 a1 a2 a3 a4 a5 b3 b5
    refine Submodule.mem_span_singleton.mpr ⟨c 2, ?_⟩
    rw [← hsum]
    simp only [Fin.sum_univ_six]
    rw [show c 0 = 0 by omega, show c 1 = 0 by omega, show c 3 = 6 * c 2 by omega,
      show c 4 = 0 by omega, show c 5 = 0 by omega, q_basisTwo4]
    module
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨q_mem 0, q_mem 1⟩

theorem common_line_three : invariants 0 3 ⊓ invariants 1 3 = Submodule.span ℤ {h} := by
  apply le_antisymm
  · rintro x ⟨h0, h1⟩
    rw [SetLike.mem_coe, mem_invariants_iff] at h0 h1
    have hM0 := LinearMap.toMatrix_mulVec_repr basisThree4 basisThree4
      (pullback (torusMap (matrix 0)) 3) x
    have hM1 := LinearMap.toMatrix_mulVec_repr basisThree4 basisThree4
      (pullback (torusMap (matrix 1)) 3) x
    rw [h0, actionThree4] at hM0
    rw [h1, actionThree4] at hM1
    have hsum := basisThree4.sum_repr x
    set c : Fin 4 → ℤ := ⇑(basisThree4.repr x) with hc
    clear_value c
    have a0 := congrFun hM0 0
    have a1 := congrFun hM0 1
    have a2 := congrFun hM0 2
    have a3 := congrFun hM0 3
    have b0 := congrFun hM1 0
    have b1 := congrFun hM1 1
    have b2 := congrFun hM1 2
    have b3 := congrFun hM1 3
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at a0 a1 a2 a3 b0 b1 b2 b3
    refine Submodule.mem_span_singleton.mpr ⟨c 3, ?_⟩
    rw [← hsum]
    simp only [Fin.sum_univ_four]
    rw [show c 0 = 0 by omega, show c 1 = 0 by omega, show c 2 = 0 by omega, h_basisThree4]
    module
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨h_mem 0, h_mem 1⟩

theorem common_line_four : invariants 0 4 ⊓ invariants 1 4 = Submodule.span ℤ {volume} := by
  apply le_antisymm
  · rintro x -
    obtain ⟨a, rfl⟩ := exists_smul_volume x
    exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨volume_mem 0, volume_mem 1⟩

theorem common_lines :
    _root_.Center.Native.FinitePoint.Cohomology.invariants 0 1 ⊓ _root_.Center.Native.FinitePoint.Cohomology.invariants 1 1 = Submodule.span ℤ {_root_.Center.Native.FinitePoint.Cohomology.gamma} ∧
    _root_.Center.Native.FinitePoint.Cohomology.invariants 0 2 ⊓ _root_.Center.Native.FinitePoint.Cohomology.invariants 1 2 = Submodule.span ℤ {_root_.Center.Native.FinitePoint.Cohomology.q} ∧
    _root_.Center.Native.FinitePoint.Cohomology.invariants 0 3 ⊓ _root_.Center.Native.FinitePoint.Cohomology.invariants 1 3 = Submodule.span ℤ {_root_.Center.Native.FinitePoint.Cohomology.h} ∧
    _root_.Center.Native.FinitePoint.Cohomology.invariants 0 4 ⊓ _root_.Center.Native.FinitePoint.Cohomology.invariants 1 4 = Submodule.span ℤ {_root_.Center.Native.FinitePoint.Cohomology.volume} :=
  ⟨common_line_one, common_line_two, common_line_three, common_line_four⟩

theorem index_N18_1 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 1) ⧸ imageInvariants i 1) = order i := by
  rw [imageInvariants, image_1]
  exact index_pair _ (invariantBasis1 i) gamma (eta i) (invariantBasis1_single i 0)
    (invariantBasis1_single i 1) (order i) 0 _ (by simp)

theorem index_N18_2 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 2) ⧸ imageInvariants i 2) = (if i = 0 then 1 else 2) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [if_pos rfl, imageInvariants, image_2]
    refine index_pair _ (invariantBasis2 0) (cup (torus 4) 1 1 gamma (eta 0)) q
      (by rw [invariantBasis2_single]; rfl) (by rw [invariantBasis2_single]; rfl) 1 0 _ ?_
    rw [if_pos rfl, if_pos rfl]
    apply span_pair_eq
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [if_neg h10, imageInvariants, image_2]
    refine index_pair _ (invariantBasis2 1) (cup (torus 4) 1 1 gamma (eta 1)) q
      (by rw [invariantBasis2_single]; rfl) (by rw [invariantBasis2_single]; rfl) 2 (-3) _ ?_
    rw [if_neg h10, if_neg h10]
    apply span_pair_eq
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩

theorem index_N18_3 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 3) ⧸ imageInvariants i 3) = (if i = 0 then 1 else 2) := by
  rw [imageInvariants, image_3]
  refine index_pair _ (invariantBasis3 i) h (zeta i) (invariantBasis3_single i 0)
    (invariantBasis3_single i 1) _ 0 _ ?_
  rw [zero_smul, zero_add]
  congr 3
  split_ifs <;> rfl

theorem index_N18_4 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 4) ⧸ imageInvariants i 4) = order i := by
  rw [imageInvariants, image_4]
  exact index_single _ (invariantBasis4 i) volume (invariantBasis4_single i 0) (order i) _ rfl

theorem line_intersection_N18e (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 1) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.gamma} : Set (Coh (torus 4) 1)) =
      Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.gamma} : Set (Coh (torus 4) 1)) := by
  rw [image_1]
  exact line_pair gamma (eta i) (gamma_eta_independent i) _ 0 _ (by rw [zero_smul, zero_add])

theorem line_intersection_N18f (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 2) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.q} : Set (Coh (torus 4) 2)) =
      Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • _root_.Center.Native.FinitePoint.Cohomology.q} : Set (Coh (torus 4) 2)) := by
  have hind : ∀ a b : ℤ, a • q + b • cup (torus 4) 1 1 gamma (eta i) = 0 → a = 0 ∧ b = 0 :=
    fun a b hab => (gammaEta_q_independent i b a ((add_comm _ _).trans hab)).symm
  rw [image_2]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · refine line_pair q _ hind 1 0 _ ?_
    rw [if_pos rfl, if_pos rfl]
    apply span_pair_eq
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩
    · exact ⟨0, 1, by module⟩
    · exact ⟨1, 0, by module⟩
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine line_pair q _ hind 2 (-1) _ ?_
    rw [if_neg h10, if_neg h10]
    apply span_pair_eq
    · exact ⟨1, 2, by module⟩
    · exact ⟨-1, -3, by module⟩
    · exact ⟨3, 2, by module⟩
    · exact ⟨-1, -1, by module⟩

theorem line_intersection_N18g (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 3) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.h} : Set (Coh (torus 4) 3)) =
      Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • _root_.Center.Native.FinitePoint.Cohomology.h} : Set (Coh (torus 4) 3)) := by
  rw [image_3]
  exact line_pair h (zeta i) (h_zeta_independent i) _ 0 _ (by rw [zero_smul, zero_add])

theorem line_intersection_N18h (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 4) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.volume} : Set (Coh (torus 4) 4)) =
      Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.volume} : Set (Coh (torus 4) 4)) := by
  rw [image_4, inf_eq_left, Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem index_N35_1 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 1) ⧸ imageInvariants i 1) = order i :=
  index_N18_1 i

theorem index_N35_2 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 2) ⧸ imageInvariants i 2) = (if i = 0 then 1 else 2) :=
  index_N18_2 i

theorem index_N35_3 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 3) ⧸ imageInvariants i 3) = (if i = 0 then 1 else 2) :=
  index_N18_3 i

theorem index_N35_4 (i : Fin 2) : Nat.card ((_root_.Center.Native.FinitePoint.Cohomology.invariants i 4) ⧸ imageInvariants i 4) = order i :=
  index_N18_4 i

theorem line_intersection_N35k (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 1) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.gamma} : Set (Coh (torus 4) 1)) =
      Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.gamma} : Set (Coh (torus 4) 1)) :=
  line_intersection_N18e i

theorem line_intersection_N35l (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 2) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.q} : Set (Coh (torus 4) 2)) =
      Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • _root_.Center.Native.FinitePoint.Cohomology.q} : Set (Coh (torus 4) 2)) :=
  line_intersection_N18f i

theorem line_intersection_N35m (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 3) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.h} : Set (Coh (torus 4) 3)) =
      Submodule.span ℤ ({(if i = 0 then (1 : ℤ) else 2) • _root_.Center.Native.FinitePoint.Cohomology.h} : Set (Coh (torus 4) 3)) :=
  line_intersection_N18g i

theorem line_intersection_N35n (i : Fin 2) :
    LinearMap.range (_root_.Center.Native.FinitePoint.Cohomology.coverPullback i 4) ⊓ Submodule.span ℤ ({_root_.Center.Native.FinitePoint.Cohomology.volume} : Set (Coh (torus 4) 4)) =
      Submodule.span ℤ ({(order i : ℤ) • _root_.Center.Native.FinitePoint.Cohomology.volume} : Set (Coh (torus 4) 4)) :=
  line_intersection_N18h i

end Center.Native.FinitePoint.Cohomology
