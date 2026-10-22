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
