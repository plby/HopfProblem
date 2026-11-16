/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Unused.Lib.GroupTheory.AffineLatticeExtension.PositiveOrder

/-!
# Freeness of a finite affine generator

The `j`-th iterate of the affine generator `[x] ↦ [A x + v/m]` of the torus `(ℝ ⊗ K)/K` is
`[x] ↦ [A^j x + j v/m]`, and its `m`-th power is the identity (`finite_affine_iterate`). If an
`A`-invariant integer character `γ` has `gcd(γ(v), m) = 1`, a fixed point of the `j`-th iterate
forces `m ∣ j`: applying `γ` to `A^j x + j v/m - x ∈ K` gives `j γ(v)/m ∈ ℤ`. Hence the generator
acts freely with exact order `m` (`affine_coprime_free`).

Nothing in the project uses these declarations; the file is moved verbatim from `Lib.GroupTheory.AffineLatticeExtension.PositiveFreeness`
(receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`, "Amendment 2026-10-27").
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MarkedLatticeExtension.PositiveOrder
section
universe u
open _root_.MarkedLatticeExtension
open scoped BigOperators TensorProduct
variable {K : Type u} [AddCommGroup K]

theorem finite_affine_iterate [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K) (i : Fin 2) (j : ℕ)
    (x : RealSpace K) :
    (affineTorusAction D (cyclicGenerator D.order i) ^ j) (torusMk x) =
      torusMk (realEquiv (D.linear i ^ j).toAddEquiv x + (j : ℝ) • affineShift D i) ∧
    affineTorusAction D (cyclicGenerator D.order i) ^ D.order i = 1 :=
  ⟨by rw [affineTorusAction_generator]; exact affineGenerator_pow_mk D i j x,
    by rw [← map_pow, cyclicGenerator_pow, map_one]⟩

/-- The real extension `r ⊗ k ↦ r γ(k)` of an integer character. -/
def realExtension (gamma : K →+ ℤ) : RealSpace K →+ ℝ :=
  (TensorProduct.rid ℤ ℝ).toLinearMap.toAddMonoidHom.comp
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      gamma.toIntLinearMap).toAddMonoidHom

theorem realExtension_tmul (gamma : K →+ ℤ) (r : ℝ) (k : K) :
    realExtension gamma (r ⊗ₜ[ℤ] k) = (gamma k : ℝ) * r := by
  simp [realExtension, zsmul_eq_mul]

theorem realExtension_realEquiv (gamma : K →+ ℤ) (A : Aut K) (h : ∀ k, gamma (A k) = gamma k)
    (x : RealSpace K) : realExtension gamma (realEquiv A.toAddEquiv x) = realExtension gamma x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realExtension_tmul, realExtension_tmul]
    simp [h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem affine_coprime_free [Module.Free ℤ K] [Module.Finite ℤ K]
    (D : FiniteAffineData K) (gamma : K →+ ℤ)
    (hinv : ∀ i k, gamma (D.linear i k) = gamma k) (i : Fin 2)
    (hcop : Int.gcd (gamma (D.vector i)) (D.order i) = 1) :
    (∀ j : ℕ, ∀ x : LatticeTorus K,
      (affineTorusAction D (cyclicGenerator D.order i) ^ j) x = x ↔ D.order i ∣ j) ∧
    orderOf (affineTorusAction D (cyclicGenerator D.order i)) = D.order i := by
  set g := affineTorusAction D (cyclicGenerator D.order i) with hg
  have hm : g ^ D.order i = 1 := (finite_affine_iterate D i 0 0).2
  have hpowinv : ∀ (j : ℕ) (k : K), gamma ((D.linear i ^ j) k) = gamma k := by
    intro j
    induction j with
    | zero => intro k; rfl
    | succ j ih => intro k; rw [pow_succ', LinearEquiv.mul_apply, hinv, ih]
  have hfix : ∀ (j : ℕ) (x : LatticeTorus K), (g ^ j) x = x ↔ D.order i ∣ j := by
    intro j x
    obtain ⟨y, rfl⟩ := torusMk_surjective x
    constructor
    · intro h
      rw [(finite_affine_iterate D i j y).1] at h
      have hmem : realEquiv (D.linear i ^ j).toAddEquiv y + (j : ℝ) • affineShift D i - y ∈
          (latticeInclusion (K := K)).range := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub]
        change torusMk _ - torusMk y = 0
        rw [h, sub_self]
      obtain ⟨k, hk⟩ := hmem
      have hval := congrArg (realExtension gamma) hk
      rw [latticeInclusion_apply, realExtension_tmul, map_sub, map_add,
        realExtension_realEquiv gamma _ (hpowinv j), affineShift, smul_smul,
        latticeInclusion_apply, TensorProduct.smul_tmul', realExtension_tmul, smul_eq_mul,
        mul_one] at hval
      have hpos : (0 : ℝ) < D.order i := by exact_mod_cast D.order_pos i
      have hint : (gamma k : ℝ) * (D.order i : ℝ) = (j : ℝ) * (gamma (D.vector i) : ℝ) := by
        field_simp at hval
        linarith
      have hz : gamma k * (D.order i : ℤ) = (j : ℤ) * gamma (D.vector i) := by
        exact_mod_cast hint
      have hdvd : (D.order i : ℤ) ∣ (j : ℤ) * gamma (D.vector i) := ⟨gamma k, by rw [← hz, mul_comm]⟩
      have hcop' : IsCoprime (D.order i : ℤ) (gamma (D.vector i)) := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
        exact hcop
      exact Int.natCast_dvd_natCast.mp (hcop'.dvd_of_dvd_mul_right hdvd)
    · rintro ⟨q, rfl⟩
      rw [pow_mul, hm, one_pow]
      rfl
  refine ⟨hfix, ?_⟩
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hm)
  refine (hfix (orderOf g) 0).1 ?_
  rw [pow_orderOf_eq_one]
  rfl
end
end MarkedLatticeExtension.PositiveOrder

#print axioms MarkedLatticeExtension.PositiveOrder.finite_affine_iterate
#print axioms MarkedLatticeExtension.PositiveOrder.affine_coprime_free
