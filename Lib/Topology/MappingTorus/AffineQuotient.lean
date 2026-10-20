/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.RepresentationTheory.CyclicIntegralAlgebra
import Lib.Topology.MappingTorus.Basic
import Mathlib.GroupTheory.PresentedGroup
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz

/-!
# The quotient of a torus by an affine cyclic action as a mapping torus

A datum `(m, A, v, γ, σ)` (`AffineCyclicQuotient.Datum`): an integer matrix `A` of order `m`, a
vector `v` fixed by `A`, an `A`-invariant character `γ` with `γ v = σ = ±1`.  The affine map
`g : [x] ↦ [A x + v/m]` of the torus `T = ℝⁿ/ℤⁿ` generates a cyclic action.  In the coordinates
`t = -σ γ`, `y = x - σ γ(x) v` the torus is `(ℝ/ℤ) × Y`, `Y = ker γ ⊗ ℝ/ℤ` (`splitting`), and `g`
acts by `(t, y) ↦ (t - 1/m, B y)` with `B = A|_Y` (`linearPart`, `splitting_generator`).  The
quotient `T/⟨g⟩` is the mapping torus `M_B = ([0,1] × Y)/((1, y) ∼ (0, B y))` through
`(t, y) ↦ [m t, y]` (`mappingTorusEquiv`), and the orbit map is the `m`-fold unrolling
(`unrolling`, `cover_square`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open SingularIntegralCohomology
open Topology
open scoped ContinuousMap

namespace AffineCyclicQuotient

/-- The datum of an affine cyclic action on the torus: a matrix `A` of order `m`, a fixed vector
`v`, an invariant character `γ` with `γ v = σ = ±1`. -/
structure Datum (n : ℕ) where
  m : ℕ
  positive : 0 < m
  A : Matrix (Fin n) (Fin n) ℤ
  v : Fin n → ℤ
  γ : (Fin n → ℤ) →ₗ[ℤ] ℤ
  σ : ℤ
  sign : σ = 1 ∨ σ = -1
  power : A ^ m = 1
  fixed : A.mulVec v = v
  invariant : ∀ x, γ (A.mulVec x) = γ x
  primitive : γ v = σ

/-! ## The charge and the splitting -/

/-- The character `γ` on the torus, `x ↦ ∑ γ(eⱼ) xⱼ : T → ℝ/ℤ`. -/
def charge {n : ℕ} (D : Datum n) : (Fin n → AddCircle (1 : ℝ)) →+ AddCircle (1 : ℝ) where
  toFun x := ∑ j, D.γ (Pi.single j 1) • x j
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

theorem charge_apply {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    charge D x = ∑ j, D.γ (Pi.single j 1) • x j :=
  rfl

theorem charge_continuous {n : ℕ} (D : Datum n) : Continuous (charge D) := by
  show Continuous fun x : Fin n → AddCircle (1 : ℝ) => ∑ j, D.γ (Pi.single j 1) • x j
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).zsmul _

/-- An integer character is the sum of its values on the basis. -/
theorem character_eq_sum {n : ℕ} (γ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (l : Fin n → ℤ) :
    γ l = ∑ i, γ (Pi.single i 1) * l i := by
  conv_lhs => rw [← Finset.univ_sum_single l]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (l i) = (l i) • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_zsmul, smul_eq_mul, mul_comm]

/-- The charge of an integer multiple of a point. -/
theorem charge_smul_vector {n : ℕ} (D : Datum n) (l : Fin n → ℤ) (s : AddCircle (1 : ℝ)) :
    charge D (fun j => l j • s) = D.γ l • s := by
  rw [charge_apply, character_eq_sum D.γ l, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_zsmul]

theorem charge_v_smul {n : ℕ} (D : Datum n) (s : AddCircle (1 : ℝ)) :
    charge D (fun j => D.v j • s) = D.σ • s := by
  rw [charge_smul_vector, D.primitive]

theorem sign_mul_self {n : ℕ} (D : Datum n) : D.σ * D.σ = 1 :=
  CyclicIntegralAlgebra.sign_mul_self D.sign

theorem sign_smul_sign_smul {n : ℕ} (D : Datum n) (s : AddCircle (1 : ℝ)) :
    D.σ • D.σ • s = s := by
  rw [smul_smul, sign_mul_self, one_smul]

/-- The kernel torus `Y = ker(charge)`. -/
abbrev KernelTorus {n : ℕ} (D : Datum n) : Type :=
  (charge D).ker

theorem mem_kernelTorus {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    x ∈ (charge D).ker ↔ charge D x = 0 :=
  AddMonoidHom.mem_ker

/-- The torus coordinates `x ↦ (-σ γ(x), x - σ γ(x) v)`: `T ≃ (ℝ/ℤ) × Y`. -/
def splitting {n : ℕ} (D : Datum n) :
    (Fin n → AddCircle (1 : ℝ)) ≃ₜ (AddCircle (1 : ℝ) × KernelTorus D) where
  toFun x := ((-D.σ) • charge D x, ⟨fun j => x j - D.v j • (D.σ • charge D x), by
    rw [mem_kernelTorus]
    have : (fun j => x j - D.v j • (D.σ • charge D x)) =
        x - fun j => D.v j • (D.σ • charge D x) := by funext j; rfl
    rw [this, map_sub, charge_v_smul, sign_smul_sign_smul, sub_self]⟩)
  invFun p := fun j => (p.2 : Fin n → AddCircle (1 : ℝ)) j + D.v j • (-p.1)
  left_inv x := by
    funext j
    simp only [neg_zsmul, neg_neg]
    abel
  right_inv p := by
    obtain ⟨t, y, hy⟩ := p
    have hy' : charge D y = 0 := (mem_kernelTorus D y).mp hy
    have hc : charge D (fun j => y j + D.v j • (-t)) = D.σ • (-t) := by
      have : (fun j => y j + D.v j • (-t)) = y + fun j => D.v j • (-t) := by funext j; rfl
      rw [this, map_add, hy', charge_v_smul, zero_add]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show (-D.σ) • charge D (fun j => y j + D.v j • (-t)) = t
      rw [hc, neg_zsmul, sign_smul_sign_smul, neg_neg]
    · show (fun j => (y j + D.v j • (-t)) - D.v j • (D.σ • charge D (fun j => y j + D.v j • (-t)))) = y
      funext j
      rw [hc, sign_smul_sign_smul]
      abel
  continuous_toFun := by
    refine Continuous.prodMk ((charge_continuous D).zsmul _) ?_
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j =>
      (continuous_apply j).sub (((charge_continuous D).zsmul _).zsmul _)
  continuous_invFun := by
    refine continuous_pi fun j => ?_
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).add
      (continuous_fst.neg.zsmul _)

theorem splitting_fst {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    (splitting D x).1 = (-D.σ) • charge D x :=
  rfl

theorem splitting_snd {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    ((splitting D x).2 : Fin n → AddCircle (1 : ℝ)) = fun j => x j - D.v j • (D.σ • charge D x) :=
  rfl

theorem splitting_symm_apply {n : ℕ} (D : Datum n) (t : AddCircle (1 : ℝ)) (y : KernelTorus D) :
    (splitting D).symm (t, y) = fun j => (y : Fin n → AddCircle (1 : ℝ)) j + D.v j • (-t) :=
  rfl

theorem splitting_symm_apply' {n : ℕ} (D : Datum n) (p : AddCircle (1 : ℝ) × KernelTorus D) :
    (splitting D).symm p = fun j => (p.2 : Fin n → AddCircle (1 : ℝ)) j + D.v j • (-p.1) :=
  rfl

end AffineCyclicQuotient

end
