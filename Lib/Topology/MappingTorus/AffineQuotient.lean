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

/-! ## The linear part and the generator -/

/-- The charge is invariant under the matrix map. -/
theorem charge_torusMap {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    charge D (torusMap D.A x) = charge D x := by
  rw [torusMap_coe, charge_apply, charge_apply]
  simp only [PeriodTorusHigherHomology.torusMatrixMap_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h := D.invariant (Pi.single j 1)
  rw [character_eq_sum D.γ (D.A.mulVec (Pi.single j 1))] at h
  simp only [Matrix.mulVec_single_one] at h
  rw [← h]
  rfl

/-- The matrix map preserves the kernel torus. -/
theorem torusMap_mem_ker {n : ℕ} (D : Datum n) (y : KernelTorus D) :
    torusMap D.A y ∈ (charge D).ker := by
  rw [mem_kernelTorus, charge_torusMap]
  exact (mem_kernelTorus D y).mp y.property

theorem torusMap_pow_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    torusMap (A ^ (k + 1)) x = torusMap A (torusMap (A ^ k) x) := by
  change PeriodTorusHigherHomology.torusMatrixMap (A ^ (k + 1)) x =
    PeriodTorusHigherHomology.torusMatrixMap A (PeriodTorusHigherHomology.torusMatrixMap (A ^ k) x)
  rw [pow_succ', PeriodTorusHigherHomology.torusMatrixMap_mul]
  rfl

theorem torusMap_pow_apply' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    (x : Fin n → AddCircle (1 : ℝ)) :
    torusMap (A ^ (k + 1)) x = torusMap (A ^ k) (torusMap A x) := by
  change PeriodTorusHigherHomology.torusMatrixMap (A ^ (k + 1)) x =
    PeriodTorusHigherHomology.torusMatrixMap (A ^ k) (PeriodTorusHigherHomology.torusMatrixMap A x)
  rw [pow_succ, PeriodTorusHigherHomology.torusMatrixMap_mul]
  rfl

theorem torusMap_one_apply {n : ℕ} (x : Fin n → AddCircle (1 : ℝ)) :
    torusMap (1 : Matrix (Fin n) (Fin n) ℤ) x = x := by
  change PeriodTorusHigherHomology.torusMatrixMap 1 x = x
  rw [PeriodTorusHigherHomology.torusMatrixMap_one]
  rfl

theorem charge_torusMap_pow {n : ℕ} (D : Datum n) (k : ℕ) (x : Fin n → AddCircle (1 : ℝ)) :
    charge D (torusMap (D.A ^ k) x) = charge D x := by
  induction k with
  | zero => rw [pow_zero, torusMap_one_apply]
  | succ k ih => rw [torusMap_pow_apply, charge_torusMap, ih]

/-- The linear part `B = A|_Y` of the action on the kernel torus, a homeomorphism (its inverse is
`A^{m-1}`). -/
def linearPart {n : ℕ} (D : Datum n) : KernelTorus D ≃ₜ KernelTorus D where
  toFun y := ⟨torusMap D.A y, torusMap_mem_ker D y⟩
  invFun y := ⟨torusMap (D.A ^ (D.m - 1)) y, by
    rw [mem_kernelTorus, charge_torusMap_pow]
    exact (mem_kernelTorus D y).mp y.property⟩
  left_inv y := by
    apply Subtype.ext
    show torusMap (D.A ^ (D.m - 1)) (torusMap D.A y) = y
    rw [← torusMap_pow_apply', Nat.sub_add_cancel D.positive, D.power, torusMap_one_apply]
  right_inv y := by
    apply Subtype.ext
    show torusMap D.A (torusMap (D.A ^ (D.m - 1)) y) = y
    rw [← torusMap_pow_apply, Nat.sub_add_cancel D.positive, D.power, torusMap_one_apply]
  continuous_toFun := ((torusMap D.A).hom.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((torusMap (D.A ^ (D.m - 1))).hom.continuous.comp continuous_subtype_val).subtype_mk _

theorem linearPart_apply {n : ℕ} (D : Datum n) (x : KernelTorus D) :
    (linearPart D x : Fin n → AddCircle (1 : ℝ)) = torusMap D.A x :=
  rfl

/-- The shift `(t, y) ↦ (t - 1/m, B y)` of `(ℝ/ℤ) × Y`. -/
def shift {n : ℕ} (D : Datum n) :
    (AddCircle (1 : ℝ) × KernelTorus D) ≃ₜ (AddCircle (1 : ℝ) × KernelTorus D) :=
  (Homeomorph.subRight ((1 / D.m : ℝ) : AddCircle (1 : ℝ))).prodCongr (linearPart D)

theorem shift_apply {n : ℕ} (D : Datum n) (t : AddCircle (1 : ℝ)) (y : KernelTorus D) :
    shift D (t, y) = (t - ((1 / D.m : ℝ) : AddCircle (1 : ℝ)), linearPart D y) :=
  rfl

theorem shift_apply' {n : ℕ} (D : Datum n) (p : AddCircle (1 : ℝ) × KernelTorus D) :
    shift D p = (p.1 - ((1 / D.m : ℝ) : AddCircle (1 : ℝ)), linearPart D p.2) :=
  rfl

/-- The affine generator `g : [x] ↦ [A x + v/m]` as a homeomorphism of the torus, defined in the
coordinates of the splitting as the shift `(t, y) ↦ (t - 1/m, B y)`. -/
def generator {n : ℕ} (D : Datum n) :
    (Fin n → AddCircle (1 : ℝ)) ≃ₜ (Fin n → AddCircle (1 : ℝ)) :=
  (splitting D).trans ((shift D).trans (splitting D).symm)

/-- The coordinate change `(t, y) ↦ (t - 1/m, B y)` of the generator. -/
theorem splitting_generator {n : ℕ} (D : Datum n) (t : AddCircle (1 : ℝ)) (y : KernelTorus D) :
    splitting D (generator D ((splitting D).symm (t,y))) =
      (t - ((1 / D.m : ℝ) : AddCircle (1 : ℝ)), linearPart D y) := by
  simp [generator, shift_apply]

/-- The matrix map of a multiple of a fixed vector. -/
theorem torusMap_v_smul {n : ℕ} (D : Datum n) (s : AddCircle (1 : ℝ)) :
    torusMap D.A (fun j => D.v j • s) = fun j => D.v j • s := by
  funext i
  rw [torusMap_coe]
  simp only [PeriodTorusHigherHomology.torusMatrixMap_apply, smul_smul, ← Finset.sum_smul]
  congr 1
  have := congrFun D.fixed i
  simpa [Matrix.mulVec, dotProduct] using this

/-- The generator is the affine map `x ↦ A x + v/m`. -/
theorem generator_apply {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    generator D x = affineTorusMap D.A (fun j => (D.v j : ℝ) / D.m) x := by
  funext j
  rw [generator, Homeomorph.trans_apply, Homeomorph.trans_apply, shift_apply',
    splitting_symm_apply', affineTorusMap_apply]
  simp only [splitting_fst, splitting_snd, linearPart_apply]
  set c := charge D x
  have hx : (fun j => x j - D.v j • (D.σ • c)) = x - fun j => D.v j • (D.σ • c) := by
    funext j; rfl
  rw [hx, torusMap_sub, torusMap_v_smul, Pi.sub_apply]
  have hm : (((D.v j : ℝ) / (D.m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
      D.v j • ((1 / (D.m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    congr 1
    ring
  rw [hm]
  simp only [neg_zsmul, smul_add, sub_eq_add_neg, smul_neg]
  abel

end AffineCyclicQuotient

end
