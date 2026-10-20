/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.CoverTransfer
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

/-! ## The quotient space and the mapping torus -/

/-- The orbit relation of the cyclic action generated by `g`. -/
def orbitSetoid {n : ℕ} (D : Datum n) : Setoid (Fin n → AddCircle (1 : ℝ)) :=
  ⟨Relation.EqvGen (fun x y => generator D x = y), Relation.EqvGen.is_equivalence _⟩

/-- The quotient `T/⟨g⟩`. -/
abbrev QuotientSpace {n : ℕ} (D : Datum n) : Type :=
  Quotient (orbitSetoid D)

/-- The orbit map `T → T/⟨g⟩`. -/
def projection {n : ℕ} (D : Datum n) : C(Fin n → AddCircle (1 : ℝ), QuotientSpace D) :=
  ⟨Quotient.mk (orbitSetoid D), continuous_quotient_mk'⟩

theorem projection_generator {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    projection D (generator D x) = projection D x :=
  (Quotient.sound (s := orbitSetoid D)
    (Relation.EqvGen.rel (r := fun x y => generator D x = y) x (generator D x) rfl)).symm

/-- The mapping torus of the linear part, `M_B`. -/
abbrev MappingTorusSpace {n : ℕ} (D : Datum n) : Type :=
  MappingTorus.Torus (linearPart D)

theorem mk_add_int {n : ℕ} (D : Datum n) (s : ℝ) (k : ℤ) (y : KernelTorus D) :
    MappingTorus.mk (linearPart D) (s + k, y) = MappingTorus.mk (linearPart D) (s, (linearPart D ^ k) y) := by
  have := MappingTorus.mk_deck (linearPart D) k (s, (linearPart D ^ k) y)
  rw [← this]
  simp only [MappingTorus.deck, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
    Homeomorph.one_apply]

theorem linearPart_pow_apply {n : ℕ} (D : Datum n) (k : ℕ) (y : KernelTorus D) :
    ((linearPart D ^ k) y : Fin n → AddCircle (1 : ℝ)) = torusMap (D.A ^ k) y := by
  induction k generalizing y with
  | zero => rw [pow_zero, pow_zero, Homeomorph.one_apply, torusMap_one_apply]
  | succ k ih => rw [pow_succ', Homeomorph.mul_apply, linearPart_apply, ih, ← torusMap_pow_apply]

theorem linearPart_pow_m {n : ℕ} (D : Datum n) (y : KernelTorus D) :
    (linearPart D ^ D.m) y = y := by
  apply Subtype.ext
  rw [linearPart_pow_apply, D.power, torusMap_one_apply]

theorem linearPart_zpow_m {n : ℕ} (D : Datum n) : linearPart D ^ (D.m : ℤ) = 1 := by
  ext y
  rw [zpow_natCast, linearPart_pow_m, Homeomorph.one_apply]

theorem linearPart_zpow_m_mul {n : ℕ} (D : Datum n) (k : ℤ) (y : KernelTorus D) :
    (linearPart D ^ ((D.m : ℤ) * k)) y = y := by
  rw [zpow_mul, linearPart_zpow_m, one_zpow, Homeomorph.one_apply]

/-- The `m`-fold unrolling `(t, y) ↦ [m t, y]` on a real coordinate `t`. -/
def unrollingReal {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) : MappingTorusSpace D :=
  MappingTorus.mk (linearPart D) (D.m * p.1, p.2)

theorem unrollingReal_add_int {n : ℕ} (D : Datum n) (t : ℝ) (k : ℤ) (y : KernelTorus D) :
    unrollingReal D (t + k, y) = unrollingReal D (t, y) := by
  simp only [unrollingReal, mul_add]
  rw [show (D.m : ℝ) * (k : ℝ) = (((D.m : ℤ) * k : ℤ) : ℝ) by push_cast; ring, mk_add_int,
    linearPart_zpow_m_mul]

/-- The quotient map `ℝ × Y → (ℝ/ℤ) × Y`. -/
def circleMk {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) : AddCircle (1 : ℝ) × KernelTorus D :=
  ((p.1 : AddCircle (1 : ℝ)), p.2)

theorem circleMk_isQuotientMap {n : ℕ} (D : Datum n) : IsQuotientMap (circleMk D) := by
  have h : circleMk D = Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id := by
    funext p; rfl
  rw [h]
  exact (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).isQuotientMap
    (continuous_quotient_mk'.prodMap continuous_id)
    (QuotientAddGroup.mk_surjective.prodMap Function.surjective_id)

/-- The `m`-fold unrolling `(t, y) ↦ [m t, y] : (ℝ/ℤ) × Y → M_B`. -/
def unrolling {n : ℕ} (D : Datum n) :
    C(AddCircle (1 : ℝ) × KernelTorus D, MappingTorus.Torus (linearPart D)) where
  toFun p := Quotient.liftOn' p.1 (fun t => unrollingReal D (t, p.2)) (by
    intro t t' htt'
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp htt')
    have : t' = t + k := by rw [zsmul_eq_mul, mul_one] at hk; linarith
    rw [this, unrollingReal_add_int])
  continuous_toFun := by
    rw [(circleMk_isQuotientMap D).continuous_iff]
    exact (MappingTorus.mk_continuous _).comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)

theorem unrolling_apply {n : ℕ} (D : Datum n) (t : ℝ) (y : KernelTorus D) :
    unrolling D ((t : AddCircle (1 : ℝ)),y) = MappingTorus.mk (linearPart D) (D.m * t, y) :=
  rfl

/-- The unrolling turns the shift into the identity of the mapping torus. -/
theorem unrolling_shift {n : ℕ} (D : Datum n) (p : AddCircle (1 : ℝ) × KernelTorus D) :
    unrolling D (shift D p) = unrolling D p := by
  obtain ⟨t, y⟩ := p
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [shift_apply, ← AddCircle.coe_sub, unrolling_apply, unrolling_apply]
  have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
  rw [show (D.m : ℝ) * (t - 1 / D.m) = D.m * t - 1 by field_simp, MappingTorus.mk_sub_one]

/-- The map `T/⟨g⟩ → M_B`, `[x] ↦ [m t, y]` for `(t, y)` the coordinates of `x`. -/
def toMappingTorus {n : ℕ} (D : Datum n) : QuotientSpace D → MappingTorus.Torus (linearPart D) :=
  Quotient.lift (fun x => unrolling D (splitting D x)) (by
    intro x y hxy
    induction hxy with
    | rel x y h =>
      rw [← h]
      have := unrolling_shift D (splitting D x)
      rw [← this]
      congr 1
      simp [generator]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem toMappingTorus_projection {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    toMappingTorus D (projection D x) = unrolling D (splitting D x) :=
  rfl

/-- The inverse on cylinder points, `(s, y) ↦ [x]` for `x` with coordinates `(s/m, y)`. -/
def ofCylinder {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) : QuotientSpace D :=
  projection D ((splitting D).symm (((p.1 / (D.m : ℝ) : ℝ) : AddCircle (1 : ℝ)), p.2))

/-- One generator step: `(s, y) ↦ (s - 1, B y)`. -/
theorem ofCylinder_step {n : ℕ} (D : Datum n) (s : ℝ) (y : KernelTorus D) :
    ofCylinder D (s - 1, linearPart D y) = ofCylinder D (s, y) := by
  simp only [ofCylinder]
  rw [← projection_generator D ((splitting D).symm ((((s / (D.m : ℝ)) : ℝ) : AddCircle (1 : ℝ)), y))]
  congr 1
  apply (splitting D).injective
  rw [splitting_generator, Homeomorph.apply_symm_apply, ← AddCircle.coe_sub]
  have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
  congr 2
  field_simp

theorem ofCylinder_deck_one {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) :
    ofCylinder D (MappingTorus.deck (linearPart D) 1 p) = ofCylinder D p := by
  obtain ⟨s, y⟩ := p
  have := ofCylinder_step D (s + 1) ((linearPart D).symm y)
  rw [add_sub_cancel_right, Homeomorph.apply_symm_apply] at this
  rw [this]
  simp only [MappingTorus.deck, Int.cast_one, zpow_neg, zpow_one]
  rfl

theorem ofCylinder_deck_neg_one {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) :
    ofCylinder D (MappingTorus.deck (linearPart D) (-1) p) = ofCylinder D p := by
  obtain ⟨s, y⟩ := p
  have := ofCylinder_step D s y
  rw [← this]
  simp only [MappingTorus.deck, Int.cast_neg, Int.cast_one, neg_neg, zpow_one, sub_eq_add_neg]

theorem ofCylinder_deck {n : ℕ} (D : Datum n) (k : ℤ) (p : ℝ × KernelTorus D) :
    ofCylinder D (MappingTorus.deck (linearPart D) k p) = ofCylinder D p := by
  induction k using Int.induction_on generalizing p with
  | zero => rw [MappingTorus.deck_zero]
  | succ k ih => rw [MappingTorus.deck_add, ih, ofCylinder_deck_one]
  | pred k ih => rw [sub_eq_add_neg, MappingTorus.deck_add, ih, ofCylinder_deck_neg_one]

/-- The map `M_B → T/⟨g⟩`. -/
def ofMappingTorus {n : ℕ} (D : Datum n) : MappingTorus.Torus (linearPart D) → QuotientSpace D :=
  Quotient.lift (ofCylinder D) (by
    rintro p q ⟨k, rfl⟩
    exact (ofCylinder_deck D k p).symm)

theorem ofMappingTorus_mk {n : ℕ} (D : Datum n) (p : ℝ × KernelTorus D) :
    ofMappingTorus D (MappingTorus.mk (linearPart D) p) = ofCylinder D p :=
  rfl

theorem ofMappingTorus_toMappingTorus {n : ℕ} (D : Datum n) (q : QuotientSpace D) :
    ofMappingTorus D (toMappingTorus D q) = q := by
  induction q using Quotient.inductionOn with
  | h x =>
  change ofMappingTorus D (unrolling D (splitting D x)) = projection D x
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (splitting D x).1
  have hx : splitting D x = ((t : AddCircle (1 : ℝ)), (splitting D x).2) := by
    rw [ht]
  rw [hx, unrolling_apply, ofMappingTorus_mk, ofCylinder]
  have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
  rw [show ((D.m : ℝ) * t / (D.m : ℝ) : ℝ) = t by field_simp]
  conv_rhs => rw [← (splitting D).symm_apply_apply x, hx]

theorem toMappingTorus_ofMappingTorus {n : ℕ} (D : Datum n)
    (q : MappingTorus.Torus (linearPart D)) : toMappingTorus D (ofMappingTorus D q) = q := by
  induction q using Quotient.inductionOn with
  | h p =>
  obtain ⟨s, y⟩ := p
  change toMappingTorus D (ofCylinder D (s, y)) = MappingTorus.mk (linearPart D) (s, y)
  rw [ofCylinder, toMappingTorus_projection, Homeomorph.apply_symm_apply, unrolling_apply]
  have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
  rw [show ((D.m : ℝ) * (s / (D.m : ℝ)) : ℝ) = s by field_simp]

/-- The identification `T/⟨g⟩ ≃ M_B`, `[x] ↦ [m t, y]` for `(t, y)` the coordinates of `x`. -/
def mappingTorusEquiv {n : ℕ} (D : Datum n) :
    QuotientSpace D ≃ₜ MappingTorus.Torus (linearPart D) where
  toFun := toMappingTorus D
  invFun := ofMappingTorus D
  left_inv := ofMappingTorus_toMappingTorus D
  right_inv := toMappingTorus_ofMappingTorus D
  continuous_toFun := continuous_quot_lift _ ((unrolling D).continuous.comp (splitting D).continuous)
  continuous_invFun := continuous_quot_lift _
    ((projection D).continuous.comp ((splitting D).symm.continuous.comp
      ((continuous_quotient_mk'.comp (continuous_fst.div_const _)).prodMk continuous_snd)))

theorem mappingTorusEquiv_projection {n : ℕ} (D : Datum n) (x : Fin n → AddCircle (1 : ℝ)) :
    mappingTorusEquiv D (projection D x) = unrolling D (splitting D x) :=
  rfl

/-- The orbit map is the `m`-fold unrolling in the torus coordinates. -/
theorem cover_square {n : ℕ} (D : Datum n) :
    (mappingTorusEquiv D : C(QuotientSpace D, MappingTorus.Torus (linearPart D))).comp (projection D) =
      (unrolling D).comp (splitting D : C(Fin n → AddCircle (1 : ℝ), AddCircle (1 : ℝ) × KernelTorus D)) := by
  ext x
  rfl

/-! ## The presented group of the affine action -/

/-- The relations of `Π = ⟨t_λ, G | t_λ t_μ = t_{λ+μ}, G t_λ G⁻¹ = t_{Aλ}, Gᵐ = t_v⟩`. -/
def Relations {n : ℕ} (D : Datum n) : Set (FreeGroup ((Fin n → ℤ) ⊕ Unit)) :=
  {w | (∃ lam μ : Fin n → ℤ,
      w = FreeGroup.of (Sum.inl lam) * FreeGroup.of (Sum.inl μ) * (FreeGroup.of (Sum.inl (lam + μ)))⁻¹) ∨
    (∃ lam : Fin n → ℤ,
      w = FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl lam) * (FreeGroup.of (Sum.inr ()))⁻¹ *
        (FreeGroup.of (Sum.inl (D.A.mulVec lam)))⁻¹) ∨
    w = FreeGroup.of (Sum.inr ()) ^ D.m * (FreeGroup.of (Sum.inl D.v))⁻¹}

/-- The presented group `Π`. -/
abbrev Pi {n : ℕ} (D : Datum n) : Type :=
  PresentedGroup (Relations D)

/-- The translation generator `t_λ`. -/
def translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) : Pi D :=
  PresentedGroup.of (Sum.inl lam)

/-- The generator `G` lifting the affine map. -/
def liftGenerator {n : ℕ} (D : Datum n) : Pi D :=
  PresentedGroup.of (Sum.inr ())

theorem translate_mul {n : ℕ} (D : Datum n) (lam μ : Fin n → ℤ) :
    translate D lam * translate D μ = translate D (lam + μ) := by
  have h : PresentedGroup.mk (Relations D)
      (FreeGroup.of (Sum.inl lam) * FreeGroup.of (Sum.inl μ) * (FreeGroup.of (Sum.inl (lam + μ)))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl ⟨lam, μ, rfl⟩))
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem translate_zero {n : ℕ} (D : Datum n) : translate D 0 = 1 := by
  have h := translate_mul D 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

theorem translate_neg {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    translate D (-lam) = (translate D lam)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, translate_mul, neg_add_cancel, translate_zero]

theorem liftGenerator_conj {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    liftGenerator D * translate D lam * (liftGenerator D)⁻¹ = translate D (D.A.mulVec lam) := by
  have h : PresentedGroup.mk (Relations D)
      (FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl lam) * (FreeGroup.of (Sum.inr ()))⁻¹ *
        (FreeGroup.of (Sum.inl (D.A.mulVec lam)))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr (Or.inl ⟨lam, rfl⟩)))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  exact h

theorem liftGenerator_pow_m {n : ℕ} (D : Datum n) : liftGenerator D ^ D.m = translate D D.v := by
  have h : PresentedGroup.mk (Relations D)
      (FreeGroup.of (Sum.inr ()) ^ D.m * (FreeGroup.of (Sum.inl D.v))⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr (Or.inr rfl)))
  rw [map_mul, map_pow, map_inv, mul_inv_eq_one] at h
  exact h

theorem liftGenerator_mul_translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    liftGenerator D * translate D lam = translate D (D.A.mulVec lam) * liftGenerator D := by
  rw [← liftGenerator_conj, inv_mul_cancel_right]

theorem liftGenerator_pow_mul_translate {n : ℕ} (D : Datum n) (k : ℕ) (lam : Fin n → ℤ) :
    liftGenerator D ^ k * translate D lam = translate D ((D.A ^ k).mulVec lam) * liftGenerator D ^ k := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, liftGenerator_mul_translate, ← mul_assoc, ih, pow_succ,
      Matrix.mulVec_mulVec, mul_assoc]

/-! ### The deck action on `ℝⁿ` -/

/-- The real matrix of `A`. -/
def realMatrix {n : ℕ} (D : Datum n) : Matrix (Fin n) (Fin n) ℝ :=
  D.A.map (Int.castRingHom ℝ)

theorem realMatrix_pow {n : ℕ} (D : Datum n) (k : ℕ) : realMatrix D ^ k = (D.A ^ k).map (Int.castRingHom ℝ) := by
  unfold realMatrix
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

theorem realMatrix_pow_m {n : ℕ} (D : Datum n) : realMatrix D ^ D.m = 1 := by
  rw [realMatrix_pow, D.power]
  ext i j
  simp [Matrix.one_apply]

theorem realMatrix_mulVec_cast {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    (realMatrix D).mulVec (fun j => (lam j : ℝ)) = fun j => ((D.A.mulVec lam) j : ℝ) := by
  funext i
  exact (RingHom.map_mulVec (Int.castRingHom ℝ) D.A lam i).symm

/-- The translation `x ↦ x + λ`. -/
def translationHomeo {n : ℕ} (lam : Fin n → ℤ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.addRight (fun j => (lam j : ℝ))

theorem translationHomeo_apply {n : ℕ} (lam : Fin n → ℤ) (x : Fin n → ℝ) :
    translationHomeo lam x = fun j => x j + lam j :=
  rfl

theorem continuous_realMatrix_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun x : Fin n → ℝ => M.mulVec x := by
  refine continuous_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- The shift `v/m` of the affine map. -/
def affineShift {n : ℕ} (D : Datum n) : Fin n → ℝ := fun j => (D.v j : ℝ) / D.m

theorem realMatrix_mulVec_affineShift {n : ℕ} (D : Datum n) :
    (realMatrix D).mulVec (affineShift D) = affineShift D := by
  have h : affineShift D = (1 / (D.m : ℝ)) • fun j => (D.v j : ℝ) := by
    funext j; simp [affineShift, div_eq_inv_mul]
  rw [h, Matrix.mulVec_smul, realMatrix_mulVec_cast, D.fixed]

theorem realMatrix_pow_mulVec_affineShift {n : ℕ} (D : Datum n) (k : ℕ) :
    (realMatrix D ^ k).mulVec (affineShift D) = affineShift D := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, realMatrix_mulVec_affineShift, ih]

/-- The affine map `x ↦ A x + v/m` as a homeomorphism of `ℝⁿ`, with inverse `y ↦ A^{m-1}(y - v/m)`. -/
def affineHomeo {n : ℕ} (D : Datum n) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x := (realMatrix D).mulVec x + affineShift D
  invFun y := (realMatrix D ^ (D.m - 1)).mulVec (y - affineShift D)
  left_inv x := by
    simp only [add_sub_cancel_right, Matrix.mulVec_mulVec, ← pow_succ, Nat.sub_add_cancel D.positive,
      realMatrix_pow_m, Matrix.one_mulVec]
  right_inv y := by
    simp only [Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel D.positive, realMatrix_pow_m,
      Matrix.one_mulVec, sub_add_cancel]
  continuous_toFun := (continuous_realMatrix_mulVec _).add continuous_const
  continuous_invFun := (continuous_realMatrix_mulVec _).comp (continuous_id.sub continuous_const)

theorem affineHomeo_apply {n : ℕ} (D : Datum n) (x : Fin n → ℝ) :
    affineHomeo D x = (realMatrix D).mulVec x + affineShift D :=
  rfl

theorem affineHomeo_symm_apply {n : ℕ} (D : Datum n) (y : Fin n → ℝ) :
    (affineHomeo D).symm y = (realMatrix D ^ (D.m - 1)).mulVec (y - affineShift D) :=
  rfl

theorem affineHomeo_pow_apply {n : ℕ} (D : Datum n) (k : ℕ) (x : Fin n → ℝ) :
    (affineHomeo D ^ k) x = (realMatrix D ^ k).mulVec x + (k : ℝ) • affineShift D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, affineHomeo_apply, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_smul, realMatrix_mulVec_affineShift]
    push_cast
    rw [add_smul, one_smul, add_assoc]

/-- The generators of `Π` as homeomorphisms of `ℝⁿ`. -/
def deckGenerator {n : ℕ} (D : Datum n) : (Fin n → ℤ) ⊕ Unit → ((Fin n → ℝ) ≃ₜ (Fin n → ℝ))
  | Sum.inl lam => translationHomeo lam
  | Sum.inr _ => affineHomeo D

theorem deckGenerator_relations {n : ℕ} (D : Datum n) :
    ∀ r ∈ Relations D, FreeGroup.lift (deckGenerator D) r = 1 := by
  rintro r (⟨lam, μ, rfl⟩ | ⟨lam, rfl⟩ | rfl)
  · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext x
    simp only [deckGenerator, Homeomorph.mul_apply, translationHomeo_apply, Pi.add_apply,
      Int.cast_add]
    ring
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext x i
    simp only [deckGenerator, Homeomorph.mul_apply]
    show (affineHomeo D (translationHomeo lam ((affineHomeo D).symm x))) i = translationHomeo _ x i
    rw [affineHomeo_apply, translationHomeo_apply, affineHomeo_symm_apply, translationHomeo_apply]
    have hx : (fun j => ((realMatrix D ^ (D.m - 1)).mulVec (x - affineShift D)) j + (lam j : ℝ)) =
        (realMatrix D ^ (D.m - 1)).mulVec (x - affineShift D) + fun j => (lam j : ℝ) := rfl
    rw [hx, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel D.positive,
      realMatrix_pow_m, Matrix.one_mulVec, realMatrix_mulVec_cast]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · rw [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, mul_inv_eq_one]
    ext x
    simp only [deckGenerator]
    rw [affineHomeo_pow_apply, realMatrix_pow_m, Matrix.one_mulVec, translationHomeo_apply]
    simp only [Pi.add_apply, Pi.smul_apply, affineShift, smul_eq_mul]
    have hm : (D.m : ℝ) ≠ 0 := by exact_mod_cast D.positive.ne'
    field_simp

/-- The deck action `d : Π → Homeo(ℝⁿ)`. -/
def deckAction {n : ℕ} (D : Datum n) : Pi D →* ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  PresentedGroup.toGroup (deckGenerator_relations D)

theorem deckAction_translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (x : Fin n → ℝ) :
    deckAction D (translate D lam) x = fun j => x j + lam j := by
  rw [deckAction, translate, PresentedGroup.toGroup.of]
  rfl

theorem deckAction_generator {n : ℕ} (D : Datum n) (x : Fin n → ℝ) :
    deckAction D (liftGenerator D) x = (D.A.map (Int.castRingHom ℝ)).mulVec x + fun j => (D.v j : ℝ) / D.m := by
  rw [deckAction, liftGenerator, PresentedGroup.toGroup.of]
  rfl

/-! ### Normal forms in `Π` -/

theorem translate_mul_liftGenerator_pow {n : ℕ} (D : Datum n) (k : ℕ) :
    liftGenerator D ^ (k * D.m) = translate D ((k : ℤ) • D.v) := by
  induction k with
  | zero => simp [translate_zero]
  | succ k ih =>
    rw [Nat.succ_mul, pow_add, ih, liftGenerator_pow_m, translate_mul]
    congr 1
    push_cast
    rw [add_smul, one_smul]

/-- `G^k = t_{(k / m) v} G^{k mod m}`. -/
theorem liftGenerator_pow_eq {n : ℕ} (D : Datum n) (k : ℕ) :
    liftGenerator D ^ k = translate D (((k / D.m : ℕ) : ℤ) • D.v) * liftGenerator D ^ (k % D.m) := by
  conv_lhs => rw [← Nat.div_add_mod k D.m, pow_add, mul_comm D.m (k / D.m), translate_mul_liftGenerator_pow]

theorem normalForm_mul {n : ℕ} (D : Datum n) (lam μ : Fin n → ℤ) (k l : ℕ) :
    translate D lam * liftGenerator D ^ k * (translate D μ * liftGenerator D ^ l) =
      translate D (lam + (D.A ^ k).mulVec μ + (((k + l) / D.m : ℕ) : ℤ) • D.v) *
        liftGenerator D ^ ((k + l) % D.m) := by
  rw [mul_assoc, ← mul_assoc (liftGenerator D ^ k), liftGenerator_pow_mul_translate]
  simp only [← mul_assoc]
  rw [translate_mul, mul_assoc, ← pow_add, liftGenerator_pow_eq D (k + l), ← mul_assoc, translate_mul]

theorem normalForm_exists {n : ℕ} (D : Datum n) (g : Pi D) : ∃ lam : Fin n → ℤ, ∃ k : Fin D.m, g = translate D lam * liftGenerator D ^ k.val := by
  induction g using PresentedGroup.induction_on with
  | H z =>
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨0, ⟨0, D.positive⟩, by simp [translate_zero]⟩
  | of x =>
    rcases x with lam | u
    · exact ⟨lam, ⟨0, D.positive⟩, by
        show PresentedGroup.of (Sum.inl lam) = _
        rw [pow_zero, mul_one]
        rfl⟩
    · refine ⟨((1 / D.m : ℕ) : ℤ) • D.v, ⟨1 % D.m, Nat.mod_lt _ D.positive⟩, ?_⟩
      show liftGenerator D = _
      conv_lhs => rw [← pow_one (liftGenerator D)]
      exact liftGenerator_pow_eq D 1
  | inv_of x _ =>
    rcases x with lam | u
    · refine ⟨-lam, ⟨0, D.positive⟩, ?_⟩
      show (translate D lam)⁻¹ = _
      rw [pow_zero, mul_one, translate_neg]
    · -- `G⁻¹ = t_{-v} G^{m-1}`
      refine ⟨-D.v, ⟨D.m - 1, Nat.sub_lt D.positive one_pos⟩, ?_⟩
      show (liftGenerator D)⁻¹ = _
      rw [inv_eq_iff_mul_eq_one, ← mul_assoc, liftGenerator_mul_translate, Matrix.mulVec_neg,
        D.fixed, mul_assoc, ← pow_succ', Fin.val_mk, Nat.sub_one_add_one D.positive.ne',
        liftGenerator_pow_m, translate_neg, inv_mul_cancel]
  | mul x y hx hy =>
    obtain ⟨lam, k, hk⟩ := hx
    obtain ⟨μ, l, hl⟩ := hy
    refine ⟨lam + (D.A ^ k.val).mulVec μ + (((k.val + l.val) / D.m : ℕ) : ℤ) • D.v,
      ⟨(k.val + l.val) % D.m, Nat.mod_lt _ D.positive⟩, ?_⟩
    show PresentedGroup.mk (Relations D) x * PresentedGroup.mk (Relations D) y = _
    rw [hk, hl, normalForm_mul]

/-- The character `Π → ℤ/m`, `t_λ ↦ 0`, `G ↦ 1`. -/
def cyclicCharacter {n : ℕ} (D : Datum n) : Pi D →* Multiplicative (ZMod D.m) :=
  PresentedGroup.toGroup (f := fun x => match x with
    | Sum.inl _ => 1
    | Sum.inr _ => Multiplicative.ofAdd 1) (by
    rintro r (⟨lam, μ, rfl⟩ | ⟨lam, rfl⟩ | rfl)
    · simp
    · simp
    · rw [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      simp only [inv_one, mul_one, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        ofAdd_zero])

theorem cyclicCharacter_translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    cyclicCharacter D (translate D lam) = 1 := by
  rw [cyclicCharacter, translate, PresentedGroup.toGroup.of]

theorem cyclicCharacter_liftGenerator {n : ℕ} (D : Datum n) :
    cyclicCharacter D (liftGenerator D) = Multiplicative.ofAdd 1 := by
  rw [cyclicCharacter, liftGenerator, PresentedGroup.toGroup.of]

theorem translate_injective {n : ℕ} (D : Datum n) : Function.Injective (translate D) := by
  intro lam μ h
  have := congrArg (fun g => deckAction D g 0) h
  simp only [deckAction_translate] at this
  funext j
  have hj := congrFun this j
  simp only [Pi.zero_apply, zero_add] at hj
  exact_mod_cast hj

theorem normalForm_unique {n : ℕ} (D : Datum n) (lam μ : Fin n → ℤ) (k l : Fin D.m)
    (h : translate D lam * liftGenerator D ^ k.val = translate D μ * liftGenerator D ^ l.val) : lam = μ ∧ k = l := by
  have hk : k = l := by
    have := congrArg (cyclicCharacter D) h
    simp only [map_mul, map_pow, cyclicCharacter_translate, cyclicCharacter_liftGenerator, one_mul,
      ← ofAdd_nsmul, nsmul_eq_mul, mul_one] at this
    have hval := congrArg (fun c : Multiplicative (ZMod D.m) => (Multiplicative.toAdd c).val) this
    simp only [toAdd_ofAdd, ZMod.val_natCast] at hval
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt l.isLt] at hval)
  subst hk
  exact ⟨translate_injective D (mul_right_cancel h), rfl⟩

/-! ### The abelianization of `Π` -/

/-- The cokernel `Λ/(A - 1)Λ`. -/
abbrev LatticeCokernel {n : ℕ} (D : Datum n) : Type :=
  (Fin n → ℤ) ⧸ LinearMap.range (Matrix.toLin' D.A - LinearMap.id)

/-- The abelian group `(Λ/(A-1)Λ ⊕ ℤ)/⟨([v], -m)⟩`. -/
abbrev AbelianPresentation {n : ℕ} (D : Datum n) : Type :=
  (LatticeCokernel D × ℤ) ⧸ Submodule.span ℤ {((Submodule.mkQ (LinearMap.range (Matrix.toLin' D.A - LinearMap.id))) D.v, -(D.m : ℤ))}

/-- The class of `(λ, k)`. -/
def abelianClass {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℤ) : AbelianPresentation D :=
  Submodule.mkQ _ (Submodule.mkQ _ lam,k)

theorem abelianClass_add {n : ℕ} (D : Datum n) (lam μ : Fin n → ℤ) (k l : ℤ) :
    abelianClass D lam k + abelianClass D μ l = abelianClass D (lam + μ) (k + l) := by
  unfold abelianClass
  rw [← map_add, Prod.mk_add_mk, ← map_add]

theorem abelianClass_smul {n : ℕ} (D : Datum n) (c : ℤ) (lam : Fin n → ℤ) (k : ℤ) :
    c • abelianClass D lam k = abelianClass D (c • lam) (c * k) := by
  unfold abelianClass
  rw [← map_smul, Prod.smul_mk, ← map_smul, smul_eq_mul]

theorem abelianClass_eq {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℤ) :
    abelianClass D lam 0 + k • abelianClass D 0 1 = abelianClass D lam k := by
  rw [abelianClass_smul, abelianClass_add, smul_zero, add_zero, mul_one, zero_add]

theorem abelianClass_mulVec {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    abelianClass D (D.A.mulVec lam) 0 = abelianClass D lam 0 := by
  unfold abelianClass
  congr 1
  refine Prod.ext ?_ rfl
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  exact ⟨lam, by simp [Matrix.toLin'_apply]⟩

theorem abelianClass_v {n : ℕ} (D : Datum n) : abelianClass D D.v 0 = abelianClass D 0 D.m := by
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  have h : ((Submodule.mkQ (LinearMap.range (Matrix.toLin' D.A - LinearMap.id))) D.v, (0 : ℤ)) -
      ((Submodule.mkQ (LinearMap.range (Matrix.toLin' D.A - LinearMap.id))) 0, (D.m : ℤ)) =
      ((Submodule.mkQ (LinearMap.range (Matrix.toLin' D.A - LinearMap.id))) D.v, -(D.m : ℤ)) :=
    Prod.ext (by simp) (by simp)
  rw [h]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem abelianGenerator_relations {n : ℕ} (D : Datum n) :
    ∀ r ∈ Relations D, FreeGroup.lift (fun x : (Fin n → ℤ) ⊕ Unit => match x with
      | Sum.inl lam => Multiplicative.ofAdd (abelianClass D lam 0)
      | Sum.inr _ => Multiplicative.ofAdd (abelianClass D 0 1)) r = 1 := by
  rintro r (⟨lam, μ, rfl⟩ | ⟨lam, rfl⟩ | rfl)
  · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    dsimp only
    rw [mul_inv_eq_one, ← ofAdd_add, abelianClass_add, add_zero]
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    dsimp only
    rw [mul_inv_eq_one, mul_inv_cancel_comm, abelianClass_mulVec]
  · rw [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    dsimp only
    rw [mul_inv_eq_one, ← ofAdd_nsmul, abelianClass_v, ← natCast_zsmul, abelianClass_smul, smul_zero,
      mul_one]

/-- `Π → Π_ab`, through the presentation. -/
def toAbelianPresentation {n : ℕ} (D : Datum n) : Pi D →* Multiplicative (AbelianPresentation D) :=
  PresentedGroup.toGroup (abelianGenerator_relations D)

theorem toAbelianPresentation_translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    toAbelianPresentation D (translate D lam) = Multiplicative.ofAdd (abelianClass D lam 0) := by
  rw [toAbelianPresentation, translate, PresentedGroup.toGroup.of]

theorem toAbelianPresentation_liftGenerator {n : ℕ} (D : Datum n) :
    toAbelianPresentation D (liftGenerator D) = Multiplicative.ofAdd (abelianClass D 0 1) := by
  rw [toAbelianPresentation, liftGenerator, PresentedGroup.toGroup.of]

theorem translate_zpow {n : ℕ} (D : Datum n) (c : ℤ) (lam : Fin n → ℤ) :
    translate D (c • lam) = translate D lam ^ c := by
  induction c using Int.induction_on with
  | zero => simp [translate_zero]
  | succ k ih => rw [add_smul, one_smul, ← translate_mul, ih, zpow_add_one]
  | pred k ih => rw [sub_smul, one_smul, sub_eq_add_neg, ← translate_mul, translate_neg, ih, zpow_sub_one]

/-- The additive map `Λ → Π_ab`, `λ ↦ [t_λ]`. -/
def translateAb {n : ℕ} (D : Datum n) : (Fin n → ℤ) →ₗ[ℤ] Additive (Abelianization (Pi D)) where
  toFun lam := Additive.ofMul (Abelianization.of (translate D lam))
  map_add' lam μ := by
    show Additive.ofMul (Abelianization.of (translate D (lam + μ))) = _
    rw [← translate_mul, map_mul, ofMul_mul]
  map_smul' c lam := by
    show Additive.ofMul (Abelianization.of (translate D (c • lam))) =
      c • Additive.ofMul (Abelianization.of (translate D lam))
    rw [← ofMul_zpow, ← map_zpow, translate_zpow]

theorem translateAb_apply {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    translateAb D lam = Additive.ofMul (Abelianization.of (translate D lam)) :=
  rfl

theorem translateAb_mulVec {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    translateAb D (D.A.mulVec lam) = translateAb D lam := by
  rw [translateAb_apply, translateAb_apply, ← liftGenerator_conj]
  simp only [map_mul, map_inv, ofMul_mul, ofMul_inv, add_neg_cancel_comm]

/-- `Λ/(A-1)Λ → Π_ab`. -/
def cokernelAb {n : ℕ} (D : Datum n) : LatticeCokernel D →ₗ[ℤ] Additive (Abelianization (Pi D)) :=
  Submodule.liftQ _ (translateAb D) (by
    rintro _ ⟨lam, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, map_sub,
      translateAb_mulVec, sub_self])

/-- `(Λ/(A-1)Λ ⊕ ℤ) → Π_ab`. -/
def pairAb {n : ℕ} (D : Datum n) : (LatticeCokernel D × ℤ) →ₗ[ℤ] Additive (Abelianization (Pi D)) :=
  (cokernelAb D).comp (LinearMap.fst ℤ _ _) +
    (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul (Abelianization.of (liftGenerator D)))).comp
      (LinearMap.snd ℤ _ _)

theorem pairAb_apply {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℤ) :
    pairAb D (Submodule.mkQ _ lam, k) =
      Additive.ofMul (Abelianization.of (translate D lam)) +
        k • Additive.ofMul (Abelianization.of (liftGenerator D)) := by
  simp only [pairAb, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, cokernelAb, Submodule.mkQ_apply, Submodule.liftQ_apply,
    LinearMap.toSpanSingleton_apply, translateAb_apply]

theorem pairAb_apply' {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℤ) :
    pairAb D (Submodule.mkQ _ lam, k) =
      Additive.ofMul (Abelianization.of (translate D lam * liftGenerator D ^ k)) := by
  rw [pairAb_apply, map_mul, map_zpow, ofMul_mul, ofMul_zpow]

theorem span_le_ker_pairAb {n : ℕ} (D : Datum n) :
    Submodule.span ℤ {((Submodule.mkQ (LinearMap.range (Matrix.toLin' D.A - LinearMap.id))) D.v, -(D.m : ℤ))} ≤
      LinearMap.ker (pairAb D) := by
  rw [Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rw [SetLike.mem_coe, LinearMap.mem_ker, pairAb_apply', zpow_neg, zpow_natCast, liftGenerator_pow_m,
    mul_inv_cancel, map_one, ofMul_one]

theorem toAbelianPresentation_normalForm {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℤ) :
    Multiplicative.toAdd (toAbelianPresentation D (translate D lam * liftGenerator D ^ k)) =
      abelianClass D lam k := by
  rw [map_mul, map_zpow, toAbelianPresentation_translate, toAbelianPresentation_liftGenerator,
    toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, abelianClass_eq]

theorem exists_normalForm_zpow {n : ℕ} (D : Datum n) (g : Pi D) :
    ∃ lam : Fin n → ℤ, ∃ k : ℤ, g = translate D lam * liftGenerator D ^ k := by
  obtain ⟨lam, k, hk⟩ := normalForm_exists D g
  exact ⟨lam, k.val, by rw [hk, zpow_natCast]⟩

/-- `Π_ab ≃ (Λ/(A-1)Λ ⊕ ℤ)/⟨([v], -m)⟩`. -/
def abelianEquiv {n : ℕ} (D : Datum n) : Additive (Abelianization (Pi D)) ≃+ AbelianPresentation D where
  toFun a := Multiplicative.toAdd (Abelianization.lift (toAbelianPresentation D) (Additive.toMul a))
  invFun := Submodule.liftQ _ (pairAb D) (span_le_ker_pairAb D)
  left_inv a := by
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective a
    induction g using QuotientGroup.induction_on with
    | H g =>
    obtain ⟨lam, k, rfl⟩ := exists_normalForm_zpow D g
    show Submodule.liftQ _ (pairAb D) _ (Multiplicative.toAdd (Abelianization.lift (toAbelianPresentation D)
      (Abelianization.of (translate D lam * liftGenerator D ^ k)))) = _
    have h1 : Submodule.liftQ _ (pairAb D) (span_le_ker_pairAb D)
        (Submodule.mkQ _ (Submodule.mkQ _ lam, k)) = pairAb D (Submodule.mkQ _ lam, k) :=
      Submodule.liftQ_apply _ _ _
    rw [Abelianization.lift_apply_of, toAbelianPresentation_normalForm, abelianClass, h1, pairAb_apply']
    rfl
  right_inv b := by
    obtain ⟨⟨x, k⟩, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨lam, rfl⟩ := Submodule.mkQ_surjective _ x
    have h1 : Submodule.liftQ _ (pairAb D) (span_le_ker_pairAb D)
        (Submodule.mkQ _ (Submodule.mkQ _ lam, k)) = pairAb D (Submodule.mkQ _ lam, k) :=
      Submodule.liftQ_apply _ _ _
    show Multiplicative.toAdd (Abelianization.lift (toAbelianPresentation D)
      (Additive.toMul (Submodule.liftQ _ (pairAb D) (span_le_ker_pairAb D)
        (Submodule.mkQ _ (Submodule.mkQ _ lam, k))))) = _
    rw [h1, pairAb_apply', toMul_ofMul, Abelianization.lift_apply_of, toAbelianPresentation_normalForm]
    rfl
  map_add' a b := by
    simp only [toMul_add, map_mul, toAdd_mul]

theorem abelianEquiv_translate {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    abelianEquiv D (Additive.ofMul (Abelianization.of (translate D lam))) = abelianClass D lam 0 := by
  show Multiplicative.toAdd (toAbelianPresentation D (translate D lam)) = _
  rw [toAbelianPresentation_translate, toAdd_ofAdd]

theorem abelianEquiv_generator {n : ℕ} (D : Datum n) :
    abelianEquiv D (Additive.ofMul (Abelianization.of (liftGenerator D))) = abelianClass D 0 1 := by
  show Multiplicative.toAdd (toAbelianPresentation D (liftGenerator D)) = _
  rw [toAbelianPresentation_liftGenerator, toAdd_ofAdd]

/-! ### Characters of `Π` -/

/-- The restriction of a character `Π → ℤ` to the lattice of translations. -/
def characterRestriction {n : ℕ} (D : Datum n) :
    Additive (Pi D →* Multiplicative ℤ) →+ ((Fin n → ℤ) →ₗ[ℤ] ℤ) where
  toFun χ :=
    { toFun := fun lam => Multiplicative.toAdd (Additive.toMul χ (translate D lam))
      map_add' := fun lam μ => by
        rw [← translate_mul, map_mul, toAdd_mul]
      map_smul' := fun c lam => by
        rw [translate_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
        rfl }
  map_zero' := by
    apply LinearMap.ext
    intro lam
    rfl
  map_add' χ ψ := by
    apply LinearMap.ext
    intro lam
    rfl

theorem characterRestriction_apply {n : ℕ} (D : Datum n) (χ : Pi D →* Multiplicative ℤ) (lam : Fin n → ℤ) :
    characterRestriction D (Additive.ofMul χ) lam = Multiplicative.toAdd (χ (translate D lam)) :=
  rfl

theorem characterRestriction_range {n : ℕ} (D : Datum n) :
    Set.range (characterRestriction D) = {ξ | (∀ lam, ξ (D.A.mulVec lam) = ξ lam) ∧ (D.m : ℤ) ∣ ξ D.v} := by
  ext ξ
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨χ, rfl⟩ := Additive.ofMul.surjective χ
    refine ⟨fun lam => ?_, ?_⟩
    · rw [characterRestriction_apply, characterRestriction_apply, ← liftGenerator_conj]
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, add_neg_cancel_comm]
    · refine ⟨Multiplicative.toAdd (χ (liftGenerator D)), ?_⟩
      rw [characterRestriction_apply, ← liftGenerator_pow_m, map_pow, toAdd_pow, nsmul_eq_mul]
  · rintro ⟨hA, c, hc⟩
    let f : (Fin n → ℤ) ⊕ Unit → Multiplicative ℤ := fun x => match x with
      | Sum.inl lam => Multiplicative.ofAdd (ξ lam)
      | Sum.inr _ => Multiplicative.ofAdd c
    have hf : ∀ r ∈ Relations D, FreeGroup.lift f r = 1 := by
      rintro r (⟨lam, μ, rfl⟩ | ⟨lam, rfl⟩ | rfl)
      · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of]
        dsimp only [f]
        rw [mul_inv_eq_one, ← ofAdd_add, ← map_add]
      · rw [map_mul, map_mul, map_mul, map_inv, map_inv, FreeGroup.lift_apply_of,
          FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        dsimp only [f]
        rw [mul_inv_eq_one, mul_inv_cancel_comm, hA]
      · rw [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
        dsimp only [f]
        rw [mul_inv_eq_one, ← ofAdd_nsmul, hc, nsmul_eq_mul]
    refine ⟨Additive.ofMul (PresentedGroup.toGroup hf), ?_⟩
    apply LinearMap.ext
    intro lam
    rw [characterRestriction_apply, translate, PresentedGroup.toGroup.of]
    rfl

end AffineCyclicQuotient

/-! ## The mapping torus of a conjugate homeomorphism -/

namespace MappingTorus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The conjugate `e ∘ f ∘ e⁻¹` of a homeomorphism `f` of `X` by `e : X ≃ₜ Y`. -/
abbrev conj (e : X ≃ₜ Y) (f : X ≃ₜ X) : Y ≃ₜ Y :=
  e.symm.trans (f.trans e)

theorem conj_apply (e : X ≃ₜ Y) (f : X ≃ₜ X) (y : Y) : conj e f y = e (f (e.symm y)) :=
  rfl

/-- Conjugation is a group homomorphism of the homeomorphism groups. -/
def conjHom (e : X ≃ₜ Y) : (X ≃ₜ X) →* (Y ≃ₜ Y) where
  toFun := conj e
  map_one' := by ext y; simp
  map_mul' f g := by ext y; simp [Homeomorph.mul_apply]

theorem conj_zpow (e : X ≃ₜ Y) (f : X ≃ₜ X) (k : ℤ) : conj e f ^ k = conj e (f ^ k) :=
  (map_zpow (conjHom e) f k).symm

theorem deck_conj (e : X ≃ₜ Y) (f : X ≃ₜ X) (n : ℤ) (p : ℝ × X) :
    deck (conj e f) n (Prod.map id e p) = Prod.map id e (deck f n p) := by
  simp only [deck, Prod.map, id, conj_zpow]
  rw [conj_apply, Homeomorph.symm_apply_apply]

theorem deck_conj_symm (e : X ≃ₜ Y) (f : X ≃ₜ X) (n : ℤ) (q : ℝ × Y) :
    deck f n (Prod.map id e.symm q) = Prod.map id e.symm (deck (conj e f) n q) := by
  simp only [deck, Prod.map, id, conj_zpow]
  rw [conj_apply, Homeomorph.symm_apply_apply]

/-- The mapping torus of `f` is the mapping torus of its conjugate `e ∘ f ∘ e⁻¹`. -/
def conjugate (e : X ≃ₜ Y) (f : X ≃ₜ X) : Torus f ≃ₜ Torus (conj e f) where
  toFun := Quotient.map' (Prod.map id e) (by
    rintro p q ⟨n, rfl⟩
    exact ⟨n, deck_conj e f n p⟩)
  invFun := Quotient.map' (Prod.map id e.symm) (by
    rintro p q ⟨n, rfl⟩
    exact ⟨n, deck_conj_symm e f n p⟩)
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h p =>
      change Quotient.mk'' (Prod.map id e.symm (Prod.map id e p)) = Quotient.mk'' p
      simp [Prod.map]
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h p =>
      change Quotient.mk'' (Prod.map id e (Prod.map id e.symm p)) = Quotient.mk'' p
      simp [Prod.map]
  continuous_toFun := (continuous_id.prodMap e.continuous).quotient_map' _
  continuous_invFun := (continuous_id.prodMap e.symm.continuous).quotient_map' _

theorem conjugate_mk (e : X ≃ₜ Y) (f : X ≃ₜ X) (p : ℝ × X) :
    conjugate e f (MappingTorus.mk f p) = MappingTorus.mk (conj e f) (p.1, e p.2) :=
  rfl

end MappingTorus

end
