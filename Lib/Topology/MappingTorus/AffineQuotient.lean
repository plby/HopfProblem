/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.CoverTransfer
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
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

/-! ### The covering `ℝⁿ → T/⟨g⟩` and its deck group

The composite `ℝⁿ → Tⁿ → T/⟨g⟩` is the quotient map of the deck action of `Π` on `ℝⁿ`: two
points have the same image exactly when they differ by an element of `Π`, and since the real
extension of `γ` moves by `γ(λ) + kσ/m` under `t_λ Gᵏ`, small boxes are disjoint from their
translates.  Hence it is a covering map (`isQuotientCoveringMap_universalProjection`), and the
deck action identifies `Π` with the group of homeomorphisms of `ℝⁿ` over `T/⟨g⟩` (`deckEquiv`). -/

/-- The universal projection `ℝⁿ → Tⁿ → T/⟨g⟩`. -/
def universalProjection {n : ℕ} (D : Datum n) : C(Fin n → ℝ, QuotientSpace D) :=
  (projection D).comp ⟨fun x j => (x j : AddCircle (1 : ℝ)), by fun_prop⟩

theorem universalProjection_apply {n : ℕ} (D : Datum n) (x : Fin n → ℝ) :
    universalProjection D x = projection D (fun j => (x j : AddCircle (1 : ℝ))) :=
  rfl

/-- Two real vectors have the same image in the torus exactly when they differ by an integer
vector. -/
theorem torusCoe_eq_iff {n : ℕ} (x y : Fin n → ℝ) :
    ((fun j => (x j : AddCircle (1 : ℝ))) = fun j => (y j : AddCircle (1 : ℝ))) ↔
      ∃ lam : Fin n → ℤ, x = fun j => y j + lam j := by
  constructor
  · intro h
    have hj : ∀ j, ∃ k : ℤ, x j = y j + k := by
      intro j
      have h' : ((x j - y j : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, congrFun h j, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h'
      exact ⟨k, by rw [zsmul_eq_mul, mul_one] at hk; linarith⟩
    choose lam hlam using hj
    exact ⟨lam, funext hlam⟩
  · rintro ⟨lam, rfl⟩
    funext j
    rw [AddCircle.coe_add]
    have : ((lam j : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨lam j, by rw [zsmul_eq_mul, mul_one]⟩
    rw [this, add_zero]

/-- The affine generator of the torus lifts to the affine map of `ℝⁿ`. -/
theorem generator_torusCoe {n : ℕ} (D : Datum n) (x : Fin n → ℝ) :
    generator D (fun j => (x j : AddCircle (1 : ℝ))) =
      fun j => (affineHomeo D x j : AddCircle (1 : ℝ)) := by
  rw [generator_apply]
  funext i
  rw [affineTorusMap_apply, torusMap_apply, affineHomeo_apply]
  simp only [Pi.add_apply, affineShift, realMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.coe_castRingHom, AddCircle.coe_add]
  congr 1
  rw [show (((∑ j, (D.A i j : ℝ) * x j : ℝ)) : AddCircle (1 : ℝ)) =
      ∑ j, (((D.A i j : ℝ) * x j : ℝ) : AddCircle (1 : ℝ)) from
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem generator_zpow_torusCoe {n : ℕ} (D : Datum n) (k : ℤ) (x : Fin n → ℝ) :
    (generator D ^ k) (fun j => (x j : AddCircle (1 : ℝ))) =
      fun j => ((affineHomeo D ^ k) x j : AddCircle (1 : ℝ)) := by
  have hc : ∀ (f : (Fin n → AddCircle (1 : ℝ)) ≃ₜ (Fin n → AddCircle (1 : ℝ)))
      (g : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)),
      (∀ x : Fin n → ℝ, f (fun j => (x j : AddCircle (1 : ℝ))) = fun j => (g x j : AddCircle (1 : ℝ))) →
      ∀ x : Fin n → ℝ, f.symm (fun j => (x j : AddCircle (1 : ℝ))) =
        fun j => (g.symm x j : AddCircle (1 : ℝ)) := by
    intro f g h x
    rw [Homeomorph.symm_apply_eq, h, Homeomorph.apply_symm_apply]
  have hn : ∀ k : ℕ, ∀ x : Fin n → ℝ, (generator D ^ k) (fun j => (x j : AddCircle (1 : ℝ))) =
      fun j => ((affineHomeo D ^ k) x j : AddCircle (1 : ℝ)) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Homeomorph.mul_apply, ih, generator_torusCoe, pow_succ', Homeomorph.mul_apply]
  cases k with
  | ofNat k => exact hn k x
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc]
    exact hc _ _ (hn (k + 1)) x

/-- The deck action of the generators. -/
theorem deckAction_liftGenerator_zpow {n : ℕ} (D : Datum n) (k : ℤ) :
    deckAction D (liftGenerator D ^ k) = affineHomeo D ^ k := by
  rw [map_zpow]
  rfl

/-- Two points of `ℝⁿ` have the same image in `T/⟨g⟩` exactly when they differ by an element of
`Π`. -/
theorem universalProjection_eq_iff {n : ℕ} (D : Datum n) (x y : Fin n → ℝ) :
    universalProjection D x = universalProjection D y ↔ ∃ g : Pi D, deckAction D g y = x := by
  constructor
  · intro h
    have hr : Relation.EqvGen (fun x y => generator D x = y) (fun j => (x j : AddCircle (1 : ℝ)))
        (fun j => (y j : AddCircle (1 : ℝ))) := Quotient.exact h
    have hk : ∀ a b, Relation.EqvGen (fun x y => generator D x = y) a b →
        ∃ k : ℤ, (generator D ^ k) b = a := by
      intro a b hab
      induction hab with
      | rel a b h => exact ⟨-1, by rw [← h, zpow_neg_one, Homeomorph.inv_apply,
          Homeomorph.symm_apply_apply]⟩
      | refl a => exact ⟨0, rfl⟩
      | symm a b _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨-k, by rw [← hk, ← Homeomorph.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      | trans a b c _ _ ih₁ ih₂ =>
        obtain ⟨k, hk⟩ := ih₁
        obtain ⟨l, hl⟩ := ih₂
        exact ⟨k + l, by rw [zpow_add, Homeomorph.mul_apply, hl, hk]⟩
    obtain ⟨k, hk⟩ := hk _ _ hr
    rw [generator_zpow_torusCoe] at hk
    obtain ⟨lam, hlam⟩ := (torusCoe_eq_iff _ _).mp hk.symm
    refine ⟨translate D lam * liftGenerator D ^ k, ?_⟩
    rw [map_mul, Homeomorph.mul_apply, deckAction_liftGenerator_zpow, deckAction_translate, hlam]
  · rintro ⟨g, rfl⟩
    obtain ⟨lam, k, rfl⟩ := normalForm_exists D g
    rw [map_mul, Homeomorph.mul_apply, deckAction_translate, map_pow, universalProjection_apply,
      universalProjection_apply]
    have h₁ : (fun j => ((fun i => (deckAction D (liftGenerator D) ^ k.val) y i + lam i) j :
        AddCircle (1 : ℝ))) = fun j => ((deckAction D (liftGenerator D) ^ k.val) y j : AddCircle (1 : ℝ)) :=
      (torusCoe_eq_iff _ _).mpr ⟨lam, rfl⟩
    rw [h₁]
    have h₂ := deckAction_liftGenerator_zpow D k.val
    rw [zpow_natCast, map_pow] at h₂
    rw [h₂, ← generator_zpow_torusCoe]
    clear h₁ h₂
    induction (k.val : ℕ) with
    | zero => rfl
    | succ j ih =>
      rw [Nat.cast_succ, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, projection_generator, ih]


/-- The real extension `x ↦ ∑ γ(eⱼ) xⱼ` of the invariant character. -/
def realCharge {n : ℕ} (D : Datum n) (x : Fin n → ℝ) : ℝ :=
  ∑ j, (D.γ (Pi.single j 1) : ℝ) * x j

theorem realCharge_add {n : ℕ} (D : Datum n) (x y : Fin n → ℝ) :
    realCharge D (x + y) = realCharge D x + realCharge D y := by
  simp only [realCharge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem realCharge_smul {n : ℕ} (D : Datum n) (c : ℝ) (x : Fin n → ℝ) :
    realCharge D (c • x) = c * realCharge D x := by
  simp only [realCharge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem realCharge_cast {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) :
    realCharge D (fun j => (lam j : ℝ)) = D.γ lam := by
  rw [character_eq_sum D.γ lam, realCharge]
  push_cast
  rfl

/-- The real extension of `γ` is invariant under `A`. -/
theorem realCharge_realMatrix {n : ℕ} (D : Datum n) (x : Fin n → ℝ) :
    realCharge D ((realMatrix D).mulVec x) = realCharge D x := by
  have hcol : ∀ j, ∑ i, (D.γ (Pi.single i 1) : ℝ) * (D.A i j : ℝ) = D.γ (Pi.single j 1) := by
    intro j
    have h := D.invariant (Pi.single j 1)
    rw [character_eq_sum D.γ (D.A.mulVec (Pi.single j 1))] at h
    have h' : ∀ i, D.A.mulVec (Pi.single j 1) i = D.A i j := fun i => by
      simp [Matrix.mulVec_single]
    simp only [h'] at h
    exact_mod_cast h
  simp only [realCharge, realMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Int.coe_castRingHom, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hcol j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem realCharge_realMatrix_pow {n : ℕ} (D : Datum n) (k : ℕ) (x : Fin n → ℝ) :
    realCharge D ((realMatrix D ^ k).mulVec x) = realCharge D x := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, realCharge_realMatrix, ih]

theorem realCharge_affineShift {n : ℕ} (D : Datum n) :
    realCharge D (affineShift D) = D.σ / D.m := by
  have h : affineShift D = (1 / (D.m : ℝ)) • fun j => (D.v j : ℝ) := by
    funext j
    simp [affineShift, div_eq_inv_mul]
  rw [h, realCharge_smul, realCharge_cast, D.primitive]
  ring

/-- Under `t_λ Gᵏ` the real charge moves by `γ(λ) + kσ/m`. -/
theorem realCharge_deckAction {n : ℕ} (D : Datum n) (lam : Fin n → ℤ) (k : ℕ) (x : Fin n → ℝ) :
    realCharge D (deckAction D (translate D lam * liftGenerator D ^ k) x) =
      realCharge D x + D.γ lam + k * D.σ / D.m := by
  have h := deckAction_liftGenerator_zpow D k
  rw [zpow_natCast, zpow_natCast] at h
  rw [map_mul, Homeomorph.mul_apply, h, deckAction_translate, affineHomeo_pow_apply]
  have hs : (fun j => ((realMatrix D ^ k).mulVec x + (k : ℝ) • affineShift D) j + (lam j : ℝ)) =
      ((realMatrix D ^ k).mulVec x + (k : ℝ) • affineShift D) + fun j => (lam j : ℝ) := rfl
  rw [hs, realCharge_add, realCharge_add, realCharge_smul, realCharge_realMatrix_pow,
    realCharge_affineShift, realCharge_cast]
  ring

/-- The real charge is Lipschitz for the sup distance. -/
theorem abs_realCharge_sub_le {n : ℕ} (D : Datum n) (x y : Fin n → ℝ) :
    |realCharge D x - realCharge D y| ≤ (∑ j, |(D.γ (Pi.single j 1) : ℝ)|) * dist x y := by
  have h : realCharge D x - realCharge D y = ∑ j, (D.γ (Pi.single j 1) : ℝ) * (x j - y j) := by
    simp only [realCharge, ← Finset.sum_sub_distrib, mul_sub]
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist x y j))
    (abs_nonneg _)

/-- An element of `Π` moving some point by less than `1` in every coordinate and changing the
real charge by less than `1/m` is the identity. -/
theorem eq_one_of_small_displacement {n : ℕ} (D : Datum n) (g : Pi D) (x : Fin n → ℝ)
    (hc : |realCharge D (deckAction D g x) - realCharge D x| < 1 / D.m)
    (hd : ∀ j, |deckAction D g x j - x j| < 1) : g = 1 := by
  obtain ⟨lam, k, rfl⟩ := normalForm_exists D g
  have hm : (0 : ℝ) < D.m := by exact_mod_cast D.positive
  rw [realCharge_deckAction] at hc
  have hc' : |((D.m * D.γ lam + k.val * D.σ : ℤ) : ℝ)| < 1 := by
    have : ((D.m * D.γ lam + k.val * D.σ : ℤ) : ℝ) =
        D.m * (realCharge D x + D.γ lam + k.val * D.σ / D.m - realCharge D x) := by
      push_cast
      field_simp
      ring
    rw [this, abs_mul, abs_of_pos hm]
    calc (D.m : ℝ) * |_| < D.m * (1 / D.m) := mul_lt_mul_of_pos_left hc hm
      _ = 1 := by field_simp
  have hz : D.m * D.γ lam + k.val * D.σ = 0 := by
    have := (abs_lt.mp hc')
    have h1 : -1 < D.m * D.γ lam + k.val * D.σ := by exact_mod_cast this.1
    have h2 : D.m * D.γ lam + k.val * D.σ < 1 := by exact_mod_cast this.2
    omega
  have hk : k.val = 0 := by
    have hσ : D.σ * D.σ = 1 := sign_mul_self D
    have hk' : (k.val : ℤ) = D.m * (-(D.γ lam) * D.σ) := by
      linear_combination D.σ * hz - k.val * hσ
    have hlt : (k.val : ℤ) < D.m := by exact_mod_cast k.isLt
    have hge : (0 : ℤ) ≤ k.val := by positivity
    rcases lt_trichotomy (-(D.γ lam) * D.σ) 0 with h | h | h
    · nlinarith
    · rw [h, mul_zero] at hk'
      exact_mod_cast hk'
    · nlinarith
  have hk0 : k = ⟨0, D.positive⟩ := Fin.ext hk
  subst hk0
  have hlam : lam = 0 := by
    funext j
    have := hd j
    simp only [pow_zero, mul_one, deckAction_translate] at this
    simp only [add_sub_cancel_left] at this
    have h1 : -1 < (lam j : ℝ) := (abs_lt.mp this).1
    have h2 : (lam j : ℝ) < 1 := (abs_lt.mp this).2
    have h1' : -1 < lam j := by exact_mod_cast h1
    have h2' : lam j < 1 := by exact_mod_cast h2
    simp only [Pi.zero_apply]
    omega
  rw [hlam, translate_zero, pow_zero, mul_one]

/-- `Π` acts on `ℝⁿ` through the deck action. -/
instance deckMulAction {n : ℕ} (D : Datum n) : MulAction (Pi D) (Fin n → ℝ) where
  smul g x := deckAction D g x
  one_smul x := by
    show deckAction D 1 x = x
    rw [map_one]
    rfl
  mul_smul g h x := by
    show deckAction D (g * h) x = deckAction D g (deckAction D h x)
    rw [map_mul]
    rfl

theorem smul_eq_deckAction {n : ℕ} (D : Datum n) (g : Pi D) (x : Fin n → ℝ) :
    g • x = deckAction D g x :=
  rfl

/-- **The universal projection `ℝⁿ → T/⟨g⟩` is the quotient covering map of the deck action
of `Π`.** -/
theorem isQuotientCoveringMap_universalProjection {n : ℕ} (D : Datum n) :
    IsQuotientCoveringMap (universalProjection D) (Pi D) where
  toIsQuotientMap := by
    have h₁ : Topology.IsQuotientMap
        (fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ))) :=
      (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
    exact isQuotientMap_quotient_mk'.comp h₁
  continuous_const_smul g := (deckAction D g).continuous
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [universalProjection_eq_iff]
    rfl
  disjoint e := by
    set C : ℝ := ∑ j, |(D.γ (Pi.single j 1) : ℝ)|
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hm : (0 : ℝ) < D.m := by exact_mod_cast D.positive
    set ε : ℝ := min (1 / 2) (1 / (4 * D.m * (C + 1)))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    refine ⟨Metric.ball e ε, Metric.ball_mem_nhds e hε, fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ => ?_⟩
    have hd : dist (deckAction D g y) y < 2 * ε := by
      calc dist (deckAction D g y) y ≤ dist (deckAction D g y) e + dist e y := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (Metric.mem_ball.mp hgy) (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
        _ = 2 * ε := by ring
    apply eq_one_of_small_displacement D g y
    · calc |realCharge D (deckAction D g y) - realCharge D y| ≤ C * dist (deckAction D g y) y :=
            abs_realCharge_sub_le D _ _
        _ ≤ C * (2 * ε) := mul_le_mul_of_nonneg_left hd.le hC
        _ ≤ (C + 1) * (2 * (1 / (4 * D.m * (C + 1)))) := by
            apply mul_le_mul (by linarith) (by linarith [min_le_right (1 / 2 : ℝ) (1 / (4 * D.m * (C + 1)))])
              (by positivity) (by positivity)
        _ = 1 / (2 * D.m) := by
            field_simp
            ring
        _ < 1 / D.m := by
            apply one_div_lt_one_div_of_lt hm
            linarith
    · intro j
      rw [← Real.dist_eq]
      calc dist (deckAction D g y j) (y j) ≤ dist (deckAction D g y) y := dist_le_pi_dist _ _ j
        _ < 2 * ε := hd
        _ ≤ 2 * (1 / 2) := by linarith [min_le_left (1 / 2 : ℝ) (1 / (4 * D.m * (C + 1)))]
        _ = 1 := by norm_num

/-- The deck group of the universal projection: homeomorphisms of `ℝⁿ` over `T/⟨g⟩`. -/
def Deck {n : ℕ} (D : Datum n) : Subgroup ((Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :=
  { carrier := {h | ∀ x, universalProjection D (h x) = universalProjection D x}
    one_mem' := fun _ => rfl
    mul_mem' := fun {a b} ha hb x => by
      show universalProjection D (a (b x)) = _
      rw [ha, hb]
    inv_mem' := fun {a} ha x => by
      show universalProjection D (a.symm x) = _
      conv_rhs => rw [← a.apply_symm_apply x]
      rw [ha] }

theorem deckAction_mem_deck {n : ℕ} (D : Datum n) (g : Pi D) : deckAction D g ∈ Deck D :=
  fun _ => (universalProjection_eq_iff D _ _).mpr ⟨g, rfl⟩

/-- The deck action as a homomorphism into the deck group. -/
def deckHom {n : ℕ} (D : Datum n) : Pi D →* Deck D :=
  (deckAction D).codRestrict (Deck D) (deckAction_mem_deck D)

theorem deckHom_bijective {n : ℕ} (D : Datum n) : Function.Bijective (deckHom D) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    have h0 : deckAction D g 0 = 0 :=
      congrArg (fun h : Deck D => (h : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) 0) hg
    have hm : (0 : ℝ) < D.m := by exact_mod_cast D.positive
    apply eq_one_of_small_displacement D g 0
    · rw [h0, sub_self, abs_zero]
      positivity
    · intro j
      rw [h0, sub_self, abs_zero]
      exact one_pos
  · rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := (universalProjection_eq_iff D (h 0) 0).mp (hh 0)
    refine ⟨g, Subtype.ext ?_⟩
    have hcov := (isQuotientCoveringMap_universalProjection D).isCoveringMap
    have := hcov.eq_of_comp_eq (deckAction D g).continuous h.continuous
      (funext fun x => (deckAction_mem_deck D g x).trans (hh x).symm) 0 hg
    exact DFunLike.coe_injective this

/-- **The deck group**: the deck action is an isomorphism of `Π` onto the group of
homeomorphisms of `ℝⁿ` over `T/⟨g⟩`. -/
def deckEquiv {n : ℕ} (D : Datum n) : Pi D ≃* Deck D :=
  MulEquiv.ofBijective (deckHom D) (deckHom_bijective D)

theorem deckEquiv_val {n : ℕ} (D : Datum n) (g : Pi D) :
    (deckEquiv D g : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) = deckAction D g :=
  rfl

/-- The deck action is free: two elements of `Π` carrying `0` to the same point are equal. -/
theorem deckAction_zero_injective {n : ℕ} (D : Datum n) {g h : Pi D}
    (e : deckAction D g 0 = deckAction D h 0) : g = h := by
  apply (deckHom_bijective D).1
  apply Subtype.ext
  apply DFunLike.coe_injective
  have hcov := (isQuotientCoveringMap_universalProjection D).isCoveringMap
  exact hcov.eq_of_comp_eq (deckAction D g).continuous (deckAction D h).continuous
    (funext fun y => (deckAction_mem_deck D g y).trans (deckAction_mem_deck D h y).symm) 0 e

/-- The fundamental group of `T/⟨g⟩` is anti-isomorphic to `Π`: with the multiplication of
`FundamentalGroup` (`γ * γ' = γ'.trans γ`), a loop goes to the element of `Π` carrying `0` to the
endpoint of its lift at `0`. -/
def endpointEquivOp {n : ℕ} (D : Datum n) :
    FundamentalGroup (QuotientSpace D) (universalProjection D 0) ≃* (Pi D)ᵐᵒᵖ :=
  (isQuotientCoveringMap_universalProjection D).fundamentalGroupEquiv
    (⟨0, rfl⟩ : universalProjection D ⁻¹' {universalProjection D 0})

theorem endpointEquivOp_lift {n : ℕ} (D : Datum n)
    (p : Path (universalProjection D 0) (universalProjection D 0))
    (x : Fin n → ℝ) (q : Path (0 : Fin n → ℝ) x)
    (hq : ∀ t, universalProjection D (q t) = p t) :
    deckAction D (endpointEquivOp D (Path.Homotopic.Quotient.mk p)).unop 0 = x := by
  have hcov := (isQuotientCoveringMap_universalProjection D).isCoveringMap
  have h := (isQuotientCoveringMap_universalProjection D).unop_fundamentalGroupToMulOpposite_smul
    (e := (⟨0, rfl⟩ : universalProjection D ⁻¹' {universalProjection D 0}))
    (γ := Path.Homotopic.Quotient.mk p)
  rw [smul_eq_deckAction] at h
  refine h.trans ?_
  have hlift : (q : C(unitInterval, Fin n → ℝ)) = hcov.liftPath (p : C(unitInterval, _)) 0
      (by simp) := by
    rw [hcov.eq_liftPath_iff']
    exact ⟨funext hq, q.source⟩
  show hcov.liftPath (p : C(unitInterval, _)) 0 _ 1 = x
  rw [← hlift]
  exact q.target

section LatticeCovering

/-! ### The restriction square in degree one

The torus `Tⁿ` is the quotient of `ℝⁿ` by the translations of `ℤⁿ`, so `π₁(Tⁿ, 0) ≃ ℤⁿ` by the
endpoint of the lift at `0`; a degree-one class of `T/⟨g⟩` pulled back to `Tⁿ` restricts, as a
character, along the translations `t_λ ∈ Π`. -/

/-- `T/⟨g⟩` is path connected. -/
instance quotientPathConnected {n : ℕ} (D : Datum n) : PathConnectedSpace (QuotientSpace D) :=
  inferInstance

/-- The translation action of the lattice `ℤⁿ` on `ℝⁿ`. -/
@[instance_reducible] def latticeAddAction (n : ℕ) : AddAction (Fin n → ℤ) (Fin n → ℝ) where
  vadd a x := fun j => x j + a j
  zero_vadd x := by
    funext j
    show x j + ((0 : Fin n → ℤ) j : ℝ) = x j
    simp
  add_vadd a b x := by
    funext j
    show x j + ((a + b) j : ℝ) = (x j + (b j : ℝ)) + (a j : ℝ)
    rw [Pi.add_apply]
    push_cast
    ring

attribute [local instance] latticeAddAction

theorem latticeAddAction_vadd (n : ℕ) (a : Fin n → ℤ) (x : Fin n → ℝ) :
    a +ᵥ x = fun j => x j + a j :=
  rfl

/-- `ℝⁿ → Tⁿ` is the quotient covering map of the translation action of `ℤⁿ`. -/
theorem isAddQuotientCoveringMap_torus (n : ℕ) :
    IsAddQuotientCoveringMap (fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ))) (Fin n → ℤ) where
  toIsQuotientMap :=
    (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  continuous_const_vadd a := by
    show Continuous (fun x : Fin n → ℝ => fun j => x j + (a j : ℝ))
    fun_prop
  apply_eq_iff_mem_orbit {x y} := by
    rw [torusCoe_eq_iff, AddAction.mem_orbit_iff]
    constructor
    · rintro ⟨lam, hl⟩
      exact ⟨lam, hl.symm⟩
    · rintro ⟨lam, hl⟩
      exact ⟨lam, hl.symm⟩
  disjoint x := by
    refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num),
      fun a ⟨_, ⟨y, hy, rfl⟩, hay⟩ => ?_⟩
    have hd : dist (a +ᵥ y) y < 1 := by
      calc dist (a +ᵥ y) y ≤ dist (a +ᵥ y) x + dist x y := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hay)
            (by rw [dist_comm]; exact Metric.mem_ball.mp hy)
        _ = 1 := by norm_num
    funext j
    have hj : dist ((a +ᵥ y) j) (y j) < 1 := lt_of_le_of_lt (dist_le_pi_dist _ _ j) hd
    rw [latticeAddAction_vadd, Real.dist_eq, add_sub_cancel_left] at hj
    have : |a j| < 1 := by exact_mod_cast hj
    exact Int.abs_lt_one_iff.mp this

/-- The endpoint of the lift at `0`: `π₁(Tⁿ, 0) ≃ ℤⁿ`. -/
def torusEndpoint (n : ℕ) : FundamentalGroup (Fin n → AddCircle (1 : ℝ)) 0 ≃* Multiplicative (Fin n → ℤ) :=
  ((isAddQuotientCoveringMap_torus n).fundamentalGroupEquiv ⟨0, rfl⟩).trans MulOpposite.opMulEquiv.symm

theorem torusEndpoint_lift (n : ℕ) (p : Path (0 : Fin n → AddCircle (1 : ℝ)) 0)
    (a : Fin n → ℤ) (q : Path (0 : Fin n → ℝ) (fun j => (a j : ℝ)))
    (hq : ∀ t j, (q t j : AddCircle (1 : ℝ))=p t j) :
    torusEndpoint n (Path.Homotopic.Quotient.mk p) = Multiplicative.ofAdd a := by
  have hcov := (isAddQuotientCoveringMap_torus n).isCoveringMap
  have h := (isAddQuotientCoveringMap_torus n).unop_fundamentalGroupToMulOpposite_smul
    (e := (⟨0, rfl⟩ : (fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ))) ⁻¹' {0}))
    (γ := Path.Homotopic.Quotient.mk p)
  have hlift : (q : C(unitInterval, Fin n → ℝ)) = hcov.liftPath (p : C(unitInterval, _)) 0
      (p.source.trans rfl) := by
    rw [hcov.eq_liftPath_iff']
    exact ⟨funext fun t => funext fun j => hq t j, q.source⟩
  have hend : (↑(hcov.monodromy (Path.Homotopic.Quotient.mk p)
      (⟨0, rfl⟩ : (fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ))) ⁻¹' {0})) : Fin n → ℝ) =
      fun j => (a j : ℝ) := by
    show hcov.liftPath (p : C(unitInterval, _)) 0 _ 1 = _
    rw [← hlift]
    exact q.target
  change MulOpposite.unop ((isAddQuotientCoveringMap_torus n).fundamentalGroupToMulOpposite _
    (Path.Homotopic.Quotient.mk p)) = Multiplicative.ofAdd a
  set g : Multiplicative (Fin n → ℤ) := MulOpposite.unop
    ((isAddQuotientCoveringMap_torus n).fundamentalGroupToMulOpposite
      (⟨0, rfl⟩ : (fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ))) ⁻¹' {0})
      (Path.Homotopic.Quotient.mk p)) with hg
  apply Multiplicative.toAdd.injective
  funext j
  have hj : ((0 : Fin n → ℝ) j + (Multiplicative.toAdd g j : ℝ)) = (a j : ℝ) :=
    congrFun (h.trans hend) j
  rw [Pi.zero_apply, zero_add] at hj
  exact_mod_cast hj

/-- A character of `π₁(T/⟨g⟩, [0])` as a character of `Π`, through the endpoint
anti-isomorphism (the target is commutative). -/
def endpointCharacter {n : ℕ} (D : Datum n)
    (χ : FundamentalGroup (QuotientSpace D) (universalProjection D 0) →* Multiplicative ℤ) :
    Pi D →* Multiplicative ℤ where
  toFun g := χ ((endpointEquivOp D).symm (MulOpposite.op g))
  map_one' := by rw [MulOpposite.op_one, map_one, map_one]
  map_mul' g h := by rw [MulOpposite.op_mul, map_mul, map_mul, mul_comm]

theorem endpointCharacter_apply {n : ℕ} (D : Datum n)
    (χ : FundamentalGroup (QuotientSpace D) (universalProjection D 0) →* Multiplicative ℤ) (g : Pi D) :
    endpointCharacter D χ g = χ ((endpointEquivOp D).symm (MulOpposite.op g)) :=
  rfl

/-- **The restriction square**: the character of the pullback of `c` to `Tⁿ`, on the lattice,
is the restriction of the character of `c` along the translations of `Π`. -/
theorem restriction_square {n : ℕ} (D : Datum n) (c : Coh (TopCat.of (QuotientSpace D)) 1) (a : Fin n → ℤ) :
    Multiplicative.toAdd (Additive.toMul (SingularCohomologyCoverTransfer.degreeOneCharacter
      (torus n) 0 (pullback (TopCat.ofHom (projection D)) 1 c)) ((torusEndpoint n).symm (Multiplicative.ofAdd a))) =
    characterRestriction D (Additive.ofMul (endpointCharacter D (Additive.toMul
      (SingularCohomologyCoverTransfer.degreeOneCharacter
        (TopCat.of (QuotientSpace D)) (universalProjection D 0) c)))) a := by
  set a' : Fin n → ℝ := fun j => (a j : ℝ) with ha'
  set q : Path (0 : Fin n → ℝ) a' := Path.segment 0 a' with hq
  have h1 : (fun j => (a' j : AddCircle (1 : ℝ))) = (0 : Fin n → AddCircle (1 : ℝ)) := by
    funext j
    rw [Pi.zero_apply, AddCircle.coe_eq_zero_iff]
    exact ⟨a j, by simp [ha']⟩
  let pT : Path (0 : Fin n → AddCircle (1 : ℝ)) 0 :=
    (q.map (by fun_prop : Continuous fun x : Fin n → ℝ => fun j => (x j : AddCircle (1 : ℝ)))).cast
      rfl h1.symm
  let pS : Path (universalProjection D 0) (universalProjection D 0) :=
    (pT.map (projection D).continuous).cast rfl rfl
  have hT : (torusEndpoint n).symm (Multiplicative.ofAdd a) = FundamentalGroup.fromPath ⟦pT⟧ :=
    (MulEquiv.symm_apply_eq (torusEndpoint n)).mpr
      (torusEndpoint_lift n pT a q fun t j => rfl).symm
  have hg : (endpointEquivOp D (FundamentalGroup.fromPath ⟦pS⟧)).unop = translate D a := by
    apply deckAction_zero_injective
    rw [deckAction_translate]
    refine (endpointEquivOp_lift D pS a' q (fun t => rfl)).trans ?_
    funext j
    simp [ha']
  have hS : (endpointEquivOp D).symm (MulOpposite.op (translate D a)) =
      FundamentalGroup.fromPath ⟦pS⟧ :=
    (MulEquiv.symm_apply_eq (endpointEquivOp D)).mpr (by rw [← hg, MulOpposite.op_unop])
  have eT := SingularCohomologyCoverTransfer.degreeOneCharacter_loop (torus n) 0
    (pullback (TopCat.ofHom (projection D)) 1 c) pT
  have eS := SingularCohomologyCoverTransfer.degreeOneCharacter_loop (TopCat.of (QuotientSpace D))
    (universalProjection D 0) c pS
  rw [hT, characterRestriction_apply, endpointCharacter_apply, hS]
  refine eT.trans (Eq.trans (evaluation_natural (TopCat.ofHom (projection D)) 1 c
    (SingularChains.loopHomologyClass pT)) (Eq.trans ?_ eS.symm))
  exact congrArg (evaluation (TopCat.of (QuotientSpace D)) 1 c)
    (SingularChains.inducedHomology_loopHomologyClass (projection D) 0 pT)

end LatticeCovering

/-! ### The image of `H¹(T/⟨g⟩)` in `H¹(T)`

A degree-one class of the torus is determined by its periods on the coordinate loops, and the
character of the class on the endpoint class of `a ∈ ℤⁿ` is its period on `ℓ_a`. Hence the pullback
of a class of `T/⟨g⟩` is the character class of the restriction of its character to the lattice,
and the image of the pullback consists of the character classes of the lattice functionals that are
`A`-invariant and divisible by `m` on `v`. -/

/-- The character of a degree-one class of `Tⁿ` on the endpoint class of `a` is its period on the
coordinate loop `ℓ_a`. -/
theorem degreeOneCharacter_torusEndpoint (n : ℕ) (x : Coh (torus n) 1) (a : Fin n → ℤ) :
    Multiplicative.toAdd (Additive.toMul (SingularCohomologyCoverTransfer.degreeOneCharacter
      (torus n) 0 x) ((torusEndpoint n).symm (Multiplicative.ofAdd a))) =
      evaluation (torus n) 1 x (torusH1 n a) := by
  have hT : (torusEndpoint n).symm (Multiplicative.ofAdd a) =
      FundamentalGroup.fromPath ⟦PeriodTorusHigherHomology.coordinatePeriodLoop n a⟧ :=
    (MulEquiv.symm_apply_eq (torusEndpoint n)).mpr
      (torusEndpoint_lift n _ a (Path.segment 0 fun j => (a j : ℝ)) fun t j => by
        rw [PeriodTorusHigherHomology.coordinatePeriodLoop_apply]
        simp [Path.segment_apply, AffineMap.lineMap_apply_module]).symm
  rw [hT]
  refine (SingularCohomologyCoverTransfer.degreeOneCharacter_loop (torus n) 0 x _).trans ?_
  exact (congrArg (evaluation (torus n) 1 x)
    (PeriodTorusHigherHomology.coordinateH1_apply n a)).symm

/-- The coefficient vector of a lattice functional. -/
def latticeVector {n : ℕ} (ξ : (Fin n → ℤ) →ₗ[ℤ] ℤ) : Fin n → ℤ :=
  fun j => ξ (Pi.single j 1)

theorem latticeVector_apply {n : ℕ} (ξ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (j : Fin n) :
    latticeVector ξ j = ξ (Pi.single j 1) :=
  rfl

theorem latticeVector_dot {n : ℕ} (ξ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (a : Fin n → ℤ) :
    ∑ j, latticeVector ξ j * a j = ξ a := by
  rw [LinearMap.pi_apply_eq_sum_univ ξ a]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm, latticeVector_apply]
  congr 2
  funext k
  simp [Pi.single_apply, eq_comm]

/-- The pullback of a degree-one class along `T → T/⟨g⟩` is the character class of the restriction
of its character to the lattice. -/
theorem pullback_projection_eq {n : ℕ} (D : Datum n) (c : Coh (TopCat.of (QuotientSpace D)) 1) :
    pullback (TopCat.ofHom (projection D)) 1 c =
      characterClass n (latticeVector (characterRestriction D (Additive.ofMul (endpointCharacter D
        (Additive.toMul (SingularCohomologyCoverTransfer.degreeOneCharacter
          (TopCat.of (QuotientSpace D)) (universalProjection D 0) c)))))) := by
  apply torusCoh_one_ext
  intro w
  rw [characterClass_torusH1, latticeVector_dot, ← restriction_square,
    degreeOneCharacter_torusEndpoint]

/-- A character of `Π` as a character of `π₁(T/⟨g⟩, [0])`, through the endpoint anti-isomorphism. -/
def oppositeCharacter {n : ℕ} (D : Datum n) (χ : Pi D →* Multiplicative ℤ) :
    FundamentalGroup (QuotientSpace D) (universalProjection D 0) →* Multiplicative ℤ :=
  (MulOpposite.opMulEquiv.symm.toMonoidHom.comp (MonoidHom.op χ)).comp (endpointEquivOp D).toMonoidHom

theorem endpointCharacter_oppositeCharacter {n : ℕ} (D : Datum n) (χ : Pi D →* Multiplicative ℤ) :
    endpointCharacter D (oppositeCharacter D χ) = χ := by
  apply MonoidHom.ext
  intro g
  rw [endpointCharacter_apply]
  show MulOpposite.opMulEquiv.symm (MonoidHom.op χ
    (endpointEquivOp D ((endpointEquivOp D).symm (MulOpposite.op g)))) = χ g
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- **The image of `H¹(T/⟨g⟩)` in `H¹(T)`**: the character classes of the lattice functionals `ξ`
with `ξ ∘ A = ξ` and `m ∣ ξ(v)`. -/
theorem mem_range_pullback_projection_iff {n : ℕ} (D : Datum n) (x : Coh (torus n) 1) :
    x ∈ LinearMap.range (pullback (TopCat.ofHom (projection D)) 1) ↔
      ∃ ξ : (Fin n → ℤ) →ₗ[ℤ] ℤ, (∀ lam, ξ (D.A.mulVec lam) = ξ lam) ∧ (D.m : ℤ) ∣ ξ D.v ∧
        x = characterClass n (latticeVector ξ) := by
  constructor
  · rintro ⟨c, rfl⟩
    have hmem : characterRestriction D (Additive.ofMul (endpointCharacter D
        (Additive.toMul (SingularCohomologyCoverTransfer.degreeOneCharacter
          (TopCat.of (QuotientSpace D)) (universalProjection D 0) c)))) ∈
        Set.range (characterRestriction D) := ⟨_, rfl⟩
    rw [characterRestriction_range] at hmem
    exact ⟨_, hmem.1, hmem.2, pullback_projection_eq D c⟩
  · rintro ⟨ξ, hA, hv, rfl⟩
    have hmem : ξ ∈ Set.range (characterRestriction D) := by
      rw [characterRestriction_range]
      exact ⟨hA, hv⟩
    obtain ⟨χ, hχ⟩ := hmem
    refine ⟨(SingularCohomologyCoverTransfer.degreeOneCharacter (TopCat.of (QuotientSpace D))
      (universalProjection D 0)).symm (Additive.ofMul (oppositeCharacter D (Additive.toMul χ))), ?_⟩
    rw [pullback_projection_eq, AddEquiv.apply_symm_apply, toMul_ofMul,
      endpointCharacter_oppositeCharacter, ofMul_toMul, hχ]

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
