/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Integral linear algebra of a cyclic action

The integral splitting of a lattice along a primitive character: for a character `γ : M → ℤ` and
a vector `v` with `γ v = σ = ±1`, `M = ℤ v ⊕ ker γ`, by `x = σ γ(x) v + (x - σ γ(x) v)` uniquely
(`primitiveCharacterEquiv`).
-/

@[expose] public section

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix

namespace CyclicIntegralAlgebra

/-- `σ² = 1` for `σ = ±1`. -/
theorem sign_mul_self {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The splitting `M ≃ ℤ × ker γ`, `x ↦ (σ γ(x), x - σ γ(x) v)`, for a character `γ` and a vector
`v` with `γ v = σ = ±1`. -/
def primitiveCharacterEquiv {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) : M ≃ₗ[ℤ] (ℤ × LinearMap.ker γ) where
  toFun x := (σ * γ x, ⟨x - (σ * γ x) • v, by
    rw [LinearMap.mem_ker, map_sub, map_zsmul, zsmul_eq_mul, Int.cast_id, hv]
    linear_combination (-(γ x)) * sign_mul_self hσ⟩)
  invFun p := p.1 • v + p.2
  map_add' x y := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (x + y) = σ * γ x + σ * γ y
      rw [map_add, mul_add]
    · show x + y - (σ * γ (x + y)) • v = x - (σ * γ x) • v + (y - (σ * γ y) • v)
      rw [map_add, mul_add, add_zsmul]
      abel
  map_smul' c x := by
    obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (c • x) = c • (σ * γ x)
      rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id]
      ring
    · show c • x - (σ * γ (c • x)) • v = c • (x - (σ * γ x) • v)
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id, zsmul_sub, ← mul_zsmul]
      congr 2
      ring
  left_inv x := by
    show (σ * γ x) • v + (x - (σ * γ x) • v) = x
    abel
  right_inv p := by
    obtain ⟨n, k, hk⟩ := p
    have hk' : γ k = 0 := LinearMap.mem_ker.mp hk
    have hγ : γ (n • v + k) = n * σ := by
      rw [map_add, map_zsmul, hk', add_zero, zsmul_eq_mul, Int.cast_id, hv]
    have hσn : σ * (n * σ) = n := by linear_combination n * sign_mul_self hσ
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show σ * γ (n • v + k) = n
      rw [hγ, hσn]
    · show n • v + k - (σ * γ (n • v + k)) • v = k
      rw [hγ, hσn]
      abel

/-- The inverse of the splitting: `(n, k) ↦ n v + k`. -/
theorem primitiveCharacterEquiv_symm {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (n : ℤ) (k : LinearMap.ker γ) :
    (primitiveCharacterEquiv γ v σ hσ hv).symm (n, k) = n • v + k :=
  rfl

/-- The first component of the splitting is `σ γ(x)`. -/
theorem primitiveCharacterEquiv_fst {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (x : M) : (primitiveCharacterEquiv γ v σ hσ hv x).1 = σ * γ x :=
  rfl

/-- The second component of the splitting is `x - σ γ(x) v`. -/
theorem primitiveCharacterEquiv_snd {M : Type u} [AddCommGroup M] [Module ℤ M]
    (γ : M →ₗ[ℤ] ℤ) (v : M) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hv : γ v = σ) (x : M) :
    ((primitiveCharacterEquiv γ v σ hσ hv x).2 : M) = x - (σ * γ x) • v :=
  rfl

/-! ## Lattice determinant identities and descent obstructions -/

/-- The index of the image of a nonsingular integer matrix is the absolute value of its
determinant. -/
theorem matrix_index {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℤ) (hP : P.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' P)) = P.det.natAbs :=
  (Matrix.natAbs_det_eq_natCard_quotient_range_toLin' P hP).symm

/-- `det (Pᵀ Q P) = (det P)² det Q`. -/
theorem gram_det {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℤ) :
    (P.transpose * Q * P).det = P.det ^ 2 * Q.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- `det (Pᵀ Q R) = det P · det R · det Q`. -/
theorem mixed_gram_det {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q R : Matrix ι ι ℤ) :
    (P.transpose * Q * R).det = P.det * R.det * Q.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- If the Gram matrix of `Q` on the columns of `P` is `m` times a unimodular matrix, then
`[ℤⁿ : P ℤⁿ]² · |det Q| = |m|ⁿ`. -/
theorem scaled_perfect_index {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q U : Matrix ι ι ℤ) (m : ℤ) (hP : P.det ≠ 0) (hU : IsUnit U.det)
    (hform : P.transpose * Q * P = m • U) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' P)) ^ 2 * Q.det.natAbs =
      m.natAbs ^ Fintype.card ι := by
  have h1 := congrArg Matrix.det hform
  rw [gram_det, Matrix.det_smul] at h1
  have hU1 : U.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hU
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, hU1, mul_one] at h2
  rw [matrix_index P hP]
  exact h2

/-- The mixed form of `scaled_perfect_index`: `[ℤⁿ : P ℤⁿ] · [ℤⁿ : R ℤⁿ] · |det Q| = |m|ⁿ`. -/
theorem scaled_perfect_mixed_index {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P Q R U : Matrix ι ι ℤ) (m : ℤ) (hP : P.det ≠ 0) (hR : R.det ≠ 0)
    (hU : IsUnit U.det) (hform : P.transpose * Q * R = m • U) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' P)) *
        Nat.card ((ι → ℤ) ⧸ LinearMap.range (Matrix.toLin' R)) * Q.det.natAbs =
      m.natAbs ^ Fintype.card ι := by
  have h1 := congrArg Matrix.det hform
  rw [mixed_gram_det, Matrix.det_smul] at h1
  have hU1 : U.det.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hU
  have h2 := congrArg Int.natAbs h1
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, hU1, mul_one] at h2
  rw [matrix_index P hP, matrix_index R hR]
  exact h2

/-- A vector pairing with a vector of `L` to a value not divisible by `m` is not in `L` when the
pairing is divisible by `m` on `L`. -/
theorem pairing_obstructs {M : Type u} [AddCommGroup M] [Module ℤ M]
    (L : Submodule ℤ M) (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (m : ℤ)
    (hB : ∀ x ∈ L, ∀ y ∈ L, m ∣ B x y)
    (q y : M) (hy : y ∈ L) (hnot : ¬ m ∣ B q y) : q ∉ L :=
  fun hq => hnot (hB q hq y hy)

/-- A vector whose square is an odd multiple of `m` is not in `L` when the squares on `L` are even
multiples of `m`. -/
theorem odd_square_obstructs {M : Type u} [AddCommGroup M] [Module ℤ M]
    (L : Submodule ℤ M) (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (m : ℤ) (hm : m ≠ 0)
    (heven : ∀ x ∈ L, ∃ z : ℤ, B x x = m * (2 * z))
    (q : M) (k : ℤ) (hk : Odd k) (hq : B q q = m * k) : q ∉ L := by
  intro hqL
  obtain ⟨z, hz⟩ := heven q hqL
  have h : k = 2 * z := mul_left_cancel₀ hm (hq.symm.trans hz)
  exact (Int.not_even_iff_odd.mpr hk) ⟨z, by omega⟩

/-- In a sublattice of index two, the intersection with the line through a vector `q ∉ L` is the
line through `2 q`. -/
theorem index_two_line {M : Type u} [AddCommGroup M] [Module ℤ M]
    (L : Submodule ℤ M) (hindex : Nat.card (M ⧸ L) = 2) (q : M) (hq : q ∉ L) :
    L ⊓ Submodule.span ℤ ({q} : Set M) =
      Submodule.span ℤ ({(2 : ℤ) • q} : Set M) := by
  obtain rfl := Subsingleton.elim ‹Module ℤ M› (AddCommGroup.toIntModule M)
  have : Finite (M ⧸ L) := Nat.finite_of_card_ne_zero (by rw [hindex]; exact two_ne_zero)
  have h2 : (2 : ℤ) • q ∈ L := by
    have hcard : Nat.card (M ⧸ L) • (Submodule.Quotient.mk q : M ⧸ L) = 0 := card_nsmul_eq_zero'
    rw [hindex] at hcard
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    have h22 : ((2 : ℤ) • (Submodule.Quotient.mk q : M ⧸ L)) =
        (2 : ℕ) • (Submodule.Quotient.mk q : M ⧸ L) := by
      rw [← natCast_zsmul]; rfl
    rw [h22]
    exact hcard
  apply le_antisymm
  · intro x hx
    obtain ⟨hxL, hxq⟩ := Submodule.mem_inf.mp hx
    obtain ⟨n, rfl⟩ := Submodule.mem_span_singleton.mp hxq
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [Submodule.mem_span_singleton]
      exact ⟨k, by rw [smul_smul, hk]; ring_nf⟩
    · exfalso
      apply hq
      have : q = n • q - k • ((2 : ℤ) • q) := by
        rw [smul_smul, hk, add_smul, one_smul, mul_comm]
        abel
      rw [this]
      exact L.sub_mem hxL (L.smul_mem k h2)
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.mem_inf.mpr ⟨h2, Submodule.mem_span_singleton.mpr ⟨2, rfl⟩⟩

/-- The linear map of a matrix is matrix-vector multiplication. -/
theorem matrix_range_representation {ι : Type u} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℤ) (x : ι → ℤ) : Matrix.toLin' P x = P.mulVec x :=
  rfl

/-! ## The periodic resolution of a finite cyclic group -/

/-- The periodic free resolution `⋯ → R → R → R → k` of the trivial module over a finite cyclic
group with generator `g`: odd differentials `g - 1`, even positive differentials the norm. -/
def periodicResolution (k : Type u) {G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    CategoryTheory.ProjectiveResolution (Rep.trivial k G k) :=
  Rep.FiniteCyclicGroup.resolution k g hg

theorem periodicResolution_complex (k : Type u) {G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (periodicResolution k g hg).complex =
      (Rep.FiniteCyclicGroup.chainComplexFunctor k g).obj (Rep.leftRegular k G) :=
  rfl

/-- `Hom(P_*, A)` is the periodic complex `A → A → A → ⋯` with differentials `g - 1` and the
norm, by evaluation at `1`. -/
def periodicHomIso {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    (periodicResolution k g hg).complex.linearYonedaObj k A ≅
      Rep.FiniteCyclicGroup.moduleCatCochainComplex A g :=
  Rep.FiniteCyclicGroup.homResolutionIso A g hg

theorem periodic_d {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (g : G) (n : ℕ) :
    (Rep.FiniteCyclicGroup.moduleCatCochainComplex A g).d n (n + 1) =
      if Even n then ModuleCat.ofHom (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap
      else ModuleCat.ofHom A.norm.hom.toLinearMap :=
  by simp [Rep.FiniteCyclicGroup.moduleCatCochainComplex, HomologicalComplex.alternatingConst]

theorem norm_apply {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (a : A) : A.norm.hom a = ∑ g : G, A.ρ g a :=
  by simp [Rep.norm, Representation.norm]

/-- The integral recurrence: for `Σⱼ aⱼ = 0`, `bⱼ = -Σ_{k ≤ j} aₖ` solves `(s - 1) b = a`. -/
theorem cyclic_coefficient_recurrence (m : ℕ) (hm : 0 < m) (a : Fin m → ℤ)
    (ha : ∑ j, a j = 0) :
    let b : Fin m → ℤ := fun j => - ∑ k ∈ Finset.range (j.val + 1), a ⟨k % m, Nat.mod_lt _ hm⟩
    ∀ j : Fin m, b ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩ - b j = a j := by
  intro b j
  have hfull : ∑ k ∈ Finset.range m, a ⟨k % m, Nat.mod_lt _ hm⟩ = 0 := by
    rw [← ha, ← Fin.sum_univ_eq_sum_range (fun k => a ⟨k % m, Nat.mod_lt _ hm⟩)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hj : a ⟨j.val % m, Nat.mod_lt _ hm⟩ = a j := congrArg a (Fin.ext (Nat.mod_eq_of_lt j.isLt))
  rcases Nat.eq_zero_or_pos j.val with h0 | hpos
  · have hidx : (j.val + m - 1) % m = m - 1 := by
      rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hb1 : b ⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩ = 0 := by
      show - ∑ k ∈ Finset.range ((j.val + m - 1) % m + 1), a ⟨k % m, Nat.mod_lt _ hm⟩ = 0
      rw [hidx, Nat.sub_add_cancel hm, hfull, neg_zero]
    have hb2 : b j = - a j := by
      show - ∑ k ∈ Finset.range (j.val + 1), a ⟨k % m, Nat.mod_lt _ hm⟩ = - a j
      rw [h0, Finset.sum_range_one, ← hj, h0]
    rw [hb1, hb2, zero_sub, neg_neg]
  · have hidx : (j.val + m - 1) % m = j.val - 1 := by
      rw [show j.val + m - 1 = (j.val - 1) + m by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    show - ∑ k ∈ Finset.range ((j.val + m - 1) % m + 1), a ⟨k % m, Nat.mod_lt _ hm⟩ -
      - ∑ k ∈ Finset.range (j.val + 1), a ⟨k % m, Nat.mod_lt _ hm⟩ = a j
    rw [hidx, Nat.sub_add_cancel hpos, Finset.sum_range_succ, hj]
    ring

/-- Sums over a finite cyclic group are sums over the powers `gʲ`, `j < |G|`. -/
theorem sum_generator_powers {G : Type u} [CommGroup G] [Fintype G] {M : Type v}
    [AddCommMonoid M] (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (f : G → M) :
    ∑ h : G, f h = ∑ j ∈ Finset.range (Fintype.card G), f (g ^ j) := by
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  rw [← hord, ← Finset.sum_image (f := f) (g := fun j => g ^ j)
    (fun a ha b hb h => pow_injOn_Iio_orderOf (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)]
  refine Finset.sum_congr (Finset.eq_univ_of_forall fun h => ?_).symm fun _ _ => rfl
  exact (mem_powers_iff_mem_range_orderOf).mp (mem_powers_iff_mem_zpowers.mpr (hg h))

theorem norm_generator_powers {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) :
    A.norm.hom.toLinearMap = ∑ j ∈ Finset.range (Fintype.card G), (A.ρ g) ^ j := by
  ext a
  change A.norm.hom a = _
  rw [norm_apply, sum_generator_powers g hg (fun h => A.ρ h a), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_pow]

theorem toMatrix_pow {k : Type u} [CommRing k] {M : Type v} [AddCommGroup M] [Module k M]
    {ι : Type w} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M) (f : M →ₗ[k] M) (j : ℕ) :
    LinearMap.toMatrix b b (f ^ j) = (LinearMap.toMatrix b b f) ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, LinearMap.toMatrix_one]
  | succ j ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]

theorem norm_matrix {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g)
    {ι : Type v} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k A) :
    LinearMap.toMatrix b b A.norm.hom.toLinearMap =
      ∑ j ∈ Finset.range (Fintype.card G), (LinearMap.toMatrix b b (A.ρ g)) ^ j := by
  rw [norm_generator_powers A g hg, map_sum]
  exact Finset.sum_congr rfl fun j _ => toMatrix_pow b _ j

/-! ## Positive multiples in a torsion-free group -/

/-- Multiplication by a positive integer `m` is injective on a torsion-free abelian group. -/
theorem positive_nsmul_injective {Q : Type u} [AddCommGroup Q] [IsAddTorsionFree Q]
    (m : ℕ) (hm : 0 < m) : Function.Injective (fun q : Q => m • q) :=
  IsAddTorsionFree.nsmul_right_injective (Nat.pos_iff_ne_zero.mp hm)

/-! ## The power norm -/

/-- The norm `1 + C + ⋯ + C^{m-1}` of an endomorphism `C`. -/
def powerNorm {A : Type u} [AddCommGroup A] (C : A →ₗ[ℤ] A) (m : ℕ) : A →ₗ[ℤ] A :=
    ∑ j ∈ Finset.range m, C^j

/-! ## Norm on coinvariants -/

section Norm

variable {A : Type u} [AddCommGroup A]

theorem powerNorm_mul_sub (C : A →ₗ[ℤ] A) (m : ℕ) :
    powerNorm C m * (C - 1) = C ^ m - 1 := by
  induction m with
  | zero => simp [powerNorm]
  | succ m ih =>
    rw [powerNorm, Finset.sum_range_succ, add_mul, ← powerNorm, ih, pow_succ, mul_sub, mul_one,
      ← pow_succ]
    abel

theorem sub_mul_powerNorm (C : A →ₗ[ℤ] A) (m : ℕ) :
    (C - 1) * powerNorm C m = C ^ m - 1 := by
  induction m with
  | zero => simp [powerNorm]
  | succ m ih =>
    rw [powerNorm, Finset.sum_range_succ, mul_add, ← powerNorm, ih, pow_succ', sub_mul, one_mul]
    abel

theorem pow_toLinearMap (C : A ≃ₗ[ℤ] A) (m : ℕ) : C.toLinearMap ^ m = (C ^ m).toLinearMap := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, ih, pow_succ]
    rfl

theorem powerNorm_sub_eq_zero (C : A ≃ₗ[ℤ] A) (m : ℕ) (hC : C ^ m = 1) (a : A) :
    powerNorm C.toLinearMap m ((C.toLinearMap - LinearMap.id : A →ₗ[ℤ] A) a) = 0 := by
  have h := LinearMap.congr_fun (powerNorm_mul_sub C.toLinearMap m) a
  rw [pow_toLinearMap, hC] at h
  exact h.trans (by simp)

theorem sub_powerNorm_eq_zero (C : A ≃ₗ[ℤ] A) (m : ℕ) (hC : C ^ m = 1) (a : A) :
    (C.toLinearMap - LinearMap.id : A →ₗ[ℤ] A) (powerNorm C.toLinearMap m a) = 0 := by
  have h := LinearMap.congr_fun (sub_mul_powerNorm C.toLinearMap m) a
  rw [pow_toLinearMap, hC] at h
  exact h.trans (by simp)

set_option linter.unusedVariables false in
/-- The norm `N̄ : A/(C - 1)A → ker(C - 1)` of an automorphism with `C^m = 1`. -/
def normOnCoinvariants {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) :
    (A ⧸ LinearMap.range (C.toLinearMap - LinearMap.id)) →ₗ[ℤ] LinearMap.ker (C.toLinearMap - LinearMap.id) :=
  (LinearMap.range (C.toLinearMap - LinearMap.id)).liftQ
    ((powerNorm C.toLinearMap m).codRestrict _ (fun a => sub_powerNorm_eq_zero C m hC a))
    (by
      rintro _ ⟨a, rfl⟩
      rw [LinearMap.mem_ker]
      exact Subtype.ext (powerNorm_sub_eq_zero C m hC a))

theorem normOnCoinvariants_mk {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) (a : A) :
    (normOnCoinvariants C m hm hC (Submodule.Quotient.mk a)).val = powerNorm C.toLinearMap m a :=
  rfl

theorem pow_mk_eq (C : A ≃ₗ[ℤ] A) (j : ℕ) (a : A) :
    (Submodule.Quotient.mk ((C.toLinearMap ^ j) a) :
      A ⧸ LinearMap.range (C.toLinearMap - LinearMap.id)) = Submodule.Quotient.mk a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, pow_succ', Module.End.mul_apply, Submodule.Quotient.eq]
    exact ⟨(C.toLinearMap ^ j) a, rfl⟩

theorem normOnCoinvariants_quotient {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) (q : A ⧸ LinearMap.range (C.toLinearMap - LinearMap.id)) :
    Submodule.Quotient.mk (normOnCoinvariants C m hm hC q).val = m • q := by
  induction q using Submodule.Quotient.induction_on with
  | H a =>
    rw [normOnCoinvariants_mk, powerNorm, LinearMap.sum_apply]
    change Submodule.mkQ _ (∑ j ∈ Finset.range m, (C.toLinearMap ^ j) a) = _
    rw [map_sum]
    simp_rw [Submodule.mkQ_apply, pow_mk_eq]
    rw [Finset.sum_const, Finset.card_range]

theorem normOnCoinvariants_injective {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    [IsAddTorsionFree (A ⧸ LinearMap.range (C.toLinearMap - LinearMap.id))]
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) : Function.Injective (normOnCoinvariants C m hm hC) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  have h := normOnCoinvariants_quotient C m hm hC q
  rw [hq] at h
  apply positive_nsmul_injective m hm
  change m • q = m • 0
  rw [← h, smul_zero]
  rfl

theorem norm_multiple_in_range {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) (x : LinearMap.ker (C.toLinearMap - LinearMap.id)) :
    m • x ∈ LinearMap.range (normOnCoinvariants C m hm hC) := by
  refine ⟨Submodule.Quotient.mk x.1, Subtype.ext ?_⟩
  rw [normOnCoinvariants_mk, powerNorm, LinearMap.sum_apply]
  have hx : C x.1 = x.1 := by
    have := x.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have hpow : ∀ j : ℕ, (C.toLinearMap ^ j) x.1 = x.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hx
  simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_range]
  rfl

end Norm

/-! ## Extensions by a free group -/

section Extension

theorem ofInjective_symm_apply' {Q H : Type u} [AddCommGroup Q] [AddCommGroup H] (j : Q →ₗ[ℤ] H)
    (hj : Function.Injective j) (y : LinearMap.range j) :
    j ((LinearEquiv.ofInjective j hj).symm y) = y.val := by
  have h := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective j hj) y
  exact congrArg Subtype.val h

/-- A short exact sequence `0 → Q → H → K → 0` with `K` free splits: `H ≅ Q × K`. -/
def freeExtensionEquiv {Q H K : Type u} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup K]
    [Module.Free ℤ K] (j : Q →ₗ[ℤ] H) (r : H →ₗ[ℤ] K)
    (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker r) (hr : Function.Surjective r) :
    H ≃ₗ[ℤ] (Q × K) :=
  let s := Classical.choose (r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr))
  have hs : ∀ k, r (s k) = k := fun k => LinearMap.congr_fun
    (Classical.choose_spec (r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr))) k
  have hmem : ∀ x : H, (LinearMap.id - s ∘ₗ r : H →ₗ[ℤ] H) x ∈ LinearMap.range j := fun x => by
    rw [he, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs,
      LinearMap.id_apply, sub_self]
  have hrj : ∀ q, r (j q) = 0 := fun q => by
    have : j q ∈ LinearMap.ker r := he ▸ LinearMap.mem_range_self j q
    exact this
  LinearEquiv.ofLinearMap
    (LinearMap.prod ((LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ
      (LinearMap.codRestrict (LinearMap.range j) (LinearMap.id - s ∘ₗ r) hmem)) r)
    (LinearMap.coprod j s)
    (by
      apply LinearMap.ext
      rintro ⟨q, k⟩
      apply Prod.ext
      · apply hj
        change j ((LinearEquiv.ofInjective j hj).symm _) = j q
        rw [ofInjective_symm_apply']
        change j q + s k - s (r (j q + s k)) = j q
        rw [map_add, hrj, hs, zero_add, add_sub_cancel_right]
      · change r (j q + s k) = k
        rw [map_add, hrj, hs, zero_add])
    (by
      apply LinearMap.ext
      intro x
      change j ((LinearEquiv.ofInjective j hj).symm _) + s (r x) = x
      rw [ofInjective_symm_apply']
      change x - s (r x) + s (r x) = x
      rw [sub_add_cancel])

theorem freeExtensionEquiv_left {Q H K : Type u} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup K]
    [Module.Free ℤ K] (j : Q →ₗ[ℤ] H) (r : H →ₗ[ℤ] K)
    (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker r) (hr : Function.Surjective r) (q : Q) :
    freeExtensionEquiv j r hj he hr (j q) = (q,0) := by
  apply (freeExtensionEquiv j r hj he hr).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change j q = j q + _
  simp

theorem freeExtensionEquiv_right {Q H K : Type u} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup K]
    [Module.Free ℤ K] (j : Q →ₗ[ℤ] H) (r : H →ₗ[ℤ] K)
    (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker r) (hr : Function.Surjective r) (x : H) :
    (freeExtensionEquiv j r hj he hr x).2 = r x :=
  rfl

end Extension

/-! ## The image quotient -/

section ImageQuotient

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V]

theorem inr_quotient_bijective (I : Submodule ℤ (U × V)) (hs : I.map (LinearMap.fst ℤ U V) = ⊤) :
    Function.Bijective ((I.comap (LinearMap.inr ℤ U V)).mapQ I (LinearMap.inr ℤ U V) le_rfl) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr hq
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H p =>
      have hu : p.1 ∈ I.map (LinearMap.fst ℤ U V) := by rw [hs]; trivial
      obtain ⟨z, hz, hzu⟩ := hu
      refine ⟨Submodule.Quotient.mk (p.2 - z.2), ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      have : LinearMap.inr ℤ U V (p.2 - z.2) - p = -z := by
        simp only [LinearMap.fst_apply] at hzu
        ext
        · simp [hzu]
        · simp
      rw [this]
      exact I.neg_mem hz

/-- `(U × V)/I ≅ V/(I ∩ V)` when `I` projects onto `U`. -/
def imageIndexEquiv {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    (I : Submodule ℤ (U × V)) (hs : I.map (LinearMap.fst ℤ U V) = ⊤) :
    ((U × V) ⧸ I) ≃ₗ[ℤ] (V ⧸ I.comap (LinearMap.inr ℤ U V)) :=
  (LinearEquiv.ofBijective _ (inr_quotient_bijective I hs)).symm

theorem imageIndexEquiv_vertical {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    (I : Submodule ℤ (U × V)) (hs : I.map (LinearMap.fst ℤ U V) = ⊤) (v : V) :
    imageIndexEquiv I hs (Submodule.Quotient.mk (0,v)) = Submodule.Quotient.mk v := by
  rw [imageIndexEquiv, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, Submodule.mapQ_apply]
  rfl

end ImageQuotient

/-! ## Removing an offset -/

set_option linter.unusedVariables false in
theorem remove_offset (I : Submodule ℤ (ℤ × ℤ)) (d e : ℤ) (hd : 0 < d) (he : 0 < e)
    (hs : I.map (LinearMap.fst ℤ ℤ ℤ) = ⊤)
    (hv : ∀ k : ℤ, (0,k) ∈ I ↔ e ∣ k)
    (ρ : (ℤ × ℤ) →ₗ[ℤ] ℤ) (hx : ρ (1,0)=0) (hy : ρ (0,1)=d)
    (hρ : ∀ z ∈ I, d*e ∣ ρ z) : I = Submodule.span ℤ {(1,0),(0,e)} := by
  have hρz : ∀ z : ℤ × ℤ, ρ z = z.2 * d := by
    intro z
    have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
    rw [hz, map_add, map_zsmul, map_zsmul, hx, hy]
    simp
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ I := by
    have hu : (1 : ℤ) ∈ I.map (LinearMap.fst ℤ ℤ ℤ) := by rw [hs]; trivial
    obtain ⟨z, hz, hz1⟩ := hu
    simp only [LinearMap.fst_apply] at hz1
    have hdiv := hρ z hz
    rw [hρz] at hdiv
    have hek : e ∣ z.2 := (mul_dvd_mul_iff_left hd.ne').mp (by rwa [mul_comm z.2 d] at hdiv)
    have h0 : ((0 : ℤ), z.2) ∈ I := (hv z.2).mpr hek
    have : ((1 : ℤ), (0 : ℤ)) = z - (0, z.2) := by ext <;> simp [hz1]
    rw [this]
    exact I.sub_mem hz h0
  have h2 : ((0 : ℤ), e) ∈ I := (hv e).mpr dvd_rfl
  apply le_antisymm
  · intro z hz
    have h0 : ((0 : ℤ), z.2) ∈ I := by
      have : ((0 : ℤ), z.2) = z - z.1 • ((1 : ℤ), (0 : ℤ)) := by ext <;> simp
      rw [this]
      exact I.sub_mem hz (I.smul_mem _ h1)
    obtain ⟨c, hc⟩ := (hv z.2).mp h0
    have : z = z.1 • ((1 : ℤ), (0 : ℤ)) + c • ((0 : ℤ), e) := by
      ext
      · simp
      · simp [hc, mul_comm]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact h1
    · exact h2

/-! ## Invariants and coinvariants in a basis -/

section Matrices

variable {V : Type} [AddCommGroup V]

/-- Conjugating an endomorphism by the coordinates of a basis gives its matrix. -/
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

/-- In coordinates, `φ - 1` is `M - 1` for the matrix `M` of `φ`. -/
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

/-- `x` is fixed by `φ` iff its coordinates lie in the kernel of `M - 1`. -/
theorem mem_ker_sub_iff {k : ℕ} (b : Module.Basis (Fin k) ℤ V)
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

end Matrices

/-! ## Indices of sublattices of rank one and two -/

section Indices

/-- The coordinates of `e y` in the images of the standard basis vectors. -/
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

/-- Two pairs span the same subgroup when each vector is a combination of the other pair. -/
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

end Indices

end CyclicIntegralAlgebra

end

end
