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

end CyclicIntegralAlgebra

end

end
