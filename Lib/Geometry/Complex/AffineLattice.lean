/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.FiniteQuotient

/-!
# Affine maps of lattice quotients and the additive-character freeness criterion

A lattice automorphism and an integer-valued character of a full lattice in a finite-dimensional
real vector space extend uniquely to a real-linear automorphism and a real-linear functional
(`lattice_extensions`), and the extensions satisfy the identities of the lattice data
(`lattice_extension_identities`). The affine map `x ↦ A x + v / m` descends to a homeomorphism of
the lattice quotient (`affineLatticeHomeomorph`) whose iterates are `x ↦ Aᵏ x + k v / m`
(`affineLattice_iterate`), which has period `m` when `v` is an `A`-fixed lattice vector
(`affineLattice_period`), and no iterate of order strictly between `0` and `m` has a fixed point
when an invariant integer-valued character takes a value coprime to `m` on `v`
(`affine_coprime_free`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Real-linear extensions of lattice data -/

section N16
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two continuous linear automorphisms agreeing on a basis are equal. -/
theorem clequiv_ext_of_basis {ι : Type v} (bℝ : Module.Basis ι ℝ V) {f g : V ≃L[ℝ] V}
    (h : ∀ i, f (bℝ i) = g (bℝ i)) : f = g :=
  ContinuousLinearEquiv.ext (funext fun x =>
    LinearMap.congr_fun (bℝ.ext (f₁ := ((f : V →L[ℝ] V) : V →ₗ[ℝ] V))
      (f₂ := ((g : V →L[ℝ] V) : V →ₗ[ℝ] V)) h) x)

/-- Two continuous linear functionals agreeing on a basis are equal. -/
theorem clm_ext_of_basis {ι : Type v} (bℝ : Module.Basis ι ℝ V) {f g : V →L[ℝ] ℝ}
    (h : ∀ i, f (bℝ i) = g (bℝ i)) : f = g :=
  ContinuousLinearMap.coe_injective (bℝ.ext (f₁ := (f : V →ₗ[ℝ] ℝ)) (f₂ := (g : V →ₗ[ℝ] ℝ)) h)

/-- The real-linear extension of a lattice map along a lattice basis agrees with it on the
lattice. -/
theorem constr_lattice_apply {ι : Type v} [Fintype ι] {W : Type w} [AddCommGroup W]
    [Module ℝ W] (Λ : Submodule ℤ V) (bℤ : Module.Basis ι ℤ Λ) (bℝ : Module.Basis ι ℝ V)
    (hb : ∀ i, (bℤ i : V) = bℝ i) (φ : Λ →ₗ[ℤ] W) (x : Λ) :
    bℝ.constr ℝ (fun i => φ (bℤ i)) (x : V) = φ x := by
  have : ((bℝ.constr ℝ (fun i => φ (bℤ i))).restrictScalars ℤ ∘ₗ Λ.subtype : Λ →ₗ[ℤ] W) = φ :=
    bℤ.ext fun i => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, Submodule.subtype_apply,
        hb, Module.Basis.constr_basis]
  exact LinearMap.congr_fun this x

/-- A lattice automorphism and an integer-valued character extend uniquely to a real-linear
automorphism and a real-linear functional. -/
theorem lattice_extensions {ι : Type v} [Fintype ι]
    (Λ : Submodule ℤ V) (bℤ : Module.Basis ι ℤ Λ) (bℝ : Module.Basis ι ℝ V)
    (hb : ∀ i, (bℤ i : V) = bℝ i) (A : Λ ≃ₗ[ℤ] Λ) (χ : Λ →ₗ[ℤ] ℤ) :
    (∃! AR : V ≃L[ℝ] V, ∀ x : Λ, AR (x : V) = (A x : V)) ∧
    (∃! χR : V →L[ℝ] ℝ, ∀ x : Λ, χR (x : V) = (χ x : ℝ)) := by
  -- the real-linear extensions of `A`, `A⁻¹` and `χ` along the basis
  let F : V →ₗ[ℝ] V := bℝ.constr ℝ fun i => (Λ.subtype ∘ₗ A.toLinearMap) (bℤ i)
  let G : V →ₗ[ℝ] V := bℝ.constr ℝ fun i => (Λ.subtype ∘ₗ A.symm.toLinearMap) (bℤ i)
  let X : V →ₗ[ℝ] ℝ := bℝ.constr ℝ fun i => (Algebra.linearMap ℤ ℝ ∘ₗ χ) (bℤ i)
  have hF : ∀ x : Λ, F (x : V) = (A x : V) := fun x =>
    constr_lattice_apply Λ bℤ bℝ hb (Λ.subtype ∘ₗ A.toLinearMap) x
  have hG : ∀ x : Λ, G (x : V) = (A.symm x : V) := fun x =>
    constr_lattice_apply Λ bℤ bℝ hb (Λ.subtype ∘ₗ A.symm.toLinearMap) x
  have hX : ∀ x : Λ, X (x : V) = (χ x : ℝ) := fun x =>
    constr_lattice_apply Λ bℤ bℝ hb (Algebra.linearMap ℤ ℝ ∘ₗ χ) x
  -- `F` and `G` are mutually inverse, by checking on the basis
  have hFG : F ∘ₗ G = LinearMap.id := bℝ.ext fun i => by
    rw [LinearMap.comp_apply, ← hb, hG, hF, A.apply_symm_apply, LinearMap.id_apply]
  have hGF : G ∘ₗ F = LinearMap.id := bℝ.ext fun i => by
    rw [LinearMap.comp_apply, ← hb, hF, hG, A.symm_apply_apply, LinearMap.id_apply]
  let AR : V ≃L[ℝ] V := (LinearEquiv.ofLinear F G hFG hGF).toContinuousLinearEquiv
  have hAR : ∀ x : Λ, AR (x : V) = (A x : V) := hF
  refine ⟨⟨AR, hAR, fun AR' hAR' => ?_⟩, ⟨LinearMap.toContinuousLinearMap X, hX,
    fun χR' hχR' => ?_⟩⟩
  · refine clequiv_ext_of_basis bℝ fun i => ?_
    rw [← hb, hAR' (bℤ i), hAR (bℤ i)]
  · refine clm_ext_of_basis bℝ fun i => ?_
    rw [← hb, hχR' (bℤ i)]
    exact (hX (bℤ i)).symm

/-- The identities of the lattice data hold for the real-linear extensions: a power relation,
a fixed vector and the invariance of the character. -/
theorem lattice_extension_identities {ι : Type v} [Fintype ι]
    (Λ : Submodule ℤ V) (bℤ : Module.Basis ι ℤ Λ) (bℝ : Module.Basis ι ℝ V)
    (hb : ∀ i, (bℤ i : V) = bℝ i) (A : Λ ≃ₗ[ℤ] Λ) (χ : Λ →ₗ[ℤ] ℤ)
    (AR : V ≃L[ℝ] V) (χR : V →L[ℝ] ℝ)
    (hAR : ∀ x : Λ, AR (x : V) = (A x : V)) (hχR : ∀ x : Λ, χR (x : V) = (χ x : ℝ))
    (m : ℕ) (hm : A ^ m = 1) (v : Λ) (hv : A v = v) (hχ : ∀ x, χ (A x) = χ x) :
    AR ^ m = 1 ∧ AR (v : V) = v ∧ ∀ x, χR (AR x) = χR x := by
  have hpow : ∀ (k : ℕ) (x : Λ), (AR ^ k) (x : V) = ((A ^ k) x : V) := by
    intro k
    induction k with
    | zero => intro x; rw [pow_zero, pow_zero]; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      show AR ((AR ^ k) x) = ((A ((A ^ k) x)) : V)
      rw [ih, hAR]
  refine ⟨clequiv_ext_of_basis bℝ fun i => ?_, (hAR v).trans (congrArg _ hv), fun x => ?_⟩
  · rw [← hb, hpow, hm]; rfl
  · have : χR.comp (AR : V →L[ℝ] V) = χR := clm_ext_of_basis bℝ fun i => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← hb, hAR, hχR, hχR, hχ]
    exact DFunLike.congr_fun this x
end N16

/-! ## The affine homeomorphism of a lattice quotient -/

section N16Core
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The powers of an automorphism preserving a subgroup preserve it. -/
theorem pow_mem_of_mem (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (k : ℕ) :
    ∀ x ∈ Λ, (A ^ k) x ∈ Λ := by
  induction k with
  | zero => intro x hx; rw [pow_zero]; exact hx
  | succ k ih => intro x hx; rw [pow_succ']; exact hΛ _ (ih x hx)

/-- The inverse of an automorphism of finite order preserving a subgroup preserves it. -/
theorem symm_mem_of_mem (Λ : AddSubgroup V) (A : V ≃L[ℝ] V) (m : ℕ) (hm : 0 < m)
    (hAm : A ^ m = 1) (hΛ : ∀ x ∈ Λ, A x ∈ Λ) : ∀ x ∈ Λ, A.symm x ∈ Λ := by
  intro x hx
  have h1 : A ((A ^ (m - 1)) x) = x := by
    show (A * A ^ (m - 1)) x = x
    rw [← pow_succ', Nat.sub_add_cancel hm, hAm]
    rfl
  have h2 : A.symm x = (A ^ (m - 1)) x :=
    calc A.symm x = A.symm (A ((A ^ (m - 1)) x)) := by rw [h1]
      _ = (A ^ (m - 1)) x := A.symm_apply_apply _
  rw [h2]
  exact pow_mem_of_mem Λ A hΛ _ x hx

/-- The affine map `x ↦ A x + v / m` of a vector space, for an automorphism `A` of finite
order preserving a subgroup `Λ`, descends to a homeomorphism of the quotient `V ⧸ Λ`, with
inverse descended from `y ↦ A⁻¹ (y - v / m)`. -/
def affineLatticeHomeomorph (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (m : ℕ) (hm : 0 < m) (hAm : A ^ m = 1)
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v : V) : (V ⧸ Λ) ≃ₜ (V ⧸ Λ) where
  toFun := Quotient.lift
    (fun x : V => (QuotientAddGroup.mk (A x + (1 / (m : ℝ)) • v) : V ⧸ Λ))
    (fun x y hxy => by
      rw [QuotientAddGroup.eq]
      have h : -x + y ∈ Λ := QuotientAddGroup.leftRel_apply.mp hxy
      have : -(A x + (1 / (m : ℝ)) • v) + (A y + (1 / (m : ℝ)) • v) = A (-x + y) := by
        rw [map_add, map_neg]; abel
      rw [this]
      exact hΛ _ h)
  invFun := Quotient.lift
    (fun y : V => (QuotientAddGroup.mk (A.symm (y - (1 / (m : ℝ)) • v)) : V ⧸ Λ))
    (fun x y hxy => by
      rw [QuotientAddGroup.eq]
      have h : -x + y ∈ Λ := QuotientAddGroup.leftRel_apply.mp hxy
      have : -(A.symm (x - (1 / (m : ℝ)) • v)) + A.symm (y - (1 / (m : ℝ)) • v) =
          A.symm (-x + y) := by
        rw [map_add, map_neg, map_sub, map_sub]; abel
      rw [this]
      exact symm_mem_of_mem Λ A m hm hAm hΛ _ h)
  left_inv := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      show (QuotientAddGroup.mk (A.symm (A x + (1 / (m : ℝ)) • v - (1 / (m : ℝ)) • v)) :
        V ⧸ Λ) = QuotientAddGroup.mk x
      rw [add_sub_cancel_right, A.symm_apply_apply]
  right_inv := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      show (QuotientAddGroup.mk (A (A.symm (y - (1 / (m : ℝ)) • v)) + (1 / (m : ℝ)) • v) :
        V ⧸ Λ) = QuotientAddGroup.mk y
      rw [A.apply_symm_apply, sub_add_cancel]
  continuous_toFun := (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.2
    (QuotientAddGroup.continuous_mk.comp (A.continuous.add continuous_const))
  continuous_invFun := (QuotientAddGroup.isQuotientMap_mk Λ).continuous_iff.2
    (QuotientAddGroup.continuous_mk.comp (A.symm.continuous.comp (continuous_id.sub continuous_const)))

/-- The value of the affine homeomorphism on a class. -/
@[simp]
theorem affineLatticeHomeomorph_apply (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (m : ℕ) (hm : 0 < m) (hAm : A ^ m = 1)
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v x : V) :
    affineLatticeHomeomorph Λ A m hm hAm hΛ v (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (A x + (1 / (m : ℝ)) • v) :=
  rfl

/-- The value of the inverse of the affine homeomorphism on a class. -/
@[simp]
theorem affineLatticeHomeomorph_symm_apply (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (m : ℕ) (hm : 0 < m) (hAm : A ^ m = 1)
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v x : V) :
    (affineLatticeHomeomorph Λ A m hm hAm hΛ v).symm (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (A.symm (x - (1 / (m : ℝ)) • v)) :=
  rfl

/-- The `k`-th iterate of the affine homeomorphism is `x ↦ Aᵏ x + k v / m` when `v` is fixed
by `A`. -/
theorem affineLattice_iterate (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (m : ℕ) (hm : 0 < m) (hAm : A ^ m = 1)
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v : V) (hv : A v = v) (k : ℕ) (x : V) :
    ((affineLatticeHomeomorph Λ A m hm hAm hΛ v : (V ⧸ Λ) → (V ⧸ Λ))^[k])
      (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((A ^ k) x + ((k : ℝ) / (m : ℝ)) • v) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Nat.cast_zero, zero_div, zero_smul, add_zero]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, affineLatticeHomeomorph_apply]
    congr 1
    rw [map_add, A.map_smul, hv, pow_succ', Nat.cast_succ, add_div, add_smul, add_assoc, one_div]
    rfl

/-- The affine homeomorphism has period `m` when `v` is an `A`-fixed vector of `Λ`. -/
theorem affineLattice_period (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (m : ℕ) (hm : 0 < m) (hAm : A ^ m = 1)
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ) (v : V) (hv : A v = v) (hvΛ : v ∈ Λ) :
    ∀ x : V ⧸ Λ,
      (affineLatticeHomeomorph Λ A m hm hAm hΛ v : (V ⧸ Λ) → (V ⧸ Λ))^[m] x = x := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    rw [affineLattice_iterate Λ A m hm hAm hΛ v hv, hAm,
      div_self (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
    show (QuotientAddGroup.mk (x + v) : V ⧸ Λ) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq]
    have : -(x + v) + x = -v := by abel
    rw [this]
    exact neg_mem hvΛ

/-- No iterate of order strictly between `0` and `m` of the affine map has a fixed point in the
quotient when an `A`-invariant functional, integer-valued on `Λ`, takes on `v` an integer value
coprime to `m`. -/
theorem affine_coprime_free (Λ : AddSubgroup V) (A : V ≃L[ℝ] V)
    (χ : V →L[ℝ] ℝ) (m : ℕ) (hm : 0 < m) (v : V) (c : ℤ)
    (hχA : ∀ x, χ (A x) = χ x) (hχΛ : ∀ x ∈ Λ, ∃ z : ℤ, χ x = (z : ℝ))
    (hχv : χ v = (c : ℝ)) (hcoprime : Int.gcd c (m : ℤ) = 1) :
    ∀ (k : ℕ) (x : V), 0 < k → k < m →
      (A ^ k) x + ((k : ℝ) / (m : ℝ)) • v - x ∉ Λ := by
  intro k x hk hkm hmem
  have hχpow : ∀ (j : ℕ) (y : V), χ ((A ^ j) y) = χ y := by
    intro j
    induction j with
    | zero => intro y; rw [pow_zero]; rfl
    | succ j ih => intro y; rw [pow_succ']; exact (hχA _).trans (ih y)
  obtain ⟨z, hz⟩ := hχΛ _ hmem
  rw [map_sub, map_add, map_smul, hχpow, hχv, smul_eq_mul, add_sub_cancel_left] at hz
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hreal : ((k : ℝ)) * c = z * m := by
    rw [← hz]
    field_simp
  have hint : (k : ℤ) * c = z * m := by exact_mod_cast hreal
  have hdvd : (m : ℤ) ∣ (k : ℤ) * c := ⟨z, by rw [hint, mul_comm]⟩
  have hcop : IsCoprime (m : ℤ) c :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact hcoprime)
  have hmk : (m : ℤ) ∣ (k : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
  have hmk' : m ∣ k := by exact_mod_cast hmk
  exact absurd (Nat.le_of_dvd hk hmk') (not_le.mpr hkm)
end N16Core

end ComplexManifold

end
