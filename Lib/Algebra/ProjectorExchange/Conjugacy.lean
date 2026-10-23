/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.ProjectorExchange.Inverse

/-!
# Conjugacy of projector–exchange pairs on lattices of rank two

The linear isomorphism matching two exchange bases intertwines the pairs, so any two
projector–exchange pairs on lattices of rank two are conjugate.
-/

@[expose] public noncomputable section

universe u v w x
set_option autoImplicit false
open Module
open scoped TensorProduct
namespace ProjectorExchange

/-- The linear isomorphism carrying one exchange basis to another. -/
def intertwiningIso {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (c : Basis (Fin 1) ℤ (LinearMap.range t.P)) : E ≃ₗ[ℤ] E' :=
  (exchangeBasis s b).equiv (exchangeBasis t c) (Equiv.refl (Fin 2))

/-- The isomorphism of exchange bases intertwines the pairs and carries the generators and their
images under `F` to each other. -/
theorem intertwiningIso_spec {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (c : Basis (Fin 1) ℤ (LinearMap.range t.P)) :
    Intertwines s t (intertwiningIso s t b c).toLinearMap ∧
    intertwiningIso s t b c (b 0) = (c 0 : E') ∧
    intertwiningIso s t b c (s.F (b 0)) = t.F (c 0) := by
  have hb : ∀ i, intertwiningIso s t b c (exchangeBasis s b i) = exchangeBasis t c i := fun i => by
    simp [intertwiningIso, Basis.equiv_apply]
  obtain ⟨sP0, sP1, sF0, sF1⟩ := exchangeBasis_action s b
  obtain ⟨tP0, tP1, tF0, tF1⟩ := exchangeBasis_action t c
  obtain ⟨b0, b1⟩ := exchangeBasis_apply s b
  obtain ⟨c0, c1⟩ := exchangeBasis_apply t c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (exchangeBasis s b).ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sP0, hb, tP0]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sP1, hb, tP1, map_zero]
  · refine (exchangeBasis s b).ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sF0, hb, tF0]
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, sF1, hb, tF1]
  · rw [← b0, hb, c0]
  · rw [← b1, hb, c1]

/-- Any two projector–exchange pairs on lattices of rank two are conjugate. -/
theorem exists_intertwiningIso {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (hE : Module.finrank ℤ E = 2) (hE' : Module.finrank ℤ E' = 2) :
    ∃ h : E ≃ₗ[ℤ] E', Intertwines s t h.toLinearMap := by
  obtain ⟨b⟩ := exists_range_basis s hE
  obtain ⟨c⟩ := exists_range_basis t hE'
  exact ⟨intertwiningIso s t b c, (intertwiningIso_spec s t b c).1⟩

/-- An endomorphism of a lattice commuting with a pair is an integer multiple of the identity. -/
theorem commute_pair_eq_zsmul {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (g : Module.End ℤ E) (hP : g * s.P = s.P * g) (hF : g * s.F = s.F * g) :
    ∃ k : ℤ, g = k • (1 : Module.End ℤ E) := by
  obtain ⟨mP, mF, -⟩ := exchangeBasis_matrices s b
  have cP := congrArg (toMatrixRingHom (exchangeBasis s b)) hP
  have cF := congrArg (toMatrixRingHom (exchangeBasis s b)) hF
  simp only [map_mul, toMatrixRingHom_apply, mP, mF] at cP cF
  have e01 := congrFun (congrFun cP 0) 1
  have e10 := congrFun (congrFun cP 1) 0
  have f00 := congrFun (congrFun cF 0) 0
  have f01 := congrFun (congrFun cF 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, projectorMatrix, exchangeMatrix] at e01 e10 f00 f01
  refine ⟨LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b) g 0 0, (LinearMap.toMatrix (exchangeBasis s b) (exchangeBasis s b)).injective ?_⟩
  rw [map_zsmul, LinearMap.toMatrix_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- An integer multiple of an integral linear map is applied pointwise. -/
theorem zsmul_linearMap_apply {M : Type v} {N : Type w} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (k : ℤ) (f : M →ₗ[ℤ] N) (x : M) : (k • f) x = k • f x := rfl

/-- Integer multiples of a nonzero vector of a free integral module are distinct. -/
theorem zsmul_left_injective_of_free {M : Type v} [AddCommGroup M] [Module ℤ M] [Module.Free ℤ M]
    {y : M} (hy : y ≠ 0) {k k' : ℤ} (h : k • y = k' • y) : k = k' := by
  let B := Module.Free.chooseBasis ℤ M
  obtain ⟨i, hi⟩ : ∃ i, B.repr y i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (B.repr.injective (Finsupp.ext fun i => by simpa using hc i))
  have := congrArg (fun z => B.repr z i) h
  simp only [map_zsmul] at this
  simpa [hi] using this

set_option linter.unusedVariables false in
/-- The intertwiners between two pairs on lattices of rank two are the integer multiples of one
intertwining isomorphism. -/
theorem intertwiner_eq_zsmul {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (hE : Module.finrank ℤ E = 2) (hE' : Module.finrank ℤ E' = 2)
    (h : E ≃ₗ[ℤ] E') (hh : Intertwines s t h.toLinearMap) (f : E →ₗ[ℤ] E') :
    Intertwines s t f ↔ ∃! k : ℤ, f = k • h.toLinearMap := by
  have hP : ∀ x, h (s.P x) = t.P (h x) := fun x => LinearMap.congr_fun hh.1 x
  have hF : ∀ x, h (s.F x) = t.F (h x) := fun x => LinearMap.congr_fun hh.2 x
  obtain ⟨b⟩ := exists_range_basis s hE
  have hne : h (exchangeBasis s b 0) ≠ 0 := by
    rw [Ne, LinearEquiv.map_eq_zero_iff]; exact (exchangeBasis s b).ne_zero 0
  have huniq : ∀ k k' : ℤ, k • h.toLinearMap = k' • h.toLinearMap → k = k' := fun k k' hk =>
    zsmul_left_injective_of_free hne (by
      have := LinearMap.congr_fun hk (exchangeBasis s b 0)
      simpa only [zsmul_linearMap_apply, LinearEquiv.coe_coe] using this)
  constructor
  · intro hi
    have fP : ∀ x, f (s.P x) = t.P (f x) := fun x => LinearMap.congr_fun hi.1 x
    have fF : ∀ x, f (s.F x) = t.F (f x) := fun x => LinearMap.congr_fun hi.2 x
    have hsP : ∀ y, h.symm (t.P y) = s.P (h.symm y) := fun y => by
      apply h.injective; rw [hP, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have hsF : ∀ y, h.symm (t.F y) = s.F (h.symm y) := fun y => by
      apply h.injective; rw [hF, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    let g : Module.End ℤ E := h.symm.toLinearMap ∘ₗ f
    obtain ⟨k, hk⟩ := commute_pair_eq_zsmul s b g
      (LinearMap.ext fun x => by simp [g, Module.End.mul_apply, fP, hsP])
      (LinearMap.ext fun x => by simp [g, Module.End.mul_apply, fF, hsF])
    refine ⟨k, LinearMap.ext fun x => ?_, fun k' hk' => huniq _ _ ?_⟩
    · have := LinearMap.congr_fun hk x
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [← h.apply_symm_apply (f x), this]
      simp [zsmul_linearMap_apply]
    · rw [← hk']
      refine LinearMap.ext fun x => ?_
      have := LinearMap.congr_fun hk x
      simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
      rw [← h.apply_symm_apply (f x), this]
      simp [zsmul_linearMap_apply]
  · rintro ⟨k, rfl, -⟩
    constructor <;> refine LinearMap.ext fun x => ?_ <;> simp [zsmul_linearMap_apply, hP, hF]

/-- An integer multiple of a linear isomorphism of a lattice of rank two is bijective exactly for
the units `±1`. -/
theorem zsmul_intertwiner_bijective_iff {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E']
    (hE : Module.finrank ℤ E = 2) (h : E ≃ₗ[ℤ] E') (k : ℤ) :
    Function.Bijective (k • h.toLinearMap) ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro hb
    let B := Module.finBasisOfFinrankEq ℤ E hE
    obtain ⟨x, hx⟩ := hb.2 (h (B 0))
    rw [zsmul_linearMap_apply, LinearEquiv.coe_coe, ← map_zsmul] at hx
    have hx' := congrArg (fun z => B.repr z 0) (h.injective hx)
    simp only [map_zsmul, Basis.repr_self] at hx'
    simp at hx'
    exact Int.eq_one_or_neg_one_of_mul_eq_one hx'
  · rintro (rfl | rfl)
    · simpa using h.bijective
    · have : ⇑((-1 : ℤ) • h.toLinearMap) = Neg.neg ∘ h := by
        funext x; simp
      rw [this]
      exact neg_involutive.bijective.comp h.bijective

/-- The intertwining isomorphisms between two pairs on lattices of rank two are `± h`. -/
theorem intertwiningIso_eq_pm {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [Module.Free ℤ E] [Module.Finite ℤ E]
    [AddCommGroup E'] [Module ℤ E'] [Module.Free ℤ E'] [Module.Finite ℤ E']
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (hE : Module.finrank ℤ E = 2) (hE' : Module.finrank ℤ E' = 2)
    (h : E ≃ₗ[ℤ] E') (hh : Intertwines s t h.toLinearMap) (f : E ≃ₗ[ℤ] E') :
    Intertwines s t f.toLinearMap ↔ f.toLinearMap = h.toLinearMap ∨ f.toLinearMap = -h.toLinearMap := by
  constructor
  · intro hf
    obtain ⟨k, hk, -⟩ := (intertwiner_eq_zsmul s t hE hE' h hh f.toLinearMap).mp hf
    have hb : Function.Bijective (k • h.toLinearMap) := by
      rw [← hk]; exact f.bijective
    rcases (zsmul_intertwiner_bijective_iff hE h k).mp hb with rfl | rfl
    · left; rw [hk, one_zsmul]
    · right; rw [hk, neg_one_zsmul]
  · rintro (hf | hf)
    · rw [hf]; exact hh
    · have hP : ∀ x, h (s.P x) = t.P (h x) := fun x => LinearMap.congr_fun hh.1 x
      have hF : ∀ x, h (s.F x) = t.F (h x) := fun x => LinearMap.congr_fun hh.2 x
      rw [hf]
      constructor <;> refine LinearMap.ext fun x => ?_ <;> simp [hP, hF]

end ProjectorExchange
