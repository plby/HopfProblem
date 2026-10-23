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

/-- An integer multiple of an integral linear map is applied pointwise.  This is
`LinearMap.smul_apply` for the additive-group integer multiplication `ZSMul.toSMul` on
`M →ₗ[ℤ] N`, which is what `k • f` elaborates to here (the module scalar multiplication on the
linear maps is a different, propositionally equal instance, so the Mathlib lemma does not
rewrite). -/
private theorem zsmul_linearMap_apply {M : Type v} {N : Type w} [AddCommGroup M] [Module ℤ M]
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

/-- The volume `b₀ ∧ b₁` of a basis of a lattice of rank two. -/
def basisVolume {E : Type v} [AddCommGroup E] [Module ℤ E]
    (b : Basis (Fin 2) ℤ E) : ⋀[ℤ]^2 E := exteriorPower.ιMulti ℤ 2 ![b 0,b 1]

/-- The exterior square of a pair of negated vectors. -/
theorem ιMulti_neg_neg {E : Type v} [AddCommGroup E] [Module ℤ E] (x y : E) :
    exteriorPower.ιMulti ℤ 2 ![-x, -y] = exteriorPower.ιMulti ℤ 2 ![x, y] := by
  have h1 : ![-x, -y] = Function.update ![x, -y] 0 (-x) := by
    funext i; fin_cases i <;> rfl
  have h2 : ![x, -y] = Function.update ![x, y] 1 (-y) := by
    funext i; fin_cases i <;> rfl
  have h3 : Function.update ![x, -y] 0 x = ![x, -y] := by funext i; fin_cases i <;> rfl
  have h4 : Function.update ![x, y] 1 y = ![x, y] := by funext i; fin_cases i <;> rfl
  rw [h1, AlternatingMap.map_update_neg, h3, h2, AlternatingMap.map_update_neg, h4, neg_neg]

/-- The exterior square with a negated second vector. -/
theorem ιMulti_snd_neg {E : Type v} [AddCommGroup E] [Module ℤ E] (x y : E) :
    exteriorPower.ιMulti ℤ 2 ![x, -y] = -exteriorPower.ιMulti ℤ 2 ![x, y] := by
  have h2 : ![x, -y] = Function.update ![x, y] 1 (-y) := by
    funext i; fin_cases i <;> rfl
  have h4 : Function.update ![x, y] 1 y = ![x, y] := by funext i; fin_cases i <;> rfl
  rw [h2, AlternatingMap.map_update_neg, h4]

/-- Every vector of the exterior square of a lattice of rank two is an integer multiple of the
volume of a basis. -/
theorem exists_eq_zsmul_basisVolume {E : Type v} [AddCommGroup E] [Module ℤ E]
    (B : Basis (Fin 2) ℤ E) (z : ⋀[ℤ]^2 E) : ∃ w : ℤ, z = w • basisVolume B := by
  have hs := exteriorPower.ιMulti_family_span_of_span (R := ℤ) (n := 2) B.span_eq
  have hz : z ∈ Submodule.span ℤ (Set.range (exteriorPower.ιMulti_family ℤ 2 ⇑B)) :=
    hs ▸ Submodule.mem_top
  have hfam : ∀ S, exteriorPower.ιMulti_family ℤ 2 B S = basisVolume B := fun S => by
    simp only [exteriorPower.ιMulti_family, basisVolume]
    congr 1
    set f := Set.powersetCard.ofFinEmbEquiv.symm S
    have hv : (f 0 : ℕ) < f 1 := f.strictMono (by decide)
    have h1 := (f 1).isLt
    have e0 : f 0 = 0 := Fin.ext (by simp; omega)
    have e1 : f 1 = 1 := Fin.ext (by simp; omega)
    funext i; fin_cases i <;> simp [e0, e1]
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, rfl⟩ := hx
    exact ⟨1, by rw [hfam, one_zsmul]⟩
  | zero => exact ⟨0, by rw [zero_zsmul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨a + c, by rw [add_zsmul]⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨r * a, ?_⟩
    rw [mul_zsmul]

/-- The coordinate of a basis volume in an orientation is a unit. -/
theorem orientation_repr_basisVolume {E : Type v} [AddCommGroup E] [Module ℤ E]
    (o : IntegralOrientation E) (B : Basis (Fin 2) ℤ E) :
    basisVolume B = o.repr (basisVolume B) 0 • o 0 ∧
    (o.repr (basisVolume B) 0 = 1 ∨ o.repr (basisVolume B) 0 = -1) := by
  have hv : basisVolume B = o.repr (basisVolume B) 0 • o 0 := by
    have := o.sum_repr (basisVolume B)
    rw [Fin.sum_univ_one] at this
    exact this.symm
  refine ⟨hv, ?_⟩
  obtain ⟨w, hw⟩ := exists_eq_zsmul_basisVolume B (o 0)
  have h := congrArg (fun y => o.repr y 0) hw
  rw [hv, ← mul_zsmul] at h
  simp only [map_zsmul, Basis.repr_self] at h
  simp at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h.symm |>.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)

/-- The sign of a pair relative to an orientation: the coordinate of the volume of an exchange
basis. -/
def orientationSign {E : Type v} [AddCommGroup E] [Module ℤ E]
    (o : IntegralOrientation E) (s : Pair (Module.End ℤ E))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) : ℤ := o.repr (basisVolume (exchangeBasis s b)) 0

/-- A linear isomorphism preserves two orientations when its exterior square carries one to the
other. -/
def PreservesOrientation {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (o : IntegralOrientation E) (o' : IntegralOrientation E') (h : E ≃ₗ[ℤ] E') : Prop :=
  exteriorPower.map 2 h.toLinearMap (o 0) = o' 0

/-- The volume of an exchange basis does not depend on the generator. -/
theorem basisVolume_exchangeBasis {E : Type v} [AddCommGroup E] [Module ℤ E]
    (s : Pair (Module.End ℤ E)) (b c : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    basisVolume (exchangeBasis s c) = basisVolume (exchangeBasis s b) := by
  rcases exchangeBasis_eq_or_neg s b c with h | h
  · simp only [basisVolume, h]
  · simp only [basisVolume, h, ιMulti_neg_neg]

/-- The orientation sign does not depend on the generator and is `±1`. -/
theorem orientationSign_independent {E : Type v} [AddCommGroup E] [Module ℤ E]
    (o : IntegralOrientation E) (s : Pair (Module.End ℤ E))
    (b c : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    orientationSign o s b = orientationSign o s c ∧
    (orientationSign o s b = 1 ∨ orientationSign o s b = -1) :=
  ⟨by simp only [orientationSign, basisVolume_exchangeBasis s b c],
    (orientation_repr_basisVolume o _).2⟩

/-- A linear map carries the volume of a basis to the volume of the image vectors. -/
theorem map_basisVolume {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (B : Basis (Fin 2) ℤ E) (B' : Basis (Fin 2) ℤ E') (h : E →ₗ[ℤ] E')
    (h0 : h (B 0) = B' 0) (h1 : h (B 1) = B' 1) :
    exteriorPower.map 2 h (basisVolume B) = basisVolume B' := by
  rw [basisVolume, exteriorPower.map_apply_ιMulti, basisVolume]
  congr 1
  funext i; fin_cases i <;> simp [h0, h1]

/-- Two pairs on oriented lattices are conjugate by an orientation-preserving isomorphism exactly
when their orientation signs agree. -/
theorem oriented_conjugacy {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (o : IntegralOrientation E) (o' : IntegralOrientation E')
    (s : Pair (Module.End ℤ E)) (t : Pair (Module.End ℤ E'))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P))
    (c : Basis (Fin 1) ℤ (LinearMap.range t.P)) :
    (∃ h : E ≃ₗ[ℤ] E', Intertwines s t h.toLinearMap ∧ PreservesOrientation o o' h) ↔
      orientationSign o s b = orientationSign o' t c := by
  set eb := exchangeBasis s b
  set ec := exchangeBasis t c
  have := Module.Free.of_basis eb
  have := Module.Finite.of_basis eb
  have := Module.Free.of_basis ec
  have := Module.Finite.of_basis ec
  have hE : Module.finrank ℤ E = 2 := by rw [Module.finrank_eq_card_basis eb, Fintype.card_fin]
  have hE' : Module.finrank ℤ E' = 2 := by rw [Module.finrank_eq_card_basis ec, Fintype.card_fin]
  obtain ⟨hvs, σs⟩ := orientation_repr_basisVolume o eb
  obtain ⟨hvt, σt⟩ := orientation_repr_basisVolume o' ec
  set a := o.repr (basisVolume eb) 0
  set a' := o'.repr (basisVolume ec) 0
  have ha : a * a = 1 := by rcases σs with h | h <;> rw [h] <;> norm_num
  have ho : o 0 = a • basisVolume eb := by rw [hvs, ← mul_zsmul, ha, one_zsmul]
  set h0 := intertwiningIso s t b c
  have hb : ∀ i, h0 (eb i) = ec i := fun i => by simp [h0, intertwiningIso, Basis.equiv_apply, eb, ec]
  have key : ∀ g : E →ₗ[ℤ] E', (g = h0.toLinearMap ∨ g = -h0.toLinearMap) →
      exteriorPower.map 2 g (o 0) = (a * a') • o' 0 := by
    rintro g (rfl | rfl)
    · rw [ho, map_zsmul, map_basisVolume eb ec _ (hb 0) (hb 1), hvt, ← mul_zsmul]
    · rw [ho, map_zsmul, map_basisVolume eb (ec.map (LinearEquiv.neg ℤ)) _
        (by simp [hb]) (by simp [hb])]
      have : basisVolume (ec.map (LinearEquiv.neg ℤ)) = basisVolume ec := by
        simp [basisVolume, ιMulti_neg_neg]
      rw [this, hvt, ← mul_zsmul]
  have hsign : ∀ g : E →ₗ[ℤ] E', (g = h0.toLinearMap ∨ g = -h0.toLinearMap) →
      (exteriorPower.map 2 g (o 0) = o' 0 ↔ a = a') := by
    intro g hg
    rw [key g hg]
    constructor
    · intro h1
      have := congrArg (fun y => o'.repr y 0) h1
      simp only [map_zsmul, Basis.repr_self] at this
      simp at this
      rcases σs with h | h <;> rcases σt with h' | h' <;> rw [h, h'] at this ⊢ <;> omega
    · intro h1
      rw [← h1, ha, one_zsmul]
  constructor
  · rintro ⟨h, hi, hpres⟩
    have hpm := (intertwiningIso_eq_pm s t hE hE' h0 (intertwiningIso_spec s t b c).1 h).mp hi
    exact (hsign _ hpm).mp hpres
  · intro hab
    exact ⟨h0, (intertwiningIso_spec s t b c).1, (hsign _ (Or.inl rfl)).mpr hab⟩

/-- Negation does not change the determinant of a two-by-two matrix of a linear map. -/
theorem neg_intertwiner_det {E : Type v} {E' : Type w}
    [AddCommGroup E] [Module ℤ E] [AddCommGroup E'] [Module ℤ E']
    (b : Basis (Fin 2) ℤ E) (c : Basis (Fin 2) ℤ E') (h : E →ₗ[ℤ] E') :
    (LinearMap.toMatrix b c (-h)).det = (LinearMap.toMatrix b c h).det := by
  rw [map_neg, Matrix.det_neg]; simp

/-- The standard pair of coordinate endomorphisms of `R²`. -/
def coordinatePair (R : Type u) [CommRing R] : Pair (Module.End R (Fin 2 → R)) where
  P := Matrix.toLin' (projectorMatrix R)
  F := Matrix.toLin' (exchangeMatrix R)
  P_sq := (pair_relations_of_injective _ (toMatrixRingHom_injective (Pi.basisFun R (Fin 2)))
    (matrixPair R) _ _ (LinearMap.toMatrix_toLin _ _ _) (LinearMap.toMatrix_toLin _ _ _)).1
  F_sq := (pair_relations_of_injective _ (toMatrixRingHom_injective (Pi.basisFun R (Fin 2)))
    (matrixPair R) _ _ (LinearMap.toMatrix_toLin _ _ _) (LinearMap.toMatrix_toLin _ _ _)).2.1
  exchange := (pair_relations_of_injective _ (toMatrixRingHom_injective (Pi.basisFun R (Fin 2)))
    (matrixPair R) _ _ (LinearMap.toMatrix_toLin _ _ _) (LinearMap.toMatrix_toLin _ _ _)).2.2

/-- The pair with the exchange involution negated. -/
def reversePair {B : Type u} [Ring B] (s : Pair B) : Pair B where
  P := s.P
  F := -s.F
  P_sq := s.P_sq
  F_sq := by rw [neg_sq, s.F_sq]
  exchange := by rw [neg_mul, neg_mul_neg, s.exchange]

/-- Negating the exchange involution negates the orientation sign. -/
theorem orientationSign_reversePair {E : Type v} [AddCommGroup E] [Module ℤ E]
    (o : IntegralOrientation E) (s : Pair (Module.End ℤ E))
    (b : Basis (Fin 1) ℤ (LinearMap.range s.P)) :
    orientationSign o (reversePair s) b = -orientationSign o s b := by
  have hv : basisVolume (exchangeBasis (reversePair s) b) = -basisVolume (exchangeBasis s b) := by
    obtain ⟨r0, r1⟩ := exchangeBasis_apply (reversePair s) b
    obtain ⟨e0, e1⟩ := exchangeBasis_apply s b
    simp only [basisVolume, r0, r1, e0, e1]
    change exteriorPower.ιMulti ℤ 2 ![(b 0 : E), (-s.F) (b 0)] = _
    rw [LinearMap.neg_apply, ιMulti_snd_neg]
  simp only [orientationSign, hv, map_neg, Finsupp.coe_neg, Pi.neg_apply]

set_option linter.unusedSimpArgs false in
/-- Conjugation by `!![1, 0; 0, -1]` fixes the projector and negates the exchange matrix. -/
theorem orientation_reversal_matrices :
    let D : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;0,-1]
    D.det = -1 ∧ D * projectorMatrix ℤ * D = projectorMatrix ℤ ∧
    D * exchangeMatrix ℤ * D = -exchangeMatrix ℤ ∧
    D * !![0,1;0,0] * D = -!![0,1;0,0] ∧
    D * !![0,-1;1,0] * D = -!![0,-1;1,0] ∧
    D * !![-1,1;-1,0] * D = !![-1,-1;1,0] ∧
    D * !![1,-1;0,1] * D = !![1,1;0,1] := by
  intro D
  refine ⟨by simp [D, Matrix.det_fin_two_of], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two, projectorMatrix, exchangeMatrix])

/-- Every lattice of rank two carries orientation signs of both kinds. -/
theorem both_orientation_signs {E : Type v} [AddCommGroup E] [Module ℤ E]
    [Module.Free ℤ E] [Module.Finite ℤ E] (h : Module.finrank ℤ E = 2)
    (o : IntegralOrientation E) :
    (∃ (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)),
      orientationSign o s b = 1) ∧
    (∃ (s : Pair (Module.End ℤ E)) (b : Basis (Fin 1) ℤ (LinearMap.range s.P)),
      orientationSign o s b = -1) := by
  let B := Module.finBasisOfFinrankEq ℤ E h
  have hr := pair_relations_of_injective _ (toMatrixRingHom_injective B) (matrixPair ℤ) _ _
    (LinearMap.toMatrix_toLin B B (projectorMatrix ℤ)) (LinearMap.toMatrix_toLin B B (exchangeMatrix ℤ))
  let s : Pair (Module.End ℤ E) := ⟨_, _, hr.1, hr.2.1, hr.2.2⟩
  obtain ⟨b⟩ := exists_range_basis s h
  have hrev := orientationSign_reversePair o s b
  rcases (orientationSign_independent o s b b).2 with h1 | h1
  · exact ⟨⟨s, b, h1⟩, ⟨reversePair s, b, by rw [hrev, h1]⟩⟩
  · exact ⟨⟨reversePair s, b, by rw [hrev, h1, neg_neg]⟩, ⟨s, b, h1⟩⟩

end ProjectorExchange
