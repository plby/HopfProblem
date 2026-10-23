/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodChart

/-!
# Indefinite compatibility

A real bilinear form `ω` on `V` is invariant under the complex structure `J_P` of a period
plane `P` exactly when the complex bilinear extension of `ω` vanishes on `P`
(`alternating_compatibility`). In normalized coordinates, where `P` is the kernel of
`w ↦ w₁ + Z w₂` with `Y = Im Z` invertible, `J_P` is explicit (`normalized_J_coordinates`) and
the form `ω(u, J_P u)` of the standard symplectic form is
`(x + X y)ᵀ Y⁻¹ (x + X y) + yᵀ Y y` (`normalized_period_form`); its inertia is twice that of
`Y` (`normalized_period_inertia`), and it may be indefinite (`normalized_period_indefinite`).
For symmetric `Z` the normalized plane is isotropic for the complex symplectic form
(`normalizedPlane_isotropic`), hence `J_P` preserves the standard symplectic form
(`normalizedSymplectic_J_invariant`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable (R : RealForm V W) (P : Submodule ℂ W) (hP : IsCompl P (conjugate R P))
include fdV fdW

omit fdV fdW in
/-- A complex bilinear form vanishing on the real form vanishes. -/
theorem bilin_eq_zero_of_embed (B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hB : ∀ x y, B (R.embed x) (R.embed y) = 0) (w w' : W) : B w w' = 0 := by
  rw [← R.decompose w, ← R.decompose w']
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB, smul_zero,
    add_zero]

omit fdV fdW in
/-- The complex bilinear extension of a real form commutes with conjugation. -/
theorem bilin_conjMap (omegaForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hΩ : ∀ x y, Ω (R.embed x) (R.embed y) = (omegaForm x y : ℂ)) (w w' : W) :
    Ω (R.conjMap w) (R.conjMap w') = conj (Ω w w') := by
  rw [R.conjMap_apply, R.conjMap_apply]
  conv_rhs => rw [← R.decompose w, ← R.decompose w']
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, hΩ, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- A real bilinear form `ω` on `V` is invariant under the complex structure of a period plane
`P` exactly when its complex bilinear extension `Ω` vanishes on `P`. -/
theorem alternating_compatibility (omegaForm : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (hΩ : ∀ x y, Ω (R.embed x) (R.embed y) = (omegaForm x y : ℂ)) :
    (∀ x y, omegaForm ((planeComplexStructureEquiv R ⟨P,hP⟩).val x)
      ((planeComplexStructureEquiv R ⟨P,hP⟩).val y) = omegaForm x y) ↔
    ∀ x ∈ P, ∀ y ∈ P, Ω x y = 0 := by
  have hJ : ∀ x, R.embed ((planeComplexStructureEquiv R ⟨P,hP⟩).val x) =
      planeJ R P hP (R.embed x) := fun x => embed_planeComplexStructure R P hP x
  constructor
  · intro h x hx y hy
    let B : W →ₗ[ℂ] W →ₗ[ℂ] ℂ := (Ω.compl₁₂ (planeJ R P hP) (planeJ R P hP)) - Ω
    have hB : ∀ a b, B (R.embed a) (R.embed b) = 0 := by
      intro a b
      show Ω (planeJ R P hP (R.embed a)) (planeJ R P hP (R.embed b)) -
        Ω (R.embed a) (R.embed b) = 0
      rw [← hJ, ← hJ, hΩ, hΩ, h, sub_self]
    have h0 := bilin_eq_zero_of_embed R B hB x y
    have h1 : B x y = Ω (planeJ R P hP x) (planeJ R P hP y) - Ω x y := rfl
    rw [h1, planeJ_apply_of_mem_left R hx, planeJ_apply_of_mem_left R hy] at h0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h0
    have h2 : (2 : ℂ) * Ω x y = 0 := by
      linear_combination -h0 + (Ω x y) * Complex.I_sq
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · intro h x y
    have hc : ∀ a ∈ conjugate R P, ∀ b ∈ conjugate R P, Ω a b = 0 := by
      intro a ha b hb
      have := h _ ha _ hb
      rw [bilin_conjMap R omegaForm Ω hΩ] at this
      simpa using this
    obtain ⟨p, hp, q, hq, hpq⟩ := exists_add_of_isCompl hP (R.embed x)
    obtain ⟨p', hp', q', hq', hpq'⟩ := exists_add_of_isCompl hP (R.embed y)
    have key : (omegaForm ((planeComplexStructureEquiv R ⟨P,hP⟩).val x)
        ((planeComplexStructureEquiv R ⟨P,hP⟩).val y) : ℂ) = (omegaForm x y : ℂ) := by
      have e1 : planeJ R P hP (p + q) = -Complex.I • p + Complex.I • q := by
        rw [map_add, planeJ_apply_of_mem_left R hp, planeJ_apply_of_mem_right R hq]
      have e2 : planeJ R P hP (p' + q') = -Complex.I • p' + Complex.I • q' := by
        rw [map_add, planeJ_apply_of_mem_left R hp', planeJ_apply_of_mem_right R hq']
      rw [← hΩ, ← hΩ, hJ, hJ, hpq, hpq', e1, e2]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h p hp p' hp', hc q hq q' hq']
      ring_nf
      rw [Complex.I_sq]
      ring
    exact_mod_cast key

end

section

/-- A real quadratic function has inertia `(p, n)`: in suitable linear coordinates it is a sum
of `p` squares minus a sum of `n` squares. -/
def HasInertia {V : Type uV} [AddCommGroup V] [Module ℝ V] (q : V → ℝ) (p n : ℕ) : Prop :=
  ∃ e : V ≃ₗ[ℝ] ((Fin p → ℝ) × (Fin n → ℝ)),
    ∀ v, q v = (∑ i, (e v).1 i ^ 2) - ∑ i, (e v).2 i ^ 2

/-- The concatenation `(Fin a → ℝ) × (Fin b → ℝ) ≃ (Fin (a + b) → ℝ)`. -/
def finAppendEquiv (a b : ℕ) : ((Fin a → ℝ) × (Fin b → ℝ)) ≃ₗ[ℝ] (Fin (a + b) → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

theorem finAppendEquiv_sq (a b : ℕ) (f : (Fin a → ℝ) × (Fin b → ℝ)) :
    ∑ i, (finAppendEquiv a b f) i ^ 2 = (∑ i, f.1 i ^ 2) + ∑ i, f.2 i ^ 2 := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finAppendEquiv, LinearEquiv.funCongrLeft_apply, LinearEquiv.sumArrowLequivProdArrow]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finAppendEquiv, LinearEquiv.funCongrLeft_apply, LinearEquiv.sumArrowLequivProdArrow]
    rfl

theorem hasInertia_congr {V : Type uV} [AddCommGroup V] [Module ℝ V] {q q' : V → ℝ} {p n : ℕ}
    (h : ∀ v, q v = q' v) (hq : HasInertia q p n) : HasInertia q' p n := by
  obtain ⟨e, he⟩ := hq
  exact ⟨e, fun v => (h v).symm.trans (he v)⟩

theorem hasInertia_comp {V : Type uV} [AddCommGroup V] [Module ℝ V]
    {V' : Type uW} [AddCommGroup V'] [Module ℝ V'] {q : V → ℝ} {p n : ℕ}
    (L : V' ≃ₗ[ℝ] V) (hq : HasInertia q p n) : HasInertia (fun v => q (L v)) p n := by
  obtain ⟨e, he⟩ := hq
  exact ⟨L.trans e, fun v => he (L v)⟩

theorem hasInertia_prod {V₁ : Type uV} [AddCommGroup V₁] [Module ℝ V₁]
    {V₂ : Type uW} [AddCommGroup V₂] [Module ℝ V₂] {q₁ : V₁ → ℝ} {q₂ : V₂ → ℝ}
    {p₁ n₁ p₂ n₂ : ℕ} (h₁ : HasInertia q₁ p₁ n₁) (h₂ : HasInertia q₂ p₂ n₂) :
    HasInertia (fun v : V₁ × V₂ => q₁ v.1 + q₂ v.2) (p₁ + p₂) (n₁ + n₂) := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨((e₁.prodCongr e₂).trans (LinearEquiv.prodProdProdComm ℝ _ _ _ _)).trans
    ((finAppendEquiv p₁ p₂).prodCongr (finAppendEquiv n₁ n₂)), fun v => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.prodProdProdComm_apply, finAppendEquiv_sq, he₁, he₂]
  ring

theorem period_form_inertia (n p q : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hdet : IsUnit Y.det)
    (hI : HasInertia (fun y : Fin n → ℝ => dotProduct y (Y.mulVec y)) p q) :
    HasInertia (fun v : (Fin n → ℝ) × (Fin n → ℝ) =>
      dotProduct (v.1+X.mulVec v.2) (Y⁻¹.mulVec (v.1+X.mulVec v.2)) +
      dotProduct v.2 (Y.mulVec v.2)) (2*p) (2*q) := by
  let L : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun v => (Y⁻¹.mulVec (v.1 + X.mulVec v.2), v.2)
      invFun := fun w => (Y.mulVec w.1 - X.mulVec w.2, w.2)
      map_add' := fun v w => by
        refine Prod.ext ?_ rfl
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add]
        abel
      map_smul' := fun c v => by
        refine Prod.ext ?_ rfl
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply,
          Prod.smul_mk, ← smul_add]
      left_inv := fun v => by
        refine Prod.ext ?_ rfl
        show Y.mulVec (Y⁻¹.mulVec (v.1 + X.mulVec v.2)) - X.mulVec v.2 = v.1
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
          add_sub_cancel_right]
      right_inv := fun w => by
        refine Prod.ext ?_ rfl
        show Y⁻¹.mulVec (Y.mulVec w.1 - X.mulVec w.2 + X.mulVec w.2) = w.1
        rw [sub_add_cancel, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
          Matrix.one_mulVec] }
  have h := hasInertia_comp L (hasInertia_prod hI hI)
  rw [two_mul, two_mul]
  refine hasInertia_congr (fun v => ?_) h
  show dotProduct (Y⁻¹.mulVec (v.1 + X.mulVec v.2)) (Y.mulVec (Y⁻¹.mulVec (v.1 + X.mulVec v.2))) +
    dotProduct v.2 (Y.mulVec v.2) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm]

theorem indefinite_rank_four : HasInertia
    (fun v : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      (v.1 0)^2 - (v.1 1)^2 + (v.2 0)^2 - (v.2 1)^2) 2 2 := by
  let e : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    { toFun := fun v => (![v.1 0, v.2 0], ![v.1 1, v.2 1])
      invFun := fun w => (![w.1 0, w.2 0], ![w.1 1, w.2 1])
      map_add' := fun v w => by
        ext i <;> fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i <;> fin_cases i <;> simp
      left_inv := fun v => by
        ext i <;> fin_cases i <;> simp
      right_inv := fun w => by
        ext i <;> fin_cases i <;> simp }
  refine ⟨e, fun v => ?_⟩
  simp [e, Fin.sum_univ_two]
  ring

theorem normalized_J_formula (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.transpose = X)
    (x y : Fin n → ℝ) :
    let a := x+X.mulVec y
    let jx := -Y.mulVec y-X.mulVec (Y⁻¹.mulVec a)
    let jy := Y⁻¹.mulVec a
    dotProduct x jy-dotProduct jx y =
      dotProduct a (Y⁻¹.mulVec a)+dotProduct y (Y.mulVec y) := by
  intro a jx jy
  have h1 : dotProduct (X.mulVec jy) y = dotProduct (X.mulVec y) jy := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hX]
  have h2 : dotProduct (Y.mulVec y) y = dotProduct y (Y.mulVec y) := dotProduct_comm _ _
  show dotProduct x jy - dotProduct (-Y.mulVec y - X.mulVec jy) y =
    dotProduct (x + X.mulVec y) jy + dotProduct y (Y.mulVec y)
  rw [sub_dotProduct, neg_dotProduct, h1, h2, add_dotProduct]
  ring

end

section

/-- Coordinatewise inclusion `ℝⁿ → ℂⁿ`. -/
def piOfRealCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- Coordinatewise real part `ℂⁿ → ℝⁿ`. -/
def piReCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

/-- Coordinatewise imaginary part `ℂⁿ → ℝⁿ`. -/
def piImCLM (n : ℕ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) i)

/-- The standard real form `ℝⁿ × ℝⁿ ⊆ ℂⁿ × ℂⁿ`. -/
def normalizedRealForm (n : ℕ) :
    RealForm ((Fin n → ℝ) × (Fin n → ℝ)) ((Fin n → ℂ) × (Fin n → ℂ)) where
  embed := (piOfRealCLM n).prodMap (piOfRealCLM n)
  re := (piReCLM n).prodMap (piReCLM n)
  im := (piImCLM n).prodMap (piImCLM n)
  re_embed v := by ext i <;> simp [piReCLM, piOfRealCLM]
  im_embed v := by ext i <;> simp [piImCLM, piOfRealCLM]
  re_I_embed v := by ext i <;> simp [piReCLM, piOfRealCLM]
  im_I_embed v := by ext i <;> simp [piImCLM, piOfRealCLM]
  decompose w := by
    ext i <;> simp [piReCLM, piImCLM, piOfRealCLM, mul_comm Complex.I, Complex.re_add_im]

theorem normalizedRealForm_coordinates (n : ℕ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) (w : (Fin n → ℂ) × (Fin n → ℂ)) :
    (normalizedRealForm n).embed u = ((fun i => (u.1 i : ℂ)),fun i => (u.2 i : ℂ)) ∧
    (normalizedRealForm n).re w = ((fun i => (w.1 i).re),fun i => (w.2 i).re) ∧
    (normalizedRealForm n).im w = ((fun i => (w.1 i).im),fun i => (w.2 i).im) :=
  ⟨rfl, rfl, rfl⟩

/-- The normalized quotient map `(w₁, w₂) ↦ w₁ + Z w₂`. -/
def normalizedQuotient (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.fst ℂ _ _ +
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Z)).comp (ContinuousLinearMap.snd ℂ _ _)

theorem normalizedQuotient_apply (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (w : (Fin n → ℂ) × (Fin n → ℂ)) :
    normalizedQuotient n Z w = w.1 + Z.mulVec w.2 := rfl

/-- The normalized period plane: the kernel of `(w₁, w₂) ↦ w₁ + Z w₂`. -/
def normalizedPlane (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)) := (normalizedQuotient n Z).toLinearMap.ker

/-- Conjugation in the standard real form is coordinatewise conjugation. -/
theorem normalizedRealForm_conjMap (n : ℕ) (w : (Fin n → ℂ) × (Fin n → ℂ)) :
    (normalizedRealForm n).conjMap w = ((fun i => conj (w.1 i)), fun i => conj (w.2 i)) := by
  rw [RealForm.conjMap_apply]
  ext i <;> apply Complex.ext <;>
    simp [normalizedRealForm, piReCLM, piImCLM, piOfRealCLM]

/-- The normalized plane has dimension `n`. -/
theorem normalizedPlane_finrank (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ) :
    Module.finrank ℂ (normalizedPlane n Z) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (normalizedQuotient n Z).toLinearMap
  have hr : LinearMap.range (normalizedQuotient n Z).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨(v, 0), ?_⟩
    show v + Z.mulVec 0 = v
    rw [Matrix.mulVec_zero, add_zero]
  rw [hr, finrank_top, Module.finrank_prod, Module.finrank_fin_fun] at h
  show Module.finrank ℂ (normalizedQuotient n Z).toLinearMap.ker = n
  omega

theorem normalizedPlane_transverse (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hY : IsUnit (Z.map Complex.im).det) :
    IsCompl (normalizedPlane n Z) (conjugate (normalizedRealForm n) (normalizedPlane n Z)) := by
  let Zc := Z.map (starRingEnd ℂ)
  have hconj : conjugate (normalizedRealForm n) (normalizedPlane n Z) = normalizedPlane n Zc := by
    ext w
    rw [mem_conjugate_iff, normalizedRealForm_conjMap]
    show normalizedQuotient n Z _ = 0 ↔ normalizedQuotient n Zc w = 0
    rw [normalizedQuotient_apply, normalizedQuotient_apply]
    have hc : ((fun i => conj (w.1 i)) + Z.mulVec fun i => conj (w.2 i)) =
        fun i => conj ((w.1 + Zc.mulVec w.2) i) := by
      funext i
      simp [Zc, Matrix.mulVec, dotProduct, map_sum]
    rw [hc]
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      simp only [Pi.zero_apply] at h'
      exact (map_eq_zero _).1 h'
    · intro h
      funext i
      show conj ((w.1 + Zc.mulVec w.2) i) = 0
      rw [h, Pi.zero_apply, map_zero]
  rw [hconj]
  rw [Submodule.isCompl_iff_disjoint _ _ (by
    rw [normalizedPlane_finrank, normalizedPlane_finrank, Module.finrank_prod,
      Module.finrank_fin_fun])]
  rw [Submodule.disjoint_def]
  intro w h1 h2
  have h1' : w.1 + Z.mulVec w.2 = 0 := h1
  have h2' : w.1 + Zc.mulVec w.2 = 0 := h2
  let Yc : Matrix (Fin n) (Fin n) ℂ := (Z.map Complex.im).map Complex.ofReal
  have hZ : Z - Zc = (2 * Complex.I) • Yc := by
    ext i j
    apply Complex.ext <;> simp [Zc, Yc] <;> ring
  have hYc : Yc.det ≠ 0 := by
    have : Yc.det = ((Z.map Complex.im).det : ℂ) := by
      rw [show Yc = Complex.ofRealHom.mapMatrix (Z.map Complex.im) from rfl, ← RingHom.map_det]
      rfl
    rw [this, Complex.ofReal_ne_zero]
    exact hY.ne_zero
  have h3 : (Z - Zc).mulVec w.2 = 0 := by
    rw [Matrix.sub_mulVec]
    have : Z.mulVec w.2 = Zc.mulVec w.2 := add_left_cancel (h1'.trans h2'.symm)
    rw [this, sub_self]
  rw [hZ, Matrix.smul_mulVec, smul_eq_zero] at h3
  have hw2 : w.2 = 0 := by
    rcases h3 with h | h
    · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    · exact Matrix.eq_zero_of_mulVec_eq_zero hYc h
  have hw1 : w.1 = 0 := by
    rw [hw2, Matrix.mulVec_zero, add_zero] at h1'
    exact h1'
  exact Prod.ext hw1 hw2

/-- The complex structure of the normalized plane on `ℝⁿ × ℝⁿ`. -/
def normalizedPlaneJ (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hY : IsUnit (Z.map Complex.im).det) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (planeComplexStructureEquiv (normalizedRealForm n)
    ⟨normalizedPlane n Z,normalizedPlane_transverse n Z hY⟩).val

theorem normalized_J_intertwines (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hY : IsUnit (Z.map Complex.im).det) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    normalizedQuotient n Z ((normalizedRealForm n).embed (normalizedPlaneJ n Z hY u)) =
      Complex.I • normalizedQuotient n Z ((normalizedRealForm n).embed u) ∧
    normalizedCoordinate n Z (normalizedPlaneJ n Z hY u) = Complex.I • normalizedCoordinate n Z u := by
  have hJ := embed_planeComplexStructure (normalizedRealForm n) (normalizedPlane n Z)
    (normalizedPlane_transverse n Z hY) u
  have hmem := planeJ_sub_I_smul_mem (normalizedRealForm n) (normalizedPlane n Z)
    (normalizedPlane_transverse n Z hY) ((normalizedRealForm n).embed u)
  have h1 : normalizedQuotient n Z ((normalizedRealForm n).embed (normalizedPlaneJ n Z hY u)) =
      Complex.I • normalizedQuotient n Z ((normalizedRealForm n).embed u) := by
    show normalizedQuotient n Z ((normalizedRealForm n).embed
      ((planeComplexStructure (normalizedRealForm n) (normalizedPlane n Z)
        (normalizedPlane_transverse n Z hY)).val u)) = _
    rw [hJ]
    have h2 : normalizedQuotient n Z (planeJ (normalizedRealForm n) (normalizedPlane n Z)
        (normalizedPlane_transverse n Z hY) ((normalizedRealForm n).embed u) -
          Complex.I • (normalizedRealForm n).embed u) = 0 := hmem
    rw [map_sub, sub_eq_zero, map_smul] at h2
    exact h2
  exact ⟨h1, h1⟩

/-- The real and imaginary parts of normalized coordinates. -/
theorem normalizedCoordinate_re_im (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (normalizedCoordinate n Z u i).re = (u.1 + (Z.map Complex.re).mulVec u.2) i ∧
    (normalizedCoordinate n Z u i).im = (Z.map Complex.im).mulVec u.2 i := by
  constructor
  · show ((u.1 i : ℂ) + Z.mulVec (fun j => (u.2 j : ℂ)) i).re = _
    rw [Complex.add_re, Complex.ofReal_re, re_mulVec_ofReal]
    rfl
  · show ((u.1 i : ℂ) + Z.mulVec (fun j => (u.2 j : ℂ)) i).im = _
    rw [Complex.add_im, Complex.ofReal_im, im_mulVec_ofReal, zero_add]

/-- Normalized coordinates are injective when `Im Z` is invertible. -/
theorem normalizedCoordinate_injective (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hY : IsUnit (Z.map Complex.im).det) : Function.Injective (normalizedCoordinate n Z) := by
  intro u u' h
  have hre : ∀ i, (u.1 + (Z.map Complex.re).mulVec u.2) i =
      (u'.1 + (Z.map Complex.re).mulVec u'.2) i := fun i => by
    rw [← (normalizedCoordinate_re_im n Z u i).1, ← (normalizedCoordinate_re_im n Z u' i).1, h]
  have him : (Z.map Complex.im).mulVec u.2 = (Z.map Complex.im).mulVec u'.2 := funext fun i => by
    rw [← (normalizedCoordinate_re_im n Z u i).2, ← (normalizedCoordinate_re_im n Z u' i).2, h]
  have h2 : u.2 = u'.2 := by
    have h0 : (Z.map Complex.im).mulVec (u.2 - u'.2) = 0 := by
      rw [Matrix.mulVec_sub, him, sub_self]
    exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hY.ne_zero h0)
  have h1 : u.1 = u'.1 := funext fun i => by
    have := hre i
    rw [Pi.add_apply, Pi.add_apply, h2] at this
    linarith
  exact Prod.ext h1 h2

theorem normalized_J_coordinates (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ) :
    let X := Z.map Complex.re
    let Y := Z.map Complex.im
    normalizedPlaneJ n Z hY (x,y) =
      (-Y.mulVec y - X.mulVec (Y⁻¹.mulVec (x+X.mulVec y)),Y⁻¹.mulVec (x+X.mulVec y)) := by
  intro X Y
  simp only [X, Y]
  apply normalizedCoordinate_injective n Z hY
  rw [(normalized_J_intertwines n Z hY (x, y)).2]
  funext i
  have hYY : (Z.map Complex.im).mulVec ((Z.map Complex.im)⁻¹.mulVec
      (x + (Z.map Complex.re).mulVec y)) = x + (Z.map Complex.re).mulVec y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hY, Matrix.one_mulVec]
  obtain ⟨hc1, hc2⟩ := normalizedCoordinate_re_im n Z
    (-(Z.map Complex.im).mulVec y - (Z.map Complex.re).mulVec ((Z.map Complex.im)⁻¹.mulVec
      (x + (Z.map Complex.re).mulVec y)),
     (Z.map Complex.im)⁻¹.mulVec (x + (Z.map Complex.re).mulVec y)) i
  obtain ⟨hu1, hu2⟩ := normalizedCoordinate_re_im n Z (x, y) i
  apply Complex.ext
  · rw [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, hu2, hc1]
    simp only [zero_mul, one_mul, zero_sub, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  · rw [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, hu1, hc2]
    simp only [zero_mul, one_mul, zero_add]
    exact (congrFun hYY i).symm

/-- The standard symplectic form on `ℝⁿ × ℝⁿ`. -/
def normalizedSymplectic (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  dotProduct u.1 v.2 - dotProduct v.1 u.2

theorem normalized_period_form (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hX : (Z.map Complex.re).transpose = Z.map Complex.re)
    (hY : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ) :
    let X := Z.map Complex.re
    let Y := Z.map Complex.im
    normalizedSymplectic n (x,y) (normalizedPlaneJ n Z hY (x,y)) =
      dotProduct (x+X.mulVec y) (Y⁻¹.mulVec (x+X.mulVec y)) + dotProduct y (Y.mulVec y) := by
  intro X Y
  have hJ := normalized_J_coordinates n Z hY x y
  simp only at hJ
  unfold normalizedSymplectic
  rw [hJ]
  exact normalized_J_formula n X Y hX x y

theorem normalized_period_inertia (n p q : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hX : (Z.map Complex.re).transpose = Z.map Complex.re)
    (hY : IsUnit (Z.map Complex.im).det)
    (hI : HasInertia (fun y : Fin n → ℝ => dotProduct y ((Z.map Complex.im).mulVec y)) p q) :
    HasInertia (fun u : (Fin n → ℝ) × (Fin n → ℝ) =>
      normalizedSymplectic n u (normalizedPlaneJ n Z hY u)) (2*p) (2*q) :=
  hasInertia_congr (fun u => (normalized_period_form n Z hX hY u.1 u.2).symm)
    (period_form_inertia n p q _ _ hY hI)

theorem normalized_period_indefinite :
    let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i => if i = 0 then Complex.I else -Complex.I)
    ∃ hY : IsUnit (Z.map Complex.im).det,
      HasInertia (fun u : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        normalizedSymplectic 2 u (normalizedPlaneJ 2 Z hY u)) 2 2 := by
  intro Z
  let d : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have hXz : Z.map Complex.re = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hYd : Z.map Complex.im = Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Z, d]
  have hdd : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [d]
  have hY : IsUnit (Z.map Complex.im).det := by
    rw [hYd]
    exact Matrix.isUnit_det_of_left_inverse hdd
  have hinv : (Z.map Complex.im)⁻¹ = Z.map Complex.im := by
    rw [hYd]
    exact Matrix.inv_eq_left_inv hdd
  have hX : (Z.map Complex.re).transpose = Z.map Complex.re := by rw [hXz, Matrix.transpose_zero]
  refine ⟨hY, hasInertia_congr (fun u => ?_) indefinite_rank_four⟩
  obtain ⟨x, y⟩ := u
  have h := normalized_period_form 2 Z hX hY x y
  simp only at h
  rw [h, hinv, hXz, hYd]
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, d]
  ring

/-- The standard symplectic form on `ℝⁿ × ℝⁿ` as a real bilinear map. -/
def normalizedSymplecticForm (n : ℕ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).compl₁₂
      (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))
      (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)) -
    (dotProductBilin ℝ ℝ).flip.compl₁₂
      (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))
      (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- The standard complex symplectic form on `ℂⁿ × ℂⁿ`. -/
def normalizedComplexSymplecticForm (n : ℕ) :
    ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₁₂
      (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))
      (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ)) -
    (dotProductBilin ℂ ℂ).flip.compl₁₂
      (LinearMap.snd ℂ (Fin n → ℂ) (Fin n → ℂ))
      (LinearMap.fst ℂ (Fin n → ℂ) (Fin n → ℂ))

theorem normalizedSymplecticForm_apply (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    normalizedSymplecticForm n u v = normalizedSymplectic n u v := rfl

theorem normalizedComplexSymplecticForm_apply (n : ℕ) (u v : (Fin n → ℂ) × (Fin n → ℂ)) :
    normalizedComplexSymplecticForm n u v = dotProduct u.1 v.2 - dotProduct v.1 u.2 := rfl

/-- The complex symplectic form restricts to the real one on `ℝⁿ × ℝⁿ`. -/
theorem normalizedComplexSymplecticForm_real (n : ℕ) (u v : (Fin n → ℝ) × (Fin n → ℝ)) :
    normalizedComplexSymplecticForm n ((normalizedRealForm n).embed u) ((normalizedRealForm n).embed v) =
      (normalizedSymplecticForm n u v : ℂ) := by
  rw [normalizedComplexSymplecticForm_apply, normalizedSymplecticForm_apply,
    (normalizedRealForm_coordinates n u (0, 0)).1, (normalizedRealForm_coordinates n v (0, 0)).1]
  simp only [normalizedSymplectic, dotProduct, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul]

/-- For symmetric `Z` the normalized plane is isotropic for the complex symplectic form:
`Ω((-Z y, y), (-Z z, z)) = yᵀ (Z - Zᵀ) z = 0`. -/
theorem normalizedPlane_isotropic (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z.transpose = Z) :
    ∀ u ∈ normalizedPlane n Z, ∀ v ∈ normalizedPlane n Z,
      normalizedComplexSymplecticForm n u v = 0 := by
  intro u hu v hv
  have hu' : u.1 + Z.mulVec u.2 = 0 := hu
  have hv' : v.1 + Z.mulVec v.2 = 0 := hv
  have hu1 : u.1 = -Z.mulVec u.2 := eq_neg_of_add_eq_zero_left hu'
  have hv1 : v.1 = -Z.mulVec v.2 := eq_neg_of_add_eq_zero_left hv'
  have hsym : dotProduct (Z.mulVec v.2) u.2 = dotProduct (Z.mulVec u.2) v.2 := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hZ]
  rw [normalizedComplexSymplecticForm_apply, hu1, hv1, neg_dotProduct, neg_dotProduct, hsym,
    sub_self]

/-- For symmetric `Z` with invertible imaginary part, the complex structure of the normalized
plane preserves the standard symplectic form: by isotropy and the bilinear compatibility
criterion. -/
theorem normalizedSymplectic_J_invariant (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z.transpose = Z) (hY : IsUnit (Z.map Complex.im).det) :
    ∀ u v, normalizedSymplectic n (normalizedPlaneJ n Z hY u) (normalizedPlaneJ n Z hY v) =
      normalizedSymplectic n u v :=
  (alternating_compatibility (normalizedRealForm n) (normalizedPlane n Z)
    (normalizedPlane_transverse n Z hY) (normalizedSymplecticForm n)
    (normalizedComplexSymplecticForm n) (normalizedComplexSymplecticForm_real n)).2
    (normalizedPlane_isotropic n Z hZ)

end

end ComplexGeometry

end
