/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.GraphNormalization

/-!
# Matrix equivalences and graph pairings

The elementary matrix equivalences, the finite-index multiplication identity and the auxiliary
metric-pairing identity, with their private dependencies.
-/

noncomputable section
universe u v
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
namespace HolomorphicGraph
variable {n : ℕ}

section
variable {U : Type u} {W : Type v}
variable [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

private theorem mem_kernelPlane_iff (Z : U →ₗ[ℂ] W) (x : U × W) :
    x ∈ kernelPlane Z ↔ x.2 = -Z x.1 := by
  rw [kernelPlane, LinearMap.mem_ker, eq_neg_iff_add_eq_zero, add_comm]
  rfl

end

private theorem ofReal_det_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    (M.map Complex.ofReal).det ≠ 0 := by
  have := Complex.ofRealHom.map_det M
  rw [show Complex.ofRealHom.mapMatrix M = M.map Complex.ofReal from rfl] at this
  rw [← this]
  simpa using hM

/-- The linear automorphism of `ℂⁿ` given by an invertible real matrix. -/
private def realChangeEquiv (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (M.map Complex.ofReal).toLin'
    ⟨Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (ofReal_det_ne_zero hM))),
      Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (ofReal_det_ne_zero hM)))⟩

private theorem realChangeEquiv_apply (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (v : Fin n → ℂ) : realChangeEquiv M hM v = (M.map Complex.ofReal).mulVec v := rfl

private theorem map_ofReal_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- The bilinear pairing `(Ax)ᵀ K (Ay)` vanishes identically exactly when `Aᵀ K A = 0`. -/
private theorem frame_pairing_zero_iff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (K : Matrix I I ℂ) :
    (∀ x y : J → ℂ, dotProduct (A.mulVec x) (K.mulVec (A.mulVec y)) = 0) ↔
      A.transpose * K * A = 0 := by
  have key : ∀ x y : J → ℂ, dotProduct (A.mulVec x) (K.mulVec (A.mulVec y)) =
      dotProduct x ((A.transpose * K * A).mulVec y) := by
    intro x y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x A.transpose,
      Matrix.vecMul_transpose]
  simp only [key]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mulVec_single, dotProduct_single] using this
  · intro h x y
    simp [h]

private theorem mulVec_star_ofReal {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℂ) :
    (M.map Complex.ofReal).mulVec (star x) = star ((M.map Complex.ofReal).mulVec x) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem quotientMatrix_mulVec_elim (Z : Matrix (Fin n) (Fin n) ℂ) (a b : CVector n) :
    (quotientMatrix Z).mulVec (Sum.elim a b) = Z.mulVec a + b := by
  rw [quotientMatrix, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.one_mulVec]

/-- On `det Im Z ≠ 0` every vector is a sum of a vector of the kernel plane and of the conjugate
of one. -/
private theorem decompose_kernel_conj (Z : Matrix (Fin n) (Fin n) ℂ)
    (h : (Z.map Complex.im).det ≠ 0) (x : Fin n ⊕ Fin n → ℂ) :
    ∃ p q : Fin n ⊕ Fin n → ℂ, x = p + q ∧ (quotientMatrix Z).mulVec p = 0 ∧
      (quotientMatrix Z).mulVec (star q) = 0 := by
  obtain ⟨-, hcod⟩ := (real_transversality Z).1.2 h
  have hmem : (fun i => x (Sum.inl i), fun i => x (Sum.inr i)) ∈
      matrixKernel Z ⊔ matrixKernel (Z.map star) := by
    rw [codisjoint_iff.1 hcod]; trivial
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hmem
  refine ⟨Sum.elim p.1 p.2, Sum.elim q.1 q.2, ?_, ?_, ?_⟩
  · ext (i | i)
    · exact (congrArg (fun y => y.1 i) hpq).symm
    · exact (congrArg (fun y => y.2 i) hpq).symm
  · rw [quotientMatrix_mulVec_elim]
    have := (mem_kernelPlane_iff _ _).1 hp
    rw [Matrix.toLin'_apply] at this
    rw [this, add_neg_cancel]
  · have hq2 := (conjugate_graph_mem Z q).2 hq
    have hs : star (Sum.elim q.1 q.2) = Sum.elim (star q.1) (star q.2) := by
      ext (i | i) <;> rfl
    rw [hs, quotientMatrix_mulVec_elim]
    have := (mem_kernelPlane_iff _ _).1 hq2
    rw [Matrix.toLin'_apply] at this
    simp only [Prod.map_fst, Prod.map_snd] at this
    rw [this, add_neg_cancel]

private theorem graphMatrix_mulVec (Z : Matrix (Fin n) (Fin n) ℂ) (u : CVector n) :
    (graphMatrix Z).mulVec u = Sum.elim u (-Z.mulVec u) := by
  rw [graphMatrix, Matrix.fromRows_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]

/-- The linear automorphism of `ℂⁿ` given by an invertible complex matrix. -/
private def matrixEquiv (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective A.toLin'
    ⟨Matrix.mulVec_injective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA)),
      Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hA))⟩

private theorem ofReal_dotProduct {I : Type*} [Fintype I] (x y : I → ℝ) (M : Matrix I I ℝ) :
    dotProduct (fun j => (x j : ℂ)) ((M.map Complex.ofReal).mulVec fun j => (y j : ℂ)) =
      ((dotProduct x (M.mulVec y) : ℝ) : ℂ) := by
  simp [dotProduct, Matrix.mulVec]

private theorem map_ofReal_mul' {I : Type*} [Fintype I] (A B : Matrix I I ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- A vector of the kernel plane is the column frame applied to its `U` part. -/
private theorem kernel_eq_graphMatrix {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (p : Fin n ⊕ Fin n → ℂ)
    (hp : (quotientMatrix Z).mulVec p = 0) :
    p = (graphMatrix Z).mulVec (fun i => p (Sum.inl i)) := by
  rw [graphMatrix_mulVec]
  have h2 : (fun i => p (Sum.inr i)) = -Z.mulVec (fun i => p (Sum.inl i)) := by
    have := hp
    rw [← Sum.elim_comp_inl_inr p, quotientMatrix_mulVec_elim] at this
    exact eq_neg_of_add_eq_zero_right this
  ext (i | i)
  · rfl
  · exact congrFun h2 i

/-- On the isotropic locus the graph complex structure preserves the form: `Jᵀ K J = K`. -/
private theorem graph_symplectic {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    (graphComplexStructure Z).transpose * K * graphComplexStructure Z = K := by
  set J := graphComplexStructure Z
  set Jc := J.map Complex.ofReal
  set Kc := K.map Complex.ofReal
  have he := (graphComplexStructure_eigen Z hZ).1
  have hP : ∀ p, (quotientMatrix Z).mulVec p = 0 → Jc.mulVec p = -Complex.I • p :=
    fun p hp => (he p).2 hp
  have hQ : ∀ q, (quotientMatrix Z).mulVec (star q) = 0 → Jc.mulVec q = Complex.I • q := by
    intro q hq
    have h1 := (he (star q)).2 hq
    rw [mulVec_star_ofReal] at h1
    have := congrArg star h1
    rw [star_star, star_smul, star_star] at this
    rw [this]
    simp
  have hframe := kernel_eq_graphMatrix Z
  have hisoP : ∀ p p', (quotientMatrix Z).mulVec p = 0 → (quotientMatrix Z).mulVec p' = 0 →
      dotProduct p (Kc.mulVec p') = 0 := by
    intro p p' hp hp'
    rw [hframe p hp, hframe p' hp']
    exact (frame_pairing_zero_iff _ _).2 hiso _ _
  have hisoQ : ∀ q q', (quotientMatrix Z).mulVec (star q) = 0 →
      (quotientMatrix Z).mulVec (star q') = 0 → dotProduct q (Kc.mulVec q') = 0 := by
    intro q q' hq hq'
    have h1 := hisoP _ _ hq hq'
    have h2 : star (dotProduct (star q) (Kc.mulVec (star q'))) = dotProduct q (Kc.mulVec q') := by
      simp [dotProduct, Matrix.mulVec, Kc, star_sum, mul_comm]
    rw [← h2, h1, star_zero]
  have hB : ∀ x y : Fin n ⊕ Fin n → ℂ,
      dotProduct x (((J.transpose * K * J - K).map Complex.ofReal).mulVec y) =
        dotProduct (Jc.mulVec x) (Kc.mulVec (Jc.mulVec y)) - dotProduct x (Kc.mulVec y) := by
    intro x y
    rw [Matrix.map_sub _ (fun a b => Complex.ofReal_sub a b), map_ofReal_mul', map_ofReal_mul',
      Matrix.transpose_map, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Jc.transpose, Matrix.vecMul_transpose]
  have hzero : ∀ x y : Fin n ⊕ Fin n → ℂ,
      dotProduct x (((J.transpose * K * J - K).map Complex.ofReal).mulVec y) = 0 := by
    intro x y
    obtain ⟨p, q, rfl, hp, hq⟩ := decompose_kernel_conj Z hZ x
    obtain ⟨p', q', rfl, hp', hq'⟩ := decompose_kernel_conj Z hZ y
    rw [hB]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hP p hp, hP p' hp', hQ q hq,
      hQ q' hq', Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hisoP p p' hp hp', hisoQ q q' hq hq']
    linear_combination (-(dotProduct q (Kc.mulVec p')) - dotProduct p (Kc.mulVec q')) *
      Complex.I_mul_I
  have hM : (J.transpose * K * J - K).map Complex.ofReal = 0 := by
    ext i j
    have := hzero (Pi.single i 1) (Pi.single j 1)
    simpa [Matrix.mulVec_single_one, dotProduct_single] using this
  have h0 : J.transpose * K * J - K = 0 := by
    ext i j
    have := congrFun (congrFun hM i) j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.zero_apply] at this ⊢
    exact_mod_cast this
  exact sub_eq_zero.1 h0

private theorem real_mulVec_dotProduct {I : Type*} [Fintype I] (J : Matrix I I ℝ) (x u : I → ℝ) :
    dotProduct (J.mulVec x) u = dotProduct x (J.transpose.mulVec u) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- On the isotropic locus, `JᵀK = -KJ`. -/
private theorem graph_transpose_form {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0) :
    (graphComplexStructure Z).transpose * K = -(K * graphComplexStructure Z) := by
  set J := graphComplexStructure Z
  have hJJ : J * J = -1 := graphComplexStructure_square Z hZ
  have hs := graph_symplectic K Z hZ hiso
  calc J.transpose * K = J.transpose * K * (J * -J) := by
        rw [Matrix.mul_neg, hJJ, neg_neg, Matrix.mul_one]
    _ = (J.transpose * K * J) * -J := by simp only [Matrix.mul_assoc]
    _ = -(K * J) := by rw [hs, Matrix.mul_neg]

private theorem graph_metric_pairing_aux {n : ℕ} (K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hK : K.transpose = -K) (hKn : K.det ≠ 0) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : (Z.map Complex.im).det ≠ 0)
    (hiso : (graphMatrix Z).transpose*K.map Complex.ofReal*graphMatrix Z = 0)
    (x y : Fin n ⊕ Fin n → ℝ) :
    let J := graphComplexStructure Z
    let xc : Fin n ⊕ Fin n → ℂ := fun j => x j
    let yc : Fin n ⊕ Fin n → ℂ := fun j => y j
    let jx : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec x j
    let jy : Fin n ⊕ Fin n → ℂ := fun j => J.mulVec y j
    Complex.I * dotProduct (xc + Complex.I • jx)
      ((K.map Complex.ofReal).mulVec (star (yc + Complex.I • jy))) =
      2*((dotProduct x ((K*J).mulVec y) : ℝ) : ℂ) + 2*Complex.I*((dotProduct x (K.mulVec y) : ℝ) : ℂ) := by
  intro J xc yc jx jy
  have hT : J.transpose * K = -(K * J) := graph_transpose_form K Z hZ hiso
  have hs : J.transpose * K * J = K := graph_symplectic K Z hZ hiso
  have hstar : star (yc + Complex.I • jy) = yc - Complex.I • jy := by
    ext j
    simp [yc, jy, sub_eq_add_neg]
  have e1 : dotProduct xc ((K.map Complex.ofReal).mulVec yc) =
      ((dotProduct x (K.mulVec y) : ℝ) : ℂ) := ofReal_dotProduct x y K
  have e2 : dotProduct xc ((K.map Complex.ofReal).mulVec jy) =
      ((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ) := by
    rw [show jy = fun j => ((J.mulVec y) j : ℂ) from rfl, ofReal_dotProduct, Matrix.mulVec_mulVec]
  have e3 : dotProduct jx ((K.map Complex.ofReal).mulVec yc) =
      -((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ) := by
    rw [show jx = fun j => ((J.mulVec x) j : ℂ) from rfl, ofReal_dotProduct, real_mulVec_dotProduct,
      Matrix.mulVec_mulVec, hT, Matrix.neg_mulVec, dotProduct_neg, Complex.ofReal_neg]
  have e4 : dotProduct jx ((K.map Complex.ofReal).mulVec jy) =
      ((dotProduct x (K.mulVec y) : ℝ) : ℂ) := by
    rw [show jx = fun j => ((J.mulVec x) j : ℂ) from rfl,
      show jy = fun j => ((J.mulVec y) j : ℂ) from rfl, ofReal_dotProduct, real_mulVec_dotProduct,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hs]
  rw [hstar, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, add_dotProduct, add_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, e1, e2, e3, e4]
  simp only [smul_eq_mul]
  linear_combination (-Complex.I * ((dotProduct x (K.mulVec y) : ℝ) : ℂ) -
    2 * ((dotProduct x ((K * J).mulVec y) : ℝ) : ℂ)) * Complex.I_mul_I

end HolomorphicGraph
