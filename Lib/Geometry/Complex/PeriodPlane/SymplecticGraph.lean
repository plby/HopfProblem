/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph

/-! # Symplectic graph planes and their Hermitian forms -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

def standardSymplectic {r : ℕ}
    (v w : (Fin r → ℂ) × (Fin r → ℂ)) : ℂ :=
  ∑ j, (v.1 j * w.2 j - v.2 j * w.1 j)
def symplecticGraphColumn {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) :
    (Fin r → ℂ) × (Fin r → ℂ) := (Pi.single j 1, fun k => -Ω k j)
theorem symplecticGraph_pairing {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    standardSymplectic (symplecticGraphColumn Ω i) (symplecticGraphColumn Ω j) =
      Ω j i - Ω i j := by
  simp [standardSymplectic, symplecticGraphColumn, Finset.sum_sub_distrib, Pi.single_apply,
    mul_ite, ite_mul]
  ring

theorem symplecticGraph_isotropic_iff {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ) :
    (∀ i j, standardSymplectic (symplecticGraphColumn Ω i) (symplecticGraphColumn Ω j) = 0) ↔
      Ω.transpose = Ω := by
  simp only [symplecticGraph_pairing, sub_eq_zero]
  constructor
  · intro h
    ext i j
    exact h i j
  · intro h i j
    exact congrFun (congrFun h i) j

theorem symplecticGraph_hermitian {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ)
    (hΩ : Ω.transpose = Ω) (i j : Fin r) :
    Complex.I * standardSymplectic (symplecticGraphColumn Ω i)
      ((fun k => conj ((symplecticGraphColumn Ω j).1 k)),
       (fun k => conj ((symplecticGraphColumn Ω j).2 k))) = (-2 : ℂ) * (Ω i j).im := by
  have hij : Ω j i = Ω i j := congrFun (congrFun hΩ i) j
  simp [standardSymplectic, symplecticGraphColumn, Finset.sum_sub_distrib, Pi.single_apply,
    mul_ite, ite_mul, hij]
  apply Complex.ext <;> simp <;> ring
end ComplexGeometry

namespace ComplexGeometry
universe uV uW
def HasHermitianInertia {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (H : W → W → ℂ) (p q : ℕ) : Prop :=
  ∃ e : W ≃ₗ[ℂ] ((Fin p → ℂ) × (Fin q → ℂ)), ∀ v,
    H v v = ((∑ i, Complex.normSq ((e v).1 i))-(∑ i, Complex.normSq ((e v).2 i)) : ℝ)
section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable (R : RealForm V W) (r : ℕ)
structure SymplecticBasisData where
  realBasis : GraphReal r ≃ₗ[ℝ] V
  complexBasis : GraphComplex r ≃ₗ[ℂ] W
  real_compatible : ∀ v, complexBasis ((normalizedRealForm r).embed v) = R.embed (realBasis v)
  form : W →ₗ[ℂ] W →ₗ[ℂ] ℂ
  form_coordinates : ∀ x y, form (complexBasis x) (complexBasis y) = standardSymplectic x y
variable {r R} (S : SymplecticBasisData R r)
def symplecticBasisGraph (Ω : Matrix (Fin r) (Fin r) ℂ) : Submodule ℂ W :=
  (originalGraphPlane Ω).map S.complexBasis.toLinearMap

def symplecticBasisGraphFrame (Ω : Matrix (Fin r) (Fin r) ℂ) :
    (Fin r → ℂ) ≃ₗ[ℂ] symplecticBasisGraph S Ω where
  toFun v := ⟨S.complexBasis (v,-Ω.mulVec v),
    Submodule.mem_map.mpr ⟨(v,-Ω.mulVec v), (originalGraphPlane_mem Ω _).mpr rfl, rfl⟩⟩
  invFun w := (S.complexBasis.symm w.val).1
  map_add' v w := by
    apply Subtype.ext
    change S.complexBasis (v+w,-Ω.mulVec (v+w)) =
      S.complexBasis (v,-Ω.mulVec v) + S.complexBasis (w,-Ω.mulVec w)
    rw [← map_add]
    congr 1
    simp [Matrix.mulVec_add, add_comm]
  map_smul' c v := by
    apply Subtype.ext
    change S.complexBasis (c • v,-Ω.mulVec (c • v)) =
      c • S.complexBasis (v,-Ω.mulVec v)
    rw [← map_smul]
    congr 1
    simp [Matrix.mulVec_smul, smul_neg]
  left_inv v := congrArg Prod.fst (S.complexBasis.symm_apply_apply (v,-Ω.mulVec v))
  right_inv w := by
    apply Subtype.ext
    obtain ⟨z,hz,heq⟩ := Submodule.mem_map.mp w.property
    change S.complexBasis ((S.complexBasis.symm w.val).1,
      -Ω.mulVec (S.complexBasis.symm w.val).1) = w.val
    change S.complexBasis z = w.val at heq
    rw [← heq]
    rw [S.complexBasis.symm_apply_apply]
    congr 1
    exact Prod.ext rfl ((originalGraphPlane_mem Ω z).mp hz).symm

theorem symplecticBasisGraphFrame_apply (Ω : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) :
    (symplecticBasisGraphFrame S Ω v).val = S.complexBasis (v,-Ω.mulVec v) := rfl

/-- The symplectic pairing of two graph vectors. -/
theorem standardSymplectic_graph {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ)
    (v w : Fin r → ℂ) :
    standardSymplectic (v,-Ω.mulVec v) (w,-Ω.mulVec w) =
      ∑ i, ∑ j, v i * (Ω j i - Ω i j) * w j := by
  change Fin r → Fin r → ℂ at Ω
  simp only [standardSymplectic, Pi.neg_apply, Matrix.mulVec, dotProduct,
    mul_neg, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_neg_distrib, mul_sub]
  rw [Finset.sum_comm (f := fun i j => Ω i j * v j * w i)]
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  ring

theorem symplecticBasisGraph_lagrangian_iff (Ω : Matrix (Fin r) (Fin r) ℂ) :
    (Module.finrank ℂ (symplecticBasisGraph S Ω) = r ∧
      ∀ x ∈ symplecticBasisGraph S Ω, ∀ y ∈ symplecticBasisGraph S Ω, S.form x y = 0) ↔
      Ω.transpose = Ω := by
  have hdim : Module.finrank ℂ (symplecticBasisGraph S Ω) = r := by
    rw [← (symplecticBasisGraphFrame S Ω).finrank_eq]
    simp
  constructor
  · intro h
    apply (symplecticGraph_isotropic_iff Ω).mp
    intro i j
    have hmem (k : Fin r) : S.complexBasis (symplecticGraphColumn Ω k) ∈ symplecticBasisGraph S Ω := by
      apply Submodule.mem_map.mpr
      refine ⟨symplecticGraphColumn Ω k, (originalGraphPlane_mem Ω _).mpr ?_, rfl⟩
      funext l
      simp [symplecticGraphColumn, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    rw [← S.form_coordinates]
    exact h.2 _ (hmem i) _ (hmem j)
  · intro h
    refine ⟨hdim, ?_⟩
    intro x hx y hy
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hy
    have hv' : v = (v.1,-Ω.mulVec v.1) := Prod.ext rfl ((originalGraphPlane_mem Ω v).mp hv)
    have hw' : w = (w.1,-Ω.mulVec w.1) := Prod.ext rfl ((originalGraphPlane_mem Ω w).mp hw)
    change S.form (S.complexBasis v) (S.complexBasis w) = 0
    rw [S.form_coordinates, hv', hw', standardSymplectic_graph]
    have hij : ∀ i j, Ω j i = Ω i j := fun i j => congrFun (congrFun h i) j
    simp [hij]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] in
/-- A real compatible basis intertwines the two conjugations. -/
theorem symplecticBasis_conj (z : GraphComplex r) :
    R.conjMap (S.complexBasis z) = S.complexBasis ((normalizedRealForm r).conjMap z) := by
  have hd := congrArg S.complexBasis ((normalizedRealForm r).decompose z)
  rw [map_add, map_smul, S.real_compatible, S.real_compatible] at hd
  rw [← hd, map_add, R.conjMap_embed, R.conjMap_I_smul, R.conjMap_embed,
    RealForm.conjMap_apply, map_sub, map_smul, S.real_compatible, S.real_compatible]
  simp [neg_smul, sub_eq_add_neg]

theorem symplecticBasisGraph_transverse_iff (Ω : Matrix (Fin r) (Fin r) ℂ) :
    IsCompl (symplecticBasisGraph S Ω) (conjugate R (symplecticBasisGraph S Ω)) ↔
      IsUnit (Ω.map Complex.im).det := by
  have hc : conjugate R (symplecticBasisGraph S Ω) =
      (conjugate (normalizedRealForm r) (originalGraphPlane Ω)).map S.complexBasis.toLinearMap := by
    ext z
    rw [mem_conjugate_iff]
    constructor
    · intro hz
      refine Submodule.mem_map.mpr ⟨S.complexBasis.symm z, ?_, S.complexBasis.apply_symm_apply z⟩
      rw [mem_conjugate_iff]
      obtain ⟨v,hv,heq⟩ := Submodule.mem_map.mp hz
      have hh := symplecticBasis_conj S (S.complexBasis.symm z)
      rw [S.complexBasis.apply_symm_apply] at hh
      have he : (normalizedRealForm r).conjMap (S.complexBasis.symm z) = v :=
        S.complexBasis.injective (hh.symm.trans heq.symm)
      exact he ▸ hv
    · rintro ⟨v,hv,rfl⟩
      change R.conjMap (S.complexBasis v) ∈ symplecticBasisGraph S Ω
      rw [symplecticBasis_conj]
      exact Submodule.mem_map.mpr ⟨_,hv,rfl⟩
  rw [hc]
  exact (Submodule.orderIsoMapComap S.complexBasis).isCompl_iff.symm.trans
    (originalGraphPlane_transverse_iff Ω)

def symplecticBasisHermitian (Ω : Matrix (Fin r) (Fin r) ℂ)
    (v w : symplecticBasisGraph S Ω) : ℂ :=
  Complex.I * S.form v.val (R.embed (R.re w.val)-Complex.I • R.embed (R.im w.val))

/-- The Hermitian pairing of graph vectors in the standard basis. -/
theorem standardSymplectic_graph_conj {r : ℕ} (Ω : Matrix (Fin r) (Fin r) ℂ)
    (v w : Fin r → ℂ) :
    standardSymplectic (v,-Ω.mulVec v)
      ((fun k => conj (w k)), fun k => conj ((-Ω.mulVec w) k)) =
      ∑ i, ∑ j, v i * (Ω j i - conj (Ω i j)) * conj (w j) := by
  change Fin r → Fin r → ℂ at Ω
  simp only [standardSymplectic, Pi.neg_apply, Matrix.mulVec, dotProduct,
    map_neg, map_sum, map_mul, mul_neg, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_neg_distrib, mul_sub]
  rw [Finset.sum_comm (f := fun i j => Ω i j * v j * conj (w i))]
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  ring

theorem symplecticBasisHermitian_matrix (Ω : Matrix (Fin r) (Fin r) ℂ)
    (hΩ : Ω.transpose = Ω) (v w : Fin r → ℂ) :
    symplecticBasisHermitian S Ω (symplecticBasisGraphFrame S Ω v) (symplecticBasisGraphFrame S Ω w) =
      ∑ i, ∑ j, v i * ((-2 : ℂ)*(Ω i j).im) * conj (w j) := by
  change Complex.I * S.form _ (R.conjMap _) = _
  rw [symplecticBasisGraphFrame_apply, symplecticBasisGraphFrame_apply,
    symplecticBasis_conj, S.form_coordinates, normalizedRealForm_conjMap,
    standardSymplectic_graph_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hij : Ω j i = Ω i j := congrFun (congrFun hΩ i) j
  have he : Complex.I * (Ω j i - conj (Ω i j)) = (-2 : ℂ) * (Ω i j).im := by
    rw [hij]
    apply Complex.ext <;> simp <;> ring
  calc
    _ = v i * (Complex.I * (Ω j i - conj (Ω i j))) * conj (w j) := by ring
    _ = _ := by rw [he]

/-- Complexification of a real linear map in coordinate spaces. -/
def complexifyCoordinates {a b : ℕ} (f : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ) where
  toFun z i := ⟨f (fun j => (z j).re) i, f (fun j => (z j).im) i⟩
  map_add' z w := by
    change (fun i => Complex.mk (f ((fun j => (z j).re) + (fun j => (w j).re)) i)
      (f ((fun j => (z j).im) + (fun j => (w j).im)) i)) = _
    funext i
    apply Complex.ext <;> simp
  map_smul' c z := by
    have hre : (fun j => (c * z j).re) = c.re • (fun j => (z j).re) - c.im • (fun j => (z j).im) := by
      funext j
      simp [Complex.mul_re]
    have him : (fun j => (c * z j).im) = c.re • (fun j => (z j).im) + c.im • (fun j => (z j).re) := by
      funext j
      simp [Complex.mul_im, mul_comm, add_comm]
    change (fun i => Complex.mk (f (fun j => (c * z j).re) i)
      (f (fun j => (c * z j).im) i)) = _
    rw [hre, him]
    funext i
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, mul_comm, add_comm]

/-- Complexification of a real coordinate isomorphism. -/
def complexifyCoordinateEquiv {a b : ℕ} (e : (Fin a → ℝ) ≃ₗ[ℝ] (Fin b → ℝ)) :
    (Fin a → ℂ) ≃ₗ[ℂ] (Fin b → ℂ) where
  __ := complexifyCoordinates e.toLinearMap
  invFun := complexifyCoordinates e.symm.toLinearMap
  left_inv z := by
    funext i
    apply Complex.ext <;> change (e.symm (e _)) i = _ <;> rw [e.symm_apply_apply]
  right_inv z := by
    funext i
    apply Complex.ext <;> change (e (e.symm _)) i = _ <;> rw [e.apply_symm_apply]

/-- Concatenation of complex coordinate vectors. -/
def finAppendComplexEquiv (a b : ℕ) :
    ((Fin a → ℂ) × (Fin b → ℂ)) ≃ₗ[ℂ] (Fin (a+b) → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin b) ℂ ℂ).symm.trans
    (LinearEquiv.funCongrLeft ℂ ℂ finSumFinEquiv.symm)

/-- Real inertia coordinates extended complex linearly. -/
def hermitianInertiaCoordinates {r p q : ℕ}
    (e : (Fin r → ℝ) ≃ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) :
    (Fin r → ℂ) ≃ₗ[ℂ] ((Fin p → ℂ) × (Fin q → ℂ)) :=
  (complexifyCoordinateEquiv (e.trans (finAppendEquiv p q))).trans
    (finAppendComplexEquiv p q).symm

/-- Real and imaginary parts of the extended inertia coordinates. -/
theorem hermitianInertiaCoordinates_parts {r p q : ℕ}
    (e : (Fin r → ℝ) ≃ₗ[ℝ] ((Fin p → ℝ) × (Fin q → ℝ))) (v : Fin r → ℂ) :
    hermitianInertiaCoordinates e v =
      ((fun i => ⟨(e (fun j => (v j).re)).1 i, (e (fun j => (v j).im)).1 i⟩),
       (fun i => ⟨(e (fun j => (v j).re)).2 i, (e (fun j => (v j).im)).2 i⟩)) := by
  apply Prod.ext <;> funext i <;>
    simp [hermitianInertiaCoordinates, finAppendComplexEquiv, finAppendEquiv,
      complexifyCoordinateEquiv, complexifyCoordinates, LinearEquiv.funCongrLeft_apply,
      LinearEquiv.sumArrowLequivProdArrow] <;> exact ⟨rfl, rfl⟩

/-- A real symmetric matrix has a real Hermitian diagonal value. -/
theorem realMatrix_hermitian_diagonal {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (hA : A.transpose = A) (v : Fin r → ℂ) :
    (∑ i, ∑ j, v i * (A i j : ℂ) * conj (v j)) =
      (dotProduct (fun i => (v i).re) (A.mulVec (fun i => (v i).re)) +
       dotProduct (fun i => (v i).im) (A.mulVec (fun i => (v i).im)) : ℝ) := by
  change Fin r → Fin r → ℝ at A
  have hsym : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun hA i) j
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero,
      zero_mul, zero_add, add_zero, mul_neg, sub_neg_eq_add, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;>
      apply Finset.sum_congr rfl <;> intro j hj <;> ring
  · simp only [Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, mul_zero, sub_zero,
      zero_mul, zero_add, add_zero, mul_neg, Finset.sum_sub_distrib]
    have he : (∑ i, ∑ j, (v i).im * A i j * (v j).re) =
        ∑ i, ∑ j, (v i).re * A i j * (v j).im := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsym j i]
      ring
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    linear_combination he

theorem symplecticBasisHermitian_inertia (Ω : Matrix (Fin r) (Fin r) ℂ)
    (hΩ : Ω.transpose = Ω) (p q : ℕ)
    (hI : HasInertia (fun v : Fin r → ℝ => dotProduct v (((-2:ℝ) • Ω.map Complex.im).mulVec v)) p q) :
    HasHermitianInertia (symplecticBasisHermitian S Ω) p q := by
  obtain ⟨e,he⟩ := hI
  refine ⟨(symplecticBasisGraphFrame S Ω).symm.trans (hermitianInertiaCoordinates e), ?_⟩
  intro x
  obtain ⟨v,rfl⟩ := (symplecticBasisGraphFrame S Ω).surjective x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    hermitianInertiaCoordinates_parts]
  rw [symplecticBasisHermitian_matrix S Ω hΩ]
  have hs : ((-2:ℝ) • Ω.map Complex.im).transpose = (-2:ℝ) • Ω.map Complex.im := by
    ext i j
    have hij : Ω j i = Ω i j := congrFun (congrFun hΩ i) j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact congrArg (fun z : ℂ => (-2:ℝ) * z.im) hij
  have hh := realMatrix_hermitian_diagonal ((-2:ℝ) • Ω.map Complex.im) hs v
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat] at hh
  rw [hh]
  congr 1
  change ∀ v, dotProduct v (((-2:ℝ) • Ω.map Complex.im).mulVec v) = _ at he
  rw [he, he]
  simp only [Complex.normSq_apply, Finset.sum_add_distrib, pow_two]
  ring
end
end ComplexGeometry
end
