/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.SymplecticGraph
import Center.Native.Complex.PeriodInput

/-! # Native symplectic period matrices -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex

def periodMatrix (t u v : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  !![6*u, t, 1, 0; v, u, 0, 1]
def graphMatrix (t u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![6*u,t;v,u]
def discriminant (t u v : ℂ) : ℝ := v.im - 6*u.im^2/t.im
def firstTransform (t u v : ℂ) : ℂ × ℂ × ℂ :=
  ((t-1)/t, (1-u)/t, v+2-6*(1-u)^2/t)
def secondTransform (t u v : ℂ) : ℂ × ℂ × ℂ :=
  (-1/t, 1+u/t, v-3-6*u^2/t)
def nativeForm (x y : Fin 4 → ℂ) : ℂ :=
  x 1*y 2-x 2*y 1+6*(x 0*y 3-x 3*y 0)
theorem nativeForm_invariant (x y : Fin 4 → ℂ) :
    nativeForm ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec x)
      ((Center.Native.A₁.map (Int.cast : ℤ → ℂ)).mulVec y) = nativeForm x y ∧
    nativeForm ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec x)
      ((Center.Native.A₂.map (Int.cast : ℤ → ℂ)).mulVec y) = nativeForm x y := by
  constructor <;>
    simp [nativeForm, Center.Native.A₁, Center.Native.A₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem graph_determinant (t u v : ℂ) :
    ((graphMatrix t u v).map Complex.im).det = 6*u.im^2-t.im*v.im := by
  simp [graphMatrix, Matrix.det_fin_two, pow_two]
  ring

theorem graph_nondegenerate (t u v : ℂ) (ht : t.im < 0) (hd : 0 < discriminant t u v) :
    IsUnit ((graphMatrix t u v).map Complex.im).det := by
  rw [isUnit_iff_ne_zero, graph_determinant]
  have he : 6*u.im^2-t.im*v.im = -t.im * discriminant t u v := by
    unfold discriminant
    field_simp [ne_of_lt ht]
    ring
  rw [he]
  exact (mul_pos (neg_pos.mpr ht) hd).ne'

theorem first_covariance (t u v : ℂ) (ht : t ≠ 0) :
    periodMatrix ((t-1)/t) ((1-u)/t) (v+2-6*(1-u)^2/t) *
      Center.Native.A₁.map (Int.cast : ℤ → ℂ) =
      (!![-1/t,0;(1-u)/t,1]) * periodMatrix t u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [periodMatrix, Center.Native.A₁, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring

theorem second_covariance (t u v : ℂ) (ht : t ≠ 0) :
    periodMatrix (-1/t) (1+u/t) (v-3-6*u^2/t) *
      Center.Native.A₂.map (Int.cast : ℤ → ℂ) =
      (!![1/t,0;-u/t,1]) * periodMatrix t u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [periodMatrix, Center.Native.A₂, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    field_simp <;> ring
end Center.Native.Complex

namespace Center.Native.Complex
open ComplexGeometry

def nativeNilpotent : Matrix (Fin 4) (Fin 4) ℤ := Center.Native.M₀-1
def nativeLastPlane : Submodule ℤ (Fin 4 → ℤ) :=
  Submodule.span ℤ {Pi.single 2 1,Pi.single 3 1}

/-- The last coordinate plane consists of the vectors with zero first two coordinates. -/
theorem nativeLastPlane_mem (x : Fin 4 → ℤ) :
    x ∈ nativeLastPlane ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl <;> simp
    | zero => simp
    | add y z hy hz hy' hz' => simpa [hy'.1, hy'.2, hz'.1, hz'.2]
    | smul c y hy hy' => simp [hy'.1, hy'.2]
  · rintro ⟨h0,h1⟩
    have he : x = x 2 • Pi.single 2 (1:ℤ) + x 3 • Pi.single 3 (1:ℤ) := by
      ext i
      fin_cases i <;> simp [h0,h1,Pi.single_apply]
    rw [he]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem nativeNilpotent_exact :
    (Matrix.toLin' nativeNilpotent).range = nativeLastPlane ∧
    (Matrix.toLin' nativeNilpotent).ker = nativeLastPlane ∧
    Function.Surjective (fun x : Fin 4 → ℤ => (nativeNilpotent.mulVec x 2,nativeNilpotent.mulVec x 3)) ∧
    ∀ x : Fin 4 → ℤ, nativeNilpotent.mulVec x = ![0,0,x 1,-x 0] := by
  have hN := Center.Native.M₀_sub_one_mulVec
  change ∀ x, nativeNilpotent.mulVec x = _ at hN
  refine ⟨?_, ?_, ?_, hN⟩
  · ext x
    rw [nativeLastPlane_mem, LinearMap.mem_range]
    change (∃ y, nativeNilpotent.mulVec y = x) ↔ _
    constructor
    · rintro ⟨y,rfl⟩
      simp [hN]
    · rintro ⟨h0,h1⟩
      refine ⟨![-x 3,x 2,0,0], ?_⟩
      rw [hN]
      ext i
      fin_cases i <;> simp [h0,h1]
  · ext x
    rw [nativeLastPlane_mem, LinearMap.mem_ker]
    change nativeNilpotent.mulVec x = 0 ↔ _
    rw [hN]
    simp [funext_iff, Fin.forall_fin_succ, and_comm]
  · rintro ⟨a,b⟩
    refine ⟨![-b,a,0,0], ?_⟩
    simp [hN]

theorem nativeLastPlane_primitive :
    ∀ (k : ℤ) (x : Fin 4 → ℤ), k ≠ 0 → k • x ∈ nativeLastPlane → x ∈ nativeLastPlane := by
  intro k x hk hx
  rw [nativeLastPlane_mem] at hx ⊢
  simpa [smul_eq_mul, hk] using hx

theorem native_affine_shifts :
    Center.Native.paperData.shift₁ = ![1/3,2/3,-4/3,0] ∧
    Center.Native.paperData.shift₂ = ![-1/4,-3/4,3/4,0] ∧
    Center.Native.paperData.cuspShift = ![-1/12,1/12,-1/12,4/12] ∧
    Center.Native.paperData.cuspShift = -(Center.Native.realMat Center.Native.M₀).mulVec
      ((Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂ + Center.Native.paperData.shift₁) := by
  have hs₁ : Center.Native.paperData.shift₁ = ![1/3,2/3,-4/3,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₁, paperData, v₁, ε, realVec]
  have hs₂ : Center.Native.paperData.shift₂ = ![-1/4,-3/4,3/4,0] := by
    ext i
    fin_cases i <;> norm_num [LatticeData.shift₂, paperData, v₂, ε', realVec]
  have hc : Center.Native.paperData.cuspShift = -(Center.Native.realMat Center.Native.M₀).mulVec
      ((Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂ + Center.Native.paperData.shift₁) := by
    rw [LatticeData.cuspShift, LatticeData.productShift, paperData_linRepReal_a₀, paperData_A₁]
    rfl
  refine ⟨hs₁,hs₂,?_,hc⟩
  rw [hc,hs₁,hs₂]
  ext i
  fin_cases i <;> norm_num [realMat, M₀, A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_two, Matrix.cons_val_three]

def nativePeriodMap (t u v : ℂ) : (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  (periodMatrix t u v).mulVecLin.toContinuousLinearMap

theorem nativePeriodMap_apply (t u v : ℂ) (x : Fin 4 → ℂ) :
    nativePeriodMap t u v x = (periodMatrix t u v).mulVec x := rfl

def nativeGraphPlane (t u v : ℂ) : Submodule ℂ (Fin 4 → ℂ) := (nativePeriodMap t u v).toLinearMap.ker

/-- Membership in the kernel is given by its last two coordinates. -/
theorem nativeGraphPlane_mem (t u v : ℂ) (x : Fin 4 → ℂ) :
    x ∈ nativeGraphPlane t u v ↔
      x 2 = -6*u*x 0-t*x 1 ∧ x 3 = -v*x 0-u*x 1 := by
  change (periodMatrix t u v).mulVec x = 0 ↔ _
  simp [periodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    funext_iff, Fin.forall_fin_succ]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · linear_combination h1
    · linear_combination h2
  · rintro ⟨h1,h2⟩
    constructor
    · linear_combination h1
    · linear_combination h2

def nativeGraphFrame (t u v : ℂ) : (Fin 2 → ℂ) ≃ₗ[ℂ] nativeGraphPlane t u v where
  toFun x := ⟨![x 0,x 1,-6*u*x 0-t*x 1,-v*x 0-u*x 1],
    (nativeGraphPlane_mem t u v _).mpr (by simp)⟩
  invFun x := ![x.val 0,x.val 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv x := by
    apply Subtype.ext
    have hx := (nativeGraphPlane_mem t u v x.val).mp x.property
    funext i
    fin_cases i <;> simp [hx.1,hx.2]
  map_add' x y := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

theorem nativeGraphFrame_apply (t u v : ℂ) (x : Fin 2 → ℂ) :
    (nativeGraphFrame t u v x).val = ![x 0,x 1,-6*u*x 0-t*x 1,-v*x 0-u*x 1] := rfl

/-- Symplectic coordinates in the ordered four-dimensional basis. -/
def nativeSymplecticCoordinates (𝕜 : Type) [Field 𝕜] [CharZero 𝕜] :
    ((Fin 2 → 𝕜) × (Fin 2 → 𝕜)) ≃ₗ[𝕜] (Fin 4 → 𝕜) where
  toFun v := ![v.1 1/6,v.1 0,v.2 0,v.2 1]
  invFun x := (![x 1,6*x 0],![x 2,x 3])
  left_inv v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> simp <;> field_simp
  right_inv x := by
    funext i
    fin_cases i <;> simp
  map_add' v w := by
    funext i
    fin_cases i <;> simp [add_div]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [smul_eq_mul, mul_div_assoc]

/-- The native alternating form as a complex bilinear form. -/
def nativeFormLinear : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := nativeForm x
      map_add' := fun y z => by simp [nativeForm]; ring
      map_smul' := fun c y => by simp [nativeForm, smul_eq_mul]; ring }
  map_add' x y := by
    ext z
    simp [nativeForm]
    ring
  map_smul' c x := by
    ext y
    simp [nativeForm, smul_eq_mul]
    ring

def nativeSymplecticBasis : SymplecticBasisData realForm 2 where
  realBasis := nativeSymplecticCoordinates ℝ
  complexBasis := nativeSymplecticCoordinates ℂ
  real_compatible v := by
    rw [(normalizedRealForm_coordinates 2 v 0).1]
    funext i
    rw [(realForm_coordinates (nativeSymplecticCoordinates ℝ v) 0 i).1]
    fin_cases i <;> simp [nativeSymplecticCoordinates]
  form := nativeFormLinear
  form_coordinates x y := by
    change nativeForm (nativeSymplecticCoordinates ℂ x) (nativeSymplecticCoordinates ℂ y) = _
    simp [nativeForm, nativeSymplecticCoordinates, standardSymplectic, Fin.sum_univ_succ]
    ring

theorem nativeSymplecticBasis_coordinates (v : GraphComplex 2) (x y : Fin 4 → ℂ) :
    nativeSymplecticBasis.complexBasis v = ![v.1 1/6,v.1 0,v.2 0,v.2 1] ∧
    nativeSymplecticBasis.form x y = nativeForm x y := ⟨rfl,rfl⟩

def nativeSymmetricPeriod (t u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t,u;u,v/6]

theorem nativeSymplectic_graph (t u v : ℂ) :
    symplecticBasisGraph nativeSymplecticBasis (nativeSymmetricPeriod t u v) = nativeGraphPlane t u v ∧
    Module.finrank ℂ (nativeGraphPlane t u v) = 2 ∧
    ∀ x ∈ nativeGraphPlane t u v, ∀ y ∈ nativeGraphPlane t u v, nativeForm x y = 0 := by
  have hg : symplecticBasisGraph nativeSymplecticBasis (nativeSymmetricPeriod t u v) =
      nativeGraphPlane t u v := by
    ext x
    change x ∈ (originalGraphPlane (nativeSymmetricPeriod t u v)).map
      nativeSymplecticBasis.complexBasis.toLinearMap ↔ _
    rw [Submodule.mem_map, nativeGraphPlane_mem]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [originalGraphPlane_mem] at hy
      have h0 := congrFun hy 0
      have h1 := congrFun hy 1
      simp [nativeSymmetricPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1
      change y.2 0 = -6*u*(y.1 1/6)-t*y.1 0 ∧ y.2 1 = -v*(y.1 1/6)-u*y.1 0
      constructor
      · linear_combination h0
      · linear_combination h1
    · rintro ⟨h0,h1⟩
      refine ⟨(![x 1,6*x 0],![x 2,x 3]), ?_, ?_⟩
      · rw [originalGraphPlane_mem]
        funext i
        fin_cases i <;> simp [nativeSymmetricPeriod, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        · linear_combination h0
        · linear_combination h1
      · change nativeSymplecticCoordinates ℂ _ = x
        funext i
        fin_cases i <;> simp [nativeSymplecticCoordinates]
  refine ⟨hg, ?_⟩
  have hs : (nativeSymmetricPeriod t u v).transpose = nativeSymmetricPeriod t u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hl := (symplecticBasisGraph_lagrangian_iff nativeSymplecticBasis _).mpr hs
  rw [hg] at hl
  exact hl

def nativeOrderedRealPeriodMatrix (t u v : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![6*u.re,t.re,1,0;6*u.im,t.im,0,0;v.re,u.re,0,1;v.im,u.im,0,0]

theorem native_real_determinant (t u v : ℂ) :
    (nativeOrderedRealPeriodMatrix t u v).det = t.im*v.im-6*u.im^2 ∧
    (nativeOrderedRealPeriodMatrix t u v).det = -((graphMatrix t u v).map Complex.im).det := by
  have hd : (nativeOrderedRealPeriodMatrix t u v).det = t.im*v.im-6*u.im^2 := by
    simp [nativeOrderedRealPeriodMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Matrix.submatrix, Fin.succAbove, pow_two]
    ring
  refine ⟨hd, ?_⟩
  rw [hd, graph_determinant]
  ring

/-- Completing the square gives one positive and one negative real direction. -/
theorem native_real_hermitian_inertia (t u v : ℂ) (ht : t.im < 0)
    (hd : 0 < discriminant t u v) :
    HasInertia (fun x : Fin 2 → ℝ => dotProduct x
      (((-2:ℝ) • (nativeSymmetricPeriod t u v).map Complex.im).mulVec x)) 1 1 := by
  let a := Real.sqrt (-2*t.im)
  let b := Real.sqrt (discriminant t u v/3)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a^2 = -2*t.im := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = discriminant t u v/3 := Real.sq_sqrt (by positivity)
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    { toFun := fun x => ((fun _ => a*(x 0+u.im/t.im*x 1)),fun _ => b*x 1)
      invFun := fun y => ![y.1 0/a-u.im/t.im*(y.2 0/b),y.2 0/b]
      left_inv := fun x => by
        funext i
        fin_cases i <;> simp <;> field_simp [ha0.ne',hb0.ne'] <;> ring
      right_inv := fun y => by
        apply Prod.ext <;> funext i <;> fin_cases i <;> simp <;>
          field_simp [ha0.ne',hb0.ne'] <;> ring
      map_add' := fun x y => by
        apply Prod.ext <;> funext i <;> simp <;> ring
      map_smul' := fun c x => by
        apply Prod.ext <;> funext i <;> simp [smul_eq_mul] <;> ring }
  refine ⟨e,fun x => ?_⟩
  change dotProduct x (((-2:ℝ) • (nativeSymmetricPeriod t u v).map Complex.im).mulVec x) =
    (∑ _ : Fin 1, (a*(x 0+u.im/t.im*x 1))^2) - ∑ _ : Fin 1, (b*x 1)^2
  simp only [Fin.sum_univ_one, mul_pow, ha2, hb2]
  simp [nativeSymmetricPeriod, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, discriminant]
  field_simp [ht.ne]
  ring

theorem native_hermitian_signature (t u v : ℂ) (ht : t.im < 0) (hd : 0 < discriminant t u v) :
    HasHermitianInertia (fun x y : nativeGraphPlane t u v =>
      Complex.I*nativeForm x.val (fun i => conj (y.val i))) 1 1 ∧
    IsCompl (nativeGraphPlane t u v) (conjugate realForm (nativeGraphPlane t u v)) := by
  have hs : (nativeSymmetricPeriod t u v).transpose = nativeSymmetricPeriod t u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hg := (nativeSymplectic_graph t u v).1
  have hi := symplecticBasisHermitian_inertia nativeSymplecticBasis (nativeSymmetricPeriod t u v)
    hs 1 1 (native_real_hermitian_inertia t u v ht hd)
  have he : symplecticBasisHermitian nativeSymplecticBasis (nativeSymmetricPeriod t u v) =
      (fun x y : symplecticBasisGraph nativeSymplecticBasis (nativeSymmetricPeriod t u v) =>
        Complex.I*nativeForm x.val (fun i => conj (y.val i))) := by
    funext x y
    change Complex.I*nativeForm x.val _ = _
    congr 2
    funext i
    apply Complex.ext <;> simp [realForm, piOfRealCLM, piReCLM, piImCLM]
  rw [he,hg] at hi
  refine ⟨hi, ?_⟩
  have hdet : ((nativeSymmetricPeriod t u v).map Complex.im).det =
      t.im * discriminant t u v / 6 := by
    simp [nativeSymmetricPeriod, Matrix.det_fin_two, discriminant]
    field_simp [ht.ne]
  have hunit : IsUnit ((nativeSymmetricPeriod t u v).map Complex.im).det := by
    rw [isUnit_iff_ne_zero,hdet]
    exact div_ne_zero (mul_ne_zero ht.ne hd.ne') (by norm_num)
  have hc := (symplecticBasisGraph_transverse_iff nativeSymplecticBasis _).mpr hunit
  rwa [hg] at hc

theorem native_transform_product (t u v : ℂ) (ht : t ≠ 0) :
    let p := secondTransform t u v
    firstTransform p.1 p.2.1 p.2.2 = (t+1,u,v-1) := by
  dsimp [firstTransform,secondTransform]
  apply Prod.ext
  · field_simp
    ring
  · apply Prod.ext <;> field_simp <;> ring

theorem native_transform_orders (t u v : ℂ) (ht : t.im ≠ 0) :
    (fun p : ℂ × ℂ × ℂ => firstTransform p.1 p.2.1 p.2.2)^[3] (t,u,v) = (t,u,v) ∧
    (fun p : ℂ × ℂ × ℂ => secondTransform p.1 p.2.1 p.2.2)^[4] (t,u,v) = (t,u,v) := by
  have h0 : t ≠ 0 := fun h => ht (by simp [h])
  have h1 : t-1 ≠ 0 := fun h => ht (by rw [sub_eq_zero.mp h]; simp)
  constructor
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, firstTransform]
    apply Prod.ext
    · field_simp
      ring
    · apply Prod.ext <;> field_simp <;> ring
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, secondTransform]
    apply Prod.ext
    · field_simp
    · apply Prod.ext <;> field_simp <;> ring
end Center.Native.Complex
end
