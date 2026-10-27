/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspGauge
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
def nativeCuspPolynomial (s : ℂ) : Fin 4 → ℂ :=
  ![-2*s/24, 2*s/24, (s^2-3*s)/24, (s^2+7*s)/24]
theorem nativeCuspPolynomial_shift (s : ℂ) :
    nativeCuspPolynomial (s+1) =
      (Center.Native.M₀.map (Int.cast : ℤ → ℂ)).mulVec (nativeCuspPolynomial s) +
      ![-1/12,1/12,-1/12,4/12] := by
  ext i
  fin_cases i <;> simp [nativeCuspPolynomial,Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
theorem nativeCuspShift_coordinates : Center.Native.paperData.cuspShift =
    ![-1/12,1/12,-1/12,4/12] := by
  exact native_affine_shifts.2.2.1
theorem nativeCuspShift_nilpotent :
    (Center.Native.realMat (Center.Native.M₀-1)).mulVec Center.Native.paperData.cuspShift =
      ![0,0,1/12,1/12] := by
  have he : Center.Native.realMat (Center.Native.M₀-1)=Center.Native.realMat Center.Native.M₀-1 := by
    ext i j
    simp [Center.Native.realMat,Matrix.sub_apply,Matrix.one_apply]
  rw [he,Matrix.sub_mulVec,Matrix.one_mulVec,nativeCuspShift_coordinates]
  ext i
  fin_cases i <;> norm_num [Center.Native.realMat,Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
def cuspCorrection (h m b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![6*m,h;b-h,m]
theorem native_logarithmic_frame (s h m b : ℂ) :
    graphMatrix (-s+h) m (s-h+b) =
      -s • Center.Native.B₀.map (Int.cast : ℤ → ℂ) + cuspCorrection h m b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graphMatrix,cuspCorrection,Center.Native.B₀]; ring
theorem native_affine_quotient_shift (s h m b : ℂ) :
    (periodMatrix (-(s+1)+h) m (s+1-h+b)).mulVec ![-1/12,1/12,-1/12,4/12] =
      ![(-s-2-6*m+h)/12,(3-s-b+h+m)/12] := by
  ext i
  fin_cases i <;> simp [periodMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
end Center.Native.Complex


namespace Center.Native.Complex
open ComplexGeometry
def nativeCuspFirstBlock : Fin 2 → ℂ := ![-1/12,1/12]
def nativeCuspLastBlock : Fin 2 → ℂ := ![-1/12,4/12]
def nativeCuspNilpotentBlock : Fin 2 → ℂ := ![1/12,1/12]
theorem nativeCuspPolynomial_eq (s : ℂ) : nativeCuspPolynomial s=nativeAffinePolynomial s := by
  rw [nativeAffinePolynomial,affineCuspPolynomial,nativeCuspShift_coordinates]
  ext i
  fin_cases i <;> simp [nativeCuspPolynomial,nativeNilpotentOperator_apply,nativeNilpotent,
    Center.Native.M₀,realForm,piOfRealCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    Matrix.one_apply,Matrix.sub_apply] <;> ring
theorem nativeCusp_product_shifts :
    (Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂= ![-1/4,-3/4,6/4,-1/4] ∧
    (Center.Native.realMat Center.Native.A₁).mulVec Center.Native.paperData.shift₂+Center.Native.paperData.shift₁=
      ![1/12,-1/12,2/12,-3/12] := by
  rw [native_affine_shifts.1,native_affine_shifts.2.1]
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [Center.Native.realMat,Center.Native.A₁,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
theorem nativePeripheralLift_literal (z : UpperHalfPlane) (x : Center.Native.E 4) :
    Center.Native.paperData.liftHomeo₀ (z,x)=
      (Center.Native.a₀ • z,(Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift) ∧
    Center.Native.paperData.liftHomeo₀=(Center.Native.paperData.liftHomeo₁*Center.Native.paperData.liftHomeo₂)⁻¹ := by
  exact ⟨Center.Native.liftHomeo₀_apply (z,x),rfl⟩
theorem nativeAffineGauge_vector_formula (c s : ℂ) :
    let q := Complex.exp (2*Real.pi*Complex.I*s)
    nativeAffineGauge c s =
      s • ((nativeCuspCorrection c q).mulVec nativeCuspFirstBlock+nativeCuspLastBlock) -
        (s*(s+1)/2) • nativeCuspNilpotentBlock := by
  dsimp only
  rw [nativeAffineGauge,← nativeCuspPolynomial_eq,nativeLogPeriodMap_apply]
  ext i
  fin_cases i <;> simp [nativeCuspPolynomial,nativeLogPeriodMatrix,nativeCuspFirstBlock,
    nativeCuspLastBlock,nativeCuspNilpotentBlock,nativeCuspCorrection,Center.Native.B₀,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring
theorem nativeAffineGauge_shift_formula (c s : ℂ) :
    let q := Complex.exp (2*Real.pi*Complex.I*s)
    let D := nativeCuspData c
    nativeAffineGauge c (s+1)-nativeAffineGauge c s =
      nativeLogPeriodMap c (s+1) (realForm.embed Center.Native.paperData.cuspShift) ∧
    nativeAffineGauge c (s+1)-nativeAffineGauge c s =
      ![(-s-2-6*D.m q+D.h q)/12,(3-s-D.b q+D.h q+D.m q)/12] := by
  dsimp only
  have hG (t : ℂ) : nativeAffineGauge c t=(nativeLogPeriodMatrix c t).mulVec (nativeCuspPolynomial t) := by
    rw [nativeAffineGauge,← nativeCuspPolynomial_eq,nativeLogPeriodMap_apply]
  have hd : realForm.embed Center.Native.paperData.cuspShift= ![-1/12,1/12,-1/12,4/12] := by
    rw [nativeCuspShift_coordinates]
    ext i
    fin_cases i <;> norm_num [realForm,piOfRealCLM]
  have hshift : nativeAffineGauge c (s+1)-nativeAffineGauge c s=
      nativeLogPeriodMap c (s+1) (realForm.embed Center.Native.paperData.cuspShift) := by
    rw [hG (s+1),hG s,nativeCuspPolynomial_shift,Matrix.mulVec_add,
      Matrix.mulVec_mulVec,nativeLogPeriod_shift,nativeLogPeriodMap_apply,hd]
    abel
  refine ⟨hshift,?_⟩
  have hq : Complex.exp (2*Real.pi*Complex.I*(s+1))=Complex.exp (2*Real.pi*Complex.I*s) := by
    rw [show 2*(Real.pi:ℂ)*Complex.I*(s+1)=2*Real.pi*Complex.I*s+2*Real.pi*Complex.I by ring,Complex.exp_add]
    simp
  rw [hshift,nativeLogPeriodMap_apply,hd]
  ext i
  fin_cases i <;> simp [nativeLogPeriodMatrix,nativeCuspCorrection,hq,Center.Native.B₀,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
end Center.Native.Complex
end
