/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspFrame
import Lib.Geometry.Complex.Cusp.AffineGauge

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def nativeNilpotentOperator : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  (nativeNilpotent.map (Int.cast : ℤ → ℂ)).mulVecLin.toContinuousLinearMap
theorem nativeNilpotentOperator_apply (x : Fin 4 → ℂ) :
    nativeNilpotentOperator x=(nativeNilpotent.map (Int.cast : ℤ → ℂ)).mulVec x := rfl
def nativeAffinePolynomial (s : ℂ) : Fin 4 → ℂ :=
  affineCuspPolynomial nativeNilpotentOperator (realForm.embed Center.Native.paperData.cuspShift) s
def nativeLogPeriodMap (c s : ℂ) : (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  (nativeLogPeriodMatrix c s).mulVecLin.toContinuousLinearMap
theorem nativeLogPeriodMap_apply (c s : ℂ) (x : Fin 4 → ℂ) :
    nativeLogPeriodMap c s x = (nativeLogPeriodMatrix c s).mulVec x := rfl
def nativeAffineGauge (c s : ℂ) : Fin 2 → ℂ := nativeLogPeriodMap c s (nativeAffinePolynomial s)

private theorem nativeLogExponential_mem (c s : ℂ)
    (hs : s ∈ logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))) :
    Complex.exp (2*Real.pi*Complex.I*s) ∈ Metric.ball 0 (nativeCuspData c).radius := by
  rw [Metric.mem_ball,dist_zero_right]
  have hn : ‖Complex.exp (2*Real.pi*Complex.I*s)‖=Real.exp (-2*Real.pi*s.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
    ring
  rw [hn,← Real.exp_log (nativeCuspData c).positive,Real.exp_lt_exp]
  change -Real.log (nativeCuspData c).radius/(2*Real.pi)<s.im at hs
  have h := (div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mp hs
  nlinarith

private theorem nativeLogPeriodMap_differentiable (c : ℂ) :
    DifferentiableOn ℂ (nativeLogPeriodMap c)
      (logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))) := by
  let U := logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))
  let q := fun s : ℂ => Complex.exp (2*Real.pi*Complex.I*s)
  have hq : Differentiable ℂ q := by dsimp [q]; fun_prop
  have hmaps : MapsTo q U (Metric.ball 0 (nativeCuspData c).radius) := nativeLogExponential_mem c
  have hh : DifferentiableOn ℂ (fun s => (nativeCuspData c).h (q s)) U :=
    (nativeCuspData c).h_holomorphic.differentiableOn.comp hq.differentiableOn hmaps
  have hm : DifferentiableOn ℂ (fun s => (nativeCuspData c).m (q s)) U :=
    (nativeCuspData c).m_holomorphic.differentiableOn.comp hq.differentiableOn hmaps
  have hb : DifferentiableOn ℂ (fun s => (nativeCuspData c).b (q s)) U :=
    (nativeCuspData c).b_holomorphic.differentiableOn.comp hq.differentiableOn hmaps
  let T : (Fin 2 → Fin 4 → ℂ) →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap
  have hmat : DifferentiableOn ℂ (fun s i j => nativeLogPeriodMatrix c s i j) U := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [nativeLogPeriodMatrix,nativeCuspCorrection,Center.Native.B₀]
    · exact (differentiableOn_const 6).mul hm
    · exact differentiableOn_id.neg.add hh
    · exact differentiableOn_id.add (hb.sub hh)
    · exact hm
  exact T.differentiable.comp_differentiableOn hmat

theorem nativeAffineGauge_holomorphic (c : ℂ) :
    DifferentiableOn ℂ (nativeAffineGauge c)
      (logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))) :=
  affineCuspGauge_holomorphic nativeNilpotentOperator (realForm.embed Center.Native.paperData.cuspShift)
    _ (nativeLogPeriodMap c) (nativeLogPeriodMap_differentiable c)

private theorem nativeNilpotentOperator_coordinates (x : Fin 4 → ℂ) :
    nativeNilpotentOperator x=![0,0,x 1,-x 0] := by
  funext i
  fin_cases i <;> simp [nativeNilpotentOperator_apply,nativeNilpotent,Center.Native.M₀,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply,Matrix.sub_apply]

private theorem nativeNilpotentOperator_square : nativeNilpotentOperator.comp nativeNilpotentOperator=0 := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply,nativeNilpotentOperator_coordinates]
  fin_cases i <;> simp

private theorem nativeLogPeriodMap_shift (c s : ℂ) (x : Fin 4 → ℂ) :
    nativeLogPeriodMap c (s+1) (x+nativeNilpotentOperator x)=nativeLogPeriodMap c s x := by
  have hx : x+nativeNilpotentOperator x=(Center.Native.M₀.map (Int.cast : ℤ → ℂ)).mulVec x := by
    funext i
    fin_cases i <;> simp [nativeNilpotentOperator_coordinates,Center.Native.M₀,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring
  rw [hx,nativeLogPeriodMap_apply,nativeLogPeriodMap_apply,Matrix.mulVec_mulVec,nativeLogPeriod_shift]

private theorem nativeCusp_real_embedding (x : Center.Native.E 4) :
    realForm.embed ((Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift)=
      realForm.embed x+nativeNilpotentOperator (realForm.embed x)+realForm.embed Center.Native.paperData.cuspShift := by
  funext i
  fin_cases i <;> simp [nativeNilpotentOperator_coordinates,realForm,piOfRealCLM,
    Center.Native.realMat,Center.Native.M₀,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
    Matrix.vecHead,Matrix.vecTail] <;> ring

theorem nativeAffineGauge_peripheral (c : ℂ) (z : UpperHalfPlane) (x : Center.Native.E 4)
    (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    let p := Center.Native.paperData.liftHomeo₀ (z,x)
    nativeLogPeriodMap c (cuspParameter p.1) (realForm.embed p.2)-nativeAffineGauge c (cuspParameter p.1) =
      nativeLogPeriodMap c (cuspParameter z) (realForm.embed x)-nativeAffineGauge c (cuspParameter z) := by
  rw [show Center.Native.paperData.liftHomeo₀ (z,x)=
    (Center.Native.a₀•z,(Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift)
      from Center.Native.liftHomeo₀_apply (z,x)]
  dsimp only
  rw [cuspParameter_shift,nativeCusp_real_embedding]
  exact affineCuspGauge_shift nativeNilpotentOperator nativeNilpotentOperator_square
    (realForm.embed Center.Native.paperData.cuspShift) (nativeLogPeriodMap c)
    (nativeLogPeriodMap_shift c) (cuspParameter z) (realForm.embed x)

theorem nativeCusp_no_constant_real_conjugacy (x : Center.Native.E 4) (l : Fin 4 → ℤ) :
    (Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift-x ≠ Center.Native.realVec l := by
  intro h
  have h0 := congrFun h 0
  rw [native_affine_shifts.2.2.1] at h0
  simp [Center.Native.realMat,Center.Native.M₀,Center.Native.realVec,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail] at h0
  have hlo : (-1:ℝ)<(l 0:ℝ) := by linarith
  have hhi : (l 0:ℝ)<0 := by linarith
  have hlo' : (-1:ℤ)<l 0 := by exact_mod_cast hlo
  have hhi' : l 0<0 := by exact_mod_cast hhi
  omega

/-- The exponential of a point in the native logarithmic strip lies in the cusp disc. -/
theorem nativeCusp_logarithmic_disc (c s : ℂ)
    (hs : s ∈ logStripOpen (-Real.log (nativeCuspData c).radius/(2*Real.pi))) :
    Complex.exp (2*Real.pi*Complex.I*s) ∈ Metric.ball 0 (nativeCuspData c).radius :=
  nativeLogExponential_mem c s hs

/-- The native infinitesimal monodromy has square zero. -/
theorem nativeNilpotentOperator_comp_self : nativeNilpotentOperator.comp nativeNilpotentOperator=0 :=
  nativeNilpotentOperator_square

/-- The logarithmic period map intertwines the native linear monodromy. -/
theorem nativeLogPeriodMap_monodromy (c s : ℂ) (x : Fin 4 → ℂ) :
    nativeLogPeriodMap c (s+1) (x+nativeNilpotentOperator x)=nativeLogPeriodMap c s x :=
  nativeLogPeriodMap_shift c s x

end Center.Native.Complex
end
