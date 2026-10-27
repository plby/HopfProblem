/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodPlane

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

structure NativeCuspData (c : ℂ) where
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  h : ℂ → ℂ
  m : ℂ → ℂ
  b : ℂ → ℂ
  h_holomorphic : AnalyticOnNhd ℂ h (Metric.ball 0 radius)
  m_holomorphic : AnalyticOnNhd ℂ m (Metric.ball 0 radius)
  b_holomorphic : AnalyticOnNhd ℂ b (Metric.ball 0 radius)
  normalized : b 0=c
  expansion : ∀ z, ‖cuspExponential z‖ < radius →
    scalarLift z = -cuspParameter z+h (cuspExponential z) ∧
    firstAffineFunction z=m (cuspExponential z) ∧
    shiftedSecond c z=cuspParameter z-h (cuspExponential z)+b (cuspExponential z)

private theorem nativeCuspExponential_norm (z : UpperHalfPlane) :
    ‖cuspExponential z‖=Real.exp (-2*Real.pi*(cuspParameter z).im) := by
  rw [cuspExponential,Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,Complex.I_re,Complex.I_im]
  ring

private theorem nativeCuspData_exists (c : ℂ) : Nonempty (NativeCuspData c) := by
  obtain ⟨εh,Yh,hεh,h,u,hh,_,_,hhe⟩ := scalarLift_cusp
  obtain ⟨εm,Ym,hεm,m,hm,hme⟩ := firstAffineFunction_spec.2.1
  obtain ⟨εb,Yb,hεb,b,hb,hb0,hbe⟩ := secondAffineFunction_spec.2
  let Y := max Yh (max Ym Yb)
  let r := min (1/2) (min εh (min εm (min εb (Real.exp (-2*Real.pi*Y)))))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrh : r ≤ εh := (min_le_right _ _).trans (min_le_left _ _)
  have hrm : r ≤ εm := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrb : r ≤ εb := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hrY : r ≤ Real.exp (-2*Real.pi*Y) := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨{
    radius := r
    positive := hr
    less_one := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    h := h
    m := m
    b := fun q => b q+c
    h_holomorphic := hh.mono (Metric.ball_subset_ball hrh)
    m_holomorphic := hm.mono (Metric.ball_subset_ball hrm)
    b_holomorphic := (hb.mono (Metric.ball_subset_ball hrb)).add analyticOnNhd_const
    normalized := by simp [hb0]
    expansion := ?_ }⟩
  intro z hz
  have hzY : Y < (cuspParameter z).im := by
    have he := hz.trans_le hrY
    rw [nativeCuspExponential_norm,Real.exp_lt_exp] at he
    nlinarith [Real.pi_pos]
  have hzh := hhe z ((le_max_left _ _).trans_lt hzY)
  have hzm := hme z ((le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hzY)
  have hzb := hbe z ((le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hzY)
  refine ⟨hzh.2.1,hzm.2,?_⟩
  dsimp [shiftedSecond]
  linear_combination hzb.2-hzh.2.1

def nativeCuspData (c : ℂ) : NativeCuspData c := Classical.choice (nativeCuspData_exists c)

def nativeCuspCorrection (c : ℂ) (q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![6*(nativeCuspData c).m q,(nativeCuspData c).h q;
    (nativeCuspData c).b q-(nativeCuspData c).h q,(nativeCuspData c).m q]
def nativeLogPeriodMatrix (c s : ℂ) : Matrix (Fin 2) (Fin 4) ℂ :=
  let Z := -s • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*s))
  !![Z 0 0,Z 0 1,1,0;Z 1 0,Z 1 1,0,1]

theorem nativeLogPeriod_original_columns (c : ℂ) (z : UpperHalfPlane)
    (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    nativeLogPeriodMatrix c (cuspParameter z) =
      periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
  obtain ⟨ht,hm,hb⟩ := (nativeCuspData c).expansion z hz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeLogPeriodMatrix,nativeCuspCorrection,Center.Native.B₀,periodMatrix,
      ht,hm,hb,cuspExponential]; ring

private theorem nativeLogExponential_periodic (s : ℂ) :
    Complex.exp (2*Real.pi*Complex.I*(s+1))=Complex.exp (2*Real.pi*Complex.I*s) := by
  have he : 2*(Real.pi:ℂ)*Complex.I*(s+1)=2*Real.pi*Complex.I*s+2*Real.pi*Complex.I := by ring
  rw [he,Complex.exp_add]
  simp

theorem nativeLogPeriod_shift (c s : ℂ) :
    nativeLogPeriodMatrix c (s+1)*Center.Native.M₀.map (Int.cast : ℤ → ℂ) = nativeLogPeriodMatrix c s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeLogPeriodMatrix,nativeLogExponential_periodic,Center.Native.M₀,Center.Native.B₀,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem nativeLogPeriod_exponential (c s : ℂ) :
    let C := nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*s))
    nativeLogPeriodMatrix c s * NormedSpace.exp (s • nativeNilpotent.map (Int.cast : ℤ → ℂ)) =
      !![C 0 0,C 0 1,1,0;C 1 0,C 1 1,0,1] ∧
    NormedSpace.exp (s • nativeNilpotent.map (Int.cast : ℤ → ℂ)) = 1+s • nativeNilpotent.map (Int.cast : ℤ → ℂ) := by
  have hs : (s • nativeNilpotent.map (Int.cast : ℤ → ℂ))^2=0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq,nativeNilpotent,Center.Native.M₀,Matrix.mul_apply,Fin.sum_univ_succ,
        Matrix.one_apply,Matrix.sub_apply]
  have he : NormedSpace.exp (s • nativeNilpotent.map (Int.cast : ℤ → ℂ)) =
      1+s • nativeNilpotent.map (Int.cast : ℤ → ℂ) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => ?_)]
    · simp [Finset.sum_range_succ]
    · have hn' : 2 ≤ n := by simp only [Finset.mem_range] at hn; omega
      rw [pow_eq_zero_of_le hn' hs,smul_zero]
  refine ⟨?_,he⟩
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeLogPeriodMatrix,nativeNilpotent,Center.Native.M₀,Center.Native.B₀,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,Matrix.sub_apply]

end Center.Native.Complex
end
