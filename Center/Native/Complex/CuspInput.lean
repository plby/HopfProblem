/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.NormalForm
import Center.Native.Complex.CuspGauge
import Lib.Geometry.Complex.Cusp.ExponentialQuotient
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

private theorem nativeCuspCorrection_analytic (c : ℂ) :
    ∀ i j, AnalyticOnNhd ℂ (fun q => nativeCuspCorrection c q i j)
      (Metric.ball 0 (nativeCuspData c).radius) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [nativeCuspCorrection,Matrix.of_apply]
  · exact analyticOnNhd_const.mul (nativeCuspData c).m_holomorphic
  · exact (nativeCuspData c).h_holomorphic
  · exact (nativeCuspData c).b_holomorphic.sub (nativeCuspData c).h_holomorphic
  · exact (nativeCuspData c).m_holomorphic

def nativeCuspPeriodData (c : ℂ) (hc : AdmissibleConstant c) : CuspPeriodData 2 where
  radius := (nativeCuspData c).radius
  positive := (nativeCuspData c).positive
  less_one := (nativeCuspData c).less_one
  monodromy := Center.Native.B₀
  unimodular := by norm_num [Center.Native.B₀,Matrix.det_fin_two]
  correction := nativeCuspCorrection c
  holomorphic := nativeCuspCorrection_analytic c
  nondegenerate := by
    intro s hs
    have hs0 : 0 < s.im := lt_trans
      (div_pos (neg_pos.mpr (Real.log_neg (nativeCuspData c).positive
        (nativeCuspData c).less_one)) (by positivity)) hs
    let z := nativeCuspHomeomorph.symm ⟨s,hs0⟩
    have hz : cuspParameter z=s :=
      congrArg (fun w : UpperHalfPlane => (w : ℂ)) (nativeCuspHomeomorph.apply_symm_apply ⟨s,hs0⟩)
    have hq : ‖cuspExponential z‖ < (nativeCuspData c).radius := by
      simpa [cuspExponential,hz,Metric.mem_ball,dist_zero_right] using nativeCusp_logarithmic_disc c s hs
    obtain ⟨ht,hm,hv⟩ := (nativeCuspData c).expansion z hq
    have he : -s • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+
        nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*s))=
        graphMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nativeCuspCorrection,Center.Native.B₀,graphMatrix,ht,hm,hv,cuspExponential,hz]; ring
    rw [he]
    exact graph_nondegenerate _ _ _ (scalarLift_spec.2.1 z) ((admissibleConstant_iff c).mp hc z)

def nativeToricCorrection (c q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := -nativeCuspCorrection c q

private theorem nativeCusp_marked_map (c : ℂ) (hc : AdmissibleConstant c) (z : UpperHalfPlane)
    (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    (constructedQuotientFrame c hc).matrix z=nativeLogPeriodMap c (cuspParameter z) := by
  ext x i
  change (periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).mulVec x i=_
  rw [nativeLogPeriodMap_apply,nativeLogPeriod_original_columns c z hz]

private theorem nativeExchange_inverse_norm :
    ‖realMatrixOperator ((Center.Native.B₀.map (Int.cast : ℤ → ℝ))⁻¹)‖=1 := by
  have he : (Center.Native.B₀.map (Int.cast : ℤ → ℝ))⁻¹=!![0,-1;1,0] := by
    norm_num [Matrix.inv_def,Center.Native.B₀,Matrix.det_fin_two,Matrix.adjugate_fin_two]
  rw [he]
  have hv (x : Fin 2 → ℝ) : realMatrixOperator !![0,-1;1,0] x= ![-x 1,x 0] := by
    ext i
    fin_cases i <;> simp [realMatrixOperator_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  apply ContinuousLinearMap.opNorm_eq_of_bounds (by norm_num)
  · intro x
    rw [hv,one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (by
      intro i
      fin_cases i
      · change ‖-x 1‖ ≤ ‖x‖
        simpa only [norm_neg] using norm_le_pi_norm x 1
      · exact norm_le_pi_norm x 0)
  · intro N hN hn
    have h := hn (fun _ => 1)
    rw [hv] at h
    norm_num [pi_norm_const,Pi.norm_def,Finset.univ_fin2] at h
    exact h

theorem nativeCusp_four_clauses (c : ℂ) (hc : AdmissibleConstant c) :
    let D := nativeCuspPeriodData c hc
    (D.monodromy=Center.Native.B₀ ∧ D.correction=nativeCuspCorrection c) ∧
    (∀ q, nativeToricCorrection c q = -D.correction q) ∧
    (∀ z, ‖cuspExponential z‖ < D.radius →
      (constructedPeriodInput c hc).periods.plane z =
        (nativeLogPeriodMap c (cuspParameter z)).toLinearMap.ker) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ρ < D.radius ∧
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
        ‖realMatrixOperator ((2*Real.pi/Real.log ‖q‖) • (D.correction q).map Complex.im)‖ < 1/2) ∧
      ∀ ell : Fin 2 → ℤ, ∀ p : ToricOpen 2 D.radius, ‖p.val.2‖ < ρ →
        (letI := cuspToricAction D
         let p' := Multiplicative.ofAdd ell • p
         |Real.log ‖p.val.2‖|/2 * ‖(fun j => (ell j:ℝ))‖ ≤
           ‖(fun j => Real.log ‖p'.val.1 j‖-Real.log ‖p.val.1 j‖)‖)) ∧
    Bihol (cuspLogAtlas D).charts (cuspToricAtlas D).charts (cuspExponentiation D) := by
  let D := nativeCuspPeriodData c hc
  refine ⟨⟨rfl,rfl⟩,fun _ => rfl,?_,?_,cuspExponentiation_biholomorphic D⟩
  · intro z hz
    rw [← nativeCusp_marked_map c hc z hz]
    exact ((constructedQuotientFrame c hc).kernel z (by trivial)).symm
  · obtain ⟨ρ₁,h₁,h₁D,he₁⟩ := cusp_correction_small D (1/2) (by norm_num)
    obtain ⟨ρ₂,h₂,h₂D,he₂⟩ := cusp_logarithmic_lower_bound D (by norm_num)
    refine ⟨min ρ₁ ρ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁D,?_,?_⟩
    · intro q hq hqρ
      exact he₁ q hq (hqρ.trans_le (min_le_left _ _))
    · intro ell p hp
      have h := he₂ ell p (hp.trans_le (min_le_right _ _))
      simpa only [show D.monodromy=Center.Native.B₀ from rfl,nativeExchange_inverse_norm,mul_one] using h
end Center.Native.Complex

namespace Center.Native.Complex
open ComplexGeometry

def nativeRegularPeriodMap (c q : ℂ) : (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  nativePeriodMap ((nativeCuspData c).h q) ((nativeCuspData c).m q)
    ((nativeCuspData c).b q-(nativeCuspData c).h q)

theorem native_quantitative_radius (c : ℂ) : ∃ r₁ K : ℝ,
    0 < r₁ ∧ r₁ < (nativeCuspData c).radius ∧ 0 ≤ K ∧
    (∀ q : ℂ, ‖q‖ ≤ r₁ → ∀ i j, |(nativeCuspCorrection c q i j).im| ≤ K) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < min r₁ (Real.exp (-8*Real.pi*(K+1))) →
      ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ → ∀ i j,
        |2*Real.pi*(nativeCuspCorrection c q i j).im| ≤ -(1/4:ℝ)*Real.log ‖q‖ := by
  let r₁ := (nativeCuspData c).radius/2
  have hr : 0 < r₁ := half_pos (nativeCuspData c).positive
  have hrD : r₁ < (nativeCuspData c).radius := half_lt_self (nativeCuspData c).positive
  have hcont : ContinuousOn (fun q i j => (nativeCuspCorrection c q i j).im)
      (Metric.closedBall 0 r₁) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (Complex.continuous_im.comp_continuousOn (nativeCuspCorrection_analytic c i j).continuousOn).mono
      (Metric.closedBall_subset_ball hrD)
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) r₁).bddAbove_image hcont.norm
  have hbound (q : ℂ) (hq : ‖q‖ ≤ r₁) (i j : Fin 2) :
      |(nativeCuspCorrection c q i j).im| ≤ max K 0 := by
    exact le_trans (le_trans (norm_le_pi_norm (fun j => (nativeCuspCorrection c q i j).im) j)
      (norm_le_pi_norm (fun i j => (nativeCuspCorrection c q i j).im) i))
      ((hK ⟨q,by simpa [Metric.mem_closedBall,dist_zero_right] using hq,rfl⟩).trans (le_max_left _ _))
  refine ⟨r₁,max K 0,hr,hrD,le_max_right _ _,hbound,?_⟩
  intro ρ hρ hρbound q hq hqρ i j
  have hlog : Real.log ‖q‖ < -8*Real.pi*(max K 0+1) := by
    exact (Real.log_lt_iff_lt_exp hq).mpr (hqρ.trans (hρbound.trans_le (min_le_right _ _)))
  have hb := hbound q (hqρ.le.trans (hρbound.le.trans (min_le_left _ _))) i j
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  nlinarith [Real.pi_pos]

private theorem nativeNilpotent_real_exact :
    (Matrix.toLin' (Center.Native.realMat nativeNilpotent)).ker=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} ∧
    (Matrix.toLin' (Center.Native.realMat nativeNilpotent)).range=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} := by
  have hmem (x : Fin 4 → ℝ) : x ∈ Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} ↔
      x 0=0 ∧ x 1=0 := by
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem y hy => rcases hy with rfl | rfl <;> simp
      | zero => simp
      | add y z hy hz hy' hz' => simp [hy'.1,hy'.2,hz'.1,hz'.2]
      | smul a y hy hy' => simp [hy'.1,hy'.2]
    · rintro ⟨h0,h1⟩
      have he : x=x 2 • Pi.single 2 (1:ℝ)+x 3 • Pi.single 3 (1:ℝ) := by
        ext i
        fin_cases i <;> simp [h0,h1]
      rw [he]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hN (x : Fin 4 → ℝ) : (Center.Native.realMat nativeNilpotent).mulVec x=![0,0,x 1,-x 0] := by
    ext i
    fin_cases i <;> simp [Center.Native.realMat,nativeNilpotent,Center.Native.M₀,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.one_apply,Matrix.sub_apply]
  constructor
  · ext x
    rw [hmem,LinearMap.mem_ker]
    change (Center.Native.realMat nativeNilpotent).mulVec x=0 ↔ _
    rw [hN]
    simp [funext_iff,Fin.forall_fin_succ,and_comm]
  · ext x
    rw [hmem,LinearMap.mem_range]
    change (∃ y,(Center.Native.realMat nativeNilpotent).mulVec y=x) ↔ _
    constructor
    · rintro ⟨y,rfl⟩
      simp [hN]
    · rintro ⟨h0,h1⟩
      refine ⟨![-x 3,x 2,0,0],?_⟩
      rw [hN]
      ext i
      fin_cases i <;> simp [h0,h1]

private theorem nativeNilpotentOperator_exp (s : ℂ) :
    NormedSpace.exp (s • nativeNilpotentOperator)=1+s • nativeNilpotentOperator := by
  have hs : (s • nativeNilpotentOperator)^2=0 := by
    ext x i
    have hNN : nativeNilpotentOperator (nativeNilpotentOperator x)=0 :=
      congrArg (fun f : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) => f x) nativeNilpotentOperator_comp_self
    change (s • nativeNilpotentOperator (s • nativeNilpotentOperator x)) i=0
    simp only [map_smul,hNN,smul_zero,Pi.zero_apply]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => ?_)]
  · simp [Finset.sum_range_succ]
  · have hn' : 2 ≤ n := by simp only [Finset.mem_range] at hn; omega
    rw [pow_eq_zero_of_le hn' hs,smul_zero]

private theorem nativeCusp_untwisting (c s : ℂ) (x : Fin 4 → ℂ) :
    nativeLogPeriodMap c s (x+s • nativeNilpotentOperator x)=
      nativeRegularPeriodMap c (Complex.exp (2*Real.pi*Complex.I*s)) x := by
  have he := (nativeLogPeriod_exponential c s).1
  rw [(nativeLogPeriod_exponential c s).2] at he
  have hx : x+s • nativeNilpotentOperator x=
      (1+s • nativeNilpotent.map (Int.cast : ℤ → ℂ)).mulVec x := by
    rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,nativeNilpotentOperator_apply]
  rw [hx,nativeLogPeriodMap_apply,Matrix.mulVec_mulVec,he]
  rfl

private theorem nativeCusp_untwisted_kernel (c : ℂ) (hc : AdmissibleConstant c)
    (z : UpperHalfPlane) (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    ((constructedPeriodInput c hc).periods.plane z).map
      (NormedSpace.exp (-cuspParameter z • nativeNilpotentOperator)).toLinearMap =
        (nativeRegularPeriodMap c (cuspExponential z)).toLinearMap.ker := by
  let N := nativeNilpotentOperator
  let s := cuspParameter z
  have hinv (x : Fin 4 → ℂ) :
      (x+(-s) • N x)+s • N (x+(-s) • N x)=x := by
    have hNN : N (N x)=0 := congrArg (fun f : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) => f x)
      nativeNilpotentOperator_comp_self
    simp only [map_add,map_smul,hNN,smul_zero,add_zero]
    module
  have hinv' (x : Fin 4 → ℂ) :
      (x+s • N x)+(-s) • N (x+s • N x)=x := by
    have hNN : N (N x)=0 := congrArg (fun f : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) => f x)
      nativeNilpotentOperator_comp_self
    simp only [map_add,map_smul,hNN,smul_zero,add_zero]
    module
  have hker : (constructedPeriodInput c hc).periods.plane z=
      (nativeLogPeriodMap c s).toLinearMap.ker := by
    rw [← nativeCusp_marked_map c hc z hz]
    exact ((constructedQuotientFrame c hc).kernel z (by trivial)).symm
  rw [hker,nativeNilpotentOperator_exp]
  ext x
  change (∃ y, nativeLogPeriodMap c s y=0 ∧ y+(-s) • N y=x) ↔
    nativeRegularPeriodMap c (Complex.exp (2*Real.pi*Complex.I*s)) x=0
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← nativeCusp_untwisting,hinv]
    exact hy
  · intro hx
    exact ⟨x+s • N x,(nativeCusp_untwisting c s x).trans hx,hinv' x⟩

private theorem nativeAffineGauge_shift (c s : ℂ) :
    nativeAffineGauge c (s+1)-nativeAffineGauge c s=
      nativeLogPeriodMap c (s+1) (realForm.embed Center.Native.paperData.cuspShift) := by
  have h := affineCuspGauge_shift nativeNilpotentOperator nativeNilpotentOperator_comp_self
    (realForm.embed Center.Native.paperData.cuspShift) (nativeLogPeriodMap c)
    (nativeLogPeriodMap_monodromy c) s 0
  simp only [map_zero,zero_add,zero_sub] at h
  change _-nativeAffineGauge c (s+1)= -nativeAffineGauge c s at h
  linear_combination -h

structure NativeCuspInput (c : ℂ) (hc : AdmissibleConstant c) where
  radius : ℝ
  positive : 0 < radius
  less_original : radius < (nativeCuspData c).radius
  primitive : ∀ z, cuspParameter z = -2/((z:ℂ)-(1+Real.sqrt 2)) ∧
    cuspParameter (Center.Native.a₀ • z)=cuspParameter z+1
  affine_lift : ∀ z x, Center.Native.paperData.liftHomeo₀ (z,x)=
    (Center.Native.a₀ • z,(Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift)
  integral_kernel : (Matrix.toLin' nativeNilpotent).ker=nativeLastPlane ∧
    (Matrix.toLin' nativeNilpotent).range=nativeLastPlane
  real_kernel : (Matrix.toLin' (Center.Native.realMat nativeNilpotent)).ker=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} ∧
    (Matrix.toLin' (Center.Native.realMat nativeNilpotent)).range=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1}
  marked_frame : ∀ z, ‖cuspExponential z‖ < radius →
    (constructedQuotientFrame c hc).matrix z=nativeLogPeriodMap c (cuspParameter z)
  untwisted : ∀ z, ‖cuspExponential z‖ < radius →
    ((constructedPeriodInput c hc).periods.plane z).map
      (NormedSpace.exp (-cuspParameter z • nativeNilpotentOperator)).toLinearMap =
        (nativeRegularPeriodMap c (cuspExponential z)).toLinearMap.ker
  first_order : ∃ C₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, AnalyticOnNhd ℂ (fun q => C₁ q i j) (Metric.ball 0 radius)) ∧
    ∀ q ∈ Metric.ball 0 radius, nativeCuspCorrection c q-nativeCuspCorrection c 0=q • C₁ q
  gauge : ∀ s, nativeAffineGauge c (s+1)-nativeAffineGauge c s=
    nativeLogPeriodMap c (s+1) (realForm.embed Center.Native.paperData.cuspShift)
  exponential : Bihol (cuspLogAtlas (nativeCuspPeriodData c hc)).charts
    (cuspToricAtlas (nativeCuspPeriodData c hc)).charts (cuspExponentiation (nativeCuspPeriodData c hc))
  unit_bound : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < radius → ∀ i j,
    |2*Real.pi*(nativeCuspCorrection c q i j).im| ≤ -(1/4:ℝ)*Real.log ‖q‖
  toric_convention : ∀ q, nativeToricCorrection c q = -nativeCuspCorrection c q
theorem nativeCuspInput_exists (c : ℂ) (hc : AdmissibleConstant c) : Nonempty (NativeCuspInput c hc) := by
  obtain ⟨r₁,K,hr₁,hrD,hK,hbound,hunit⟩ := native_quantitative_radius c
  let ρ := min r₁ (Real.exp (-8*Real.pi*(K+1)))/2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρsmall : ρ < min r₁ (Real.exp (-8*Real.pi*(K+1))) :=
    half_lt_self (lt_min hr₁ (Real.exp_pos _))
  have hρD : ρ < (nativeCuspData c).radius :=
    (hρsmall.trans_le (min_le_left _ _)).trans hrD
  refine ⟨{
    radius := ρ
    positive := hρ
    less_original := hρD
    primitive := fun z => ⟨cuspParameter_formula z,cuspParameter_shift z⟩
    affine_lift := fun z x => Center.Native.liftHomeo₀_apply (z,x)
    integral_kernel := ⟨nativeNilpotent_exact.2.1,nativeNilpotent_exact.1⟩
    real_kernel := nativeNilpotent_real_exact
    marked_frame := fun z hz => nativeCusp_marked_map c hc z (hz.trans hρD)
    untwisted := fun z hz => nativeCusp_untwisted_kernel c hc z (hz.trans hρD)
    first_order := ?_
    gauge := nativeAffineGauge_shift c
    exponential := cuspExponentiation_biholomorphic (nativeCuspPeriodData c hc)
    unit_bound := hunit ρ hρ hρsmall
    toric_convention := fun _ => rfl }⟩
  obtain ⟨C₁,h₁,he,_⟩ := analytic_matrix_first_order (nativeCuspCorrection c) ρ hρ
    (fun i j => (nativeCuspCorrection_analytic c i j).mono (Metric.ball_subset_ball hρD.le))
  exact ⟨C₁,h₁,he⟩

def nativeCuspInput (c : ℂ) (hc : AdmissibleConstant c) : NativeCuspInput c hc :=
  Classical.choice (nativeCuspInput_exists c hc)

end Center.Native.Complex
end
