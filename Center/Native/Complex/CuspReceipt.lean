/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Existence
import Center.Native.Complex.BoundaryClass

/-! # Simultaneous marked cusp data of the native period plane -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
structure NativeMarkedCuspReceipt (c : ℂ) (hc : AdmissibleConstant c) where
  input : NativeCuspInput c hc
  annulus : NativeAnnularParameters c
  native_radius : annulus.R=1/2
  common_disc : ∀ r ∈ Set.Icc annulus.inner annulus.outer,
    Real.exp (-4*Real.pi*annulus.R/r) < input.radius
  same_plane : (nativeMarkedPeriodPlane c hc).plane.family=(constructedPeriodInput c hc).periods
  positive_primitive : Center.Native.paperData.liftHomeo₀=
    (Center.Native.paperData.liftHomeo₁*Center.Native.paperData.liftHomeo₂)⁻¹ ∧
    ∀ z, cuspParameter (Center.Native.a₀ • z)=cuspParameter z+1 ∧
      cuspExponential z=Complex.exp (2*Real.pi*Complex.I*cuspParameter z)
  signed_exchange : (Matrix.toLin' nativeNilpotent).range=nativeLastPlane ∧
    (Matrix.toLin' nativeNilpotent).ker=nativeLastPlane ∧
    Center.Native.B₀.det=1 ∧ ∀ x : Fin 4 → ℤ,
      nativeNilpotent.mulVec x= ![0,0,x 1,-x 0]
  remainder : ∃ C₁ : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, AnalyticOnNhd ℂ (fun q => C₁ q i j) (Metric.ball 0 input.radius)) ∧
    (∀ q ∈ Metric.ball 0 input.radius, nativeCuspCorrection c q-nativeCuspCorrection c 0=q • C₁ q) ∧
    ∀ z, ‖cuspExponential z‖ < input.radius →
      ((constructedPeriodInput c hc).periods.plane z).map
        (NormedSpace.exp (-cuspParameter z • nativeNilpotentOperator)).toLinearMap =
          (nativeRegularPeriodMap c (cuspExponential z)).toLinearMap.ker
  vanishing_periods : ∀ s,
    nativeLogPeriodMap c s (Pi.single 2 1)=Pi.single 0 1 ∧
    nativeLogPeriodMap c s (Pi.single 3 1)=Pi.single 1 1
  affine_parabolic : (∀ z x, Center.Native.paperData.liftHomeo₀ (z,x)=
      (Center.Native.a₀ • z,(Center.Native.realMat Center.Native.M₀).mulVec x+ ![-1/12,1/12,-1/12,4/12])) ∧
    ∀ s, nativeAffineGauge c s = s • ((nativeCuspCorrection c (Complex.exp (2*Real.pi*Complex.I*s))).mulVec
      nativeCuspFirstBlock+nativeCuspLastBlock)-(s*(s+1)/2) • nativeCuspNilpotentBlock ∧
      nativeAffineGauge c (s+1)-nativeAffineGauge c s=
        nativeLogPeriodMap c (s+1) (realForm.embed Center.Native.paperData.cuspShift)
  multiplicative_marking : ∀ j : Fin 2 → ℤ, ∀ p : ToricOpen 2 (nativeCuspPeriodData c hc).radius,
    (letI := cuspToricAction (nativeCuspPeriodData c hc)
     (Multiplicative.ofAdd (-j) • p).val.1 = fun i => p.val.1 i*p.val.2 ^ (-Center.Native.B₀.mulVec j i)*
       Complex.exp (2*Real.pi*Complex.I*(nativeCuspCorrection c p.val.2).mulVec (fun k => (j k:ℂ)) i)) ∧
    -Center.Native.B₀.mulVec j= ![-j 1,j 0]
  boundary : (∀ θ x r, nativeBoundaryComparison annulus hc (nativeBoundaryMk θ x,r)=
      (nativeBoundaryMk θ (x+nativeExplicitDelta c annulus.R θ r.val),r)) ∧
    (∀ θ r, r ∈ Set.Ioo annulus.inner annulus.outer →
      nativeBoundaryDelta c annulus.R (θ+1) r-nativePeripheralLinear (nativeBoundaryDelta c annulus.R θ r)=0) ∧
    (∀ r : Set.Ioo annulus.inner annulus.outer,
      nativeRealCoinvariantEquiv (translationClass nativeFullLattice nativePeripheralLinear nativePeripheralLattice
        (nativeBoundaryTranslation annulus hc r))= ![0,0]) ∧
    ∃ H : Set.Icc (0:ℝ) 1 → (NativeBoundaryAnnulus annulus ≃ₜ NativeBoundaryAnnulus annulus),
      Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus annulus => H p.1 p.2) ∧ Continuous (fun p : Set.Icc (0:ℝ) 1 × NativeBoundaryAnnulus annulus => (H p.1).symm p.2) ∧
      H ⟨0,by constructor <;> norm_num⟩=Homeomorph.refl _ ∧ H ⟨1,by constructor <;> norm_num⟩=nativeBoundaryComparison annulus hc
  uniform_control : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < input.radius → ∀ i j,
    |2*Real.pi*(nativeCuspCorrection c q i j).im| ≤ -(1/4:ℝ)*Real.log ‖q‖
private theorem nativeCommonAnnulus (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ P : NativeAnnularParameters c, P.R=1/2 ∧
      ∀ r ∈ Set.Icc P.inner P.outer, Real.exp (-4*Real.pi*P.R/r)<(nativeCuspInput c hc).radius := by
  let I := nativeCuspInput c hc
  let L := 1+|Real.log I.radius|
  have hL : 0 < L := by dsimp [L]; positivity
  let b := min (1/2:ℝ) (Real.pi/L)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  have hbound : ∀ t ∈ Set.Icc (b/2) b, Real.exp (-4*Real.pi*(1/2)/t)<I.radius := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos hb) ht.1
    have htL : t*L ≤ Real.pi := (le_div_iff₀ hL).mp (le_trans ht.2 (min_le_right _ _))
    have hlog : -4*Real.pi*(1/2)/t < Real.log I.radius := by
      apply (div_lt_iff₀ ht0).mpr
      have ha := neg_abs_le (Real.log I.radius)
      have hh : -2*L < Real.log I.radius := by dsimp [L]; linarith [abs_nonneg (Real.log I.radius)]
      have hmul := mul_lt_mul_of_pos_right hh ht0
      nlinarith
    exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log I.positive)
  exact ⟨⟨1/2,le_rfl,b/2,b,half_pos hb,half_lt_self hb,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),fun t ht => (hbound t ht).trans I.less_original⟩,
    rfl,hbound⟩

theorem nativeMarkedCuspReceipt_exists (c : ℂ) (hc : AdmissibleConstant c) : Nonempty (NativeMarkedCuspReceipt c hc) := by
  obtain ⟨P,hR,hdisc⟩ := nativeCommonAnnulus c hc
  let I := nativeCuspInput c hc
  refine ⟨{
    input := I
    annulus := P
    native_radius := hR
    common_disc := hdisc
    same_plane := rfl
    positive_primitive := ⟨rfl,fun z => ⟨cuspParameter_shift z,rfl⟩⟩
    signed_exchange := ⟨nativeNilpotent_exact.1,nativeNilpotent_exact.2.1,
      by norm_num [Center.Native.B₀,Matrix.det_fin_two],nativeNilpotent_exact.2.2.2⟩
    remainder := by
      obtain ⟨C₁,hC,hEq⟩ := I.first_order
      exact ⟨C₁,hC,hEq,I.untwisted⟩
    vanishing_periods := ?_
    affine_parabolic := ⟨fun z x => by
      simpa only [nativeCuspShift_coordinates] using (nativePeripheralLift_literal z x).1,fun s =>
      ⟨nativeAffineGauge_vector_formula c s,(nativeAffineGauge_shift_formula c s).1⟩⟩
    multiplicative_marking := ?_
    boundary := ?_
    uniform_control := I.unit_bound }⟩
  · intro s
    constructor <;> rw [nativeLogPeriodMap_apply]
    all_goals
      ext i
      fin_cases i <;> simp [nativeLogPeriodMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  · intro j p
    refine ⟨?_,nativeFan_translation_label j⟩
    ext i
    change p.val.1 i*p.val.2^((nativeCuspPeriodData c hc).monodromy.mulVec (-j) i)*
      cuspUnit (nativeCuspPeriodData c hc) (-j) p.val.2 i=_
    simp only [cuspUnit,nativeCuspPeriodData,Matrix.mulVec_neg,Pi.neg_apply,Int.cast_neg]
    rw [show (fun k => -(j k:ℂ))= -(fun k => (j k:ℂ)) from rfl,Matrix.mulVec_neg,Pi.neg_apply]
    congr 2
    ring
  · refine ⟨?_,?_,fun r => (nativeBoundaryTranslation_zero P hc r).2.2,?_⟩
    · intro θ x r
      rw [nativeBoundaryComparison_identity,nativeBoundaryDelta_explicit P]
    · intro θ r hr
      exact nativeBoundaryDelta_defect P θ ⟨r,hr⟩
    · obtain ⟨H,hH,hInv,h0,h1,_,_⟩ := nativeBoundaryComparison_isotopy P hc
      exact ⟨H,hH,hInv,h0,h1⟩

def nativeMarkedCuspReceipt (c : ℂ) (hc : AdmissibleConstant c) : NativeMarkedCuspReceipt c hc :=
  Classical.choice (nativeMarkedCuspReceipt_exists c hc)
end Center.Native.Complex
end
