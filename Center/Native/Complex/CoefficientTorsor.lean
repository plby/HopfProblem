/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Analysis.Complex.Cousin
import Center.Native.Complex.ScalarLift

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def CuspRegular (f : UpperHalfPlane → ℂ) : Prop :=
  ∃ ε Y : ℝ, 0 < ε ∧ ∃ m : ℂ → ℂ, AnalyticOnNhd ℂ m (Metric.ball 0 ε) ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧ f z=m (cuspExponential z)
def HomogeneousCondition (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular f ∧
  (∀ z, f (Center.Native.a₁ • z) = -f z/scalarLift z) ∧
  (∀ z, f (Center.Native.a₂ • z) = f z/scalarLift z)
def FirstAffineCondition (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular f ∧
  (∀ z, f (Center.Native.a₁ • z) = (1-f z)/scalarLift z) ∧
  (∀ z, f (Center.Native.a₂ • z) = 1+f z/scalarLift z)
def nativeEllipticCoordinate (p z : UpperHalfPlane) : ℂ := ((z:ℂ)-(p:ℂ))/((z:ℂ)-conj (p:ℂ))

private theorem scalar_ne_zero (z : UpperHalfPlane) : scalarLift z ≠ 0 := by
  intro h
  have hi := scalarLift_spec.2.1 z
  rw [h,Complex.zero_im] at hi
  exact lt_irrefl _ hi

private theorem scalar_ne_one (z : UpperHalfPlane) : scalarLift z ≠ 1 := by
  intro h
  have hi := scalarLift_spec.2.1 z
  rw [h,Complex.one_im] at hi
  exact lt_irrefl _ hi

private def firstAffineStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₁ • p.1,(1-p.2)/scalarLift p.1)

private def secondAffineStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₂ • p.1,1+p.2/scalarLift p.1)

private theorem firstAffineStep_cycle (p : UpperHalfPlane × ℂ) : firstAffineStep^[3] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,firstAffineStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g • p.1) Center.Native.a₁_pow_three
  · have hn := scalar_ne_zero p.1
    have hn' : scalarLift p.1-1 ≠ 0 := sub_ne_zero.mpr (scalar_ne_one p.1)
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,firstAffineStep,
      scalarLift_spec.2.2.2.1]
    field_simp
    ring

private theorem secondAffineStep_cycle (p : UpperHalfPlane × ℂ) : secondAffineStep^[4] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondAffineStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g • p.1) Center.Native.a₂_pow_four
  · have hn := scalar_ne_zero p.1
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondAffineStep,
      scalarLift_spec.2.2.2.2]
    field_simp
    ring

private def firstAffineEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := firstAffineStep
  invFun := firstAffineStep^[2]
  left_inv p := by simpa only [Function.iterate_succ_apply] using firstAffineStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using firstAffineStep_cycle p

private def secondAffineEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := secondAffineStep
  invFun := secondAffineStep^[3]
  left_inv p := by simpa only [Function.iterate_succ_apply] using secondAffineStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using secondAffineStep_cycle p

private theorem firstAffineEquiv_order : firstAffineEquiv^3=1 := by
  apply Equiv.ext
  intro p
  exact firstAffineStep_cycle p

private theorem secondAffineEquiv_order : secondAffineEquiv^4=1 := by
  apply Equiv.ext
  intro p
  exact secondAffineStep_cycle p

private def nativeAffineLineAction : Center.Native.Γ →* Equiv.Perm (UpperHalfPlane × ℂ) :=
  Center.Native.Γ.lift firstAffineEquiv secondAffineEquiv firstAffineEquiv_order secondAffineEquiv_order

private theorem nativeAffineLineAction_first (p : UpperHalfPlane × ℂ) :
    nativeAffineLineAction Center.Native.a₁ p = (Center.Native.a₁ • p.1,(1-p.2)/scalarLift p.1) := by
  rw [nativeAffineLineAction,Center.Native.Γ.lift_a₁]
  rfl

private theorem nativeAffineLineAction_second (p : UpperHalfPlane × ℂ) :
    nativeAffineLineAction Center.Native.a₂ p = (Center.Native.a₂ • p.1,1+p.2/scalarLift p.1) := by
  rw [nativeAffineLineAction,Center.Native.Γ.lift_a₂]
  rfl

private theorem nativeAffineLineAction_base (g : Center.Native.Γ) (p : UpperHalfPlane × ℂ) :
    (nativeAffineLineAction g p).1 = g • p.1 := by
  induction g using Center.Native.gamma_induction generalizing p with
  | h1 => simp
  | ha₁ => rw [nativeAffineLineAction_first]
  | ha₂ => rw [nativeAffineLineAction_second]
  | hmul a b ha hb =>
    rw [map_mul,Equiv.Perm.mul_apply,ha,hb,mul_smul]

private def nativeAffineShift (g : Center.Native.Γ) (z : UpperHalfPlane) : ℂ :=
  (nativeAffineLineAction g (z,0)).2

private def nativeAffineMultiplier (g : Center.Native.Γ) (z : UpperHalfPlane) : ℂ :=
  (nativeAffineLineAction g (z,1)).2-nativeAffineShift g z

private theorem nativeAffineLineAction_linear (g : Center.Native.Γ) (z : UpperHalfPlane) (w : ℂ) :
    (nativeAffineLineAction g (z,w)).2 = nativeAffineMultiplier g z*w+nativeAffineShift g z := by
  induction g using Center.Native.gamma_induction generalizing z w with
  | h1 => simp [nativeAffineMultiplier,nativeAffineShift]
  | ha₁ =>
    simp only [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first]
    ring
  | ha₂ =>
    simp only [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second]
    ring
  | hmul a b ha hb =>
    have hv (v : ℂ) : (nativeAffineLineAction (a*b) (z,v)).2 =
        nativeAffineMultiplier a (b•z)*(nativeAffineMultiplier b z*v+nativeAffineShift b z)+
          nativeAffineShift a (b•z) := by
      rw [map_mul,Equiv.Perm.mul_apply]
      have hp : nativeAffineLineAction b (z,v) =
          (b•z,nativeAffineMultiplier b z*v+nativeAffineShift b z) :=
        Prod.ext (nativeAffineLineAction_base b _) (hb z v)
      rw [hp,ha]
    simp only [nativeAffineMultiplier,nativeAffineShift,hv]
    ring

private theorem nativeAffineMultiplier_nonzero (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineMultiplier g z ≠ 0 := by
  intro h
  have he : nativeAffineLineAction g (z,0) = nativeAffineLineAction g (z,1) := by
    apply Prod.ext
    · rw [nativeAffineLineAction_base,nativeAffineLineAction_base]
    · rw [nativeAffineLineAction_linear,nativeAffineLineAction_linear,h]
      simp
  have hv := congrArg Prod.snd ((nativeAffineLineAction g).injective he)
  exact zero_ne_one hv

private theorem nativeAffineMultiplier_mul (a b : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineMultiplier (a*b) z=nativeAffineMultiplier a (b•z)*nativeAffineMultiplier b z := by
  have hv (v : ℂ) : (nativeAffineLineAction (a*b) (z,v)).2 =
      nativeAffineMultiplier a (b•z)*(nativeAffineMultiplier b z*v+nativeAffineShift b z)+
        nativeAffineShift a (b•z) := by
    rw [map_mul,Equiv.Perm.mul_apply]
    have hp : nativeAffineLineAction b (z,v) =
        (b•z,nativeAffineMultiplier b z*v+nativeAffineShift b z) :=
      Prod.ext (nativeAffineLineAction_base b _) (nativeAffineLineAction_linear b z v)
    rw [hp,nativeAffineLineAction_linear]
  change (nativeAffineLineAction (a*b) (z,1)).2-(nativeAffineLineAction (a*b) (z,0)).2=_
  rw [hv,hv]
  ring

private theorem nativeAffineShift_mul (a b : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeAffineShift (a*b) z=nativeAffineMultiplier a (b•z)*nativeAffineShift b z+nativeAffineShift a (b•z) := by
  change (nativeAffineLineAction (a*b) (z,0)).2=_
  rw [map_mul,Equiv.Perm.mul_apply]
  have hp : nativeAffineLineAction b (z,0) = (b•z,nativeAffineShift b z) :=
    Prod.ext (nativeAffineLineAction_base b _) rfl
  rw [hp,nativeAffineLineAction_linear]

private theorem nativeAffine_coefficients_holomorphic (g : Center.Native.Γ) :
    Hol baseAtlas.charts complexCharts (nativeAffineMultiplier g) ∧
      Hol baseAtlas.charts complexCharts (nativeAffineShift g) := by
  have hinv : Hol baseAtlas.charts complexCharts (fun z => (scalarLift z)⁻¹) :=
    scalarLift_spec.1.inv₀ scalar_ne_zero
  induction g using Center.Native.gamma_induction with
  | h1 =>
    have ha : nativeAffineMultiplier 1 = fun _ => (1:ℂ) := by funext z; simp [nativeAffineMultiplier,nativeAffineShift]
    have hb : nativeAffineShift 1 = fun _ => (0:ℂ) := by funext z; simp [nativeAffineShift]
    rw [ha,hb]
    exact ⟨contMDiff_const,contMDiff_const⟩
  | ha₁ =>
    have ha : nativeAffineMultiplier Center.Native.a₁ = fun z => -(scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first]
    have hb : nativeAffineShift Center.Native.a₁ = fun z => (scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineShift,nativeAffineLineAction_first]
    rw [ha,hb]
    exact ⟨hinv.neg,hinv⟩
  | ha₂ =>
    have ha : nativeAffineMultiplier Center.Native.a₂ = fun z => (scalarLift z)⁻¹ := by
      funext z
      simp [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second]
    have hb : nativeAffineShift Center.Native.a₂ = fun _ => (1:ℂ) := by
      funext z
      simp [nativeAffineShift,nativeAffineLineAction_second]
    rw [ha,hb]
    exact ⟨hinv,contMDiff_const⟩
  | hmul a b ha hb =>
    have hbase : Hol baseAtlas.charts baseAtlas.charts (fun z => b•z) := nativeTriangle.holomorphic b
    constructor
    · exact ((ha.1.comp hbase).mul hb.1).congr (fun z => nativeAffineMultiplier_mul a b z)
    · exact (((ha.1.comp hbase).mul hb.2).add (ha.2.comp hbase)).congr (fun z => nativeAffineShift_mul a b z)

private theorem nativeAffineLineAction_cusp_product (z : UpperHalfPlane) (w : ℂ) :
    nativeAffineLineAction (Center.Native.a₁*Center.Native.a₂) (z,w) =
      ((Center.Native.a₁*Center.Native.a₂)•z,w) := by
  rw [map_mul,Equiv.Perm.mul_apply,nativeAffineLineAction_second,nativeAffineLineAction_first]
  apply Prod.ext
  · exact (mul_smul _ _ _).symm
  · have hn := scalar_ne_zero z
    rw [scalarLift_spec.2.2.2.2]
    field_simp
    ring


private theorem nativeAffineLineAction_cusp (z : UpperHalfPlane) (w : ℂ) :
    nativeAffineLineAction Center.Native.a₀ (z,w) = (Center.Native.a₀•z,w) := by
  apply (nativeAffineLineAction (Center.Native.a₁*Center.Native.a₂)).injective
  rw [← Equiv.Perm.mul_apply,← map_mul]
  simp only [Center.Native.a₀,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
  rw [nativeAffineLineAction_cusp_product]
  simp only [smul_smul,mul_inv_cancel,one_smul]

private theorem cuspRegular_sub {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g) : CuspRegular (fun z => f z-g z) := by
  obtain ⟨ε,Y,hε,F,hF,heF⟩ := hf
  obtain ⟨δ,Z,hδ,G,hG,heG⟩ := hg
  refine ⟨min ε δ,max Y Z,lt_min hε hδ,fun q => F q-G q,
    (hF.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
      (hG.mono (Metric.ball_subset_ball (min_le_right _ _))),?_⟩
  intro z hz
  have hfz := heF z ((le_max_left _ _).trans_lt hz)
  have hgz := heG z ((le_max_right _ _).trans_lt hz)
  exact ⟨lt_min hfz.1 hgz.1,by dsimp only; rw [hfz.2,hgz.2]⟩

private theorem firstAffine_sub {f g : UpperHalfPlane → ℂ}
    (hf : FirstAffineCondition f) (hg : FirstAffineCondition g) :
    HomogeneousCondition (fun z => f z-g z) := by
  refine ⟨hf.1.sub hg.1,cuspRegular_sub hf.2.1 hg.2.1,?_,?_⟩
  · intro z
    dsimp only
    rw [hf.2.2.1,hg.2.2.1]
    ring
  · intro z
    dsimp only
    rw [hf.2.2.2,hg.2.2.2]
    ring

private theorem homogeneous_cusp_invariant {f : UpperHalfPlane → ℂ}
    (hf : HomogeneousCondition f) (z : UpperHalfPlane) : f (Center.Native.a₀•z)=f z := by
  have hp (w : UpperHalfPlane) : f ((Center.Native.a₁*Center.Native.a₂)•w)=f w := by
    have hn := scalar_ne_zero w
    rw [mul_smul,hf.2.2.1,hf.2.2.2,scalarLift_spec.2.2.2.2]
    field_simp
  have he := hp (Center.Native.a₀•z)
  simpa only [Center.Native.a₀,smul_smul,mul_inv_cancel,one_smul] using he.symm

private theorem firstAffine_cusp_invariant {f : UpperHalfPlane → ℂ}
    (hf : FirstAffineCondition f) (z : UpperHalfPlane) : f (Center.Native.a₀•z)=f z := by
  have hp (w : UpperHalfPlane) : f ((Center.Native.a₁*Center.Native.a₂)•w)=f w := by
    have hn := scalar_ne_zero w
    rw [mul_smul,hf.2.2.1,hf.2.2.2,scalarLift_spec.2.2.2.2]
    field_simp
    ring
  have he := hp (Center.Native.a₀•z)
  simpa only [Center.Native.a₀,smul_smul,mul_inv_cancel,one_smul] using he.symm


private theorem nativeEllipticCoordinate_eq (p z : UpperHalfPlane) :
    nativeEllipticCoordinate p z = triangleCornerCoordinate p 1 z := by
  simp only [nativeEllipticCoordinate,triangleCornerCoordinate,one_mul]

private def nativeEllipticInverse (p : UpperHalfPlane) (w : ℂ) : UpperHalfPlane :=
  UpperHalfPlane.ofComplex (triangleDiscInverse p w)

private theorem nativeEllipticInverse_coe (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1) :
    (nativeEllipticInverse p w : ℂ) = triangleDiscInverse p w :=
  by simp only [nativeEllipticInverse,UpperHalfPlane.ofComplex_apply_of_im_pos
    (triangleDiscInverse_im_pos p hw)]

private theorem nativeEllipticInverse_left (p z : UpperHalfPlane) :
    nativeEllipticInverse p (nativeEllipticCoordinate p z) = z := by
  rw [nativeEllipticInverse,nativeEllipticCoordinate_eq,triangleDiscInverse_coordinate,
    UpperHalfPlane.ofComplex_apply]

private theorem nativeEllipticInverse_right (p : UpperHalfPlane) {w : ℂ} (hw : ‖w‖ < 1) :
    nativeEllipticCoordinate p (nativeEllipticInverse p w) = w := by
  have he : nativeEllipticInverse p w =
      ⟨triangleDiscInverse p w,triangleDiscInverse_im_pos p hw⟩ :=
    UpperHalfPlane.coe_injective (nativeEllipticInverse_coe p hw)
  rw [he,nativeEllipticCoordinate_eq,triangleCoordinate_discInverse p hw]

private theorem nativeEllipticInverse_zero (p : UpperHalfPlane) : nativeEllipticInverse p 0=p := by
  apply UpperHalfPlane.coe_injective
  rw [nativeEllipticInverse_coe p (by simp),triangleDiscInverse]
  simp

private theorem nativeEllipticInverse_holomorphic (p : UpperHalfPlane) :
    HolOn complexCharts baseAtlas.charts (nativeEllipticInverse p) (Metric.ball 0 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hn : 1-w ≠ 0 := by
    intro h
    have he : w=1 := (sub_eq_zero.mp h).symm
    simp [he] at hw'
  have hd : AnalyticAt ℂ (triangleDiscInverse p) w :=
    (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).div
      (analyticAt_const.sub analyticAt_id) hn
  exact ((UpperHalfPlane.contMDiffAt_ofComplex (triangleDiscInverse_im_pos p hw')).comp w
    hd.contDiffAt.contMDiffAt).contMDiffWithinAt

private theorem nativeAffine_coefficients_disc (p : UpperHalfPlane) (g : Center.Native.Γ) :
    AnalyticOnNhd ℂ (fun w => nativeAffineMultiplier g (nativeEllipticInverse p w)) (Metric.ball 0 1) ∧
    AnalyticOnNhd ℂ (fun w => nativeAffineShift g (nativeEllipticInverse p w)) (Metric.ball 0 1) := by
  have h := nativeAffine_coefficients_holomorphic g
  have hi := nativeEllipticInverse_holomorphic p
  constructor
  · intro w hw
    exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp
      ((h.1.comp_contMDiffOn hi).contMDiffAt (Metric.isOpen_ball.mem_nhds hw)))
  · intro w hw
    exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp
      ((h.2.comp_contMDiffOn hi).contMDiffAt (Metric.isOpen_ball.mem_nhds hw)))

private theorem nativeEllipticCoordinate_second (z : UpperHalfPlane) :
    nativeEllipticCoordinate nativeSecondPoint (Center.Native.a₂•z) =
      Complex.I * nativeEllipticCoordinate nativeSecondPoint z := by
  have hn := Center.Native.one_sub_coe_ne z
  have hd := triangleCornerCoordinate_denominator_ne nativeSecondPoint z
  have hd' := triangleCornerCoordinate_denominator_ne nativeSecondPoint (Center.Native.a₂•z)
  simp only [nativeSecondPoint,Complex.conj_I] at hd hd'
  simp only [nativeEllipticCoordinate,nativeSecondPoint,Complex.conj_I,
    (native_generator_formulas z).2.1,nativeSecondMobius] at hd' ⊢
  rw [div_eq_iff hd']
  field_simp
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_three]
  ring

private theorem nativeEllipticCoordinate_first (z : UpperHalfPlane) :
    nativeEllipticCoordinate nativeFirstPoint (Center.Native.a₁•z) =
      Complex.exp (2*Real.pi*Complex.I/3) * nativeEllipticCoordinate nativeFirstPoint z := by
  let c : ℂ := 1+Real.sqrt 2
  let t : ℂ := Real.sqrt 3
  have hc : c = (Center.Native.c₁:ℂ) := by simp [c,Center.Native.c₁]
  have ht : t^2=3 := by dsimp only [t]; exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hp : (nativeFirstPoint:ℂ)=t*c*Complex.I := rfl
  have hpc : conj (nativeFirstPoint:ℂ) = -(t*c*Complex.I) := by
    simp only [hp,t,c,map_mul,map_add,map_one,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have hn : c-(z:ℂ) ≠ 0 := hc ▸ Center.Native.c₁_sub_coe_ne z
  have hd : (z:ℂ)+t*c*Complex.I ≠ 0 := by
    simpa only [hpc,sub_neg_eq_add] using triangleCornerCoordinate_denominator_ne nativeFirstPoint z
  have hd' : c*((z:ℂ)+3*c)/(c-(z:ℂ))+t*c*Complex.I ≠ 0 := by
    simpa only [(native_generator_formulas z).1,nativeFirstMobius,hpc,sub_neg_eq_add,c]
      using triangleCornerCoordinate_denominator_ne nativeFirstPoint (Center.Native.a₁•z)
  rw [nativeEllipticCoordinate,nativeEllipticCoordinate,(native_generator_formulas z).1,
    nativeFirstMobius,hpc,hp,exp_two_pi_mul_I_div_three]
  change (c*((z:ℂ)+3*c)/(c-(z:ℂ))-t*c*Complex.I)/
    (c*((z:ℂ)+3*c)/(c-(z:ℂ))- -(t*c*Complex.I)) =
    ((-1+t*Complex.I)/2)*(((z:ℂ)-t*c*Complex.I)/((z:ℂ)- -(t*c*Complex.I)))
  simp only [sub_neg_eq_add]
  rw [← mul_div_assoc]
  apply (div_eq_div_iff hd' hd).mpr
  field_simp [hn]
  ring_nf
  have ht3 : t^3=3*t := by rw [pow_succ,ht]
  simp only [ht,ht3,Complex.I_sq,Complex.I_pow_three]
  ring

private theorem nativeEllipticInverse_rotation (p : UpperHalfPlane) (g : Center.Native.Γ)
    (ζ : ℂ) (_hζ : ‖ζ‖=1)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    {w : ℂ} (hw : ‖w‖<1) : nativeEllipticInverse p (ζ*w)=g•nativeEllipticInverse p w := by
  calc
    nativeEllipticInverse p (ζ*w) =
        nativeEllipticInverse p (ζ*nativeEllipticCoordinate p (nativeEllipticInverse p w)) := by
      rw [nativeEllipticInverse_right p hw]
    _ = g•nativeEllipticInverse p w := by rw [← hrot,nativeEllipticInverse_left]

private theorem nativeEllipticInverse_rotation_pow (p : UpperHalfPlane) (g : Center.Native.Γ)
    (ζ : ℂ) (hζ : ‖ζ‖=1)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    {w : ℂ} (hw : ‖w‖<1) (k : ℕ) :
    nativeEllipticInverse p (ζ^k*w)=g^k•nativeEllipticInverse p w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : ‖ζ^k*w‖<1 := by simpa [norm_mul,norm_pow,hζ] using hw
    rw [pow_succ',mul_assoc,nativeEllipticInverse_rotation p g ζ hζ hrot hwk,ih,
      pow_succ',mul_smul]

private theorem nativeAffineDisc_iterate (p : UpperHalfPlane) (g : Center.Native.Γ)
    (ζ : ℂ) (hζ : ‖ζ‖=1)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    {w : ℂ} (hw : ‖w‖<1) (v : ℂ) (k : ℕ) :
    (cyclicAffineMap ζ (fun w => nativeAffineMultiplier g (nativeEllipticInverse p w))
      (fun w => nativeAffineShift g (nativeEllipticInverse p w)))^[k] (w,v) =
    (ζ^k*w,(nativeAffineLineAction (g^k) (nativeEllipticInverse p w,v)).2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext
    · simp only [cyclicAffineMap,pow_succ']; ring
    · dsimp only [Prod.snd]
      rw [pow_succ',map_mul,Equiv.Perm.mul_apply]
      have he : nativeAffineLineAction (g^k) (nativeEllipticInverse p w,v) =
          (g^k•nativeEllipticInverse p w,
            (nativeAffineLineAction (g^k) (nativeEllipticInverse p w,v)).2) :=
        Prod.ext (nativeAffineLineAction_base _ _) rfl
      rw [he,nativeAffineLineAction_linear]
      simp only [cyclicAffineMap,nativeEllipticInverse_rotation_pow p g ζ hζ hrot hw,
        nativeAffineLineAction_linear]

private theorem nativeAffineDisc_norm (p : UpperHalfPlane) (g : Center.Native.Γ)
    (ζ : ℂ) (hζ : ‖ζ‖=1)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    {w : ℂ} (hw : ‖w‖<1) (k : ℕ) :
    cyclicLineNorm k ζ (fun w => nativeAffineMultiplier g (nativeEllipticInverse p w)) w =
      nativeAffineMultiplier (g^k) (nativeEllipticInverse p w) := by
  induction k with
  | zero => simp [cyclicLineNorm,nativeAffineMultiplier,nativeAffineShift]
  | succ k ih =>
    simp only [cyclicLineNorm,Finset.prod_range_succ] at ih ⊢
    rw [ih,nativeEllipticInverse_rotation_pow p g ζ hζ hrot hw,pow_succ',
      nativeAffineMultiplier_mul,mul_comm]

private theorem nativeElliptic_local_sections (p : UpperHalfPlane) (g : Center.Native.Γ)
    (m r : ℕ) (hm : 0 < m) (hr : r < m) (hgm : g^m=1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    (hchar : nativeAffineMultiplier g p=ζ^r) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ ∃ e b : ℂ → ℂ,
      AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℂ b (Metric.ball 0 ρ) ∧
      e 0=1 ∧ (∀ w ∈ Metric.ball 0 ρ, e w≠0) ∧
      (∀ w ∈ Metric.ball 0 ρ,
        (ζ*w)^r*e (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*(w^r*e w)) ∧
      (∀ w ∈ Metric.ball 0 ρ,
        b (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*b w+
          nativeAffineShift g (nativeEllipticInverse p w)) ∧
      (∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.ball 0 ρ) →
        (∀ w ∈ Metric.ball 0 ρ,
          f (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*f w) →
        ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 (ρ^m)) ∧
          (∀ w ∈ Metric.ball 0 ρ, f w=w^r*e w*F (w^m)) ∧
          (∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 (ρ^m)) →
            (∀ w ∈ Metric.ball 0 ρ, f w=w^r*e w*H (w^m)) →
            EqOn H F (Metric.ball 0 (ρ^m)))) := by
  have hn := hζ.norm'_eq_one hm.ne'
  have hhol0 := nativeAffine_coefficients_disc p g
  have hhol := And.intro (hhol0.1.mono (Metric.ball_subset_ball hR1))
    (hhol0.2.mono (Metric.ball_subset_ball hR1))
  have hcycle (q : ℂ × ℂ) (hq : q.1 ∈ Metric.ball 0 R) :
      (cyclicAffineMap ζ (fun w => nativeAffineMultiplier g (nativeEllipticInverse p w))
        (fun w => nativeAffineShift g (nativeEllipticInverse p w)))^[m] q=q := by
    have he := nativeAffineDisc_iterate p g ζ hn hrot (by simpa using Metric.ball_subset_ball hR1 hq) q.2 m
    simpa only [hgm,hζ.pow_eq_one,map_one,Equiv.Perm.one_apply,one_mul] using he
  obtain ⟨b,hb,hbcov,_⟩ := cyclic_affine_invariant_section m hm ζ hζ R hR
    _ _ hhol.1 hhol.2 hcycle
  have hnorm (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      cyclicLineNorm m ζ (fun w => nativeAffineMultiplier g (nativeEllipticInverse p w)) w=1 := by
    rw [nativeAffineDisc_norm p g ζ hn hrot (by simpa using Metric.ball_subset_ball hR1 hw),hgm]
    simp [nativeAffineMultiplier,nativeAffineShift]
  obtain ⟨ρ,hρ,hρ1,e,he,he0,hen,hecov,hdescent⟩ := cyclic_line_eigenframe m r hm hr ζ hζ R hR _ hhol.1 (by simpa only [nativeEllipticInverse_zero] using hchar) hnorm
  refine ⟨ρ,hρ,hρ1,e,b,he,hb.mono (Metric.ball_subset_ball hρ1),he0,hen,?_,
    fun w hw => hbcov w (Metric.ball_subset_ball hρ1 hw),hdescent⟩
  intro w hw
  have heq := hecov w hw
  rw [mul_pow]
  linear_combination w^r*heq.symm

private theorem nativeElliptic_local_characters :
    nativeAffineMultiplier Center.Native.a₁ nativeFirstPoint =
      Complex.exp (2*Real.pi*Complex.I/3)^2 ∧
    nativeAffineMultiplier Center.Native.a₂ nativeSecondPoint = Complex.I := by
  constructor
  · have hn := scalar_ne_zero nativeFirstPoint
    have hs : (Real.sqrt 3:ℂ)^2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    simp only [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first,
      sub_self,zero_div,sub_zero,one_div,zero_sub]
    rw [scalarLift_finite_marking.1,exp_two_pi_mul_I_div_three]
    change -((1-Complex.I*(Real.sqrt 3:ℂ))/2)⁻¹ = ((-1+(Real.sqrt 3:ℂ)*Complex.I)/2)^2
    have hnonzero : (1-Complex.I*(Real.sqrt 3:ℂ))/2 ≠ 0 := by
      simpa only [scalarLift_finite_marking.1,modularFirstPoint] using hn
    have hr : 1-Complex.I*(Real.sqrt 3:ℂ) ≠ 0 := (div_ne_zero_iff.mp hnonzero).1
    field_simp
    ring_nf
    have hs3 : (Real.sqrt 3:ℂ)^3 = 3*(Real.sqrt 3:ℂ) := by rw [pow_succ,hs]
    simp only [Complex.I_sq,Complex.I_pow_three,hs,hs3]
    ring
  · simp [nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second,
      scalarLift_finite_marking.2,Complex.inv_I]

private def nativeLineTransport (c : ℂ) (g : Center.Native.Γ) (z : UpperHalfPlane) (v : ℂ) : ℂ :=
  nativeAffineMultiplier g z*v+c*nativeAffineShift g z

private theorem nativeLineTransport_one (c : ℂ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c 1 z v=v := by
  simp [nativeLineTransport,nativeAffineMultiplier,nativeAffineShift]

private theorem nativeLineTransport_mul (c : ℂ) (g h : Center.Native.Γ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c (g*h) z v = nativeLineTransport c g (h•z) (nativeLineTransport c h z v) := by
  simp only [nativeLineTransport,nativeAffineMultiplier_mul,nativeAffineShift_mul]
  ring

/-- The union of all native translates of a set. -/
def nativeOrbitSaturation (U : Set UpperHalfPlane) : Set UpperHalfPlane :=
  {z | ∃ g : Center.Native.Γ, ∃ w ∈ U, g•w=z}

private theorem nativeSaturation_open (U : Set UpperHalfPlane) (hU : IsOpen U) :
    IsOpen (nativeOrbitSaturation U) := by
  have he : nativeOrbitSaturation U = ⋃ g : Center.Native.Γ, (fun z => g•z) '' U := by
    ext z
    simp only [nativeOrbitSaturation,mem_ofPred_eq,mem_iUnion,mem_image]
  rw [he]
  exact isOpen_iUnion (fun g => (Homeomorph.smul g).isOpenMap _ hU)

private theorem nativeSaturation_smul (U : Set UpperHalfPlane) (g : Center.Native.Γ)
    {z : UpperHalfPlane} (hz : z ∈ nativeOrbitSaturation U) : g•z ∈ nativeOrbitSaturation U := by
  obtain ⟨h,w,hw,rfl⟩ := hz
  exact ⟨g*h,w,hw,mul_smul _ _ _⟩

private def nativeLocalExtension (c : ℂ) (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ := by
  classical
  exact if h : z ∈ nativeOrbitSaturation U then
    nativeLineTransport c h.choose h.choose_spec.choose (f h.choose_spec.choose)
  else 0

private theorem nativeLocalExtension_formula (c : ℂ) (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeLineTransport c g z (f z))
    (g : Center.Native.Γ) (z : UpperHalfPlane) (hz : z ∈ U) :
    nativeLocalExtension c U f (g•z)=nativeLineTransport c g z (f z) := by
  have h : g•z ∈ nativeOrbitSaturation U := ⟨g,z,hz,rfl⟩
  rw [nativeLocalExtension,dif_pos h]
  let k := h.choose
  let w := h.choose_spec.choose
  have hw : w ∈ U := h.choose_spec.choose_spec.1
  have hkw : k•w=g•z := h.choose_spec.choose_spec.2
  have he : (k⁻¹*g)•z=w := by rw [mul_smul,← hkw,inv_smul_smul]
  have hfw := hf (k⁻¹*g) z hz (he.symm ▸ hw)
  rw [he] at hfw
  change nativeLineTransport c k w (f w)=_
  rw [hfw,← he,← nativeLineTransport_mul,mul_inv_cancel_left]

private theorem nativeLocalExtension_restrict (c : ℂ) (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeLineTransport c g z (f z)) :
    EqOn (nativeLocalExtension c U f) f U := by
  intro z hz
  simpa only [one_smul,nativeLineTransport_one] using nativeLocalExtension_formula c U f hf 1 z hz

private theorem nativeLocalExtension_covariant (c : ℂ) (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeLineTransport c g z (f z))
    (g : Center.Native.Γ) (z : UpperHalfPlane) (hz : z ∈ nativeOrbitSaturation U) :
    nativeLocalExtension c U f (g•z)=nativeLineTransport c g z (nativeLocalExtension c U f z) := by
  obtain ⟨k,w,hw,rfl⟩ := hz
  rw [← mul_smul,nativeLocalExtension_formula c U f hf (g*k) w hw,
    nativeLocalExtension_formula c U f hf k w hw,nativeLineTransport_mul]

private theorem nativeLocalExtension_holomorphic (c : ℂ) (U : Set UpperHalfPlane) (hU : IsOpen U)
    (f : UpperHalfPlane → ℂ) (hhol : HolOn baseAtlas.charts complexCharts f U)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeLineTransport c g z (f z)) :
    HolOn baseAtlas.charts complexCharts (nativeLocalExtension c U f) (nativeOrbitSaturation U) := by
  intro z hz
  obtain ⟨g,w,hw,rfl⟩ := hz
  have hinv : Hol baseAtlas.charts baseAtlas.charts (fun z => g⁻¹•z) := nativeTriangle.holomorphic g⁻¹
  have hfhol : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => f (g⁻¹•z)) (g•w) := by
    apply ContMDiffAt.comp (g•w) _ (hinv (g•w))
    rw [inv_smul_smul]
    exact hhol.contMDiffAt (hU.mem_nhds hw)
  have hh := nativeAffine_coefficients_holomorphic g
  have hmodel : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun z => nativeLineTransport c g (g⁻¹•z) (f (g⁻¹•z))) (g•w) :=
    ((hh.1.comp hinv (g•w)).mul hfhol).add (contMDiffAt_const.mul (hh.2.comp hinv (g•w)))
  apply ContMDiffAt.contMDiffWithinAt
  apply hmodel.congr_of_eventuallyEq
  have hnear : ∀ᶠ z in 𝓝 (g•w), g⁻¹•z ∈ U := by
    apply (hinv.continuous.continuousAt).eventually
    simpa only [inv_smul_smul] using
      (show ∀ᶠ y in 𝓝 w, y ∈ U from hU.mem_nhds hw)
  filter_upwards [hnear] with z hz
  simpa only [smul_inv_smul] using nativeLocalExtension_formula c U f hf g (g⁻¹•z) hz

private theorem nativeRegular_local_sections (p : UpperHalfPlane)
    (hp0 : nativeCoarseCoordinate p ≠ 0) (hp1 : nativeCoarseCoordinate p ≠ 1) :
    ∃ U : TopologicalSpace.Opens UpperHalfPlane, p ∈ U ∧
      ∃ e b : UpperHalfPlane → ℂ,
        HolOn baseAtlas.charts complexCharts e (nativeOrbitSaturation U) ∧
        HolOn baseAtlas.charts complexCharts b (nativeOrbitSaturation U) ∧
        (∀ z ∈ nativeOrbitSaturation U, e z ≠ 0) ∧
        EqOn e (fun _ => 1) U ∧ EqOn b (fun _ => 0) U ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → e (g•z)=nativeLineTransport 0 g z (e z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → b (g•z)=nativeLineTransport 1 g z (b z)) := by
  have hs : MulAction.stabilizer Center.Native.Γ p = ⊥ := by
    apply nativeTriangle_other_stabilizers p
    · intro h
      have he := (triangleCoordinate_orbits nativeTriangle p nativeFirstPoint).mpr h
      exact hp0 (he.trans nativeCoarseCoordinate_values.1)
    · intro h
      have he := (triangleCoordinate_orbits nativeTriangle p nativeSecondPoint).mpr h
      exact hp1 (he.trans nativeCoarseCoordinate_values.2)
  obtain ⟨V,hV,hreturn⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Center.Native.Γ p
  obtain ⟨U,hUV,hU,hp⟩ := mem_nhds_iff.mp hV
  have hcompat (c v : ℂ) : ∀ g : Center.Native.Γ, ∀ z ∈ U,
      g•z ∈ U → (fun _ => v) (g•z)=nativeLineTransport c g z ((fun _ => v) z) := by
    intro g z hz hgz
    have hg : g ∈ MulAction.stabilizer Center.Native.Γ p :=
      hreturn g ⟨g•z,⟨z,hUV hz,rfl⟩,hUV hgz⟩
    have hg1 : g=1 := by simpa only [hs,Subgroup.mem_bot] using hg
    rw [hg1,nativeLineTransport_one]
  let e := nativeLocalExtension 0 U (fun _ => 1)
  let b := nativeLocalExtension 1 U (fun _ => 0)
  refine ⟨⟨U,hU⟩,hp,e,b,nativeLocalExtension_holomorphic 0 U hU _ contMDiffOn_const (hcompat 0 1),
    nativeLocalExtension_holomorphic 1 U hU _ contMDiffOn_const (hcompat 1 0),?_,
    nativeLocalExtension_restrict 0 U _ (hcompat 0 1),
    nativeLocalExtension_restrict 1 U _ (hcompat 1 0),
    nativeLocalExtension_covariant 0 U _ (hcompat 0 1),
    nativeLocalExtension_covariant 1 U _ (hcompat 1 0)⟩
  rintro z ⟨g,w,hw,rfl⟩
  change nativeLocalExtension 0 U (fun _ => 1) (g•w)≠0
  rw [nativeLocalExtension_formula 0 U _ (hcompat 0 1) g w hw]
  simpa only [nativeLineTransport,mul_one,zero_mul,add_zero] using nativeAffineMultiplier_nonzero g w

private theorem nativeLineTransport_cusp (c : ℂ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c Center.Native.a₀ z v=v := by
  simp [nativeLineTransport,nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_cusp]

private theorem nativeLineTransport_cusp_inverse (c : ℂ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c Center.Native.a₀⁻¹ z v=v := by
  have he := nativeLineTransport_mul c Center.Native.a₀ Center.Native.a₀⁻¹ z v
  simpa only [mul_inv_cancel,nativeLineTransport_one,nativeLineTransport_cusp] using he.symm

private theorem nativeLineTransport_cusp_zpow (c : ℂ) (n : ℤ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c (Center.Native.a₀^n) z v=v := by
  induction n using Int.induction_on generalizing z v with
  | zero => simp only [zpow_zero,nativeLineTransport_one]
  | succ n ih =>
    rw [zpow_add,zpow_one,nativeLineTransport_mul,ih,nativeLineTransport_cusp]
  | pred n ih =>
    rw [zpow_sub,zpow_one,nativeLineTransport_mul,ih,nativeLineTransport_cusp_inverse]

private theorem nativeCusp_local_sections :
    ∃ U : TopologicalSpace.Opens UpperHalfPlane,
      (∀ z, z ∈ U ↔ 2 < (cuspParameter z).im) ∧
      ∃ e b : UpperHalfPlane → ℂ,
        HolOn baseAtlas.charts complexCharts e (nativeOrbitSaturation U) ∧
        HolOn baseAtlas.charts complexCharts b (nativeOrbitSaturation U) ∧
        (∀ z ∈ nativeOrbitSaturation U, e z ≠ 0) ∧
        EqOn e (fun _ => 1) U ∧ EqOn b (fun _ => 0) U ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → e (g•z)=nativeLineTransport 0 g z (e z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → b (g•z)=nativeLineTransport 1 g z (b z)) := by
  let U : Set UpperHalfPlane := {z | 2 < (cuspParameter z).im}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp cuspParameter_holomorphic.continuous)
  have hcompat (c v : ℂ) : ∀ g : Center.Native.Γ, ∀ z ∈ U,
      g•z ∈ U → (fun _ => v) (g•z)=nativeLineTransport c g z ((fun _ => v) z) := by
    intro g z hz hgz
    have hg : g ∈ Subgroup.zpowers Center.Native.a₀ :=
      nativeTriangleCusp_precisely_invariant g ⟨z,hz,hgz⟩
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact (nativeLineTransport_cusp_zpow c n z v).symm
  let e := nativeLocalExtension 0 U (fun _ => 1)
  let b := nativeLocalExtension 1 U (fun _ => 0)
  refine ⟨⟨U,hU⟩,fun _ => Iff.rfl,e,b,
    nativeLocalExtension_holomorphic 0 U hU _ contMDiffOn_const (hcompat 0 1),
    nativeLocalExtension_holomorphic 1 U hU _ contMDiffOn_const (hcompat 1 0),?_,
    nativeLocalExtension_restrict 0 U _ (hcompat 0 1),
    nativeLocalExtension_restrict 1 U _ (hcompat 1 0),
    nativeLocalExtension_covariant 0 U _ (hcompat 0 1),
    nativeLocalExtension_covariant 1 U _ (hcompat 1 0)⟩
  rintro z ⟨g,w,hw,rfl⟩
  change nativeLocalExtension 0 U (fun _ => 1) (g•w)≠0
  rw [nativeLocalExtension_formula 0 U _ (hcompat 0 1) g w hw]
  simpa only [nativeLineTransport,mul_one,zero_mul,add_zero] using nativeAffineMultiplier_nonzero g w

private theorem nativeLocal_covariance_zpow (c : ℂ) (U : Set UpperHalfPlane)
    (g : Center.Native.Γ) (f : UpperHalfPlane → ℂ)
    (hU : ∀ z ∈ U, g•z ∈ U) (hUi : ∀ z ∈ U, g⁻¹•z ∈ U)
    (hf : ∀ z ∈ U, f (g•z)=nativeLineTransport c g z (f z))
    (n : ℤ) (z : UpperHalfPlane) (hz : z ∈ U) :
    f (g^n•z)=nativeLineTransport c (g^n) z (f z) := by
  have hfi (z : UpperHalfPlane) (hz : z ∈ U) :
      f (g⁻¹•z)=nativeLineTransport c g⁻¹ z (f z) := by
    have he := hf (g⁻¹•z) (hUi z hz)
    rw [smul_inv_smul] at he
    rw [he]
    simpa only [inv_mul_cancel,smul_inv_smul,nativeLineTransport_one] using
      nativeLineTransport_mul c g⁻¹ g (g⁻¹•z) (f (g⁻¹•z))
  induction n using Int.induction_on generalizing z with
  | zero => simp only [zpow_zero,one_smul,nativeLineTransport_one]
  | succ n ih =>
    rw [zpow_add,zpow_one,mul_smul,ih (g•z) (hU z hz),hf z hz,nativeLineTransport_mul]
  | pred n ih =>
    rw [zpow_sub,zpow_one,mul_smul,ih (g⁻¹•z) (hUi z hz),hfi z hz,nativeLineTransport_mul]

private theorem nativeEllipticCoordinate_holomorphic (p : UpperHalfPlane) :
    Hol baseAtlas.charts complexCharts (nativeEllipticCoordinate p) :=
  (UpperHalfPlane.contMDiff_coe.sub contMDiff_const).div₀
    (UpperHalfPlane.contMDiff_coe.sub contMDiff_const) (triangleCornerCoordinate_denominator_ne p)

private theorem nativeElliptic_saturated_sections (p : UpperHalfPlane) (g : Center.Native.Γ)
    (m r : ℕ) (hm : 0 < m) (hr : r < m) (hgm : g^m=1) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    (hchar : nativeAffineMultiplier g p=ζ^r)
    (hstab : MulAction.stabilizer Center.Native.Γ p=Subgroup.zpowers g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ e b : ℂ → ℂ,
      AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℂ b (Metric.ball 0 ρ) ∧
      e 0=1 ∧ (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
      ∃ E B : UpperHalfPlane → ℂ,
        let U : Set UpperHalfPlane := {z | ‖nativeEllipticCoordinate p z‖ < ρ}
        HolOn baseAtlas.charts complexCharts E (nativeOrbitSaturation U) ∧
        HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation U) ∧
        (∀ z ∈ U, E z=nativeEllipticCoordinate p z^r*e (nativeEllipticCoordinate p z)) ∧
        (∀ z ∈ U, B z=b (nativeEllipticCoordinate p z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → E (g•z)=nativeLineTransport 0 g z (E z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → B (g•z)=nativeLineTransport 1 g z (B z)) ∧
        (∀ z ∈ nativeOrbitSaturation U, nativeCoarseCoordinate z ≠ nativeCoarseCoordinate p → E z ≠ 0) := by
  obtain ⟨V,hV,hreturn⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Center.Native.Γ p
  have hnear : ∀ᶠ w in 𝓝 (0:ℂ), nativeEllipticInverse p w ∈ V := by
    have hc := (nativeEllipticInverse_holomorphic p).contMDiffAt
      (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))
    exact hc.continuousAt.preimage_mem_nhds (by simpa only [nativeEllipticInverse_zero] using hV)
  obtain ⟨δ,hδ,hδV⟩ := Metric.eventually_nhds_iff.mp hnear
  let R := min δ 1
  have hR : 0 < R := lt_min hδ zero_lt_one
  obtain ⟨ρ,hρ,hρR,e,b,he,hb,he0,hen,hecov,hbcov,_⟩ :=
    nativeElliptic_local_sections p g m r hm hr hgm ζ hζ hrot hchar R hR (min_le_right _ _)
  let U : Set UpperHalfPlane := {z | ‖nativeEllipticCoordinate p z‖ < ρ}
  have hc := nativeEllipticCoordinate_holomorphic p
  have hU : IsOpen U := isOpen_lt hc.continuous.norm continuous_const
  have hUV : U ⊆ V := by
    intro z hz
    have hw : dist (nativeEllipticCoordinate p z) 0 < δ := by
      simpa only [dist_zero_right] using (hz.trans_le hρR).trans_le (min_le_left _ _)
    simpa only [nativeEllipticInverse_left] using hδV hw
  have hnorm := hζ.norm'_eq_one hm.ne'
  have hgU (z : UpperHalfPlane) (hz : z ∈ U) : g•z ∈ U := by
    change ‖nativeEllipticCoordinate p (g•z)‖ < ρ
    simpa only [hrot,norm_mul,hnorm,one_mul] using (show ‖nativeEllipticCoordinate p z‖ < ρ from hz)
  have hgiU (z : UpperHalfPlane) (hz : z ∈ U) : g⁻¹•z ∈ U := by
    have hh := congrArg norm (hrot (g⁻¹•z))
    simp only [smul_inv_smul,norm_mul,hnorm,one_mul] at hh
    change ‖nativeEllipticCoordinate p (g⁻¹•z)‖ < ρ
    rw [← hh]
    exact hz
  let f : UpperHalfPlane → ℂ := fun z => nativeEllipticCoordinate p z^r*e (nativeEllipticCoordinate p z)
  let a : UpperHalfPlane → ℂ := fun z => b (nativeEllipticCoordinate p z)
  have hfhol : HolOn baseAtlas.charts complexCharts f U := by
    intro z hz
    exact ((hc z).pow r |>.mul ((he _ (by simpa using (show ‖nativeEllipticCoordinate p z‖ < ρ from hz))).contDiffAt.contMDiffAt.comp z (hc z))).contMDiffWithinAt
  have hahol : HolOn baseAtlas.charts complexCharts a U := by
    intro z hz
    exact ((hb _ (by simpa using (show ‖nativeEllipticCoordinate p z‖ < ρ from hz))).contDiffAt.contMDiffAt.comp z (hc z)).contMDiffWithinAt
  have hfg (z : UpperHalfPlane) (hz : z ∈ U) : f (g•z)=nativeLineTransport 0 g z (f z) := by
    have hh := hecov (nativeEllipticCoordinate p z) (by simpa using (show ‖nativeEllipticCoordinate p z‖ < ρ from hz))
    simpa only [f,hrot,nativeEllipticInverse_left,nativeLineTransport,zero_mul,add_zero] using hh
  have hag (z : UpperHalfPlane) (hz : z ∈ U) : a (g•z)=nativeLineTransport 1 g z (a z) := by
    have hh := hbcov (nativeEllipticCoordinate p z) (by simpa using (show ‖nativeEllipticCoordinate p z‖ < ρ from hz))
    simpa only [a,hrot,nativeEllipticInverse_left,nativeLineTransport,one_mul] using hh
  have hcompat (c : ℂ) (F : UpperHalfPlane → ℂ)
      (hF : ∀ z ∈ U, F (g•z)=nativeLineTransport c g z (F z)) :
      ∀ k : Center.Native.Γ, ∀ z ∈ U, k•z ∈ U → F (k•z)=nativeLineTransport c k z (F z) := by
    intro k z hz hkz
    have hk : k ∈ MulAction.stabilizer Center.Native.Γ p :=
      hreturn k ⟨k•z,⟨z,hUV hz,rfl⟩,hUV hkz⟩
    rw [hstab] at hk
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
    exact nativeLocal_covariance_zpow c U g F hgU hgiU hF n z hz
  let E := nativeLocalExtension 0 U f
  let B := nativeLocalExtension 1 U a
  refine ⟨ρ,hρ,hρR.trans (min_le_right _ _),e,b,he,hb,he0,hen,E,B,
    nativeLocalExtension_holomorphic 0 U hU f hfhol (hcompat 0 f hfg),
    nativeLocalExtension_holomorphic 1 U hU a hahol (hcompat 1 a hag),
    nativeLocalExtension_restrict 0 U f (hcompat 0 f hfg),
    nativeLocalExtension_restrict 1 U a (hcompat 1 a hag),
    nativeLocalExtension_covariant 0 U f (hcompat 0 f hfg),
    nativeLocalExtension_covariant 1 U a (hcompat 1 a hag),?_⟩
  rintro z ⟨k,w,hw,rfl⟩ hne
  change nativeLocalExtension 0 U f (k•w) ≠ 0
  rw [nativeLocalExtension_formula 0 U f (hcompat 0 f hfg) k w hw]
  simp only [nativeLineTransport,zero_mul,add_zero]
  apply mul_ne_zero (nativeAffineMultiplier_nonzero k w)
  apply mul_ne_zero _ (hen _ (by simpa using (show ‖nativeEllipticCoordinate p w‖ < ρ from hw)))
  apply pow_ne_zero
  intro heq
  have hw0 : nativeEllipticCoordinate p w=nativeEllipticCoordinate p p := by
    simpa only [nativeEllipticCoordinate_eq,triangleCornerCoordinate_center] using heq
  have hwp : w=p := (triangleCornerCoordinate_injective p one_ne_zero)
    (by simpa only [← nativeEllipticCoordinate_eq] using hw0)
  exact hne ((nativeCoarseCoordinate_invariant k w).trans (congrArg nativeCoarseCoordinate hwp))

private theorem nativeElliptic_coarse_germ (p : UpperHalfPlane) (m : ℕ)
    (hp : (p=nativeFirstPoint ∧ m=3) ∨ (p=nativeSecondPoint ∧ m=4)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ deriv A 0 ≠ 0 ∧ A 0=nativeCoarseCoordinate p ∧
      nativeCoarseCoordinate =ᶠ[𝓝 p] fun z => A (nativeEllipticCoordinate p z^m) := by
  have hfront : p ∈ frontier (nativeTriangle.chamber : Set UpperHalfPlane) := by
    rw [nativeTriangle.edge_boundary]
    rcases hp with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨(triangle_vertex_properties nativeTriangle).1.1,0,
        (triangle_vertex_properties nativeTriangle).1.2.1⟩
    · exact ⟨(triangle_vertex_properties nativeTriangle).2.1,1,
        (triangle_vertex_properties nativeTriangle).2.2.1⟩
  obtain ⟨k,hk,hk1,hk2,_,u,hu,A,hA,hAd,hH⟩ := trianglePlaneLift_boundary_germ nativeTriangle p hfront
  have hkm : k=m := by
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hk1 rfl
    · exact hk2 rfl
  subst k
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let C : ℂ → ℂ := fun w => A (u^m*w)
  have hC : AnalyticAt ℂ C 0 := by
    have hA' : AnalyticAt ℂ A (u^m*(0:ℂ)) := by simpa only [mul_zero] using hA
    exact hA'.comp (analyticAt_const.mul analyticAt_id : AnalyticAt ℂ (fun w : ℂ => u^m*w) 0)
  have hCd : deriv C 0 ≠ 0 := by
    have hAd' : HasDerivAt A (deriv A 0) (u^m*id (0:ℂ)) := by
      simpa only [id_eq,mul_zero] using hA.differentiableAt.hasDerivAt
    have hd := hAd'.comp (0:ℂ) ((hasDerivAt_id (0:ℂ)).const_mul (u^m))
    simp only [mul_one] at hd
    exact hd.deriv.symm ▸ mul_ne_zero hAd (pow_ne_zero m hu0)
  have hCeq : nativeCoarseCoordinate =ᶠ[𝓝 p] fun z => C (nativeEllipticCoordinate p z^m) := by
    filter_upwards [hH] with z hz
    change triangleCoordinate nativeTriangle z = _
    rw [triangleCoordinate_eq,hz,triangleCornerCoordinate_factor,← nativeEllipticCoordinate_eq,mul_pow]
  refine ⟨C,hC,hCd,?_,hCeq⟩
  have h0 := hCeq.eq_of_nhds
  simpa only [nativeEllipticCoordinate_eq,triangleCornerCoordinate_center,zero_pow hk.ne'] using h0.symm

private theorem nativeElliptic_coarse_factor (p : UpperHalfPlane) (m r : ℕ) (hm : 0 < m)
    (ρ : ℝ) (hρ : 0 < ρ) (e f : UpperHalfPlane → ℂ) (F : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 (ρ^m)))
    (hfactor : f =ᶠ[𝓝 p] fun z => nativeEllipticCoordinate p z^r*e z*F (nativeEllipticCoordinate p z^m))
    (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) (hAd : deriv A 0 ≠ 0)
    (hA0 : A 0=nativeCoarseCoordinate p)
    (hH : nativeCoarseCoordinate =ᶠ[𝓝 p] fun z => A (nativeEllipticCoordinate p z^m)) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (nativeCoarseCoordinate p) ∧
      f =ᶠ[𝓝 p] fun z => nativeEllipticCoordinate p z^r*e z*K (nativeCoarseCoordinate z) := by
  let B := hA.hasStrictDerivAt.localInverse A (deriv A 0) 0 hAd
  have hB : AnalyticAt ℂ B (A 0) := hA.analyticAt_localInverse hAd
  have hB0 : B (A 0)=0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hFB : AnalyticAt ℂ (F ∘ B) (A 0) := by
    apply AnalyticAt.comp _ hB
    rw [hB0]
    exact hF 0 (Metric.mem_ball_self (pow_pos hρ m))
  refine ⟨F ∘ B,hA0 ▸ hFB,?_⟩
  have hc : Tendsto (fun z : UpperHalfPlane => nativeEllipticCoordinate p z^m) (𝓝 p) (𝓝 (0:ℂ)) := by
    have hh := ((nativeEllipticCoordinate_holomorphic p).continuous.pow m).continuousAt.tendsto (x := p)
    have h0 : nativeEllipticCoordinate p p=0 := by simp [nativeEllipticCoordinate]
    convert hh using 1 <;> try simp only [Pi.pow_apply,h0,zero_pow hm.ne']
    funext z
    simp only [Pi.pow_apply]
  have hi : ∀ᶠ z in 𝓝 p, B (A (nativeEllipticCoordinate p z^m))=nativeEllipticCoordinate p z^m :=
    hc.eventually (HasStrictDerivAt.eventually_left_inverse hA.hasStrictDerivAt hAd)
  filter_upwards [hfactor,hH,hi] with z hz hHz hiz
  simpa only [Function.comp_apply,hHz,hiz] using hz

private theorem nativeCusp_coarse_germ :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ AnalyticAt ℂ B 0 ∧ A 0=0 ∧ B 0=0 ∧
      ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im →
        (nativeCoarseCoordinate z)⁻¹=A (cuspExponential z) ∧
        B ((nativeCoarseCoordinate z)⁻¹)=cuspExponential z := by
  obtain ⟨ε,Y,hε,_,u,hu,hu0,hHu⟩ := triangleCoordinate_primitive_pole nativeTriangle
  let A : ℂ → ℂ := fun q => q*u q
  have hA : AnalyticAt ℂ A 0 := analyticAt_id.mul (hu 0 (Metric.mem_ball_self hε))
  have hA0 : A 0=0 := by simp [A]
  have hAd : deriv A 0 ≠ 0 := by
    have hd := (hasDerivAt_id (0:ℂ)).mul (hu 0 (Metric.mem_ball_self hε)).differentiableAt.hasDerivAt
    have hd' : deriv A 0=u 0 := by simpa only [A,Pi.mul_def,id_eq,one_mul,zero_mul,add_zero] using hd.deriv
    rwa [hd']
  let B := hA.hasStrictDerivAt.localInverse A (deriv A 0) 0 hAd
  have hB : AnalyticAt ℂ B 0 := by simpa only [hA0] using hA.analyticAt_localInverse hAd
  have hB0 : B 0=0 := by
    have hh : B (A 0)=0 := HasStrictFDerivAt.localInverse_apply_image ..
    simpa only [hA0] using hh
  have hBA : ∀ᶠ q in 𝓝 (0:ℂ), B (A q)=q :=
    HasStrictDerivAt.eventually_left_inverse hA.hasStrictDerivAt hAd
  obtain ⟨δ,hδ,hδBA⟩ := Metric.eventually_nhds_iff.mp hBA
  obtain ⟨Z,_,hZ⟩ := triangleCusp_exponential_small nativeTriangle hδ
  refine ⟨A,B,hA,hB,hA0,hB0,max Y Z,fun z hz => ?_⟩
  have he : (nativeCoarseCoordinate z)⁻¹=A (cuspExponential z) :=
    (hHu z ((le_max_left _ _).trans_lt hz)).2
  refine ⟨he,?_⟩
  rw [he]
  apply hδBA
  rw [dist_zero_right]
  change ‖triangleCuspExponential nativeTriangle z‖ < δ
  exact hZ z ((le_max_right _ _).trans_lt hz)

private theorem nativeCusp_coarse_regular (f : UpperHalfPlane → ℂ) (hf : CuspRegular f) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ ∃ Y : ℝ, ∀ z,
      Y < (cuspParameter z).im → f z=K ((nativeCoarseCoordinate z)⁻¹) := by
  obtain ⟨ε,Y,hε,m,hm,he⟩ := hf
  obtain ⟨A,B,_,hB,_,hB0,Z,hAB⟩ := nativeCusp_coarse_germ
  refine ⟨m ∘ B,?_,max Y Z,fun z hz => ?_⟩
  · apply AnalyticAt.comp _ hB
    rw [hB0]
    exact hm 0 (Metric.mem_ball_self hε)
  · simpa only [Function.comp_apply,(hAB z ((le_max_right _ _).trans_lt hz)).2] using
      (he z ((le_max_left _ _).trans_lt hz)).2

private theorem nativeRegular_coarse_factor (p : UpperHalfPlane)
    (hp0 : nativeCoarseCoordinate p ≠ 0) (hp1 : nativeCoarseCoordinate p ≠ 1)
    (f : UpperHalfPlane → ℂ) (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 f p) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (nativeCoarseCoordinate p) ∧
      f =ᶠ[𝓝 p] K ∘ nativeCoarseCoordinate := by
  let H : ℂ → ℂ := nativeCoarseCoordinate ∘ UpperHalfPlane.ofComplex
  let F : ℂ → ℂ := f ∘ UpperHalfPlane.ofComplex
  have hH : AnalyticAt ℂ H (p:ℂ) := liftGerm_contDiffAt_analytic
    (UpperHalfPlane.contMDiffAt_iff.mp (nativeCoarseCoordinate_holomorphic p))
  have hHd : deriv H (p:ℂ) ≠ 0 := by
    have hd := trianglePlaneLift_deriv_ne_zero nativeTriangle p
      (by simpa only [nativeCoarseCoordinate,triangleCoordinate_eq] using hp0)
      (by simpa only [nativeCoarseCoordinate,triangleCoordinate_eq] using hp1)
    simpa only [H,nativeCoarseCoordinate,triangleCoordinate_eq] using hd
  have hF : AnalyticAt ℂ F (p:ℂ) := liftGerm_contDiffAt_analytic (UpperHalfPlane.contMDiffAt_iff.mp hf)
  let B := hH.hasStrictDerivAt.localInverse H (deriv H (p:ℂ)) (p:ℂ) hHd
  have hB : AnalyticAt ℂ B (H p) := hH.analyticAt_localInverse hHd
  have hB0 : B (H p)=p := HasStrictFDerivAt.localInverse_apply_image ..
  have hK : AnalyticAt ℂ (F ∘ B) (H p) := by
    apply AnalyticAt.comp _ hB
    rwa [hB0]
  refine ⟨F ∘ B,by simpa only [H,Function.comp_apply,UpperHalfPlane.ofComplex_apply] using hK,?_⟩
  have hi := (UpperHalfPlane.continuous_coe.continuousAt (x := p)).tendsto.eventually
    (HasStrictDerivAt.eventually_left_inverse hH.hasStrictDerivAt hHd)
  filter_upwards [hi] with z hz
  change f z=F (B (nativeCoarseCoordinate z))
  have hh : H (z:ℂ)=nativeCoarseCoordinate z := by simp only [H,Function.comp_apply,UpperHalfPlane.ofComplex_apply]
  rw [← hh]
  dsimp only [B]
  rw [hz]
  exact (congrArg f (UpperHalfPlane.ofComplex_apply z)).symm

private theorem nativeCoarseCoordinate_surjective : Surjective nativeCoarseCoordinate := by
  intro w
  obtain ⟨q,hq⟩ := (trianglePlaneEquiv nativeTriangle).surjective w
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective q
  refine ⟨z,?_⟩
  simpa only [nativeCoarseCoordinate,triangleCoordinate_eq,trianglePlaneLift,triangleOrbit] using hq

private theorem nativeCoarseCoordinate_open : IsOpenMap nativeCoarseCoordinate := by
  have hh := (trianglePlaneHomeomorph nativeTriangle).isOpenMap.comp
    (MulAction.isOpenQuotientMap_quotientMk (Γ := Center.Native.Γ) (T := UpperHalfPlane)).isOpenMap
  exact hh

private theorem nativeCoarseCoordinate_saturation (U : Set UpperHalfPlane) :
    nativeCoarseCoordinate ⁻¹' (nativeCoarseCoordinate '' U)=nativeOrbitSaturation U := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z w).mp he.symm)
    exact ⟨g,w,hw,hg⟩
  · rintro ⟨g,w,hw,rfl⟩
    exact ⟨w,hw,(nativeCoarseCoordinate_invariant g w).symm⟩

private theorem nativeFrameCoefficient_unique (U : TopologicalSpace.Opens RiemannSphere)
    (e : UpperHalfPlane → ℂ)
    (he : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      nativeCoarseCoordinate z ≠ 0 → nativeCoarseCoordinate z ≠ 1 → e z ≠ 0)
    (a b : RiemannSphere → ℂ)
    (ha : HolOn sphereAtlas.charts complexCharts a U)
    (hb : HolOn sphereAtlas.charts complexCharts b U)
    (hab : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      a (nativeCoarseCoordinate z)*e z=b (nativeCoarseCoordinate z)*e z) : EqOn a b U := by
  have hplane : Dense (({0,1}:Set ℂ)ᶜ) := by
    simpa only [compl_eq_univ_sdiff] using dense_univ.sdiff_finite (Set.toFinite ({0,1}:Set ℂ))
  let S : Set RiemannSphere := ((↑) : ℂ → RiemannSphere) '' ({0,1}:Set ℂ)ᶜ
  have hS : Dense S := OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe hplane
  have hSU : Dense ((Subtype.val : U → RiemannSphere) ⁻¹' S) :=
    hS.preimage U.isOpen.isOpenMap_subtype_val
  have hac : Continuous (fun x : U => a x.val) := ha.continuousOn.domRestrict
  have hbc : Continuous (fun x : U => b x.val) := hb.continuousOn.domRestrict
  have heq : (fun x : U => a x.val)=(fun x : U => b x.val) := by
    apply Continuous.ext_on hSU hac hbc
    rintro x ⟨w,hw,hwx⟩
    obtain ⟨z,hz⟩ := nativeCoarseCoordinate_surjective w
    have hzU : (nativeCoarseCoordinate z : RiemannSphere) ∈ U := by rw [hz,hwx]; exact x.property
    have hz0 : nativeCoarseCoordinate z ≠ 0 := by
      rw [hz]
      exact fun h => hw (by simp [h])
    have hz1 : nativeCoarseCoordinate z ≠ 1 := by
      rw [hz]
      exact fun h => hw (by simp [h])
    have hh := mul_right_cancel₀ (he z hzU hz0 hz1) (hab z hzU)
    simpa only [hz,hwx] using hh
  intro x hx
  exact congrFun heq ⟨x,hx⟩

private theorem nativeFrameCoefficient_glue (U : TopologicalSpace.Opens RiemannSphere)
    (e f : UpperHalfPlane → ℂ)
    (he : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      nativeCoarseCoordinate z ≠ 0 → nativeCoarseCoordinate z ≠ 1 → e z ≠ 0)
    (hloc : ∀ x ∈ U, ∃ V : TopologicalSpace.Opens RiemannSphere, x ∈ V ∧ V ≤ U ∧
      ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k V ∧
        ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
          f z=k (nativeCoarseCoordinate z)*e z) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k U ∧
      (∀ x, x ∉ U → k x=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
        f z=k (nativeCoarseCoordinate z)*e z) ∧
      (∀ h : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts h U →
        (∀ x, x ∉ U → h x=0) →
        (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
          f z=h (nativeCoarseCoordinate z)*e z) → h=k) := by
  classical
  choose V hxV hVU K hK hfactor using hloc
  let k : RiemannSphere → ℂ := fun x => if hx : x ∈ U then K x hx x else 0
  have hagree (x : RiemannSphere) (hx : x ∈ U) : EqOn k (K x hx) (V x hx) := by
    intro y hy
    have hyU : y ∈ U := hVU x hx hy
    dsimp only [k]
    rw [dif_pos hyU]
    have huniq := nativeFrameCoefficient_unique (V y hyU ⊓ V x hx) e
      (fun z hz => he z (hVU y hyU hz.1)) (K y hyU) (K x hx)
      ((hK y hyU).mono Set.inter_subset_left) ((hK x hx).mono Set.inter_subset_right)
      (fun z hz => (hfactor y hyU z hz.1).symm.trans (hfactor x hx z hz.2))
    exact huniq ⟨hxV y hyU,hy⟩
  have hk : HolOn sphereAtlas.charts complexCharts k U := by
    intro x hx
    have hh := (hK x hx).contMDiffAt ((V x hx).isOpen.mem_nhds (hxV x hx))
    apply ContMDiffAt.contMDiffWithinAt
    apply hh.congr_of_eventuallyEq
    exact Filter.eventually_of_mem ((V x hx).isOpen.mem_nhds (hxV x hx))
      (fun y hy => hagree x hx hy)
  have hout (x : RiemannSphere) (hx : x ∉ U) : k x=0 := by simp only [k,dif_neg hx]
  have hf (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ U) :
      f z=k (nativeCoarseCoordinate z)*e z := by
    dsimp only [k]
    rw [dif_pos hz]
    exact hfactor _ hz z (hxV _ hz)
  refine ⟨k,hk,hout,hf,?_⟩
  intro h hh hho hhe
  have heq := nativeFrameCoefficient_unique U e he h k hh hk (fun z hz => (hhe z hz).symm.trans (hf z hz))
  funext x
  by_cases hx : x ∈ U
  · exact heq hx
  · rw [hho x hx,hout x hx]

private theorem nativeFirst_local_sections :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ e b : ℂ → ℂ,
      AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℂ b (Metric.ball 0 ρ) ∧
      e 0=1 ∧ (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
      ∃ E B : UpperHalfPlane → ℂ,
        let U : Set UpperHalfPlane := {z | ‖nativeEllipticCoordinate nativeFirstPoint z‖ < ρ}
        HolOn baseAtlas.charts complexCharts E (nativeOrbitSaturation U) ∧
        HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation U) ∧
        (∀ z ∈ U, E z=nativeEllipticCoordinate nativeFirstPoint z^2*e (nativeEllipticCoordinate nativeFirstPoint z)) ∧
        (∀ z ∈ U, B z=b (nativeEllipticCoordinate nativeFirstPoint z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → E (g•z)=nativeLineTransport 0 g z (E z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → B (g•z)=nativeLineTransport 1 g z (B z)) ∧
        (∀ z ∈ nativeOrbitSaturation U, nativeCoarseCoordinate z ≠ nativeCoarseCoordinate nativeFirstPoint → E z ≠ 0) := by
  exact nativeElliptic_saturated_sections nativeFirstPoint Center.Native.a₁ 3 2 (by norm_num) (by norm_num)
    Center.Native.a₁_pow_three (Complex.exp (2*Real.pi*Complex.I/3)) (Complex.isPrimitiveRoot_exp 3 (by norm_num))
    nativeEllipticCoordinate_first (nativeElliptic_local_characters.1) nativeTriangle_first_stabilizer

private theorem nativeSecond_local_sections :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ e b : ℂ → ℂ,
      AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ AnalyticOnNhd ℂ b (Metric.ball 0 ρ) ∧
      e 0=1 ∧ (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
      ∃ E B : UpperHalfPlane → ℂ,
        let U : Set UpperHalfPlane := {z | ‖nativeEllipticCoordinate nativeSecondPoint z‖ < ρ}
        HolOn baseAtlas.charts complexCharts E (nativeOrbitSaturation U) ∧
        HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation U) ∧
        (∀ z ∈ U, E z=nativeEllipticCoordinate nativeSecondPoint z^1*e (nativeEllipticCoordinate nativeSecondPoint z)) ∧
        (∀ z ∈ U, B z=b (nativeEllipticCoordinate nativeSecondPoint z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → E (g•z)=nativeLineTransport 0 g z (E z)) ∧
        (∀ g z, z ∈ nativeOrbitSaturation U → B (g•z)=nativeLineTransport 1 g z (B z)) ∧
        (∀ z ∈ nativeOrbitSaturation U, nativeCoarseCoordinate z ≠ nativeCoarseCoordinate nativeSecondPoint → E z ≠ 0) := by
  exact nativeElliptic_saturated_sections nativeSecondPoint Center.Native.a₂ 4 1 (by norm_num) (by norm_num)
    Center.Native.a₂_pow_four (Complex.I) (Complex.isPrimitiveRoot_I)
    nativeEllipticCoordinate_second (by simpa only [pow_one] using nativeElliptic_local_characters.2) nativeTriangle_second_stabilizer

private theorem nativeElliptic_subdisc_descent (p : UpperHalfPlane) (g : Center.Native.Γ)
    (m r : ℕ) (hm : 0 < m) (hr : r < m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (hchar : nativeAffineMultiplier g p=ζ^r) (ρ R : ℝ) (hR : 0 < R) (hRρ : R ≤ ρ)
    (e f : ℂ → ℂ) (he : AnalyticOnNhd ℂ e (Metric.ball 0 ρ))
    (hen : ∀ w ∈ Metric.ball 0 ρ, e w ≠ 0)
    (hecov : ∀ w ∈ Metric.ball 0 ρ,
      (ζ*w)^r*e (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*(w^r*e w))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hfcov : ∀ w ∈ Metric.ball 0 R,
      f (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*f w) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 (R^m)) ∧
      ∀ w ∈ Metric.ball 0 R, f w=w^r*e w*F (w^m) := by
  have hnorm := hζ.norm'_eq_one hm.ne'
  have heR := he.mono (Metric.ball_subset_ball hRρ)
  have hnR (w : ℂ) (hw : w ∈ Metric.ball 0 R) : e w ≠ 0 := hen w (Metric.ball_subset_ball hRρ hw)
  have hrot (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ζ*w ∈ Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_mul,hnorm,one_mul] using hw
  have hunit (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      nativeAffineMultiplier g (nativeEllipticInverse p w)*e w=ζ^r*e (ζ*w) := by
    by_cases hw0 : w=0
    · simp only [hw0,nativeEllipticInverse_zero,hchar,mul_zero]
    · have hh := hecov w (Metric.ball_subset_ball hRρ hw)
      rw [mul_pow] at hh
      apply mul_left_cancel₀ (pow_ne_zero r hw0)
      linear_combination hh.symm
  have hdiv : AnalyticOnNhd ℂ (fun w => f w/e w) (Metric.ball 0 R) := by
    intro w hw
    exact (hf w hw).div (heR w hw) (hnR w hw)
  have hdivcov (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      f (ζ*w)/e (ζ*w)=ζ^r*(f w/e w) := by
    rw [hfcov w hw,← mul_div_assoc]
    apply (div_eq_div_iff (hnR _ (hrot w hw)) (hnR w hw)).mpr
    linear_combination f w*hunit w hw
  obtain ⟨F,hF,hFe⟩ := cyclic_character_descent m r hm hr ζ hζ R hR _ hdiv hdivcov
  refine ⟨F,hF,fun w hw => ?_⟩
  have hh := (div_eq_iff (hnR w hw)).mp (hFe w hw)
  linear_combination hh

private theorem nativeCusp_exponential_surjective (Y : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Metric.ball (0:ℂ) ε, q ≠ 0 →
      ∃ z : UpperHalfPlane, Y < (cuspParameter z).im ∧ cuspExponential z=q := by
  have hc : 0 < (1/(2*Real.pi):ℝ) := by positivity
  obtain ⟨ε,hε,hheight⟩ := RiemannBoundary.exists_logHalfStrip_height_radius 0 (max Y 1) hc
  refine ⟨ε,hε,fun q hq hq0 => ?_⟩
  let s := RiemannBoundary.logHalfStrip 0 (1/(2*Real.pi)) q
  have hs : max Y 1 < s.im := hheight q hq hq0
  have hs0 : 0 < s.im := lt_of_lt_of_le zero_lt_one (le_max_right _ _) |>.trans hs
  let z := nativeCuspHomeomorph.symm ⟨s,hs0⟩
  have hsz : cuspParameter z=s := by
    change (nativeCuspHomeomorph (nativeCuspHomeomorph.symm ⟨s,hs0⟩) : ℂ)=s
    rw [nativeCuspHomeomorph.apply_symm_apply]
  refine ⟨z,by rw [hsz]; exact (le_max_left _ _).trans_lt hs,?_⟩
  rw [cuspExponential,hsz]
  have hexp : 2*Real.pi*Complex.I*s=Complex.log q := by
    dsimp only [s,RiemannBoundary.logHalfStrip]
    push_cast
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination -(Complex.log q)*Complex.I_sq
  rw [hexp,Complex.exp_log hq0]


private theorem nativeCusp_sphere_neighborhood (Y : ℝ) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧
      ∀ z : UpperHalfPlane, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
        ∃ w : UpperHalfPlane, Y < (cuspParameter w).im ∧
          nativeCoarseCoordinate w=nativeCoarseCoordinate z := by
  obtain ⟨ε,Z,hε,_,u,hu,hu0,hHu⟩ := triangleCoordinate_primitive_pole nativeTriangle
  let A : ℂ → ℂ := fun q => q*u q
  have hA : AnalyticAt ℂ A 0 := analyticAt_id.mul (hu 0 (Metric.mem_ball_self hε))
  have hA0 : A 0=0 := by simp [A]
  have hAd : deriv A 0 ≠ 0 := by
    have hd := (hasDerivAt_id (0:ℂ)).mul (hu 0 (Metric.mem_ball_self hε)).differentiableAt.hasDerivAt
    have hd' : deriv A 0=u 0 := by simpa only [A,Pi.mul_def,id_eq,one_mul,zero_mul,add_zero] using hd.deriv
    rwa [hd']
  obtain ⟨δ,hδ,hδsurj⟩ := nativeCusp_exponential_surjective (max Y Z)
  have himage : A '' Metric.ball 0 δ ∈ 𝓝 (0:ℂ) := by
    have hm : Filter.map A (𝓝 (0:ℂ))=𝓝 (0:ℂ) := by
      simpa only [hA0] using hA.hasStrictDerivAt.map_nhds_eq hAd
    rw [← hm]
    exact Filter.mem_map.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds (0:ℂ) hδ)
      (fun q hq => ⟨q,hq,rfl⟩))
  obtain ⟨W,hWA,hWo,hW0⟩ := mem_nhds_iff.mp himage
  let V : TopologicalSpace.Opens RiemannSphere :=
    ⟨RiemannSphere.infinityParametrization '' W,
      RiemannSphere.standardCharts.right_isOpenEmbedding.isOpenMap W hWo⟩
  refine ⟨V,⟨0,hW0,RiemannSphere.infinityParametrization_zero⟩,?_⟩
  intro z hz
  obtain ⟨a,ha,haz⟩ := hz
  obtain ⟨q,hq,rfl⟩ := hWA ha
  have hq0 : q ≠ 0 := by
    intro hq0
    rw [hq0,hA0,RiemannSphere.infinityParametrization_zero] at haz
    exact OnePoint.coe_ne_infty _ haz.symm
  obtain ⟨w,hw,hwq⟩ := hδsurj q hq hq0
  refine ⟨w,(le_max_left _ _).trans_lt hw,?_⟩
  have hwa : (nativeCoarseCoordinate w)⁻¹=A q := by
    rw [← hwq]
    exact (hHu w ((le_max_right _ _).trans_lt hw)).2
  have ha0 : A q ≠ 0 := by
    intro ha0
    rw [ha0,RiemannSphere.infinityParametrization_zero] at haz
    exact OnePoint.coe_ne_infty _ haz.symm
  rw [RiemannSphere.infinityParametrization_of_ne ha0] at haz
  have hzA : (A q)⁻¹=nativeCoarseCoordinate z := OnePoint.coe_injective haz
  rw [← hzA,← hwa,inv_inv]

private theorem nativeCoarseCoordinate_high_cusp (V : Set RiemannSphere)
    (hV : V ∈ 𝓝 OnePoint.infty) :
    ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im →
      (nativeCoarseCoordinate z : RiemannSphere) ∈ V := by
  obtain ⟨A,B,hA,_,hA0,hB0,Z,hAB⟩ := nativeCusp_coarse_germ
  have hc : ContinuousAt (RiemannSphere.infinityParametrization ∘ A) 0 :=
    RiemannSphere.infinityParametrization_continuous.continuousAt.comp hA.continuousAt
  have hnear : ∀ᶠ q in 𝓝 (0:ℂ), RiemannSphere.infinityParametrization (A q) ∈ V := by
    apply hc.preimage_mem_nhds
    simpa only [Function.comp_apply,hA0,RiemannSphere.infinityParametrization_zero] using hV
  obtain ⟨δ,hδ,hδV⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨W,_,hW⟩ := triangleCusp_exponential_small nativeTriangle hδ
  refine ⟨max Z W,fun z hz => ?_⟩
  obtain ⟨hAz,hBz⟩ := hAB z ((le_max_left _ _).trans_lt hz)
  have hH0 : nativeCoarseCoordinate z ≠ 0 := by
    intro h0
    rw [h0,inv_zero,hB0] at hBz
    exact Complex.exp_ne_zero _ hBz.symm
  have hq : dist (cuspExponential z) 0 < δ := by
    rw [dist_zero_right]
    change ‖triangleCuspExponential nativeTriangle z‖ < δ
    exact hW z ((le_max_right _ _).trans_lt hz)
  have hh := hδV hq
  rwa [← hAz,RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hH0),inv_inv] at hh

private def nativeFiniteSphereDomain (U : TopologicalSpace.Opens UpperHalfPlane) :
    TopologicalSpace.Opens RiemannSphere :=
  ⟨((↑) : ℂ → RiemannSphere) '' (nativeCoarseCoordinate '' U),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (nativeCoarseCoordinate_open _ U.isOpen)⟩

private theorem nativeFiniteSphereDomain_preimage (U : TopologicalSpace.Opens UpperHalfPlane)
    (z : UpperHalfPlane) :
    (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeFiniteSphereDomain U ↔ z ∈ nativeOrbitSaturation U := by
  change (nativeCoarseCoordinate z : RiemannSphere) ∈ ((↑) : ℂ → RiemannSphere) '' (nativeCoarseCoordinate '' U) ↔ _
  have he : (nativeCoarseCoordinate z : RiemannSphere) ∈ ((↑) : ℂ → RiemannSphere) '' (nativeCoarseCoordinate '' U) ↔
      nativeCoarseCoordinate z ∈ nativeCoarseCoordinate '' U := by
    constructor
    · rintro ⟨w,hw,he⟩
      exact OnePoint.coe_injective he ▸ hw
    · intro hz
      exact ⟨_,hz,rfl⟩
  rw [he]
  exact Set.ext_iff.mp (nativeCoarseCoordinate_saturation U) z

private theorem nativeFiniteSphereDomain_infty (U : TopologicalSpace.Opens UpperHalfPlane) :
    OnePoint.infty ∉ nativeFiniteSphereDomain U := by
  rintro ⟨w,_,hw⟩
  exact OnePoint.coe_ne_infty _ hw

private def nativeSphereChartFunction (b : Bool) (K : ℂ → ℂ) : RiemannSphere → ℂ :=
  fun x => K ((RiemannSphere.standardCharts.parametrization b).symm x)

private theorem nativeSphereChartFunction_apply (b : Bool) (K : ℂ → ℂ) (z : ℂ) :
    nativeSphereChartFunction b K (RiemannSphere.standardCharts.affineMap b z)=K z := by
  simp only [nativeSphereChartFunction,TwoAffineCharts.parametrization_symm_apply]

private theorem nativeSphereChartFunction_holomorphic (b : Bool) (K : ℂ → ℂ)
    (W : Set ℂ) (_hW : IsOpen W) (hK : AnalyticOnNhd ℂ K W) :
    HolOn sphereAtlas.charts complexCharts (nativeSphereChartFunction b K)
      (RiemannSphere.standardCharts.affineMap b '' W) := by
  have hm : (RiemannSphere.standardCharts.parametrization b).symm ∈
      IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self b)
  have hh := contMDiffOn_of_mem_maximalAtlas hm
  rintro x ⟨z,hz,rfl⟩
  have ht : RiemannSphere.standardCharts.affineMap b z ∈
      (RiemannSphere.standardCharts.parametrization b).target := by
    rw [TwoAffineCharts.parametrization_target]
    exact Set.mem_range_self z
  have hchart := hh.contMDiffAt ((RiemannSphere.standardCharts.parametrization b).open_target.mem_nhds ht)
  apply ContMDiffAt.contMDiffWithinAt
  apply ContMDiffAt.comp _ _ hchart
  rw [TwoAffineCharts.parametrization_symm_apply]
  exact (hK z hz).contDiffAt.contMDiffAt

private theorem nativeFrameFactor_saturation (U W : Set UpperHalfPlane) (hWU : W ⊆ U)
    (e f : UpperHalfPlane → ℂ) (K : ℂ → ℂ)
    (he : ∀ g z, z ∈ U → e (g•z)=nativeLineTransport 0 g z (e z))
    (hf : ∀ g z, z ∈ U → f (g•z)=nativeLineTransport 0 g z (f z))
    (hfactor : ∀ z ∈ W, f z=K (nativeCoarseCoordinate z)*e z) :
    ∀ z ∈ nativeOrbitSaturation W, f z=K (nativeCoarseCoordinate z)*e z := by
  rintro z ⟨g,w,hw,rfl⟩
  rw [he g w (hWU hw),hf g w (hWU hw),nativeCoarseCoordinate_invariant,hfactor w hw]
  simp only [nativeLineTransport,zero_mul,add_zero]
  ring

private theorem nativeFiniteCoefficient_of_germ (U : TopologicalSpace.Opens RiemannSphere)
    (p : UpperHalfPlane) (hp : (nativeCoarseCoordinate p : RiemannSphere) ∈ U)
    (e f : UpperHalfPlane → ℂ)
    (he : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      e (g•z)=nativeLineTransport 0 g z (e z))
    (hf : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (g•z)=nativeLineTransport 0 g z (f z))
    (K : ℂ → ℂ) (hK : AnalyticAt ℂ K (nativeCoarseCoordinate p))
    (hfactor : f =ᶠ[𝓝 p] fun z => K (nativeCoarseCoordinate z)*e z) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, (nativeCoarseCoordinate p : RiemannSphere) ∈ V ∧ V ≤ U ∧
      ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k V ∧
        ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
          f z=k (nativeCoarseCoordinate z)*e z := by
  have hHU : ∀ᶠ z in 𝓝 p, (nativeCoarseCoordinate z : RiemannSphere) ∈ U :=
    (OnePoint.continuous_coe.comp nativeCoarseCoordinate_holomorphic.continuous).continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds hp)
  have hHK : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ K (nativeCoarseCoordinate z) :=
    nativeCoarseCoordinate_holomorphic.continuous.continuousAt.eventually hK.eventually_analyticAt
  obtain ⟨W,hW,hWo,hpW⟩ := mem_nhds_iff.mp (hHU.and (hHK.and hfactor))
  let Wo : TopologicalSpace.Opens UpperHalfPlane := ⟨W,hWo⟩
  let V := nativeFiniteSphereDomain Wo
  have hVU : V ≤ U := by
    rintro x ⟨a,⟨z,hz,rfl⟩,rfl⟩
    exact (hW hz).1
  refine ⟨V,⟨_,⟨p,hpW,rfl⟩,rfl⟩,hVU,nativeSphereChartFunction false K,?_,?_⟩
  · have han : AnalyticOnNhd ℂ K (nativeCoarseCoordinate '' W) := by
      rintro a ⟨z,hz,rfl⟩
      exact (hW hz).2.1
    exact nativeSphereChartFunction_holomorphic false K _ (nativeCoarseCoordinate_open W hWo) han
  · intro z hz
    have hzW : z ∈ nativeOrbitSaturation W := (nativeFiniteSphereDomain_preimage Wo z).mp hz
    have hh := nativeFrameFactor_saturation
      {w | (nativeCoarseCoordinate w : RiemannSphere) ∈ U} W (fun w hw => (hW hw).1)
      e f K he hf (fun w hw => (hW hw).2.2) z hzW
    change f z=nativeSphereChartFunction false K (RiemannSphere.standardCharts.affineMap false (nativeCoarseCoordinate z))*e z
    rw [nativeSphereChartFunction_apply]
    exact hh

private theorem nativeRegular_coefficient_germ (p : UpperHalfPlane)
    (hp0 : nativeCoarseCoordinate p ≠ 0) (hp1 : nativeCoarseCoordinate p ≠ 1)
    (e f : UpperHalfPlane → ℂ) (he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 e p)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 f p) (he0 : e p ≠ 0) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (nativeCoarseCoordinate p) ∧
      f =ᶠ[𝓝 p] fun z => K (nativeCoarseCoordinate z)*e z := by
  obtain ⟨K,hK,hKe⟩ := nativeRegular_coarse_factor p hp0 hp1 (fun z => f z/e z) (hf.div₀ he he0)
  refine ⟨K,hK,?_⟩
  filter_upwards [hKe,he.continuousAt.eventually_ne he0] with z hz hez
  exact (div_eq_iff hez).mp hz

private theorem nativeElliptic_coefficient_germ (p : UpperHalfPlane) (g : Center.Native.Γ)
    (m r : ℕ) (hm : 0 < m) (hr : r < m)
    (hp : (p=nativeFirstPoint ∧ m=3) ∨ (p=nativeSecondPoint ∧ m=4))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m)
    (hrot : ∀ z, nativeEllipticCoordinate p (g•z)=ζ*nativeEllipticCoordinate p z)
    (hchar : nativeAffineMultiplier g p=ζ^r)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (e : ℂ → ℂ) (he : AnalyticOnNhd ℂ e (Metric.ball 0 ρ))
    (hen : ∀ w ∈ Metric.ball 0 ρ, e w ≠ 0)
    (E f : UpperHalfPlane → ℂ)
    (hE : ∀ z, ‖nativeEllipticCoordinate p z‖ < ρ →
      E z=nativeEllipticCoordinate p z^r*e (nativeEllipticCoordinate p z))
    (U : TopologicalSpace.Opens UpperHalfPlane) (hpU : p ∈ U)
    (hf : HolOn baseAtlas.charts complexCharts f U)
    (hEc : ∀ z ∈ U, E (g•z)=nativeLineTransport 0 g z (E z))
    (hfc : ∀ z ∈ U, f (g•z)=nativeLineTransport 0 g z (f z)) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K (nativeCoarseCoordinate p) ∧
      f =ᶠ[𝓝 p] fun z => K (nativeCoarseCoordinate z)*E z := by
  have hnear : ∀ᶠ w in 𝓝 (0:ℂ), nativeEllipticInverse p w ∈ U := by
    have hc := (nativeEllipticInverse_holomorphic p).contMDiffAt
      (Metric.ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1))
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [nativeEllipticInverse_zero] using U.isOpen.mem_nhds hpU
  obtain ⟨δ,hδ,hδU⟩ := Metric.eventually_nhds_iff.mp hnear
  let R := min δ ρ
  have hR : 0 < R := lt_min hδ hρ
  have hRρ : R ≤ ρ := min_le_right _ _
  have hw1 (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ‖w‖ < 1 :=
    (by simpa only [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < R) |>.trans_le (hRρ.trans hρ1)
  have hwU (w : ℂ) (hw : w ∈ Metric.ball 0 R) : nativeEllipticInverse p w ∈ U :=
    hδU ((by simpa only [Metric.mem_ball] using hw : dist w 0 < R).trans_le (min_le_left _ _))
  have hnorm := hζ.norm'_eq_one hm.ne'
  have hζR (w : ℂ) (hw : w ∈ Metric.ball 0 R) : ζ*w ∈ Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_mul,hnorm,one_mul] using hw
  have hEE (w : ℂ) (hw : w ∈ Metric.ball 0 R) : E (nativeEllipticInverse p w)=w^r*e w := by
    rw [hE _ (by rw [nativeEllipticInverse_right p (hw1 w hw)]; exact
      (by simpa only [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < R).trans_le hRρ),
      nativeEllipticInverse_right p (hw1 w hw)]
  have hecov (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      (ζ*w)^r*e (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*(w^r*e w) := by
    have hh := hEc _ (hwU w hw)
    rw [← nativeEllipticInverse_rotation p g ζ hnorm hrot (hw1 w hw)] at hh
    simpa only [hEE w hw,hEE (ζ*w) (hζR w hw),nativeLineTransport,zero_mul,add_zero] using hh
  let F : ℂ → ℂ := f ∘ nativeEllipticInverse p
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 R) := by
    intro w hw
    have hfz := hf.contMDiffAt (U.isOpen.mem_nhds (hwU w hw))
    have hi := (nativeEllipticInverse_holomorphic p).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hw1 w hw))
    exact liftGerm_contDiffAt_analytic ((contMDiffAt_iff_contDiffAt.mp (hfz.comp w hi)))
  have hFcov (w : ℂ) (hw : w ∈ Metric.ball 0 R) :
      F (ζ*w)=nativeAffineMultiplier g (nativeEllipticInverse p w)*F w := by
    have hh := hfc _ (hwU w hw)
    rw [← nativeEllipticInverse_rotation p g ζ hnorm hrot (hw1 w hw)] at hh
    simpa only [F,Function.comp_apply,nativeLineTransport,zero_mul,add_zero] using hh
  obtain ⟨D,hD,hDe⟩ := nativeElliptic_subdisc_descent p g m r hm hr ζ hζ hchar R R hR le_rfl
    e F (he.mono (Metric.ball_subset_ball hRρ))
    (fun w hw => hen w (Metric.ball_subset_ball hRρ hw)) hecov hF hFcov
  have hball : ∀ᶠ z in 𝓝 p, ‖nativeEllipticCoordinate p z‖ < R := by
    have hp0 : nativeEllipticCoordinate p p=0 := by simp [nativeEllipticCoordinate]
    have hc := (nativeEllipticCoordinate_holomorphic p).continuous.continuousAt (x := p)
    have ht : ∀ᶠ z in 𝓝 p, nativeEllipticCoordinate p z ∈ Metric.ball 0 R :=
      hc.preimage_mem_nhds (by simpa only [hp0] using Metric.ball_mem_nhds (0:ℂ) hR)
    filter_upwards [ht] with z hz
    simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hfactor : f =ᶠ[𝓝 p] fun z => nativeEllipticCoordinate p z^r*e (nativeEllipticCoordinate p z)*D (nativeEllipticCoordinate p z^m) := by
    filter_upwards [hball] with z hz
    have hh := hDe (nativeEllipticCoordinate p z) (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
    simpa only [F,Function.comp_apply,nativeEllipticInverse_left] using hh
  obtain ⟨A,hA,hAd,hA0,hH⟩ := nativeElliptic_coarse_germ p m hp
  obtain ⟨K,hK,hKe⟩ := nativeElliptic_coarse_factor p m r hm R hR
    (fun z => e (nativeEllipticCoordinate p z)) f D hD hfactor A hA hAd hA0 hH
  refine ⟨K,hK,?_⟩
  filter_upwards [hKe,hball] with z hz hzR
  rw [hE z (hzR.trans_le hRρ),hz]
  ring

private theorem nativeSphereChartFunction_finite (K : ℂ → ℂ) (z : ℂ) :
    nativeSphereChartFunction false K (z : RiemannSphere)=K z :=
  nativeSphereChartFunction_apply false K z

private theorem nativeSphereChartFunction_infinity (K : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0) :
    nativeSphereChartFunction true K (z : RiemannSphere)=K z⁻¹ := by
  have hh := nativeSphereChartFunction_apply true K z⁻¹
  change nativeSphereChartFunction true K (RiemannSphere.infinityParametrization z⁻¹)=K z⁻¹ at hh
  simpa only [RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hz),inv_inv] using hh

private theorem nativeCuspCoefficient_of_regular (U : TopologicalSpace.Opens RiemannSphere)
    (hU : OnePoint.infty ∈ U) (e f : UpperHalfPlane → ℂ)
    (he : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      e (g•z)=nativeLineTransport 0 g z (e z))
    (hf : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (g•z)=nativeLineTransport 0 g z (f z))
    (hfc : CuspRegular f) (Y : ℝ) (he1 : ∀ z, Y < (cuspParameter z).im → e z=1) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧ V ≤ U ∧
      ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k V ∧
        ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
          f z=k (nativeCoarseCoordinate z)*e z := by
  obtain ⟨K,hK,Z,hKf⟩ := nativeCusp_coarse_regular f hfc
  obtain ⟨V₀,hV₀,hVheight⟩ := nativeCusp_sphere_neighborhood (max Y Z)
  let W : TopologicalSpace.Opens RiemannSphere :=
    ⟨RiemannSphere.infinityParametrization '' {a | AnalyticAt ℂ K a},
      RiemannSphere.standardCharts.right_isOpenEmbedding.isOpenMap _ (isOpen_analyticAt ℂ K)⟩
  let V := U ⊓ W ⊓ V₀
  have hW0 : OnePoint.infty ∈ W := ⟨0,hK,RiemannSphere.infinityParametrization_zero⟩
  have hhol : HolOn sphereAtlas.charts complexCharts (nativeSphereChartFunction true K) W :=
    nativeSphereChartFunction_holomorphic true K _ (isOpen_analyticAt ℂ K) (fun _ ha => ha)
  refine ⟨V,⟨⟨hU,hW0⟩,hV₀⟩,fun _ hx => hx.1.1,nativeSphereChartFunction true K,
    hhol.mono (fun _ hx => hx.1.2),?_⟩
  intro z hz
  obtain ⟨w,hw,hwH⟩ := hVheight z hz.2
  have hwU : (nativeCoarseCoordinate w : RiemannSphere) ∈ U := by rw [hwH]; exact hz.1.1
  have hHz0 : nativeCoarseCoordinate z ≠ 0 := by
    intro h0
    obtain ⟨q,_,hq⟩ := hz.1.2
    have hcross : RiemannSphere.standardCharts.left 0=RiemannSphere.standardCharts.right q := by
      change ((0:ℂ):RiemannSphere)=RiemannSphere.infinityParametrization q
      simpa only [h0] using hq.symm
    exact ((RiemannSphere.standardCharts.cross_eq_iff 0 q).mp hcross).1 rfl
  obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z w).mp hwH.symm)
  have hwfactor : f w=nativeSphereChartFunction true K (nativeCoarseCoordinate w)*e w := by
    rw [he1 w ((le_max_left _ _).trans_lt hw),mul_one,
      nativeSphereChartFunction_infinity K _ (hwH ▸ hHz0)]
    exact hKf w ((le_max_right _ _).trans_lt hw)
  rw [← hg,he g w hwU,hf g w hwU,nativeCoarseCoordinate_invariant,hwfactor]
  simp only [nativeLineTransport,zero_mul,add_zero]
  ring

private def nativeEllipticFrameProperty (p : UpperHalfPlane) (r : ℕ)
    (E : UpperHalfPlane → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ e : ℂ → ℂ,
    AnalyticOnNhd ℂ e (Metric.ball 0 ρ) ∧ (∀ w ∈ Metric.ball 0 ρ, e w ≠ 0) ∧
    ∀ z, ‖nativeEllipticCoordinate p z‖ < ρ →
      E z=nativeEllipticCoordinate p z^r*e (nativeEllipticCoordinate p z)

private structure NativeLocalFrame (x : RiemannSphere) where
  domain : TopologicalSpace.Opens RiemannSphere
  center : x ∈ domain
  frame : UpperHalfPlane → ℂ
  origin : UpperHalfPlane → ℂ
  frame_holomorphic : HolOn baseAtlas.charts complexCharts frame
    {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ domain}
  origin_holomorphic : HolOn baseAtlas.charts complexCharts origin
    {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ domain}
  frame_covariant : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ domain →
    frame (g•z)=nativeLineTransport 0 g z (frame z)
  origin_covariant : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ domain →
    origin (g•z)=nativeLineTransport 1 g z (origin z)
  frame_nonzero : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ domain →
    nativeCoarseCoordinate z ≠ 0 → nativeCoarseCoordinate z ≠ 1 → frame z ≠ 0
  first_frame : ((0:ℂ):RiemannSphere) ∈ domain → nativeEllipticFrameProperty nativeFirstPoint 2 frame
  second_frame : ((1:ℂ):RiemannSphere) ∈ domain → nativeEllipticFrameProperty nativeSecondPoint 1 frame
  cusp_frame : OnePoint.infty ∈ domain → ∃ Y : ℝ, ∀ z,
    Y < (cuspParameter z).im → frame z=1 ∧ origin z=0

private theorem nativeRegular_frame (a : ℂ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    Nonempty (NativeLocalFrame (a : RiemannSphere)) := by
  obtain ⟨p,hp⟩ := nativeCoarseCoordinate_surjective a
  obtain ⟨U,hpU,E,B,hE,hB,hEn,hEu,hBu,hEc,hBc⟩ :=
    nativeRegular_local_sections p (hp ▸ ha0) (hp ▸ ha1)
  let V : TopologicalSpace.Opens RiemannSphere := nativeFiniteSphereDomain U ⊓
    ⟨{((0:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩ ⊓
    ⟨{((1:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hVS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ V) :
      z ∈ nativeOrbitSaturation U := (nativeFiniteSphereDomain_preimage U z).mp hz.1.1
  refine ⟨{
    domain := V,center := ?_,frame := E,origin := B,
    frame_holomorphic := hE.mono hVS,origin_holomorphic := hB.mono hVS,
    frame_covariant := fun g z hz => hEc g z (hVS z hz),
    origin_covariant := fun g z hz => hBc g z (hVS z hz),
    frame_nonzero := fun z hz _ _ => hEn z (hVS z hz),
    first_frame := ?_,second_frame := ?_,cusp_frame := ?_}⟩
  · refine ⟨⟨⟨a,⟨p,hpU,hp⟩,rfl⟩,?_⟩,?_⟩
    · exact fun h => ha0 (OnePoint.coe_injective h)
    · exact fun h => ha1 (OnePoint.coe_injective h)
  · intro h
    exact False.elim (h.1.2 rfl)
  · intro h
    exact False.elim (h.2 rfl)
  · intro h
    exact False.elim (nativeFiniteSphereDomain_infty U h.1.1)

private theorem nativeFirst_frame : Nonempty (NativeLocalFrame ((0:ℂ):RiemannSphere)) := by
  obtain ⟨ρ,hρ,hρ1,e,b,he,_,_,hen,E,B,hE,hB,hEf,_,hEc,hBc,hEn⟩ := nativeFirst_local_sections
  let U : TopologicalSpace.Opens UpperHalfPlane :=
    ⟨{z | ‖nativeEllipticCoordinate nativeFirstPoint z‖ < ρ},
      isOpen_lt (nativeEllipticCoordinate_holomorphic nativeFirstPoint).continuous.norm continuous_const⟩
  let V : TopologicalSpace.Opens RiemannSphere := nativeFiniteSphereDomain U ⊓
    ⟨{((1:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hVS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ V) :
      z ∈ nativeOrbitSaturation U := (nativeFiniteSphereDomain_preimage U z).mp hz.1
  refine ⟨{
    domain := V,center := ?_,frame := E,origin := B,
    frame_holomorphic := hE.mono hVS,origin_holomorphic := hB.mono hVS,
    frame_covariant := fun g z hz => hEc g z (hVS z hz),
    origin_covariant := fun g z hz => hBc g z (hVS z hz),
    frame_nonzero := ?_,first_frame := fun _ => ⟨ρ,hρ,hρ1,e,he,hen,hEf⟩,
    second_frame := ?_,cusp_frame := ?_}⟩
  · refine ⟨⟨0,⟨nativeFirstPoint,?_,nativeCoarseCoordinate_values.1⟩,rfl⟩,?_⟩
    · change ‖nativeEllipticCoordinate nativeFirstPoint nativeFirstPoint‖ < ρ
      simpa [nativeEllipticCoordinate] using hρ
    · exact fun h => zero_ne_one (OnePoint.coe_injective h)
  · intro z hz hz0 _
    exact hEn z (hVS z hz) (nativeCoarseCoordinate_values.1 ▸ hz0)
  · intro h
    exact False.elim (h.2 rfl)
  · intro h
    exact False.elim (nativeFiniteSphereDomain_infty U h.1)

private theorem nativeSecond_frame : Nonempty (NativeLocalFrame ((1:ℂ):RiemannSphere)) := by
  obtain ⟨ρ,hρ,hρ1,e,b,he,_,_,hen,E,B,hE,hB,hEf,_,hEc,hBc,hEn⟩ := nativeSecond_local_sections
  let U : TopologicalSpace.Opens UpperHalfPlane :=
    ⟨{z | ‖nativeEllipticCoordinate nativeSecondPoint z‖ < ρ},
      isOpen_lt (nativeEllipticCoordinate_holomorphic nativeSecondPoint).continuous.norm continuous_const⟩
  let V : TopologicalSpace.Opens RiemannSphere := nativeFiniteSphereDomain U ⊓
    ⟨{((0:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hVS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ V) :
      z ∈ nativeOrbitSaturation U := (nativeFiniteSphereDomain_preimage U z).mp hz.1
  refine ⟨{
    domain := V,center := ?_,frame := E,origin := B,
    frame_holomorphic := hE.mono hVS,origin_holomorphic := hB.mono hVS,
    frame_covariant := fun g z hz => hEc g z (hVS z hz),
    origin_covariant := fun g z hz => hBc g z (hVS z hz),
    frame_nonzero := ?_,first_frame := ?_,
    second_frame := fun _ => ⟨ρ,hρ,hρ1,e,he,hen,hEf⟩,cusp_frame := ?_}⟩
  · refine ⟨⟨1,⟨nativeSecondPoint,?_,nativeCoarseCoordinate_values.2⟩,rfl⟩,?_⟩
    · change ‖nativeEllipticCoordinate nativeSecondPoint nativeSecondPoint‖ < ρ
      simpa [nativeEllipticCoordinate] using hρ
    · exact fun h => one_ne_zero (OnePoint.coe_injective h)
  · intro z hz _ hz1
    exact hEn z (hVS z hz) (nativeCoarseCoordinate_values.2 ▸ hz1)
  · intro h
    exact False.elim (h.2 rfl)
  · intro h
    exact False.elim (nativeFiniteSphereDomain_infty U h.1)

private theorem nativeCusp_frame : Nonempty (NativeLocalFrame OnePoint.infty) := by
  obtain ⟨U,hU,E,B,hE,hB,hEn,hEu,hBu,hEc,hBc⟩ := nativeCusp_local_sections
  obtain ⟨V₀,hV₀,hV⟩ := nativeCusp_sphere_neighborhood 2
  let V : TopologicalSpace.Opens RiemannSphere := V₀ ⊓
    ⟨{((0:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩ ⊓
    ⟨{((1:ℂ):RiemannSphere)}ᶜ,isClosed_singleton.isOpen_compl⟩
  have hVS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ V) :
      z ∈ nativeOrbitSaturation U := by
    obtain ⟨w,hw,hwH⟩ := hV z hz.1.1
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z w).mp hwH.symm)
    exact ⟨g,w,(hU w).mpr hw,hg⟩
  refine ⟨{
    domain := V,center := ?_,frame := E,origin := B,
    frame_holomorphic := hE.mono hVS,origin_holomorphic := hB.mono hVS,
    frame_covariant := fun g z hz => hEc g z (hVS z hz),
    origin_covariant := fun g z hz => hBc g z (hVS z hz),
    frame_nonzero := fun z hz _ _ => hEn z (hVS z hz),
    first_frame := ?_,second_frame := ?_,cusp_frame := ?_}⟩
  · exact ⟨⟨hV₀,OnePoint.infty_ne_coe 0⟩,OnePoint.infty_ne_coe 1⟩
  · intro h
    exact False.elim (h.1.2 rfl)
  · intro h
    exact False.elim (h.2 rfl)
  · intro _
    exact ⟨2,fun z hz => ⟨hEu ((hU z).mpr hz),hBu ((hU z).mpr hz)⟩⟩

private theorem nativeLocalFrame_exists (x : RiemannSphere) : Nonempty (NativeLocalFrame x) := by
  classical
  by_cases hx : x=OnePoint.infty
  · subst x
    exact nativeCusp_frame
  obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  by_cases ha0 : a=0
  · subst a
    exact nativeFirst_frame
  by_cases ha1 : a=1
  · subst a
    exact nativeSecond_frame
  exact nativeRegular_frame a ha0 ha1

private def nativeLocalFrame (x : RiemannSphere) : NativeLocalFrame x :=
  Classical.choice (nativeLocalFrame_exists x)

private theorem nativeLocalFrame_coefficient (x : RiemannSphere) (D : NativeLocalFrame x)
    (U : TopologicalSpace.Opens RiemannSphere) (hUD : U ≤ D.domain) (f : UpperHalfPlane → ℂ)
    (hf : HolOn baseAtlas.charts complexCharts f {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U})
    (hfc : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (g•z)=nativeLineTransport 0 g z (f z))
    (hfu : OnePoint.infty ∈ U → CuspRegular f) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k U ∧
      (∀ a, a ∉ U → k a=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
        f z=k (nativeCoarseCoordinate z)*D.frame z) ∧
      (∀ h : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts h U →
        (∀ a, a ∉ U → h a=0) →
        (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
          f z=h (nativeCoarseCoordinate z)*D.frame z) → h=k) := by
  apply nativeFrameCoefficient_glue U D.frame f (fun z hz => D.frame_nonzero z (hUD hz))
  intro a ha
  have hEc := fun g z hz => D.frame_covariant g z (hUD hz)
  by_cases hainfty : a=OnePoint.infty
  · subst a
    obtain ⟨Y,hY⟩ := D.cusp_frame (hUD ha)
    exact nativeCuspCoefficient_of_regular U ha D.frame f hEc hfc (hfu ha) Y (fun z hz => (hY z hz).1)
  obtain ⟨c,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hainfty
  let W : TopologicalSpace.Opens UpperHalfPlane :=
    ⟨{z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U},
      U.isOpen.preimage (OnePoint.continuous_coe.comp nativeCoarseCoordinate_holomorphic.continuous)⟩
  by_cases hc0 : c=0
  · subst c
    obtain ⟨ρ,hρ,hρ1,e,he,hen,hEf⟩ := D.first_frame (hUD ha)
    have hp : (nativeCoarseCoordinate nativeFirstPoint : RiemannSphere) ∈ U := by
      rw [nativeCoarseCoordinate_values.1]
      exact ha
    obtain ⟨K,hK,hKe⟩ := nativeElliptic_coefficient_germ nativeFirstPoint Center.Native.a₁
      3 2 (by norm_num) (by norm_num) (Or.inl ⟨rfl,rfl⟩)
      (Complex.exp (2*Real.pi*Complex.I/3)) (Complex.isPrimitiveRoot_exp 3 (by norm_num))
      nativeEllipticCoordinate_first nativeElliptic_local_characters.1 ρ hρ hρ1 e he hen
      D.frame f hEf W hp hf (hEc Center.Native.a₁) (hfc Center.Native.a₁)
    have hh := nativeFiniteCoefficient_of_germ U nativeFirstPoint hp D.frame f hEc hfc K hK hKe
    simpa only [nativeCoarseCoordinate_values.1] using hh
  by_cases hc1 : c=1
  · subst c
    obtain ⟨ρ,hρ,hρ1,e,he,hen,hEf⟩ := D.second_frame (hUD ha)
    have hp : (nativeCoarseCoordinate nativeSecondPoint : RiemannSphere) ∈ U := by
      rw [nativeCoarseCoordinate_values.2]
      exact ha
    obtain ⟨K,hK,hKe⟩ := nativeElliptic_coefficient_germ nativeSecondPoint Center.Native.a₂
      4 1 (by norm_num) (by norm_num) (Or.inr ⟨rfl,rfl⟩)
      Complex.I Complex.isPrimitiveRoot_I nativeEllipticCoordinate_second
      (by simpa only [pow_one] using nativeElliptic_local_characters.2) ρ hρ hρ1 e he hen
      D.frame f hEf W hp hf (hEc Center.Native.a₂) (hfc Center.Native.a₂)
    have hh := nativeFiniteCoefficient_of_germ U nativeSecondPoint hp D.frame f hEc hfc K hK hKe
    simpa only [nativeCoarseCoordinate_values.2] using hh
  obtain ⟨p,hp⟩ := nativeCoarseCoordinate_surjective c
  have hpU : (nativeCoarseCoordinate p : RiemannSphere) ∈ U := by rw [hp]; exact ha
  have hframe : HolOn baseAtlas.charts complexCharts D.frame W :=
    D.frame_holomorphic.mono (fun _ hz => hUD hz)
  obtain ⟨K,hK,hKe⟩ := nativeRegular_coefficient_germ p (hp ▸ hc0) (hp ▸ hc1) D.frame f
    (hframe.contMDiffAt (W.isOpen.mem_nhds hpU)) (hf.contMDiffAt (W.isOpen.mem_nhds hpU))
    (D.frame_nonzero p (hUD hpU) (hp ▸ hc0) (hp ▸ hc1))
  have hh := nativeFiniteCoefficient_of_germ U p hpU D.frame f hEc hfc K hK hKe
  simpa only [hp] using hh

private theorem cuspRegular_of_constant_high (f : UpperHalfPlane → ℂ) (c : ℂ)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=c) : CuspRegular f := by
  obtain ⟨Z,_,hZ⟩ := triangleCusp_exponential_small nativeTriangle (by norm_num : (0:ℝ)<1)
  refine ⟨1,max Y Z,by norm_num,fun _ => c,analyticOnNhd_const,fun z hz => ?_⟩
  refine ⟨?_,hf z ((le_max_left _ _).trans_lt hz)⟩
  change ‖triangleCuspExponential nativeTriangle z‖ < 1
  exact hZ z ((le_max_right _ _).trans_lt hz)

private theorem nativeLocalFrame_frame_cusp (x : RiemannSphere) (D : NativeLocalFrame x)
    (hD : OnePoint.infty ∈ D.domain) : CuspRegular D.frame := by
  obtain ⟨Y,hY⟩ := D.cusp_frame hD
  exact cuspRegular_of_constant_high D.frame 1 Y (fun z hz => (hY z hz).1)

private theorem nativeLocalFrame_origin_cusp (x : RiemannSphere) (D : NativeLocalFrame x)
    (hD : OnePoint.infty ∈ D.domain) : CuspRegular D.origin := by
  obtain ⟨Y,hY⟩ := D.cusp_frame hD
  exact cuspRegular_of_constant_high D.origin 0 Y (fun z hz => (hY z hz).2)

private theorem nativeFrameChange_exists (i j : RiemannSphere) :
    ∃ c : RiemannSphere → ℂ,
      HolOn sphereAtlas.charts complexCharts c ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) ∧
      (∀ x, x ∉ ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) → c x=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame i).domain →
        (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame j).domain →
        (nativeLocalFrame j).frame z=c (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z) := by
  obtain ⟨c,hc,hout,hfactor,_⟩ := nativeLocalFrame_coefficient i (nativeLocalFrame i)
    ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) inf_le_left
    (nativeLocalFrame j).frame
    ((nativeLocalFrame j).frame_holomorphic.mono (fun _ hz => hz.2))
    (fun g z hz => (nativeLocalFrame j).frame_covariant g z hz.2)
    (fun hinfty => nativeLocalFrame_frame_cusp j (nativeLocalFrame j) hinfty.2)
  exact ⟨c,hc,hout,fun z hi hj => hfactor z ⟨hi,hj⟩⟩

private def nativeFrameChange (i j : RiemannSphere) : RiemannSphere → ℂ :=
  Classical.choose (nativeFrameChange_exists i j)

private theorem nativeFrameChange_spec (i j : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeFrameChange i j)
      ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) ∧
    (∀ x, x ∉ ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) → nativeFrameChange i j x=0) ∧
    (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame i).domain →
      (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame j).domain →
      (nativeLocalFrame j).frame z=nativeFrameChange i j (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z) :=
  Classical.choose_spec (nativeFrameChange_exists i j)

private theorem nativeFrameChange_self (i : RiemannSphere) (x : RiemannSphere)
    (hx : x ∈ (nativeLocalFrame i).domain) : nativeFrameChange i i x=1 := by
  have hh := nativeFrameCoefficient_unique (nativeLocalFrame i).domain (nativeLocalFrame i).frame
    (nativeLocalFrame i).frame_nonzero (nativeFrameChange i i) (fun _ => 1)
    (by simpa only [inf_idem] using (nativeFrameChange_spec i i).1) contMDiffOn_const
    (fun z hz => by simpa only [one_mul] using ((nativeFrameChange_spec i i).2.2 z hz hz).symm)
  exact hh hx

private theorem nativeFrameChange_cocycle (i j k : RiemannSphere) (x : RiemannSphere)
    (hi : x ∈ (nativeLocalFrame i).domain) (hj : x ∈ (nativeLocalFrame j).domain)
    (hk : x ∈ (nativeLocalFrame k).domain) :
    nativeFrameChange i j x*nativeFrameChange j k x=nativeFrameChange i k x := by
  let U := (nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain ⊓ (nativeLocalFrame k).domain
  have hEq := nativeFrameCoefficient_unique U (nativeLocalFrame i).frame
    (fun z hz => (nativeLocalFrame i).frame_nonzero z hz.1.1)
    (fun a => nativeFrameChange i j a*nativeFrameChange j k a) (nativeFrameChange i k)
    (((nativeFrameChange_spec i j).1.mono (fun _ hz => hz.1)).mul
      ((nativeFrameChange_spec j k).1.mono (fun _ hz => ⟨hz.1.2,hz.2⟩)))
    ((nativeFrameChange_spec i k).1.mono (fun _ hz => ⟨hz.1.1,hz.2⟩)) (by
      intro z hz
      have h1 := (nativeFrameChange_spec i j).2.2 z hz.1.1 hz.1.2
      have h2 := (nativeFrameChange_spec j k).2.2 z hz.1.2 hz.2
      have h3 := (nativeFrameChange_spec i k).2.2 z hz.1.1 hz.2
      linear_combination -nativeFrameChange j k (nativeCoarseCoordinate z)*h1-h2+h3)
  exact hEq ⟨⟨hi,hj⟩,hk⟩

private theorem nativeFrameChange_nonzero (i j : RiemannSphere) (x : RiemannSphere)
    (hi : x ∈ (nativeLocalFrame i).domain) (hj : x ∈ (nativeLocalFrame j).domain) :
    nativeFrameChange i j x ≠ 0 := by
  intro h0
  have he := nativeFrameChange_cocycle i j i x hi hj hi
  rw [h0,zero_mul,nativeFrameChange_self i x hi] at he
  exact zero_ne_one he

/-- The homogeneous line in its native local coefficient frames. -/
def nativeCoefficientLine : LineTransition sphereAtlas RiemannSphere where
  domain := fun i => (nativeLocalFrame i).domain
  cover := fun x => ⟨x,(nativeLocalFrame x).center⟩
  change := nativeFrameChange
  holomorphic := fun i j => (nativeFrameChange_spec i j).1
  nonzero := nativeFrameChange_nonzero
  self := nativeFrameChange_self
  cocycle := nativeFrameChange_cocycle

/-- The equivariant upstairs frames of the homogeneous line. -/
def nativeCoefficientFrame : RiemannSphere → UpperHalfPlane → ℂ :=
  fun i => (nativeLocalFrame i).frame

private theorem nativeAffineTransition_exists (i j : RiemannSphere) :
    ∃ c : RiemannSphere → ℂ,
      HolOn sphereAtlas.charts complexCharts c ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) ∧
      (∀ x, x ∉ ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) → c x=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame i).domain →
        (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame j).domain →
        (nativeLocalFrame j).origin z-(nativeLocalFrame i).origin z=
          c (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z) := by
  obtain ⟨c,hc,hout,hfactor,_⟩ := nativeLocalFrame_coefficient i (nativeLocalFrame i)
    ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) inf_le_left
    (fun z => (nativeLocalFrame j).origin z-(nativeLocalFrame i).origin z)
    (((nativeLocalFrame j).origin_holomorphic.mono (fun _ hz => hz.2)).sub
      ((nativeLocalFrame i).origin_holomorphic.mono (fun _ hz => hz.1))) (by
      intro g z hz
      rw [(nativeLocalFrame j).origin_covariant g z hz.2,(nativeLocalFrame i).origin_covariant g z hz.1]
      simp only [nativeLineTransport,one_mul,zero_mul,add_zero]
      ring) (fun hinfty => cuspRegular_sub
        (nativeLocalFrame_origin_cusp j (nativeLocalFrame j) hinfty.2)
        (nativeLocalFrame_origin_cusp i (nativeLocalFrame i) hinfty.1))
  exact ⟨c,hc,hout,fun z hi hj => hfactor z ⟨hi,hj⟩⟩

private def nativeAffineTransition (i j : RiemannSphere) : RiemannSphere → ℂ :=
  Classical.choose (nativeAffineTransition_exists i j)

private theorem nativeAffineTransition_spec (i j : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeAffineTransition i j)
      ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) ∧
    (∀ x, x ∉ ((nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain) → nativeAffineTransition i j x=0) ∧
    (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame i).domain →
      (nativeCoarseCoordinate z : RiemannSphere) ∈ (nativeLocalFrame j).domain →
      (nativeLocalFrame j).origin z-(nativeLocalFrame i).origin z=
        nativeAffineTransition i j (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z) :=
  Classical.choose_spec (nativeAffineTransition_exists i j)

private theorem nativeAffineTransition_cocycle (i j k : RiemannSphere) (x : RiemannSphere)
    (hi : x ∈ (nativeLocalFrame i).domain) (hj : x ∈ (nativeLocalFrame j).domain)
    (hk : x ∈ (nativeLocalFrame k).domain) :
    nativeAffineTransition i j x+nativeFrameChange i j x*nativeAffineTransition j k x=
      nativeAffineTransition i k x := by
  let U := (nativeLocalFrame i).domain ⊓ (nativeLocalFrame j).domain ⊓ (nativeLocalFrame k).domain
  have hEq := nativeFrameCoefficient_unique U (nativeLocalFrame i).frame
    (fun z hz => (nativeLocalFrame i).frame_nonzero z hz.1.1)
    (fun a => nativeAffineTransition i j a+nativeFrameChange i j a*nativeAffineTransition j k a)
    (nativeAffineTransition i k)
    (((nativeAffineTransition_spec i j).1.mono (fun _ hz => hz.1)).add
      (((nativeFrameChange_spec i j).1.mono (fun _ hz => hz.1)).mul
        ((nativeAffineTransition_spec j k).1.mono (fun _ hz => ⟨hz.1.2,hz.2⟩))))
    ((nativeAffineTransition_spec i k).1.mono (fun _ hz => ⟨hz.1.1,hz.2⟩)) (by
      intro z hz
      have h1 := (nativeAffineTransition_spec i j).2.2 z hz.1.1 hz.1.2
      have h2 := (nativeAffineTransition_spec j k).2.2 z hz.1.2 hz.2
      have h3 := (nativeAffineTransition_spec i k).2.2 z hz.1.1 hz.2
      have h4 := (nativeFrameChange_spec i j).2.2 z hz.1.1 hz.1.2
      linear_combination -h1-h2+h3-nativeAffineTransition j k (nativeCoarseCoordinate z)*h4)
  exact hEq ⟨⟨hi,hj⟩,hk⟩

/-- The affine torsor with the native first-coordinate transition shifts. -/
def nativeFirstTorsor : AffineLineTorsor nativeCoefficientLine where
  shift := nativeAffineTransition
  holomorphic := fun i j => (nativeAffineTransition_spec i j).1
  cocycle := nativeAffineTransition_cocycle

/-- The local equivariant solutions defining the first affine torsor. -/
def nativeFirstLocalSolution : RiemannSphere → UpperHalfPlane → ℂ :=
  fun i => (nativeLocalFrame i).origin

/-- The two finite coefficient frames have the prescribed elliptic orders. -/
theorem nativeCoefficient_finite_frames :
    ∃ i₁ i₂ : RiemannSphere, ((0:ℂ) : RiemannSphere) ∈ nativeCoefficientLine.domain i₁ ∧
      ((1:ℂ) : RiemannSphere) ∈ nativeCoefficientLine.domain i₂ ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ e₁ e₂ : ℂ → ℂ,
      AnalyticOnNhd ℂ e₁ (Metric.ball 0 ε) ∧ AnalyticOnNhd ℂ e₂ (Metric.ball 0 ε) ∧
      (∀ w ∈ Metric.ball 0 ε, e₁ w ≠ 0 ∧ e₂ w ≠ 0) ∧
      (∀ z, ‖nativeEllipticCoordinate nativeFirstPoint z‖ < ε →
        nativeCoefficientFrame i₁ z = (nativeEllipticCoordinate nativeFirstPoint z)^2 *
          e₁ (nativeEllipticCoordinate nativeFirstPoint z)) ∧
      (∀ z, ‖nativeEllipticCoordinate nativeSecondPoint z‖ < ε →
        nativeCoefficientFrame i₂ z = nativeEllipticCoordinate nativeSecondPoint z *
          e₂ (nativeEllipticCoordinate nativeSecondPoint z)) := by
  let i : RiemannSphere := ((0:ℂ):RiemannSphere)
  let j : RiemannSphere := ((1:ℂ):RiemannSphere)
  obtain ⟨ρ,hρ,_,e,he,hen,hEf⟩ := (nativeLocalFrame i).first_frame (nativeLocalFrame i).center
  obtain ⟨δ,hδ,_,d,hd,hdn,hDf⟩ := (nativeLocalFrame j).second_frame (nativeLocalFrame j).center
  refine ⟨i,j,(nativeLocalFrame i).center,(nativeLocalFrame j).center,min ρ δ,lt_min hρ hδ,e,d,
    he.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hd.mono (Metric.ball_subset_ball (min_le_right _ _)),?_,?_,?_⟩
  · exact fun w hw => ⟨hen w (Metric.ball_subset_ball (min_le_left _ _) hw),
      hdn w (Metric.ball_subset_ball (min_le_right _ _) hw)⟩
  · exact fun z hz => hEf z (hz.trans_le (min_le_left _ _))
  · intro z hz
    simpa only [pow_one,nativeCoefficientFrame] using hDf z (hz.trans_le (min_le_right _ _))

/-- The cusp coefficient frame is one and its affine origin is zero high in the cusp. -/
theorem nativeCoefficient_cusp_frame : ∃ i : RiemannSphere,
    OnePoint.infty ∈ nativeCoefficientLine.domain i ∧ ∃ Y : ℝ, ∀ z,
      Y < (cuspParameter z).im → nativeCoefficientFrame i z=1 ∧ nativeFirstLocalSolution i z=0 := by
  exact ⟨OnePoint.infty,(nativeLocalFrame OnePoint.infty).center,
    (nativeLocalFrame OnePoint.infty).cusp_frame (nativeLocalFrame OnePoint.infty).center⟩

/-- The coefficient frames and affine origins satisfy their transition equations. -/
theorem nativeCoefficient_frame_overlap (i j : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (hj : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain j) :
    nativeCoefficientFrame j z = nativeCoefficientLine.change i j (nativeCoarseCoordinate z)*nativeCoefficientFrame i z ∧
    nativeFirstLocalSolution j z-nativeFirstLocalSolution i z =
      nativeFirstTorsor.shift i j (nativeCoarseCoordinate z)*nativeCoefficientFrame i z := by
  exact ⟨(nativeFrameChange_spec i j).2.2 z hi hj,(nativeAffineTransition_spec i j).2.2 z hi hj⟩

private def NativeGlobalCondition (c : ℂ) (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular f ∧
    ∀ g z, f (g•z)=nativeLineTransport c g z (f z)

private theorem nativeLineTransport_first (c : ℂ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c Center.Native.a₁ z v=(c-v)/scalarLift z := by
  simp only [nativeLineTransport,nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_first]
  ring

private theorem nativeLineTransport_second (c : ℂ) (z : UpperHalfPlane) (v : ℂ) :
    nativeLineTransport c Center.Native.a₂ z v=c+v/scalarLift z := by
  simp only [nativeLineTransport,nativeAffineMultiplier,nativeAffineShift,nativeAffineLineAction_second]
  ring

private theorem nativeGlobalCondition_generators (c : ℂ) (f : UpperHalfPlane → ℂ)
    (h1 : ∀ z, f (Center.Native.a₁•z)=nativeLineTransport c Center.Native.a₁ z (f z))
    (h2 : ∀ z, f (Center.Native.a₂•z)=nativeLineTransport c Center.Native.a₂ z (f z)) :
    ∀ g z, f (g•z)=nativeLineTransport c g z (f z) := by
  intro g
  induction g using Center.Native.gamma_induction with
  | h1 => intro z; simp only [one_smul,nativeLineTransport_one]
  | ha₁ => exact h1
  | ha₂ => exact h2
  | hmul a b ha hb => intro z; rw [mul_smul,ha,hb,nativeLineTransport_mul]

private theorem nativeGlobalCondition_zero (f : UpperHalfPlane → ℂ) :
    NativeGlobalCondition 0 f ↔ HomogeneousCondition f := by
  constructor
  · rintro ⟨hf,hc,hcov⟩
    exact ⟨hf,hc,fun z => by simpa only [nativeLineTransport_first,zero_sub] using hcov Center.Native.a₁ z,
      fun z => by simpa only [nativeLineTransport_second,zero_add] using hcov Center.Native.a₂ z⟩
  · rintro ⟨hf,hc,h1,h2⟩
    refine ⟨hf,hc,nativeGlobalCondition_generators 0 f ?_ ?_⟩
    · intro z
      simpa only [nativeLineTransport_first,zero_sub] using h1 z
    · intro z
      simpa only [nativeLineTransport_second,zero_add] using h2 z

private theorem nativeGlobalCondition_one (f : UpperHalfPlane → ℂ) :
    NativeGlobalCondition 1 f ↔ FirstAffineCondition f := by
  constructor
  · rintro ⟨hf,hc,hcov⟩
    exact ⟨hf,hc,fun z => by simpa only [nativeLineTransport_first] using hcov Center.Native.a₁ z,
      fun z => by simpa only [nativeLineTransport_second] using hcov Center.Native.a₂ z⟩
  · rintro ⟨hf,hc,h1,h2⟩
    refine ⟨hf,hc,nativeGlobalCondition_generators 1 f ?_ ?_⟩
    · intro z
      simpa only [nativeLineTransport_first] using h1 z
    · intro z
      simpa only [nativeLineTransport_second] using h2 z

private theorem cuspRegular_const_mul (c : ℂ) (f : UpperHalfPlane → ℂ) (hf : CuspRegular f) :
    CuspRegular (fun z => c*f z) := by
  obtain ⟨ε,Y,hε,m,hm,hf⟩ := hf
  exact ⟨ε,Y,hε,fun w => c*m w,analyticOnNhd_const.mul hm,fun z hz =>
    ⟨(hf z hz).1,congrArg (fun a : ℂ => c*a) (hf z hz).2⟩⟩

private structure NativeCoefficientSection (c : ℂ) where
  coefficient : RiemannSphere → RiemannSphere → ℂ
  holomorphic : ∀ i, HolOn sphereAtlas.charts complexCharts (coefficient i) (nativeCoefficientLine.domain i)
  outside : ∀ i x, x ∉ nativeCoefficientLine.domain i → coefficient i x=0
  overlap : ∀ i j x, x ∈ nativeCoefficientLine.domain i → x ∈ nativeCoefficientLine.domain j →
    coefficient i x=nativeCoefficientLine.change i j x*coefficient j x+c*nativeFirstTorsor.shift i j x

private theorem NativeCoefficientSection.ext {c : ℂ} (s t : NativeCoefficientSection c)
    (h : s.coefficient=t.coefficient) : s=t := by
  cases s
  cases t
  cases h
  rfl

private theorem nativeGlobalCoefficient_exists (c : ℂ) (f : {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f})
    (i : RiemannSphere) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k (nativeCoefficientLine.domain i) ∧
      (∀ x, x ∉ nativeCoefficientLine.domain i → k x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i →
        f.val z=c*nativeFirstLocalSolution i z+k (nativeCoarseCoordinate z)*nativeCoefficientFrame i z := by
  obtain ⟨k,hk,hout,hfactor,_⟩ := nativeLocalFrame_coefficient i (nativeLocalFrame i)
    (nativeLocalFrame i).domain le_rfl (fun z => f.val z-c*(nativeLocalFrame i).origin z)
    (f.property.1.contMDiffOn.sub (contMDiffOn_const.mul (nativeLocalFrame i).origin_holomorphic)) (by
      intro g z hz
      rw [f.property.2.2 g z,(nativeLocalFrame i).origin_covariant g z hz]
      simp only [nativeLineTransport,one_mul,zero_mul,add_zero]
      ring) (fun hinfty => cuspRegular_sub f.property.2.1
        (cuspRegular_const_mul c _ (nativeLocalFrame_origin_cusp i (nativeLocalFrame i) hinfty)))
  refine ⟨k,hk,hout,fun z hz => ?_⟩
  have hh := hfactor z hz
  change f.val z=c*(nativeLocalFrame i).origin z+k (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z
  linear_combination hh

private def nativeGlobalCoefficient (c : ℂ) (f : {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f})
    (i : RiemannSphere) : RiemannSphere → ℂ :=
  Classical.choose (nativeGlobalCoefficient_exists c f i)

private theorem nativeGlobalCoefficient_spec (c : ℂ) (f : {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f})
    (i : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeGlobalCoefficient c f i) (nativeCoefficientLine.domain i) ∧
      (∀ x, x ∉ nativeCoefficientLine.domain i → nativeGlobalCoefficient c f i x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i →
        f.val z=c*nativeFirstLocalSolution i z+
          nativeGlobalCoefficient c f i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z :=
  Classical.choose_spec (nativeGlobalCoefficient_exists c f i)

private def nativeGlobalToSection (c : ℂ) (f : {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f}) :
    NativeCoefficientSection c where
  coefficient := nativeGlobalCoefficient c f
  holomorphic := fun i => (nativeGlobalCoefficient_spec c f i).1
  outside := fun i => (nativeGlobalCoefficient_spec c f i).2.1
  overlap := by
    intro i j x hi hj
    let U := nativeCoefficientLine.domain i ⊓ nativeCoefficientLine.domain j
    have hEq := nativeFrameCoefficient_unique U (nativeLocalFrame i).frame
      (fun z hz => (nativeLocalFrame i).frame_nonzero z hz.1)
      (nativeGlobalCoefficient c f i)
      (fun a => nativeCoefficientLine.change i j a*nativeGlobalCoefficient c f j a+c*nativeFirstTorsor.shift i j a)
      ((nativeGlobalCoefficient_spec c f i).1.mono (fun _ hz => hz.1))
      (((nativeCoefficientLine.holomorphic i j).mul
        ((nativeGlobalCoefficient_spec c f j).1.mono (fun _ hz => hz.2))).add
        (contMDiffOn_const.mul (nativeFirstTorsor.holomorphic i j))) (by
          intro z hz
          have h1 := (nativeGlobalCoefficient_spec c f i).2.2 z hz.1
          have h2 := (nativeGlobalCoefficient_spec c f j).2.2 z hz.2
          obtain ⟨h3,h4⟩ := nativeCoefficient_frame_overlap i j z hz.1 hz.2
          change nativeGlobalCoefficient c f i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=
            (nativeCoefficientLine.change i j (nativeCoarseCoordinate z)*nativeGlobalCoefficient c f j (nativeCoarseCoordinate z)+
              c*nativeFirstTorsor.shift i j (nativeCoarseCoordinate z))*nativeCoefficientFrame i z
          linear_combination -h1+h2+nativeGlobalCoefficient c f j (nativeCoarseCoordinate z)*h3+c*h4)
    exact hEq ⟨hi,hj⟩

private theorem nativeCoefficientSection_glue (c : ℂ) (s : NativeCoefficientSection c)
    (i j : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (hj : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain j) :
    c*nativeFirstLocalSolution i z+s.coefficient i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=
      c*nativeFirstLocalSolution j z+s.coefficient j (nativeCoarseCoordinate z)*nativeCoefficientFrame j z := by
  have h1 := s.overlap i j (nativeCoarseCoordinate z) hi hj
  obtain ⟨h2,h3⟩ := nativeCoefficient_frame_overlap i j z hi hj
  linear_combination nativeCoefficientFrame i z*h1-s.coefficient j (nativeCoarseCoordinate z)*h2-c*h3

private def nativeSectionFunction (c : ℂ) (s : NativeCoefficientSection c) (z : UpperHalfPlane) : ℂ :=
  c*nativeFirstLocalSolution (nativeCoarseCoordinate z) z+
    s.coefficient (nativeCoarseCoordinate z) (nativeCoarseCoordinate z)*nativeCoefficientFrame (nativeCoarseCoordinate z) z

private theorem nativeSectionFunction_local (c : ℂ) (s : NativeCoefficientSection c)
    (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    nativeSectionFunction c s z=c*nativeFirstLocalSolution i z+
      s.coefficient i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z :=
  nativeCoefficientSection_glue c s (nativeCoarseCoordinate z) i z (nativeLocalFrame _).center hi

private theorem nativeSphereCoarse_holomorphic :
    Hol baseAtlas.charts sphereAtlas.charts (fun z => (nativeCoarseCoordinate z : RiemannSphere)) := by
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  exact hcoe.comp nativeCoarseCoordinate_holomorphic

private theorem nativeSectionFunction_holomorphic (c : ℂ) (s : NativeCoefficientSection c) :
    Hol baseAtlas.charts complexCharts (nativeSectionFunction c s) := by
  intro z
  let i : RiemannSphere := nativeCoarseCoordinate z
  have hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i :=
    (nativeLocalFrame i).center
  have hU : IsOpen {w : UpperHalfPlane | (nativeCoarseCoordinate w : RiemannSphere) ∈ nativeCoefficientLine.domain i} :=
    (nativeCoefficientLine.domain i).isOpen.preimage nativeSphereCoarse_holomorphic.continuous
  have hB := (nativeLocalFrame i).origin_holomorphic.contMDiffAt (hU.mem_nhds hi)
  have hE := (nativeLocalFrame i).frame_holomorphic.contMDiffAt (hU.mem_nhds hi)
  have hs := (s.holomorphic i).contMDiffAt ((nativeCoefficientLine.domain i).isOpen.mem_nhds hi)
  have hlocal : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun w => c*(nativeLocalFrame i).origin w+
        s.coefficient i (nativeCoarseCoordinate w)*(nativeLocalFrame i).frame w) z :=
    (contMDiffAt_const.mul hB).add ((hs.comp z (nativeSphereCoarse_holomorphic z)).mul hE)
  apply hlocal.congr_of_eventuallyEq
  exact Filter.eventually_of_mem (hU.mem_nhds hi) (fun w hw => nativeSectionFunction_local c s i w hw)

private theorem nativeSectionFunction_covariant (c : ℂ) (s : NativeCoefficientSection c)
    (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeSectionFunction c s (g•z)=nativeLineTransport c g z (nativeSectionFunction c s z) := by
  have hz := (nativeLocalFrame (nativeCoarseCoordinate z)).center
  simp only [nativeSectionFunction,nativeCoarseCoordinate_invariant]
  simp only [nativeFirstLocalSolution,nativeCoefficientFrame]
  rw [(nativeLocalFrame (nativeCoarseCoordinate z)).origin_covariant g z hz,
    (nativeLocalFrame (nativeCoarseCoordinate z)).frame_covariant g z hz]
  simp only [nativeLineTransport,one_mul,zero_mul,add_zero]
  ring

private theorem cuspRegular_of_sphere_germ (f : UpperHalfPlane → ℂ) (k : RiemannSphere → ℂ)
    (hk : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 k OnePoint.infty)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=k (nativeCoarseCoordinate z)) :
    CuspRegular f := by
  obtain ⟨A,B,hA,_,hA0,hB0,Z,hAB⟩ := nativeCusp_coarse_germ
  have hJ : Hol complexCharts sphereAtlas.charts RiemannSphere.infinityParametrization :=
    (RiemannSphere.standardCharts.affineMap_holomorphic true).of_le (by simp)
  let K : ℂ → ℂ := k ∘ RiemannSphere.infinityParametrization
  have hK : AnalyticAt ℂ K 0 := by
    have hki : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 k (RiemannSphere.infinityParametrization 0) := by
      simpa only [RiemannSphere.infinityParametrization_zero] using hk
    exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp (hki.comp 0 (hJ 0)))
  have hKA : AnalyticAt ℂ (K ∘ A) 0 := by
    apply AnalyticAt.comp _ hA
    rwa [hA0]
  obtain ⟨ε,hε,hεK⟩ := hKA.exists_ball_analyticOnNhd
  obtain ⟨W,_,hW⟩ := triangleCusp_exponential_small nativeTriangle hε
  refine ⟨ε,max (max Y Z) W,hε,K ∘ A,hεK,fun z hz => ?_⟩
  have hzY : Y < (cuspParameter z).im := (le_max_left _ _).trans (le_max_left _ _) |>.trans_lt hz
  have hzZ : Z < (cuspParameter z).im := (le_max_right _ _).trans (le_max_left _ _) |>.trans_lt hz
  have hzW : W < (cuspParameter z).im := (le_max_right _ _).trans_lt hz
  refine ⟨hW z hzW,?_⟩
  obtain ⟨hAz,hBz⟩ := hAB z hzZ
  have hH0 : nativeCoarseCoordinate z ≠ 0 := by
    intro h0
    rw [h0,inv_zero,hB0] at hBz
    exact Complex.exp_ne_zero _ hBz.symm
  simp only [Function.comp_apply,K,← hAz,RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hH0),inv_inv]
  exact hf z hzY

private theorem nativeSectionFunction_cusp (c : ℂ) (s : NativeCoefficientSection c) :
    CuspRegular (nativeSectionFunction c s) := by
  let i : RiemannSphere := OnePoint.infty
  have hi := (nativeLocalFrame i).center
  obtain ⟨Y,hY⟩ := (nativeLocalFrame i).cusp_frame hi
  obtain ⟨Z,hZ⟩ := nativeCoarseCoordinate_high_cusp (nativeCoefficientLine.domain i)
    ((nativeCoefficientLine.domain i).isOpen.mem_nhds hi)
  refine cuspRegular_of_sphere_germ (nativeSectionFunction c s) (s.coefficient i)
    ((s.holomorphic i).contMDiffAt ((nativeCoefficientLine.domain i).isOpen.mem_nhds hi)) (max Y Z) ?_
  intro z hz
  rw [nativeSectionFunction_local c s i z (hZ z ((le_max_right _ _).trans_lt hz))]
  have hframe := hY z ((le_max_left _ _).trans_lt hz)
  change c*(nativeLocalFrame i).origin z+s.coefficient i (nativeCoarseCoordinate z)*(nativeLocalFrame i).frame z=_
  rw [hframe.1,hframe.2,mul_zero,zero_add,mul_one]

private def nativeSectionToGlobal (c : ℂ) (s : NativeCoefficientSection c) :
    {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f} :=
  ⟨nativeSectionFunction c s,nativeSectionFunction_holomorphic c s,nativeSectionFunction_cusp c s,
    nativeSectionFunction_covariant c s⟩

private theorem nativeSectionToGlobal_toSection (c : ℂ)
    (f : {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f}) :
    nativeSectionToGlobal c (nativeGlobalToSection c f)=f := by
  apply Subtype.ext
  funext z
  exact ((nativeGlobalCoefficient_spec c f (nativeCoarseCoordinate z)).2.2 z (nativeLocalFrame _).center).symm

private theorem nativeGlobalToSection_toGlobal (c : ℂ) (s : NativeCoefficientSection c) :
    nativeGlobalToSection c (nativeSectionToGlobal c s)=s := by
  apply NativeCoefficientSection.ext
  funext i x
  have hEq := nativeFrameCoefficient_unique (nativeCoefficientLine.domain i) (nativeLocalFrame i).frame
    (nativeLocalFrame i).frame_nonzero
    ((nativeGlobalToSection c (nativeSectionToGlobal c s)).coefficient i) (s.coefficient i)
    ((nativeGlobalToSection c (nativeSectionToGlobal c s)).holomorphic i) (s.holomorphic i) (by
      intro z hz
      have h1 := (nativeGlobalCoefficient_spec c (nativeSectionToGlobal c s) i).2.2 z hz
      have h2 := nativeSectionFunction_local c s i z hz
      change nativeGlobalCoefficient c (nativeSectionToGlobal c s) i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=
        s.coefficient i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z
      change nativeSectionFunction c s z=_ at h1
      linear_combination -h1+h2)
  by_cases hx : x ∈ nativeCoefficientLine.domain i
  · exact hEq hx
  · rw [(nativeGlobalToSection c (nativeSectionToGlobal c s)).outside i x hx,s.outside i x hx]

private def nativeSectionEquiv (c : ℂ) :
    {f : UpperHalfPlane → ℂ // NativeGlobalCondition c f} ≃ NativeCoefficientSection c where
  toFun := nativeGlobalToSection c
  invFun := nativeSectionToGlobal c
  left_inv := nativeSectionToGlobal_toSection c
  right_inv := nativeGlobalToSection_toGlobal c

private def nativeHomogeneousGlobalEquiv :
    {f : UpperHalfPlane → ℂ // HomogeneousCondition f} ≃
      {f : UpperHalfPlane → ℂ // NativeGlobalCondition 0 f} where
  toFun := fun f => ⟨f.val,(nativeGlobalCondition_zero f.val).mpr f.property⟩
  invFun := fun f => ⟨f.val,(nativeGlobalCondition_zero f.val).mp f.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def nativeFirstGlobalEquiv :
    {f : UpperHalfPlane → ℂ // FirstAffineCondition f} ≃
      {f : UpperHalfPlane → ℂ // NativeGlobalCondition 1 f} where
  toFun := fun f => ⟨f.val,(nativeGlobalCondition_one f.val).mpr f.property⟩
  invFun := fun f => ⟨f.val,(nativeGlobalCondition_one f.val).mp f.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def nativeCoefficientLineSectionEquiv :
    NativeCoefficientSection 0 ≃ LineSection nativeCoefficientLine where
  toFun := fun s => {
    coefficient := s.coefficient
    holomorphic := s.holomorphic
    outside := s.outside
    overlap := fun i j x hi hj => by simpa only [zero_mul,add_zero] using s.overlap i j x hi hj }
  invFun := fun s => {
    coefficient := s.coefficient
    holomorphic := s.holomorphic
    outside := s.outside
    overlap := fun i j x hi hj => by simpa only [zero_mul,add_zero] using s.overlap i j x hi hj }
  left_inv := by intro s; cases s; rfl
  right_inv := by intro s; cases s; rfl

private def nativeCoefficientTorsorSectionEquiv :
    NativeCoefficientSection 1 ≃ TorsorSection nativeFirstTorsor where
  toFun := fun s => {
    coefficient := s.coefficient
    holomorphic := s.holomorphic
    outside := s.outside
    overlap := fun i j x hi hj => by simpa only [one_mul] using s.overlap i j x hi hj }
  invFun := fun s => {
    coefficient := s.coefficient
    holomorphic := s.holomorphic
    outside := s.outside
    overlap := fun i j x hi hj => by simpa only [one_mul] using s.overlap i j x hi hj }
  left_inv := by intro s; cases s; rfl
  right_inv := by intro s; cases s; rfl

/-- Homogeneous equivariant functions are holomorphic sections of their coefficient line. -/
def nativeHomogeneousSectionEquiv : {f : UpperHalfPlane → ℂ // HomogeneousCondition f} ≃
    LineSection nativeCoefficientLine :=
  nativeHomogeneousGlobalEquiv.trans ((nativeSectionEquiv 0).trans nativeCoefficientLineSectionEquiv)

/-- A homogeneous section recovers its upstairs function in every coefficient frame. -/
theorem nativeHomogeneousSectionEquiv_apply
    (f : {f : UpperHalfPlane → ℂ // HomogeneousCondition f}) (i : RiemannSphere) (z : UpperHalfPlane)
    (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    f.val z = (nativeHomogeneousSectionEquiv f).coefficient i (nativeCoarseCoordinate z) * nativeCoefficientFrame i z := by
  change f.val z=nativeGlobalCoefficient 0 (nativeHomogeneousGlobalEquiv f) i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z
  have hh := (nativeGlobalCoefficient_spec 0 (nativeHomogeneousGlobalEquiv f) i).2.2 z hz
  change f.val z=0*nativeFirstLocalSolution i z+
    nativeGlobalCoefficient 0 (nativeHomogeneousGlobalEquiv f) i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z at hh
  simpa only [zero_mul,zero_add] using hh

/-- First affine equivariant functions are holomorphic sections of the affine coefficient torsor. -/
def nativeFirstSectionEquiv : {f : UpperHalfPlane → ℂ // FirstAffineCondition f} ≃
    TorsorSection nativeFirstTorsor :=
  nativeFirstGlobalEquiv.trans ((nativeSectionEquiv 1).trans nativeCoefficientTorsorSectionEquiv)

/-- A first affine section recovers its upstairs function from its local affine origin and coefficient. -/
theorem nativeFirstSectionEquiv_apply
    (f : {f : UpperHalfPlane → ℂ // FirstAffineCondition f}) (i : RiemannSphere) (z : UpperHalfPlane)
    (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    f.val z = nativeFirstLocalSolution i z +
      (nativeFirstSectionEquiv f).coefficient i (nativeCoarseCoordinate z) * nativeCoefficientFrame i z := by
  change f.val z=nativeFirstLocalSolution i z+
    nativeGlobalCoefficient 1 (nativeFirstGlobalEquiv f) i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z
  have hh := (nativeGlobalCoefficient_spec 1 (nativeFirstGlobalEquiv f) i).2.2 z hz
  change f.val z=1*nativeFirstLocalSolution i z+
    nativeGlobalCoefficient 1 (nativeFirstGlobalEquiv f) i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z at hh
  simpa only [one_mul] using hh

/-- Each coefficient frame is holomorphic over its coarse domain. -/
theorem nativeCoefficientFrame_holomorphic (i : RiemannSphere) :
    HolOn baseAtlas.charts complexCharts (nativeCoefficientFrame i)
      {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i} :=
  (nativeLocalFrame i).frame_holomorphic

/-- Every coefficient frame meeting infinity is one sufficiently high in the cusp. -/
theorem nativeCoefficientFrame_at_cusp (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeCoefficientLine.domain i) :
    ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → nativeCoefficientFrame i z=1 := by
  obtain ⟨Y,hY⟩ := (nativeLocalFrame i).cusp_frame hi
  exact ⟨Y,fun z hz => (hY z hz).1⟩

/-- A local homogeneous function has a unique coefficient in a native frame. -/
theorem nativeCoefficientFrame_descend (i : RiemannSphere)
    (U : TopologicalSpace.Opens RiemannSphere) (hUi : U ≤ nativeCoefficientLine.domain i)
    (f : UpperHalfPlane → ℂ)
    (hf : HolOn baseAtlas.charts complexCharts f {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U})
    (h1 : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (Center.Native.a₁•z) = -f z/scalarLift z)
    (h2 : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (Center.Native.a₂•z) = f z/scalarLift z)
    (hc : OnePoint.infty ∈ U → CuspRegular f) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k U ∧
      (∀ a, a ∉ U → k a=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
        f z=k (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) ∧
      (∀ h : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts h U →
        (∀ a, a ∉ U → h a=0) →
        (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
          f z=h (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) → h=k) := by
  apply nativeLocalFrame_coefficient i (nativeLocalFrame i) U hUi f hf ?_ hc
  intro g
  induction g using Center.Native.gamma_induction with
  | h1 => intro z hz; simp only [one_smul,nativeLineTransport_one]
  | ha₁ =>
    intro z hz
    simpa only [nativeLineTransport_first,zero_sub] using h1 z hz
  | ha₂ =>
    intro z hz
    simpa only [nativeLineTransport_second,zero_add] using h2 z hz
  | hmul a b ha hb =>
    intro z hz
    have hbz : (nativeCoarseCoordinate (b•z) : RiemannSphere) ∈ U := by
      rwa [nativeCoarseCoordinate_invariant]
    rw [mul_smul,ha (b•z) hbz,hb z hz,nativeLineTransport_mul]

/-- Holomorphic coefficients agreeing in an upstairs frame agree downstairs. -/
theorem nativeCoefficientFrame_unique (i : RiemannSphere)
    (U : TopologicalSpace.Opens RiemannSphere) (hUi : U ≤ nativeCoefficientLine.domain i)
    (f g : RiemannSphere → ℂ)
    (hf : HolOn sphereAtlas.charts complexCharts f U)
    (hg : HolOn sphereAtlas.charts complexCharts g U)
    (he : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U →
      f (nativeCoarseCoordinate z)*nativeCoefficientFrame i z =
        g (nativeCoarseCoordinate z)*nativeCoefficientFrame i z) : EqOn f g U :=
  nativeFrameCoefficient_unique U (nativeCoefficientFrame i)
    (fun z hz => (nativeLocalFrame i).frame_nonzero z (hUi hz)) f g hf hg he

/-- The coarse coordinate tends to infinity along the primitive cusp. -/
theorem nativeCoarseCoordinate_tendsto_cusp :
    Tendsto (fun s : UpperHalfPlane =>
      (nativeCoarseCoordinate (nativeCuspHomeomorph.symm s) : RiemannSphere))
      UpperHalfPlane.atImInfty (𝓝 OnePoint.infty) := by
  intro V hV
  obtain ⟨Y,hY⟩ := nativeCoarseCoordinate_high_cusp V hV
  apply (UpperHalfPlane.atImInfty_mem _).mpr
  refine ⟨Y+1,fun s hs => hY _ ?_⟩
  have hc : cuspParameter (nativeCuspHomeomorph.symm s)=(s : ℂ) :=
    congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
  rw [hc]
  change Y < s.im
  linarith

/-- Every finite coarse value has an upstairs representative. -/
theorem nativeCoarseCoordinate_onto : Surjective nativeCoarseCoordinate :=
  nativeCoarseCoordinate_surjective

/-- A coarse image pulls back to the union of native translates. -/
theorem nativeOrbitSaturation_coarse (U : Set UpperHalfPlane) :
    nativeCoarseCoordinate ⁻¹' (nativeCoarseCoordinate '' U)=nativeOrbitSaturation U :=
  nativeCoarseCoordinate_saturation U

/-- The native coarse coordinate maps open sets to open sets. -/
theorem nativeCoarseCoordinate_isOpenMap : IsOpenMap nativeCoarseCoordinate := nativeCoarseCoordinate_open

/-- A neighborhood of infinity is represented by points high in the primitive cusp. -/
theorem nativeCoarseCusp_neighborhood (Y : ℝ) :
    ∃ V : TopologicalSpace.Opens RiemannSphere, OnePoint.infty ∈ V ∧
      ∀ z : UpperHalfPlane, (nativeCoarseCoordinate z : RiemannSphere) ∈ V →
        ∃ w : UpperHalfPlane, Y < (cuspParameter w).im ∧
          nativeCoarseCoordinate w=nativeCoarseCoordinate z := nativeCusp_sphere_neighborhood Y

/-- Subtraction preserves holomorphic primitive-cusp expansions. -/
theorem nativeCuspRegular_sub {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g) : CuspRegular (fun z => f z-g z) := cuspRegular_sub hf hg

/-- A function constant sufficiently high in the cusp has a regular cusp expansion. -/
theorem nativeCuspRegular_of_constant_high (f : UpperHalfPlane → ℂ) (c : ℂ)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=c) : CuspRegular f :=
  cuspRegular_of_constant_high f c Y hf

/-- A native coefficient frame is nonzero away from the elliptic fibres. -/
theorem nativeCoefficientFrame_nonzero (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (h0 : nativeCoarseCoordinate z ≠ 0) (h1 : nativeCoarseCoordinate z ≠ 1) :
    nativeCoefficientFrame i z ≠ 0 := (nativeLocalFrame i).frame_nonzero z hi h0 h1

/-- Native coefficient frames satisfy the two homogeneous generator laws. -/
theorem nativeCoefficientFrame_generators (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    nativeCoefficientFrame i (Center.Native.a₁•z) = -nativeCoefficientFrame i z/scalarLift z ∧
    nativeCoefficientFrame i (Center.Native.a₂•z) = nativeCoefficientFrame i z/scalarLift z := by
  constructor
  · simpa only [nativeCoefficientFrame,nativeLineTransport_first,zero_sub] using
      (nativeLocalFrame i).frame_covariant Center.Native.a₁ z hi
  · simpa only [nativeCoefficientFrame,nativeLineTransport_second,zero_add] using
      (nativeLocalFrame i).frame_covariant Center.Native.a₂ z hi

/-- A holomorphic coarse germ at infinity gives a regular primitive-cusp expansion. -/
theorem nativeCuspRegular_of_sphere_germ (f : UpperHalfPlane → ℂ) (k : RiemannSphere → ℂ)
    (hk : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 k OnePoint.infty)
    (Y : ℝ) (hf : ∀ z, Y < (cuspParameter z).im → f z=k (nativeCoarseCoordinate z)) :
    CuspRegular f := cuspRegular_of_sphere_germ f k hk Y hf

end Center.Native.Complex
end
