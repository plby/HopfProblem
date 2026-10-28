/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FirstExtension

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def SecondAffineCondition (f : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts f ∧ CuspRegular (fun z => f z+scalarLift z) ∧
  (∀ z, f (Center.Native.a₁ • z)-f z = 2-6*(1-firstAffineFunction z)^2/scalarLift z) ∧
  (∀ z, f (Center.Native.a₂ • z)-f z = -3-6*firstAffineFunction z^2/scalarLift z)
def NormalizedSecondAffineCondition (f : UpperHalfPlane → ℂ) : Prop :=
  SecondAffineCondition f ∧ ∃ ε Y : ℝ, 0 < ε ∧ ∃ b : ℂ → ℂ,
    AnalyticOnNhd ℂ b (Metric.ball 0 ε) ∧ b 0=0 ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
      f z+scalarLift z=b (cuspExponential z)

private def secondFirstStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₁•p.1,p.2+2-6*(1-firstAffineFunction p.1)^2/scalarLift p.1)

private def secondSecondStep (p : UpperHalfPlane × ℂ) : UpperHalfPlane × ℂ :=
  (Center.Native.a₂•p.1,p.2-3-6*firstAffineFunction p.1^2/scalarLift p.1)

private theorem secondFirstStep_cycle (p : UpperHalfPlane × ℂ) : secondFirstStep^[3] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondFirstStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g•p.1) Center.Native.a₁_pow_three
  · have he := congrArg (fun t : ℂ × ℂ × ℂ => t.2.2)
      (native_transform_orders (scalarLift p.1) (firstAffineFunction p.1) p.2
        (ne_of_lt (scalarLift_spec.2.1 p.1))).1
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondFirstStep,
      firstTransform,scalarLift_spec.2.2.2.1,firstAffineFunction_spec.2.2.1] using he

private theorem secondSecondStep_cycle (p : UpperHalfPlane × ℂ) : secondSecondStep^[4] p=p := by
  apply Prod.ext
  · simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondSecondStep,
      pow_succ,pow_zero,mul_one,mul_smul,one_smul] using
      congrArg (fun g : Center.Native.Γ => g•p.1) Center.Native.a₂_pow_four
  · have he := congrArg (fun t : ℂ × ℂ × ℂ => t.2.2)
      (native_transform_orders (scalarLift p.1) (firstAffineFunction p.1) p.2
        (ne_of_lt (scalarLift_spec.2.1 p.1))).2
    simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,secondSecondStep,
      secondTransform,scalarLift_spec.2.2.2.2,firstAffineFunction_spec.2.2.2] using he

private def secondFirstEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := secondFirstStep
  invFun := secondFirstStep^[2]
  left_inv p := by simpa only [Function.iterate_succ_apply] using secondFirstStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using secondFirstStep_cycle p

private def secondSecondEquiv : Equiv.Perm (UpperHalfPlane × ℂ) where
  toFun := secondSecondStep
  invFun := secondSecondStep^[3]
  left_inv p := by simpa only [Function.iterate_succ_apply] using secondSecondStep_cycle p
  right_inv p := by simpa only [Function.iterate_succ_apply'] using secondSecondStep_cycle p

private theorem secondFirstEquiv_order : secondFirstEquiv^3=1 := by
  apply Equiv.ext
  exact secondFirstStep_cycle

private theorem secondSecondEquiv_order : secondSecondEquiv^4=1 := by
  apply Equiv.ext
  exact secondSecondStep_cycle

private def nativeSecondAction : Center.Native.Γ →* Equiv.Perm (UpperHalfPlane × ℂ) :=
  Center.Native.Γ.lift secondFirstEquiv secondSecondEquiv secondFirstEquiv_order secondSecondEquiv_order

private theorem nativeSecondAction_first (p : UpperHalfPlane × ℂ) :
    nativeSecondAction Center.Native.a₁ p=(Center.Native.a₁•p.1,p.2+2-6*(1-firstAffineFunction p.1)^2/scalarLift p.1) := by
  rw [nativeSecondAction,Center.Native.Γ.lift_a₁]
  rfl

private theorem nativeSecondAction_second (p : UpperHalfPlane × ℂ) :
    nativeSecondAction Center.Native.a₂ p=(Center.Native.a₂•p.1,p.2-3-6*firstAffineFunction p.1^2/scalarLift p.1) := by
  rw [nativeSecondAction,Center.Native.Γ.lift_a₂]
  rfl

private theorem nativeSecondAction_base (g : Center.Native.Γ) (p : UpperHalfPlane × ℂ) :
    (nativeSecondAction g p).1=g•p.1 := by
  induction g using Center.Native.gamma_induction generalizing p with
  | h1 => simp
  | ha₁ => rw [nativeSecondAction_first]
  | ha₂ => rw [nativeSecondAction_second]
  | hmul a b ha hb => rw [map_mul,Equiv.Perm.mul_apply,ha,hb,mul_smul]

private def nativeSecondShift (g : Center.Native.Γ) (z : UpperHalfPlane) : ℂ :=
  (nativeSecondAction g (z,0)).2

private theorem nativeSecondAction_translate (g : Center.Native.Γ) (z : UpperHalfPlane) (w : ℂ) :
    (nativeSecondAction g (z,w)).2=w+nativeSecondShift g z := by
  induction g using Center.Native.gamma_induction generalizing z w with
  | h1 => simp [nativeSecondShift]
  | ha₁ => simp only [nativeSecondShift,nativeSecondAction_first,zero_add]; ring
  | ha₂ => simp only [nativeSecondShift,nativeSecondAction_second,zero_sub]; ring
  | hmul a b ha hb =>
    change (nativeSecondAction (a*b) (z,w)).2=w+(nativeSecondAction (a*b) (z,0)).2
    simp only [map_mul,Equiv.Perm.mul_apply]
    have hleft : nativeSecondAction b (z,w)=(b•z,w+nativeSecondShift b z) :=
      Prod.ext (nativeSecondAction_base b _) (hb z w)
    have hright : nativeSecondAction b (z,0)=(b•z,nativeSecondShift b z) :=
      Prod.ext (nativeSecondAction_base b _) rfl
    rw [hleft,hright,ha,ha]
    ring

private theorem nativeSecondShift_one (z : UpperHalfPlane) : nativeSecondShift 1 z=0 := by
  simp [nativeSecondShift]

private theorem nativeSecondShift_mul (g h : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeSecondShift (g*h) z=nativeSecondShift h z+nativeSecondShift g (h•z) := by
  change (nativeSecondAction (g*h) (z,0)).2=_
  rw [map_mul,Equiv.Perm.mul_apply]
  have he : nativeSecondAction h (z,0)=(h•z,nativeSecondShift h z) :=
    Prod.ext (nativeSecondAction_base h _) rfl
  rw [he,nativeSecondAction_translate]

private theorem nativeSecondShift_holomorphic (g : Center.Native.Γ) :
    Hol baseAtlas.charts complexCharts (nativeSecondShift g) := by
  have hn (z : UpperHalfPlane) : scalarLift z ≠ 0 := by
    intro h
    have hh := scalarLift_spec.2.1 z
    simp [h] at hh
  induction g using Center.Native.gamma_induction with
  | h1 =>
    have he : nativeSecondShift 1=fun _ => 0 := funext nativeSecondShift_one
    rw [he]
    exact contMDiff_const
  | ha₁ =>
    have he : nativeSecondShift Center.Native.a₁=fun z => 2-6*(1-firstAffineFunction z)^2/scalarLift z := by
      funext z
      simp only [nativeSecondShift,nativeSecondAction_first,zero_add]
    rw [he]
    exact contMDiff_const.sub ((contMDiff_const.mul ((contMDiff_const.sub firstAffineFunction_spec.1).pow 2)).div₀
      scalarLift_spec.1 hn)
  | ha₂ =>
    have he : nativeSecondShift Center.Native.a₂=fun z => -3-6*firstAffineFunction z^2/scalarLift z := by
      funext z
      simp only [nativeSecondShift,nativeSecondAction_second,zero_sub]
    rw [he]
    exact contMDiff_const.sub ((contMDiff_const.mul (firstAffineFunction_spec.1.pow 2)).div₀ scalarLift_spec.1 hn)
  | hmul a b ha hb =>
    exact (hb.add (ha.comp (nativeTriangle.holomorphic b))).congr (fun z => nativeSecondShift_mul a b z)

private theorem nativeSecondShift_product (z : UpperHalfPlane) :
    nativeSecondShift (Center.Native.a₁*Center.Native.a₂) z = -1 := by
  have hn : scalarLift z ≠ 0 := by
    intro h
    have hh := scalarLift_spec.2.1 z
    simp [h] at hh
  have he := congrArg (fun p : ℂ × ℂ × ℂ => p.2.2)
    (native_transform_product (scalarLift z) (firstAffineFunction z) 0 hn)
  change (nativeSecondAction (Center.Native.a₁*Center.Native.a₂) (z,0)).2=_
  rw [map_mul,Equiv.Perm.mul_apply,nativeSecondAction_second,nativeSecondAction_first]
  simpa only [firstTransform,secondTransform,scalarLift_spec.2.2.2.2,firstAffineFunction_spec.2.2.2,zero_sub] using he

private theorem nativeSecondShift_cusp (z : UpperHalfPlane) : nativeSecondShift Center.Native.a₀ z=1 := by
  have he := nativeSecondShift_mul (Center.Native.a₁*Center.Native.a₂) Center.Native.a₀ z
  rw [nativeSecondShift_product] at he
  have hcancel : (Center.Native.a₁*Center.Native.a₂)*Center.Native.a₀=1 := mul_inv_cancel _
  rw [hcancel,nativeSecondShift_one] at he
  linear_combination -he

private def nativeSecondCompatible (f : UpperHalfPlane → ℂ) : Subgroup Center.Native.Γ where
  carrier := {g | ∀ z, f (g•z)=f z+nativeSecondShift g z}
  one_mem' := by simp only [mem_ofPred_eq,one_smul,nativeSecondShift_one,add_zero,implies_true]
  mul_mem' := by
    intro a b ha hb z
    rw [mul_smul,ha,hb,nativeSecondShift_mul]
    ring
  inv_mem' := by
    intro g hg z
    have he := hg (g⁻¹•z)
    rw [smul_inv_smul] at he
    have hc := nativeSecondShift_mul g g⁻¹ z
    rw [mul_inv_cancel,nativeSecondShift_one] at hc
    linear_combination -he+hc

private theorem nativeSecondCompatible_zpowers (f : UpperHalfPlane → ℂ) (g : Center.Native.Γ)
    (hf : ∀ z, f (g•z)=f z+nativeSecondShift g z) :
    ∀ h ∈ Subgroup.zpowers g, ∀ z, f (h•z)=f z+nativeSecondShift h z := by
  exact fun h hh => (Subgroup.zpowers_le.mpr hf : Subgroup.zpowers g ≤ nativeSecondCompatible f) hh

private theorem nativeSecond_cusp_solution :
    ∀ g ∈ Subgroup.zpowers Center.Native.a₀, ∀ z,
      -scalarLift (g•z) = -scalarLift z+nativeSecondShift g z := by
  apply nativeSecondCompatible_zpowers (fun z => -scalarLift z) Center.Native.a₀
  intro z
  rw [scalarLift_cusp_translation,nativeSecondShift_cusp]
  ring

private def nativeSecondAverage (g : Center.Native.Γ) (m : ℕ) (z : UpperHalfPlane) : ℂ :=
  -((m : ℂ)⁻¹*∑ j ∈ Finset.range m, nativeSecondShift (g^j) z)

private theorem nativeSecondAverage_holomorphic (g : Center.Native.Γ) (m : ℕ) :
    Hol baseAtlas.charts complexCharts (nativeSecondAverage g m) := by
  have hh (n : ℕ) : Hol baseAtlas.charts complexCharts (fun z => ∑ j ∈ Finset.range n, nativeSecondShift (g^j) z) := by
    induction n with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact contMDiff_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (nativeSecondShift_holomorphic (g^n))
  exact (contMDiff_const.mul (hh m)).neg

private theorem nativeSecondAverage_covariant (g : Center.Native.Γ) (m : ℕ)
    (hm : 0 < m) (hgm : g^m=1) (z : UpperHalfPlane) :
    nativeSecondAverage g m (g•z)=nativeSecondAverage g m z+nativeSecondShift g z := by
  have he (j : ℕ) : nativeSecondShift (g^j) (g•z)=nativeSecondShift (g^(j+1)) z-nativeSecondShift g z := by
    rw [pow_succ,nativeSecondShift_mul]
    ring
  have hs : ∑ j ∈ Finset.range m, nativeSecondShift (g^(j+1)) z=
      ∑ j ∈ Finset.range m, nativeSecondShift (g^j) z := by
    have hleft := Finset.sum_range_succ (fun j => nativeSecondShift (g^j) z) m
    have hright := Finset.sum_range_succ' (fun j => nativeSecondShift (g^j) z) m
    rw [hgm,nativeSecondShift_one,add_zero] at hleft
    simp only [pow_zero,nativeSecondShift_one,add_zero] at hright
    exact hright.symm.trans hleft
  have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [nativeSecondAverage,he,Finset.sum_sub_distrib,hs,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring


private def nativeSecondTransport (g : Center.Native.Γ) (z : UpperHalfPlane) (v : ℂ) : ℂ :=
  v+nativeSecondShift g z

private theorem nativeSecondTransport_one (z : UpperHalfPlane) (v : ℂ) :
    nativeSecondTransport 1 z v=v := by simp [nativeSecondTransport,nativeSecondShift_one]

private theorem nativeSecondTransport_mul (g h : Center.Native.Γ) (z : UpperHalfPlane) (v : ℂ) :
    nativeSecondTransport (g*h) z v=nativeSecondTransport g (h•z) (nativeSecondTransport h z v) := by
  simp only [nativeSecondTransport,nativeSecondShift_mul]
  ring

private def nativeSecondExtension (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ := by
  classical
  exact if h : z ∈ nativeOrbitSaturation U then
    nativeSecondTransport h.choose h.choose_spec.choose (f h.choose_spec.choose)
  else 0

private theorem nativeSecondExtension_formula (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeSecondTransport g z (f z))
    (g : Center.Native.Γ) (z : UpperHalfPlane) (hz : z ∈ U) :
    nativeSecondExtension U f (g•z)=nativeSecondTransport g z (f z) := by
  have h : g•z ∈ nativeOrbitSaturation U := ⟨g,z,hz,rfl⟩
  rw [nativeSecondExtension,dif_pos h]
  let k := h.choose
  let w := h.choose_spec.choose
  have hw : w ∈ U := h.choose_spec.choose_spec.1
  have hkw : k•w=g•z := h.choose_spec.choose_spec.2
  have he : (k⁻¹*g)•z=w := by rw [mul_smul,←hkw,inv_smul_smul]
  have hfw := hf (k⁻¹*g) z hz (he.symm ▸ hw)
  rw [he] at hfw
  change nativeSecondTransport k w (f w)=_
  rw [hfw,←he,←nativeSecondTransport_mul,mul_inv_cancel_left]

private theorem nativeSecondExtension_restrict (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeSecondTransport g z (f z)) :
    EqOn (nativeSecondExtension U f) f U := by
  intro z hz
  simpa only [one_smul,nativeSecondTransport_one] using nativeSecondExtension_formula U f hf 1 z hz

private theorem nativeSecondExtension_covariant (U : Set UpperHalfPlane) (f : UpperHalfPlane → ℂ)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeSecondTransport g z (f z))
    (g : Center.Native.Γ) (z : UpperHalfPlane) (hz : z ∈ nativeOrbitSaturation U) :
    nativeSecondExtension U f (g•z)=nativeSecondTransport g z (nativeSecondExtension U f z) := by
  obtain ⟨k,w,hw,rfl⟩ := hz
  rw [←mul_smul,nativeSecondExtension_formula U f hf (g*k) w hw,
    nativeSecondExtension_formula U f hf k w hw,nativeSecondTransport_mul]

private theorem nativeSecondExtension_holomorphic (U : Set UpperHalfPlane) (hU : IsOpen U)
    (f : UpperHalfPlane → ℂ) (hhol : HolOn baseAtlas.charts complexCharts f U)
    (hf : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U → f (g•z)=nativeSecondTransport g z (f z)) :
    HolOn baseAtlas.charts complexCharts (nativeSecondExtension U f) (nativeOrbitSaturation U) := by
  intro z hz
  obtain ⟨g,w,hw,rfl⟩ := hz
  have hinv : Hol baseAtlas.charts baseAtlas.charts (fun z => g⁻¹•z) := nativeTriangle.holomorphic g⁻¹
  have hfhol : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun z => f (g⁻¹•z)) (g•w) := by
    apply ContMDiffAt.comp (g•w) _ (hinv (g•w))
    rw [inv_smul_smul]
    exact hhol.contMDiffAt (hU.mem_nhds hw)
  have hmodel : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun z => nativeSecondTransport g (g⁻¹•z) (f (g⁻¹•z))) (g•w) :=
    hfhol.add ((nativeSecondShift_holomorphic g).comp hinv (g•w))
  apply ContMDiffAt.contMDiffWithinAt
  apply hmodel.congr_of_eventuallyEq
  have hnear : ∀ᶠ z in 𝓝 (g•w), g⁻¹•z ∈ U := by
    apply hinv.continuous.continuousAt.eventually
    simpa only [inv_smul_smul] using (show ∀ᶠ y in 𝓝 w, y ∈ U from hU.mem_nhds hw)
  filter_upwards [hnear] with z hz
  simpa only [smul_inv_smul] using nativeSecondExtension_formula U f hf g (g⁻¹•z) hz

private theorem nativeSecond_local_section (p : UpperHalfPlane) (g : Center.Native.Γ)
    (m : ℕ) (hm : 0 < m) (hgm : g^m=1)
    (hstab : MulAction.stabilizer Center.Native.Γ p=Subgroup.zpowers g) :
    ∃ U : TopologicalSpace.Opens UpperHalfPlane, p ∈ U ∧ ∃ B : UpperHalfPlane → ℂ,
      HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation U) ∧
      ∀ h z, z ∈ nativeOrbitSaturation U → B (h•z)=B z+nativeSecondShift h z := by
  obtain ⟨V,hV,hreturn⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Center.Native.Γ p
  obtain ⟨U,hUV,hU,hp⟩ := mem_nhds_iff.mp hV
  let b := nativeSecondAverage g m
  have hcompat : ∀ h : Center.Native.Γ, ∀ z ∈ U, h•z ∈ U → b (h•z)=nativeSecondTransport h z (b z) := by
    intro h z hz hhz
    have hh : h ∈ Subgroup.zpowers g := hstab ▸ hreturn h ⟨h•z,⟨z,hUV hz,rfl⟩,hUV hhz⟩
    exact nativeSecondCompatible_zpowers b g (nativeSecondAverage_covariant g m hm hgm) h hh z
  exact ⟨⟨U,hU⟩,hp,nativeSecondExtension U b,
    nativeSecondExtension_holomorphic U hU b (nativeSecondAverage_holomorphic g m).contMDiffOn hcompat,
    nativeSecondExtension_covariant U b hcompat⟩

private theorem nativeSecond_finite_local_section (a : ℂ) :
    ∃ p : UpperHalfPlane, nativeCoarseCoordinate p=a ∧
      ∃ U : TopologicalSpace.Opens UpperHalfPlane, p ∈ U ∧ ∃ B : UpperHalfPlane → ℂ,
        HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation U) ∧
        ∀ h z, z ∈ nativeOrbitSaturation U → B (h•z)=B z+nativeSecondShift h z := by
  by_cases h0 : a=0
  · subst a
    exact ⟨nativeFirstPoint,nativeCoarseCoordinate_values.1,nativeSecond_local_section nativeFirstPoint Center.Native.a₁
      3 (by norm_num) Center.Native.a₁_pow_three nativeTriangle_first_stabilizer⟩
  by_cases h1 : a=1
  · subst a
    exact ⟨nativeSecondPoint,nativeCoarseCoordinate_values.2,nativeSecond_local_section nativeSecondPoint Center.Native.a₂
      4 (by norm_num) Center.Native.a₂_pow_four nativeTriangle_second_stabilizer⟩
  obtain ⟨p,hp⟩ := nativeCoarseCoordinate_onto a
  have hstab : MulAction.stabilizer Center.Native.Γ p=⊥ := by
    apply nativeTriangle_other_stabilizers p
    · intro h
      have he := (triangleCoordinate_orbits nativeTriangle p nativeFirstPoint).mpr h
      exact h0 (hp.symm.trans (he.trans nativeCoarseCoordinate_values.1))
    · intro h
      have he := (triangleCoordinate_orbits nativeTriangle p nativeSecondPoint).mpr h
      exact h1 (hp.symm.trans (he.trans nativeCoarseCoordinate_values.2))
  refine ⟨p,hp,nativeSecond_local_section p 1 1 (by norm_num) (by simp) ?_⟩
  simpa only [Subgroup.zpowers_one_eq_bot] using hstab

private theorem nativeSecond_cusp_local_section :
    ∃ B : UpperHalfPlane → ℂ,
      HolOn baseAtlas.charts complexCharts B (nativeOrbitSaturation {z | 2 < (cuspParameter z).im}) ∧
      (∀ h z, z ∈ nativeOrbitSaturation {z | 2 < (cuspParameter z).im} →
        B (h•z)=B z+nativeSecondShift h z) ∧
      ∀ z, 2 < (cuspParameter z).im → B z = -scalarLift z := by
  let U : Set UpperHalfPlane := {z | 2 < (cuspParameter z).im}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.comp cuspParameter_holomorphic.continuous)
  have hcompat : ∀ g : Center.Native.Γ, ∀ z ∈ U, g•z ∈ U →
      -scalarLift (g•z)=nativeSecondTransport g z (-scalarLift z) := by
    intro g z hz hgz
    exact nativeSecond_cusp_solution g (nativeTriangleCusp_precisely_invariant g ⟨z,hz,hgz⟩) z
  refine ⟨nativeSecondExtension U (fun z => -scalarLift z),
    nativeSecondExtension_holomorphic U hU _ scalarLift_spec.1.neg.contMDiffOn hcompat,
    nativeSecondExtension_covariant U _ hcompat,?_⟩
  exact nativeSecondExtension_restrict U _ hcompat


private theorem nativeInvariant_frame_cusp (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeCoefficientLine.domain i) (f : UpperHalfPlane → ℂ)
    (hf : CuspRegular f) : CuspRegular (fun z => f z*nativeCoefficientFrame i z) := by
  obtain ⟨ε,Y,hε,m,hm,hf⟩ := hf
  obtain ⟨Z,hZ⟩ := nativeCoefficientFrame_at_cusp i hi
  refine ⟨ε,max Y Z,hε,m,hm,fun z hz => ⟨(hf z ((le_max_left _ _).trans_lt hz)).1,?_⟩⟩
  change f z*nativeCoefficientFrame i z=m (cuspExponential z)
  rw [hZ z ((le_max_right _ _).trans_lt hz),mul_one]
  exact (hf z ((le_max_left _ _).trans_lt hz)).2

private theorem nativeInvariant_descend (i : RiemannSphere) (U : TopologicalSpace.Opens RiemannSphere)
    (hUi : U ≤ nativeCoefficientLine.domain i) (f : UpperHalfPlane → ℂ)
    (hf : HolOn baseAtlas.charts complexCharts f {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U})
    (hcov : ∀ (g : Center.Native.Γ) (z : UpperHalfPlane), (nativeCoarseCoordinate z : RiemannSphere) ∈ U → f (g•z)=f z)
    (hc : OnePoint.infty ∈ U → CuspRegular f) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k U ∧
      (∀ x, x ∉ U → k x=0) ∧
      (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U → f z=k (nativeCoarseCoordinate z)) ∧
      (∀ h : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts h U →
        (∀ x, x ∉ U → h x=0) →
        (∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U → f z=h (nativeCoarseCoordinate z)) → h=k) := by
  obtain ⟨k,hk,hout,he,_⟩ := nativeCoefficientFrame_descend i U hUi (fun z => f z*nativeCoefficientFrame i z)
    (hf.mul ((nativeCoefficientFrame_holomorphic i).mono (fun _ hz => hUi hz))) (by
      intro z hz
      rw [hcov Center.Native.a₁ z hz,(nativeCoefficientFrame_generators i z (hUi hz)).1]
      ring) (by
      intro z hz
      rw [hcov Center.Native.a₂ z hz,(nativeCoefficientFrame_generators i z (hUi hz)).2]
      ring) (fun h => nativeInvariant_frame_cusp i (hUi h) f (hc h))
  let W : TopologicalSpace.Opens UpperHalfPlane :=
    ⟨{z | (nativeCoarseCoordinate z : RiemannSphere) ∈ U},
      U.isOpen.preimage (OnePoint.continuous_coe.comp nativeCoarseCoordinate_holomorphic.continuous)⟩
  have hplane : Dense (({0,1}:Set ℂ)ᶜ) := by
    simpa only [compl_eq_univ_sdiff] using dense_univ.sdiff_finite (Set.toFinite ({0,1}:Set ℂ))
  have hbase : Dense (nativeCoarseCoordinate ⁻¹' (({0,1}:Set ℂ)ᶜ)) :=
    hplane.preimage nativeCoarseCoordinate_isOpenMap
  have hdense : Dense ((Subtype.val : W → UpperHalfPlane) ⁻¹' (nativeCoarseCoordinate ⁻¹' (({0,1}:Set ℂ)ᶜ))) :=
    hbase.preimage W.isOpen.isOpenMap_subtype_val
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  have hkc : HolOn baseAtlas.charts complexCharts (fun z => k (nativeCoarseCoordinate z)) W :=
    hk.comp (hcoe.comp nativeCoarseCoordinate_holomorphic).contMDiffOn (fun _ hz => hz)
  have hvalue : ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ U → f z=k (nativeCoarseCoordinate z) := by
    have heq : (fun z : W => f z)=(fun z : W => k (nativeCoarseCoordinate z)) := by
      apply Continuous.ext_on hdense hf.continuousOn.domRestrict hkc.continuousOn.domRestrict
      intro z hz
      have h0 : nativeCoarseCoordinate z ≠ 0 := fun h => hz (by simp [h])
      have h1 : nativeCoarseCoordinate z ≠ 1 := fun h => hz (by simp [h])
      exact mul_right_cancel₀ (nativeCoefficientFrame_nonzero i z (hUi z.property) h0 h1) (he z z.property)
    exact fun z hz => congrFun heq ⟨z,hz⟩
  refine ⟨k,hk,hout,hvalue,?_⟩
  intro h hh hhout hhe
  have heq : EqOn h k U := nativeCoefficientFrame_unique i U hUi h k hh hk (fun z hz => by
    rw [←hhe z hz,←hvalue z hz])
  funext x
  by_cases hx : x ∈ U
  · exact heq hx
  · rw [hhout x hx,hout x hx]

private def nativeSecondFiniteDomain (U : TopologicalSpace.Opens UpperHalfPlane) :
    TopologicalSpace.Opens RiemannSphere :=
  ⟨((↑) : ℂ → RiemannSphere) '' (nativeCoarseCoordinate '' U),
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (nativeCoarseCoordinate_isOpenMap _ U.isOpen)⟩

private theorem nativeSecondFiniteDomain_preimage (U : TopologicalSpace.Opens UpperHalfPlane) (z : UpperHalfPlane) :
    (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondFiniteDomain U ↔ z ∈ nativeOrbitSaturation U := by
  change (nativeCoarseCoordinate z : RiemannSphere) ∈ ((↑) : ℂ → RiemannSphere) '' (nativeCoarseCoordinate '' U) ↔ _
  rw [←nativeOrbitSaturation_coarse]
  constructor
  · rintro ⟨a,ha,he⟩
    change nativeCoarseCoordinate z ∈ nativeCoarseCoordinate '' U
    rwa [OnePoint.coe_injective he] at ha
  · intro hz
    exact ⟨nativeCoarseCoordinate z,hz,rfl⟩

private structure NativeSecondLocalData (x : RiemannSphere) where
  domain : TopologicalSpace.Opens RiemannSphere
  center : x ∈ domain
  frameIndex : RiemannSphere
  domain_le : domain ≤ nativeCoefficientLine.domain frameIndex
  origin : UpperHalfPlane → ℂ
  holomorphic : HolOn baseAtlas.charts complexCharts origin
    {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ domain}
  covariant : ∀ g z, (nativeCoarseCoordinate z : RiemannSphere) ∈ domain →
    origin (g•z)=origin z+nativeSecondShift g z
  cusp : OnePoint.infty ∈ domain → CuspRegular (fun z => origin z+scalarLift z)

private theorem nativeSecondLocalData_exists (x : RiemannSphere) : Nonempty (NativeSecondLocalData x) := by
  obtain ⟨i,hi⟩ := nativeCoefficientLine.cover x
  by_cases hx : x=OnePoint.infty
  · subst x
    obtain ⟨V,hV,hrep⟩ := nativeCoarseCusp_neighborhood 2
    obtain ⟨B,hB,hcov,hhigh⟩ := nativeSecond_cusp_local_section
    let U := V ⊓ nativeCoefficientLine.domain i
    have hUS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ U) :
        z ∈ nativeOrbitSaturation {z | 2 < (cuspParameter z).im} := by
      rw [←nativeOrbitSaturation_coarse]
      obtain ⟨w,hw,he⟩ := hrep z hz.1
      exact ⟨w,hw,he⟩
    refine ⟨{
      domain := U,center := ⟨hV,hi⟩,frameIndex := i,domain_le := inf_le_right,
      origin := B,holomorphic := hB.mono hUS,covariant := fun g z hz => hcov g z (hUS z hz),cusp := ?_}⟩
    intro _
    apply nativeCuspRegular_of_constant_high _ 0 2
    intro z hz
    rw [hhigh z hz,neg_add_cancel]
  · obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
    obtain ⟨p,hp,V,hpV,B,hB,hcov⟩ := nativeSecond_finite_local_section a
    let U := nativeSecondFiniteDomain V ⊓ nativeCoefficientLine.domain i
    have hUS (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ U) :
        z ∈ nativeOrbitSaturation V := (nativeSecondFiniteDomain_preimage V z).mp hz.1
    refine ⟨{
      domain := U,center := ⟨⟨a,⟨p,hpV,hp⟩,rfl⟩,hi⟩,frameIndex := i,domain_le := inf_le_right,
      origin := B,holomorphic := hB.mono hUS,covariant := fun g z hz => hcov g z (hUS z hz),cusp := ?_}⟩
    rintro ⟨⟨a,_,ha⟩,_⟩
    exact False.elim (OnePoint.coe_ne_infty a ha)

private def nativeSecondLocalData (x : RiemannSphere) : NativeSecondLocalData x :=
  Classical.choice (nativeSecondLocalData_exists x)


/-- The invariant difference line of the second affine problem. -/
def nativeSecondLine : LineTransition sphereAtlas RiemannSphere where
  domain := fun i => (nativeSecondLocalData i).domain
  cover := fun x => ⟨x,(nativeSecondLocalData x).center⟩
  change := fun _ _ _ => 1
  holomorphic := fun _ _ => contMDiffOn_const
  nonzero := fun _ _ _ _ _ => one_ne_zero
  self := fun _ _ _ => rfl
  cocycle := by intros; exact one_mul 1

/-- The second difference line is the trivial line on the coarse sphere. -/
def nativeSecondLine_iso : LineIso nativeSecondLine (sphereLine 0) where
  coefficient := fun _ _ _ => 1
  holomorphic := fun _ _ => contMDiffOn_const
  nonzero := fun _ _ _ _ _ => one_ne_zero
  overlap := by intros; simp [nativeSecondLine,sphereLine]

private theorem nativeSecondTransition_exists (i j : RiemannSphere) :
    ∃ k : RiemannSphere → ℂ,
      HolOn sphereAtlas.charts complexCharts k (nativeSecondLine.domain i ⊓ nativeSecondLine.domain j) ∧
      (∀ x, x ∉ (nativeSecondLine.domain i ⊓ nativeSecondLine.domain j) → k x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i →
        (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain j →
        k (nativeCoarseCoordinate z)=(nativeSecondLocalData j).origin z-(nativeSecondLocalData i).origin z := by
  obtain ⟨k,hk,hout,he,_⟩ := nativeInvariant_descend (nativeSecondLocalData i).frameIndex
    (nativeSecondLine.domain i ⊓ nativeSecondLine.domain j)
    (fun _ hx => (nativeSecondLocalData i).domain_le hx.1)
    (fun z => (nativeSecondLocalData j).origin z-(nativeSecondLocalData i).origin z)
    (((nativeSecondLocalData j).holomorphic.mono (fun _ hz => hz.2)).sub
      ((nativeSecondLocalData i).holomorphic.mono (fun _ hz => hz.1))) (by
      intro g z hz
      rw [(nativeSecondLocalData j).covariant g z hz.2,(nativeSecondLocalData i).covariant g z hz.1]
      ring) (by
      intro h
      have hc := nativeCuspRegular_sub ((nativeSecondLocalData j).cusp h.2) ((nativeSecondLocalData i).cusp h.1)
      convert hc using 1
      funext z
      ring)
  exact ⟨k,hk,hout,fun z hi hj => (he z ⟨hi,hj⟩).symm⟩

private def nativeSecondTransition (i j : RiemannSphere) : RiemannSphere → ℂ :=
  Classical.choose (nativeSecondTransition_exists i j)

private theorem nativeSecondTransition_spec (i j : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeSecondTransition i j)
      (nativeSecondLine.domain i ⊓ nativeSecondLine.domain j) ∧
      (∀ x, x ∉ (nativeSecondLine.domain i ⊓ nativeSecondLine.domain j) → nativeSecondTransition i j x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i →
        (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain j →
        nativeSecondTransition i j (nativeCoarseCoordinate z)=
          (nativeSecondLocalData j).origin z-(nativeSecondLocalData i).origin z :=
  Classical.choose_spec (nativeSecondTransition_exists i j)

private theorem nativeSecondTransition_cocycle (i j k x : RiemannSphere)
    (hi : x ∈ nativeSecondLine.domain i) (hj : x ∈ nativeSecondLine.domain j)
    (hk : x ∈ nativeSecondLine.domain k) :
    nativeSecondTransition i j x+nativeSecondTransition j k x=nativeSecondTransition i k x := by
  let U := nativeSecondLine.domain i ⊓ nativeSecondLine.domain j ⊓ nativeSecondLine.domain k
  have he := nativeCoefficientFrame_unique (nativeSecondLocalData i).frameIndex U
    (fun _ hz => (nativeSecondLocalData i).domain_le hz.1.1)
    (fun x => nativeSecondTransition i j x+nativeSecondTransition j k x) (nativeSecondTransition i k)
    (((nativeSecondTransition_spec i j).1.mono (fun _ hz => hz.1)).add
      ((nativeSecondTransition_spec j k).1.mono (fun _ hz => ⟨hz.1.2,hz.2⟩)))
    ((nativeSecondTransition_spec i k).1.mono (fun _ hz => ⟨hz.1.1,hz.2⟩)) (by
      intro z hz
      rw [(nativeSecondTransition_spec i j).2.2 z hz.1.1 hz.1.2,
        (nativeSecondTransition_spec j k).2.2 z hz.1.2 hz.2,
        (nativeSecondTransition_spec i k).2.2 z hz.1.1 hz.2]
      ring)
  exact he ⟨⟨hi,hj⟩,hk⟩

/-- The affine torsor of local second affine solutions. -/
def nativeSecondTorsor : AffineLineTorsor nativeSecondLine where
  shift := nativeSecondTransition
  holomorphic := fun i j => (nativeSecondTransition_spec i j).1
  cocycle := by
    intro i j k x hi hj hk
    change nativeSecondTransition i j x+1*nativeSecondTransition j k x=nativeSecondTransition i k x
    rw [one_mul]
    exact nativeSecondTransition_cocycle i j k x hi hj hk


private theorem nativeSecondCondition_covariant (f : UpperHalfPlane → ℂ) (hf : SecondAffineCondition f) :
    ∀ g z, f (g•z)=f z+nativeSecondShift g z := by
  intro g
  induction g using Center.Native.gamma_induction with
  | h1 => intro z; rw [one_smul,nativeSecondShift_one,add_zero]
  | ha₁ =>
    intro z
    have he := hf.2.2.1 z
    simp only [nativeSecondShift,nativeSecondAction_first,zero_add]
    linear_combination he
  | ha₂ =>
    intro z
    have he := hf.2.2.2 z
    simp only [nativeSecondShift,nativeSecondAction_second,zero_sub]
    linear_combination he
  | hmul a b ha hb => intro z; rw [mul_smul,ha,hb,nativeSecondShift_mul]; ring

private theorem nativeSecondGlobalCoefficient_exists
    (f : {f : UpperHalfPlane → ℂ // SecondAffineCondition f}) (i : RiemannSphere) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k (nativeSecondLine.domain i) ∧
      (∀ x, x ∉ nativeSecondLine.domain i → k x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i →
        f.val z=(nativeSecondLocalData i).origin z+k (nativeCoarseCoordinate z) := by
  obtain ⟨k,hk,hout,he,_⟩ := nativeInvariant_descend (nativeSecondLocalData i).frameIndex
    (nativeSecondLine.domain i) (nativeSecondLocalData i).domain_le
    (fun z => f.val z-(nativeSecondLocalData i).origin z)
    (f.property.1.contMDiffOn.sub (nativeSecondLocalData i).holomorphic) (by
      intro g z hz
      rw [nativeSecondCondition_covariant f.val f.property g z,(nativeSecondLocalData i).covariant g z hz]
      ring) (by
      intro h
      have hc := nativeCuspRegular_sub f.property.2.1 ((nativeSecondLocalData i).cusp h)
      convert hc using 1
      funext z
      ring)
  exact ⟨k,hk,hout,fun z hz => by have hh := he z hz; linear_combination hh⟩

private def nativeSecondGlobalCoefficient (f : {f : UpperHalfPlane → ℂ // SecondAffineCondition f})
    (i : RiemannSphere) : RiemannSphere → ℂ := Classical.choose (nativeSecondGlobalCoefficient_exists f i)

private theorem nativeSecondGlobalCoefficient_spec (f : {f : UpperHalfPlane → ℂ // SecondAffineCondition f})
    (i : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeSecondGlobalCoefficient f i) (nativeSecondLine.domain i) ∧
      (∀ x, x ∉ nativeSecondLine.domain i → nativeSecondGlobalCoefficient f i x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i →
        f.val z=(nativeSecondLocalData i).origin z+nativeSecondGlobalCoefficient f i (nativeCoarseCoordinate z) :=
  Classical.choose_spec (nativeSecondGlobalCoefficient_exists f i)

private def nativeSecondGlobalToSection (f : {f : UpperHalfPlane → ℂ // SecondAffineCondition f}) :
    TorsorSection nativeSecondTorsor where
  coefficient := nativeSecondGlobalCoefficient f
  holomorphic := fun i => (nativeSecondGlobalCoefficient_spec f i).1
  outside := fun i => (nativeSecondGlobalCoefficient_spec f i).2.1
  overlap := by
    intro i j x hi hj
    let U := nativeSecondLine.domain i ⊓ nativeSecondLine.domain j
    have he := nativeCoefficientFrame_unique (nativeSecondLocalData i).frameIndex U
      (fun _ hz => (nativeSecondLocalData i).domain_le hz.1)
      (nativeSecondGlobalCoefficient f i)
      (fun x => nativeSecondGlobalCoefficient f j x+nativeSecondTransition i j x)
      ((nativeSecondGlobalCoefficient_spec f i).1.mono (fun _ hz => hz.1))
      (((nativeSecondGlobalCoefficient_spec f j).1.mono (fun _ hz => hz.2)).add
        (nativeSecondTransition_spec i j).1) (by
        intro z hz
        have h1 := (nativeSecondGlobalCoefficient_spec f i).2.2 z hz.1
        have h2 := (nativeSecondGlobalCoefficient_spec f j).2.2 z hz.2
        rw [(nativeSecondTransition_spec i j).2.2 z hz.1 hz.2]
        linear_combination nativeCoefficientFrame (nativeSecondLocalData i).frameIndex z * (-h1+h2))
    simpa only [nativeSecondLine,nativeSecondTorsor,one_mul] using he ⟨hi,hj⟩

private theorem nativeSecondSection_glue (s : TorsorSection nativeSecondTorsor)
    (i j : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i)
    (hj : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain j) :
    (nativeSecondLocalData i).origin z+s.coefficient i (nativeCoarseCoordinate z)=
      (nativeSecondLocalData j).origin z+s.coefficient j (nativeCoarseCoordinate z) := by
  have he := s.overlap i j (nativeCoarseCoordinate z) hi hj
  change s.coefficient i (nativeCoarseCoordinate z)=1*s.coefficient j (nativeCoarseCoordinate z)+
    nativeSecondTransition i j (nativeCoarseCoordinate z) at he
  rw [one_mul,(nativeSecondTransition_spec i j).2.2 z hi hj] at he
  linear_combination he

private def nativeSecondSectionFunction (s : TorsorSection nativeSecondTorsor) (z : UpperHalfPlane) : ℂ :=
  (nativeSecondLocalData (nativeCoarseCoordinate z)).origin z+s.coefficient (nativeCoarseCoordinate z) (nativeCoarseCoordinate z)

private theorem nativeSecondSectionFunction_local (s : TorsorSection nativeSecondTorsor)
    (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeSecondLine.domain i) :
    nativeSecondSectionFunction s z=(nativeSecondLocalData i).origin z+s.coefficient i (nativeCoarseCoordinate z) :=
  nativeSecondSection_glue s _ i z (nativeSecondLocalData _).center hi

private theorem nativeSecondCoarse_holomorphic :
    Hol baseAtlas.charts sphereAtlas.charts (fun z => (nativeCoarseCoordinate z : RiemannSphere)) :=
  ((RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)).comp nativeCoarseCoordinate_holomorphic

private theorem nativeSecondSectionFunction_holomorphic (s : TorsorSection nativeSecondTorsor) :
    Hol baseAtlas.charts complexCharts (nativeSecondSectionFunction s) := by
  intro z
  let i : RiemannSphere := nativeCoarseCoordinate z
  have hi := (nativeSecondLocalData i).center
  have hU : IsOpen {w : UpperHalfPlane | (nativeCoarseCoordinate w : RiemannSphere) ∈ nativeSecondLine.domain i} :=
    (nativeSecondLine.domain i).isOpen.preimage nativeSecondCoarse_holomorphic.continuous
  have hB := (nativeSecondLocalData i).holomorphic.contMDiffAt (hU.mem_nhds hi)
  have hs := (s.holomorphic i).contMDiffAt ((nativeSecondLine.domain i).isOpen.mem_nhds hi)
  have hlocal : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
      (fun w => (nativeSecondLocalData i).origin w+s.coefficient i (nativeCoarseCoordinate w)) z :=
    hB.add (hs.comp z (nativeSecondCoarse_holomorphic z))
  apply hlocal.congr_of_eventuallyEq
  exact Filter.eventually_of_mem (hU.mem_nhds hi) (fun w hw => nativeSecondSectionFunction_local s i w hw)

private theorem nativeSecondSectionFunction_covariant (s : TorsorSection nativeSecondTorsor)
    (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeSecondSectionFunction s (g•z)=nativeSecondSectionFunction s z+nativeSecondShift g z := by
  let i : RiemannSphere := nativeCoarseCoordinate z
  have hz := (nativeSecondLocalData i).center
  have hgz : (nativeCoarseCoordinate (g•z) : RiemannSphere) ∈ nativeSecondLine.domain i := by
    rwa [nativeCoarseCoordinate_invariant]
  rw [nativeSecondSectionFunction_local s i (g•z) hgz,nativeSecondSectionFunction_local s i z hz,
    (nativeSecondLocalData i).covariant g z hz,nativeCoarseCoordinate_invariant]
  ring


private theorem nativeSecondCusp_add {f g : UpperHalfPlane → ℂ}
    (hf : CuspRegular f) (hg : CuspRegular g) : CuspRegular (fun z => f z+g z) := by
  obtain ⟨ε,Y,hε,F,hF,heF⟩ := hf
  obtain ⟨δ,Z,hδ,G,hG,heG⟩ := hg
  refine ⟨min ε δ,max Y Z,lt_min hε hδ,fun q => F q+G q,
    (hF.mono (Metric.ball_subset_ball (min_le_left _ _))).add
      (hG.mono (Metric.ball_subset_ball (min_le_right _ _))),?_⟩
  intro z hz
  have hfz := heF z ((le_max_left _ _).trans_lt hz)
  have hgz := heG z ((le_max_right _ _).trans_lt hz)
  exact ⟨lt_min hfz.1 hgz.1,by dsimp only; rw [hfz.2,hgz.2]⟩

private theorem nativeSecondCusp_congr_high (f g : UpperHalfPlane → ℂ) (hf : CuspRegular f)
    (Y : ℝ) (he : ∀ z, Y < (cuspParameter z).im → g z=f z) : CuspRegular g := by
  obtain ⟨ε,Z,hε,F,hF,hf⟩ := hf
  refine ⟨ε,max Y Z,hε,F,hF,fun z hz => ⟨(hf z ((le_max_right _ _).trans_lt hz)).1,?_⟩⟩
  rw [he z ((le_max_left _ _).trans_lt hz)]
  exact (hf z ((le_max_right _ _).trans_lt hz)).2

private theorem nativeSecondCoarse_high (V : Set RiemannSphere) (hV : V ∈ 𝓝 OnePoint.infty) :
    ∃ Y : ℝ, ∀ z, Y < (cuspParameter z).im → (nativeCoarseCoordinate z : RiemannSphere) ∈ V := by
  obtain ⟨Y,hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp (nativeCoarseCoordinate_tendsto_cusp.eventually hV)
  refine ⟨Y,fun z hz => ?_⟩
  have he := hY (nativeCuspHomeomorph z) hz.le
  change (nativeCoarseCoordinate (nativeCuspHomeomorph.symm (nativeCuspHomeomorph z)) : RiemannSphere) ∈ V at he
  simpa only [Homeomorph.symm_apply_apply] using he

private theorem nativeSecondSectionFunction_cusp (s : TorsorSection nativeSecondTorsor) :
    CuspRegular (fun z => nativeSecondSectionFunction s z+scalarLift z) := by
  let i : RiemannSphere := OnePoint.infty
  have hi := (nativeSecondLocalData i).center
  have hB := (nativeSecondLocalData i).cusp hi
  have hk : CuspRegular (fun z => s.coefficient i (nativeCoarseCoordinate z)) :=
    nativeCuspRegular_of_sphere_germ _ (s.coefficient i)
      ((s.holomorphic i).contMDiffAt ((nativeSecondLine.domain i).isOpen.mem_nhds hi)) 0 (fun _ _ => rfl)
  obtain ⟨Y,hY⟩ := nativeSecondCoarse_high (nativeSecondLine.domain i)
    ((nativeSecondLine.domain i).isOpen.mem_nhds hi)
  apply nativeSecondCusp_congr_high _ _ (nativeSecondCusp_add hB hk) Y
  intro z hz
  rw [nativeSecondSectionFunction_local s i z (hY z hz)]
  ring

private def nativeSecondSectionToGlobal (s : TorsorSection nativeSecondTorsor) :
    {f : UpperHalfPlane → ℂ // SecondAffineCondition f} :=
  ⟨nativeSecondSectionFunction s,nativeSecondSectionFunction_holomorphic s,nativeSecondSectionFunction_cusp s,
    fun z => by
      have he := nativeSecondSectionFunction_covariant s Center.Native.a₁ z
      simp only [nativeSecondShift,nativeSecondAction_first,zero_add] at he
      linear_combination he,
    fun z => by
      have he := nativeSecondSectionFunction_covariant s Center.Native.a₂ z
      simp only [nativeSecondShift,nativeSecondAction_second,zero_sub] at he
      linear_combination he⟩

private theorem nativeSecondSection_left_inv (f : {f : UpperHalfPlane → ℂ // SecondAffineCondition f}) :
    nativeSecondSectionToGlobal (nativeSecondGlobalToSection f)=f := by
  apply Subtype.ext
  funext z
  exact ((nativeSecondGlobalCoefficient_spec f (nativeCoarseCoordinate z)).2.2 z (nativeSecondLocalData _).center).symm

private theorem nativeSecondTorsorSection_ext (s t : TorsorSection nativeSecondTorsor)
    (h : s.coefficient=t.coefficient) : s=t := by
  cases s
  cases t
  cases h
  rfl

private theorem nativeSecondSection_right_inv (s : TorsorSection nativeSecondTorsor) :
    nativeSecondGlobalToSection (nativeSecondSectionToGlobal s)=s := by
  apply nativeSecondTorsorSection_ext
  funext i x
  have he := nativeCoefficientFrame_unique (nativeSecondLocalData i).frameIndex (nativeSecondLine.domain i)
    (nativeSecondLocalData i).domain_le
    ((nativeSecondGlobalToSection (nativeSecondSectionToGlobal s)).coefficient i) (s.coefficient i)
    ((nativeSecondGlobalToSection (nativeSecondSectionToGlobal s)).holomorphic i) (s.holomorphic i) (by
      intro z hz
      have h1 := (nativeSecondGlobalCoefficient_spec (nativeSecondSectionToGlobal s) i).2.2 z hz
      have h2 := nativeSecondSectionFunction_local s i z hz
      change nativeSecondSectionFunction s z=(nativeSecondLocalData i).origin z+
        nativeSecondGlobalCoefficient (nativeSecondSectionToGlobal s) i (nativeCoarseCoordinate z) at h1
      change nativeSecondGlobalCoefficient (nativeSecondSectionToGlobal s) i (nativeCoarseCoordinate z)*
        nativeCoefficientFrame (nativeSecondLocalData i).frameIndex z=_
      linear_combination nativeCoefficientFrame (nativeSecondLocalData i).frameIndex z * (-h1+h2))
  by_cases hx : x ∈ nativeSecondLine.domain i
  · exact he hx
  · rw [(nativeSecondGlobalToSection (nativeSecondSectionToGlobal s)).outside i x hx,s.outside i x hx]

/-- Second affine functions with regular corrected cusp expansions are torsor sections. -/
def nativeSecondSectionEquiv : {f : UpperHalfPlane → ℂ // SecondAffineCondition f} ≃
    TorsorSection nativeSecondTorsor where
  toFun := nativeSecondGlobalToSection
  invFun := nativeSecondSectionToGlobal
  left_inv := nativeSecondSection_left_inv
  right_inv := nativeSecondSection_right_inv

private theorem nativeSecond_pair_constant (f g : UpperHalfPlane → ℂ)
    (hf : SecondAffineCondition f) (hg : SecondAffineCondition g) :
    ∃! c : ℂ, ∀ z, g z=f z+c := by
  obtain ⟨c,hc,_⟩ := sphere_torsor_zero_constant nativeSecondLine nativeSecondLine_iso nativeSecondTorsor
    (nativeSecondSectionEquiv ⟨f,hf⟩) (nativeSecondSectionEquiv ⟨g,hg⟩)
  have he : ∀ z, g z=f z+c := by
    intro z
    let i : RiemannSphere := nativeCoarseCoordinate z
    have hi := (nativeSecondLocalData i).center
    have hh := hc i (nativeCoarseCoordinate z) hi false (OnePoint.coe_ne_infty _)
    change 1*(nativeSecondGlobalCoefficient ⟨g,hg⟩ i (nativeCoarseCoordinate z)-
      nativeSecondGlobalCoefficient ⟨f,hf⟩ i (nativeCoarseCoordinate z))=c at hh
    have hfval := (nativeSecondGlobalCoefficient_spec ⟨f,hf⟩ i).2.2 z hi
    have hgval := (nativeSecondGlobalCoefficient_spec ⟨g,hg⟩ i).2.2 z hi
    linear_combination hgval-hfval+hh
  refine ⟨c,he,?_⟩
  intro d hd
  have h1 := he nativeFirstPoint
  have h2 := hd nativeFirstPoint
  linear_combination h1-h2

private theorem nativeSecond_add_constant (f : UpperHalfPlane → ℂ) (hf : SecondAffineCondition f) (c : ℂ) :
    SecondAffineCondition (fun z => f z+c) := by
  have hc : CuspRegular (fun _ : UpperHalfPlane => c) :=
    nativeCuspRegular_of_constant_high _ c 0 (fun _ _ => rfl)
  refine ⟨hf.1.add contMDiff_const,?_,fun z => ?_,fun z => ?_⟩
  · convert nativeSecondCusp_add hf.2.1 hc using 1
    funext z
    ring
  · have he := hf.2.2.1 z
    dsimp only
    linear_combination he
  · have he := hf.2.2.2 z
    dsimp only
    linear_combination he


private theorem nativeSecond_normalized_limit (f : UpperHalfPlane → ℂ)
    (hf : NormalizedSecondAffineCondition f) :
    Tendsto (fun s : UpperHalfPlane => f (nativeCuspHomeomorph.symm s)+scalarLift (nativeCuspHomeomorph.symm s))
      UpperHalfPlane.atImInfty (𝓝 (0:ℂ)) := by
  obtain ⟨ε,Y,hε,b,hb,hb0,hf⟩ := hf.2
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have hbLim := (hb 0 (Metric.mem_ball_self hε)).continuousAt.tendsto.comp hq
  rw [hb0] at hbLim
  apply hbLim.congr'
  apply (UpperHalfPlane.atImInfty_mem _).mpr
  refine ⟨Y+1,?_⟩
  intro s hs
  have hc : cuspParameter (nativeCuspHomeomorph.symm s)=(s : ℂ) :=
    congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
  have hz : Y < (cuspParameter (nativeCuspHomeomorph.symm s)).im := by
    rw [hc]
    change Y < s.im
    linarith
  have he := (hf (nativeCuspHomeomorph.symm s) hz).2
  change b (Function.Periodic.qParam 1 (s : ℂ))=f (nativeCuspHomeomorph.symm s)+scalarLift (nativeCuspHomeomorph.symm s)
  simpa only [cuspExponential,hc,Function.Periodic.qParam,Complex.ofReal_one,div_one] using he.symm

/-- The second affine problem has a unique solution whose corrected cusp value is zero. -/
theorem secondAffine_exists_normalized_unique :
    ∃! f : UpperHalfPlane → ℂ, NormalizedSecondAffineCondition f := by
  obtain ⟨s⟩ := sphere_torsor_exists 0 (by norm_num) nativeSecondLine nativeSecondLine_iso nativeSecondTorsor
  let f := nativeSecondSectionEquiv.symm s
  obtain ⟨ε,Y,hε,b,hb,hf⟩ := f.property.2.1
  let F : UpperHalfPlane → ℂ := fun z => f.val z-b 0
  have hF : NormalizedSecondAffineCondition F := by
    refine ⟨?_,ε,Y,hε,fun q => b q-b 0,hb.sub analyticOnNhd_const,sub_self _,?_⟩
    · simpa only [F,sub_eq_add_neg] using nativeSecond_add_constant f.val f.property (-b 0)
    · intro z hz
      refine ⟨(hf z hz).1,?_⟩
      dsimp only [F]
      have he := (hf z hz).2
      linear_combination he
  refine ⟨F,hF,?_⟩
  intro g hg
  obtain ⟨c,hc,_⟩ := nativeSecond_pair_constant F g hF.1 hg.1
  have hlim := (nativeSecond_normalized_limit g hg).sub (nativeSecond_normalized_limit F hF)
  have he : (fun s : UpperHalfPlane =>
      (g (nativeCuspHomeomorph.symm s)+scalarLift (nativeCuspHomeomorph.symm s))-
        (F (nativeCuspHomeomorph.symm s)+scalarLift (nativeCuspHomeomorph.symm s)))=fun _ => c := by
    funext z
    rw [hc]
    ring
  rw [he,sub_self] at hlim
  have hc0 : c=0 := tendsto_nhds_unique tendsto_const_nhds hlim
  funext z
  rw [hc z,hc0,add_zero]

/-- The normalized second affine function. -/
def secondAffineFunction : UpperHalfPlane → ℂ := Classical.choose secondAffine_exists_normalized_unique

/-- The second affine function satisfies its generator laws and zero cusp normalization. -/
theorem secondAffineFunction_spec : NormalizedSecondAffineCondition secondAffineFunction :=
  (Classical.choose_spec secondAffine_exists_normalized_unique).1

/-- Every second affine solution differs from the normalized solution by a unique constant. -/
theorem secondAffine_constant_freedom (f : UpperHalfPlane → ℂ) :
    SecondAffineCondition f ↔ ∃! c : ℂ, ∀ z, f z=secondAffineFunction z+c := by
  constructor
  · exact nativeSecond_pair_constant secondAffineFunction f secondAffineFunction_spec.1
  · rintro ⟨c,hc,_⟩
    have he : f=fun z => secondAffineFunction z+c := funext hc
    rw [he]
    exact nativeSecond_add_constant secondAffineFunction secondAffineFunction_spec.1 c

end Center.Native.Complex
end
