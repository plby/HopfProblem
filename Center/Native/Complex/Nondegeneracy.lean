/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.SecondExtension
import Lib.Geometry.Complex.Cusp.Minimum

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

def nativeDiscriminant (z : UpperHalfPlane) : ℝ :=
  discriminant (scalarLift z) (firstAffineFunction z) (secondAffineFunction z)

theorem discriminant_transform_invariant (t u v : ℂ) (ht : t.im ≠ 0) :
    let p := firstTransform t u v
    let q := secondTransform t u v
    p.1.im=t.im/Complex.normSq t ∧ q.1.im=t.im/Complex.normSq t ∧
    discriminant p.1 p.2.1 p.2.2=discriminant t u v ∧
    discriminant q.1 q.2.1 q.2.2=discriminant t u v := by
  have hp : ((t-1)/t).im=t.im/Complex.normSq t := by
    simp only [Complex.div_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have hq : (-1/t : ℂ).im=t.im/Complex.normSq t := by
    simp [neg_div]
  refine ⟨hp,hq,?_,?_⟩
  · have h := imaginary_square_div t (1-u) ht
    change (v+2-6*(1-u)^2/t).im-6*((1-u)/t).im^2/((t-1)/t).im = _
    rw [hp,show (6:ℂ)*(1-u)^2/t=6*((1-u)^2/t) by ring]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,add_zero,Complex.one_im,zero_sub,neg_sq] at *
    dsimp [discriminant]
    linear_combination -6*h
  · have h := imaginary_square_div t u ht
    change (v-3-6*u^2/t).im-6*(1+u/t).im^2/(-1/t).im = _
    rw [hq,show (6:ℂ)*u^2/t=6*(u^2/t) by ring]
    simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.re_ofNat,
      Complex.im_ofNat,zero_mul,add_zero,Complex.one_im,zero_add]
    dsimp [discriminant]
    linear_combination -6*h

theorem nativeDiscriminant_invariant (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeDiscriminant (g • z)=nativeDiscriminant z := by
  induction g using Center.Native.gamma_induction generalizing z with
  | h1 => simp
  | ha₁ =>
    have h := (discriminant_transform_invariant (scalarLift z) (firstAffineFunction z)
      (secondAffineFunction z) (ne_of_lt (scalarLift_spec.2.1 z))).2.2.1
    have hv := secondAffineFunction_spec.1.2.2.1 z
    have hv' : secondAffineFunction (Center.Native.a₁•z)=
        secondAffineFunction z+2-6*(1-firstAffineFunction z)^2/scalarLift z := by linear_combination hv
    simpa only [nativeDiscriminant,scalarLift_spec.2.2.2.1,firstAffineFunction_spec.2.2.1,
      hv',firstTransform] using h
  | ha₂ =>
    have h := (discriminant_transform_invariant (scalarLift z) (firstAffineFunction z)
      (secondAffineFunction z) (ne_of_lt (scalarLift_spec.2.1 z))).2.2.2
    have hv := secondAffineFunction_spec.1.2.2.2 z
    have hv' : secondAffineFunction (Center.Native.a₂•z)=
        secondAffineFunction z-3-6*firstAffineFunction z^2/scalarLift z := by linear_combination hv
    simpa only [nativeDiscriminant,scalarLift_spec.2.2.2.2,firstAffineFunction_spec.2.2.2,
      hv',secondTransform] using h
  | hmul a b ha hb => rw [mul_smul,ha,hb]

def coarseDiscriminant : Center.Native.BaseOrbifold → ℝ := Quotient.lift nativeDiscriminant (by
  intro z w h
  obtain ⟨g,hg⟩ := h
  change g•w=z at hg
  rw [← hg,nativeDiscriminant_invariant])

theorem coarseDiscriminant_mk (z : UpperHalfPlane) : coarseDiscriminant (Center.Native.baseMk z)=nativeDiscriminant z := rfl

theorem coarseDiscriminant_continuous : Continuous coarseDiscriminant := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact (Complex.continuous_im.comp secondAffineFunction_spec.1.1.continuous).sub
    ((continuous_const.mul ((Complex.continuous_im.comp firstAffineFunction_spec.1.continuous).pow 2)).div
      (Complex.continuous_im.comp scalarLift_spec.1.continuous) (fun z => ne_of_lt (scalarLift_spec.2.1 z)))

private theorem nativeCuspRegular_bounded (f : UpperHalfPlane → ℂ) (hf : CuspRegular f) :
    ∃ Y B : ℝ, ∀ z, Y < (cuspParameter z).im → ‖f z‖ ≤ B := by
  obtain ⟨ε,Y,hε,m,hm,he⟩ := hf
  have hc := (hm 0 (Metric.mem_ball_self hε)).continuousAt.norm
  have hB : ∀ᶠ q in 𝓝 (0:ℂ), ‖m q‖ < ‖m 0‖+1 :=
    hc.eventually (eventually_lt_nhds (by linarith : ‖m 0‖<‖m 0‖+1))
  obtain ⟨δ,hδ,hδB⟩ := Metric.eventually_nhds_iff.mp hB
  obtain ⟨Z,_,hZ⟩ := triangleCusp_exponential_small nativeTriangle hδ
  refine ⟨max Y Z,‖m 0‖+1,fun z hz => ?_⟩
  rw [(he z ((le_max_left _ _).trans_lt hz)).2]
  apply (hδB ?_).le
  rw [dist_zero_right]
  exact hZ z ((le_max_right _ _).trans_lt hz)

theorem nativeDiscriminant_uniform_divergence : ∀ A : ℝ, ∃ Y : ℝ, ∀ z,
    Y < (cuspParameter z).im → A < nativeDiscriminant z := by
  obtain ⟨ε,Y,hε,h,u,hh,_,_,he⟩ := scalarLift_cusp
  have hr : CuspRegular (fun z => scalarLift z+cuspParameter z) := by
    refine ⟨ε,Y,hε,h,hh,fun z hz => ⟨(he z hz).1,?_⟩⟩
    dsimp only
    rw [(he z hz).2.1]
    ring
  obtain ⟨Yh,Bh,hh⟩ := nativeCuspRegular_bounded _ hr
  obtain ⟨Yb,Bb,hb⟩ := nativeCuspRegular_bounded _ secondAffineFunction_spec.1.2.1
  intro A
  refine ⟨max (max Yh Yb) (A+Bh+Bb),fun z hz => ?_⟩
  have hhz := hh z ((le_trans (le_max_left _ _) (le_max_left _ _)).trans_lt hz)
  have hbz := hb z ((le_trans (le_max_right _ _) (le_max_left _ _)).trans_lt hz)
  have hs := (le_max_right (max Yh Yb) (A+Bh+Bb)).trans_lt hz
  have hhIm := (Complex.im_le_norm (scalarLift z+cuspParameter z)).trans hhz
  have hbIm := (neg_le_of_abs_le ((Complex.abs_im_le_norm (secondAffineFunction z+scalarLift z)).trans hbz))
  have hneg : 6*(firstAffineFunction z).im^2/(scalarLift z).im ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (scalarLift_spec.2.1 z).le
  simp only [Complex.add_im] at hhIm hbIm
  dsimp [nativeDiscriminant,discriminant]
  linarith

theorem coarseDiscriminant_cusp_divergence : ∀ A : ℝ,
    ∃ U : Set (OnePoint Center.Native.BaseOrbifold), IsOpen U ∧ OnePoint.infty ∈ U ∧
      ∀ z : Center.Native.BaseOrbifold, (z : OnePoint Center.Native.BaseOrbifold) ∈ U → A < coarseDiscriminant z := by
  intro A
  obtain ⟨Y,hY⟩ := nativeDiscriminant_uniform_divergence A
  obtain ⟨V,hV,hrep⟩ := nativeCoarseCusp_neighborhood Y
  let e := triangleSphereCoordinate nativeTriangle
  refine ⟨e ⁻¹' V,e.continuous.isOpen_preimage _ V.isOpen,?_,?_⟩
  · exact hV
  · intro b hb
    obtain ⟨z,rfl⟩ := Center.Native.baseMk_surjective b
    change (nativeCoarseCoordinate z : RiemannSphere) ∈ V at hb
    obtain ⟨w,hw,he⟩ := hrep z hb
    have ho := (triangleCoordinate_orbits nativeTriangle w z).mp he
    change Center.Native.baseMk w=Center.Native.baseMk z at ho
    rw [← ho,coarseDiscriminant_mk]
    exact hY w hw

theorem nativeDiscriminant_minimum_exists : ∃ z : UpperHalfPlane, ∀ w, nativeDiscriminant z ≤ nativeDiscriminant w := by
  let K := OnePoint Center.Native.BaseOrbifold
  let D : Set K := {OnePoint.infty}
  let f : {x : K // x ∉ D} → ℝ := fun x => x.val.elim 0 coarseDiscriminant
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x,hx⟩
    induction x using OnePoint.rec with
    | infty => exact False.elim (hx rfl)
    | coe b =>
      have h : ContinuousAt (fun x : K => x.elim 0 coarseDiscriminant) (b : K) :=
        OnePoint.isOpenEmbedding_coe.continuousAt_iff.mp coarseDiscriminant_continuous.continuousAt
      change ContinuousAt (fun y : {x : K // x ∉ D} => y.val.elim 0 coarseDiscriminant) ⟨(b : K),hx⟩
      exact ContinuousAt.comp (f := (Subtype.val : {x : K // x ∉ D} → K)) (x := (⟨(b : K),hx⟩ : {x : K // x ∉ D})) h continuous_subtype_val.continuousAt
  have hdiv : ∀ A : ℝ, ∃ V : Set K, IsOpen V ∧ D ⊆ V ∧
      ∀ x : {x : K // x ∉ D}, x.val ∈ V → A < f x := by
    intro A
    obtain ⟨V,hV,hInfinity,hVf⟩ := coarseDiscriminant_cusp_divergence A
    refine ⟨V,hV,Set.singleton_subset_iff.mpr hInfinity,?_⟩
    rintro ⟨x,hx⟩ h
    induction x using OnePoint.rec with
    | infty => exact False.elim (hx rfl)
    | coe b => exact hVf b h
  have hX : Dᶜ.Nonempty := ⟨(Center.Native.baseMk nativeFirstPoint : K),by exact OnePoint.coe_ne_infty _⟩
  obtain ⟨⟨x,hx⟩,hmin,_⟩ := minimum_of_divergence D (Set.finite_singleton _) (Set.singleton_nonempty _) hX f hf hdiv
  induction x using OnePoint.rec with
  | infty => exact False.elim (hx rfl)
  | coe b =>
    obtain ⟨z,rfl⟩ := Center.Native.baseMk_surjective b
    refine ⟨z,fun w => ?_⟩
    exact hmin ⟨(Center.Native.baseMk w : K),by exact OnePoint.coe_ne_infty _⟩

def nativeDiscriminantMinimum : ℝ := nativeDiscriminant (Classical.choose nativeDiscriminant_minimum_exists)
def AdmissibleConstant (c : ℂ) : Prop := -nativeDiscriminantMinimum < c.im
def shiftedSecond (c : ℂ) (z : UpperHalfPlane) : ℂ := secondAffineFunction z+c

theorem admissibleConstant_iff (c : ℂ) : AdmissibleConstant c ↔
    ∀ z, 0 < discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z) := by
  have hs (z : UpperHalfPlane) : discriminant (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)=
      nativeDiscriminant z+c.im := by simp only [discriminant,shiftedSecond,nativeDiscriminant,Complex.add_im]; ring
  simp only [hs]
  constructor
  · intro hc z
    have hz := Classical.choose_spec nativeDiscriminant_minimum_exists z
    change -nativeDiscriminant (Classical.choose nativeDiscriminant_minimum_exists)<c.im at hc
    linarith
  · intro h
    have hz := h (Classical.choose nativeDiscriminant_minimum_exists)
    change -nativeDiscriminant (Classical.choose nativeDiscriminant_minimum_exists)<c.im
    linarith

theorem admissibleConstant_nonempty_open : ({c : ℂ | AdmissibleConstant c} : Set ℂ).Nonempty ∧
    IsOpen ({c : ℂ | AdmissibleConstant c} : Set ℂ) ∧
    ∀ c, AdmissibleConstant c → ∃ d, AdmissibleConstant d ∧ d.im < c.im := by
  refine ⟨⟨⟨0,-nativeDiscriminantMinimum+1⟩,by dsimp [AdmissibleConstant]; linarith⟩,
    isOpen_lt continuous_const Complex.continuous_im,?_⟩
  intro c hc
  refine ⟨⟨c.re,(-nativeDiscriminantMinimum+c.im)/2⟩,?_,?_⟩
  · change -nativeDiscriminantMinimum<(-nativeDiscriminantMinimum+c.im)/2
    dsimp [AdmissibleConstant] at hc
    linarith
  · change (-nativeDiscriminantMinimum+c.im)/2<c.im
    dsimp [AdmissibleConstant] at hc
    linarith

end Center.Native.Complex
end
