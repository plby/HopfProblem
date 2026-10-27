/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CoefficientTorsor
import Lib.Geometry.Complex.Surface.DifferentialRatio
import Lib.Geometry.Complex.Surface.LineDivisor

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

private theorem nativeCoarse_nonconstant : ∃ x y, nativeCoarseCoordinate x ≠ nativeCoarseCoordinate y := by
  refine ⟨nativeFirstPoint,nativeSecondPoint,?_⟩
  rw [nativeCoarseCoordinate_values.1,nativeCoarseCoordinate_values.2]
  exact zero_ne_one

private theorem nativeScalar_nonconstant : ∃ x y, scalarLift x ≠ scalarLift y := by
  refine ⟨nativeFirstPoint,nativeSecondPoint,?_⟩
  intro he
  have hlow : (⟨scalarLift nativeFirstPoint,scalarLift_spec.2.1 _⟩ : LowerHalfPlane)=
      ⟨scalarLift nativeSecondPoint,scalarLift_spec.2.1 _⟩ := Subtype.ext he
  have h := (scalarLift_spec.2.2.1 nativeFirstPoint _).symm.trans
    ((congrArg modularCoordinate hlow).trans (scalarLift_spec.2.2.1 nativeSecondPoint _))
  rw [nativeCoarseCoordinate_values.1,nativeCoarseCoordinate_values.2] at h
  exact zero_ne_one h

private theorem nativeScalar_meromorphic : CurveMeromorphic baseAtlas scalarLift := by
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  have hh := hcoe.comp scalarLift_spec.1
  obtain ⟨x,y,hxy⟩ := nativeScalar_nonconstant
  have hn : ∃ x y, (scalarLift x : RiemannSphere) ≠ (scalarLift y : RiemannSphere) :=
    ⟨x,y,fun h => hxy (OnePoint.coe_injective h)⟩
  exact sphereMap_meromorphic_coordinate baseAtlas (fun z => (scalarLift z : RiemannSphere)) hh hn

private theorem nativeCoarse_meromorphic : CurveMeromorphic baseAtlas nativeCoarseCoordinate := by
  have hcoe : Hol complexCharts sphereAtlas.charts ((↑) : ℂ → RiemannSphere) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  have hh := hcoe.comp nativeCoarseCoordinate_holomorphic
  obtain ⟨x,y,hxy⟩ := nativeCoarse_nonconstant
  have hn : ∃ x y, (nativeCoarseCoordinate x : RiemannSphere) ≠ (nativeCoarseCoordinate y : RiemannSphere) :=
    ⟨x,y,fun h => hxy (OnePoint.coe_injective h)⟩
  exact sphereMap_meromorphic_coordinate baseAtlas (fun z => (nativeCoarseCoordinate z : RiemannSphere)) hh hn

/-- The differential ratio of the scalar lift and the native coarse coordinate. -/
def nativeDerivativeRatio : UpperHalfPlane → ℂ :=
  differentialRatio baseAtlas scalarLift nativeCoarseCoordinate
    (by exact nativeScalar_meromorphic) (by exact nativeCoarse_meromorphic) (by exact nativeCoarse_nonconstant)

/-- The auxiliary function whose square root is a meromorphic frame of the coefficient line. -/
def nativeAuxiliaryG (z : UpperHalfPlane) : ℂ :=
  nativeCoarseCoordinate z^2*(nativeCoarseCoordinate z-1)*nativeDerivativeRatio z

private theorem nativeDerivativeRatio_spec :
    DifferentialRatio baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio :=
  differentialRatio_spec baseAtlas scalarLift nativeCoarseCoordinate
    nativeScalar_meromorphic nativeCoarse_meromorphic nativeCoarse_nonconstant

private theorem nativeScalar_multiplicities (z : UpperHalfPlane) :
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z=
      if nativeCoarseCoordinate z=0 then 1 else if nativeCoarseCoordinate z=1 then 2 else 1 := by
  let f : UpperHalfPlane → LowerHalfPlane := fun w => ⟨scalarLift w,scalarLift_spec.2.1 w⟩
  have hf := hol_lowerHalfPlane_of_im_neg scalarLift scalarLift_spec.1 scalarLift_spec.2.1
  have hc : modularCoordinate ∘ f=nativeCoarseCoordinate := funext fun w => scalarLift_spec.2.2.1 w _
  have hmul := curveMultiplicity_comp baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩
    f modularCoordinate hf modularCoordinate_holomorphic z
  rw [hc,lowerAtlas_curveMultiplicity] at hmul
  change curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate z=
    curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (f z)*
      curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z at hmul
  by_cases h0 : nativeCoarseCoordinate z=0
  · rw [if_pos h0]
    have hc0 : modularCoordinate (f z)=0 := (congrFun hc z).trans h0
    rw [(nativeCoarseCoordinate_elliptic_orders z).1 h0,(modularCoordinate_elliptic_orders (f z)).1 hc0] at hmul
    have hn : curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z ≠ ⊤ := by
      intro h
      simp [h] at hmul
    lift curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z to ℕ using hn with n hn
    norm_cast at hmul ⊢
    omega
  · rw [if_neg h0]
    by_cases h1 : nativeCoarseCoordinate z=1
    · rw [if_pos h1]
      have hc1 : modularCoordinate (f z)=1 := (congrFun hc z).trans h1
      rw [(nativeCoarseCoordinate_elliptic_orders z).2 h1,(modularCoordinate_elliptic_orders (f z)).2 hc1] at hmul
      have hn : curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z ≠ ⊤ := by
        intro h
        simp [h] at hmul
      lift curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift z to ℕ using hn with n hn
      norm_cast at hmul ⊢
      omega
    · rw [if_neg h1]
      have hc0 : modularCoordinate (f z) ≠ 0 := fun h => h0 ((congrFun hc z).symm.trans h)
      have hc1 : modularCoordinate (f z) ≠ 1 := fun h => h1 ((congrFun hc z).symm.trans h)
      have hmod : curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate (f z)=1 := by
        change curveMultiplicity lowerAtlas _ (fun w => triangleCoordinate modularTriangle (lowerToUpper w)) (f z)=1
        rw [modularMultiplicity_neg]
        exact (triangleCoordinate_orders modularTriangle).2.2 _ hc0 hc1
      have hnat : curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate z=1 :=
        (triangleCoordinate_orders nativeTriangle).2.2 z h0 h1
      rw [hnat,hmod,one_mul] at hmul
      exact hmul.symm


private theorem nativeDerivativeRatio_orders (z : UpperHalfPlane) :
    curveMeromorphicOrder baseAtlas nativeDerivativeRatio z=
      if nativeCoarseCoordinate z=0 then (-2:ℤ) else if nativeCoarseCoordinate z=1 then (-2:ℤ) else 0 := by
  have ht := nativeScalar_multiplicities z
  by_cases h0 : nativeCoarseCoordinate z=0
  · rw [if_pos h0]
    rw [if_pos h0] at ht
    convert differentialRatio_order baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio
      scalarLift_spec.1 nativeCoarseCoordinate_holomorphic nativeDerivativeRatio_spec z 1 3
      (by norm_num) (by norm_num) ht ((nativeCoarseCoordinate_elliptic_orders z).1 h0) using 1
    all_goals norm_cast
  · rw [if_neg h0]
    rw [if_neg h0] at ht
    by_cases h1 : nativeCoarseCoordinate z=1
    · rw [if_pos h1]
      rw [if_pos h1] at ht
      convert differentialRatio_order baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio
        scalarLift_spec.1 nativeCoarseCoordinate_holomorphic nativeDerivativeRatio_spec z 2 4
        (by norm_num) (by norm_num) ht ((nativeCoarseCoordinate_elliptic_orders z).2 h1) using 1
      all_goals norm_cast
    · rw [if_neg h1]
      rw [if_neg h1] at ht
      convert differentialRatio_order baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio
        scalarLift_spec.1 nativeCoarseCoordinate_holomorphic nativeDerivativeRatio_spec z 1 1
        (by norm_num) (by norm_num) ht ((triangleCoordinate_orders nativeTriangle).2.2 z h0 h1) using 1
      all_goals norm_cast

private theorem nativeCoarse_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (nativeCoarseCoordinate_holomorphic.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem nativeCoarse_local_orders (z : UpperHalfPlane) :
    meromorphicOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ)=
      (if nativeCoarseCoordinate z=0 then 3 else 0) ∧
    meromorphicOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-1) (z : ℂ)=
      (if nativeCoarseCoordinate z=1 then 4 else 0) := by
  have ha := nativeCoarse_analytic z
  constructor
  · by_cases h0 : nativeCoarseCoordinate z=0
    · rw [if_pos h0]
      have hm := (nativeCoarseCoordinate_elliptic_orders z).1 h0
      change analyticOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-nativeCoarseCoordinate z) (z : ℂ)=3 at hm
      simp only [h0,sub_zero] at hm
      rw [ha.meromorphicOrderAt_eq,hm]
      rfl
    · rw [if_neg h0]
      apply ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      simpa only [UpperHalfPlane.ofComplex_apply] using h0
  · by_cases h1 : nativeCoarseCoordinate z=1
    · rw [if_pos h1]
      have hm := (nativeCoarseCoordinate_elliptic_orders z).2 h1
      change analyticOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-nativeCoarseCoordinate z) (z : ℂ)=4 at hm
      rw [h1] at hm
      have hs : AnalyticAt ℂ (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-1) (z : ℂ) := ha.sub analyticAt_const
      rw [hs.meromorphicOrderAt_eq,hm]
      rfl
    · rw [if_neg h1]
      apply (ha.sub analyticAt_const).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      change nativeCoarseCoordinate (UpperHalfPlane.ofComplex (z : ℂ))-1 ≠ 0
      simpa only [UpperHalfPlane.ofComplex_apply,sub_ne_zero] using h1

/-- The auxiliary function has zeros of orders four and two above the two elliptic values. -/
theorem nativeAuxiliaryG_orders (z : UpperHalfPlane) :
    curveMeromorphicOrder baseAtlas nativeAuxiliaryG z =
      if nativeCoarseCoordinate z=0 then 4 else if nativeCoarseCoordinate z=1 then 2 else 0 := by
  have ha := nativeCoarse_analytic z
  have hsub : AnalyticAt ℂ (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-1) (z : ℂ) :=
    ha.sub analyticAt_const
  have hK := (nativeDerivativeRatio_spec.1 z).meromorphicAt
  change MeromorphicAt (fun w : ℂ => nativeDerivativeRatio (UpperHalfPlane.ofComplex w)) (z : ℂ) at hK
  change meromorphicOrderAt (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)^2*
    (nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-1)*nativeDerivativeRatio (UpperHalfPlane.ofComplex w)) (z : ℂ)=_
  change meromorphicOrderAt (((fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w))^2*
    (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)-1))*
    (fun w : ℂ => nativeDerivativeRatio (UpperHalfPlane.ofComplex w))) (z : ℂ)=_
  rw [meromorphicOrderAt_mul ((ha.pow 2).meromorphicAt.mul hsub.meromorphicAt) hK,
    meromorphicOrderAt_mul (ha.pow 2).meromorphicAt hsub.meromorphicAt,
    meromorphicOrderAt_pow ha.meromorphicAt,
    (nativeCoarse_local_orders z).1,(nativeCoarse_local_orders z).2]
  change _+curveMeromorphicOrder baseAtlas nativeDerivativeRatio z=_
  rw [nativeDerivativeRatio_orders]
  by_cases h0 : nativeCoarseCoordinate z=0
  · have h1 : nativeCoarseCoordinate z ≠ 1 := by rw [h0]; exact zero_ne_one
    simp only [h0,if_pos,if_neg (zero_ne_one : (0:ℂ) ≠ 1)]
    norm_cast
  · by_cases h1 : nativeCoarseCoordinate z=1
    · simp only [if_neg h0,if_pos h1]
      norm_cast
    · simp only [if_neg h0,if_neg h1]
      norm_cast

private theorem nativeAuxiliaryG_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => nativeAuxiliaryG (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  have ha := nativeCoarse_analytic z
  by_cases h0 : nativeCoarseCoordinate z=0
  · apply AnalyticAt.of_meromorphicOrderAt_pos
    · change 0 < curveMeromorphicOrder baseAtlas nativeAuxiliaryG z
      rw [nativeAuxiliaryG_orders,if_pos h0]
      norm_num
    · simp only [UpperHalfPlane.ofComplex_apply,nativeAuxiliaryG,h0,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
  · by_cases h1 : nativeCoarseCoordinate z=1
    · apply AnalyticAt.of_meromorphicOrderAt_pos
      · change 0 < curveMeromorphicOrder baseAtlas nativeAuxiliaryG z
        rw [nativeAuxiliaryG_orders,if_neg h0,if_pos h1]
        norm_num
      · simp only [UpperHalfPlane.ofComplex_apply,nativeAuxiliaryG,h1,sub_self,mul_zero,zero_mul]
    · have hK := (nativeDerivativeRatio_spec.1 z).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by
        change 0 ≤ curveMeromorphicOrder baseAtlas nativeDerivativeRatio z
        rw [nativeDerivativeRatio_orders,if_neg h0,if_neg h1]
        norm_num)
      exact ((ha.pow 2).mul (ha.sub analyticAt_const)).mul hK

/-- The auxiliary differential-ratio expression extends holomorphically through the elliptic points. -/
theorem nativeAuxiliaryG_holomorphic : Hol baseAtlas.charts complexCharts nativeAuxiliaryG := by
  apply (curveMeromorphic_holomorphic_iff baseAtlas nativeAuxiliaryG
    (fun z => (nativeAuxiliaryG_analytic z).meromorphicNFAt)).mpr
  intro z
  rw [nativeAuxiliaryG_orders]
  split_ifs <;> norm_num


private theorem nativeScalar_ne_zero (z : UpperHalfPlane) : scalarLift z ≠ 0 := by
  intro he
  have hi := scalarLift_spec.2.1 z
  rw [he,Complex.zero_im] at hi
  exact lt_irrefl _ hi

private theorem nativeDerivativeRatio_automorphy (z : UpperHalfPlane) :
    nativeDerivativeRatio (Center.Native.a₁ • z)=nativeDerivativeRatio z/scalarLift z^2 ∧
    nativeDerivativeRatio (Center.Native.a₂ • z)=nativeDerivativeRatio z/scalarLift z^2 := by
  have hb (g : Center.Native.Γ) : Bihol baseAtlas.charts baseAtlas.charts (Center.Native.baseAction g) := by
    refine ⟨nativeTriangle.holomorphic g,?_⟩
    have he : (Center.Native.baseAction g).symm=Center.Native.baseAction g⁻¹ := (map_inv Center.Native.baseAction g).symm
    rw [he]
    exact nativeTriangle.holomorphic g⁻¹
  have h₁ := differentialRatio_mobius baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio
    scalarLift_spec.1 nativeCoarse_meromorphic nativeDerivativeRatio_spec
    (Center.Native.baseAction Center.Native.a₁) (hb _) 1 (-1) 1 0 (by norm_num)
    (by simpa using nativeScalar_ne_zero)
    (by
      intro w
      change scalarLift (Center.Native.a₁ • w)=(1*scalarLift w+ -1)/(1*scalarLift w+0)
      simpa only [one_mul,add_zero,← sub_eq_add_neg] using scalarLift_spec.2.2.2.1 w) (nativeCoarseCoordinate_invariant Center.Native.a₁) z
  have h₂ := differentialRatio_mobius baseAtlas scalarLift nativeCoarseCoordinate nativeDerivativeRatio
    scalarLift_spec.1 nativeCoarse_meromorphic nativeDerivativeRatio_spec
    (Center.Native.baseAction Center.Native.a₂) (hb _) 0 (-1) 1 0 (by norm_num)
    (by simpa using nativeScalar_ne_zero)
    (by
      intro w
      change scalarLift (Center.Native.a₂ • w)=(0*scalarLift w+ -1)/(1*scalarLift w+0)
      simpa only [zero_mul,zero_add,one_mul,add_zero] using scalarLift_spec.2.2.2.2 w) (nativeCoarseCoordinate_invariant Center.Native.a₂) z
  change nativeDerivativeRatio (Center.Native.a₁ • z)=(1*0-(-1)*1)/(1*scalarLift z+0)^2*nativeDerivativeRatio z at h₁
  change nativeDerivativeRatio (Center.Native.a₂ • z)=(0*0-(-1)*1)/(1*scalarLift z+0)^2*nativeDerivativeRatio z at h₂
  constructor
  · simpa only [mul_zero,mul_one,one_mul,zero_sub,neg_neg,add_zero,one_div,div_eq_mul_inv,mul_comm] using h₁
  · simpa only [mul_zero,mul_one,one_mul,zero_sub,neg_neg,add_zero,one_div,div_eq_mul_inv,mul_comm] using h₂

/-- The auxiliary function transforms by the square of the homogeneous multiplier. -/
theorem nativeAuxiliaryG_automorphy (z : UpperHalfPlane) :
    nativeAuxiliaryG (Center.Native.a₁ • z)=nativeAuxiliaryG z/scalarLift z^2 ∧
    nativeAuxiliaryG (Center.Native.a₂ • z)=nativeAuxiliaryG z/scalarLift z^2 := by
  constructor
  · rw [nativeAuxiliaryG,nativeCoarseCoordinate_invariant,(nativeDerivativeRatio_automorphy z).1]
    exact (mul_div_assoc _ _ _).symm
  · rw [nativeAuxiliaryG,nativeCoarseCoordinate_invariant,(nativeDerivativeRatio_automorphy z).2]
    exact (mul_div_assoc _ _ _).symm

private theorem nativeAuxiliaryG_nonzero : ∃ z, nativeAuxiliaryG z ≠ 0 := by
  let z := nativeRealSection (1/2)
  have hc : nativeCoarseCoordinate z=(1/2:ℂ) := by
    simpa only [z,nativeRealSection,nativeCoarseCoordinate,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using triangleRealSection_value nativeTriangle (1/2)
  have ho : curveMeromorphicOrder baseAtlas nativeAuxiliaryG z=0 := by rw [nativeAuxiliaryG_orders,hc]; norm_num
  have hn := (nativeAuxiliaryG_analytic z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho
  exact ⟨z,by simpa only [UpperHalfPlane.ofComplex_apply] using hn⟩

/-- The auxiliary function admits a holomorphic square root on the upper half-plane. -/
theorem nativeAuxiliaryRoot_exists : ∃ F : UpperHalfPlane → ℂ,
    Hol baseAtlas.charts complexCharts F ∧ ∀ z, F z^2=nativeAuxiliaryG z := by
  have hm : CurveMeromorphic baseAtlas nativeAuxiliaryG := fun z => (nativeAuxiliaryG_analytic z).meromorphicNFAt
  have hdiv (z : UpperHalfPlane) : ∃ n : ℤ, curveMeromorphicOrder baseAtlas nativeAuxiliaryG z=(2:ℤ)*n := by
    rw [nativeAuxiliaryG_orders]
    split_ifs
    · exact ⟨2,by norm_cast⟩
    · exact ⟨1,by norm_cast⟩
    · exact ⟨0,by norm_cast⟩
  obtain ⟨F,hF,hpow,horder,_⟩ := curveMeromorphic_root baseAtlas 2 (by norm_num)
    nativeAuxiliaryG hm nativeAuxiliaryG_nonzero hdiv
  refine ⟨F,(curveMeromorphic_holomorphic_iff baseAtlas F hF).mpr ?_,hpow⟩
  intro z
  have ho := horder z
  rw [nativeAuxiliaryG_orders] at ho
  cases hn : curveMeromorphicOrder baseAtlas F z with
  | top => simp
  | coe n =>
    rw [hn] at ho
    split_ifs at ho
    · have hi : (2:ℤ)*n=4 := WithTop.coe_injective ho
      norm_cast
      omega
    · have hi : (2:ℤ)*n=2 := WithTop.coe_injective ho
      norm_cast
      omega
    · have hi : (2:ℤ)*n=0 := WithTop.coe_injective ho
      norm_cast
      omega

/-- A holomorphic square root of the native auxiliary function. -/
def nativeAuxiliaryRoot : UpperHalfPlane → ℂ := Classical.choose nativeAuxiliaryRoot_exists

private theorem nativeSquareRoot_orders (F : UpperHalfPlane → ℂ)
    (hF : Hol baseAtlas.charts complexCharts F) (hpow : ∀ z, F z^2=nativeAuxiliaryG z) (z : UpperHalfPlane) :
    curveMeromorphicOrder baseAtlas F z=
      if nativeCoarseCoordinate z=0 then 2 else if nativeCoarseCoordinate z=1 then 1 else 0 := by
  have ha : AnalyticAt ℂ (fun w : ℂ => F (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp (hF.mdifferentiable one_ne_zero)).analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have he : (fun w : ℂ => F (UpperHalfPlane.ofComplex w))^2=
      (fun w : ℂ => nativeAuxiliaryG (UpperHalfPlane.ofComplex w)) := funext fun w => hpow _
  have ho := meromorphicOrderAt_pow ha.meromorphicAt (n := 2)
  rw [he] at ho
  change curveMeromorphicOrder baseAtlas nativeAuxiliaryG z=2*curveMeromorphicOrder baseAtlas F z at ho
  rw [nativeAuxiliaryG_orders] at ho
  cases hn : curveMeromorphicOrder baseAtlas F z with
  | top =>
    rw [hn] at ho
    split_ifs at ho <;> simp at ho
  | coe n =>
    rw [hn] at ho
    split_ifs at ho ⊢
    · have hi : (4:ℤ)=2*n := WithTop.coe_injective ho
      have hn2 : n=2 := by omega
      rw [hn2]
      rfl
    · have hi : (2:ℤ)=2*n := WithTop.coe_injective ho
      have hn1 : n=1 := by omega
      rw [hn1]
      rfl
    · have hi : (0:ℤ)=2*n := WithTop.coe_injective ho
      have hn0 : n=0 := by omega
      rw [hn0]
      rfl


private theorem nativeFixed_chart_derivative (g : Center.Native.Γ) (p : UpperHalfPlane)
    (hp : g • p=p) (c : CenteredCurveChart baseAtlas p) :
    deriv (fun w => c.chart (g • c.chart.symm w)) 0=
      deriv (fun w : ℂ => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)) (p : ℂ) := by
  let t : ℂ → ℂ := fun w => (c.chart.symm w : ℂ)
  let A : ℂ → ℂ := fun w => ((g • UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ)
  let F : ℂ → ℂ := fun w => c.chart (g • c.chart.symm w)
  obtain ⟨ht,htd,_⟩ := liftGerm_preferred_transition baseAtlas p c
  change AnalyticAt ℂ t 0 at ht
  change deriv t 0 ≠ 0 at htd
  have ht0 : t 0=(p : ℂ) := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (liftGerm_chart_symm_zero baseAtlas p c)
  have h0 : (0:ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have hi := c.inverse_holomorphic.contMDiffAt (c.chart.open_target.mem_nhds h0)
  have hgo := (nativeTriangle.holomorphic g (c.chart.symm 0)).comp 0 hi
  have hch : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 c.chart (g • c.chart.symm 0) := by
    rw [liftGerm_chart_symm_zero,hp]
    exact c.holomorphic.contMDiffAt (c.chart.open_source.mem_nhds c.mem_source)
  have hF : AnalyticAt ℂ F 0 := liftGerm_contDiffAt_analytic
    (contMDiffAt_iff_contDiffAt.mp (hch.comp 0 hgo))
  have hF0 : F 0=0 := by simp only [F,liftGerm_chart_symm_zero,hp,c.center]
  have hA : AnalyticAt ℂ A (p : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp
      ((UpperHalfPlane.contMDiff_coe.comp (nativeTriangle.holomorphic g)).mdifferentiable one_ne_zero)).analyticAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos)
  have hmap : Tendsto (fun w => g • c.chart.symm w) (𝓝 (0:ℂ)) (𝓝 p) := by
    have hh := ((nativeTriangle.holomorphic g).continuous.continuousAt.comp
      (c.chart.symm.continuousAt h0)).tendsto
    change Tendsto (fun w => g • c.chart.symm w) (𝓝 (0:ℂ)) (𝓝 (g • c.chart.symm 0)) at hh
    simpa only [liftGerm_chart_symm_zero,hp] using hh
  have he : t ∘ F =ᶠ[𝓝 (0:ℂ)] A ∘ t := by
    filter_upwards [hmap.eventually (c.chart.open_source.mem_nhds c.mem_source)] with w hw
    simp only [t,F,A,Function.comp_apply,UpperHalfPlane.ofComplex_apply,c.chart.left_inv hw]
  have hd := he.deriv_eq
  rw [deriv_comp 0 (by simpa only [hF0] using ht.differentiableAt) hF.differentiableAt,
    deriv_comp 0 (by simpa only [ht0] using hA.differentiableAt) ht.differentiableAt,hF0,ht0] at hd
  apply mul_left_cancel₀ htd
  exact hd.trans (mul_comm _ _)

private theorem nativeRoot_local_characters :
    (-1:ℂ)/scalarLift nativeFirstPoint=((-1+(Real.sqrt 3:ℂ)*Complex.I)/2)^2 ∧
    (1:ℂ)/scalarLift nativeSecondPoint=Complex.I := by
  constructor
  · have hn := nativeScalar_ne_zero nativeFirstPoint
    have hs : (Real.sqrt 3:ℂ)^2=3 := by
      exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    rw [scalarLift_finite_marking.1]
    change -1/((1-Complex.I*(Real.sqrt 3:ℂ))/2)=((-1+(Real.sqrt 3:ℂ)*Complex.I)/2)^2
    have hnonzero : (1-Complex.I*(Real.sqrt 3:ℂ))/2 ≠ 0 := by
      simpa only [scalarLift_finite_marking.1,modularFirstPoint] using hn
    have hr : 1-Complex.I*(Real.sqrt 3:ℂ) ≠ 0 := (div_ne_zero_iff.mp hnonzero).1
    field_simp
    ring_nf
    have hs3 : (Real.sqrt 3:ℂ)^3=3*(Real.sqrt 3:ℂ) := by rw [pow_succ,hs]
    simp only [Complex.I_sq,Complex.I_pow_three,hs,hs3]
    ring
  · simp [scalarLift_finite_marking.2,Complex.inv_I]

private theorem nativeSquareRoot_characters (F : UpperHalfPlane → ℂ)
    (hF : Hol baseAtlas.charts complexCharts F) (hpow : ∀ z, F z^2=nativeAuxiliaryG z) :
    (∀ z, F (Center.Native.a₁ • z)=-F z/scalarLift z) ∧
    (∀ z, F (Center.Native.a₂ • z)=F z/scalarLift z) := by
  have hb (g : Center.Native.Γ) : Bihol baseAtlas.charts baseAtlas.charts (Center.Native.baseAction g) := by
    refine ⟨nativeTriangle.holomorphic g,?_⟩
    have he : (Center.Native.baseAction g).symm=Center.Native.baseAction g⁻¹ := (map_inv Center.Native.baseAction g).symm
    rw [he]
    exact nativeTriangle.holomorphic g⁻¹
  obtain ⟨c₁⟩ := centeredCurveChart_exists baseAtlas nativeFirstPoint
  obtain ⟨c₂⟩ := centeredCurveChart_exists baseAtlas nativeSecondPoint
  have hc₁ : Hol baseAtlas.charts complexCharts (fun z => (-1:ℂ)/scalarLift z) :=
    contMDiff_const.div₀ scalarLift_spec.1 nativeScalar_ne_zero
  have hc₂ : Hol baseAtlas.charts complexCharts (fun z => (1:ℂ)/scalarLift z) :=
    contMDiff_const.div₀ scalarLift_spec.1 nativeScalar_ne_zero
  have ho₁ : curveMeromorphicOrder baseAtlas F nativeFirstPoint=2 := by
    rw [nativeSquareRoot_orders F hF hpow,nativeCoarseCoordinate_values.1,if_pos rfl]
  have ho₂ : curveMeromorphicOrder baseAtlas F nativeSecondPoint=1 := by
    rw [nativeSquareRoot_orders F hF hpow,nativeCoarseCoordinate_values.2]
    norm_num
  have h₁ := squareRoot_character_from_order baseAtlas F nativeAuxiliaryG
    (fun z => (-1:ℂ)/scalarLift z) hF nativeAuxiliaryG_holomorphic hc₁
    (fun z => div_ne_zero (by norm_num) (nativeScalar_ne_zero z)) hpow
    (Center.Native.baseAction Center.Native.a₁) (hb _) (by
      intro z
      change nativeAuxiliaryG (Center.Native.a₁ • z)=(-1/scalarLift z)^2*nativeAuxiliaryG z
      rw [(nativeAuxiliaryG_automorphy z).1]
      field_simp)
    nativeFirstPoint nativeVertices_fixed.1 2 ho₁ c₁ ((-1+(Real.sqrt 3:ℂ)*Complex.I)/2)
    ((nativeFixed_chart_derivative Center.Native.a₁ nativeFirstPoint nativeVertices_fixed.1 c₁).trans
      scalarLift_native_action_derivatives.1) nativeRoot_local_characters.1
  have h₂ := squareRoot_character_from_order baseAtlas F nativeAuxiliaryG
    (fun z => (1:ℂ)/scalarLift z) hF nativeAuxiliaryG_holomorphic hc₂
    (fun z => div_ne_zero one_ne_zero (nativeScalar_ne_zero z)) hpow
    (Center.Native.baseAction Center.Native.a₂) (hb _) (by
      intro z
      change nativeAuxiliaryG (Center.Native.a₂ • z)=(1/scalarLift z)^2*nativeAuxiliaryG z
      rw [(nativeAuxiliaryG_automorphy z).2]
      field_simp)
    nativeSecondPoint nativeVertices_fixed.2 1 ho₂ c₂ Complex.I
    ((nativeFixed_chart_derivative Center.Native.a₂ nativeSecondPoint nativeVertices_fixed.2 c₂).trans
      scalarLift_native_action_derivatives.2) (by simpa only [pow_one] using nativeRoot_local_characters.2)
  constructor
  · intro z
    have hh := h₁ z
    change F (Center.Native.a₁ • z)=(-1/scalarLift z)*F z at hh
    simpa only [neg_div,one_div,neg_mul,mul_neg,div_eq_mul_inv,one_mul,mul_comm] using hh
  · intro z
    have hh := h₂ z
    change F (Center.Native.a₂ • z)=(1/scalarLift z)*F z at hh
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using hh

/-- The chosen auxiliary root has the required generator characters and elliptic orders. -/
theorem nativeAuxiliaryRoot_spec : Hol baseAtlas.charts complexCharts nativeAuxiliaryRoot ∧
    (∀ z, nativeAuxiliaryRoot z^2=nativeAuxiliaryG z) ∧
    (∀ z, nativeAuxiliaryRoot (Center.Native.a₁ • z) = -nativeAuxiliaryRoot z/scalarLift z) ∧
    (∀ z, nativeAuxiliaryRoot (Center.Native.a₂ • z) = nativeAuxiliaryRoot z/scalarLift z) ∧
    ∀ z, curveMeromorphicOrder baseAtlas nativeAuxiliaryRoot z =
      if nativeCoarseCoordinate z=0 then 2 else if nativeCoarseCoordinate z=1 then 1 else 0 := by
  have h := nativeAuxiliaryRoot_exists.choose_spec
  have hchar := nativeSquareRoot_characters nativeAuxiliaryRoot h.1 h.2
  exact ⟨h.1,h.2,hchar.1,hchar.2,nativeSquareRoot_orders nativeAuxiliaryRoot h.1 h.2⟩


private theorem nativeScalar_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => scalarLift (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (scalarLift_spec.1.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem nativeDerivativeRatio_value (z : UpperHalfPlane)
    (hd : deriv (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0) :
    nativeDerivativeRatio z=
      deriv (fun w : ℂ => scalarLift (UpperHalfPlane.ofComplex w)) (z : ℂ)/
        deriv (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨c⟩ := centeredCurveChart_exists baseAtlas z
  let t : ℂ → ℂ := fun w => (c.chart.symm w : ℂ)
  obtain ⟨ht,htd,_⟩ := liftGerm_preferred_transition baseAtlas z c
  change AnalyticAt ℂ t 0 at ht
  change deriv t 0 ≠ 0 at htd
  have ht0 : t 0=(z : ℂ) := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (liftGerm_chart_symm_zero baseAtlas z c)
  have hcomp (f : UpperHalfPlane → ℂ) :
      f ∘ c.chart.symm=(fun w : ℂ => f (UpperHalfPlane.ofComplex w)) ∘ t := by
    funext w
    simp only [Function.comp_apply,t,UpperHalfPlane.ofComplex_apply]
  have hF : AnalyticAt ℂ (scalarLift ∘ c.chart.symm) 0 := by
    rw [hcomp]
    exact (show AnalyticAt ℂ (fun w : ℂ => scalarLift (UpperHalfPlane.ofComplex w)) (t 0) by
      rw [ht0]; exact nativeScalar_analytic z).comp ht
  have hG : AnalyticAt ℂ (nativeCoarseCoordinate ∘ c.chart.symm) 0 := by
    rw [hcomp]
    exact (show AnalyticAt ℂ (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (t 0) by
      rw [ht0]; exact nativeCoarse_analytic z).comp ht
  have hFd : deriv (scalarLift ∘ c.chart.symm) 0=
      deriv (fun w : ℂ => scalarLift (UpperHalfPlane.ofComplex w)) (z : ℂ)*deriv t 0 := by
    rw [hcomp,deriv_comp 0 (by rw [ht0]; exact (nativeScalar_analytic z).differentiableAt) ht.differentiableAt,ht0]
  have hGd : deriv (nativeCoarseCoordinate ∘ c.chart.symm) 0=
      deriv (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ)*deriv t 0 := by
    rw [hcomp,deriv_comp 0 (by rw [ht0]; exact (nativeCoarse_analytic z).differentiableAt) ht.differentiableAt,ht0]
  have hGn : deriv (nativeCoarseCoordinate ∘ c.chart.symm) 0 ≠ 0 := by
    rw [hGd]
    exact mul_ne_zero hd htd
  have hraw : AnalyticAt ℂ (fun w => deriv (scalarLift ∘ c.chart.symm) w/
      deriv (nativeCoarseCoordinate ∘ c.chart.symm) w) 0 := hF.deriv.div hG.deriv hGn
  have hK := (curveMeromorphicNFAt_centered_iff baseAtlas nativeDerivativeRatio z c).mpr (nativeDerivativeRatio_spec.1 z)
  have he := ((hK.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hraw.meromorphicNFAt).mp
    (nativeDerivativeRatio_spec.2 z c)).eq_of_nhds
  change nativeDerivativeRatio (c.chart.symm 0)=_ at he
  rw [liftGerm_chart_symm_zero,hFd,hGd,mul_div_mul_right _ _ htd] at he
  exact he

private theorem nativeCusp_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => cuspParameter (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  (UpperHalfPlane.mdifferentiable_iff.mp (cuspParameter_holomorphic.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

private theorem nativeCusp_deriv_ne_zero (z : UpperHalfPlane) :
    deriv (fun w : ℂ => cuspParameter (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0 := by
  apply liftGerm_injective_deriv (nativeCusp_analytic z)
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  intro w hw v hv he
  have hpoint : nativeCuspHomeomorph (UpperHalfPlane.ofComplex w)=nativeCuspHomeomorph (UpperHalfPlane.ofComplex v) :=
    UpperHalfPlane.ext he
  have hpre := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.injective hpoint)
  simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hw,UpperHalfPlane.ofComplex_apply_of_im_pos hv] using hpre

private theorem nativeCusp_eventually_small (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ z : UpperHalfPlane, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε := by
  have he := (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ) < 1)).eventually
    (Metric.ball_mem_nhds (0:ℂ) hε)
  obtain ⟨Y,hY⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp he
  refine ⟨Y,fun z hz => ?_⟩
  have hh := hY (nativeCuspHomeomorph z) hz.le
  change dist (Function.Periodic.qParam 1 (nativeCuspHomeomorph z : ℂ)) 0 < ε at hh
  simpa only [Metric.mem_ball,dist_zero_right,Function.Periodic.qParam,Complex.ofReal_one,div_one,
    (nativeCuspHomeomorph_apply z).1,cuspExponential] using hh


private theorem nativeAuxiliary_cusp_expression :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧ ∃ Y : ℝ,
      ∀ z, Y < (cuspParameter z).im → cuspExponential z^2*nativeAuxiliaryG z=V (cuspExponential z) := by
  obtain ⟨εu,Yu,hεu,_,u,hu,hu0,hH⟩ := triangleCoordinate_primitive_pole nativeTriangle
  obtain ⟨εh,Yh,hεh,h,_,hh,_,_,hτ⟩ := scalarLift_cusp
  have huA : AnalyticAt ℂ u 0 := hu 0 (by simpa using hεu)
  have hhA : AnalyticAt ℂ h 0 := hh 0 (by simpa using hεh)
  let a : ℂ := 2*Real.pi*Complex.I
  have ha : a ≠ 0 := by simp [a,Real.pi_ne_zero]
  let W : ℂ → ℂ := fun q => u q+q*deriv u q
  have hW : AnalyticAt ℂ W 0 := huA.add (analyticAt_id.mul huA.deriv)
  have hW0 : W 0 ≠ 0 := by simpa only [W,zero_mul,add_zero] using hu0
  let V : ℂ → ℂ := fun q => (1-q*u q)*(1-a*q*deriv h q)/(a*u q*W q)
  have hV : AnalyticAt ℂ V 0 :=
    ((analyticAt_const.sub (analyticAt_id.mul huA)).mul
      (analyticAt_const.sub ((analyticAt_const.mul analyticAt_id).mul hhA.deriv))).div
      ((analyticAt_const.mul huA).mul hW) (mul_ne_zero (mul_ne_zero ha hu0) hW0)
  have hV0 : V 0 ≠ 0 := by
    dsimp only [V]
    simp only [zero_mul,mul_zero,sub_zero,one_mul]
    exact one_div_ne_zero (mul_ne_zero (mul_ne_zero ha hu0) hW0)
  have hnear : ∀ᶠ q in 𝓝 (0:ℂ), AnalyticAt ℂ u q ∧ AnalyticAt ℂ h q ∧ u q ≠ 0 ∧ W q ≠ 0 :=
    huA.eventually_analyticAt.and (hhA.eventually_analyticAt.and
      (huA.continuousAt.eventually_ne hu0 |>.and (hW.continuousAt.eventually_ne hW0)))
  obtain ⟨δ,hδ,hnearδ⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨Yδ,hsmall⟩ := nativeCusp_eventually_small δ hδ
  let Y := max Yu (max Yh Yδ)
  refine ⟨V,hV,hV0,Y,?_⟩
  intro z hz
  have hzu : Yu < (cuspParameter z).im := (le_max_left _ _).trans_lt hz
  have hzh : Yh < (cuspParameter z).im := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hz
  have hzδ : Yδ < (cuspParameter z).im := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt hz
  let q := cuspExponential z
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨huq,hhq,hun,hWn⟩ := hnearδ (by simpa only [dist_zero_right] using hsmall z hzδ)
  let P : ℂ → ℂ := fun w => cuspParameter (UpperHalfPlane.ofComplex w)
  let Q : ℂ → ℂ := fun w => Complex.exp (a*P w)
  have hP : AnalyticAt ℂ P (z : ℂ) := nativeCusp_analytic z
  have hPz : P (z : ℂ)=cuspParameter z := by simp only [P,UpperHalfPlane.ofComplex_apply]
  have hQz : Q (z : ℂ)=q := by simp only [Q,hPz,a,q,cuspExponential]
  have hPne : deriv P (z : ℂ) ≠ 0 := nativeCusp_deriv_ne_zero z
  have hheight (T : ℝ) (hT : T < (cuspParameter z).im) :
      ∀ᶠ w in 𝓝 (z : ℂ), T < (P w).im := by
    have hc := Complex.continuous_im.continuousAt.comp hP.continuousAt
    have ht : Set.Ioi T ∈ 𝓝 ((P (z : ℂ)).im) := isOpen_Ioi.mem_nhds (by simpa only [hPz,Set.mem_Ioi] using hT)
    exact hc.tendsto.eventually ht
  have hτe : (fun w : ℂ => scalarLift (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      fun w => -P w+h (Q w) := by
    filter_upwards [hheight Yh hzh] with w hw
    exact (hτ (UpperHalfPlane.ofComplex w) hw).2.1
  have hHe : (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) =ᶠ[𝓝 (z : ℂ)]
      fun w => (Q w*u (Q w))⁻¹ := by
    filter_upwards [hheight Yu hzu] with w hw
    have he := (hH (UpperHalfPlane.ofComplex w) hw).2
    change (nativeCoarseCoordinate (UpperHalfPlane.ofComplex w))⁻¹=Q w*u (Q w) at he
    simpa only [inv_inv] using congrArg Inv.inv he
  have hqd : HasDerivAt Q (q*(a*deriv P (z : ℂ))) (z : ℂ) := by
    have hd := (hP.differentiableAt.hasDerivAt.const_mul a).cexp
    change HasDerivAt Q (Q (z : ℂ)*(a*deriv P (z : ℂ))) (z : ℂ) at hd
    rwa [hQz] at hd
  have hhd : HasDerivAt h (deriv h q) (Q (z : ℂ)) := by rw [hQz]; exact hhq.differentiableAt.hasDerivAt
  have hud : HasDerivAt u (deriv u q) (Q (z : ℂ)) := by rw [hQz]; exact huq.differentiableAt.hasDerivAt
  have hτd := (hP.differentiableAt.hasDerivAt.neg.add (hhd.comp (z : ℂ) hqd)).congr_of_eventuallyEq hτe
  have hden : Q (z : ℂ)*u (Q (z : ℂ)) ≠ 0 := by rw [hQz]; exact mul_ne_zero hq hun
  have hHd := ((hqd.mul (hud.comp (z : ℂ) hqd)).inv hden).congr_of_eventuallyEq hHe
  have hHderiv : deriv (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ)=
      -(a*deriv P (z : ℂ)*W q)/(q*(u q)^2) := by
    rw [hHd.deriv]
    simp only [Function.comp_apply,Pi.mul_apply,hQz]
    dsimp only [W]
    field_simp [hq,hun]
  have hHdne : deriv (fun w : ℂ => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)) (z : ℂ) ≠ 0 := by
    rw [hHderiv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hPne) hWn))
      (mul_ne_zero hq (pow_ne_zero 2 hun))
  have hK := nativeDerivativeRatio_value z hHdne
  rw [hτd.deriv,hHderiv] at hK
  have hHz : nativeCoarseCoordinate z=(q*u q)⁻¹ := by
    have he := hHe.eq_of_nhds
    simpa only [UpperHalfPlane.ofComplex_apply,hQz] using he
  change q^2*nativeAuxiliaryG z=V q
  rw [nativeAuxiliaryG,hHz,hK]
  dsimp only [V]
  change u q ≠ 0 at hun
  change W q ≠ 0 at hWn
  field_simp [hq,hun,hWn,ha,hPne]
  ring

private theorem nativeAuxiliaryRoot_translation (z : UpperHalfPlane) :
    nativeAuxiliaryRoot (Center.Native.a₀ • z)=nativeAuxiliaryRoot z := by
  have he (w : UpperHalfPlane) : nativeAuxiliaryRoot ((Center.Native.a₁*Center.Native.a₂) • w)=nativeAuxiliaryRoot w := by
    rw [mul_smul,nativeAuxiliaryRoot_spec.2.2.1,nativeAuxiliaryRoot_spec.2.2.2.1,scalarLift_spec.2.2.2.2]
    field_simp [nativeScalar_ne_zero w]
  have h := he (Center.Native.a₀ • z)
  simpa only [Center.Native.a₀,smul_inv_smul] using h.symm

private def nativeRootCuspProduct (s : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 (s : ℂ)*nativeAuxiliaryRoot (nativeCuspHomeomorph.symm s)

private theorem nativeRootCuspProduct_periodic :
    Function.Periodic (nativeRootCuspProduct ∘ UpperHalfPlane.ofComplex) 1 := by
  have htranslate (s : UpperHalfPlane) : nativeCuspHomeomorph.symm (ModularGroup.T • s)=
      Center.Native.a₀ • nativeCuspHomeomorph.symm s := by
    apply nativeCuspHomeomorph.injective
    apply UpperHalfPlane.ext
    rw [Homeomorph.apply_symm_apply]
    change ((ModularGroup.T • s : UpperHalfPlane) : ℂ)=cuspParameter _
    rw [cuspParameter_shift]
    have hs := congrArg (fun w : UpperHalfPlane => (w : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
    change cuspParameter (nativeCuspHomeomorph.symm s)=(s : ℂ) at hs
    rw [hs]
    simpa [add_comm] using congrArg (fun w : UpperHalfPlane => (w:ℂ)) (UpperHalfPlane.modular_T_smul s)
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w+1).im := by simpa using hw
    simp only [comp_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hw',UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have he : (⟨w+1,hw'⟩ : UpperHalfPlane)=ModularGroup.T • (⟨w,hw⟩ : UpperHalfPlane) := by
      rw [UpperHalfPlane.modular_T_smul]
      ext
      simp [add_comm]
    rw [he]
    dsimp only [nativeRootCuspProduct]
    rw [htranslate,nativeAuxiliaryRoot_translation]
    congr 1
    have hec := congrArg (fun z : UpperHalfPlane => (z : ℂ)) (UpperHalfPlane.modular_T_smul (⟨w,hw⟩ : UpperHalfPlane))
    simp only [UpperHalfPlane.coe_vadd] at hec
    rw [hec]
    simp only [Function.Periodic.qParam,Complex.ofReal_one,div_one,mul_add,mul_one,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,one_mul]
  · have hw0 : w.im ≤ 0 := le_of_not_gt hw
    have hw' : (w+1).im ≤ 0 := by simpa using hw0
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos hw',UpperHalfPlane.ofComplex_apply_of_im_nonpos hw0]

private theorem nativeRootCuspProduct_holomorphic :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) nativeRootCuspProduct := by
  exact (((Function.Periodic.contDiff_qParam (h := 1) 1).contMDiff.comp UpperHalfPlane.contMDiff_coe).mul
    (nativeAuxiliaryRoot_spec.1.comp nativeCuspHomeomorph_biholomorphic.2)).mdifferentiable (by simp)

private theorem nativeRootCuspProduct_square :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ s : UpperHalfPlane in UpperHalfPlane.atImInfty,
        nativeRootCuspProduct s^2=V (Function.Periodic.qParam 1 (s : ℂ)) := by
  obtain ⟨V,hV,hV0,Y,h⟩ := nativeAuxiliary_cusp_expression
  refine ⟨V,hV,hV0,UpperHalfPlane.atImInfty_mem _ |>.mpr ⟨Y+1,?_⟩⟩
  intro s hs
  have he := h (nativeCuspHomeomorph.symm s)
  have hc : cuspParameter (nativeCuspHomeomorph.symm s)=(s : ℂ) :=
    congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
  have hq : cuspExponential (nativeCuspHomeomorph.symm s)=Function.Periodic.qParam 1 (s : ℂ) := by
    simp only [cuspExponential,hc,Function.Periodic.qParam,Complex.ofReal_one,div_one]
  have hh := he (by rw [hc]; change Y < s.im; linarith)
  change nativeRootCuspProduct s^2=V (Function.Periodic.qParam 1 (s : ℂ))
  rw [nativeRootCuspProduct,mul_pow,nativeAuxiliaryRoot_spec.2.1]
  simpa only [hq] using hh

private theorem nativeRootCuspProduct_bounded :
    UpperHalfPlane.IsBoundedAtImInfty nativeRootCuspProduct := by
  obtain ⟨V,hV,_,he⟩ := nativeRootCuspProduct_square
  have hnorm : ∀ᶠ q in 𝓝 (0:ℂ), ‖V q‖ < ‖V 0‖+1 :=
    (hV.continuousAt.norm.tendsto).eventually (isOpen_Iio.mem_nhds (show ‖V 0‖ < ‖V 0‖+1 by linarith))
  have hq := (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)).eventually hnorm
  obtain ⟨Y,hY⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp (he.and hq)
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨‖V 0‖+2,Y,?_⟩
  intro s hs
  obtain ⟨heq,hn⟩ := hY s hs
  have hp : ‖nativeRootCuspProduct s‖^2 < ‖V 0‖+1 := by
    rw [←norm_pow,heq]
    exact hn
  have hpos := norm_nonneg (V 0)
  nlinarith [sq_nonneg (‖nativeRootCuspProduct s‖-(‖V 0‖+2))]

theorem nativeAuxiliaryRoot_cusp : ∃ ε Y : ℝ, 0 < ε ∧ ∃ v : ℂ → ℂ,
    AnalyticOnNhd ℂ v (Metric.ball 0 ε) ∧ v 0 ≠ 0 ∧
    ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
      nativeAuxiliaryRoot z=(cuspExponential z)⁻¹*v (cuspExponential z) := by
  let v := UpperHalfPlane.cuspFunction 1 nativeRootCuspProduct
  have hv : AnalyticAt ℂ v 0 := UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num)
    nativeRootCuspProduct_periodic nativeRootCuspProduct_holomorphic nativeRootCuspProduct_bounded
  have hvalue (s : UpperHalfPlane) : v (Function.Periodic.qParam 1 (s : ℂ))=nativeRootCuspProduct s :=
    UpperHalfPlane.eq_cuspFunction s (by norm_num) nativeRootCuspProduct_periodic
  obtain ⟨V,hV,hV0,he⟩ := nativeRootCuspProduct_square
  have heq : ∀ᶠ s : UpperHalfPlane in UpperHalfPlane.atImInfty,
      v (Function.Periodic.qParam 1 (s : ℂ))^2=V (Function.Periodic.qParam 1 (s : ℂ)) := by
    filter_upwards [he] with s hs
    rwa [hvalue]
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have hzero : v 0^2=V 0 := tendsto_nhds_unique_of_eventuallyEq
    ((hv.continuousAt.pow 2).tendsto.comp hq) (hV.continuousAt.tendsto.comp hq) heq
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hV0
    rw [←hzero,h,zero_pow (by norm_num : (2:ℕ)≠0)]
  obtain ⟨ε,hε,hεv⟩ := Metric.eventually_nhds_iff.mp hv.eventually_analyticAt
  obtain ⟨Y,hY⟩ := nativeCusp_eventually_small ε hε
  refine ⟨ε,Y,hε,v,fun q hq => hεv hq,hv0,?_⟩
  intro z hz
  refine ⟨hY z hz,?_⟩
  have h := hvalue (nativeCuspHomeomorph z)
  have he : Function.Periodic.qParam 1 (nativeCuspHomeomorph z : ℂ)=cuspExponential z := by
    simp only [Function.Periodic.qParam,Complex.ofReal_one,div_one,(nativeCuspHomeomorph_apply z).1,cuspExponential]
  rw [he,nativeRootCuspProduct,he,Homeomorph.symm_apply_apply] at h
  rw [h]
  field_simp [show cuspExponential z ≠ 0 from Complex.exp_ne_zero _]

private theorem nativeRoot_div_coarse_cusp_unit :
    ∃ ε Y : ℝ, 0 < ε ∧ ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v (Metric.ball 0 ε) ∧ v 0 ≠ 0 ∧
      ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
        nativeAuxiliaryRoot z/nativeCoarseCoordinate z=v (cuspExponential z) := by
  obtain ⟨ε,Y,hε,v,hv,hv0,hF⟩ := nativeAuxiliaryRoot_cusp
  obtain ⟨δ,Z,hδ,_,u,hu,hu0,hH⟩ := triangleCoordinate_primitive_pole nativeTriangle
  refine ⟨min ε δ,max Y Z,lt_min hε hδ,fun q => v q*u q,
    (hv.mono (Metric.ball_subset_ball (min_le_left _ _))).mul
      (hu.mono (Metric.ball_subset_ball (min_le_right _ _))),mul_ne_zero hv0 hu0,?_⟩
  intro z hz
  have hzY := (le_max_left Y Z).trans_lt hz
  have hzZ := (le_max_right Y Z).trans_lt hz
  obtain ⟨hq,hf⟩ := hF z hzY
  obtain ⟨hq',hh⟩ := hH z hzZ
  change (nativeCoarseCoordinate z)⁻¹=cuspExponential z*u (cuspExponential z) at hh
  refine ⟨lt_min hq hq',?_⟩
  change nativeAuxiliaryRoot z/nativeCoarseCoordinate z=v (cuspExponential z)*u (cuspExponential z)
  rw [div_eq_mul_inv,hf,hh]
  field_simp [show cuspExponential z ≠ 0 from Complex.exp_ne_zero _]

private theorem nativeRoot_div_coarse_cusp :
    CuspRegular (fun z => nativeAuxiliaryRoot z/nativeCoarseCoordinate z) := by
  obtain ⟨ε,Y,hε,v,hv,_,he⟩ := nativeRoot_div_coarse_cusp_unit
  exact ⟨ε,Y,hε,v,hv,he⟩

private def nativeRootDomain (b : Bool) (i : RiemannSphere) : TopologicalSpace.Opens RiemannSphere :=
  nativeCoefficientLine.domain i ⊓ (sphereLine (-1)).domain b

private def nativeRootLocalFunction (b : Bool) (z : UpperHalfPlane) : ℂ :=
  if b then nativeAuxiliaryRoot z/nativeCoarseCoordinate z else nativeAuxiliaryRoot z

private theorem nativeRootLocalCoefficient_exists (b : Bool) (i : RiemannSphere) :
    ∃ k : RiemannSphere → ℂ, HolOn sphereAtlas.charts complexCharts k (nativeRootDomain b i) ∧
      (∀ x, x ∉ nativeRootDomain b i → k x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeRootDomain b i →
        k (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=nativeRootLocalFunction b z := by
  have hn (z : UpperHalfPlane) (hz : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeRootDomain true i) :
      nativeCoarseCoordinate z ≠ 0 := by
    intro h
    exact hz.2 (by rw [h]; rfl)
  have hhol : HolOn baseAtlas.charts complexCharts (nativeRootLocalFunction b)
      {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeRootDomain b i} := by
    cases b
    · exact nativeAuxiliaryRoot_spec.1.contMDiffOn
    · exact nativeAuxiliaryRoot_spec.1.contMDiffOn.div₀ nativeCoarseCoordinate_holomorphic.contMDiffOn hn
  obtain ⟨k,hk,hout,he,_⟩ := nativeCoefficientFrame_descend i (nativeRootDomain b i) inf_le_left
    (nativeRootLocalFunction b) hhol (by
      intro z hz
      cases b
      · exact nativeAuxiliaryRoot_spec.2.2.1 z
      · change nativeAuxiliaryRoot (Center.Native.a₁•z)/nativeCoarseCoordinate (Center.Native.a₁•z)=
          -(nativeAuxiliaryRoot z/nativeCoarseCoordinate z)/scalarLift z
        rw [nativeAuxiliaryRoot_spec.2.2.1,nativeCoarseCoordinate_invariant]
        ring) (by
      intro z hz
      cases b
      · exact nativeAuxiliaryRoot_spec.2.2.2.1 z
      · change nativeAuxiliaryRoot (Center.Native.a₂•z)/nativeCoarseCoordinate (Center.Native.a₂•z)=
          (nativeAuxiliaryRoot z/nativeCoarseCoordinate z)/scalarLift z
        rw [nativeAuxiliaryRoot_spec.2.2.2.1,nativeCoarseCoordinate_invariant]
        ring) (by
      intro hi
      cases b
      · exact False.elim (hi.2 rfl)
      · exact nativeRoot_div_coarse_cusp)
  exact ⟨k,hk,hout,fun z hz => (he z hz).symm⟩

private def nativeRootLocalCoefficient (b : Bool) (i : RiemannSphere) : RiemannSphere → ℂ :=
  Classical.choose (nativeRootLocalCoefficient_exists b i)

private theorem nativeRootLocalCoefficient_spec (b : Bool) (i : RiemannSphere) :
    HolOn sphereAtlas.charts complexCharts (nativeRootLocalCoefficient b i) (nativeRootDomain b i) ∧
      (∀ x, x ∉ nativeRootDomain b i → nativeRootLocalCoefficient b i x=0) ∧
      ∀ z, (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeRootDomain b i →
        nativeRootLocalCoefficient b i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=nativeRootLocalFunction b z :=
  Classical.choose_spec (nativeRootLocalCoefficient_exists b i)

private theorem nativeRoot_analytic (z : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ => nativeAuxiliaryRoot (UpperHalfPlane.ofComplex w)) (z : ℂ) :=
  liftGerm_contDiffAt_analytic (UpperHalfPlane.contMDiffAt_iff.mp (nativeAuxiliaryRoot_spec.1 z))

private theorem nativeRoot_analytic_order (z : UpperHalfPlane) :
    analyticOrderAt (fun w : ℂ => nativeAuxiliaryRoot (UpperHalfPlane.ofComplex w)) (z : ℂ)=
      if nativeCoarseCoordinate z=0 then 2 else if nativeCoarseCoordinate z=1 then 1 else 0 := by
  apply ENat.map_natCast_injective (α := ℤ)
  rw [←(nativeRoot_analytic z).meromorphicOrderAt_eq]
  change curveMeromorphicOrder baseAtlas nativeAuxiliaryRoot z=_
  rw [nativeAuxiliaryRoot_spec.2.2.2.2]
  split_ifs <;> rfl

private theorem nativeRootLocalCoefficient_analytic (b : Bool) (i : RiemannSphere)
    (a : ℂ) (ha : (a : RiemannSphere) ∈ nativeRootDomain b i) :
    AnalyticAt ℂ (fun w : ℂ => nativeRootLocalCoefficient b i (w : RiemannSphere)) a := by
  have hk := (nativeRootLocalCoefficient_spec b i).1.contMDiffAt
    ((nativeRootDomain b i).isOpen.mem_nhds ha)
  have hc : Hol complexCharts sphereAtlas.charts (fun w : ℂ => (w : RiemannSphere)) :=
    (RiemannSphere.standardCharts.affineMap_holomorphic false).of_le (by simp)
  exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp (hk.comp a (hc a)))

private theorem nativeRootLocalCoefficient_finite_nonzero (b : Bool) (i : RiemannSphere)
    (a : ℂ) (ha : (a : RiemannSphere) ∈ nativeRootDomain b i) :
    nativeRootLocalCoefficient b i (a : RiemannSphere) ≠ 0 := by
  obtain ⟨z,hz⟩ := nativeCoarseCoordinate_onto a
  have hzU : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeRootDomain b i := hz ▸ ha
  let K : ℂ → ℂ := fun w => nativeRootLocalCoefficient b i (w : RiemannSphere)
  let H : ℂ → ℂ := fun w => nativeCoarseCoordinate (UpperHalfPlane.ofComplex w)
  let E : ℂ → ℂ := fun w => nativeCoefficientFrame i (UpperHalfPlane.ofComplex w)
  let F : ℂ → ℂ := fun w => nativeAuxiliaryRoot (UpperHalfPlane.ofComplex w)
  have hH : AnalyticAt ℂ H (z : ℂ) := nativeCoarse_analytic z
  have hE : AnalyticAt ℂ E (z : ℂ) := by
    have hopen : IsOpen {z | (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i} :=
      (nativeCoefficientLine.domain i).isOpen.preimage
        (OnePoint.continuous_coe.comp nativeCoarseCoordinate_holomorphic.continuous)
    exact liftGerm_contDiffAt_analytic (UpperHalfPlane.contMDiffAt_iff.mp
      ((nativeCoefficientFrame_holomorphic i).contMDiffAt (hopen.mem_nhds hzU.1)))
  have hHz : H (z : ℂ)=a := by simp only [H,UpperHalfPlane.ofComplex_apply,hz]
  have hK : AnalyticAt ℂ K (H (z : ℂ)) := by rw [hHz]; exact nativeRootLocalCoefficient_analytic b i a ha
  let B : ℂ → ℂ := if b then H*E else E
  have hB : AnalyticAt ℂ B (z : ℂ) := by cases b <;> dsimp only [B]; exact hE; exact hH.mul hE
  have hprod : F =ᶠ[𝓝 (z : ℂ)] fun w => K (H w)*B w := by
    have hnear : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (H w : RiemannSphere) ∈ nativeRootDomain b i := by
      apply (OnePoint.continuous_coe.continuousAt.comp hH.continuousAt).preimage_mem_nhds
      change (nativeRootDomain b i : Set RiemannSphere) ∈ 𝓝 (H (z : ℂ) : RiemannSphere)
      rw [hHz]
      exact (nativeRootDomain b i).isOpen.mem_nhds ha
    filter_upwards [hnear] with w hw
    have he := (nativeRootLocalCoefficient_spec b i).2.2 (UpperHalfPlane.ofComplex w) hw
    cases b
    · exact he.symm
    · have hn : H w ≠ 0 := fun hn => hw.2 (by rw [hn]; rfl)
      change K (H w)*E w=F w/H w at he
      change F w=K (H w)*(H w*E w)
      rw [←div_mul_cancel₀ (F w) hn,←he]
      ring
  have ho : analyticOrderAt F (z : ℂ)=
      analyticOrderAt K a*analyticOrderAt (fun w => H w-H (z : ℂ)) (z : ℂ)+analyticOrderAt B (z : ℂ) := by
    rw [analyticOrderAt_congr hprod]
    change analyticOrderAt ((K ∘ H)*B) (z : ℂ)=_
    rw [analyticOrderAt_mul (hK.comp hH) hB,hK.analyticOrderAt_comp hH,hHz]
  intro hzero
  have hKo : 1 ≤ analyticOrderAt K a := by
    apply Order.one_le_iff_ne_zero.mpr
    exact (hHz ▸ hK).analyticOrderAt_ne_zero.mpr hzero
  have hle : analyticOrderAt (fun w => H w-H (z : ℂ)) (z : ℂ) ≤ analyticOrderAt F (z : ℂ) := by
    rw [ho]
    calc
      _ = 1*analyticOrderAt (fun w => H w-H (z : ℂ)) (z : ℂ) := (one_mul _).symm
      _ ≤ analyticOrderAt K a*analyticOrderAt (fun w => H w-H (z : ℂ)) (z : ℂ) := mul_le_mul_of_nonneg_right hKo bot_le
      _ ≤ _ := le_self_add
  by_cases h0 : nativeCoarseCoordinate z=0
  · have hm := (nativeCoarseCoordinate_elliptic_orders z).1 h0
    change analyticOrderAt (fun w => H w-nativeCoarseCoordinate z) (z : ℂ)=3 at hm
    have hHz' : H (z : ℂ)=nativeCoarseCoordinate z := by simp only [H,UpperHalfPlane.ofComplex_apply]
    rw [hHz',hm] at hle
    change (3:ℕ∞) ≤ analyticOrderAt (fun w => nativeAuxiliaryRoot (UpperHalfPlane.ofComplex w)) (z : ℂ) at hle
    rw [nativeRoot_analytic_order,if_pos h0] at hle
    norm_num at hle
  · by_cases h1 : nativeCoarseCoordinate z=1
    · have hm := (nativeCoarseCoordinate_elliptic_orders z).2 h1
      change analyticOrderAt (fun w => H w-nativeCoarseCoordinate z) (z : ℂ)=4 at hm
      have hHz' : H (z : ℂ)=nativeCoarseCoordinate z := by simp only [H,UpperHalfPlane.ofComplex_apply]
      rw [hHz',hm] at hle
      change (4:ℕ∞) ≤ analyticOrderAt (fun w => nativeAuxiliaryRoot (UpperHalfPlane.ofComplex w)) (z : ℂ) at hle
      rw [nativeRoot_analytic_order,if_neg h0,if_pos h1] at hle
      norm_num at hle
    · have hF0 : nativeAuxiliaryRoot z ≠ 0 := by
        have hoF := nativeRoot_analytic_order z
        rw [if_neg h0,if_neg h1] at hoF
        have hn := (nativeRoot_analytic z).analyticOrderAt_eq_zero.mp hoF
        simpa only [UpperHalfPlane.ofComplex_apply] using hn
      apply hF0
      have he := hprod.eq_of_nhds
      simpa only [F,K,H,UpperHalfPlane.ofComplex_apply,hz,hzero,zero_mul] using he

private theorem nativeRootLocalCoefficient_infty_nonzero (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeRootDomain true i) :
    nativeRootLocalCoefficient true i OnePoint.infty ≠ 0 := by
  obtain ⟨ε,Y,hε,v,hv,hv0,hfv⟩ := nativeRoot_div_coarse_cusp_unit
  obtain ⟨Z,hZ⟩ := nativeCoefficientFrame_at_cusp i hi.1
  have hk := ((nativeRootLocalCoefficient_spec true i).1.continuousOn.continuousAt
    ((nativeRootDomain true i).isOpen.mem_nhds hi)).tendsto.comp nativeCoarseCoordinate_tendsto_cusp
  have hq := UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ)<1)
  have hvlim := (hv 0 (Metric.mem_ball_self hε)).continuousAt.tendsto.comp hq
  have hdom := nativeCoarseCoordinate_tendsto_cusp.eventually ((nativeRootDomain true i).isOpen.mem_nhds hi)
  have hheight : ∀ᶠ s : UpperHalfPlane in UpperHalfPlane.atImInfty, max Y Z < s.im :=
    (UpperHalfPlane.atImInfty_mem _).mpr ⟨max Y Z+1,fun s hs => by change max Y Z < s.im; linarith⟩
  have he : (fun s : UpperHalfPlane => nativeRootLocalCoefficient true i
      (nativeCoarseCoordinate (nativeCuspHomeomorph.symm s))) =ᶠ[UpperHalfPlane.atImInfty]
      fun s => v (Function.Periodic.qParam 1 (s : ℂ)) := by
    filter_upwards [hdom,hheight] with s hs hh
    have hc : cuspParameter (nativeCuspHomeomorph.symm s)=(s : ℂ) :=
      congrArg (fun z : UpperHalfPlane => (z : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
    have hYz : Y < (cuspParameter (nativeCuspHomeomorph.symm s)).im := by rw [hc]; exact (le_max_left _ _).trans_lt hh
    have hZz : Z < (cuspParameter (nativeCuspHomeomorph.symm s)).im := by rw [hc]; exact (le_max_right _ _).trans_lt hh
    have he := (nativeRootLocalCoefficient_spec true i).2.2 (nativeCuspHomeomorph.symm s) hs
    rw [hZ _ hZz,mul_one] at he
    change nativeRootLocalCoefficient true i _=nativeAuxiliaryRoot _/nativeCoarseCoordinate _ at he
    rw [he,(hfv _ hYz).2]
    congr 1
    simp only [cuspExponential,hc,Function.Periodic.qParam,Complex.ofReal_one,div_one]
  have hv0eq := tendsto_nhds_unique_of_eventuallyEq hk hvlim he
  rwa [hv0eq]

private theorem nativeRootLocalCoefficient_nonzero (b : Bool) (i x : RiemannSphere)
    (hx : x ∈ nativeRootDomain b i) : nativeRootLocalCoefficient b i x ≠ 0 := by
  by_cases h : x=OnePoint.infty
  · subst x
    cases b
    · exact False.elim (hx.2 rfl)
    · exact nativeRootLocalCoefficient_infty_nonzero i hx
  · obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    exact nativeRootLocalCoefficient_finite_nonzero b i a hx

private theorem nativeRootLocalFunction_transition (b c : Bool) (z : UpperHalfPlane)
    (hb : (nativeCoarseCoordinate z : RiemannSphere) ∈ (sphereLine (-1)).domain b)
    (hc : (nativeCoarseCoordinate z : RiemannSphere) ∈ (sphereLine (-1)).domain c) :
    nativeRootLocalFunction b z*(sphereLine (-1)).change b c (nativeCoarseCoordinate z)=
      nativeRootLocalFunction c z := by
  cases b <;> cases c
  · simp [sphereLine,nativeRootLocalFunction]
  · simp [sphereLine,nativeRootLocalFunction,sphereFiniteCoordinate,div_eq_mul_inv]
  · have hn : nativeCoarseCoordinate z ≠ 0 := fun hn => hb (by rw [hn]; rfl)
    simpa [sphereLine,nativeRootLocalFunction,sphereFiniteCoordinate] using
      div_mul_cancel₀ (nativeAuxiliaryRoot z) hn
  · simp [sphereLine,nativeRootLocalFunction]

private theorem nativeRootLocalCoefficient_transition (b c : Bool) (i j x : RiemannSphere)
    (hb : x ∈ (sphereLine (-1)).domain b) (hc : x ∈ (sphereLine (-1)).domain c)
    (hi : x ∈ nativeCoefficientLine.domain i) (hj : x ∈ nativeCoefficientLine.domain j) :
    nativeRootLocalCoefficient b i x*(sphereLine (-1)).change b c x=
      nativeCoefficientLine.change i j x*nativeRootLocalCoefficient c j x := by
  let U : TopologicalSpace.Opens RiemannSphere := nativeRootDomain b i ⊓ nativeRootDomain c j
  have hf : HolOn sphereAtlas.charts complexCharts
      (fun x => nativeRootLocalCoefficient b i x*(sphereLine (-1)).change b c x) U :=
    ((nativeRootLocalCoefficient_spec b i).1.mono (fun _ hx => hx.1)).mul
      (((sphereLine (-1)).holomorphic b c).mono (fun _ hx => ⟨hx.1.2,hx.2.2⟩))
  have hg : HolOn sphereAtlas.charts complexCharts
      (fun x => nativeCoefficientLine.change i j x*nativeRootLocalCoefficient c j x) U :=
    ((nativeCoefficientLine.holomorphic i j).mono (fun _ hx => ⟨hx.1.1,hx.2.1⟩)).mul
      ((nativeRootLocalCoefficient_spec c j).1.mono (fun _ hx => hx.2))
  apply nativeCoefficientFrame_unique i U (fun _ hx => hx.1.1) _ _ hf hg ?_ ⟨⟨hi,hb⟩,⟨hj,hc⟩⟩
  intro z hz
  have he := (nativeCoefficient_frame_overlap i j z hz.1.1 hz.2.1).1
  have hf := (nativeRootLocalCoefficient_spec b i).2.2 z hz.1
  have hg := (nativeRootLocalCoefficient_spec c j).2.2 z hz.2
  have ht := nativeRootLocalFunction_transition b c z hz.1.2 hz.2.2
  calc
    _ = (nativeRootLocalCoefficient b i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z)*
        (sphereLine (-1)).change b c (nativeCoarseCoordinate z) := by ring
    _ = nativeRootLocalFunction c z := by rw [hf,ht]
    _ = nativeRootLocalCoefficient c j (nativeCoarseCoordinate z)*nativeCoefficientFrame j z := hg.symm
    _ = _ := by rw [he]; ring

private def nativeRootLineIso : LineIso nativeCoefficientLine (sphereLine (-1)) where
  coefficient := fun b i x => (nativeRootLocalCoefficient b i x)⁻¹
  holomorphic := by
    intro b i
    exact ((nativeRootLocalCoefficient_spec b i).1.inv₀
      (fun x hx => nativeRootLocalCoefficient_nonzero b i x hx)).mono (fun _ hx => ⟨hx.2,hx.1⟩)
  nonzero := fun b i x hb hi => inv_ne_zero (nativeRootLocalCoefficient_nonzero b i x ⟨hi,hb⟩)
  overlap := by
    intro b c i j x hb hc hi hj
    have hbi := nativeRootLocalCoefficient_nonzero b i x ⟨hi,hb⟩
    have hcj := nativeRootLocalCoefficient_nonzero c j x ⟨hj,hc⟩
    have he := nativeRootLocalCoefficient_transition b c i j x hb hc hi hj
    field_simp [hbi,hcj]
    linear_combination -he

private theorem nativeSphere_preferred_finite (a : ℂ) :
    RiemannSphere.standardCharts.preferredChart (a : RiemannSphere)=false := by
  simp only [TwoAffineCharts.preferredChart,RiemannSphere.standardCharts]
  simp

private theorem nativeSphere_preferred_infty :
    RiemannSphere.standardCharts.preferredChart OnePoint.infty=true := by
  simp only [TwoAffineCharts.preferredChart,RiemannSphere.standardCharts]
  simp

private theorem nativeSphere_local_finite (f : RiemannSphere → ℂ) (a : ℂ) :
    curveLocalFunction sphereAtlas f (a : RiemannSphere)=(fun w : ℂ => f (w : RiemannSphere)) := by
  change f ∘ (RiemannSphere.standardCharts.parametrization
    (RiemannSphere.standardCharts.preferredChart (a : RiemannSphere)))=_
  rw [nativeSphere_preferred_finite]
  rfl

private theorem nativeSphere_local_infty (f : RiemannSphere → ℂ) :
    curveLocalFunction sphereAtlas f OnePoint.infty=f ∘ RiemannSphere.infinityParametrization := by
  change f ∘ (RiemannSphere.standardCharts.parametrization
    (RiemannSphere.standardCharts.preferredChart OnePoint.infty))=_
  rw [nativeSphere_preferred_infty]
  rfl

private theorem nativeSphere_center_finite (a : ℂ) : chartAt ℂ (a : RiemannSphere) a=a := by
  change (RiemannSphere.standardCharts.parametrization
    (RiemannSphere.standardCharts.preferredChart (a : RiemannSphere))).symm a=a
  rw [nativeSphere_preferred_finite]
  exact RiemannSphere.standardCharts.parametrization_symm_apply false a

private theorem nativeSphere_center_infty : chartAt ℂ (OnePoint.infty : RiemannSphere) OnePoint.infty=(0:ℂ) := by
  change (RiemannSphere.standardCharts.parametrization
    (RiemannSphere.standardCharts.preferredChart OnePoint.infty)).symm OnePoint.infty=0
  rw [nativeSphere_preferred_infty]
  have h := RiemannSphere.standardCharts.parametrization_symm_apply true 0
  change (RiemannSphere.standardCharts.parametrization true).symm (RiemannSphere.infinityParametrization 0)=0 at h
  rwa [RiemannSphere.infinityParametrization_zero] at h

private theorem nativeRoot_infty_analytic (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeCoefficientLine.domain i) :
    AnalyticAt ℂ (nativeRootLocalCoefficient true i ∘ RiemannSphere.infinityParametrization) 0 := by
  have hmem : OnePoint.infty ∈ nativeRootDomain true i := ⟨hi,by simp [sphereLine]⟩
  have hk := (nativeRootLocalCoefficient_spec true i).1.contMDiffAt
    ((nativeRootDomain true i).isOpen.mem_nhds hmem)
  have hc : Hol complexCharts sphereAtlas.charts RiemannSphere.infinityParametrization :=
    (RiemannSphere.standardCharts.affineMap_holomorphic true).of_le (by simp)
  rw [←RiemannSphere.infinityParametrization_zero] at hk
  have hh := hk.comp 0 (hc 0)
  exact liftGerm_contDiffAt_analytic (contMDiffAt_iff_contDiffAt.mp hh)

private theorem nativeRoot_infty_germ (i : RiemannSphere)
    (hi : OnePoint.infty ∈ nativeCoefficientLine.domain i) :
    nativeRootLocalCoefficient false i ∘ RiemannSphere.infinityParametrization =ᶠ[𝓝 (0:ℂ)]
      fun w => w⁻¹*nativeRootLocalCoefficient true i (RiemannSphere.infinityParametrization w) := by
  have hnear : ∀ᶠ w in 𝓝 (0:ℂ), RiemannSphere.infinityParametrization w ∈ nativeCoefficientLine.domain i := by
    apply RiemannSphere.infinityParametrization_continuous.continuousAt.preimage_mem_nhds
    rw [RiemannSphere.infinityParametrization_zero]
    exact (nativeCoefficientLine.domain i).isOpen.mem_nhds hi
  filter_upwards [hnear] with w hw
  by_cases h0 : w=0
  · subst w
    simp only [Function.comp_apply,RiemannSphere.infinityParametrization_zero,inv_zero,zero_mul]
    exact (nativeRootLocalCoefficient_spec false i).2.1 _ (fun h => h.2 rfl)
  · have hfalse : RiemannSphere.infinityParametrization w ∈ (sphereLine (-1)).domain false := by
      simp [RiemannSphere.infinityParametrization_of_ne h0,sphereLine]
    have htrue : RiemannSphere.infinityParametrization w ∈ (sphereLine (-1)).domain true := by
      simp [RiemannSphere.infinityParametrization_of_ne h0,sphereLine,h0]
    have he := nativeRootLocalCoefficient_transition true false i i
      (RiemannSphere.infinityParametrization w) htrue hfalse hw hw
    rw [nativeCoefficientLine.self i _ hw] at he
    simp only [sphereLine,Bool.true_eq_false,↓reduceIte,neg_neg,Int.reduceNeg,zpow_one,
      RiemannSphere.infinityParametrization_of_ne h0,sphereFiniteCoordinate,OnePoint.elim_some,id_eq,one_mul] at he
    change nativeRootLocalCoefficient false i (RiemannSphere.infinityParametrization w)=_
    rw [RiemannSphere.infinityParametrization_of_ne h0]
    exact he.symm.trans (mul_comm _ _)

private theorem nativeRootCoefficient_meromorphic (i : RiemannSphere) :
    CurveMeromorphicOn sphereAtlas (nativeRootLocalCoefficient false i) (nativeCoefficientLine.domain i) := by
  intro x hx
  by_cases h : x=OnePoint.infty
  · subst x
    change MeromorphicNFAt (curveLocalFunction sphereAtlas (nativeRootLocalCoefficient false i) OnePoint.infty)
      (chartAt ℂ (OnePoint.infty : RiemannSphere) OnePoint.infty)
    rw [nativeSphere_local_infty,nativeSphere_center_infty,meromorphicNFAt_congr (nativeRoot_infty_germ i hx)]
    have hn : (nativeRootLocalCoefficient true i ∘ RiemannSphere.infinityParametrization) 0 ≠ 0 := by
      simp only [Function.comp_apply,RiemannSphere.infinityParametrization_zero]
      exact nativeRootLocalCoefficient_infty_nonzero i ⟨hx,by simp [sphereLine]⟩
    change MeromorphicNFAt (id⁻¹*(nativeRootLocalCoefficient true i ∘ RiemannSphere.infinityParametrization)) 0
    exact (meromorphicNFAt_mul_iff_left (nativeRoot_infty_analytic i hx) hn).mpr analyticAt_id.meromorphicNFAt.inv
  · obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    change MeromorphicNFAt (curveLocalFunction sphereAtlas (nativeRootLocalCoefficient false i) (a : RiemannSphere))
      (chartAt ℂ (a : RiemannSphere) a)
    rw [nativeSphere_local_finite,nativeSphere_center_finite]
    exact (nativeRootLocalCoefficient_analytic false i a ⟨hx,OnePoint.coe_ne_infty a⟩).meromorphicNFAt

/-- The square root of the auxiliary differential ratio as a meromorphic line section. -/
def nativeRootSection : MeromorphicLineSection nativeCoefficientLine where
  coefficient := nativeRootLocalCoefficient false
  meromorphic := nativeRootCoefficient_meromorphic
  overlap := by
    intro i j x hi hj
    by_cases h : x=OnePoint.infty
    · subst x
      rw [(nativeRootLocalCoefficient_spec false i).2.1 _ (fun h => h.2 rfl),
        (nativeRootLocalCoefficient_spec false j).2.1 _ (fun h => h.2 rfl),mul_zero]
    · have he := nativeRootLocalCoefficient_transition false false i j x h h hi hj
      simpa only [sphereLine,↓reduceIte,mul_one] using he
  nonzero := by
    obtain ⟨i,hi⟩ := nativeCoefficientLine.cover ((0:ℂ):RiemannSphere)
    exact ⟨i,((0:ℂ):RiemannSphere),hi,nativeRootLocalCoefficient_finite_nonzero false i 0 ⟨hi,OnePoint.coe_ne_infty 0⟩⟩

/-- Pulling the root section upstairs recovers the auxiliary square root. -/
theorem nativeRootSection_upstairs (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i) :
    nativeRootSection.coefficient i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z = nativeAuxiliaryRoot z :=
  (nativeRootLocalCoefficient_spec false i).2.2 z ⟨hi,OnePoint.coe_ne_infty _⟩

private theorem nativeRootCoefficient_order (i x : RiemannSphere)
    (hx : x ∈ nativeCoefficientLine.domain i) :
    curveMeromorphicOrder sphereAtlas (nativeRootSection.coefficient i) x=
      (x.elim (-1) (fun _ => 0) : ℤ) := by
  by_cases h : x=OnePoint.infty
  · subst x
    simp only [OnePoint.elim_infty]
    change meromorphicOrderAt (curveLocalFunction sphereAtlas (nativeRootLocalCoefficient false i) OnePoint.infty)
      (chartAt ℂ (OnePoint.infty : RiemannSphere) OnePoint.infty)=_
    rw [nativeSphere_local_infty,nativeSphere_center_infty,
      meromorphicOrderAt_congr ((nativeRoot_infty_germ i hx).filter_mono nhdsWithin_le_nhds)]
    let A := nativeRootLocalCoefficient true i ∘ RiemannSphere.infinityParametrization
    have ha : AnalyticAt ℂ A 0 := nativeRoot_infty_analytic i hx
    have hn : A 0 ≠ 0 := by
      dsimp only [A,Function.comp_apply]
      rw [RiemannSphere.infinityParametrization_zero]
      exact nativeRootLocalCoefficient_infty_nonzero i ⟨hx,by simp [sphereLine]⟩
    have ho : meromorphicOrderAt A 0=0 := ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hn
    change meromorphicOrderAt (id⁻¹*A) 0=_
    rw [meromorphicOrderAt_mul analyticAt_id.meromorphicAt.inv ha.meromorphicAt,
      meromorphicOrderAt_inv,meromorphicOrderAt_id,ho,add_zero]
    rfl
  · obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    change meromorphicOrderAt (curveLocalFunction sphereAtlas (nativeRootLocalCoefficient false i) (a : RiemannSphere))
      (chartAt ℂ (a : RiemannSphere) a)=0
    rw [nativeSphere_local_finite,nativeSphere_center_finite]
    exact (nativeRootLocalCoefficient_analytic false i a ⟨hx,OnePoint.coe_ne_infty a⟩).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (nativeRootLocalCoefficient_finite_nonzero false i a ⟨hx,OnePoint.coe_ne_infty a⟩)

/-- The descended root has a single simple pole and no finite zeros. -/
theorem nativeRootSection_divisor (x : RiemannSphere) :
    (x=OnePoint.infty → lineSectionDivisor nativeCoefficientLine nativeRootSection x = -1) ∧
    (x≠OnePoint.infty → lineSectionDivisor nativeCoefficientLine nativeRootSection x = 0) := by
  obtain ⟨i,hi⟩ := nativeCoefficientLine.cover x
  have he := (lineSectionDivisor_frame nativeCoefficientLine nativeRootSection i x hi).symm.trans
    (nativeRootCoefficient_order i x hi)
  constructor
  · intro h
    rw [h] at he ⊢
    exact WithTop.coe_injective he
  · intro h
    obtain ⟨a,rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    exact WithTop.coe_injective he

/-- Division by the auxiliary root identifies the coefficient line with the degree minus one line. -/
def nativeCoefficientLine_iso : LineIso nativeCoefficientLine (sphereLine (-1)) := nativeRootLineIso

/-- In the finite chart, the line isomorphism divides the native frame by the auxiliary root. -/
theorem nativeCoefficientLine_iso_multiply (i : RiemannSphere) (z : UpperHalfPlane)
    (hi : (nativeCoarseCoordinate z : RiemannSphere) ∈ nativeCoefficientLine.domain i)
    (hF : nativeAuxiliaryRoot z ≠ 0) :
    nativeCoefficientLine_iso.coefficient false i (nativeCoarseCoordinate z) =
      nativeCoefficientFrame i z/nativeAuxiliaryRoot z := by
  have hk := nativeRootLocalCoefficient_nonzero false i (nativeCoarseCoordinate z) ⟨hi,OnePoint.coe_ne_infty _⟩
  have he := nativeRootSection_upstairs i z hi
  change (nativeRootLocalCoefficient false i (nativeCoarseCoordinate z))⁻¹=_
  apply (eq_div_iff hF).mpr
  change nativeRootLocalCoefficient false i (nativeCoarseCoordinate z)*nativeCoefficientFrame i z=nativeAuxiliaryRoot z at he
  rw [←he,inv_mul_cancel_left₀ hk]

end Center.Native.Complex
end
