/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.MatrixInput

/-! # Real coordinates of holomorphic graph planes -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

def realGraphPeriod {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (x : (Fin r → ℝ) × (Fin r → ℝ)) : Fin r → ℂ :=
  Z.mulVec (fun j => (x.1 j : ℂ)) + (fun j => (x.2 j : ℂ))

def realGraphInverse {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (v : Fin r → ℂ) : (Fin r → ℝ) × (Fin r → ℝ) :=
  let u := (Z.map Complex.im)⁻¹.mulVec (fun j => (v j).im)
  (u, (fun j => (v j).re) - (Z.map Complex.re).mulVec u)

theorem realGraphPeriod_re_im {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (x : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) :
    (realGraphPeriod Z x i).re = ((Z.map Complex.re).mulVec x.1 + x.2) i ∧
    (realGraphPeriod Z x i).im = (Z.map Complex.im).mulVec x.1 i := by
  have h := normalizedCoordinate_re_im r Z (x.2, x.1) i
  simpa [realGraphPeriod, normalizedCoordinate, add_comm] using h

theorem realGraphInverse_left {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) :
    Function.LeftInverse (realGraphInverse Z) (realGraphPeriod Z) := by
  intro x
  have hi : (fun j => (realGraphPeriod Z x j).im) = (Z.map Complex.im).mulVec x.1 :=
    funext fun j => (realGraphPeriod_re_im Z x j).2
  have hr : (fun j => (realGraphPeriod Z x j).re) = (Z.map Complex.re).mulVec x.1 + x.2 :=
    funext fun j => (realGraphPeriod_re_im Z x j).1
  simp [realGraphInverse, hi, hr, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZ,
    add_sub_cancel_left]

theorem realGraphInverse_right {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) :
    Function.RightInverse (realGraphInverse Z) (realGraphPeriod Z) := by
  intro v
  funext i
  apply Complex.ext
  · rw [(realGraphPeriod_re_im Z _ i).1]
    simp [realGraphInverse]
  · rw [(realGraphPeriod_re_im Z _ i).2]
    simp [realGraphInverse, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hZ]

theorem realGraphPeriod_bijective_iff {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    Function.Bijective (realGraphPeriod Z) ↔ IsUnit (Z.map Complex.im).det := by
  constructor
  · intro h
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro y
    obtain ⟨x, hx⟩ := h.2 (fun i => (y i : ℂ) * Complex.I)
    refine ⟨x.1, funext fun i => ?_⟩
    rw [← (realGraphPeriod_re_im Z x i).2, hx]
    simp
  · intro h
    exact ⟨(realGraphInverse_left Z h).injective, (realGraphInverse_right Z h).surjective⟩

end ComplexGeometry

namespace ComplexGeometry
universe uB uE
abbrev GraphReal (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)
abbrev GraphComplex (r : ℕ) := (Fin r → ℂ) × (Fin r → ℂ)
def graphBlockExchange (r : ℕ) : GraphComplex r ≃L[ℂ] GraphComplex r :=
  ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) (Fin r → ℂ)
def graphQuotient {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    GraphComplex r →L[ℂ] (Fin r → ℂ) :=
  (normalizedQuotient r Z).comp (graphBlockExchange r).toContinuousLinearMap
def originalGraphPlane {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    Submodule ℂ (GraphComplex r) := (graphQuotient Z).toLinearMap.ker
theorem graphQuotient_apply {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (v : GraphComplex r) : graphQuotient Z v = Z.mulVec v.1 + v.2 := by
  change normalizedQuotient r Z (v.2, v.1) = _
  rw [normalizedQuotient_apply, add_comm]
theorem originalGraphPlane_exchange {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    originalGraphPlane Z = (normalizedPlane r Z).comap (graphBlockExchange r).toLinearMap := rfl
theorem originalGraphPlane_mem {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (v : GraphComplex r) : v ∈ originalGraphPlane Z ↔ v.2 = -Z.mulVec v.1 := by
  change graphQuotient Z v = 0 ↔ _
  rw [graphQuotient_apply, add_eq_zero_iff_eq_neg']
theorem originalGraphPlane_conjugate {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    conjugate (normalizedRealForm r) (originalGraphPlane Z) =
      originalGraphPlane (Z.map conj) := by
  ext v
  rw [mem_conjugate_iff, normalizedRealForm_conjMap, originalGraphPlane_mem,
    originalGraphPlane_mem]
  constructor <;> intro h
  · funext i
    have hi := congrArg conj (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, map_sum] using hi
  · funext i
    have hi := congrArg conj (congrFun h i)
    simpa [Matrix.mulVec, dotProduct, map_sum] using hi
theorem graphQuotient_real {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : GraphReal r) :
    graphQuotient Z ((normalizedRealForm r).embed v) = realGraphPeriod Z v ∧
      realGraphPeriod Z v = normalizedCoordinate r Z (v.2,v.1) := by
  rw [(normalizedRealForm_coordinates r v 0).1, graphQuotient_apply]
  exact ⟨rfl, add_comm _ _⟩

def originalGraphFrame {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    (Fin r → ℂ) →L[ℂ] GraphComplex r :=
  (ContinuousLinearMap.id ℂ (Fin r → ℂ)).prod (-Z.mulVecLin.toContinuousLinearMap)
theorem originalGraphFrame_apply {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ) :
    originalGraphFrame Z v = (v,-Z.mulVec v) := rfl

theorem originalGraphPlane_transverse_iff {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    IsCompl (originalGraphPlane Z) (conjugate (normalizedRealForm r) (originalGraphPlane Z)) ↔
      IsUnit (Z.map Complex.im).det := by
  constructor
  · intro h
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    change Function.Injective (Z.map Complex.im).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro x hx
    change (Z.map Complex.im).mulVec x = 0 at hx
    let v : GraphReal r := (x, -(Z.map Complex.re).mulVec x)
    have hv : (normalizedRealForm r).embed v ∈ originalGraphPlane Z := by
      change graphQuotient Z ((normalizedRealForm r).embed v) = 0
      rw [(graphQuotient_real Z v).1]
      funext i
      apply Complex.ext
      · simpa [v] using (realGraphPeriod_re_im Z v i).1
      · simpa [v, hx] using (realGraphPeriod_re_im Z v i).2
    have hvc : (normalizedRealForm r).embed v ∈
        conjugate (normalizedRealForm r) (originalGraphPlane Z) := by
      rw [mem_conjugate_iff, RealForm.conjMap_embed]
      exact hv
    have hz := Submodule.disjoint_def.mp h.disjoint _ hv hvc
    have hz' := congrArg (fun w => ((normalizedRealForm r).re w).1) hz
    simpa [v, RealForm.re_embed] using hz'
  · intro h
    have hb : Function.Bijective (fun v : GraphReal r =>
        graphQuotient Z ((normalizedRealForm r).embed v)) := by
      simpa only [(graphQuotient_real Z _).1] using (realGraphPeriod_bijective_iff Z).2 h
    exact (real_bijective_kernel_period (normalizedRealForm r) (graphQuotient Z) hb).2.1

/-- Multiplication by a matrix, as a linear operation on matrices. -/
def graphMulVecMap (r : ℕ) : (Fin r → Fin r → ℂ) →L[ℂ]
    ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap

/-- The real linear map underlying a graph period coordinate. -/
def realGraphLinear {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) : GraphReal r →L[ℝ] (Fin r → ℂ) :=
  (graphQuotient Z).restrictScalars ℝ |>.comp (normalizedRealForm r).embed

theorem realGraphLinear_apply {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) (v : GraphReal r) :
    realGraphLinear Z v = realGraphPeriod Z v := (graphQuotient_real Z v).1

/-- The real period isomorphism for a transverse graph. -/
def realGraphLinearEquiv {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) : GraphReal r ≃L[ℝ] (Fin r → ℂ) :=
  (LinearEquiv.ofBijective (realGraphLinear Z).toLinearMap
    (by
      change Bijective (fun v => realGraphLinear Z v)
      simpa only [realGraphLinear_apply] using
      (realGraphPeriod_bijective_iff Z).2 hZ)).toContinuousLinearEquiv

theorem realGraphLinear_inverse {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) (v : Fin r → ℂ) :
    (realGraphLinear Z).inverse v = realGraphInverse Z v := by
  change ((realGraphLinearEquiv Z hZ).toContinuousLinearMap).inverse v = _
  rw [ContinuousLinearMap.inverse_equiv]
  apply (realGraphLinearEquiv Z hZ).injective
  change (realGraphLinearEquiv Z hZ) ((realGraphLinearEquiv Z hZ).symm v) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change v = realGraphLinear Z (realGraphInverse Z v)
  rw [realGraphLinear_apply, realGraphInverse_right Z hZ]

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (a : Atlas E B) {r : ℕ} (Z : B → Matrix (Fin r) (Fin r) ℂ)
variable (hZ : ∀ i j, Hol a.charts (inferInstance : ChartedSpace ℂ ℂ) (fun b => Z b i j))
variable (hY : ∀ b, IsUnit ((Z b).map Complex.im).det)

omit [FiniteDimensional ℂ E] in
include hZ in
/-- The matrix of the graph quotient varies holomorphically. -/
theorem graphQuotient_holomorphic : Hol a.charts
    (inferInstance : ChartedSpace (GraphComplex r →L[ℂ] (Fin r → ℂ))
      (GraphComplex r →L[ℂ] (Fin r → ℂ))) (fun b => graphQuotient (Z b)) := by
  let _i := a.charts
  have hm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin r → Fin r → ℂ) 1 (fun b i j => Z b i j) :=
    contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr (hZ i)
  have hv := (graphMulVecMap r).contDiff.contMDiff.comp hm
  have h := (hv.clm_comp (contMDiff_const (c := ContinuousLinearMap.fst ℂ
    (Fin r → ℂ) (Fin r → ℂ)))).add
    (contMDiff_const (c := ContinuousLinearMap.snd ℂ (Fin r → ℂ) (Fin r → ℂ)))
  change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, GraphComplex r →L[ℂ] (Fin r → ℂ)) 1 _
  convert h using 1
  funext b
  apply ContinuousLinearMap.ext
  intro v
  change graphQuotient (Z b) v = (Z b).mulVec v.1 + v.2
  exact graphQuotient_apply (Z b) v

def originalGraphMatrixInput (hZ : ∀ i j, Hol a.charts (inferInstance : ChartedSpace ℂ ℂ) (fun b => Z b i j))
    (hY : ∀ b, IsUnit ((Z b).map Complex.im).det) : QuotientMatrixInput.{0,uB,uE,0,0,0} (F := Fin r → ℂ) a (normalizedRealForm r) where
  Index := PUnit
  domain := fun _ => ⊤
  cover := fun _ => ⟨PUnit.unit, trivial⟩
  matrix := fun _ b => graphQuotient (Z b)
  holomorphic := by
    let _i := a.charts
    exact fun _ => (graphQuotient_holomorphic a Z hZ).contMDiffOn
  real_bijective := fun _ b _ => by
    simpa only [(graphQuotient_real (Z b) _).1] using (realGraphPeriod_bijective_iff (Z b)).2 (hY b)
  same_kernel := fun _ _ _ _ _ => rfl

def originalGraphFamily : HolomorphicPeriodFamily (Fin r → ℂ) a (normalizedRealForm r) :=
  ofQuotientMatrices a (normalizedRealForm r) (originalGraphMatrixInput a Z hZ hY)
theorem originalGraphFamily_plane (b : B) :
    (originalGraphFamily a Z hZ hY).plane b = originalGraphPlane (Z b) :=
  ofQuotientMatrices_kernel a (normalizedRealForm r) (originalGraphMatrixInput a Z hZ hY)
    PUnit.unit b trivial

def originalGraphQuotientFrame : QuotientFrame (originalGraphFamily a Z hZ hY) where
  domain := ⊤
  matrix := fun b => graphQuotient (Z b)
  holomorphic := by
    let _i := a.charts
    exact (graphQuotient_holomorphic a Z hZ).contMDiffOn
  surjective := fun b _ v => ⟨(0,v), by simp [graphQuotient_apply]⟩
  kernel := fun b _ => (originalGraphFamily_plane a Z hZ hY b).symm

theorem originalGraphFamily_frame :
    Hol a.charts (inferInstance : ChartedSpace ((Fin r → ℂ) →L[ℂ] GraphComplex r)
      ((Fin r → ℂ) →L[ℂ] GraphComplex r)) (fun b => originalGraphFrame (Z b)) ∧
    ∀ b, Function.Injective (originalGraphFrame (Z b)) ∧
      (originalGraphFrame (Z b)).toLinearMap.range = (originalGraphFamily a Z hZ hY).plane b := by
  constructor
  · let _i := a.charts
    have hm : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin r → Fin r → ℂ) 1 (fun b i j => Z b i j) :=
      contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr (hZ i)
    have hv := (graphMulVecMap r).contDiff.contMDiff.comp hm
    have h := (contMDiff_const (c := ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin r → ℂ))).add
      ((contMDiff_const (c := ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin r → ℂ))).clm_comp hv.neg)
    change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, (Fin r → ℂ) →L[ℂ] GraphComplex r) 1 _
    convert h using 1
    funext b
    apply ContinuousLinearMap.ext
    intro v
    change (v, -(Z b).mulVec v) = (v, 0) + (0, -(Z b).mulVec v)
    simp
  · intro b
    refine ⟨fun x y h => congrArg Prod.fst h, ?_⟩
    rw [originalGraphFamily_plane]
    ext v
    rw [originalGraphPlane_mem]
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · intro h
      exact ⟨v.1, Prod.ext rfl h.symm⟩

def originalGraphAtlas : Atlas (E × (Fin r → ℂ)) (B × GraphReal r) :=
  vectorAtlas (originalGraphFamily a Z hZ hY)
theorem originalGraphAtlas_compatible :
    Smooth (originalGraphAtlas a Z hZ hY).charts (realProductCharts (V := GraphReal r) a) id ∧
    Smooth (realProductCharts (V := GraphReal r) a) (originalGraphAtlas a Z hZ hY).charts id :=
  vectorAtlas_real_compatible (originalGraphFamily a Z hZ hY)
theorem originalGraphAtlas_sections (x : GraphReal r) :
    Hol a.charts (originalGraphAtlas a Z hZ hY).charts (fun b => (b,x)) :=
  (vector_sections_fibres (originalGraphFamily a Z hZ hY)).1 x

/-- The real period isomorphism of the global quotient frame. -/
def graphRealEquiv (b : B) : GraphReal r ≃L[ℝ] (Fin r → ℂ) :=
  frameRealEquiv (originalGraphFamily a Z hZ hY) (originalGraphQuotientFrame a Z hZ hY) b trivial

theorem graphRealEquiv_apply (b : B) (x : GraphReal r) :
    graphRealEquiv a Z hZ hY b x = realGraphPeriod (Z b) x := by
  exact (frameRealEquiv_apply (originalGraphFamily a Z hZ hY)
    (originalGraphQuotientFrame a Z hZ hY) b (show b ∈ (originalGraphQuotientFrame a Z hZ hY).domain from trivial) x).trans
    (graphQuotient_real (Z b) x).1

theorem graphRealEquiv_symm_apply (b : B) (v : Fin r → ℂ) :
    (graphRealEquiv a Z hZ hY b).symm v = realGraphInverse (Z b) v := by
  apply (graphRealEquiv a Z hZ hY b).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, graphRealEquiv_apply,
    realGraphInverse_right (Z b) (hY b)]

omit [FiniteDimensional ℂ E] in
include hZ hY in
/-- The inverse real period coordinate is continuous in both variables. -/
theorem realGraphInverse_continuous :
    Continuous (fun p : B × (Fin r → ℂ) => realGraphInverse (Z p.1) p.2) := by
  let _i := a.charts
  have hM : Continuous (fun b => realGraphLinear (Z b)) :=
    (restrictEmbed (F := Fin r → ℂ) (normalizedRealForm r)).continuous.comp
      (graphQuotient_holomorphic a Z hZ).continuous
  have hc : Continuous (fun p : B × (Fin r → ℂ) => (realGraphLinear (Z p.1)).inverse p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (realGraphLinearEquiv (Z p.1) (hY p.1))).continuousAt
    change ContinuousAt ContinuousLinearMap.inverse (realGraphLinear (Z p.1)) at h
    exact (h.comp (x := p) (hM.comp continuous_fst).continuousAt).clm_apply continuousAt_snd
  simpa only [realGraphLinear_inverse _ (hY _)] using hc

def originalGraphCoordinate (hZ : ∀ i j, Hol a.charts (inferInstance : ChartedSpace ℂ ℂ) (fun b => Z b i j))
    (hY : ∀ b, IsUnit ((Z b).map Complex.im).det) : (B × GraphReal r) ≃ₜ (B × (Fin r → ℂ)) where
  toFun p := (p.1,realGraphPeriod (Z p.1) p.2)
  invFun p := (p.1,realGraphInverse (Z p.1) p.2)
  left_inv := fun p => Prod.ext rfl (realGraphInverse_left (Z p.1) (hY p.1) p.2)
  right_inv := fun p => Prod.ext rfl (realGraphInverse_right (Z p.1) (hY p.1) p.2)
  continuous_toFun := by
    let _i := a.charts
    refine continuous_fst.prodMk ?_
    have h := ((graphQuotient_holomorphic a Z hZ).continuous.comp continuous_fst).clm_apply
      ((normalizedRealForm r).embed.continuous.comp continuous_snd)
    simpa only [Function.comp_apply, (graphQuotient_real _ _).1] using h
  continuous_invFun := continuous_fst.prodMk (realGraphInverse_continuous a Z hZ hY)

def originalGraphProductCharts (a : Atlas E B) (r : ℕ) :
    ChartedSpace (E × (Fin r → ℂ)) (B × (Fin r → ℂ)) :=
  letI := a.charts
  prodChartedSpace E B (Fin r → ℂ) (Fin r → ℂ)

theorem originalGraphCoordinate_biholomorphic :
    Bihol (originalGraphAtlas a Z hZ hY).charts
      (originalGraphProductCharts a r)
      (originalGraphCoordinate a Z hZ hY) := by
  let _i := a.charts
  have _j := a.manifold
  let P := originalGraphFamily a Z hZ hY
  let Q := originalGraphQuotientFrame a Z hZ hY
  let _i := (vectorAtlas P).charts
  have _j := (vectorAtlas P).manifold
  let _i := originalGraphProductCharts a r
  constructor
  · intro p
    let e := chartAt E p.1
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B :=
      StructureGroupoid.chart_mem_maximalAtlas _ p.1
    have hp : p.1 ∈ e.source := mem_chart_source E p.1
    let c := periodChart P Q e (fun _ _ => trivial)
    have hc := periodChart_mem_maximalAtlas P Q e (fun _ _ => trivial) he
    have hcp : p ∈ c.source := ⟨hp, trivial⟩
    have hi : ContMDiffAt 𝓘(ℂ, E × (Fin r → ℂ))
        𝓘(ℂ, E × (Fin r → ℂ)) 1 (fun w : E × (Fin r → ℂ) => (e.symm w.1, w.2)) (c p) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hp)).comp (c p)
        contMDiffAt_fst).prodMk contMDiffAt_snd
    have h := hi.comp p (contMDiffAt_of_mem_maximalAtlas hc hcp)
    apply h.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
    change (q.1, realGraphPeriod (Z q.1) q.2) =
      (e.symm (e q.1), graphQuotient (Z q.1) ((normalizedRealForm r).embed q.2))
    rw [e.left_inv hq, (graphQuotient_real _ _).1]
  · intro p
    let e := chartAt E p.1
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B :=
      StructureGroupoid.chart_mem_maximalAtlas _ p.1
    have hp : p.1 ∈ e.source := mem_chart_source E p.1
    let c := periodChart P Q e (fun _ _ => trivial)
    have hc := periodChart_mem_maximalAtlas P Q e (fun _ _ => trivial) he
    have hi : ContMDiffAt 𝓘(ℂ, E × (Fin r → ℂ))
        𝓘(ℂ, E × (Fin r → ℂ)) 1 (fun q : B × (Fin r → ℂ) => (e q.1, q.2)) p :=
      ((contMDiffAt_of_mem_maximalAtlas he hp).comp p contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have h := (contMDiffAt_symm_of_mem_maximalAtlas hc
      (show (e p.1, p.2) ∈ c.target from ⟨e.map_source hp, trivial⟩)).comp p hi
    apply h.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with q hq
    change (q.1, realGraphInverse (Z q.1) q.2) =
      (e.symm (e q.1), (frameRealMap P Q (e.symm (e q.1))).inverse q.2)
    rw [e.left_inv hq, inverse_frameRealMap P Q q.1 (show q.1 ∈ Q.domain from trivial)]
    exact Prod.ext rfl (graphRealEquiv_symm_apply a Z hZ hY q.1 q.2).symm

theorem originalGraphCoordinate_smooth :
    Smooth (realProductCharts (V := GraphReal r) a)
      (originalGraphProductCharts a r)
      (originalGraphCoordinate a Z hZ hY) ∧
    Smooth (originalGraphProductCharts a r)
      (realProductCharts (V := GraphReal r) a) (originalGraphCoordinate a Z hZ hY).symm := by
  have h := originalGraphCoordinate_biholomorphic a Z hZ hY
  have hc := originalGraphAtlas_compatible a Z hZ hY
  have hf := hol_real _ _ h.1
  have hi := hol_real _ _ h.2
  constructor
  · exact @ContMDiff.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (realProductCharts (V := GraphReal r) a) (originalGraphAtlas a Z hZ hY).charts
      (originalGraphProductCharts a r) id ∞ (originalGraphCoordinate a Z hZ hY) hf hc.2
  · exact @ContMDiff.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (originalGraphProductCharts a r) (originalGraphAtlas a Z hZ hY).charts
      (realProductCharts (V := GraphReal r) a) (originalGraphCoordinate a Z hZ hY).symm ∞ id hc.1 hi

end
end ComplexGeometry
end
