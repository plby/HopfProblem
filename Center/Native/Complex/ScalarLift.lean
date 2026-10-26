/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.Marking
import Lib.Geometry.Complex.Uniformization.ModularTriangle

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

/-- The normalized coordinate of the native reflected triangle. -/
def nativeCoarseCoordinate : UpperHalfPlane → ℂ := triangleCoordinate nativeTriangle

theorem nativeCoarseCoordinate_holomorphic : Hol baseAtlas.charts complexCharts nativeCoarseCoordinate :=
  triangleCoordinate_holomorphic nativeTriangle

/-- A holomorphic map into the lower half-plane lifting the native coordinate through the modular
coordinate and intertwining the two native generators with the modular ones. -/
def ScalarLiftCondition (t : UpperHalfPlane → ℂ) : Prop :=
  Hol baseAtlas.charts complexCharts t ∧ (∀ z, (t z).im < 0) ∧
  (∀ z, ∀ ht : (t z).im < 0, modularCoordinate ⟨t z,ht⟩ = nativeCoarseCoordinate z) ∧
  (∀ z, t (Center.Native.a₁ • z) = (t z-1)/t z) ∧
  (∀ z, t (Center.Native.a₂ • z) = -1/t z)

/-- The native coordinate takes the prescribed values at its two elliptic vertices. -/
theorem nativeCoarseCoordinate_values : nativeCoarseCoordinate nativeFirstPoint=0 ∧
    nativeCoarseCoordinate nativeSecondPoint=1 := by
  have hv:=trianglePlaneLift_vertex_values nativeTriangle
  rw [← triangleCoordinate_eq] at hv
  exact hv

/-- The normalized coordinate is invariant under the native action. -/
theorem nativeCoarseCoordinate_invariant (g : Center.Native.Γ) (z : UpperHalfPlane) :
    nativeCoarseCoordinate (g•z)=nativeCoarseCoordinate z := by
  unfold nativeCoarseCoordinate
  rw [triangleCoordinate_eq,trianglePlaneLift_smul]

/-- The multiplicity of a triangle coordinate is constant along its orbits. -/
theorem triangleMultiplicity_action {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {m n : ℕ} (T : ReflectedTriangle G m n) (g : G) (p : UpperHalfPlane) :
    curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) (g•p) =
      curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate T) p := by
  rw [triangleMultiplicity_upper,triangleMultiplicity_upper]
  let A : ℂ → ℂ := fun w=>(g•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane=>(g•z : UpperHalfPlane).coe) :=
    UpperHalfPlane.mdifferentiable_coe.comp ((T.holomorphic g).mdifferentiable one_ne_zero)
  have hA : AnalyticAt ℂ A (p:ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hd).analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos)
  have hAd : deriv A (p:ℂ)≠0 := triangleAction_deriv_ne_zero T g p
  let F : ℂ → ℂ := fun w=>triangleCoordinate T (UpperHalfPlane.ofComplex w)-triangleCoordinate T (g•p)
  have he:=analyticOrderAt_comp_of_deriv_ne_zero (f:=F) hA hAd
  simpa only [F,A,Function.comp_def,UpperHalfPlane.ofComplex_apply,triangleCoordinate_eq,
    trianglePlaneLift_smul] using he.symm

/-- The two native elliptic fibres have multiplicities three and four. -/
theorem nativeCoarseCoordinate_elliptic_orders (z : UpperHalfPlane) :
    (nativeCoarseCoordinate z=0 → curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate z=3) ∧
    (nativeCoarseCoordinate z=1 → curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate z=4) := by
  constructor
  · intro hz
    have he:=hz.trans nativeCoarseCoordinate_values.1.symm
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z nativeFirstPoint).mp he)
    change g•nativeFirstPoint=z at hg
    rw [← hg]
    exact (triangleMultiplicity_action nativeTriangle g nativeFirstPoint).trans (triangleCoordinate_orders nativeTriangle).1
  · intro hz
    have he:=hz.trans nativeCoarseCoordinate_values.2.symm
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits nativeTriangle z nativeSecondPoint).mp he)
    change g•nativeSecondPoint=z at hg
    rw [← hg]
    exact (triangleMultiplicity_action nativeTriangle g nativeSecondPoint).trans (triangleCoordinate_orders nativeTriangle).2.1

/-- The two modular elliptic fibres have multiplicities three and two. -/
theorem modularCoordinate_elliptic_orders (z : LowerHalfPlane) :
    (modularCoordinate z=0 → curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate z=3) ∧
    (modularCoordinate z=1 → curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate z=2) := by
  have hm : curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularCoordinate z =
      curveMultiplicity upperAtlas ⟨complexCharts,by infer_instance⟩ (triangleCoordinate modularTriangle) (lowerToUpper z) :=
    modularMultiplicity_neg _ _
  rw [hm]
  constructor
  · intro hz
    have he:=hz.trans modularCoordinate_normalized.1.symm
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits modularTriangle _ _).mp he)
    change g•lowerToUpper modularFirstPoint=lowerToUpper z at hg
    rw [← hg]
    exact (triangleMultiplicity_action modularTriangle g _).trans (triangleCoordinate_orders modularTriangle).1
  · intro hz
    have he:=hz.trans modularCoordinate_normalized.2.1.symm
    obtain ⟨g,hg⟩ := Quotient.exact ((triangleCoordinate_orbits modularTriangle _ _).mp he)
    change g•lowerToUpper modularSecondPoint=lowerToUpper z at hg
    rw [← hg]
    exact (triangleMultiplicity_action modularTriangle g _).trans (triangleCoordinate_orders modularTriangle).2.1

/-- The native ramification indices are divisible by the modular indices. -/
theorem scalarLift_ramification (x : UpperHalfPlane)
    (hx : nativeCoarseCoordinate x∈modularBranchedCover.branchValues)
    (y : LowerHalfPlane) (hy : modularBranchedCover.map y=nativeCoarseCoordinate x) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ nativeCoarseCoordinate x=m ∧
      curveMultiplicity lowerAtlas ⟨complexCharts,by infer_instance⟩ modularBranchedCover.map y=r ∧ r∣m := by
  change nativeCoarseCoordinate x∈({0,1}:Set ℂ) at hx
  change modularCoordinate y=nativeCoarseCoordinate x at hy
  rcases Set.mem_insert_iff.mp hx with hx | hx
  · exact ⟨3,3,by norm_num,by norm_num,(nativeCoarseCoordinate_elliptic_orders x).1 hx,
      (modularCoordinate_elliptic_orders y).1 (hy.trans hx),dvd_refl _⟩
  · have hx:=Set.mem_singleton_iff.mp hx
    exact ⟨4,2,by norm_num,by norm_num,(nativeCoarseCoordinate_elliptic_orders x).2 hx,
      (modularCoordinate_elliptic_orders y).2 (hy.trans hx),by norm_num⟩

/-- A regular initial value determines a unique holomorphic modular lift. -/
theorem scalarLift_based (x : UpperHalfPlane) (hx : nativeCoarseCoordinate x∉({0,1}:Set ℂ))
    (y : LowerHalfPlane) (hy : modularCoordinate y=nativeCoarseCoordinate x) :
    ∃! f : UpperHalfPlane → LowerHalfPlane, Hol baseAtlas.charts lowerAtlas.charts f ∧
      modularCoordinate ∘ f=nativeCoarseCoordinate ∧ f x=y := by
  exact completedPullback_based_lift_of_covering baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩
    modularBranchedCover nativeCoarseCoordinate nativeCoarseCoordinate_holomorphic
    (completedPullback_covering_surjective baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩
      modularBranchedCover nativeCoarseCoordinate nativeCoarseCoordinate_holomorphic scalarLift_ramification).1 x hx y hy

/-- The closed-chamber representative of a real normalized coordinate. -/
def triangleRealSection {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {m n : ℕ} (T : ReflectedTriangle G m n) (t : ℝ) : UpperHalfPlane :=
  ((triangleHalfPlaneHomeomorph T).symm ⟨(t:ℂ),by change 0≤triangleHalfPlaneOrientation T*(t:ℂ).im; simp⟩).val

theorem triangleRealSection_continuous {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {m n : ℕ} (T : ReflectedTriangle G m n) : Continuous (triangleRealSection T) :=
  continuous_subtype_val.comp ((triangleHalfPlaneHomeomorph T).symm.continuous.comp
    (Complex.continuous_ofReal.subtype_mk _))

theorem triangleRealSection_value {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {m n : ℕ} (T : ReflectedTriangle G m n) (t : ℝ) : triangleCoordinate T (triangleRealSection T t)=(t:ℂ) := by
  rw [triangleCoordinate_eq]
  change trianglePlaneLift T ((triangleHalfPlaneHomeomorph T).symm ⟨(t:ℂ),by change 0≤triangleHalfPlaneOrientation T*(t:ℂ).im; simp⟩).val = _
  rw [trianglePlaneLift_chamber,(triangleHalfPlaneHomeomorph T).apply_symm_apply]

theorem triangleRealSection_endpoints {G : Type*} [Group G] [MulAction G UpperHalfPlane]
    {m n : ℕ} (T : ReflectedTriangle G m n) : triangleRealSection T 0=T.p₁ ∧ triangleRealSection T 1=T.p₂ := by
  constructor
  · have he : triangleHalfPlaneHomeomorph T ⟨T.p₁,(triangle_vertex_properties T).1.1⟩ = ⟨0,by change 0≤triangleHalfPlaneOrientation T*(0:ℂ).im; simp⟩ :=
      Subtype.ext (triangleHalfPlaneHomeomorph_first T)
    have he':=congrArg (fun w=>((triangleHalfPlaneHomeomorph T).symm w).val) he
    simp only [Homeomorph.symm_apply_apply] at he'
    exact he'.symm
  · have he : triangleHalfPlaneHomeomorph T ⟨T.p₂,(triangle_vertex_properties T).2.1⟩ = ⟨1,by change 0≤triangleHalfPlaneOrientation T*(1:ℂ).im; simp⟩ :=
      Subtype.ext (triangleHalfPlaneHomeomorph_second T)
    have he':=congrArg (fun w=>((triangleHalfPlaneHomeomorph T).symm w).val) he
    simp only [Homeomorph.symm_apply_apply] at he'
    exact he'.symm

/-- The native real boundary section. -/
def nativeRealSection : ℝ → UpperHalfPlane := triangleRealSection nativeTriangle
/-- The lower modular real boundary section. -/
def modularRealSection (t : ℝ) : LowerHalfPlane := lowerToUpper.symm (triangleRealSection modularTriangle t)

theorem modularRealSection_value (t : ℝ) : modularCoordinate (modularRealSection t)=(t:ℂ) := by
  change triangleCoordinate modularTriangle (lowerToUpper (lowerToUpper.symm _)) = _
  rw [lowerToUpper.apply_symm_apply,triangleRealSection_value]

theorem modularRealSection_endpoints : modularRealSection 0=modularFirstPoint ∧ modularRealSection 1=modularSecondPoint := by
  constructor
  · change lowerToUpper.symm (triangleRealSection modularTriangle 0)=_
    rw [(triangleRealSection_endpoints modularTriangle).1]
    exact lowerToUpper.symm_apply_apply _
  · change lowerToUpper.symm (triangleRealSection modularTriangle 1)=_
    rw [(triangleRealSection_endpoints modularTriangle).2]
    exact lowerToUpper.symm_apply_apply _

/-- The real interval fixes both finite values of a holomorphic lift. -/
theorem scalarLift_marked_exists : ∃ f : UpperHalfPlane → LowerHalfPlane,
    Hol baseAtlas.charts lowerAtlas.charts f ∧ modularCoordinate ∘ f=nativeCoarseCoordinate ∧
      f nativeFirstPoint=modularFirstPoint ∧ f nativeSecondPoint=modularSecondPoint := by
  have hx : nativeCoarseCoordinate (nativeRealSection (1/2))∉({0,1}:Set ℂ) := by
    rw [show nativeCoarseCoordinate (nativeRealSection (1/2))=(1/2:ℂ) from by simpa [nativeCoarseCoordinate,nativeRealSection] using triangleRealSection_value nativeTriangle (1/2)]
    norm_num
  have hy : modularCoordinate (modularRealSection (1/2))=nativeCoarseCoordinate (nativeRealSection (1/2)) :=
    (modularRealSection_value _).trans (triangleRealSection_value nativeTriangle _).symm
  obtain ⟨f,⟨hf,hcomp,hbase⟩,_⟩ := scalarLift_based (nativeRealSection (1/2)) hx (modularRealSection (1/2)) hy
  have hC (t : ℝ) : modularCoordinate (f (nativeRealSection t))=(t:ℂ) :=
    (congrFun hcomp (nativeRealSection t)).trans (triangleRealSection_value nativeTriangle t)
  have hr (t : Set.Ioo (0:ℝ) 1) : (t.val:ℂ)∉({0,1}:Set ℂ) := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Complex.ofReal_eq_zero,← Complex.ofReal_one,Complex.ofReal_inj]
    exact not_or.mpr ⟨ne_of_gt t.property.1,ne_of_lt t.property.2⟩
  let F : Set.Ioo (0:ℝ) 1 → {y : LowerHalfPlane // modularCoordinate y∉({0,1}:Set ℂ)} :=
    fun t=>⟨f (nativeRealSection t.val),by rw [hC]; exact hr t⟩
  let H : Set.Ioo (0:ℝ) 1 → {y : LowerHalfPlane // modularCoordinate y∉({0,1}:Set ℂ)} :=
    fun t=>⟨modularRealSection t.val,by rw [modularRealSection_value]; exact hr t⟩
  have hFc : Continuous F := ((hf.continuous.comp (triangleRealSection_continuous nativeTriangle)).comp continuous_subtype_val).subtype_mk _
  have hHc : Continuous H := ((lowerToUpper.symm.continuous.comp (triangleRealSection_continuous modularTriangle)).comp continuous_subtype_val).subtype_mk _
  have he : F=H := modularCoordinate_covering.eq_of_comp_eq hFc hHc
    (by funext t; apply Subtype.ext; exact (hC t.val).trans (modularRealSection_value t.val).symm)
    ⟨1/2,by norm_num⟩ (Subtype.ext hbase)
  have heq : Set.EqOn (f ∘ nativeRealSection) modularRealSection (Set.Ioo (0:ℝ) 1) := by
    intro t ht
    exact congrArg Subtype.val (congrFun he ⟨t,ht⟩)
  have hec := heq.closure (hf.continuous.comp (triangleRealSection_continuous nativeTriangle))
    (lowerToUpper.symm.continuous.comp (triangleRealSection_continuous modularTriangle))
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hec
  have h₀:=hec (show (0:ℝ)∈Set.Icc 0 1 from by norm_num)
  have h₁:=hec (show (1:ℝ)∈Set.Icc 0 1 from by norm_num)
  change f (nativeRealSection 0)=modularRealSection 0 at h₀
  change f (nativeRealSection 1)=modularRealSection 1 at h₁
  rw [show nativeRealSection 0=nativeFirstPoint from (triangleRealSection_endpoints nativeTriangle).1,
    modularRealSection_endpoints.1] at h₀
  rw [show nativeRealSection 1=nativeSecondPoint from (triangleRealSection_endpoints nativeTriangle).2,
    modularRealSection_endpoints.2] at h₁
  exact ⟨f,hf,hcomp,h₀,h₁⟩

/-- Two holomorphic modular lifts differ by a single modular transformation. -/
theorem scalarLift_deck_difference (f h : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (hh : Hol baseAtlas.charts lowerAtlas.charts h)
    (hfc : modularCoordinate ∘ f=nativeCoarseCoordinate)
    (hhc : modularCoordinate ∘ h=nativeCoarseCoordinate) :
    ∃ g : ModularLowerGroup, h=fun z=>g.val (f z) := by
  let x:=nativeRealSection (1/2)
  have hx : nativeCoarseCoordinate x∉({0,1}:Set ℂ) := by
    have he : nativeCoarseCoordinate x=(1/2:ℂ) := by simpa [x,nativeRealSection,nativeCoarseCoordinate] using triangleRealSection_value nativeTriangle (1/2)
    rw [he]
    norm_num
  obtain ⟨g,hg⟩ := (modularCoordinate_orbit (h x) (f x)).mp ((congrFun hhc x).trans (congrFun hfc x).symm)
  obtain ⟨F,hF,huniq⟩ := scalarLift_based x hx (h x) (congrFun hhc x)
  refine ⟨g,(huniq h ⟨hh,hhc,rfl⟩).trans (huniq (fun z=>g.val (f z)) ⟨?_,?_,hg⟩).symm⟩
  · exact (modularLower_biholomorphic g).1.comp hf
  · funext z
    exact (modularCoordinate_invariant g (f z)).trans (congrFun hfc z)

/-- Multiplicities multiply under composition of holomorphic curve maps. -/
theorem scalarCurveMultiplicity_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (a : Atlas ℂ X) (b : Atlas ℂ Y) (c : Atlas ℂ Z) (f : X → Y) (g : Y → Z)
    (hf : Hol a.charts b.charts f) (hg : Hol b.charts c.charts g) (x : X) :
    curveMultiplicity a c (g ∘ f) x=curveMultiplicity b c g (f x)*curveMultiplicity a b f x := by
  letI:=a.charts
  letI:=b.charts
  letI:=c.charts
  obtain ⟨d⟩:=centeredCurveChart_exists a x
  obtain ⟨e⟩:=centeredCurveChart_exists b (f x)
  obtain ⟨j⟩:=centeredCurveChart_exists c (g (f x))
  let F:=e.chart ∘ f ∘ d.chart.symm
  let G:=j.chart ∘ g ∘ e.chart.symm
  have hF:=liftGerm_chartExpression_analytic a b f hf x d e
  have hG:=liftGerm_chartExpression_analytic b c g hg (f x) e j
  have hF0 : F 0=0 := by
    change e.chart (f (d.chart.symm 0))=0
    rw [liftGerm_chart_symm_zero a x d,e.center]
  have hd0 : (0:ℂ)∈d.chart.target := d.center ▸ d.chart.map_source d.mem_source
  have hne : ∀ᶠ w : ℂ in 𝓝 0, f (d.chart.symm w)∈e.chart.source := by
    have hc:=hf.continuous.continuousAt.comp (d.chart.symm.continuousAt hd0)
    apply hc
    change e.chart.source ∈ 𝓝 (f (d.chart.symm 0))
    rw [liftGerm_chart_symm_zero a x d]
    exact e.chart.open_source.mem_nhds e.mem_source
  have he : j.chart ∘ (g ∘ f) ∘ d.chart.symm =ᶠ[𝓝 0] G ∘ F := by
    filter_upwards [hne] with w hw
    change j.chart (g (f (d.chart.symm w)))=j.chart (g (e.chart.symm (e.chart (f (d.chart.symm w)))))
    rw [e.chart.left_inv hw]
  rw [liftGerm_multiplicity_chart a c (g ∘ f) (hg.comp hf) x d j,
    liftGerm_multiplicity_chart b c g hg (f x) e j,
    liftGerm_multiplicity_chart a b f hf x d e,analyticOrderAt_congr he]
  have hG' : AnalyticAt ℂ G (F 0) := hF0.symm ▸ hG
  simpa only [hF0,sub_zero] using hG'.analyticOrderAt_comp hF

/-- A lift with the marked elliptic values has orders one and two there. -/
theorem scalarLift_marked_orders (f : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (hc : modularCoordinate ∘ f=nativeCoarseCoordinate)
    (h₁ : f nativeFirstPoint=modularFirstPoint) (h₂ : f nativeSecondPoint=modularSecondPoint) :
    curveMultiplicity baseAtlas lowerAtlas f nativeFirstPoint=1 ∧
    curveMultiplicity baseAtlas lowerAtlas f nativeSecondPoint=2 := by
  have ho₁:=scalarCurveMultiplicity_comp baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩ f modularCoordinate hf modularCoordinate_holomorphic nativeFirstPoint
  have ho₂:=scalarCurveMultiplicity_comp baseAtlas lowerAtlas ⟨complexCharts,by infer_instance⟩ f modularCoordinate hf modularCoordinate_holomorphic nativeSecondPoint
  rw [hc,h₁,modularCoordinate_normalized.2.2.1,(nativeCoarseCoordinate_elliptic_orders nativeFirstPoint).1 nativeCoarseCoordinate_values.1] at ho₁
  rw [hc,h₂,modularCoordinate_normalized.2.2.2,(nativeCoarseCoordinate_elliptic_orders nativeSecondPoint).2 nativeCoarseCoordinate_values.2] at ho₂
  constructor
  · cases he : curveMultiplicity baseAtlas lowerAtlas f nativeFirstPoint with
    | top => simp [he] at ho₁
    | coe n =>
      rw [he] at ho₁
      norm_cast at ho₁ ⊢
      omega
  · cases he : curveMultiplicity baseAtlas lowerAtlas f nativeSecondPoint with
    | top => simp [he] at ho₂
    | coe n =>
      rw [he] at ho₂
      norm_cast at ho₂ ⊢
      omega

/-- The leading term of a holomorphic intertwiner relates the two tangent characters. -/
theorem scalarLift_leading_character (F A B : ℂ → ℂ) (p : ℂ)
    (hF : AnalyticAt ℂ F p) (hA : DifferentiableAt ℂ A p) (hB : DifferentiableAt ℂ B (F p))
    (hAp : A p=p) (hBp : B (F p)=F p) (r : ℕ)
    (horder : analyticOrderAt (fun w=>F w-F p) p=r)
    (heq : F ∘ A =ᶠ[𝓝 p] B ∘ F) : deriv B (F p)=deriv A p^r := by
  obtain ⟨u,hu,hu0,hunit⟩ := (hF.sub analyticAt_const).analyticOrderAt_eq_natCast.mp horder
  change ∀ᶠ w in 𝓝 p, F w-F p=(w-p)^r*u w at hunit
  have hAu : Tendsto A (𝓝 p) (𝓝 p) := by simpa only [hAp] using hA.continuousAt.tendsto
  have hunitA : ∀ᶠ w in 𝓝 p, F (A w)-F p=(A w-p)^r*u (A w) := hAu.eventually hunit
  have hfactor : ∀ᶠ w in 𝓝[≠] p,
      dslope A p w^r * u (A w) = u w * dslope B (F p) (F w) := by
    filter_upwards [self_mem_nhdsWithin,hunit.filter_mono nhdsWithin_le_nhds,
      hunitA.filter_mono nhdsWithin_le_nhds,
      heq.filter_mono nhdsWithin_le_nhds] with w hw hwF hwA hwE
    have hn : w-p≠0 := sub_ne_zero.mpr hw
    have hdsA := sub_smul_dslope A p w
    have hdsB := sub_smul_dslope B (F p) (F w)
    simp only [smul_eq_mul,hAp] at hdsA
    simp only [smul_eq_mul,hBp] at hdsB
    change F (A w)=B (F w) at hwE
    have he : (w-p)^r * (dslope A p w^r * u (A w)) =
        (w-p)^r * (u w * dslope B (F p) (F w)) := by
      calc
        _ = (A w-p)^r*u (A w) := by rw [← hdsA,mul_pow]; ring
        _ = F (A w)-F p := hwA.symm
        _ = B (F w)-F p := by rw [hwE]
        _ = (F w-F p)*dslope B (F p) (F w) := hdsB.symm
        _ = _ := by rw [hwF]; ring
    exact mul_left_cancel₀ (pow_ne_zero r hn) he
  have hL : ContinuousAt (fun w=>dslope A p w^r*u (A w)) p :=
    ((continuousAt_dslope_same.mpr hA).pow r).mul ((show ContinuousAt u (A p) by simpa only [hAp] using hu.continuousAt).comp hA.continuousAt)
  have hR : ContinuousAt (fun w=>u w*dslope B (F p) (F w)) p :=
    hu.continuousAt.mul ((continuousAt_dslope_same.mpr hB).comp hF.continuousAt)
  have hfactor' : (fun w=>dslope A p w^r*u (A w)) =ᶠ[𝓝[≠] p] (fun w=>u w*dslope B (F p) (F w)) := hfactor
  have he := tendsto_nhds_unique (hL.tendsto.mono_left nhdsWithin_le_nhds)
    ((hR.tendsto.mono_left nhdsWithin_le_nhds).congr' hfactor'.symm)
  simp only [dslope_same,hAp] at he
  exact (mul_left_cancel₀ hu0 (by simpa only [mul_comm (deriv A p^r)] using he)).symm

/-- An upper-half-plane map written in ambient complex coordinates is analytic. -/
theorem scalarLift_ambient_analytic (f : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (p : UpperHalfPlane) :
    AnalyticAt ℂ (fun w : ℂ=>(f (UpperHalfPlane.ofComplex w)).val) (p:ℂ) := by
  have hs : Hol baseAtlas.charts complexCharts (fun z=>(f z).val) := contMDiff_subtype_val.comp hf
  exact (UpperHalfPlane.mdifferentiable_iff.mp (hs.mdifferentiable one_ne_zero)).analyticAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos)

/-- The tangent character of a lift at a fixed point. -/
theorem scalarLift_action_character (f : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (g : Center.Native.Γ) (p : UpperHalfPlane)
    (hp : g•p=p) (B : ℂ → ℂ) (hB : DifferentiableAt ℂ B (f p).val)
    (he : ∀ z, (f (g•z)).val=B (f z).val)
    (r : ℕ) (hr : curveMultiplicity baseAtlas lowerAtlas f p=r) :
    deriv B (f p).val=(deriv (fun w : ℂ=>(g•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe) (p:ℂ))^r := by
  let F : ℂ → ℂ:=fun w=>(f (UpperHalfPlane.ofComplex w)).val
  let A : ℂ → ℂ:=fun w=>(g•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe
  have hFp : F (p:ℂ)=(f p).val := by simp only [F,UpperHalfPlane.ofComplex_apply]
  have hF : AnalyticAt ℂ F (p:ℂ) := scalarLift_ambient_analytic f hf p
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : UpperHalfPlane=>(g•z : UpperHalfPlane).coe) :=
    UpperHalfPlane.mdifferentiable_coe.comp ((nativeTriangle.holomorphic g).mdifferentiable one_ne_zero)
  have hA : DifferentiableAt ℂ A (p:ℂ) := UpperHalfPlane.mdifferentiableAt_iff.mp (ha p)
  have hAp : A (p:ℂ)=(p:ℂ) := by simp only [A,UpperHalfPlane.ofComplex_apply,hp]
  have hBp : B (F (p:ℂ))=F (p:ℂ) := by rw [hFp,← he,hp]
  have heq : F ∘ A =ᶠ[𝓝 (p:ℂ)] B ∘ F := Filter.Eventually.of_forall fun w=>by
    simp only [F,A,Function.comp_def,UpperHalfPlane.ofComplex_apply]
    exact he _
  have horder : analyticOrderAt (fun w=>F w-F (p:ℂ)) (p:ℂ)=r := by
    rw [hFp]
    exact hr
  simpa only [hFp] using scalarLift_leading_character F A B (p:ℂ) hF hA (hFp.symm ▸ hB) hAp hBp r horder heq

/-- Ambient derivatives of the two native actions at their marked points. -/
theorem scalarLift_native_action_derivatives :
    deriv (fun w : ℂ=>(Center.Native.a₁•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe) nativeFirstPoint=
      (-1+(Real.sqrt 3:ℂ)*Complex.I)/2 ∧
    deriv (fun w : ℂ=>(Center.Native.a₂•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe) nativeSecondPoint=Complex.I := by
  have he (p : UpperHalfPlane) : ∀ᶠ w : ℂ in 𝓝 (p:ℂ), 0<w.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds p.im_pos
  have h₁ : (fun w : ℂ=>(Center.Native.a₁•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe) =ᶠ[𝓝 (nativeFirstPoint:ℂ)] nativeFirstMobius := by
    filter_upwards [he nativeFirstPoint] with w hw
    have h:=(native_generator_formulas (UpperHalfPlane.ofComplex w)).1
    simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hw] using h
  have h₂ : (fun w : ℂ=>(Center.Native.a₂•UpperHalfPlane.ofComplex w : UpperHalfPlane).coe) =ᶠ[𝓝 (nativeSecondPoint:ℂ)] nativeSecondMobius := by
    filter_upwards [he nativeSecondPoint] with w hw
    have h:=(native_generator_formulas (UpperHalfPlane.ofComplex w)).2.1
    simpa only [UpperHalfPlane.ofComplex_apply_of_im_pos hw] using h
  exact ⟨h₁.deriv_eq.trans (nativeFirstMobius_deriv.trans nativeFirst_character),h₂.deriv_eq.trans nativeSecondMobius_deriv⟩

/-- The three possibilities for a transformation fixing the first modular vertex. -/
theorem scalarLift_first_stabilizer_cases (g : ModularLowerGroup) (hg : g.val modularFirstPoint=modularFirstPoint) :
    g=1 ∨ g=modularFirstElement ∨ g=modularFirstElement^2 := by
  classical
  have hfix : g•lowerToUpper modularFirstPoint=lowerToUpper modularFirstPoint := by rw [modularUpperAction_on_lower,hg]
  have hmem : g∈Subgroup.zpowers modularFirstElement := modularTriangle_first_stabilizer ▸ hfix
  have hfin : IsOfFinOrder modularFirstElement := orderOf_pos_iff.mp (by rw [modularTriangle_orders.1]; norm_num)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf,modularTriangle_orders.1] at hmem
  simp only [Finset.mem_image,Finset.mem_range] at hmem
  obtain ⟨k,hk,he⟩:=hmem
  interval_cases k <;> simp [← he]

/-- The two possibilities for a transformation fixing the second modular vertex. -/
theorem scalarLift_second_stabilizer_cases (g : ModularLowerGroup) (hg : g.val modularSecondPoint=modularSecondPoint) :
    g=1 ∨ g=modularSecondElement := by
  classical
  have hfix : g•lowerToUpper modularSecondPoint=lowerToUpper modularSecondPoint := by rw [modularUpperAction_on_lower,hg]
  have hmem : g∈Subgroup.zpowers modularSecondElement := modularTriangle_second_stabilizer ▸ hfix
  have hfin : IsOfFinOrder modularSecondElement := orderOf_pos_iff.mp (by rw [modularTriangle_orders.2]; norm_num)
  rw [hfin.mem_zpowers_iff_mem_range_orderOf,modularTriangle_orders.2] at hmem
  simp only [Finset.mem_image,Finset.mem_range] at hmem
  obtain ⟨k,hk,he⟩:=hmem
  interval_cases k <;> simp [← he]

/-- The square of the first modular generator is its displayed inverse fractional transformation. -/
theorem scalarLift_lowerFirst_sq (z : LowerHalfPlane) :
    ((modularFirstElement^2).val z).val=1/(1-z.val) := by
  change ((z.val-1)/z.val-1)/((z.val-1)/z.val)=1/(1-z.val)
  have hn : z.val-1≠0 := by
    intro he
    apply lower_one_sub_ne_zero z
    rw [sub_eq_zero.mp he]
    simp
  field_simp [lower_ne_zero z,hn,lower_one_sub_ne_zero z]
  ring

/-- The derivative of the inverse first modular generator has negative imaginary part at its vertex. -/
theorem scalarLift_lowerFirst_sq_deriv :
    (deriv (fun w : ℂ=>1/(1-w)) modularFirstPoint.val).im < 0 := by
  have hn:=lower_one_sub_ne_zero modularFirstPoint
  have hd:= (hasDerivAt_const modularFirstPoint.val (1:ℂ)).div
    ((hasDerivAt_const modularFirstPoint.val (1:ℂ)).sub (hasDerivAt_id modularFirstPoint.val)) hn
  have hd' : HasDerivAt (fun w : ℂ=>1/(1-w))
      ((0*(1-modularFirstPoint.val)-1*(0-1))/(1-modularFirstPoint.val)^2) modularFirstPoint.val := hd
  rw [hd'.deriv]
  have he : (0*(1-modularFirstPoint.val)-1*(0-1))/(1-modularFirstPoint.val)^2 =
      (-1-(Real.sqrt 3:ℂ)*Complex.I)/2 := by
    have hs : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
    have hs3 : (Real.sqrt 3:ℂ)^3=3*(Real.sqrt 3:ℂ) := by rw [pow_succ,hs]
    rw [div_eq_iff (pow_ne_zero 2 hn)]
    dsimp [modularFirstPoint]
    ring_nf
    simp only [Complex.I_sq,Complex.I_pow_three,hs,hs3]
    ring
  rw [he]
  simp only [Complex.div_ofNat_im,Complex.sub_im,Complex.neg_im,Complex.one_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
    mul_one,mul_zero,add_zero,neg_zero,zero_sub]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)

/-- A lift marked at the two elliptic points has the literal second generator law. -/
theorem scalarLift_second_equivariance (f : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (hc : modularCoordinate ∘ f=nativeCoarseCoordinate)
    (h₁ : f nativeFirstPoint=modularFirstPoint) (h₂ : f nativeSecondPoint=modularSecondPoint) :
    ∀ z, (f (Center.Native.a₂•z)).val= -1/(f z).val := by
  have hcomp : modularCoordinate ∘ (fun z=>f (Center.Native.a₂•z))=nativeCoarseCoordinate := by
    funext z
    exact (congrFun hc _).trans (nativeCoarseCoordinate_invariant _ _)
  obtain ⟨g,hg⟩ := scalarLift_deck_difference f (fun z=>f (Center.Native.a₂•z)) hf
    (hf.comp (nativeTriangle.holomorphic Center.Native.a₂)) hc hcomp
  have hfix : g.val modularSecondPoint=modularSecondPoint := by
    have he:=congrFun hg nativeSecondPoint
    rw [nativeVertices_fixed.2,h₂] at he
    exact he.symm
  rcases scalarLift_second_stabilizer_cases g hfix with hgid | hgid
  · have he : ∀ z, (f (Center.Native.a₂•z)).val=(f z).val := by
      intro z
      rw [congrFun hg z,hgid]
      rfl
    have hchar:=scalarLift_action_character f hf Center.Native.a₂ nativeSecondPoint nativeVertices_fixed.2
      id differentiableAt_id he 2 (scalarLift_marked_orders f hf hc h₁ h₂).2
    rw [scalarLift_native_action_derivatives.2] at hchar
    simp only [deriv_id,Complex.I_sq] at hchar
    norm_num at hchar
  · intro z
    rw [congrFun hg z,hgid]
    rfl

/-- A lift marked at the two elliptic points has the literal first generator law. -/
theorem scalarLift_first_equivariance (f : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (hc : modularCoordinate ∘ f=nativeCoarseCoordinate)
    (h₁ : f nativeFirstPoint=modularFirstPoint) (h₂ : f nativeSecondPoint=modularSecondPoint) :
    ∀ z, (f (Center.Native.a₁•z)).val=((f z).val-1)/(f z).val := by
  have hcomp : modularCoordinate ∘ (fun z=>f (Center.Native.a₁•z))=nativeCoarseCoordinate := by
    funext z
    exact (congrFun hc _).trans (nativeCoarseCoordinate_invariant _ _)
  obtain ⟨g,hg⟩ := scalarLift_deck_difference f (fun z=>f (Center.Native.a₁•z)) hf
    (hf.comp (nativeTriangle.holomorphic Center.Native.a₁)) hc hcomp
  have hfix : g.val modularFirstPoint=modularFirstPoint := by
    have he:=congrFun hg nativeFirstPoint
    rw [nativeVertices_fixed.1,h₁] at he
    exact he.symm
  have hpos : 0 < ((-1+(Real.sqrt 3:ℂ)*Complex.I)/2).im := by
    simp only [Complex.div_ofNat_im,Complex.add_im,Complex.neg_im,Complex.one_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,
      mul_one,mul_zero,add_zero,neg_zero,zero_add]
    positivity
  rcases scalarLift_first_stabilizer_cases g hfix with hgid | hgid | hgid
  · have he : ∀ z, (f (Center.Native.a₁•z)).val=(f z).val := by
      intro z
      rw [congrFun hg z,hgid]
      rfl
    have hchar:=scalarLift_action_character f hf Center.Native.a₁ nativeFirstPoint nativeVertices_fixed.1
      id differentiableAt_id he 1 (scalarLift_marked_orders f hf hc h₁ h₂).1
    rw [scalarLift_native_action_derivatives.1,pow_one] at hchar
    simp only [deriv_id] at hchar
    rw [← hchar,Complex.one_im] at hpos
    exact (lt_irrefl _ hpos).elim
  · intro z
    rw [congrFun hg z,hgid]
    rfl
  · have he : ∀ z, (f (Center.Native.a₁•z)).val=1/(1-(f z).val) := by
      intro z
      rw [congrFun hg z,hgid,scalarLift_lowerFirst_sq]
    have hB : DifferentiableAt ℂ (fun w : ℂ=>1/(1-w)) (f nativeFirstPoint).val :=
      (differentiableAt_const (1:ℂ)).div ((differentiableAt_const (1:ℂ)).sub differentiableAt_id)
        (lower_one_sub_ne_zero (f nativeFirstPoint))
    have hchar:=scalarLift_action_character f hf Center.Native.a₁ nativeFirstPoint nativeVertices_fixed.1
      (fun w : ℂ=>1/(1-w)) hB he 1 (scalarLift_marked_orders f hf hc h₁ h₂).1
    rw [h₁,scalarLift_native_action_derivatives.1,pow_one] at hchar
    have hn:=scalarLift_lowerFirst_sq_deriv
    rw [hchar] at hn
    exact (lt_asymm hpos hn).elim

/-- A modular transformation fixing both elliptic vertices is the identity. -/
theorem scalarLift_two_fixed_points (g : ModularLowerGroup)
    (h₁ : g.val modularFirstPoint=modularFirstPoint) (h₂ : g.val modularSecondPoint=modularSecondPoint) : g=1 := by
  rcases scalarLift_first_stabilizer_cases g h₁ with he | he | he
  · exact he
  · rw [he] at h₂
    have hr:=congrArg (fun z : LowerHalfPlane=>z.val.re) h₂
    change (((-Complex.I)-1)/(-Complex.I)).re=(-Complex.I).re at hr
    norm_num [Complex.div_re,Complex.normSq_apply] at hr
  · have hr:=congrArg (fun z : LowerHalfPlane=>z.val.re) h₂
    rw [he,scalarLift_lowerFirst_sq] at hr
    change (1/(1-(-Complex.I))).re=(-Complex.I).re at hr
    norm_num [Complex.div_re,Complex.normSq_apply] at hr

/-- The two finite markings determine the holomorphic modular lift uniquely. -/
theorem scalarLift_marked_unique (f h : UpperHalfPlane → LowerHalfPlane)
    (hf : Hol baseAtlas.charts lowerAtlas.charts f) (hh : Hol baseAtlas.charts lowerAtlas.charts h)
    (hfc : modularCoordinate ∘ f=nativeCoarseCoordinate) (hhc : modularCoordinate ∘ h=nativeCoarseCoordinate)
    (hf₁ : f nativeFirstPoint=modularFirstPoint) (hf₂ : f nativeSecondPoint=modularSecondPoint)
    (hh₁ : h nativeFirstPoint=modularFirstPoint) (hh₂ : h nativeSecondPoint=modularSecondPoint) : f=h := by
  obtain ⟨g,hg⟩:=scalarLift_deck_difference f h hf hh hfc hhc
  have h₁ : g.val modularFirstPoint=modularFirstPoint := by
    have he:=congrFun hg nativeFirstPoint
    rw [hf₁,hh₁] at he
    exact he.symm
  have h₂ : g.val modularSecondPoint=modularSecondPoint := by
    have he:=congrFun hg nativeSecondPoint
    rw [hf₂,hh₂] at he
    exact he.symm
  rw [scalarLift_two_fixed_points g h₁ h₂] at hg
  exact hg.symm

/-- The first lower generator has exactly its distinguished fixed point. -/
theorem scalarLift_first_fixed (z : LowerHalfPlane) (hz : (z.val-1)/z.val=z.val) : z=modularFirstPoint := by
  let r:=modularFirstPoint.val
  have hr : r+conj r=1 := by
    apply Complex.ext
    · change r.re+(conj r).re=1
      rw [Complex.conj_re]
      norm_num [r,modularFirstPoint]
    · change r.im+(conj r).im=0
      rw [Complex.conj_im]
      ring
  have hrr : r*conj r=1 := by
    rw [Complex.mul_conj]
    norm_num [r,modularFirstPoint,Complex.normSq_apply,← pow_two,div_pow]
  have hquad : z.val^2-z.val+1=0 := by
    have hh:=(div_eq_iff (lower_ne_zero z)).mp hz
    linear_combination -hh
  have hp : (z.val-r)*(z.val-conj r)=0 := by
    calc
      _ = z.val^2-(r+conj r)*z.val+r*conj r := by ring
      _ = z.val^2-z.val+1 := by rw [hr,hrr]; ring
      _ = 0 := hquad
  rcases mul_eq_zero.mp hp with he | he
  · exact Subtype.ext (sub_eq_zero.mp he)
  · have he':=congrArg Complex.im (sub_eq_zero.mp he)
    rw [Complex.conj_im] at he'
    have hz' : z.val.im<0 := z.property
    have hr' : r.im<0 := modularFirstPoint.property
    linarith

/-- The second lower generator has exactly its distinguished fixed point. -/
theorem scalarLift_second_fixed (z : LowerHalfPlane) (hz : -1/z.val=z.val) : z=modularSecondPoint := by
  have hh:=(div_eq_iff (lower_ne_zero z)).mp hz
  have hp : (z.val+Complex.I)*(z.val-Complex.I)=0 := by
    calc
      _ = z.val*z.val-Complex.I^2 := by ring
      _ = 0 := by rw [Complex.I_sq,← hh]; ring
  rcases mul_eq_zero.mp hp with he | he
  · apply Subtype.ext
    exact eq_neg_of_add_eq_zero_left he
  · have he':=congrArg Complex.im (sub_eq_zero.mp he)
    rw [Complex.I_im] at he'
    have hz' : z.val.im<0 := z.property
    linarith

/-- A holomorphic map with negative imaginary part is holomorphic into the lower half-plane. -/
theorem scalarLift_lower_holomorphic (t : UpperHalfPlane → ℂ)
    (ht : Hol baseAtlas.charts complexCharts t) (hn : ∀ z, (t z).im<0) :
    Hol baseAtlas.charts lowerAtlas.charts (fun z=>⟨t z,hn z⟩) := by
  have hSmooth : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ t := by
    intro z
    have ha:= (UpperHalfPlane.mdifferentiable_iff.mp (ht.mdifferentiable one_ne_zero)).analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    exact UpperHalfPlane.contMDiffAt_iff.mpr ha.contDiffAt
  have he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z=> (⟨t z,hn z⟩ : LowerHalfPlane)) :=
    (ContMDiff.subtypeVal_comp_iff lowerHalfPlaneOpen _).mp hSmooth
  exact he.of_le (by simp)

/-- The generator laws force the two finite markings. -/
theorem scalarLift_condition_marking (t : UpperHalfPlane → ℂ) (ht : ScalarLiftCondition t) :
    t nativeFirstPoint=modularFirstPoint.val ∧ t nativeSecondPoint=modularSecondPoint.val := by
  constructor
  · have he:=ht.2.2.2.1 nativeFirstPoint
    rw [nativeVertices_fixed.1] at he
    exact congrArg Subtype.val (scalarLift_first_fixed ⟨t nativeFirstPoint,ht.2.1 _⟩ he.symm)
  · have he:=ht.2.2.2.2 nativeSecondPoint
    rw [nativeVertices_fixed.2] at he
    exact congrArg Subtype.val (scalarLift_second_fixed ⟨t nativeSecondPoint,ht.2.1 _⟩ he.symm)

theorem scalarLift_exists_unique : ∃! t : UpperHalfPlane → ℂ, ScalarLiftCondition t := by
  obtain ⟨f,hf,hc,h₁,h₂⟩:=scalarLift_marked_exists
  refine ⟨fun z=>(f z).val,?_,?_⟩
  · refine ⟨contMDiff_subtype_val.comp hf,fun z=>(f z).property,?_,
      scalarLift_first_equivariance f hf hc h₁ h₂,scalarLift_second_equivariance f hf hc h₁ h₂⟩
    intro z ht
    exact congrFun hc z
  · intro t ht
    let g : UpperHalfPlane → LowerHalfPlane:=fun z=>⟨t z,ht.2.1 z⟩
    have hg : Hol baseAtlas.charts lowerAtlas.charts g := scalarLift_lower_holomorphic t ht.1 ht.2.1
    have hgc : modularCoordinate ∘ g=nativeCoarseCoordinate := funext fun z=>ht.2.2.1 z _
    have hg₁ : g nativeFirstPoint=modularFirstPoint := Subtype.ext (scalarLift_condition_marking t ht).1
    have hg₂ : g nativeSecondPoint=modularSecondPoint := Subtype.ext (scalarLift_condition_marking t ht).2
    have he:=scalarLift_marked_unique g f hg hf hgc hc hg₁ hg₂ h₁ h₂
    exact congrArg (fun a : UpperHalfPlane → LowerHalfPlane=>fun z=>(a z).val) he

/-- The unique scalar lift. -/
def scalarLift : UpperHalfPlane → ℂ := Classical.choose scalarLift_exists_unique

theorem scalarLift_spec : ScalarLiftCondition scalarLift := scalarLift_exists_unique.choose_spec.1

theorem scalarLift_finite_marking : scalarLift nativeFirstPoint=modularFirstPoint.val ∧
    scalarLift nativeSecondPoint= -Complex.I ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift nativeFirstPoint=1 ∧
    curveMultiplicity baseAtlas ⟨complexCharts,by infer_instance⟩ scalarLift nativeSecondPoint=2 := by
  let f : UpperHalfPlane → LowerHalfPlane:=fun z=>⟨scalarLift z,scalarLift_spec.2.1 z⟩
  have hf : Hol baseAtlas.charts lowerAtlas.charts f := scalarLift_lower_holomorphic scalarLift scalarLift_spec.1 scalarLift_spec.2.1
  have hc : modularCoordinate ∘ f=nativeCoarseCoordinate := funext fun z=>scalarLift_spec.2.2.1 z _
  have h₁ : f nativeFirstPoint=modularFirstPoint := Subtype.ext (scalarLift_condition_marking scalarLift scalarLift_spec).1
  have h₂ : f nativeSecondPoint=modularSecondPoint := Subtype.ext (scalarLift_condition_marking scalarLift scalarLift_spec).2
  have ho:=scalarLift_marked_orders f hf hc h₁ h₂
  exact ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂,
    (lowerAtlas_curveMultiplicity baseAtlas f _).symm.trans ho.1,
    (lowerAtlas_curveMultiplicity baseAtlas f _).symm.trans ho.2⟩

/-- The scalar lift has unit negative translation at the primitive cusp. -/
theorem scalarLift_cusp_translation (z : UpperHalfPlane) :
    scalarLift (Center.Native.a₀ • z) = scalarLift z - 1 := by
  have h (w : UpperHalfPlane) : scalarLift ((Center.Native.a₁ * Center.Native.a₂) • w) = scalarLift w + 1 := by
    rw [mul_smul,scalarLift_spec.2.2.2.1,scalarLift_spec.2.2.2.2]
    have hn : scalarLift w ≠ 0 := by
      intro he
      have := scalarLift_spec.2.1 w
      simp [he] at this
    field_simp
    ring
  have he := h (Center.Native.a₀ • z)
  simp only [Center.Native.a₀,smul_inv_smul] at he
  exact eq_sub_iff_add_eq.mpr he.symm

/-- The scalar lift in the primitive upper half-plane cusp coordinate. -/
def scalarCuspMap (s : UpperHalfPlane) : UpperHalfPlane :=
  ⟨-scalarLift (nativeCuspHomeomorph.symm s), by
    simpa using neg_pos.mpr (scalarLift_spec.2.1 (nativeCuspHomeomorph.symm s))⟩

theorem scalarCuspMap_holomorphic : Hol baseAtlas.charts baseAtlas.charts scalarCuspMap := by
  have hf := scalarLift_lower_holomorphic scalarLift scalarLift_spec.1 scalarLift_spec.2.1
  exact lowerToUpper_biholomorphic.1.comp (hf.comp nativeCuspHomeomorph_biholomorphic.2)

theorem scalarCuspMap_translation (s : UpperHalfPlane) :
    (scalarCuspMap (ModularGroup.T • s) : ℂ) = (scalarCuspMap s : ℂ) + 1 := by
  have he : nativeCuspHomeomorph.symm (ModularGroup.T • s) =
      Center.Native.a₀ • nativeCuspHomeomorph.symm s := by
    apply nativeCuspHomeomorph.injective
    apply UpperHalfPlane.ext
    rw [Homeomorph.apply_symm_apply]
    change ((ModularGroup.T • s : UpperHalfPlane) : ℂ) = cuspParameter _
    rw [cuspParameter_shift]
    have hs := congrArg (fun w : UpperHalfPlane => (w : ℂ)) (nativeCuspHomeomorph.apply_symm_apply s)
    change cuspParameter (nativeCuspHomeomorph.symm s) = (s : ℂ) at hs
    rw [hs]
    simpa [add_comm] using congrArg (fun w : UpperHalfPlane => (w:ℂ)) (UpperHalfPlane.modular_T_smul s)
  change -scalarLift (nativeCuspHomeomorph.symm (ModularGroup.T • s)) =
    -scalarLift (nativeCuspHomeomorph.symm s) + 1
  rw [he,scalarLift_cusp_translation]
  ring

/-- The exponential of the cusp map is bounded and periodic. -/
def scalarCuspExponential (s : UpperHalfPlane) : ℂ :=
  Function.Periodic.qParam 1 (scalarCuspMap s : ℂ)

theorem scalarCuspExponential_periodic :
    Function.Periodic (scalarCuspExponential ∘ UpperHalfPlane.ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + 1).im := by simpa using hw
    simp only [comp_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hw',UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    have he : (⟨w + 1,hw'⟩ : UpperHalfPlane) = ModularGroup.T • (⟨w,hw⟩ : UpperHalfPlane) := by
      rw [UpperHalfPlane.modular_T_smul]
      ext
      simp [add_comm]
    rw [he]
    simp only [scalarCuspExponential,Function.Periodic.qParam,Complex.ofReal_one,div_one,
      scalarCuspMap_translation,mul_add,mul_one,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · have hw0 : w.im ≤ 0 := le_of_not_gt hw
    have hw' : (w + 1).im ≤ 0 := by simpa using hw0
    simp [UpperHalfPlane.ofComplex_apply_of_im_nonpos hw',UpperHalfPlane.ofComplex_apply_of_im_nonpos hw0]

theorem scalarCuspExponential_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) scalarCuspExponential := by
  exact ((Function.Periodic.contDiff_qParam (h := 1) 1).contMDiff.comp
    (UpperHalfPlane.contMDiff_coe.comp scalarCuspMap_holomorphic)).mdifferentiable (by simp)

theorem scalarCuspExponential_bounded : UpperHalfPlane.IsBoundedAtImInfty scalarCuspExponential := by
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨1,0,fun z _ => ?_⟩
  exact le_of_lt (Function.Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ) < 1) (scalarCuspMap z).im_pos)

/-- The descended exponential is analytic at the origin and is not the zero germ. -/
theorem scalarCuspExponential_germ :
    ∃ k : ℕ, ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ q in 𝓝 (0:ℂ), UpperHalfPlane.cuspFunction 1 scalarCuspExponential q = q ^ k * u q := by
  let W := UpperHalfPlane.cuspFunction 1 scalarCuspExponential
  have ha : AnalyticAt ℂ W 0 := UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num)
    scalarCuspExponential_periodic scalarCuspExponential_mdifferentiable scalarCuspExponential_bounded
  have hn : analyticOrderAt W 0 ≠ ⊤ := by
    intro ht
    have hz := (analyticOrderAt_eq_top.mp ht)
    have he := (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ) < 1)).eventually hz
    obtain ⟨s,hs⟩ := he.exists
    change UpperHalfPlane.cuspFunction 1 scalarCuspExponential (Function.Periodic.qParam 1 (s:ℂ)) = 0 at hs
    rw [UpperHalfPlane.eq_cuspFunction s (by norm_num) scalarCuspExponential_periodic] at hs
    exact Function.Periodic.qParam_ne_zero (h := 1) (scalarCuspMap s : ℂ) hs
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hn
  obtain ⟨u,hu,hu0,he⟩ := (ha.analyticOrderAt_eq_natCast).mp hk.symm
  exact ⟨k,u,hu,hu0,by simpa using he⟩

/-- The periodic upper half-plane map has a convergent additive cusp expansion. -/
theorem scalarCuspMap_expansion : ∃ ε Y : ℝ, 0 < ε ∧ ∃ h : ℂ → ℂ,
    AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧ ∀ s : UpperHalfPlane, Y < s.im →
      ‖Function.Periodic.qParam 1 (s:ℂ)‖ < ε ∧
      (scalarCuspMap s:ℂ) = (s:ℂ) + h (Function.Periodic.qParam 1 (s:ℂ)) := by
  obtain ⟨k,u,hu,hu0,he⟩ := scalarCuspExponential_germ
  obtain ⟨δ,hδ,L,hL,hLu⟩ := liftGerm_analytic_unit_log hu hu0
  obtain ⟨ε,hε,hεsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem he (Metric.ball_mem_nhds (0:ℂ) hδ))
  have hqevent := (UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0:ℝ) < 1)).eventually
    (Metric.ball_mem_nhds (0:ℂ) hε)
  obtain ⟨A,hA⟩ := UpperHalfPlane.atImInfty_mem _ |>.mp hqevent
  let Y := max A 0
  let S := {w : ℂ // Y < w.im}
  letI : PreconnectedSpace S := Subtype.preconnectedSpace (convex_halfSpace_im_gt Y).isPreconnected
  let j : S → UpperHalfPlane := fun w => ⟨w.val,lt_of_le_of_lt (le_max_right A 0) w.property⟩
  have hj : Continuous j := continuous_subtype_val.upperHalfPlaneMk _
  let q : S → ℂ := fun w => Function.Periodic.qParam 1 w.val
  have hq : Continuous q := (Function.Periodic.continuous_qParam (h := 1)).comp continuous_subtype_val
  have hqε (w : S) : q w ∈ Metric.ball 0 ε := hA (j w) (le_of_lt (lt_of_le_of_lt (le_max_left A 0) w.property))
  have hqδ (w : S) : q w ∈ Metric.ball 0 δ := (hεsub (hqε w)).2
  let D : S → ℂ := fun w => 2*Real.pi*Complex.I*((scalarCuspMap (j w):ℂ)-(k:ℂ)*w.val)-L (q w)
  have hLc : Continuous (fun w : S => L (q w)) := continuous_iff_continuousAt.mpr
    (fun w => (hL (q w) (hqδ w)).continuousAt.comp hq.continuousAt)
  have hDc : Continuous D := by
    have hc := UpperHalfPlane.continuous_coe.comp (scalarCuspMap_holomorphic.continuous.comp hj)
    exact (continuous_const.mul (hc.sub (continuous_const.mul continuous_subtype_val))).sub hLc
  have hDe (w : S) : Complex.exp (D w) = 1 := by
    have hf := (hεsub (hqε w)).1
    change UpperHalfPlane.cuspFunction 1 scalarCuspExponential (Function.Periodic.qParam 1 (j w:ℂ)) = q w ^ k * u (q w) at hf
    rw [UpperHalfPlane.eq_cuspFunction (j w) (by norm_num) scalarCuspExponential_periodic] at hf
    have hex : Complex.exp (2*Real.pi*Complex.I*(scalarCuspMap (j w):ℂ)) =
        Complex.exp ((k:ℂ)*(2*Real.pi*Complex.I*w.val)+L (q w)) := by
      rw [Complex.exp_add,Complex.exp_nat_mul,hLu _ (hqδ w)]
      simpa only [scalarCuspExponential,q,Function.Periodic.qParam,Complex.ofReal_one,div_one] using hf
    have hd : D w = 2*Real.pi*Complex.I*(scalarCuspMap (j w):ℂ) -
        ((k:ℂ)*(2*Real.pi*Complex.I*w.val)+L (q w)) := by dsimp [D]; ring
    rw [hd,Complex.exp_sub,hex,div_self (Complex.exp_ne_zero _)]
  have hDconst (w v : S) : D w = D v := Complex.isCoveringMap_exp.const_of_comp hDc
    (fun a b => Subtype.ext ((hDe a).trans (hDe b).symm)) w v
  let w₀ : S := ⟨(Y+1)*Complex.I,by simp⟩
  let w₁ : S := ⟨w₀.val+1,by simpa using w₀.property⟩
  have hj₁ : j w₁ = ModularGroup.T • j w₀ := by
    rw [UpperHalfPlane.modular_T_smul]
    ext
    simp [j,w₁,add_comm]
  have hq₁ : q w₁ = q w₀ := by
    simp [q,w₁,Function.Periodic.qParam,mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I]
  have hk : (k:ℂ)=1 := by
    have hc := hDconst w₁ w₀
    dsimp only [D] at hc
    rw [hj₁,scalarCuspMap_translation,hq₁] at hc
    have hprod : 2*Real.pi*Complex.I*((k:ℂ)-1)=0 := by
      change 2*Real.pi*Complex.I*((scalarCuspMap (j w₀):ℂ)+1-(k:ℂ)*(w₀.val+1))-L (q w₀) =
        2*Real.pi*Complex.I*((scalarCuspMap (j w₀):ℂ)-(k:ℂ)*w₀.val)-L (q w₀) at hc
      linear_combination -hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left Complex.two_pi_I_ne_zero)
  let h : ℂ → ℂ := fun x => (L x+D w₀)/(2*Real.pi*Complex.I)
  refine ⟨ε,Y,hε,h,?_,?_⟩
  · intro x hx
    exact ((hL x (hεsub hx).2).add analyticAt_const).div_const
  · intro s hs
    let w : S := ⟨(s:ℂ),hs⟩
    refine ⟨by simpa [q,w] using hqε w,?_⟩
    have hc := hDconst w w₀
    change 2*Real.pi*Complex.I*((scalarCuspMap s:ℂ)-(k:ℂ)*(s:ℂ))-L (Function.Periodic.qParam 1 (s:ℂ)) = D w₀ at hc
    rw [hk,one_mul] at hc
    dsimp [h]
    apply (sub_eq_iff_eq_add').mp
    rw [add_comm]
    apply (eq_div_iff Complex.two_pi_I_ne_zero).mpr
    linear_combination hc

theorem scalarLift_cusp : ∃ ε Y : ℝ, 0 < ε ∧
    ∃ h u : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball 0 ε) ∧
      AnalyticOnNhd ℂ u (Metric.ball 0 ε) ∧ u 0 ≠ 0 ∧
      ∀ z, Y < (cuspParameter z).im → ‖cuspExponential z‖ < ε ∧
        scalarLift z = -cuspParameter z+h (cuspExponential z) ∧
        Complex.exp (-2*Real.pi*Complex.I*scalarLift z) = cuspExponential z*u (cuspExponential z) := by
  obtain ⟨ε,Y,hε,h,hh,he⟩ := scalarCuspMap_expansion
  let u : ℂ → ℂ := fun q => Complex.exp (2*Real.pi*Complex.I*h q)
  refine ⟨ε,Y,hε,fun q => -h q,u,fun q hq => (hh q hq).neg,?_,Complex.exp_ne_zero _,?_⟩
  · intro q hq
    exact (analyticAt_const.mul (hh q hq)).cexp
  · intro z hz
    have hez := he (nativeCuspHomeomorph z) hz
    have hqz : Function.Periodic.qParam 1 (nativeCuspHomeomorph z:ℂ) = cuspExponential z := by
      simp only [Function.Periodic.qParam,Complex.ofReal_one,div_one,(nativeCuspHomeomorph_apply z).1,cuspExponential]
    rw [hqz] at hez
    change ‖cuspExponential z‖ < ε ∧ -scalarLift (nativeCuspHomeomorph.symm (nativeCuspHomeomorph z)) =
      cuspParameter z+h (cuspExponential z) at hez
    rw [Homeomorph.symm_apply_apply] at hez
    refine ⟨hez.1,by linear_combination -hez.2,?_⟩
    have hx : -2*Real.pi*Complex.I*scalarLift z =
        2*Real.pi*Complex.I*cuspParameter z + 2*Real.pi*Complex.I*h (cuspExponential z) := by
      linear_combination 2*Real.pi*Complex.I*hez.2
    rw [hx,Complex.exp_add]
    rfl

end Center.Native.Complex
end
