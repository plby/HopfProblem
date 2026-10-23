# Checked completed-pullback proof prefix

C3-N08 remains unfinished. C3-N07 is complete at `dee35a33`. No mathematical
or interface return is established for N08.

This archive contains 48 checked declarations, including the 33 frozen outputs
through the two records, the lift-germ space, its generated topology and
evaluation. All 33 types match the frozen re-freeze consumer. The additional
lemmas prove the evaluation equation over the base, open represented-germ
sets, continuous local sections, their homeomorphisms to open base subsets,
and continuity of projection and evaluation. Projection is a local
homeomorphism. The four later frozen theorem outputs are not implemented yet.

Source and axiom probe: exit 0; 48 axiom sets, zero outside
`[propext, Classical.choice, Quot.sound]`. This is not a completed boundary.
No registered hypothesis was added. Source SHA-256: `6ba0baa04f7724d7aa3bbb18801e3ad71219ffb6942e7946d396be5881b66e55`.

Restore this code block to `Lib/Geometry/Complex/Surface/BranchedCover.lean`.
The next analytic step is uniform local splitting: write the chart expression
of the base map as a power times an analytic unit, choose one logarithm of that
unit on a small disc, and construct all roots for the sheet exponents dividing
the multiplicity. The common logarithm avoids taking an infimum over infinitely
many sheet radii. The power equation gives each individual radius bound.
The regular case also needs the holomorphic inverse of an unramified local
homeomorphism. Then construct the covering, its atlas, regular fibres, and the
unique based lift. The frozen later `include hf hD hDd divides` context must be
restored exactly for those theorem outputs.

```lean
/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX uY uZ uI
section
variable {X : Type uX} [TopologicalSpace X] {Y : Type uY} [TopologicalSpace Y]
variable {Z : Type uZ} [TopologicalSpace Z]
variable (a : Atlas ℂ X) (b : Atlas ℂ Y) (c : Atlas ℂ Z)
structure BranchDisc (p : Y → Z) (z : Z) where
  target : CenteredCurveChart c z
  Index : Type uI
  sheet : Index → OpenPartialHomeomorph Y ℂ
  exponent : Index → ℕ
  positive : ∀ i, 0 < exponent i
  radius : Index → ℝ
  radius_positive : ∀ i, 0 < radius i
  radius_power : ∀ i, radius i ^ exponent i = target.radius
  sheet_target : ∀ i, (sheet i).target = Metric.ball 0 (radius i)
  disjoint : Pairwise (fun i j => Disjoint (sheet i).source (sheet j).source)
  covered : p ⁻¹' target.chart.source = ⋃ i, (sheet i).source
  mapsTo : ∀ i, MapsTo p (sheet i).source target.chart.source
  holomorphic : ∀ i, HolOn b.charts complexCharts (sheet i) (sheet i).source
  inverse_holomorphic : ∀ i, HolOn complexCharts b.charts (sheet i).symm (sheet i).target
  power : ∀ i y, y ∈ (sheet i).source → target.chart (p y) = (sheet i y) ^ exponent i
structure CurveBranchedCover where
  map : Y → Z
  holomorphic : Hol b.charts c.charts map
  surjective : Function.Surjective map
  branchValues : Set Z
  closed : IsClosed branchValues
  discrete : DiscreteTopology branchValues
  covering : IsCoveringMap (fun y : {y : Y // map y ∉ branchValues} =>
    (⟨map y,y.property⟩ : {z : Z // z ∉ branchValues}))
  branchDisc : ∀ z ∈ branchValues, BranchDisc.{uY,uZ,uI} b c map z
variable (p : CurveBranchedCover.{uY,uZ,uI} b c) (f : X → Z)
def LiftGerm (x : X) :=
  {g : Filter.Germ (𝓝 x) Y // ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ φ : X → Y, g = Filter.Germ.ofFun φ ∧ HolOn a.charts b.charts φ U ∧
      EqOn (p.map ∘ φ) f U}
def CompletedPullback := (x : X) × LiftGerm a b c p f x
def completedPullbackProjection (z : CompletedPullback a b c p f) : X := z.1
def completedPullbackEvaluation : CompletedPullback a b c p f → Y :=
  fun z => z.2.val.value
instance completedPullbackTopology : TopologicalSpace (CompletedPullback a b c p f) :=
  TopologicalSpace.generateFrom {U | ∃ V : Set X, IsOpen V ∧ ∃ φ : X → Y,
    HolOn a.charts b.charts φ V ∧ EqOn (p.map ∘ φ) f V ∧
    U = {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}}
theorem completedPullbackEvaluation_germ (x : X) (g : LiftGerm a b c p f x)
    (φ : X → Y) (hg : g.val = Filter.Germ.ofFun φ) :
    completedPullbackEvaluation a b c p f ⟨x,g⟩ = φ x := by
  change g.val.value = φ x
  rw [hg]
  rfl

/-- Evaluation of a holomorphic lift germ lies over its base value. -/
theorem completedPullbackEvaluation_over (z : CompletedPullback a b c p f) :
    p.map (completedPullbackEvaluation a b c p f z) = f (completedPullbackProjection a b c p f z) := by
  obtain ⟨V,hV,hx,φ,hg,_,hpf⟩ := z.2.property
  change p.map z.2.val.value = f z.1
  rw [hg]
  exact hpf hx

/-- The open set of germs represented by a fixed local holomorphic lift. -/
def completedPullbackBasic (V : Set X) (φ : X → Y) : Set (CompletedPullback a b c p f) :=
  {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}

/-- A holomorphic lift defines an open set of represented germs. -/
theorem completedPullbackBasic_isOpen (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    IsOpen (completedPullbackBasic a b c p f V φ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V,hV,φ,hφ,hpf,rfl⟩

/-- The projection of a space of local lift germs is continuous. -/
theorem completedPullbackProjection_continuous : Continuous (completedPullbackProjection a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have ho := completedPullbackBasic_isOpen a b c p f (V ∩ U) (hV.inter hU) φ
    (hφ.mono Set.inter_subset_left) (hpf.mono Set.inter_subset_left)
  have hm : z ∈ completedPullbackBasic a b c p f (V ∩ U) φ := ⟨⟨hx,hz⟩,hg⟩
  exact mem_of_superset (ho.mem_nhds hm) fun w hw => hw.1.2

/-- The germ of a local holomorphic lift defines a section over its open domain. -/
def completedPullbackSection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    CompletedPullback a b c p f :=
  ⟨x.val,⟨Filter.Germ.ofFun φ,V,hV,x.property,φ,rfl,hφ,hpf⟩⟩

/-- A section of represented germs projects to its parameter. -/
theorem completedPullbackSection_projection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackProjection a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = x.val := rfl

/-- A section of represented germs evaluates to its representing lift. -/
theorem completedPullbackSection_evaluation (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackEvaluation a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = φ x.val := rfl

/-- The points where two functions have equal germs form an open set. -/
theorem liftGerm_equal_isOpen (φ ψ : X → Y) :
    IsOpen {x : X | (Filter.Germ.ofFun φ : Filter.Germ (𝓝 x) Y) = Filter.Germ.ofFun ψ} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have he : φ =ᶠ[𝓝 x] ψ := Filter.Germ.coe_eq.mp hx
  exact he.eventually_nhds.mono fun y hy => Filter.Germ.coe_eq.mpr hy

/-- Sections of represented germs are continuous for the germ topology. -/
theorem completedPullbackSection_continuous (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    Continuous (completedPullbackSection a b c p f V hV φ hφ hpf) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨W,hW,ψ,hψ,hpψ,rfl⟩
  exact (hW.inter (liftGerm_equal_isOpen φ ψ)).preimage continuous_subtype_val

/-- The projection identifies a basic germ set with its open base domain. -/
def completedPullbackBasicHomeomorph (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    completedPullbackBasic a b c p f V φ ≃ₜ V where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun x := ⟨completedPullbackSection a b c p f V hV φ hφ hpf x,x.property,rfl⟩
  left_inv z := by
    rcases z with ⟨⟨x,g⟩,hx,hg⟩
    apply Subtype.ext
    dsimp only [completedPullbackSection]
    congr 1
    exact Subtype.ext hg.symm
  right_inv _ := rfl
  continuous_toFun := ((completedPullbackProjection_continuous a b c p f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (completedPullbackSection_continuous a b c p f V hV φ hφ hpf).subtype_mk _


/-- Every represented germ is the value of its representing local section. -/
theorem completedPullbackSection_eq (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V)
    (z : CompletedPullback a b c p f) (hz : z ∈ completedPullbackBasic a b c p f V φ) :
    completedPullbackSection a b c p f V hV φ hφ hpf ⟨z.1,hz.1⟩ = z := by
  rcases z with ⟨x,g⟩
  dsimp only [completedPullbackSection]
  congr 1
  exact Subtype.ext hz.2.symm

/-- Projection is injective on each basic represented-germ set. -/
theorem completedPullbackProjection_injOn_basic (V : Set X) (φ : X → Y) :
    Set.InjOn (completedPullbackProjection a b c p f) (completedPullbackBasic a b c p f V φ) := by
  rintro ⟨x,g⟩ hx ⟨y,h⟩ hy he
  change x = y at he
  subst y
  congr 1
  exact Subtype.ext (hx.2.trans hy.2.symm)

/-- Projection sends open germ sets to open subsets of the base. -/
theorem completedPullbackProjection_isOpenMap : IsOpenMap (completedPullbackProjection a b c p f) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let s := completedPullbackSection a b c p f V hV φ hφ hpf
  let W : Set X := Subtype.val '' (s ⁻¹' U)
  have hW : IsOpen W := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    ((completedPullbackSection_continuous a b c p f V hV φ hφ hpf).isOpen_preimage U hU)
  have hs : s ⟨z.1,hx⟩ = z := completedPullbackSection_eq a b c p f V hV φ hφ hpf z ⟨hx,hg⟩
  have hm : completedPullbackProjection a b c p f z ∈ W :=
    ⟨⟨z.1,hx⟩,by change s ⟨z.1,hx⟩ ∈ U; rw [hs]; exact hz,rfl⟩
  apply mem_of_superset (hW.mem_nhds hm)
  rintro w ⟨v,hv,rfl⟩
  exact ⟨s v,hv,rfl⟩

/-- The projection of the lift-germ space is a local homeomorphism. -/
theorem completedPullbackProjection_isLocalHomeomorph :
    IsLocalHomeomorph (completedPullbackProjection a b c p f) := by
  intro z
  letI : Nonempty (CompletedPullback a b c p f) := ⟨z⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let S := completedPullbackBasic a b c p f V φ
  have hS := completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf
  have hinj := completedPullbackProjection_injOn_basic a b c p f V φ
  let e := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv (completedPullbackProjection a b c p f) S)
    (completedPullbackProjection_continuous a b c p f).continuousOn
    (completedPullbackProjection_isOpenMap a b c p f) hS
  exact ⟨e,⟨hx,hg⟩,rfl⟩

/-- Evaluation of local holomorphic lift germs is continuous. -/
theorem completedPullbackEvaluation_continuous : Continuous (completedPullbackEvaluation a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have hB := completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf
  have hzB : z ∈ completedPullbackBasic a b c p f V φ := ⟨hx,hg⟩
  have hproj : Tendsto (completedPullbackProjection a b c p f) (𝓝 z) (𝓝[V] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(completedPullbackProjection_continuous a b c p f).continuousAt.tendsto,?_⟩
    filter_upwards [hB.mem_nhds hzB] with w hw
    exact hw.1
  have hlim := (hφ.continuousOn z.1 hx).tendsto.comp hproj
  have heval : completedPullbackEvaluation a b c p f z = φ z.1 :=
    completedPullbackEvaluation_germ a b c p f z.1 z.2 φ hg
  change Tendsto (completedPullbackEvaluation a b c p f) (𝓝 z)
    (𝓝 (completedPullbackEvaluation a b c p f z))
  rw [heval]
  apply hlim.congr'
  filter_upwards [hB.mem_nhds hzB] with w hw
  exact (completedPullbackEvaluation_germ a b c p f w.1 w.2 φ hw.2).symm

end
end ComplexGeometry
end
```
