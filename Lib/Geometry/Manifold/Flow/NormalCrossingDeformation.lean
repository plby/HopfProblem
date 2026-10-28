/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Geometry.Manifold.SmoothLocalization
public import Lib.Geometry.Manifold.Flow.Continuation

/-!
# Relative vector fields on normal-crossing deformations

A normal-crossing deformation is a smooth manifold `M` modelled on `ℂⁿ × ℝ` with a smooth
parameter `p : M → ℝ` and a smooth height `h : M → ℂ`, covered by charts in which `p` is the last
coordinate and `h` is a product `∏_{i ∈ S} zᵢ` of complex coordinates.

* A vector field `V` with `dh(V) = 0` is tangent to every branch `{zᵢ = 0}`, `i ∈ S`, of every
  chart: at points where the other coordinates of `S` do not vanish, `h = zᵢ u` with `u ≠ 0`, and
  such points are dense in the branch.
* A field `W` given near a closed annulus `r₀ ≤ |h| ≤ r₁` with `dp(W) = 1` and `dh(W) = 0` extends
  to a global smooth field with the same properties, equal to `W` near the annulus
  (`relative_field`): glue `W` with the coordinate fields `∂ₜ` of the charts by a partition of
  unity; the conditions are affine.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace NormalCrossingDeformation
/-- The model `ℂⁿ × ℝ`. -/
abbrev Model (n : ℕ) := (Fin n → ℂ) × ℝ
/-- A normal-crossing deformation: a parameter and a height which are, in charts, the last
coordinate and a product of complex coordinates. -/
structure Family (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model n) M] where
  parameter : M → ℝ
  height : M → ℂ
  parameter_smooth : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) ∞ parameter
  height_smooth : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) ∞ height
  charts : M → PartialDiffeomorph (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) M (Model n) ∞
  centered : ∀ x, x ∈ (charts x).source
  coordinates : M → Finset (Fin n)
  parameter_chart : ∀ x y, y ∈ (charts x).source → parameter y = (charts x y).2
  height_chart : ∀ x y, y ∈ (charts x).source → height y = ∏ i ∈ coordinates x, (charts x y).1 i
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
variable [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M]
/-- A vector field is tangent to the branches `{zᵢ = 0}` of every chart. -/
def TangentToBranches (D : Family n M) (V : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x) : Prop :=
  ∀ x y, y ∈ (D.charts x).source → ∀ i ∈ D.coordinates x,
    (D.charts x y).1 i=0 →
      mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) (fun z => (D.charts x z).1 i) y (V y)=0

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A function given in a chart by a differentiable expression differentiates through the
chart. -/
private theorem mfderiv_chart_comp (D : Family n M) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (x y : M) (hy : y ∈ (D.charts x).source) (f : M → F) (g : Model n → F)
    (g' : Model n →L[ℝ] F) (hg : HasFDerivAt g g' (D.charts x y))
    (hfg : ∀ z ∈ (D.charts x).source, f z = g (D.charts x z)) :
    mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,F)) f y =
      g'.comp (mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y) := by
  have hc : MDifferentiableAt (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y :=
    (((D.charts x).contMDiffOn y hy).contMDiffAt
      ((D.charts x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h := hg.hasMFDerivAt.comp y hc.hasMFDerivAt
  refine (h.congr_of_eventuallyEq ?_).mfderiv
  filter_upwards [(D.charts x).open_source.mem_nhds hy] with z hz
  exact hfg z hz

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mfderiv_parameter (D : Family n M) (x y : M) (hy : y ∈ (D.charts x).source)
    (v : TangentSpace (𝓘(ℝ,Model n)) y) :
    mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter y v =
      (mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y v).2 := by
  rw [mfderiv_chart_comp D x y hy D.parameter Prod.snd (ContinuousLinearMap.snd ℝ _ _)
    (hasFDerivAt_snd) (D.parameter_chart x)]
  rfl

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mfderiv_coordinate (D : Family n M) (x y : M) (hy : y ∈ (D.charts x).source)
    (i : Fin n) (v : TangentSpace (𝓘(ℝ,Model n)) y) :
    mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) (fun z => (D.charts x z).1 i) y v =
      (mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y v).1 i := by
  let L : Model n →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have h := mfderiv_chart_comp D x y hy (fun z => (D.charts x z).1 i) L L L.hasFDerivAt
    (fun z _ => rfl)
  rw [h]
  rfl

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mfderiv_height (D : Family n M) (x y : M) (hy : y ∈ (D.charts x).source)
    (v : TangentSpace (𝓘(ℝ,Model n)) y) :
    mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height y v =
      ∑ k ∈ D.coordinates x, (∏ l ∈ (D.coordinates x).erase k, (D.charts x y).1 l) •
        (mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y v).1 k := by
  let L : Fin n → Model n →L[ℝ] ℂ := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hP : HasFDerivAt (fun w : Model n => ∏ k ∈ D.coordinates x, w.1 k)
      (∑ k ∈ D.coordinates x, (∏ l ∈ (D.coordinates x).erase k, (D.charts x y).1 l) • L k)
      (D.charts x y) :=
    HasFDerivAt.finsetProd (fun k _ => (L k).hasFDerivAt)
  rw [mfderiv_chart_comp D x y hy D.height _ _ hP (D.height_chart x)]
  have key : ∀ w : Model n,
      (∑ k ∈ D.coordinates x, (∏ l ∈ (D.coordinates x).erase k, (D.charts x y).1 l) • L k) w =
      ∑ k ∈ D.coordinates x, (∏ l ∈ (D.coordinates x).erase k, (D.charts x y).1 l) • w.1 k :=
    fun w => by simp [L]
  exact key _


omit [T2Space M] [SecondCountableTopology M] in
/-- A smooth field annihilating `dh` is tangent to the branches: at points where the other
coordinates of `S` do not vanish, `dh = (∏ zₗ) dzᵢ` on the branch, and such points are dense. -/
private theorem tangentToBranches_of_height (D : Family n M)
    (V : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x)
    (hV : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    (hhV : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (V x) = 0) :
    TangentToBranches D V := by
  intro x y hy i hi hzi
  set c := D.charts x
  set S := D.coordinates x
  set cf := MorseCancellation.coordinateField (V := V) c
  have hcf : ContDiffOn ℝ ∞ cf c.target := MorseCancellation.contDiffOn_coordinateField hV c
  have hcfz : ∀ z ∈ c.source, cf (c z) = mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) c z (V z) :=
    fun z hz => MorseCancellation.coordinateField_chart c hz
  rw [mfderiv_coordinate D x y hy i]
  rw [← hcfz y hy]
  have key : ∀ w ∈ c.target, w.1 i = 0 → (∀ k ∈ S, k ≠ i → w.1 k ≠ 0) → (cf w).1 i = 0 := by
    intro w hw hwi hwk
    have hz : c.symm w ∈ c.source := c.map_target hw
    have hcw : c (c.symm w) = w := c.right_inv hw
    have h0 := hhV (c.symm w)
    rw [mfderiv_height D x (c.symm w) hz, ← hcfz _ hz, hcw] at h0
    rw [Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => absurd hi h)] at h0
    · have hprod : ∏ l ∈ S.erase i, w.1 l ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl =>
          hwk l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)
      exact (smul_eq_zero.mp h0).resolve_left hprod
    · have : ∏ l ∈ S.erase k, w.1 l = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, hi⟩) hwi
      rw [this, zero_smul]
  set w := c y
  have hw : w ∈ c.target := c.map_source hy
  let e : Model n := (fun k => if k ∈ S ∧ k ≠ i ∧ w.1 k = 0 then 1 else 0, 0)
  have hpath : Continuous fun ε : ℝ => w + ε • e :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun ε : ℝ => w + ε • e) (𝓝[≠] 0) (𝓝 w) := by
    have h := hpath.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[≠] (0:ℝ), (cf (w + ε • e)).1 i = 0 := by
    have h1 : ∀ᶠ ε in 𝓝[≠] (0:ℝ), w + ε • e ∈ c.target := htend (c.open_target.mem_nhds hw)
    have h2 : ∀ᶠ ε in 𝓝[≠] (0:ℝ), ε ≠ 0 := self_mem_nhdsWithin
    filter_upwards [h1, h2] with ε hε hε0
    apply key _ hε
    · simp [e, hzi]
    · intro k hk hki
      by_cases hwk : w.1 k = 0
      · simp [e, hk, hki, hwk, hε0]
      · simp [e, hwk]
  have hcont : ContinuousAt (fun w' : Model n => (cf w').1 i) w :=
    ((continuous_apply i).comp continuous_fst).continuousAt.comp
      (hcf.continuousOn.continuousAt (c.open_target.mem_nhds hw))
  change ((cf w).1 i : ℂ) = 0
  exact tendsto_nhds_unique (hcont.tendsto.comp htend)
    (tendsto_const_nhds.congr' (hev.mono fun ε h => h.symm))


omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mfderiv_chart_isInvertible (D : Family n M) (x y : M)
    (hy : y ∈ (D.charts x).source) :
    (mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y).IsInvertible := by
  let e' := (D.charts x).toOpenPartialHomeomorph
  have he : e'.MDifferentiable (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) :=
    ⟨(D.charts x).contMDiffOn.mdifferentiableOn (by simp),
      (D.charts x).symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  exact ⟨he.mfderiv hy, rfl⟩

/-- The coordinate field `∂ₜ` of the chart at `x`. -/
private def timeField (D : Family n M) (x : M) : (y : M) → TangentSpace (𝓘(ℝ,Model n)) y :=
  VectorField.mpullback (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x)
    (fun _ => ((0, 1) : Model n))

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
private theorem mfderiv_timeField (D : Family n M) (x y : M) (hy : y ∈ (D.charts x).source) :
    mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y (timeField D x y) =
      ((0, 1) : Model n) := by
  obtain ⟨E, hE⟩ := mfderiv_chart_isInvertible D x y hy
  change mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y
    ((mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) (D.charts x) y).inverse ((0, 1) : Model n)) = _
  rw [← hE, ContinuousLinearMap.inverse_equiv]
  exact E.apply_symm_apply _

omit [T2Space M] [SecondCountableTopology M] in
private theorem contMDiffOn_timeField (D : Family n M) (x : M) :
    ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun y => (⟨y, timeField D x y⟩ : TangentBundle (𝓘(ℝ,Model n)) M)) (D.charts x).source := by
  intro y hy
  have hc : ContMDiffAt (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ (D.charts x) y :=
    ((D.charts x).contMDiffOn y hy).contMDiffAt ((D.charts x).open_source.mem_nhds hy)
  have hW : ContMDiffWithinAt (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun z : Model n => (⟨z, ((0, 1) : Model n)⟩ : TangentBundle (𝓘(ℝ,Model n)) (Model n)))
      Set.univ (D.charts x y) :=
    contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.mpr contDiffWithinAt_const
  have h := ContMDiffWithinAt.mpullback_vectorField_preimage hW hc
    (mfderiv_chart_isInvertible D x y hy) (by simp)
  rw [Set.preimage_univ, contMDiffWithinAt_univ] at h
  exact h.contMDiffWithinAt

set_option linter.unusedVariables false in
/-- A field equal to a given field near a closed annulus of the height, with the parameter as
time and the height constant, extends to a global smooth field with these properties, tangent to
the branches. -/
theorem relative_field (D : Family n M) (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : r₀ < r₁)
    (Omega : Set ℂ) (hOmega : IsOpen Omega) (hzero : (0:ℂ) ∉ Omega)
    (hA : {q : ℂ | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} ⊆ Omega)
    (W : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x)
    (hW : ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,W x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)) (D.height ⁻¹' Omega))
    (hpW : ∀ x, D.height x ∈ Omega → mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x (W x)=1)
    (hhW : ∀ x, D.height x ∈ Omega → mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (W x)=0) :
  ∃ V : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x,
    ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)) ∧
    (∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x (V x)=1) ∧
    (∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (V x)=0) ∧
    TangentToBranches D V ∧
    ∃ U : Set ℂ, IsOpen U ∧ {q : ℂ | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} ⊆ U ∧ U ⊆ Omega ∧
      ∀ x, D.height x ∈ U → V x=W x := by
  -- an open neighbourhood `U` of the annulus with closure inside `Omega`
  have hAc : IsCompact {q : ℂ | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} := by
    refine (ProperSpace.isCompact_closedBall (0 : ℂ) r₁).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro q hq; simpa using hq.2
  obtain ⟨δ, hδ, hδsub⟩ := hAc.exists_cthickening_subset_open hOmega hA
  set U := Metric.thickening (δ / 2) {q : ℂ | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁}
  have hUo : IsOpen U := Metric.isOpen_thickening
  have hAU : {q : ℂ | r₀ ≤ ‖q‖ ∧ ‖q‖ ≤ r₁} ⊆ U := Metric.self_subset_thickening (half_pos hδ) _
  have hclU : closure U ⊆ Omega :=
    (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_mono (by linarith) _).trans hδsub)
  have hcont := D.height_smooth.continuous
  -- the convex conditions
  let t : (x : M) → Set (TangentSpace (𝓘(ℝ,Model n)) x) := fun x =>
    {v | mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x v = 1 ∧
      mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x v = 0 ∧
      (D.height x ∈ closure U → v = W x)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv u hu a b ha hb hab
    refine ⟨?_, ?_, fun hx => ?_⟩
    · rw [map_add, map_smul, map_smul, hv.1, hu.1]
      change a * 1 + b * 1 = 1
      rw [mul_one, mul_one, hab]
    · rw [map_add, map_smul, map_smul, hv.2.1, hu.2.1, smul_zero, smul_zero, add_zero]
    · rw [hv.2.2 hx, hu.2.2 hx, ← add_smul, hab, one_smul]
  have : SigmaCompactSpace M := by
    have : LocallyCompactSpace M :=
      ChartedSpace.locallyCompactSpace (Model n) M
    infer_instance
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓘(ℝ,Model n))
    (n := ⊤) (F_fiber := Model n) (TangentSpace (𝓘(ℝ,Model n))) t ht (fun x₀ => by
      by_cases hx₀ : D.height x₀ ∈ Omega
      · refine ⟨D.height ⁻¹' Omega, (hOmega.preimage hcont).mem_nhds hx₀, W, hW, ?_⟩
        intro y hy
        exact ⟨hpW y hy, hhW y hy, fun _ => rfl⟩
      · refine ⟨(D.charts x₀).source ∩ (D.height ⁻¹' closure U)ᶜ,
          ((D.charts x₀).open_source.inter (isClosed_closure.preimage hcont).isOpen_compl).mem_nhds
            ⟨D.centered x₀, fun h => hx₀ (hclU h)⟩, timeField D x₀,
          (contMDiffOn_timeField D x₀).mono Set.inter_subset_left, ?_⟩
        rintro y ⟨hy, hyU⟩
        refine ⟨?_, ?_, fun h => absurd h hyU⟩
        · rw [mfderiv_parameter D x₀ y hy, mfderiv_timeField D x₀ y hy]
          rfl
        · have h1 := mfderiv_timeField D x₀ y hy
          rw [mfderiv_height D x₀ y hy, h1]
          simp
          rfl)
  have hsm : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)) := s.contMDiff
  have hh : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (s x) = 0 := fun x => (hs x).2.1
  refine ⟨fun x => s x, hsm, fun x => (hs x).1, hh, tangentToBranches_of_height D _ hsm hh,
    U, hUo, hAU, subset_closure.trans hclU, fun x hx => (hs x).2.2 (subset_closure hx)⟩


/-- The fibre `{p = a}`. -/
abbrev Fibre (D : Family n M) (a : ℝ) := {x : M // D.parameter x=a}

open Classical in
/-- The chart of the fibre at `x`: the complex coordinates of the chart of `M` at `x`. -/
def fibreChart (D : Family n M) (a : ℝ) (x : Fibre D a) :
    OpenPartialHomeomorph (Fibre D a) (Fin n → ℂ) :=
  let e := (D.charts x.1).toOpenPartialHomeomorph
  have hpe : ∀ y ∈ e.source, D.parameter y = (e y).2 := D.parameter_chart x.1
  have hfib : ∀ y : Fibre D a, y.1 ∈ e.source → ((e y.1).1, a) = e y.1 := fun y hy =>
    Prod.ext rfl ((hpe y.1 hy).symm.trans y.2).symm
  have hsymm : ∀ w : Fin n → ℂ, (w, a) ∈ e.target → D.parameter (e.symm (w, a)) = a :=
    fun w hw => (hpe _ (e.map_target hw)).trans (congrArg Prod.snd (e.right_inv hw))
  { toFun := fun y => (e y.1).1
    invFun := fun w => if hw : (w, a) ∈ e.target then ⟨e.symm (w, a), hsymm w hw⟩ else x
    source := {y | y.1 ∈ e.source}
    target := {w | (w, a) ∈ e.target}
    map_source' := fun y hy => by
      change ((e y.1).1, a) ∈ e.target
      rw [hfib y hy]
      exact e.map_source hy
    map_target' := fun w hw => by
      change (dite ((w, a) ∈ e.target) _ _ : Fibre D a).1 ∈ e.source
      rw [dif_pos (show (w, a) ∈ e.target from hw)]
      exact e.map_target hw
    left_inv' := fun y hy => by
      have hy' : ((e y.1).1, a) ∈ e.target := by
        rw [hfib y hy]; exact e.map_source hy
      change dite (((e y.1).1, a) ∈ e.target) _ _ = y
      rw [dif_pos hy']
      apply Subtype.ext
      change e.symm ((e y.1).1, a) = y.1
      rw [hfib y hy, e.left_inv hy]
    right_inv' := fun w hw => by
      rw [dif_pos (show (w, a) ∈ e.target from hw)]
      rw [e.right_inv hw]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
    continuousOn_toFun := continuous_fst.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
    continuousOn_invFun := by
      rw [Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
      refine (e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hw => hw).congr fun w hw => ?_
      change (dite ((w, a) ∈ e.target) _ _ : Fibre D a).1 = _
      rw [dif_pos (show (w, a) ∈ e.target from hw)]
      rfl }
set_option linter.unusedSectionVars false in
theorem fibreChart_source (D : Family n M) (a : ℝ) (x : Fibre D a) :
  (fibreChart D a x).source = {y | y.1 ∈ (D.charts x.1).source} := rfl
set_option linter.unusedSectionVars false in
theorem fibreChart_target (D : Family n M) (a : ℝ) (x : Fibre D a) :
  (fibreChart D a x).target = {w | (w,a) ∈ (D.charts x.1).target} := rfl
set_option linter.unusedSectionVars false in
theorem fibreChart_apply (D : Family n M) (a : ℝ) (x y : Fibre D a) :
  fibreChart D a x y = (D.charts x.1 y.1).1 := rfl
set_option linter.unusedSectionVars false in
theorem fibreChart_symm (D : Family n M) (a : ℝ) (x : Fibre D a) (w : Fin n → ℂ)
    (hw : w ∈ (fibreChart D a x).target) :
  ((fibreChart D a x).symm w).1 = (D.charts x.1).symm (w,a) := by
  classical
  exact congrArg Subtype.val
    (dif_pos (show (w, a) ∈ (D.charts x.1).toOpenPartialHomeomorph.target from hw))
/-- The charted structure of the fibre. -/
@[instance_reducible]
def fibreChartedSpace (D : Family n M) (a : ℝ) : ChartedSpace (Fin n → ℂ) (Fibre D a) where
  atlas := Set.range (fibreChart D a)
  chartAt := fibreChart D a
  mem_chart_source x := D.centered x.1
  chart_mem_atlas x := Set.mem_range_self x
attribute [instance] fibreChartedSpace
set_option linter.unusedSectionVars false in
theorem chartAt_fibre (D : Family n M) (a : ℝ) (x : Fibre D a) :
  chartAt (Fin n → ℂ) x = fibreChart D a x := rfl
theorem fibre_manifold (D : Family n M) (a : ℝ) :
  IsManifold (𝓘(ℝ,Fin n → ℂ)) ∞ (Fibre D a) := by
  apply isManifold_of_contDiffOn (𝓘(ℝ,Fin n → ℂ)) ∞ (Fibre D a)
  rintro e e' ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ]
  have hsm : ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞
      (fun w : Model n => D.charts x'.1 ((D.charts x.1).symm w))
      ((D.charts x.1).target ∩ (D.charts x.1).symm ⁻¹' (D.charts x'.1).source) :=
    (D.charts x'.1).contMDiffOn.comp ((D.charts x.1).symm.contMDiffOn.mono Set.inter_subset_left)
      fun w hw => hw.2
  have hcd := contMDiffOn_iff_contDiffOn.mp hsm
  have h2 : ContDiffOn ℝ ∞ (fun w : Fin n → ℂ => (D.charts x'.1 ((D.charts x.1).symm (w, a))).1)
      {w | (w, a) ∈ (D.charts x.1).target ∧ (D.charts x.1).symm (w, a) ∈ (D.charts x'.1).source} :=
    contDiff_fst.comp_contDiffOn (hcd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun w hw => hw)
  refine h2.congr_mono ?_ ?_
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    change (fibreChart D a x') ((fibreChart D a x).symm w) = _
    rw [fibreChart_apply, fibreChart_symm D a x w hw1]
  · intro w hw
    obtain ⟨hw1, hw2⟩ := hw
    refine ⟨hw1, ?_⟩
    have := hw2
    change ((fibreChart D a x).symm w).1 ∈ (D.charts x'.1).source at this
    rwa [fibreChart_symm D a x w hw1] at this


omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A curve agreeing near `t` with an integral curve is an integral curve at `t`. -/
private theorem isMIntegralCurveAt_congr {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
    {γ γ' : ℝ → M} {t : ℝ} (h : IsMIntegralCurveAt γ' X t) (he : γ =ᶠ[𝓝 t] γ') :
    IsMIntegralCurveAt γ X t := by
  have key : ∀ (s : ℝ) (z w : M), z = w →
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X w)) →
      HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X z)) := by
    rintro s z w rfl hd
    exact hd
  have h' : ∀ᶠ s in 𝓝 t, HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Model n) γ' s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ' s))) := h
  filter_upwards [h', he.eventually_nhds] with s hs hes
  have hes' : γ =ᶠ[𝓝 s] γ' := hes
  exact key s _ _ hes'.eq_of_nhds (hs.congr_of_eventuallyEq hes')

omit [T2Space M] [SecondCountableTopology M] in
/-- Two integral curves on open intervals which meet at a common time glue to an integral
curve. -/
private theorem isMIntegralCurveOn_concat {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
    (hX : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    {γ₁ γ₂ : ℝ → M} {a b c d s : ℝ} (h₁ : IsMIntegralCurveOn γ₁ X (Ioo a b))
    (h₂ : IsMIntegralCurveOn γ₂ X (Ioo c d)) (hs₁ : s ∈ Ioo a b) (hs₂ : s ∈ Ioo c d)
    (he : γ₁ s = γ₂ s) :
    IsMIntegralCurveOn (fun t => if t ≤ s then γ₁ t else γ₂ t) X (Ioo a d) := by
  apply IsMIntegralCurveAt.isMIntegralCurveOn
  intro t ht
  rcases lt_trichotomy t s with hts | rfl | hts
  · refine isMIntegralCurveAt_congr
      (h₁.isMIntegralCurveAt (Ioo_mem_nhds ht.1 (hts.trans hs₁.2))) ?_
    filter_upwards [Iio_mem_nhds hts] with u hu
    exact if_pos (le_of_lt hu)
  · have h12 : γ₁ =ᶠ[𝓝 t] γ₂ := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      ((hX.of_le (by simp)).contMDiffAt) (h₁.isMIntegralCurveAt (Ioo_mem_nhds hs₁.1 hs₁.2))
      (h₂.isMIntegralCurveAt (Ioo_mem_nhds hs₂.1 hs₂.2)) he
    refine isMIntegralCurveAt_congr (h₁.isMIntegralCurveAt (Ioo_mem_nhds hs₁.1 hs₁.2)) ?_
    filter_upwards [h12] with u hu
    split_ifs
    · rfl
    · exact hu.symm
  · refine isMIntegralCurveAt_congr
      (h₂.isMIntegralCurveAt (Ioo_mem_nhds (hs₂.1.trans hts) ht.2)) ?_
    filter_upwards [Ioi_mem_nhds hts] with u hu
    exact if_neg (not_le.mpr hu)

omit [SecondCountableTopology M] in
/-- Integral curves around `[0, T]` with the same initial point agree on `[0, T]`. -/
private theorem curve_unique {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
    (hX : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    {γ₁ γ₂ : ℝ → M} {η₁ η₂ T : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hT : 0 ≤ T)
    (h₁ : IsMIntegralCurveOn γ₁ X (Ioo (-η₁) (T + η₁)))
    (h₂ : IsMIntegralCurveOn γ₂ X (Ioo (-η₂) (T + η₂))) (he : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  have hη : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have hl := min_le_left η₁ η₂
  have hr := min_le_right η₁ η₂
  have hsub₁ : Ioo (-min η₁ η₂) (T + min η₁ η₂) ⊆ Ioo (-η₁) (T + η₁) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have hsub₂ : Ioo (-min η₁ η₂) (T + min η₁ η₂) ⊆ Ioo (-η₂) (T + η₂) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    ⟨by linarith, by linarith⟩ (hX.of_le (by simp)) (h₁.mono hsub₁) (h₂.mono hsub₂) he
  exact fun t ht => heq ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A function whose derivative along `X` is the constant `c` grows linearly with slope `c` along
integral curves of `X`. -/
private theorem sub_smul_along {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : M → F') (hf : MDifferentiable (𝓘(ℝ,Model n)) (𝓘(ℝ,F')) f) (c : F')
    {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
    (hfX : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,F')) f x (X x) = c)
    {γ : ℝ → M} {a b : ℝ} (hγ : IsMIntegralCurveOn γ X (Ioo a b)) {t s : ℝ}
    (ht : t ∈ Ioo a b) (hs : s ∈ Ioo a b) : f (γ t) - t • c = f (γ s) - s • c := by
  have hd : ∀ u ∈ Ioo a b, HasDerivAt (fun u => f (γ u) - u • c) 0 u := by
    intro u hu
    have hγu := (hγ u hu).hasMFDerivAt (isOpen_Ioo.mem_nhds hu)
    have hc := ((hf (γ u)).hasMFDerivAt).comp u hγu
    have hc' : HasDerivAt (fun u => f (γ u)) c u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hc
      have key : ∀ (L : Model n →L[ℝ] F') (v : Model n), L v = c →
          L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = ContinuousLinearMap.toSpanSingleton ℝ c := by
        intro L v hv
        ext
        simp [hv]
      exact h2.congr_fderiv (key _ _ (hfX _))
    have h3 := hc'.sub ((hasDerivAt_id u).smul_const c)
    convert h3 using 1
    · rfl
    · simp
  refine isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) ?_ ht hs
  intro u hu
  rw [(hd u hu).hasFDerivAt.fderiv]
  ext
  simp

omit [SecondCountableTopology M] in
/-- Transport along a smooth field for a fixed time `T`, when the trajectories from `A` stay in a
compact set `K` up to time `T`: near each point of `A` the endpoint is a smooth map. -/
private theorem transport_core (X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x)
    (hX : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    (K : Set M) (hK : IsCompact K) (A : Set M) (T : ℝ) (hT : 0 ≤ T)
    (htrap : ∀ y ∈ A, ∀ (γ : ℝ → M) (η b : ℝ), 0 < η → γ 0 = y →
      IsMIntegralCurveOn γ X (Ioo (-η) b) → ∀ s ∈ Icc 0 T, s < b → γ s ∈ K)
    (x : M) (hx : x ∈ A) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ X (Ioo (-η) (T + η)) ∧ γ T = Ψ y := by
  choose U hU hpU ε hε F hFs hF _huniq _hinv using
    fun p : M => FlowConstruction.exists_smooth_local_flow X hX p
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (fun x _ => Set.mem_iUnion.mpr ⟨x, hpU x⟩)
  have hN0 : (⋂ p ∈ s, Set.Ioo (-(ε p)) (ε p)) ∈ 𝓝 (0 : ℝ) :=
    (Filter.biInter_finset_mem s).mpr fun p _ => Ioo_mem_nhds (neg_lt_zero.mpr (hε p)) (hε p)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hN0
  have hsmall : ∀ p ∈ s, ∀ t : ℝ, 0 ≤ t → t < δ → t < ε p := by
    intro p hp t ht0 ht
    have hb : t ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
      exact ht
    exact (Set.mem_iInter₂.mp (hδsub hb) p hp).2
  set m : ℕ := ⌈T / δ⌉₊ + 1 with hm
  have hm0 : (0:ℝ) < m := by positivity
  set τ : ℝ := T / m with hτ
  have hτ0 : 0 ≤ τ := div_nonneg hT hm0.le
  have hτδ : τ < δ := by
    rw [hτ, div_lt_iff₀ hm0]
    have h1 : T / δ < m := by
      rw [hm]
      push_cast
      linarith [Nat.le_ceil (T / δ)]
    rwa [div_lt_iff₀ hδ, mul_comm] at h1
  have claim : ∀ k : ℕ, k ≤ m → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ X (Ioo (-η) ((k:ℝ) * τ + η)) ∧ γ ((k:ℝ) * τ) = Ψ y := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨univ, isOpen_univ, mem_univ x, id, contMDiffOn_id, fun y _ => ?_⟩
      refine ⟨fun t => F y (y, t), ε y, hε y, (hF y y (hpU y)).1, ?_, ?_⟩
      · simpa using (hF y y (hpU y)).2
      · simpa using (hF y y (hpU y)).1
    | succ k ih =>
      intro hk
      obtain ⟨N, hN, hxN, Ψ, hΨ, hcurve⟩ := ih (Nat.le_of_succ_le hk)
      have hk0 : (0:ℝ) ≤ (k:ℝ) * τ := mul_nonneg (Nat.cast_nonneg k) hτ0
      have hkT : (k:ℝ) * τ ∈ Icc 0 T := by
        refine ⟨hk0, ?_⟩
        have h1 : (k:ℝ) * τ ≤ m * τ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le hk) hτ0
        rwa [hτ, mul_div_cancel₀ _ hm0.ne'] at h1
      obtain ⟨γx, ηx, hηx, hγx0, hγx, hγxk⟩ := hcurve x hxN
      have hΨK : Ψ x ∈ K := hγxk ▸ htrap x hx γx ηx _ hηx hγx0 hγx _ hkT (by linarith)
      obtain ⟨q, hq, hΨq⟩ := Set.mem_iUnion₂.mp (hs hΨK)
      have hτq : τ < ε q := hsmall q hq τ hτ0 hτδ
      have hεq := hε q
      have hsucc : ((k + 1 : ℕ) : ℝ) * τ = (k:ℝ) * τ + τ := by push_cast; ring
      refine ⟨N ∩ Ψ ⁻¹' U q, hΨ.continuousOn.isOpen_inter_preimage hN (hU q), ⟨hxN, hΨq⟩,
        fun y => F q (Ψ y, τ), ?_, ?_⟩
      · refine (hFs q).comp ((hΨ.mono inter_subset_left).prodMk contMDiffOn_const) ?_
        intro y hy
        exact ⟨hy.2, by linarith, hτq⟩
      · intro y hy
        obtain ⟨γ, η, hη, hγ0, hγ, hγk⟩ := hcurve y hy.1
        have hβ : IsMIntegralCurveOn (fun t => F q (Ψ y, t + -((k:ℝ) * τ))) X
            (Ioo ((k:ℝ) * τ - ε q) ((k:ℝ) * τ + ε q)) := by
          refine ((hF q (Ψ y) hy.2).2.comp_add (-((k:ℝ) * τ))).mono ?_
          intro t ht
          simp only [mem_ofPred_eq, mem_Ioo] at ht ⊢
          constructor <;> linarith [ht.1, ht.2]
        have hjoin := isMIntegralCurveOn_concat hX hγ hβ
          (⟨by linarith, by linarith⟩ : (k:ℝ) * τ ∈ Ioo (-η) ((k:ℝ) * τ + η))
          (⟨by linarith, by linarith⟩ : (k:ℝ) * τ ∈ Ioo ((k:ℝ) * τ - ε q) ((k:ℝ) * τ + ε q))
          (by simp only [add_neg_cancel]; rw [(hF q (Ψ y) hy.2).1, hγk])
        have hl := min_le_left η (ε q - τ)
        have hr := min_le_right η (ε q - τ)
        refine ⟨_, min η (ε q - τ), lt_min hη (by linarith), ?_, hjoin.mono ?_, ?_⟩
        · simp only [if_pos hk0, hγ0]
        · rw [hsucc]
          exact Ioo_subset_Ioo (by linarith) (by linarith)
        · simp only
          rw [hsucc]
          split_ifs with h
          · have hτz : τ = 0 := le_antisymm (by linarith) hτ0
            rw [show (k:ℝ) * τ + τ = (k:ℝ) * τ by rw [hτz, add_zero], hγk, hτz,
              (hF q (Ψ y) hy.2).1]
          · congr 2
            ring
  obtain ⟨N, hN, hxN, Ψ, hΨ, hc⟩ := claim m le_rfl
  have hmT : (m:ℝ) * τ = T := by rw [hτ]; exact mul_div_cancel₀ T hm0.ne'
  simp only [hmT] at hc
  exact ⟨N, hN, hxN, Ψ, hΨ, hc⟩


/-- The inclusion of a fibre is smooth. -/
private theorem contMDiff_fibre_val (D : Family n M) (a : ℝ) :
    ContMDiff (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Model n)) ∞ (Subtype.val : Fibre D a → M) := by
  have := fibre_manifold D a
  intro x
  have hsrc : (fibreChart D a x).source ∈ 𝓝 x :=
    (fibreChart D a x).open_source.mem_nhds (D.centered x.1)
  have hc : ContMDiffOn (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Fin n → ℂ)) ∞ (fibreChart D a x)
      (fibreChart D a x).source := contMDiffOn_chart (x := x)
  have hpair : ContMDiff (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Model n)) ∞
      (fun w : Fin n → ℂ => ((w, a) : Model n)) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)
  have hon : ContMDiffOn (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Model n)) ∞
      (fun y : Fibre D a => (D.charts x.1).symm ((fibreChart D a x y), a))
      (fibreChart D a x).source :=
    (D.charts x.1).symm.contMDiffOn.comp (hpair.comp_contMDiffOn hc)
      fun y hy => (fibreChart D a x).map_source hy
  refine (hon.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with y hy
  have hy' : y.1 ∈ (D.charts x.1).source := hy
  have e : (((D.charts x.1) y.1).1, a) = D.charts x.1 y.1 :=
    Prod.ext rfl ((D.parameter_chart x.1 y.1 hy').symm.trans y.2).symm
  change y.1 = (D.charts x.1).symm ((D.charts x.1 y.1).1, a)
  rw [e]
  exact ((D.charts x.1).left_inv hy').symm

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- A map into a fibre is smooth when it is smooth as a map into `M`. -/
private theorem contMDiffAt_to_fibre (D : Family n M) (a b : ℝ) {f : Fibre D b → Fibre D a}
    {z : Fibre D b} (h : ContMDiffAt (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Model n)) ∞ (fun y => (f y).1) z) :
    ContMDiffAt (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Fin n → ℂ)) ∞ f z := by
  rw [contMDiffAt_iff_target]
  refine ⟨Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h.continuousAt, ?_⟩
  have hsrc : (D.charts (f z).1).source ∈ 𝓝 ((f z).1) :=
    (D.charts (f z).1).open_source.mem_nhds (D.centered _)
  have hfst : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Fin n → ℂ)) ∞ (Prod.fst : Model n → Fin n → ℂ) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have h2 : ContMDiffAt (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Fin n → ℂ)) ∞
      (fun y => (D.charts (f z).1 (f y).1).1) z :=
    hfst.contMDiffAt.comp z (((D.charts (f z).1).contMDiffOn.contMDiffAt hsrc).comp z h)
  exact h2

omit [T2Space M] [SecondCountableTopology M] in
/-- Along an integral curve of a field tangent to the branches, the vanishing of a branch
coordinate propagates as long as the curve stays in the chart: in coordinates the branch
coordinate solves a Lipschitz equation which also has the zero solution. -/
private theorem branch_along (D : Family n M) {V : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
    (hV : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    (htan : TangentToBranches D V)
    {g : ℝ → M} {l r : ℝ} (hg : IsMIntegralCurveOn g V (Ioo l r)) (y : M) (i : Fin n)
    (hi : i ∈ D.coordinates y) {a b : ℝ} (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r)
    (hmaps : MapsTo g (uIcc a b) (D.charts y).source) (h0 : (D.charts y (g a)).1 i = 0) :
    (D.charts y (g b)).1 i = 0 := by
  set c := D.charts y
  set cf := MorseCancellation.coordinateField (V := V) c
  have hcf : ContDiffOn ℝ ∞ cf c.target := MorseCancellation.contDiffOn_coordinateField hV c
  have hcfz : ∀ z ∈ c.source, cf (c z) = mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) c z (V z) :=
    fun z hz => MorseCancellation.coordinateField_chart c hz
  have htc : ∀ u ∈ c.target, u.1 i = 0 → (cf u).1 i = 0 := by
    intro u hu hu0
    have hq : c.symm u ∈ c.source := c.map_target hu
    have hcq : c (c.symm u) = u := c.right_inv hu
    have h1 := htan y (c.symm u) hq i hi (by rw [hcq]; exact hu0)
    rw [mfderiv_coordinate D y (c.symm u) hq i, ← hcfz _ hq, hcq] at h1
    exact h1
  have hderiv : ∀ t ∈ Ioo l r, g t ∈ c.source →
      HasDerivAt (fun s => c (g s)) (cf (c (g t))) t := by
    intro t ht hgt
    have hγ := (hg t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
    have hc := ((c.mdifferentiableAt (by simp) hgt).hasMFDerivAt).comp t hγ
    have h2 := hasMFDerivAt_iff_hasFDerivAt.mp hc
    rw [hasDerivAt_iff_hasFDerivAt, hcfz _ hgt]
    have key : ∀ (L : Model n →L[ℝ] Model n) (v : Model n),
        L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) = ContinuousLinearMap.toSpanSingleton ℝ (L v) := by
      intro L v
      apply ContinuousLinearMap.ext_ring
      simp
    exact h2.congr_fderiv (key _ _)
  let P : Model n →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).comp
      (ContinuousLinearMap.fst ℝ _ _)
  have hP : ∀ u : Model n, P u = u.1 i := fun u => rfl
  set z : ℝ → ℂ := fun s => (c (g s)).1 i with hz
  have hzd : ∀ t ∈ Ioo l r, g t ∈ c.source → HasDerivAt z ((cf (c (g t))).1 i) t :=
    fun t ht hgt => P.hasFDerivAt.comp_hasDerivAt t (hderiv t ht hgt)
  have hS : uIcc a b ⊆ Ioo l r := Set.ordConnected_Ioo.uIcc_subset ha hb
  have hproj : ∀ u u' : Model n, dist (u.1 i) (u'.1 i) ≤ dist u u' := fun u u' =>
    (dist_le_pi_dist u.1 u'.1 i).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
  let upd : Model n → ℂ → Model n := fun w ζ => (Function.update w.1 i ζ, w.2)
  have hupd_dist : ∀ (w : Model n) (ζ ζ' : ℂ), dist (upd w ζ) (upd w ζ') ≤ dist ζ ζ' := by
    intro w ζ ζ'
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff dist_nonneg).mpr fun j => ?_)
      (by simp only [upd, dist_self]; exact dist_nonneg)
    by_cases hj : j = i
    · subst hj
      simp [upd]
    · simp [upd, Function.update_of_ne hj]
  have hupd_self : ∀ w : Model n, upd w (w.1 i) = w := fun w =>
    Prod.ext (Function.update_eq_self i w.1) rfl
  have hlocal : ∀ t0 ∈ uIcc a b, z t0 = 0 → t0 ∈ interior {t | z t = 0} := by
    intro t0 ht0 hz0
    have hgt0 := hmaps ht0
    have hw0 : c (g t0) ∈ c.target := c.map_source hgt0
    obtain ⟨K, U', hU', hLip⟩ :=
      ((hcf.contDiffAt (c.open_target.mem_nhds hw0)).of_le (by simp)).exists_lipschitzOnWith
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU' (c.open_target.mem_nhds hw0))
    have hgc : ContinuousAt g t0 :=
      (hg.isMIntegralCurveAt (isOpen_Ioo.mem_nhds (hS ht0))).continuousAt
    have hwc : ContinuousAt (fun s => c (g s)) t0 := (hderiv t0 (hS ht0) hgt0).continuousAt
    have e1 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo l r := isOpen_Ioo.mem_nhds (hS ht0)
    have e2 : ∀ᶠ t in 𝓝 t0, g t ∈ c.source := hgc.preimage_mem_nhds (c.open_source.mem_nhds hgt0)
    have e3 : ∀ᶠ t in 𝓝 t0, c (g t) ∈ Metric.ball (c (g t0)) (ρ / 2) :=
      hwc (Metric.ball_mem_nhds _ (half_pos hρ))
    have hev : ∀ᶠ t in 𝓝 t0, t ∈ Ioo l r ∧ g t ∈ c.source ∧
        c (g t) ∈ Metric.ball (c (g t0)) (ρ / 2) := e1.and (e2.and e3)
    obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.mp hev
    have hIoo : ∀ t ∈ Ioo (t0 - δ) (t0 + δ), t ∈ Ioo l r ∧ g t ∈ c.source ∧
        c (g t) ∈ Metric.ball (c (g t0)) (ρ / 2) := by
      intro t ht
      apply hδev
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hupd_mem : ∀ t ∈ Ioo (t0 - δ) (t0 + δ), ∀ ζ ∈ Metric.ball (0 : ℂ) (ρ / 2),
        upd (c (g t)) ζ ∈ Metric.ball (c (g t0)) ρ := by
      intro t ht ζ hζ
      have hd := (hIoo t ht).2.2
      rw [Metric.mem_ball] at hd hζ ⊢
      rw [Prod.dist_eq]
      refine max_lt ((dist_pi_lt_iff hρ).mpr fun j => ?_) ?_
      · by_cases hj : j = i
        · subst hj
          have h00 : (c (g t0)).1 j = 0 := hz0
          simp only [upd, Function.update_self, h00]
          linarith
        · simp only [upd, Function.update_of_ne hj]
          have := (dist_le_pi_dist (c (g t)).1 (c (g t0)).1 j).trans
            (by rw [Prod.dist_eq]; exact le_max_left _ _ :
              dist (c (g t)).1 (c (g t0)).1 ≤ dist (c (g t)) (c (g t0)))
          linarith
      · have : dist (c (g t)).2 (c (g t0)).2 ≤ dist (c (g t)) (c (g t0)) := by
          rw [Prod.dist_eq]; exact le_max_right _ _
        simp only [upd]
        linarith
    let v : ℝ → ℂ → ℂ := fun t ζ => (cf (upd (c (g t)) ζ)).1 i
    have hv : ∀ t ∈ Ioo (t0 - δ) (t0 + δ), LipschitzOnWith K (v t) (Metric.ball 0 (ρ / 2)) := by
      intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun ζ hζ ζ' hζ' => ?_
      refine (hproj _ _).trans ((hLip.dist_le_mul _ (hball (hupd_mem t ht ζ hζ)).1 _
        (hball (hupd_mem t ht ζ' hζ')).1).trans ?_)
      exact mul_le_mul_of_nonneg_left (hupd_dist _ _ _) K.2
    have hzero := ODE_solution_unique_of_mem_Ioo (v := v) (s := fun _ => Metric.ball 0 (ρ / 2))
      (f := z) (g := fun _ => 0) hv ⟨by linarith, by linarith⟩
      (fun t ht => by
        obtain ⟨htl, hgt, hd⟩ := hIoo t ht
        refine ⟨?_, ?_⟩
        · have h1 := hzd t htl hgt
          have h2 : v t (z t) = (cf (c (g t))).1 i := by
            change (cf (upd (c (g t)) ((c (g t)).1 i))).1 i = _
            rw [hupd_self]
          rw [h2]
          exact h1
        · rw [Metric.mem_ball] at hd ⊢
          have h3 : dist (z t) 0 = dist (z t) (z t0) := by rw [hz0]
          rw [h3]
          exact (hproj _ _).trans_lt hd)
      (fun t ht => by
        refine ⟨?_, Metric.mem_ball_self (half_pos hρ)⟩
        have h4 : v t 0 = 0 := by
          apply htc _ (hball (hupd_mem t ht 0 (Metric.mem_ball_self (half_pos hρ)))).2
          simp [upd]
        rw [h4]
        exact hasDerivAt_const t (0 : ℂ))
      hz0
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (Ioo_mem_nhds (by linarith : t0 - δ < t0) (by linarith : t0 < t0 + δ))
      fun t ht => hzero ht)
  have hzc : ∀ t ∈ uIcc a b, ContinuousAt z t := fun t ht =>
    (hzd t (hS ht) (hmaps ht)).continuousAt
  have hsub : uIcc a b ⊆ interior {t | z t = 0} :=
    isPreconnected_uIcc.subset_of_closure_inter_subset isOpen_interior
      ⟨a, left_mem_uIcc, hlocal a left_mem_uIcc h0⟩ (by
        rintro t ⟨htc', htS⟩
        apply hlocal t htS
        by_contra hzt
        obtain ⟨s, hs1, hs2⟩ :=
          mem_closure_iff_nhds.mp (closure_mono interior_subset htc') _
            ((hzc t htS).eventually_ne hzt)
        exact hs1 hs2)
  have hzb : b ∈ {t | z t = 0} := interior_subset (hsub right_mem_uIcc)
  exact hzb

omit [IsManifold (𝓘(ℝ,Model n)) ∞ M] [T2Space M] [SecondCountableTopology M] in
/-- Reversing time turns an integral curve of `X` into one of `-X`. -/
private theorem reverse_curve {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x} {γ : ℝ → M}
    {η : ℝ} (hγ : IsMIntegralCurveOn γ X (Ioo (-η) (1 + η))) :
    IsMIntegralCurveOn (fun t => γ (1 - t)) ((-1 : ℝ) • X) (Ioo (-η) (1 + η)) := by
  have h1 := (hγ.comp_mul (-1)).comp_add (-1)
  have hf : ((γ ∘ (· * (-1 : ℝ))) ∘ (· + (-1 : ℝ))) = fun t => γ (1 - t) := by
    funext t
    simp only [Function.comp]
    congr 1
    ring
  rw [hf] at h1
  refine h1.mono ?_
  intro t ht
  simp only [mem_ofPred_eq, mem_Ioo] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

set_option linter.unusedVariables false in
theorem endpoint_transport (D : Family n M) (J : Set ℝ) (hJ : IsOpen J)
    (hI : Set.Icc (0:ℝ) 1 ⊆ J) (hpJ : Set.range D.parameter ⊆ J)
    (rho : ℝ) (hrho : 0 < rho) (hh : ∀ x, ‖D.height x‖ < rho)
    (hproper : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 rho →
      IsCompact {x : M | D.parameter x ∈ Set.Icc 0 1 ∧ D.height x ∈ K})
    (V : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x)
    (hV : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,V x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
    (hpV : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x (V x)=1)
    (hhV : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (V x)=0)
    (htan : TangentToBranches D V)
    (W : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x) (A : Set ℂ)
    (hVW : ∀ x, D.height x ∈ A → V x=W x) :
  ∃ F : Fibre D 0 ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℂ), 𝓘(ℝ,Fin n → ℂ)⟯ Fibre D 1,
    (∀ x, D.height (F x).1=D.height x.1) ∧
    ∀ x : Fibre D 0, ∃ (g : ℝ → M) (η : ℝ), 0 < η ∧
      g 0=x.1 ∧ g 1=(F x).1 ∧ IsMIntegralCurveOn g V (Set.Ioo (-η) (1 + η)) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, D.parameter (g t)=t ∧ D.height (g t)=D.height x.1) ∧
      (D.height x.1 ∈ A → IsMIntegralCurveOn g W (Set.Icc 0 1)) ∧
      ∀ y (i : Fin n), i ∈ D.coordinates y → ∀ a ∈ Set.Icc (0:ℝ) 1,
        ∀ b ∈ Set.Icc (0:ℝ) 1, Set.MapsTo g (Set.uIcc a b) (D.charts y).source →
          ((D.charts y (g a)).1 i=0 ↔ (D.charts y (g b)).1 i=0) := by
  have hp : MDifferentiable (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter :=
    D.parameter_smooth.mdifferentiable (by simp)
  have hhd : MDifferentiable (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height :=
    D.height_smooth.mdifferentiable (by simp)
  set B : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x := (-1 : ℝ) • V with hBdef
  have hB : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
      (fun x => (⟨x,B x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)) := hV.const_smul_section
  have hpB : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x (B x) = -1 := by
    intro x
    change mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x ((-1 : ℝ) • V x) = -1
    rw [map_smul, hpV]
    exact mul_one (-1 : ℝ)
  have hhB : ∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (B x) = 0 := by
    intro x
    change mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x ((-1 : ℝ) • V x) = 0
    rw [map_smul, hhV, smul_zero]
  have hBB : (-1 : ℝ) • B = V := by
    rw [hBdef, smul_smul]
    norm_num
  -- the parameter and the height along integral curves
  have hpar : ∀ {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x} (σ : ℝ),
      (∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℝ)) D.parameter x (X x) = σ) →
      ∀ {γ : ℝ → M} {l r : ℝ}, IsMIntegralCurveOn γ X (Ioo l r) → (0 : ℝ) ∈ Ioo l r →
        ∀ t ∈ Ioo l r, D.parameter (γ t) = D.parameter (γ 0) + t * σ := by
    intro X σ hσ γ l r hγ h0 t ht
    have := sub_smul_along D.parameter hp σ hσ hγ ht h0
    simp only [smul_eq_mul, zero_mul, sub_zero] at this
    linarith
  have hhgt : ∀ {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x},
      (∀ x, mfderiv (𝓘(ℝ,Model n)) (𝓘(ℝ,ℂ)) D.height x (X x) = 0) →
      ∀ {γ : ℝ → M} {l r : ℝ}, IsMIntegralCurveOn γ X (Ioo l r) → (0 : ℝ) ∈ Ioo l r →
        ∀ t ∈ Ioo l r, D.height (γ t) = D.height (γ 0) := by
    intro X hX γ l r hγ h0 t ht
    have := sub_smul_along D.height hhd 0 hX hγ ht h0
    simpa using this
  have hK : ∀ x : M, IsCompact {y : M | D.parameter y ∈ Icc 0 1 ∧ D.height y ∈ ({D.height x} : Set ℂ)} :=
    fun x => hproper _ isCompact_singleton (by
      rw [Set.singleton_subset_iff, Metric.mem_ball, dist_zero_right]
      exact hh x)
  have hfwd : ∀ x : M, D.parameter x = 0 → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ V (Ioo (-η) (1 + η)) ∧ γ 1 = Ψ y := by
    intro x hx
    refine transport_core V hV _ (hK x) {y | D.parameter y = 0 ∧ D.height y = D.height x} 1
      zero_le_one ?_ x ⟨hx, rfl⟩
    rintro y ⟨hy0, hyh⟩ γ η b hη hγ0 hγ s hs hsb
    have h0 : (0 : ℝ) ∈ Ioo (-η) b := ⟨by linarith, by linarith [hs.1]⟩
    have hsI : s ∈ Ioo (-η) b := ⟨by linarith [hs.1], hsb⟩
    refine ⟨?_, ?_⟩
    · rw [hpar 1 hpV hγ h0 s hsI, hγ0, hy0, zero_add, mul_one]
      exact hs
    · rw [Set.mem_singleton_iff, hhgt hhV hγ h0 s hsI, hγ0, hyh]
  have hbwd : ∀ x : M, D.parameter x = 1 → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
      ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ Ψ N ∧
      ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
        IsMIntegralCurveOn γ B (Ioo (-η) (1 + η)) ∧ γ 1 = Ψ y := by
    intro x hx
    refine transport_core B hB _ (hK x) {y | D.parameter y = 1 ∧ D.height y = D.height x} 1
      zero_le_one ?_ x ⟨hx, rfl⟩
    rintro y ⟨hy0, hyh⟩ γ η b hη hγ0 hγ s hs hsb
    have h0 : (0 : ℝ) ∈ Ioo (-η) b := ⟨by linarith, by linarith [hs.1]⟩
    have hsI : s ∈ Ioo (-η) b := ⟨by linarith [hs.1], hsb⟩
    refine ⟨?_, ?_⟩
    · rw [hpar (-1) hpB hγ h0 s hsI, hγ0, hy0]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [Set.mem_singleton_iff, hhgt hhB hγ h0 s hsI, hγ0, hyh]
  have hc0 : ∀ y : Fibre D 0, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y.1 ∧
      IsMIntegralCurveOn γ V (Ioo (-η) (1 + η)) := by
    intro y
    obtain ⟨N, -, hyN, Ψ, -, hc⟩ := hfwd y.1 y.2
    obtain ⟨γ, η, hη, hγ0, hγ, -⟩ := hc y.1 hyN
    exact ⟨γ, η, hη, hγ0, hγ⟩
  have hc1 : ∀ y : Fibre D 1, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y.1 ∧
      IsMIntegralCurveOn γ B (Ioo (-η) (1 + η)) := by
    intro y
    obtain ⟨N, -, hyN, Ψ, -, hc⟩ := hbwd y.1 y.2
    obtain ⟨γ, η, hη, hγ0, hγ, -⟩ := hc y.1 hyN
    exact ⟨γ, η, hη, hγ0, hγ⟩
  choose γ η hη hγ0 hγ using hc0
  choose β ζ hζ hβ0 hβ using hc1
  have hIcc : ∀ (e : ℝ), 0 < e → Icc (0 : ℝ) 1 ⊆ Ioo (-e) (1 + e) := fun e he t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγpar : ∀ y : Fibre D 0, ∀ t ∈ Icc (0 : ℝ) 1,
      D.parameter (γ y t) = t ∧ D.height (γ y t) = D.height y.1 := by
    intro y t ht
    have h0 : (0 : ℝ) ∈ Ioo (-η y) (1 + η y) := hIcc _ (hη y) ⟨le_rfl, zero_le_one⟩
    refine ⟨?_, ?_⟩
    · rw [hpar 1 hpV (hγ y) h0 t (hIcc _ (hη y) ht), hγ0, y.2, zero_add, mul_one]
    · rw [hhgt hhV (hγ y) h0 t (hIcc _ (hη y) ht), hγ0]
  have hβpar : ∀ y : Fibre D 1, D.parameter (β y 1) = 0 := by
    intro y
    have h0 : (0 : ℝ) ∈ Ioo (-ζ y) (1 + ζ y) := hIcc _ (hζ y) ⟨le_rfl, zero_le_one⟩
    rw [hpar (-1) hpB (hβ y) h0 1 (hIcc _ (hζ y) ⟨zero_le_one, le_rfl⟩), hβ0, y.2]
    norm_num
  let fwd : Fibre D 0 → Fibre D 1 := fun y => ⟨γ y 1, (hγpar y 1 ⟨zero_le_one, le_rfl⟩).1⟩
  let bwd : Fibre D 1 → Fibre D 0 := fun y => ⟨β y 1, hβpar y⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hleft : ∀ y, bwd (fwd y) = y := by
    intro y
    apply Subtype.ext
    have hu := curve_unique hB (hζ (fwd y)) (hη y) zero_le_one (hβ (fwd y)) (reverse_curve (hγ y))
      (by rw [hβ0]; norm_num; rfl) hI1
    change β (fwd y) 1 = y.1
    rw [hu]
    norm_num [hγ0]
  have hright : ∀ y, fwd (bwd y) = y := by
    intro y
    apply Subtype.ext
    have hrev := reverse_curve (hβ y)
    rw [hBB] at hrev
    have hu := curve_unique hV (hη (bwd y)) (hζ y) zero_le_one (hγ (bwd y)) hrev
      (by rw [hγ0]; norm_num; rfl) hI1
    change γ (bwd y) 1 = y.1
    rw [hu]
    norm_num [hβ0]
  have hsmooth : ∀ {X : (x : M) → TangentSpace (𝓘(ℝ,Model n)) x}
      (hX : ContMDiff (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)).tangent ∞
        (fun x => (⟨x,X x⟩ : TangentBundle (𝓘(ℝ,Model n)) M)))
      {a b : ℝ} (f : Fibre D b → Fibre D a) (ρ : Fibre D b → ℝ → M) (κ : Fibre D b → ℝ),
      (∀ y, 0 < κ y) → (∀ y, ρ y 0 = y.1) →
      (∀ y, IsMIntegralCurveOn (ρ y) X (Ioo (-κ y) (1 + κ y))) → (∀ y, (f y).1 = ρ y 1) →
      (∀ x : M, D.parameter x = b → ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ Ψ : M → M,
        ContMDiffOn (𝓘(ℝ,Model n)) (𝓘(ℝ,Model n)) ∞ Ψ N ∧
        ∀ y ∈ N, ∃ (γ : ℝ → M) (η : ℝ), 0 < η ∧ γ 0 = y ∧
          IsMIntegralCurveOn γ X (Ioo (-η) (1 + η)) ∧ γ 1 = Ψ y) →
      ContMDiff (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Fin n → ℂ)) ∞ f := by
    intro X hX a b f ρ κ hκ hρ0 hρ hf hloc y0
    obtain ⟨N, hN, hy0N, Ψ, hΨ, hc⟩ := hloc y0.1 y0.2
    apply contMDiffAt_to_fibre D a b
    have hPsi : ContMDiffAt (𝓘(ℝ,Fin n → ℂ)) (𝓘(ℝ,Model n)) ∞
        (fun y : Fibre D b => Ψ y.1) y0 :=
      (hΨ.contMDiffAt (hN.mem_nhds hy0N)).comp y0 (contMDiff_fibre_val D b y0)
    refine hPsi.congr_of_eventuallyEq ?_
    have hmem : (Subtype.val ⁻¹' N : Set (Fibre D b)) ∈ 𝓝 y0 :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hN.mem_nhds hy0N)
    filter_upwards [hmem] with y hy
    obtain ⟨γ', η', hη', hγ'0, hγ', hγ'1⟩ := hc y.1 hy
    rw [hf, ← hγ'1]
    exact curve_unique hX (hκ y) hη' zero_le_one (hρ y) hγ' (by rw [hρ0, hγ'0]) hI1
  let F : Fibre D 0 ≃ₘ^∞⟮𝓘(ℝ,Fin n → ℂ), 𝓘(ℝ,Fin n → ℂ)⟯ Fibre D 1 :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hsmooth hV fwd γ η hη hγ0 hγ (fun _ => rfl) hfwd
      contMDiff_invFun := hsmooth hB bwd β ζ hζ hβ0 hβ (fun _ => rfl) hbwd }
  refine ⟨F, fun x => (hγpar x 1 hI1).2, fun x => ⟨γ x, η x, hη x, hγ0 x, rfl,
    hγ x, hγpar x, fun hA => ?_, ?_⟩⟩
  · intro t ht
    have hAt : D.height (γ x t) ∈ A := by rw [(hγpar x t ht).2]; exact hA
    rw [← hVW _ hAt]
    exact (hγ x).mono (hIcc _ (hη x)) t ht
  · intro y i hi a ha b hb hmaps
    have ha' := hIcc _ (hη x) ha
    have hb' := hIcc _ (hη x) hb
    exact ⟨branch_along D hV htan (hγ x) y i hi ha' hb' hmaps,
      branch_along D hV htan (hγ x) y i hi hb' ha' (Set.uIcc_comm a b ▸ hmaps)⟩

end NormalCrossingDeformation
