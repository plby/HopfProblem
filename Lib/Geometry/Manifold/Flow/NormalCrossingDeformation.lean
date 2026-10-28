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

end NormalCrossingDeformation
