/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Atlas
import Lib.Geometry.Complex.Real

/-!
# Complex atlases as data, and two facts of complex calculus

A complex structure on a topological space is packaged as the data `ComplexGeometry.Atlas E X`
of a `ChartedSpace E X` together with `IsManifold 𝓘(ℂ, E) 1 X`. Holomorphy of a map between two
such structures (`Hol`, on a set `HolOn`), real smoothness (`Smooth`), biholomorphy of a
homeomorphism (`Bihol`) and holomorphic submersivity (`Submersive`) are Mathlib's predicates read
with the two charted-space structures installed.

Two facts of complex calculus are recorded: a real-differentiable map is complex-differentiable
exactly when its real derivative is complex linear (`complex_differentiable_iff`), and in finite
dimension a complex `C^1` map is real smooth (`holomorphic_real_smooth`), since it is complex
`C^∞`. Two common helpers follow: the representation of a holomorphic map in the preferred charts
is holomorphic (`contDiffAt_chartRep_of_contMDiffAt_hol`), and a holomorphic function of one
variable with nonzero derivative restricts to a chart with holomorphic inverse
(`holomorphic_inverse_chart`, the inverse function theorem).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- A complex structure on `X`: a charted space modelled on `E` whose transitions are
holomorphic. -/
structure Atlas (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X : Type u) [TopologicalSpace X] where
  charts : ChartedSpace E X
  manifold : letI := charts; IsManifold 𝓘(ℂ, E) 1 X

/-- A map is holomorphic for two charted-space structures. -/
def Hol {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f

/-- A map is holomorphic on a set for two charted-space structures. -/
def HolOn {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) (U : Set X) : Prop :=
  letI := a
  letI := b
  ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f U

/-- A map is real smooth for two charted-space structures. -/
def Smooth {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f

/-- A homeomorphism is biholomorphic: it and its inverse are holomorphic. -/
def Bihol {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X ≃ₜ Y) : Prop :=
  Hol a b f ∧ Hol b a f.symm

/-- The composite of two holomorphic maps is holomorphic. -/
theorem hol_comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z)
    {f : X → Y} {g : Y → Z} (hf : Hol cX cY f) (hg : Hol cY cZ g) : Hol cX cZ (g ∘ f) := by
  unfold Hol at *
  exact hg.comp hf

/-- The inverse of a biholomorphism is biholomorphic. -/
theorem Bihol.symm {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) {f : X ≃ₜ Y} (hf : Bihol cX cY f) :
    Bihol cY cX f.symm :=
  ⟨hf.2, by simpa only [Homeomorph.symm_symm] using hf.1⟩

/-- The composite of two biholomorphisms is biholomorphic. -/
theorem Bihol.trans {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z)
    {f : X ≃ₜ Y} {g : Y ≃ₜ Z} (hf : Bihol cX cY f) (hg : Bihol cY cZ g) :
    Bihol cX cZ (f.trans g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  unfold Hol at *
  exact ⟨hg1.comp hf1, hf2.comp hg2⟩

/-- A map is a holomorphic submersion for two charted-space structures. -/
def Submersive {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (a : ChartedSpace E X) (b : ChartedSpace F Y) (f : X → Y) : Prop :=
  letI := a
  letI := b
  IsSubmersion 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f

/-- A real-differentiable map is complex-differentiable at a point exactly when its real
derivative there is complex linear. -/
theorem complex_differentiable_iff {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔
      ∃ A : E →L[ℂ] F, A.restrictScalars ℝ = fderiv ℝ f x :=
  differentiableAt_iff_restrictScalars ℝ hf

/-- A complex `C^1` map between finite-dimensional spaces is real smooth. -/
theorem holomorphic_real_smooth {E : Type uE} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} (hf : ContDiff ℂ 1 f) : ContDiff ℝ ∞ f := by
  have hinf : ContDiff ℂ ∞ f :=
    contDiffOn_univ.1 (ComplexManifold.contDiffOn_infty_of_one isOpen_univ hf.contDiffOn)
  exact hinf.restrict_scalars ℝ

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- The representation of a holomorphic map in the preferred charts is holomorphic. -/
theorem contDiffAt_chartRep_of_contMDiffAt_hol {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x) :
    ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

section

/-- The holomorphic inverse function theorem in one variable: a holomorphic map with nonzero
derivative restricts to a chart around the point with holomorphic inverse. -/
theorem holomorphic_inverse_chart {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ContDiffOn ℂ 1 f D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) (hd : deriv f z₀ ≠ 0) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, (⇑ψ = f) ∧ z₀ ∈ ψ.source ∧ ψ.source ⊆ D ∧
      ContDiffOn ℂ 1 ψ.symm ψ.target := by
  have hstrict : HasStrictDerivAt f (deriv f z₀) z₀ :=
    (hf.contDiffAt (hD.mem_nhds hz₀)).hasStrictDerivAt one_ne_zero
  let D' : Set ℂ := D ∩ deriv f ⁻¹' {0}ᶜ
  have hD' : IsOpen D' :=
    (hf.continuousOn_deriv_of_isOpen hD le_rfl).isOpen_inter_preimage hD
      isClosed_singleton.isOpen_compl
  let ψ₁ := (hstrict.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f
  let ψ := ψ₁.restrOpen D' hD'
  refine ⟨ψ, rfl, ⟨(hstrict.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source,
    hz₀, hd⟩, fun z hz => hz.2.1, ?_⟩
  have hdiff : DifferentiableOn ℂ ψ.symm ψ.target := fun w hw => by
    have hx := ψ.map_target hw
    have hne : deriv f (ψ.symm w) ≠ 0 := hx.2.2
    have hder : HasDerivAt ψ (deriv f (ψ.symm w)) (ψ.symm w) :=
      ((hf.contDiffAt (hD.mem_nhds hx.2.1)).differentiableAt one_ne_zero).hasDerivAt
    exact (ψ.hasDerivAt_symm hw hne hder).differentiableAt.differentiableWithinAt
  exact hdiff.contDiffOn ψ.open_target

end

end ComplexGeometry

end
