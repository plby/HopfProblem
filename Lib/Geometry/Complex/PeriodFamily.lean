/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodChart

/-!
# The integrable split structure and its uniqueness

The period charts `(b, x) ↦ (ζ b, L_b x)` of a holomorphic period family cover `B × V` and have
holomorphic transitions, so they define a complex structure on `B × V` (`vectorAtlas`); every
period chart over a holomorphic base chart is holomorphic for it (`vectorAtlas_chart`). The
structure is compatible with the real product structure (`vectorAtlas_real_compatible`), the
projection to `B` is a holomorphic submersion (`vector_projection`), the constant sections
`b ↦ (b, x)` and the fibre inclusions `x ↦ (b, x)` are holomorphic, the fibre `V` carrying the
complex structure `fibreAtlas P b` of the real isomorphism `V ≅ W ⧸ P_b`
(`vector_sections_fibres`). In a period chart the real derivative intertwines the split
structure `(i, J_b)` with multiplication by `i` (`split_derivative`), and `b ↦ J_b` is real
smooth (`fibreJ_smooth`).

Uniqueness (`vectorAtlas_unique`): a complex structure compatible with the real product structure
for which the fibre inclusions and the constant sections are holomorphic is the period
structure: in a chart of such a structure and a period chart, the real derivative of the
transition is complex linear, because both charts send the split structure to multiplication
by `i`.

Translations `(b, y) ↦ (b, y + x)` by constant vectors are holomorphic (`constant_translation`):
in a period chart they are `(z, w) ↦ (z, w + L_{ζ⁻¹ z} x)`, and the coordinate of a constant
vector is holomorphic (`constant_section_coordinates`).

The fibre complex structure depends only on the plane (`fibreAtlas_id_hol`), hence the complex
structure of the vector family depends only on the planes (`period_choice_independent`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- The representation of a real smooth map in the preferred charts is real smooth. -/
theorem contDiffAt_chartRep_of_contMDiffAt_real {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x) :
    ContDiffAt ℝ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) := by
  have h := (contMDiffAt_iff.1 hf).2
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

section

/-- A holomorphic map is real smooth at a point. -/
theorem hol_real_at {X : Type uE} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Y : Type uV} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {M : Type u} [TopologicalSpace M] [ChartedSpace X M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace Y N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x) :
    ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x := by
  have h1 : ContDiffAt ℂ 1 (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x) :=
    contDiffAt_chartRep_of_contMDiffAt_hol hf
  obtain ⟨u, hu, hu'⟩ := h1.contDiffOn le_rfl (by simp)
  obtain ⟨v, hvu, hv, hxv⟩ := mem_nhds_iff.1 hu
  have h2 : ContDiffOn ℂ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) v :=
    ComplexManifold.contDiffOn_infty_of_one hv (hu'.mono hvu)
  exact ComplexManifold.real_contMDiffAt_of_chartRep hf.continuousAt
    ((h2.restrict_scalars ℝ).contDiffAt (hv.mem_nhds hxv))

/-- A holomorphic map is real smooth. -/
theorem hol_real {X : Type uE} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {Y : Type uV} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]
    (cM : ChartedSpace X M) (cN : ChartedSpace Y N) {f : M → N} (hf : Hol cM cN f) :
    Smooth cM cN f := by
  let _m := cM
  let _n := cN
  exact fun x => hol_real_at (hf x)

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A real-differentiable map whose real derivative at a point commutes with multiplication by
`i` is complex-differentiable there. -/
theorem differentiableAt_complex_of_I {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x)
    (hI : ∀ w, fderiv ℝ f x (Complex.I • w) = Complex.I • fderiv ℝ f x w) :
    DifferentiableAt ℂ f x := by
  refine (complex_differentiable_iff hf).2
    ⟨⟨⟨⟨fderiv ℝ f x, (fderiv ℝ f x).map_add⟩, fun c w => ?_⟩, (fderiv ℝ f x).continuous⟩, rfl⟩
  show fderiv ℝ f x (c • w) = c • fderiv ℝ f x w
  have hc : ∀ z : X, c • z = c.re • z + c.im • (Complex.I • z) := by
    intro z
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  have hcY : ∀ z : Y, c • z = c.re • z + c.im • (Complex.I • z) := by
    intro z
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  rw [hc, hcY, map_add, map_smul, map_smul, hI]

end

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The real derivative of a map on `E × V` intertwines `(i, J)` with multiplication by `i` when
the map is holomorphic in the first variable and, read through a real isomorphism `χ : V ≅ F`
sending `J` to `i`, holomorphic in the second variable. -/
theorem fderiv_split_apply {Ψ : E × V → Y} {z : E} {t : V} (hΨ : DifferentiableAt ℝ Ψ (z, t))
    (h₁ : DifferentiableAt ℂ (fun z' => Ψ (z', t)) z) (χ : V ≃L[ℝ] F) (J : V → V)
    (hJ : ∀ u, χ (J u) = Complex.I • χ u)
    (h₂ : DifferentiableAt ℂ (fun w => Ψ (z, χ.symm w)) (χ t)) (v : E) (u : V) :
    fderiv ℝ Ψ (z, t) (Complex.I • v, J u) = Complex.I • fderiv ℝ Ψ (z, t) (v, u) := by
  have e₁ : ∀ v', fderiv ℝ Ψ (z, t) (v', 0) = fderiv ℂ (fun z' => Ψ (z', t)) z v' := by
    intro v'
    have h := (hΨ.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)).fderiv
    have h' := h₁.fderiv_restrictScalars ℝ
    have := congrArg (fun L => L v') (h.symm.trans h')
    simpa using this
  have hΨ' : DifferentiableAt ℝ Ψ (z, χ.symm (χ t)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact hΨ
  have e₂ : ∀ u', fderiv ℝ Ψ (z, t) (0, u') = fderiv ℂ (fun w => Ψ (z, χ.symm w)) (χ t) (χ u') := by
    intro u'
    have hin : HasFDerivAt (fun w => (z, χ.symm w))
        ((ContinuousLinearMap.inr ℝ E V).comp (χ.symm : F →L[ℝ] V)) (χ t) :=
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (χ.symm (χ t))).comp (χ t) χ.symm.hasFDerivAt
    have h := (hΨ'.hasFDerivAt.comp (χ t) hin).fderiv
    have h' := h₂.fderiv_restrictScalars ℝ
    have := congrArg (fun L => L (χ u')) (h.symm.trans h')
    simpa using this
  have hsplit : ∀ (L : E × V →L[ℝ] Y) (v : E) (u : V), L (v, u) = L (v, 0) + L (0, u) := by
    intro L v u
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit _ (Complex.I • v) (J u), hsplit _ v u, e₁, e₁, e₂, e₂, hJ, map_smul, map_smul,
    smul_add]

end

section

variable {M : Type w} [TopologicalSpace M]
variable {X : Type uV} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y₁ : Type u} [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
variable {Y₂ : Type v} [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]

/-- Two charts `ψ, φ` which, read through a real chart `ρ`, both send the same real-linear
operator `S` to multiplication by `i` have a holomorphic transition. -/
theorem contDiffOn_trans_of_split (ψ : OpenPartialHomeomorph M Y₁)
    (φ : OpenPartialHomeomorph M Y₂) (ρ : OpenPartialHomeomorph M X)
    (hK : ∀ q ∈ ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source), ContDiffAt ℝ 1 (ρ ∘ ψ.symm) q)
    (hΨ : ∀ y ∈ ρ.target ∩ ρ.symm ⁻¹' (ψ.source ∩ φ.source), ContDiffAt ℝ 1 (ψ ∘ ρ.symm) y)
    (hΦ : ∀ y ∈ ρ.target ∩ ρ.symm ⁻¹' (ψ.source ∩ φ.source), ContDiffAt ℝ 1 (φ ∘ ρ.symm) y)
    (hS : ∀ y ∈ ρ.target ∩ ρ.symm ⁻¹' (ψ.source ∩ φ.source), ∃ S : X → X,
      (∀ x, fderiv ℝ (ψ ∘ ρ.symm) y (S x) = Complex.I • fderiv ℝ (ψ ∘ ρ.symm) y x) ∧
      (∀ x, fderiv ℝ (φ ∘ ρ.symm) y (S x) = Complex.I • fderiv ℝ (φ ∘ ρ.symm) y x)) :
    ContDiffOn ℂ 1 (φ ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) := by
  have hO : IsOpen (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) :=
    ψ.isOpen_inter_preimage_symm (ρ.open_source.inter φ.open_source)
  have key : ∀ q ∈ ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source),
      ContDiffAt ℝ 1 (φ ∘ ψ.symm) q ∧
      ∀ w, fderiv ℝ (φ ∘ ψ.symm) q (Complex.I • w) =
        Complex.I • fderiv ℝ (φ ∘ ψ.symm) q w := by
    intro q hq
    have hx : ψ.symm q ∈ ρ.source := hq.2.1
    have hy : (ρ ∘ ψ.symm) q ∈ ρ.target ∩ ρ.symm ⁻¹' (ψ.source ∩ φ.source) := by
      refine ⟨ρ.map_source hx, ?_⟩
      show ρ.symm (ρ (ψ.symm q)) ∈ ψ.source ∩ φ.source
      rw [ρ.left_inv hx]
      exact ⟨ψ.map_target hq.1, hq.2.2⟩
    have hU : (ψ.target ∩ ψ.symm ⁻¹' ρ.source) ∈ 𝓝 q :=
      (ψ.isOpen_inter_preimage_symm ρ.open_source).mem_nhds ⟨hq.1, hx⟩
    have hT : (φ ∘ ψ.symm) =ᶠ[𝓝 q] (φ ∘ ρ.symm) ∘ (ρ ∘ ψ.symm) :=
      Filter.eventuallyEq_of_mem hU fun q' hq' => by
        simp only [Function.comp_apply, ρ.left_inv hq'.2]
    have hid₁ : (ψ ∘ ρ.symm) ∘ (ρ ∘ ψ.symm) =ᶠ[𝓝 q] id :=
      Filter.eventuallyEq_of_mem hU fun q' hq' => by
        simp only [Function.comp_apply, ρ.left_inv hq'.2, ψ.right_inv hq'.1, id]
    have hV : (ρ.target ∩ ρ.symm ⁻¹' ψ.source) ∈ 𝓝 ((ρ ∘ ψ.symm) q) :=
      (ρ.isOpen_inter_preimage_symm ψ.open_source).mem_nhds ⟨hy.1, hy.2.1⟩
    have hid₂ : (ρ ∘ ψ.symm) ∘ (ψ ∘ ρ.symm) =ᶠ[𝓝 ((ρ ∘ ψ.symm) q)] id :=
      Filter.eventuallyEq_of_mem hV fun y' hy' => by
        simp only [Function.comp_apply, ψ.left_inv hy'.2, ρ.right_inv hy'.1, id]
    have hΨq : (ψ ∘ ρ.symm) ((ρ ∘ ψ.symm) q) = q := by
      simp only [Function.comp_apply, ρ.left_inv hx, ψ.right_inv hq.1]
    have hKd := (hK q hq).differentiableAt one_ne_zero
    have hΨd := (hΨ _ hy).differentiableAt one_ne_zero
    have hKd' : DifferentiableAt ℝ (ρ ∘ ψ.symm) ((ψ ∘ ρ.symm) ((ρ ∘ ψ.symm) q)) := by
      rw [hΨq]; exact hKd
    obtain ⟨S, hSψ, hSφ⟩ := hS _ hy
    have hAC : ∀ w, fderiv ℝ (ψ ∘ ρ.symm) ((ρ ∘ ψ.symm) q) (fderiv ℝ (ρ ∘ ψ.symm) q w) = w := by
      have h := (hΨd.hasFDerivAt.comp q hKd.hasFDerivAt).congr_of_eventuallyEq hid₁.symm
      have h' := h.unique (hasFDerivAt_id q)
      intro w
      exact congrArg (fun L => L w) h'
    have hCA : ∀ x, fderiv ℝ (ρ ∘ ψ.symm) q (fderiv ℝ (ψ ∘ ρ.symm) ((ρ ∘ ψ.symm) q) x) = x := by
      have h := (hKd'.hasFDerivAt.comp _ hΨd.hasFDerivAt).congr_of_eventuallyEq hid₂.symm
      have h' := h.unique (hasFDerivAt_id _)
      rw [hΨq] at h'
      intro x
      exact congrArg (fun L => L x) h'
    have hCI : ∀ w, fderiv ℝ (ρ ∘ ψ.symm) q (Complex.I • w) =
        S (fderiv ℝ (ρ ∘ ψ.symm) q w) := by
      intro w
      conv_lhs => rw [← hAC w, ← hSψ, hCA]
    have hd : fderiv ℝ (φ ∘ ψ.symm) q =
        (fderiv ℝ (φ ∘ ρ.symm) ((ρ ∘ ψ.symm) q)).comp (fderiv ℝ (ρ ∘ ψ.symm) q) := by
      rw [hT.fderiv_eq]
      exact (((hΦ _ hy).differentiableAt one_ne_zero).hasFDerivAt.comp q hKd.hasFDerivAt).fderiv
    refine ⟨((hΦ _ hy).comp q (hK q hq)).congr_of_eventuallyEq hT, fun w => ?_⟩
    rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hCI, hSφ]
  have hdiff : DifferentiableOn ℂ (φ ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) :=
    fun q hq => (differentiableAt_complex_of_I ((key q hq).1.differentiableAt one_ne_zero)
      (key q hq).2).differentiableWithinAt
  have hR : ContDiffOn ℝ 1 (φ ∘ ψ.symm) (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) :=
    fun q hq => (key q hq).1.contDiffWithinAt
  have hcont : ContinuousOn (fderiv ℂ (φ ∘ ψ.symm))
      (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) := by
    have h₁ := hR.continuousOn_fderiv_of_isOpen hO le_rfl
    have heq : EqOn (fderiv ℝ (φ ∘ ψ.symm))
        (fun q => (fderiv ℂ (φ ∘ ψ.symm) q).restrictScalars ℝ)
        (ψ.target ∩ ψ.symm ⁻¹' (ρ.source ∩ φ.source)) :=
      fun q hq => ((hdiff q hq).differentiableAt (hO.mem_nhds hq)).fderiv_restrictScalars ℝ
    have h₂ := h₁.congr heq.symm
    exact ((ContinuousLinearMap.restrictScalarsIsometry ℂ Y₁ Y₂ ℝ ℝ).isometry.isEmbedding.isInducing.continuousOn_iff).2 h₂
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hO]
  exact ⟨hdiff, by simp, contDiffOn_zero.2 hcont⟩

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- The transition between two period charts is holomorphic: the base transition together with
the frame change. -/
theorem periodChart_trans_contDiffOn (Q Q' : QuotientFrame P) (e e' : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (he' : e'.source ⊆ Q'.domain)
    (hm : letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B)
    (hm' : letI := a.charts; e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) :
    ContDiffOn ℂ 1 ((periodChart P Q e he).symm.trans (periodChart P Q' e' he'))
      ((periodChart P Q e he).symm.trans (periodChart P Q' e' he')).source := by
  let _i := a.charts
  have _j := a.manifold
  obtain ⟨C, hC, hCb⟩ := frameChange_holomorphic P Q Q'
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 C ((Q.domain : Set B) ∩ Q'.domain) := hC
  have hsrc : ∀ x ∈ ((periodChart P Q e he).symm.trans (periodChart P Q' e' he')).source,
      x.1 ∈ e.target ∧ e.symm x.1 ∈ e'.source := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact ⟨hx.1.1, hx.2.1⟩
  have hbase : ContDiffOn ℂ 1 (fun x : E × F => e' (e.symm x.1))
      ((periodChart P Q e he).symm.trans (periodChart P Q' e' he')).source := by
    have h₁ : ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source :=
      (ComplexManifold.mem_contDiffGroupoid_iff.1
        ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible_of_mem_maximalAtlas hm hm')).1
    refine h₁.comp contDiffOn_fst fun x hx => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact hsrc x hx
  have hfib : ContDiffOn ℂ 1 (fun x : E × F => C (e.symm x.1))
      ((periodChart P Q e he).symm.trans (periodChart P Q' e' he')).source := by
    have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 (C ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' e'.source) :=
      hC'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hm).mono inter_subset_left)
        fun y hy => ⟨he (e.map_target hy.1), he' hy.2⟩
    rw [contMDiffOn_iff_contDiffOn] at h₁
    exact h₁.comp contDiffOn_fst fun x hx => hsrc x hx
  refine (hbase.prodMk (hfib.clm_apply contDiffOn_snd)).congr fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := hsrc x hx
  show periodChart P Q' e' he' ((periodChart P Q e he).symm (x.1, x.2)) = _
  rw [periodChart_symm_trans P Q Q' e e' he he' x.1 hx₁ hx₂ x.2, hCb _ ⟨he (e.map_target hx₁), he' hx₂⟩]
  rfl

/-- The charted space of `B × V` by the period charts over base charts of the maximal atlas. -/
def vectorCharts : ChartedSpace (E × F) (B × V) where
  atlas := {c | ∃ (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ Q.domain),
    (letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) ∧ c = periodChart P Q e he}
  chartAt p := periodChart P (frameAt P p.1) (baseChartAt P p.1) (baseChartAt_source_subset P _)
  mem_chart_source p := ⟨mem_baseChartAt_source P _, trivial⟩
  chart_mem_atlas _ := ⟨_, _, _, baseChartAt_mem_maximalAtlas P _, rfl⟩

/-- The period charts form a complex manifold structure on `B × V`. -/
theorem vectorCharts_isManifold :
    letI := vectorCharts P; IsManifold 𝓘(ℂ, E × F) 1 (B × V) := by
  let _i := vectorCharts P
  refine isManifold_of_contDiffOn 𝓘(ℂ, E × F) 1 (B × V) ?_
  rintro c c' ⟨Q, e, he, hm, rfl⟩ ⟨Q', e', he', hm', rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ] using
    periodChart_trans_contDiffOn P Q Q' e e' he he' hm hm'

/-- The complex structure on `B × V` given by the period charts. -/
def vectorAtlas (P : HolomorphicPeriodFamily F a R) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas (E × F) (B × V) where
  charts := vectorCharts P
  manifold := vectorCharts_isManifold P

/-- The global chart of the fibre `V` through the real isomorphism `V ≅ F` at `b`. -/
def fibreChart (b : B) : OpenPartialHomeomorph V F :=
  (frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)).toHomeomorph.toOpenPartialHomeomorph

/-- The fibre chart is defined on all of `V`. -/
theorem fibreChart_source (b : B) : (fibreChart P b).source = univ := rfl

/-- The inverse of the fibre chart is the inverse real isomorphism. -/
theorem fibreChart_symm_apply (b : B) (w : F) :
    (fibreChart P b).symm w = (frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)).symm w :=
  rfl

/-- The complex structure on the fibre `V` given by the real isomorphism `V ≅ W ⧸ P_b ≅ F`. -/
def fibreAtlas (P : HolomorphicPeriodFamily F a R) (b : B) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas F V where
  charts := (fibreChart P b).singletonChartedSpace (fibreChart_source P b)
  manifold := by
    letI := (fibreChart P b).singletonChartedSpace (fibreChart_source P b)
    haveI := (fibreChart P b).singleton_hasGroupoid (fibreChart_source P b)
      (contDiffGroupoid 1 𝓘(ℂ, F))
    exact ⟨⟩

/-- The complex structure `J_b` on `V` corresponding to `-i` on `P_b` and `i` on its conjugate. -/
def fibreJ (b : B) : V →L[ℝ] V :=
  (planeComplexStructureEquiv R ⟨P.plane b, P.transverse b⟩).val

variable {P} in
/-- A quotient frame intertwines the fibre complex structure with multiplication by `i`. -/
theorem QuotientFrame.matrix_embed_fibreJ (Q : QuotientFrame P) {b : B} (hb : b ∈ Q.domain)
    (u : V) : Q.matrix b (R.embed (fibreJ P b u)) = Complex.I • Q.matrix b (R.embed u) := by
  rw [← map_smul]
  apply Q.matrix_eq_of_sub_mem hb
  have h := quotient_intertwines R (P.plane b) (P.transverse b) u
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply] at h
  exact (Submodule.Quotient.eq _).1 h

/-- A period chart over a base chart of the maximal atlas lies in the maximal atlas of the period structure. -/
theorem periodChart_mem_maximalAtlas (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (hm : letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) :
    letI := (vectorAtlas P).charts
    periodChart P Q e he ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × F) 1 (B × V) := by
  let _i := (vectorAtlas P).charts
  rintro c' ⟨Q', e', he', hm', rfl⟩
  constructor
  · refine ComplexManifold.mem_contDiffGroupoid_iff.2
      ⟨periodChart_trans_contDiffOn P Q Q' e e' he he' hm hm', ?_⟩
    rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact periodChart_trans_contDiffOn P Q' Q e' e he' he hm' hm
  · refine ComplexManifold.mem_contDiffGroupoid_iff.2
      ⟨periodChart_trans_contDiffOn P Q' Q e' e he' he hm' hm, ?_⟩
    rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
    exact periodChart_trans_contDiffOn P Q Q' e e' he he' hm hm'

/-- A period chart over a holomorphic base chart is a holomorphic chart of the period structure. -/
theorem vectorAtlas_chart (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain)
    (heh : HolOn a.charts (inferInstance : ChartedSpace E E) e e.source)
    (hei : HolOn (inferInstance : ChartedSpace E E) a.charts e.symm e.target) :
    HolOn (vectorAtlas P).charts (inferInstance : ChartedSpace (E × F) (E × F))
      (periodChart P Q e he) (periodChart P Q e he).source ∧
    HolOn (inferInstance : ChartedSpace (E × F) (E × F)) (vectorAtlas P).charts
      (periodChart P Q e he).symm (periodChart P Q e he).target := by
  have hm : (letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) := by
    let _i := a.charts
    have _j := a.manifold
    exact mem_maximalAtlas_of_contMDiffOn heh hei
  let _i := (vectorAtlas P).charts
  have _j := (vectorAtlas P).manifold
  have hmem := periodChart_mem_maximalAtlas P Q e he hm
  exact ⟨contMDiffOn_of_mem_maximalAtlas hmem, contMDiffOn_symm_of_mem_maximalAtlas hmem⟩

/-- The preferred base chart and its inverse are holomorphic. -/
theorem baseChartAt_holOn (b : B) :
    HolOn a.charts (inferInstance : ChartedSpace E E) (baseChartAt P b) (baseChartAt P b).source ∧
    HolOn (inferInstance : ChartedSpace E E) a.charts (baseChartAt P b).symm
      (baseChartAt P b).target := by
  let _i := a.charts
  have _j := a.manifold
  exact ⟨contMDiffOn_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P b),
    contMDiffOn_symm_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P b)⟩

/-- The period structure on `B × V` is real smoothly compatible with the real product structure. -/
theorem vectorAtlas_real_compatible :
    Smooth (vectorAtlas P).charts (realProductCharts (V := V) a) id ∧
    Smooth (realProductCharts (V := V) a) (vectorAtlas P).charts id := by
  let _c₁ := (vectorAtlas P).charts
  let _c₂ := realProductCharts (V := V) a
  constructor
  · show ContMDiff 𝓘(ℝ, E × F) 𝓘(ℝ, E × V) ∞ id
    intro p
    have hp : p ∈ (periodChart P (frameAt P p.1) (baseChartAt P p.1)
        (baseChartAt_source_subset P _)).source := ⟨mem_baseChartAt_source P _, trivial⟩
    have hs := (periodChart_real_smooth P (frameAt P p.1) (baseChartAt P p.1)
      (baseChartAt_source_subset P _) (baseChartAt_holOn P p.1).1 (baseChartAt_holOn P p.1).2).2
    have hq := hs.contMDiffAt ((periodChart P (frameAt P p.1) (baseChartAt P p.1)
      (baseChartAt_source_subset P _)).open_target.mem_nhds
        ((periodChart P (frameAt P p.1) (baseChartAt P p.1) (baseChartAt_source_subset P _)).map_source hp))
    have h := contDiffAt_chartRep_of_contMDiffAt_real hq
    rw [(periodChart P (frameAt P p.1) (baseChartAt P p.1) (baseChartAt_source_subset P _)).left_inv hp]
      at h
    exact ComplexManifold.real_contMDiffAt_of_chartRep continuousAt_id h
  · show ContMDiff 𝓘(ℝ, E × V) 𝓘(ℝ, E × F) ∞ id
    intro p
    have hp : p ∈ (periodChart P (frameAt P p.1) (baseChartAt P p.1)
        (baseChartAt_source_subset P _)).source := ⟨mem_baseChartAt_source P _, trivial⟩
    have hs := (periodChart_real_smooth P (frameAt P p.1) (baseChartAt P p.1)
      (baseChartAt_source_subset P _) (baseChartAt_holOn P p.1).1 (baseChartAt_holOn P p.1).2).1
    have hq := hs.contMDiffAt ((periodChart P (frameAt P p.1) (baseChartAt P p.1)
      (baseChartAt_source_subset P _)).open_source.mem_nhds hp)
    have h := contDiffAt_chartRep_of_contMDiffAt_real hq
    exact ComplexManifold.real_contMDiffAt_of_chartRep continuousAt_id h

/-- The projection `B × V → B` is a holomorphic submersion for the period structure. -/
theorem vector_projection : Hol (vectorAtlas P).charts a.charts Prod.fst ∧
    Submersive (vectorAtlas P).charts a.charts Prod.fst := by
  let _i := a.charts
  have _j := a.manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  constructor
  · intro p
    refine ComplexManifold.contMDiffAt_of_chartRep continuousAt_fst ?_
    have hU : IsOpen ((chartAt E p.1).target ×ˢ (univ : Set F)) :=
      (chartAt E p.1).open_target.prod isOpen_univ
    have hmem : chartAt (E × F) p p ∈ (chartAt E p.1).target ×ˢ (univ : Set F) :=
      ⟨(chartAt E p.1).map_source (mem_chart_source E p.1), trivial⟩
    refine contDiffAt_fst.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hmem] with q hq
    show (chartAt E p.1) ((chartAt E p.1).symm q.1) = q.1
    exact (chartAt E p.1).right_inv hq.1
  · refine ⟨ULift.{uE} F, inferInstance, inferInstance, fun p => ?_⟩
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ E)
        (ContinuousLinearEquiv.ulift (R₁ := ℂ) (M₁ := F)).symm)
      (chartAt (E × F) p) (chartAt E p.1) (mem_chart_source _ p) (mem_chart_source E p.1)
      (StructureGroupoid.chart_mem_maximalAtlas _ p) (StructureGroupoid.chart_mem_maximalAtlas _ p.1)
      (fun q hq => ?_) ?_
    · have h₁ : q.1 ∈ ((chartAt E p.1).restr ((frameAt P p.1).domain : Set B)).source := hq.1
      rw [OpenPartialHomeomorph.restr_source] at h₁
      exact h₁.1
    · intro q hq
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Function.comp_apply]
      show (chartAt E p.1) ((chartAt E p.1).symm q.1) = q.1
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hq
      have h₁ : q.1 ∈ ((chartAt E p.1).restr ((frameAt P p.1).domain : Set B)).target := hq.1
      rw [OpenPartialHomeomorph.restr_target] at h₁
      exact (chartAt E p.1).right_inv h₁.1

/-- The constant sections `b ↦ (b, x)` and the fibre inclusions `x ↦ (b, x)` are holomorphic for the period structure. -/
theorem vector_sections_fibres :
    (∀ x : V, Hol a.charts (vectorAtlas P).charts (fun b => (b,x))) ∧
    (∀ b : B, Hol (fibreAtlas P b).charts (vectorAtlas P).charts (fun x => (b,x))) := by
  let _i := a.charts
  have _j := a.manifold
  let _c := (vectorAtlas P).charts
  constructor
  · intro x b₀
    refine ComplexManifold.contMDiffAt_of_chartRep (continuousAt_id.prodMk continuousAt_const) ?_
    have hrep : (chartAt (E × F) (b₀, x) ∘ (fun b : B => (b, x)) ∘ (chartAt E b₀).symm) =
        fun z => (baseChartAt P b₀ ((chartAt E b₀).symm z),
          (frameAt P b₀).matrix ((chartAt E b₀).symm z) (R.embed x)) := by
      funext z
      rfl
    rw [hrep]
    have hU : IsOpen ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (baseChartAt P b₀).source) :=
      (chartAt E b₀).isOpen_inter_preimage_symm (baseChartAt P b₀).open_source
    have hmem : chartAt E b₀ b₀ ∈
        (chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (baseChartAt P b₀).source := by
      refine ⟨(chartAt E b₀).map_source (mem_chart_source E b₀), ?_⟩
      show (chartAt E b₀).symm ((chartAt E b₀) b₀) ∈ (baseChartAt P b₀).source
      rw [(chartAt E b₀).left_inv (mem_chart_source E b₀)]
      exact mem_baseChartAt_source P b₀
    refine (ContDiffOn.prodMk ?_ ?_).contDiffAt (hU.mem_nhds hmem)
    · have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ((baseChartAt P b₀) ∘ (chartAt E b₀).symm)
          ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (baseChartAt P b₀).source) :=
        (contMDiffOn_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P b₀)).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas
            (StructureGroupoid.chart_mem_maximalAtlas _ b₀)).mono inter_subset_left)
          inter_subset_right
      exact contMDiffOn_iff_contDiffOn.1 h₁
    · have h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 ((frameAt P b₀).matrix ∘ (chartAt E b₀).symm)
          ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (baseChartAt P b₀).source) :=
        ((frameAt P b₀).holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 _ _).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas
            (StructureGroupoid.chart_mem_maximalAtlas _ b₀)).mono inter_subset_left)
          fun z hz => baseChartAt_source_subset P b₀ hz.2
      exact (contMDiffOn_iff_contDiffOn.1 h₂).clm_apply contDiffOn_const
  · intro b x₀
    let _f := (fibreAtlas P b).charts
    refine ComplexManifold.contMDiffAt_of_chartRep (continuousAt_const.prodMk continuousAt_id) ?_
    have hrep : (chartAt (E × F) (b, x₀) ∘ (fun x : V => (b, x)) ∘ (chartAt F x₀).symm) =
        fun w => (baseChartAt P b b, w) := by
      funext w
      show (baseChartAt P b b, (frameAt P b).matrix b (R.embed ((fibreChart P b).symm w))) = _
      rw [fibreChart_symm_apply, ← frameRealEquiv_apply P (frameAt P b) b (mem_frameAt_domain P b),
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hrep]
    exact contDiffAt_const.prodMk contDiffAt_id

/-- In a period chart the real derivative sends the split structure `(i, J_b)` to multiplication by `i`. -/
theorem split_derivative (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain)
    (heh : HolOn a.charts (inferInstance : ChartedSpace E E) e e.source)
    (hei : HolOn (inferInstance : ChartedSpace E E) a.charts e.symm e.target)
    (b : B) (hb : b ∈ e.source) (x : V) (v : E) (u : V) :
    let φ : E × V → E × F := fun y => (y.1, Q.matrix (e.symm y.1) (R.embed y.2))
    fderiv ℝ φ (e b,x) (Complex.I • v, fibreJ P b u) =
      Complex.I • fderiv ℝ φ (e b,x) (v,u) := by
  intro φ
  let _i := a.charts
  have _j := a.manifold
  have hei' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm e.target := hei
  -- the frame read through the chart is complex differentiable
  have hg : DifferentiableAt ℂ (fun z => Q.matrix (e.symm z)) (e b) := by
    have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 (Q.matrix ∘ e.symm) e.target :=
      (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).comp hei'
        fun z hz => QuotientFrame.mem_domain_of_subset he (e.map_target hz)
    rw [contMDiffOn_iff_contDiffOn] at h
    exact ((h.differentiableOn one_ne_zero) _ (e.map_source hb)).differentiableAt
      (e.open_target.mem_nhds (e.map_source hb))
  have hgR : HasFDerivAt (fun z => Q.matrix (e.symm z))
      ((fderiv ℂ (fun z => Q.matrix (e.symm z)) (e b)).restrictScalars ℝ) (e b) :=
    hg.hasFDerivAt.restrictScalars ℝ
  -- the derivative of the chart
  have h₁ : HasFDerivAt ((fun z => Q.matrix (e.symm z)) ∘ (Prod.fst : E × V → E))
      ((fderiv ℂ (fun z => Q.matrix (e.symm z)) (e b)).restrictScalars ℝ ∘L
        ContinuousLinearMap.fst ℝ E V) (e b, x) :=
    hgR.comp (e b, x) hasFDerivAt_fst
  have h₂ : HasFDerivAt (restrictEmbed (F := F) R ∘
      ((fun z => Q.matrix (e.symm z)) ∘ (Prod.fst : E × V → E)))
      ((restrictEmbed (F := F) R).comp
        ((fderiv ℂ (fun z => Q.matrix (e.symm z)) (e b)).restrictScalars ℝ ∘L
          ContinuousLinearMap.fst ℝ E V)) (e b, x) :=
    (restrictEmbed (F := F) R).hasFDerivAt.comp (e b, x) h₁
  have hc : HasFDerivAt (fun y : E × V => frameRealMap P Q (e.symm y.1))
      ((restrictEmbed (F := F) R).comp
        ((fderiv ℂ (fun z => Q.matrix (e.symm z)) (e b)).restrictScalars ℝ ∘L
          ContinuousLinearMap.fst ℝ E V)) (e b, x) := h₂
  have hφ : HasFDerivAt φ ((ContinuousLinearMap.fst ℝ E V).prod
      (frameRealMap P Q (e.symm (e b)) ∘L ContinuousLinearMap.snd ℝ E V +
        ((restrictEmbed (F := F) R).comp
          ((fderiv ℂ (fun z => Q.matrix (e.symm z)) (e b)).restrictScalars ℝ ∘L
            ContinuousLinearMap.fst ℝ E V)).flip x)) (e b, x) :=
    hasFDerivAt_fst.prodMk (hc.clm_apply hasFDerivAt_snd)
  rw [hφ.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_restrictScalars', e.left_inv hb,
    Prod.smul_mk, smul_add, map_smul]
  rw [frameRealMap_apply, frameRealMap_apply, Q.matrix_embed_fibreJ (he hb)]
  rfl


omit fdW fdF in
/-- The real product structure on `B × V` is a real smooth manifold. -/
theorem realProductCharts_isManifold :
    letI := realProductCharts (V := V) a; IsManifold 𝓘(ℝ, E × V) ∞ (B × V) := by
  let _i := a.charts
  have _ja : IsManifold 𝓘(ℂ, E) 1 B := a.manifold
  have _j : IsManifold 𝓘(ℝ, E) ∞ B := ComplexManifold.induced_real_isManifold
  have h : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, V)) ∞ (B × V) := inferInstance
  rw [← modelWithCornersSelf_prod] at h
  exact h

/-- A chart of a complex structure for which the fibre inclusions and the constant sections
are holomorphic, read through a real product chart, has real derivative intertwining the split
structure `(i, J_b)` with multiplication by `i`. -/
theorem chart_split_intertwine (c : Atlas (E × F) (B × V))
    (hs : Smooth (realProductCharts (V := V) a) c.charts id)
    (hf : ∀ b, Hol (fibreAtlas P b).charts c.charts (fun x => (b,x)))
    (hc : ∀ x, Hol a.charts c.charts (fun b => (b,x)))
    {ψ : OpenPartialHomeomorph (B × V) (E × F)} (hψ : ψ ∈ @atlas (E × F) _ (B × V) _ c.charts)
    (p₀ : B × V) (y : E × V)
    (hy : y ∈ (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).target ∩
      (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm ⁻¹' ψ.source) :
    ContDiffAt ℝ 1 (ψ ∘ (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm) y ∧
    ∀ (v : E) (u : V),
      fderiv ℝ (ψ ∘ (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm) y
        (Complex.I • v,
          fibreJ P ((@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm y).1 u) =
      Complex.I • fderiv ℝ
        (ψ ∘ (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm) y (v, u) := by
  have hR : ContDiffAt ℝ 1
      (ψ ∘ (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).symm) y := by
    letI := realProductCharts (V := V) a
    letI := c.charts
    haveI : IsManifold 𝓘(ℂ, E × F) 1 (B × V) := c.manifold
    haveI : IsManifold 𝓘(ℝ, E × V) ∞ (B × V) := realProductCharts_isManifold (V := V)
    haveI : IsManifold 𝓘(ℝ, E × F) ∞ (B × V) := ComplexManifold.induced_real_isManifold
    have h := ComplexManifold.real_contDiffOn_chartRep (f := id) hs
      (IsManifold.subset_maximalAtlas (chart_mem_atlas (E × V) p₀))
      (IsManifold.subset_maximalAtlas hψ)
    exact (h.contDiffAt (((chartAt (E × V) p₀).isOpen_inter_preimage_symm
      ψ.open_source).mem_nhds hy)).of_le (by exact_mod_cast le_top)
  refine ⟨hR, ?_⟩
  obtain ⟨z, t⟩ := y
  let _i := a.charts
  have _j := a.manifold
  let _c := c.charts
  have _jc := c.manifold
  set e₀ := chartAt E p₀.1 with he₀
  have hz : z ∈ e₀.target := hy.1.1
  have hb : (e₀.symm z, t) ∈ ψ.source := hy.2
  -- holomorphic in the base variable
  have h₁ : DifferentiableAt ℂ (fun z' => ψ (e₀.symm z', t)) z := by
    have h := ComplexManifold.contDiffOn_chartRep (hc t)
      (StructureGroupoid.chart_mem_maximalAtlas _ p₀.1) (IsManifold.subset_maximalAtlas hψ)
    have hO : IsOpen (e₀.target ∩ e₀.symm ⁻¹' ((fun b => (b, t)) ⁻¹' ψ.source)) :=
      e₀.isOpen_inter_preimage_symm
        (ψ.open_source.preimage (continuous_id.prodMk continuous_const))
    exact (h.contDiffAt (hO.mem_nhds ⟨hz, hb⟩)).differentiableAt one_ne_zero
  -- holomorphic in the fibre variable
  let b := e₀.symm z
  let χ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  have hJ : ∀ u, χ (fibreJ P b u) = Complex.I • χ u := fun u => by
    simp only [χ, frameRealEquiv_apply]
    exact (frameAt P b).matrix_embed_fibreJ (mem_frameAt_domain P b) u
  have h₂ : DifferentiableAt ℂ (fun w => ψ (b, χ.symm w)) (χ t) := by
    let _f := (fibreAtlas P b).charts
    have _jf := (fibreAtlas P b).manifold
    have h := ComplexManifold.contDiffOn_chartRep (hf b)
      (StructureGroupoid.chart_mem_maximalAtlas _ t) (IsManifold.subset_maximalAtlas hψ)
    have hO : IsOpen ((chartAt F t).target ∩ (chartAt F t).symm ⁻¹'
        ((fun x => (b, x)) ⁻¹' ψ.source)) :=
      (chartAt F t).isOpen_inter_preimage_symm
        (ψ.open_source.preimage (continuous_const.prodMk continuous_id))
    have hmem : χ t ∈ (chartAt F t).target ∩ (chartAt F t).symm ⁻¹'
        ((fun x => (b, x)) ⁻¹' ψ.source) := by
      refine ⟨trivial, ?_⟩
      show (b, χ.symm (χ t)) ∈ ψ.source
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hb
    exact (h.contDiffAt (hO.mem_nhds hmem)).differentiableAt one_ne_zero
  intro v u
  exact fderiv_split_apply (hR.differentiableAt one_ne_zero) h₁ χ (fibreJ P b) hJ h₂ v u

/-- Two complex structures on `B × V`, both compatible with the real product structure and with
holomorphic fibre inclusions and constant sections, have a holomorphic identity. -/
theorem hol_id_of_split (c₁ c₂ : Atlas (E × F) (B × V))
    (hs₁ : Smooth c₁.charts (realProductCharts (V := V) a) id ∧
      Smooth (realProductCharts (V := V) a) c₁.charts id)
    (hs₂ : Smooth c₂.charts (realProductCharts (V := V) a) id ∧
      Smooth (realProductCharts (V := V) a) c₂.charts id)
    (hf₁ : ∀ b, Hol (fibreAtlas P b).charts c₁.charts (fun x => (b,x)))
    (hc₁ : ∀ x, Hol a.charts c₁.charts (fun b => (b,x)))
    (hf₂ : ∀ b, Hol (fibreAtlas P b).charts c₂.charts (fun x => (b,x)))
    (hc₂ : ∀ x, Hol a.charts c₂.charts (fun b => (b,x))) :
    Hol c₁.charts c₂.charts id := by
  intro p₀
  have hψ := @chart_mem_atlas (E × F) (B × V) _ _ c₁.charts p₀
  have hφ := @chart_mem_atlas (E × F) (B × V) _ _ c₂.charts p₀
  have hρ := @chart_mem_atlas (E × V) (B × V) _ _ (realProductCharts (V := V) a) p₀
  have hR₁ : ∀ q ∈ (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).target ∩
      (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).symm ⁻¹'
        (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).source,
      ContDiffAt ℝ 1 ((@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀) ∘
        (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).symm) q := by
    letI := realProductCharts (V := V) a
    letI := c₁.charts
    haveI : IsManifold 𝓘(ℂ, E × F) 1 (B × V) := c₁.manifold
    haveI : IsManifold 𝓘(ℝ, E × V) ∞ (B × V) := realProductCharts_isManifold (V := V)
    haveI : IsManifold 𝓘(ℝ, E × F) ∞ (B × V) := ComplexManifold.induced_real_isManifold
    have h := ComplexManifold.real_contDiffOn_chartRep (f := id) hs₁.1
      (IsManifold.subset_maximalAtlas hψ) (IsManifold.subset_maximalAtlas hρ)
    intro q hq
    exact (h.contDiffAt (((chartAt (E × F) p₀).isOpen_inter_preimage_symm
      (chartAt (E × V) p₀).open_source).mem_nhds hq)).of_le (by exact_mod_cast le_top)
  have h := contDiffOn_trans_of_split (@chartAt (E × F) _ (B × V) _ c₁.charts p₀)
    (@chartAt (E × F) _ (B × V) _ c₂.charts p₀)
    (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀)
    (fun q hq => hR₁ q ⟨hq.1, hq.2.1⟩)
    (fun y hy => (chart_split_intertwine P c₁ hs₁.2 hf₁ hc₁ hψ p₀ y ⟨hy.1, hy.2.1⟩).1)
    (fun y hy => (chart_split_intertwine P c₂ hs₂.2 hf₂ hc₂ hφ p₀ y ⟨hy.1, hy.2.2⟩).1)
    (fun y hy => ⟨_, fun x => (chart_split_intertwine P c₁ hs₁.2 hf₁ hc₁ hψ p₀ y
      ⟨hy.1, hy.2.1⟩).2 x.1 x.2, fun x => (chart_split_intertwine P c₂ hs₂.2 hf₂ hc₂ hφ p₀ y
      ⟨hy.1, hy.2.2⟩).2 x.1 x.2⟩)
  have hO : IsOpen ((@chartAt (E × F) _ (B × V) _ c₁.charts p₀).target ∩
      (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).symm ⁻¹'
        ((@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).source ∩
          (@chartAt (E × F) _ (B × V) _ c₂.charts p₀).source)) :=
    OpenPartialHomeomorph.isOpen_inter_preimage_symm _
      ((OpenPartialHomeomorph.open_source _).inter (OpenPartialHomeomorph.open_source _))
  have hmem : (@chartAt (E × F) _ (B × V) _ c₁.charts p₀) p₀ ∈
      (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).target ∩
      (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).symm ⁻¹'
        ((@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).source ∩
          (@chartAt (E × F) _ (B × V) _ c₂.charts p₀).source) := by
    have hs : p₀ ∈ (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).source :=
      @mem_chart_source (E × F) (B × V) _ _ c₁.charts p₀
    refine ⟨OpenPartialHomeomorph.map_source _ hs, ?_⟩
    show (@chartAt (E × F) _ (B × V) _ c₁.charts p₀).symm
      ((@chartAt (E × F) _ (B × V) _ c₁.charts p₀) p₀) ∈
        (@chartAt (E × V) _ (B × V) _ (realProductCharts (V := V) a) p₀).source ∩
          (@chartAt (E × F) _ (B × V) _ c₂.charts p₀).source
    rw [OpenPartialHomeomorph.left_inv _ hs]
    exact ⟨@mem_chart_source (E × V) (B × V) _ _ (realProductCharts (V := V) a) p₀,
      @mem_chart_source (E × F) (B × V) _ _ c₂.charts p₀⟩
  exact @ComplexManifold.contMDiffAt_of_chartRep (E × F) _ _ (E × F) _ _ (B × V) _ c₁.charts
    (B × V) _ c₂.charts 1 id p₀ continuousAt_id (h.contDiffAt (hO.mem_nhds hmem))

/-- A complex structure on `B × V` compatible with the real product structure, with holomorphic fibre inclusions and constant sections, is the period structure. -/
theorem vectorAtlas_unique (c : Atlas (E × F) (B × V))
    (hs : Smooth c.charts (realProductCharts (V := V) a) id ∧
      Smooth (realProductCharts (V := V) a) c.charts id)
    (hf : ∀ b, Hol (fibreAtlas P b).charts c.charts (fun x => (b,x)))
    (hc : ∀ x, Hol a.charts c.charts (fun b => (b,x))) :
    Hol c.charts (vectorAtlas P).charts id ∧ Hol (vectorAtlas P).charts c.charts id := by
  exact ⟨hol_id_of_split P c (vectorAtlas P) hs (vectorAtlas_real_compatible P) hf hc
      (vector_sections_fibres P).2 (vector_sections_fibres P).1,
    hol_id_of_split P (vectorAtlas P) c (vectorAtlas_real_compatible P) hs
      (vector_sections_fibres P).2 (vector_sections_fibres P).1 hf hc⟩

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- The fibre complex structure `J_b` depends real smoothly on `b`. -/
theorem fibreJ_smooth : Smooth a.charts
    (inferInstance : ChartedSpace (V →L[ℝ] V) (V →L[ℝ] V)) (fibreJ P) := by
  let _i := a.charts
  have _j := a.manifold
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ (fibreJ P)
  intro b₀
  have hb₀ : b₀ ∈ (frameAt P b₀).domain := mem_frameAt_domain P b₀
  have hQc : ContinuousOn (frameAt P b₀).matrix (frameAt P b₀).domain :=
    ((frameAt P b₀).holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 _ _).continuousOn
  -- the local formula `J_b = T_b⁻¹ ∘ (i T_b)`
  have hloc : ∀ b ∈ (frameAt P b₀).domain, fibreJ P b =
      (frameRealMap P (frameAt P b₀) b).inverse.comp
        (Complex.I • frameRealMap P (frameAt P b₀) b) := by
    intro b hb
    rw [inverse_frameRealMap P (frameAt P b₀) b hb]
    refine ContinuousLinearMap.ext fun u => ?_
    show fibreJ P b u = (frameRealEquiv P (frameAt P b₀) b hb).symm
      (Complex.I • frameRealMap P (frameAt P b₀) b u)
    refine ((ContinuousLinearEquiv.symm_apply_eq _).2 ?_).symm
    rw [frameRealEquiv_apply, frameRealMap_apply, (frameAt P b₀).matrix_embed_fibreJ hb]
  refine ComplexManifold.real_contMDiffAt_of_chartRep ?_ ?_
  · -- continuity of `b ↦ J_b`
    have hT : ContinuousOn (fun b => frameRealMap P (frameAt P b₀) b) (frameAt P b₀).domain :=
      (restrictEmbed (F := F) R).continuous.comp_continuousOn hQc
    have hinv : ContinuousOn (fun b => (frameRealMap P (frameAt P b₀) b).inverse)
        (frameAt P b₀).domain := fun b hb => by
      have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)
        (frameRealEquiv P (frameAt P b₀) b hb)).continuousAt
      rw [coe_frameRealEquiv] at h
      exact ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
        (f := fun b => frameRealMap P (frameAt P b₀) b) h (hT b hb)
    have hJ : ContinuousOn (fun b => (frameRealMap P (frameAt P b₀) b).inverse.comp
        (Complex.I • frameRealMap P (frameAt P b₀) b)) (frameAt P b₀).domain :=
      hinv.clm_comp (hT.const_smul Complex.I)
    refine (hJ.continuousAt ((frameAt P b₀).domain.isOpen.mem_nhds hb₀)).congr ?_
    exact Filter.eventuallyEq_of_mem ((frameAt P b₀).domain.isOpen.mem_nhds hb₀)
      fun b hb => (hloc b hb).symm
  · -- the chart representation
    have hU : IsOpen ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain) :=
      (chartAt E b₀).isOpen_inter_preimage_symm (frameAt P b₀).domain.isOpen
    have hmem : chartAt E b₀ b₀ ∈
        (chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain := by
      refine ⟨(chartAt E b₀).map_source (mem_chart_source E b₀), ?_⟩
      show (chartAt E b₀).symm ((chartAt E b₀) b₀) ∈ (frameAt P b₀).domain
      rw [(chartAt E b₀).left_inv (mem_chart_source E b₀)]
      exact hb₀
    have hT : ContDiffOn ℝ ∞ (fun z => frameRealMap P (frameAt P b₀) ((chartAt E b₀).symm z))
        ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain) := by
      have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 ((frameAt P b₀).matrix ∘ (chartAt E b₀).symm)
          ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain) :=
        ((frameAt P b₀).holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 _ _).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas
            (StructureGroupoid.chart_mem_maximalAtlas _ b₀)).mono inter_subset_left)
          inter_subset_right
      exact (restrictEmbed (F := F) R).contDiff.comp_contDiffOn
        (contDiffOn_real_of_contMDiffOn hU h)
    have hinv : ContDiffOn ℝ ∞
        (fun z => (frameRealMap P (frameAt P b₀) ((chartAt E b₀).symm z)).inverse)
        ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain) := fun z hz => by
      have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (frameRealEquiv P (frameAt P b₀) _ hz.2)
      rw [coe_frameRealEquiv] at h
      exact ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse)
        (f := fun z => frameRealMap P (frameAt P b₀) ((chartAt E b₀).symm z)) z h (hT z hz)
    have hrep : ContDiffOn ℝ ∞ (fibreJ P ∘ (chartAt E b₀).symm)
        ((chartAt E b₀).target ∩ (chartAt E b₀).symm ⁻¹' (frameAt P b₀).domain) := by
      refine (hinv.clm_comp (hT.const_smul Complex.I)).congr fun z hz => ?_
      exact hloc _ hz.2
    exact hrep.contDiffAt (hU.mem_nhds hmem)

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- Read through the preferred base chart, the coordinate of a constant vector in the preferred
frame is holomorphic. -/
theorem frameAt_constant_contDiffOn (b₀ : B) (x : V) :
    ContDiffOn ℂ 1 (fun z => (frameAt P b₀).matrix ((baseChartAt P b₀).symm z) (R.embed x))
      (baseChartAt P b₀).target := by
  let _i := a.charts
  have _j := a.manifold
  have h : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 ((frameAt P b₀).matrix ∘ (baseChartAt P b₀).symm)
      (baseChartAt P b₀).target :=
    ((frameAt P b₀).holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 _ _).comp
      (contMDiffOn_symm_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P b₀))
      fun z hz => baseChartAt_source_subset P b₀ ((baseChartAt P b₀).map_target hz)
  exact (contMDiffOn_iff_contDiffOn.1 h).clm_apply contDiffOn_const

/-- Translation by a constant vector of `V` is holomorphic for the period structure. -/
theorem translation_hol (x : V) :
    Hol (vectorAtlas P).charts (vectorAtlas P).charts (fun p : B × V => (p.1, p.2 + x)) := by
  let _c := (vectorAtlas P).charts
  intro p
  refine ComplexManifold.contMDiffAt_of_chartRep (continuousAt_fst.prodMk (continuousAt_snd.add continuousAt_const)) ?_
  set e := baseChartAt P p.1
  set Q := frameAt P p.1
  have hU : IsOpen (e.target ×ˢ (univ : Set F)) := e.open_target.prod isOpen_univ
  have hmem : chartAt (E × F) p p ∈ e.target ×ˢ (univ : Set F) :=
    ⟨e.map_source (mem_baseChartAt_source P p.1), trivial⟩
  have hg := frameAt_constant_contDiffOn P p.1 x
  have hrep : ContDiffAt ℂ 1 (fun q : E × F => (q.1, q.2 + Q.matrix (e.symm q.1) (R.embed x)))
      (chartAt (E × F) p p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add
      ((hg.contDiffAt (e.open_target.mem_nhds hmem.1)).comp _ contDiffAt_fst))
  refine hrep.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hmem] with q hq
  have hq₁ : q.1 ∈ e.target := hq.1
  have hb : e.symm q.1 ∈ Q.domain := baseChartAt_source_subset P p.1 (e.map_target hq₁)
  show periodChart P Q e (baseChartAt_source_subset P p.1)
      (((periodChart P Q e (baseChartAt_source_subset P p.1)).symm q).1,
        ((periodChart P Q e (baseChartAt_source_subset P p.1)).symm q).2 + x) = _
  rw [show q = (q.1, q.2) from rfl, periodChart_symm_apply P Q e _ q.1 hq₁ q.2, periodChart_apply,
    e.right_inv hq₁, map_add, map_add, ← frameRealEquiv_apply P Q _ hb,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Translations `(b, y) ↦ (b, y ± x)` by a constant vector are holomorphic for the period
structure. -/
theorem constant_translation (x : V) :
    Hol (vectorAtlas P).charts (vectorAtlas P).charts (fun p : B × V => (p.1,p.2+x)) ∧
    Hol (vectorAtlas P).charts (vectorAtlas P).charts (fun p : B × V => (p.1,p.2-x)) := by
  refine ⟨translation_hol P x, ?_⟩
  have h := translation_hol P (-x)
  simpa only [← sub_eq_add_neg] using h

/-- The coordinate of a sum of vectors of `V` in a quotient frame is the sum of the
coordinates. -/
theorem constant_translation_coordinates (Q : QuotientFrame P) (b : B) (x t : V) :
    Q.matrix b (R.embed (x+t)) = Q.matrix b (R.embed x) + Q.matrix b (R.embed t) := by
  rw [map_add, map_add]

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- The coordinate of a constant vector of `V` in a quotient frame is holomorphic on the domain
of the frame. -/
theorem constant_section_coordinates (Q : QuotientFrame P) (x : V) :
    HolOn a.charts (inferInstance : ChartedSpace F F)
      (fun b => Q.matrix b (R.embed x)) Q.domain := by
  let _i := a.charts
  exact (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).clm_apply
    contMDiffOn_const

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B) (R : RealForm V W)
include fdE fdV fdW fdF

/-- The fibre complex structure depends only on the plane. -/
theorem fibreAtlas_id_hol (P P' : HolomorphicPeriodFamily F a R) (b : B)
    (h : P.plane b = P'.plane b) : Hol (fibreAtlas P b).charts (fibreAtlas P' b).charts id := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let φ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let φ' := frameRealEquiv P' (frameAt P' b) b (mem_frameAt_domain P' b)
  let L : F →L[ℝ] F := φ'.toContinuousLinearMap.comp φ.symm.toContinuousLinearMap
  have hJ : fibreJ P b = fibreJ P' b := by
    have hsub : (⟨P.plane b, P.transverse b⟩ : {Q : Submodule ℂ W // IsCompl Q (conjugate R Q)}) =
        ⟨P'.plane b, P'.transverse b⟩ := Subtype.ext h
    unfold fibreJ
    rw [hsub]
  have hLI : ∀ w, L (Complex.I • w) = Complex.I • L w := by
    intro w
    obtain ⟨v, rfl⟩ := φ.surjective w
    have h1 : Complex.I • φ v = φ (fibreJ P b v) := by
      rw [frameRealEquiv_apply, frameRealEquiv_apply,
        QuotientFrame.matrix_embed_fibreJ _ (mem_frameAt_domain P b)]
    show φ' (φ.symm (Complex.I • φ v)) = Complex.I • φ' (φ.symm (φ v))
    rw [h1, φ.symm_apply_apply, φ.symm_apply_apply, hJ, frameRealEquiv_apply,
      frameRealEquiv_apply, QuotientFrame.matrix_embed_fibreJ _ (mem_frameAt_domain P' b)]
  have hc : ContDiffOn ℂ 1 L univ := by
    have hd : Differentiable ℂ (L : F → F) := fun x =>
      differentiableAt_complex_of_I L.differentiableAt fun w => by
        rw [L.fderiv]
        exact hLI w
    have hconst : ∀ x, fderiv ℂ (L : F → F) x = fderiv ℂ (L : F → F) 0 := fun x => by
      ext w
      have h1 := congrArg (fun T : F →L[ℝ] F => T w) ((hd x).fderiv_restrictScalars ℝ)
      have h2 := congrArg (fun T : F →L[ℝ] F => T w) ((hd 0).fderiv_restrictScalars ℝ)
      simp only [ContinuousLinearMap.coe_restrictScalars', L.fderiv] at h1 h2
      exact h1.symm.trans h2
    have hcont : Continuous (fderiv ℂ (L : F → F)) := by
      rw [show fderiv ℂ (L : F → F) = fun _ => fderiv ℂ (L : F → F) 0 from funext hconst]
      exact continuous_const
    exact (contDiff_one_iff_fderiv.2 ⟨hd, hcont⟩).contDiffOn
  intro x
  refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts V _
    (fibreAtlas P' b).charts 1 id x continuousAt_id ?_
  have heq : ((@chartAt F _ V _ (fibreAtlas P' b).charts (id x)) ∘ id ∘
      (@chartAt F _ V _ (fibreAtlas P b).charts x).symm) = L := by
    funext w
    rfl
  rw [heq]
  exact hc.contDiffAt Filter.univ_mem

/-- The complex structure of the vector family depends only on the planes. -/
theorem period_choice_independent (P P' : HolomorphicPeriodFamily F a R)
    (h : ∀ b, P.plane b = P'.plane b) :
    Hol (vectorAtlas P).charts (vectorAtlas P').charts id ∧
    Hol (vectorAtlas P').charts (vectorAtlas P).charts id := by
  have hf : ∀ b, Hol (fibreAtlas P b).charts (vectorAtlas P').charts (fun x => (b,x)) := fun b =>
    @ContMDiff.comp ℂ _ F _ _ F _ 𝓘(ℂ, F) V _ F _ _ F _ 𝓘(ℂ, F) V _ (E × F) _ _ (E × F) _
      𝓘(ℂ, E × F) (B × V) _ (fibreAtlas P b).charts (fibreAtlas P' b).charts
      (vectorAtlas P').charts id 1 (fun x => (b, x)) ((vector_sections_fibres P').2 b)
      (fibreAtlas_id_hol a R P P' b (h b))
  obtain ⟨h1, h2⟩ := vectorAtlas_unique P (vectorAtlas P') (vectorAtlas_real_compatible P')
    hf (vector_sections_fibres P').1
  exact ⟨h2, h1⟩

end

end ComplexGeometry

end

/-! ### Analytic continuation of holomorphic maps -/

noncomputable section

open Set Function Topology Manifold

namespace RealizationFunctor

namespace PeriodRealization

open ComplexGeometry

/-- A complex differentiable map on a ball vanishing near one point of the ball vanishes on the
ball: along the complex line through that point and any other point it is a holomorphic function
of one variable on a star-shaped domain. -/
private theorem eqOn_ball_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : E → F} {c p : E} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball c r)) (hp : p ∈ Metric.ball c r)
    (h0 : f =ᶠ[𝓝 p] 0) : EqOn f 0 (Metric.ball c r) := by
  intro x hx
  let ℓ : ℂ → E := fun t => p + t • (x - p)
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  set S : Set ℂ := ℓ ⁻¹' Metric.ball c r with hS
  have hSo : IsOpen S := Metric.isOpen_ball.preimage hℓ
  have h0S : (0 : ℂ) ∈ S := by simpa [S, ℓ] using hp
  have h1S : (1 : ℂ) ∈ S := by simpa [S, ℓ] using hx
  have hstar : StarConvex ℝ (0 : ℂ) S := by
    intro t ht a b ha hb hab
    change p + (a • (0 : ℂ) + b • t) • (x - p) ∈ Metric.ball c r
    have hconv := (convex_ball c r) hp ht ha hb hab
    have e1 : (a • (0 : ℂ) + b • t) = (b : ℂ) * t := by simp [Complex.real_smul]
    have : p + (a • (0 : ℂ) + b • t) • (x - p) = a • p + b • (p + t • (x - p)) := by
      rw [e1, smul_add, ← Complex.coe_smul b (t • (x - p)), smul_smul, ← add_assoc, ← add_smul,
        hab, one_smul]
    rw [this]
    exact hconv
  have hconn : IsPreconnected S := (hstar.isPathConnected h0S).isConnected.isPreconnected
  have hφ : DifferentiableOn ℂ (f ∘ ℓ) S := by
    refine hf.comp ?_ (fun t ht => ht)
    exact ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
  have han := hφ.analyticOnNhd hSo
  have hev : (f ∘ ℓ) =ᶠ[𝓝 (0:ℂ)] 0 := by
    have ht : Filter.Tendsto ℓ (𝓝 0) (𝓝 p) := by
      have := hℓ.tendsto 0
      simpa [ℓ] using this
    exact ht.eventually h0
  have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn h0S hev h1S
  simp only [Function.comp_apply, Pi.zero_apply, ℓ, one_smul, add_sub_cancel] at this
  exact this

/-- Two holomorphic maps of a connected complex manifold into a Hausdorff one that agree on a
nonempty open set agree everywhere. -/
theorem continuation_unique
    {d e : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [ConnectedSpace M] [T2Space N]
    (a : Atlas (Fin d → ℂ) M) (b : Atlas (Fin e → ℂ) N)
    (f g : M → N) (hf : Hol a.charts b.charts f) (hg : Hol a.charts b.charts g)
    (U : Set M) (hU : IsOpen U) (hne : U.Nonempty) (heq : Set.EqOn f g U) : f = g := by
  letI := a.charts
  letI := b.charts
  haveI := a.manifold
  haveI := b.manifold
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  set A : Set M := {x | f =ᶠ[𝓝 x] g} with hA
  have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx => hx.eventually_nhds
  have hAne : A.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨u, Filter.eventuallyEq_of_mem (hU.mem_nhds hu) heq⟩
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hfx : f x = g x := by
      have hsub : A ⊆ {y | f y = g y} := fun y hy => hy.eq_of_nhds
      exact (closure_minimal hsub (isClosed_eq hfc hgc)) hx
    set φ := chartAt (Fin d → ℂ) x
    set ψ := chartAt (Fin e → ℂ) (f x)
    set O : Set M := φ.source ∩ f ⁻¹' ψ.source ∩ g ⁻¹' ψ.source with hO
    have hOo : IsOpen O := (φ.open_source.inter (ψ.open_source.preimage hfc)).inter
      (ψ.open_source.preimage hgc)
    have hxO : x ∈ O := ⟨⟨mem_chart_source _ x, mem_chart_source _ (f x)⟩,
      by rw [Set.mem_preimage, ← hfx]; exact mem_chart_source _ (f x)⟩
    have hT : IsOpen (φ.target ∩ φ.symm ⁻¹' O) := φ.isOpen_inter_preimage_symm hOo
    have hxT : φ x ∈ φ.target ∩ φ.symm ⁻¹' O := by
      refine ⟨φ.map_source (mem_chart_source _ x), ?_⟩
      rw [Set.mem_preimage, φ.left_inv (mem_chart_source _ x)]
      exact hxO
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (φ x) hxT
    have hOsub : O ⊆ φ.source := fun y hy => hy.1.1
    have hfO : MapsTo f O ψ.source := fun y hy => hy.1.2
    have hgO : MapsTo g O ψ.source := fun y hy => hy.2
    have hF := (contMDiffOn_iff_of_subset_source (x := x) (y := f x) hOsub hfO).mp
      (hf.contMDiffOn (s := O))
    have hG := (contMDiffOn_iff_of_subset_source (x := x) (y := f x) hOsub hgO).mp
      (hg.contMDiffOn (s := O))
    have himage : Metric.ball (φ x) r ⊆ extChartAt 𝓘(ℂ, Fin d → ℂ) x '' O := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := hball hw
      refine ⟨φ.symm w, hw2, ?_⟩
      simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_id]
      exact φ.right_inv hw1
    have hFd : DifferentiableOn ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) (f x) ∘ f ∘
        (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm) (Metric.ball (φ x) r) :=
      (hF.2.differentiableOn one_ne_zero).mono himage
    have hGd : DifferentiableOn ℂ (extChartAt 𝓘(ℂ, Fin e → ℂ) (f x) ∘ g ∘
        (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm) (Metric.ball (φ x) r) :=
      (hG.2.differentiableOn one_ne_zero).mono himage
    -- a point of `A` in the chart ball
    have hnhd : φ.symm '' Metric.ball (φ x) r ∈ 𝓝 x := by
      have h1 : φ.symm '' Metric.ball (φ x) r = φ.source ∩ φ ⁻¹' Metric.ball (φ x) r := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwT := (hball hw).1
          exact ⟨φ.map_target hwT, by rw [Set.mem_preimage, φ.right_inv hwT]; exact hw⟩
        · rintro ⟨hy1, hy2⟩
          exact ⟨φ y, hy2, φ.left_inv hy1⟩
      rw [h1]
      exact (φ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
        ⟨mem_chart_source _ x, Metric.mem_ball_self hr⟩
    obtain ⟨y, hyN, hyA⟩ := mem_closure_iff_nhds.mp hx _ hnhd
    obtain ⟨w₀, hw₀, rfl⟩ := hyN
    have hw₀T := (hball hw₀).1
    have hext : ∀ (h : M → N) (w : Fin d → ℂ),
        (extChartAt 𝓘(ℂ, Fin e → ℂ) (f x) ∘ h ∘ (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm) w =
          ψ (h (φ.symm w)) := by
      intro h w
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, Function.comp_apply]
      rfl
    have hev : (extChartAt 𝓘(ℂ, Fin e → ℂ) (f x) ∘ f ∘ (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm -
        extChartAt 𝓘(ℂ, Fin e → ℂ) (f x) ∘ g ∘ (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm) =ᶠ[𝓝 w₀] 0 := by
      have hc : ContinuousAt φ.symm w₀ := φ.continuousAt_symm hw₀T
      filter_upwards [hc.eventually hyA] with w hw
      rw [Pi.sub_apply, hext, hext, Pi.zero_apply, hw, sub_self]
    have hzero := eqOn_ball_zero (hFd.sub hGd) hw₀ hev
    refine Filter.eventuallyEq_of_mem hnhd ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hzero hw
    rw [Pi.sub_apply, hext, hext, Pi.zero_apply, sub_eq_zero] at h1
    have hwO := (hball hw).2
    exact ψ.injOn (hfO hwO) (hgO hwO) h1
  have hAuniv : A = Set.univ :=
    (isClopen_iff.mp ⟨hAc, hAo⟩).resolve_left hAne.ne_empty
  funext x
  have hx : x ∈ A := hAuniv ▸ Set.mem_univ x
  exact hx.eq_of_nhds

end PeriodRealization

end RealizationFunctor
