/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFamily

/-!
# Holomorphic affine terms

A map `t : B → V'` is a holomorphic affine section along `h : B → B'` when its coordinates
`b ↦ L'_{h b} t(b)` in every quotient frame of the target family are holomorphic
(`HolomorphicAffineSection`). Constant maps are such sections (`affineSection_constant`), such
sections are real smooth (`affineSection_smooth`), and a real smooth map is one exactly when its
real differential sends `i` to the fibre complex structure `J'_{h b}`
(`affineSection_iff_differential`). It suffices to test frames covering the image
(`affineSection_frame_independent`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- A real `C^1` map on an open set whose real derivative commutes with multiplication by `i` is
complex `C^1` there. -/
theorem contDiffOn_complex_of_real {f : X → Y} {U : Set X} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U)
    (hI : ∀ x ∈ U, ∀ w, fderiv ℝ f x (Complex.I • w) = Complex.I • fderiv ℝ f x w) :
    ContDiffOn ℂ 1 f U := by
  have hdiff : DifferentiableOn ℂ f U := fun x hx =>
    (differentiableAt_complex_of_I ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
      (hI x hx)).differentiableWithinAt
  have hcont : ContinuousOn (fderiv ℂ f) U := by
    have h₁ := hf.continuousOn_fderiv_of_isOpen hU le_rfl
    have heq : EqOn (fderiv ℝ f) (fun x => (fderiv ℂ f x).restrictScalars ℝ) U :=
      fun x hx => ((hdiff x hx).differentiableAt (hU.mem_nhds hx)).fderiv_restrictScalars ℝ
    exact ((ContinuousLinearMap.restrictScalarsIsometry ℂ X Y ℝ ℝ).isometry.isEmbedding.isInducing.continuousOn_iff).2
      (h₁.congr heq.symm)
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨hdiff, by simp, contDiffOn_zero.2 hcont⟩

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
variable {V' : Type w} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
variable {W' : Type uW} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
variable {F' : Type uF} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
variable {a : Atlas E B} {a' : Atlas E' B'} {R : RealForm V W} {R' : RealForm V' W'}
variable (P : HolomorphicPeriodFamily F a R) (P' : HolomorphicPeriodFamily F' a' R')
include fdE fdV fdW fdF

/-- `t : B → V'` is a holomorphic affine section along `h` when its coordinates in every
quotient frame of the target family are holomorphic. -/
def HolomorphicAffineSection (h : B → B') (t : B → V') : Prop :=
  ∀ Q : QuotientFrame P', HolOn a.charts (inferInstance : ChartedSpace F' F')
    (fun b => Q.matrix (h b) (R'.embed (t b))) (h ⁻¹' Q.domain)

/-- Constant maps are holomorphic affine sections. -/
theorem affineSection_constant (h : B → B') (hh : Hol a.charts a'.charts h) (t : V') :
    HolomorphicAffineSection (a := a) P' h (fun _ => t) := by
  intro Q
  let _i := a.charts
  let _i' := a'.charts
  have hQ : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, W' →L[ℂ] F') 1 Q.matrix Q.domain := Q.holomorphic
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  exact (hQ.clm_apply contMDiffOn_const).comp hh'.contMDiffOn fun b hb => hb

omit fdV fdW fdF in
/-- The real chart representation of a real smooth map into a vector space is smooth on the
chart target. -/
theorem real_chartRep_of_smooth {t : B → V'} (ht : Smooth a.charts (inferInstance : ChartedSpace V' V') t)
    (b : B) : letI := a.charts
    ∀ z ∈ (chartAt E b).target, ContDiffAt ℝ ∞ (t ∘ (chartAt E b).symm) z := by
  let _i := a.charts
  have _ja : IsManifold 𝓘(ℂ, E) 1 B := a.manifold
  have _j : IsManifold 𝓘(ℝ, E) ∞ B := ComplexManifold.induced_real_isManifold
  intro z hz
  have hx : (chartAt E b).symm z ∈ (chartAt E b).source := (chartAt E b).map_target hz
  have ht' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ t := ht
  have h := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (chart_mem_atlas E b)) (IsManifold.subset_maximalAtlas (chart_mem_atlas V' (t ((chartAt E b).symm z))))
    hx (mem_chart_source V' _)).1 (ht' ((chartAt E b).symm z))
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply] at h
  rw [(chartAt E b).right_inv hz] at h
  exact h.2

omit fdV fdW fdF in
/-- The real differential of a smooth map into a vector space, read in the preferred chart. -/
theorem mfderiv_eq_chartRep {t : B → V'}
    (ht : Smooth a.charts (inferInstance : ChartedSpace V' V') t) (b : B) :
    letI := a.charts
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V') t b = fderiv ℝ (t ∘ (chartAt E b).symm) (chartAt E b b) := by
  let _i := a.charts
  have _ja : IsManifold 𝓘(ℂ, E) 1 B := a.manifold
  have _j : IsManifold 𝓘(ℝ, E) ∞ B := ComplexManifold.induced_real_isManifold
  have ht' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ t := ht
  rw [(ht' b).mdifferentiableAt (by simp)|>.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    fderivWithin_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
  rfl

omit fdV fdW fdF in
/-- The real derivative of `z ↦ M z (embed (T z))` for a holomorphic family `M` of
complex-linear maps: it commutes with `i` exactly when `M z ∘ embed ∘ (derivative of T)` does. -/
theorem fderiv_frame_apply {M : E → (W' →L[ℂ] F')} {T : E → V'} {z : E}
    (hM : DifferentiableAt ℂ M z) (hT : DifferentiableAt ℝ T z) :
    DifferentiableAt ℝ (fun y => M y (R'.embed (T y))) z ∧
    ∀ v, fderiv ℝ (fun y => M y (R'.embed (T y))) z (Complex.I • v) -
        Complex.I • fderiv ℝ (fun y => M y (R'.embed (T y))) z v =
      M z (R'.embed (fderiv ℝ T z (Complex.I • v))) -
        Complex.I • M z (R'.embed (fderiv ℝ T z v)) := by
  have hMR : HasFDerivAt (fun y => restrictEmbed (F := F') R' (M y))
      ((restrictEmbed (F := F') R').comp ((fderiv ℂ M z).restrictScalars ℝ)) z :=
    (restrictEmbed (F := F') R').hasFDerivAt.comp z (hM.hasFDerivAt.restrictScalars ℝ)
  have hG : HasFDerivAt (fun y => M y (R'.embed (T y)))
      (((restrictEmbed (F := F') R') (M z)).comp (fderiv ℝ T z) +
        ((restrictEmbed (F := F') R').comp ((fderiv ℂ M z).restrictScalars ℝ)).flip (T z)) z :=
    hMR.clm_apply hT.hasFDerivAt
  refine ⟨hG.differentiableAt, fun v => ?_⟩
  rw [hG.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_restrictScalars', map_smul,
    restrictEmbed_apply, ContinuousLinearMap.smul_apply, smul_add]
  show (M z) (R'.embed (fderiv ℝ T z (Complex.I • v))) +
      (Complex.I • (fderiv ℂ M z v)) (R'.embed (T z)) -
      (Complex.I • (M z) (R'.embed (fderiv ℝ T z v)) +
        Complex.I • (fderiv ℂ M z v) (R'.embed (T z))) = _
  rw [ContinuousLinearMap.smul_apply]
  abel

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
variable {V' : Type w} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
variable {W' : Type uW} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
variable {F' : Type uF} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
variable {a : Atlas E B} {a' : Atlas E' B'} {R : RealForm V W} {R' : RealForm V' W'}
variable (P : HolomorphicPeriodFamily F a R) (P' : HolomorphicPeriodFamily F' a' R')
include fdE fdV fdW fdF

omit fdV fdW fdF in
/-- The coordinate map of a quotient frame along `h`, read through a chart of `B`, is
holomorphic where defined. -/
theorem frame_comp_contDiffOn (h : B → B') (hh : Hol a.charts a'.charts h)
    (Q : QuotientFrame P') (b : B) :
    letI := a.charts
    ContDiffOn ℂ 1 (fun z => Q.matrix (h ((chartAt E b).symm z)))
      ((chartAt E b).target ∩ (chartAt E b).symm ⁻¹' (h ⁻¹' Q.domain)) := by
  let _i := a.charts
  have _j := a.manifold
  let _i' := a'.charts
  have hQ : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, W' →L[ℂ] F') 1 Q.matrix Q.domain := Q.holomorphic
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W' →L[ℂ] F') 1 (Q.matrix ∘ h ∘ (chartAt E b).symm)
      ((chartAt E b).target ∩ (chartAt E b).symm ⁻¹' (h ⁻¹' Q.domain)) :=
    (hQ.comp hh'.contMDiffOn (fun _ hz => hz)).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas
        (StructureGroupoid.chart_mem_maximalAtlas _ b)).mono inter_subset_left)
      inter_subset_right
  exact contMDiffOn_iff_contDiffOn.1 h₁

omit fdV fdW fdF in
theorem chart_preimage_isOpen (h : B → B') (hh : Hol a.charts a'.charts h)
    (Q : QuotientFrame P') (b : B) :
    letI := a.charts
    IsOpen ((chartAt E b).target ∩ (chartAt E b).symm ⁻¹' (h ⁻¹' Q.domain)) := by
  let _i := a.charts
  let _i' := a'.charts
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  exact (chartAt E b).isOpen_inter_preimage_symm (Q.domain.2.preimage hh'.continuous)

/-- A holomorphic affine section is real smooth. -/
theorem affineSection_smooth (h : B → B') (hh : Hol a.charts a'.charts h) (t : B → V')
    (ht : HolomorphicAffineSection (a := a) P' h t) :
    Smooth a.charts (inferInstance : ChartedSpace V' V') t := by
  let _i := a.charts
  have _j := a.manifold
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  show ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ t
  intro b₀
  let Q := frameAt P' (h b₀)
  set e := chartAt E b₀ with he
  let O := e.target ∩ e.symm ⁻¹' (h ⁻¹' Q.domain)
  have hO : IsOpen O := chart_preimage_isOpen P' h hh Q b₀
  have hb₀ : e b₀ ∈ O := by
    refine ⟨e.map_source (mem_chart_source E b₀), ?_⟩
    show h (e.symm (e b₀)) ∈ Q.domain
    rw [e.left_inv (mem_chart_source E b₀)]
    exact mem_frameAt_domain P' (h b₀)
  have hM := frame_comp_contDiffOn P' h hh Q b₀
  have hT : ContDiffOn ℝ ∞ (fun z => frameRealMap P' Q (h (e.symm z))) O :=
    (restrictEmbed (F := F') R').contDiff.comp_contDiffOn
      ((ComplexManifold.contDiffOn_infty_of_one hO hM).restrict_scalars ℝ)
  have hg : ContDiffOn ℝ ∞ (fun z => Q.matrix (h (e.symm z)) (R'.embed (t (e.symm z)))) O := by
    have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1
        ((fun b => Q.matrix (h b) (R'.embed (t b))) ∘ e.symm) O :=
      ((ht Q : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 _ _)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas
          (StructureGroupoid.chart_mem_maximalAtlas _ b₀)).mono inter_subset_left)
        inter_subset_right
    exact contDiffOn_real_of_contMDiffOn hO h₁
  have hinv : ContDiffOn ℝ ∞ (fun z => (frameRealMap P' Q (h (e.symm z))).inverse) O :=
    fun z hz => by
      have h₁ := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (frameRealEquiv P' Q _ hz.2)
      rw [coe_frameRealEquiv] at h₁
      exact ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse)
        (f := fun z => frameRealMap P' Q (h (e.symm z))) z h₁ (hT z hz)
  have hrep : ContDiffOn ℝ ∞ (t ∘ e.symm) O := by
    refine (hinv.clm_apply hg).congr fun z hz => ?_
    show t (e.symm z) = (frameRealMap P' Q (h (e.symm z))).inverse
      (Q.matrix (h (e.symm z)) (R'.embed (t (e.symm z))))
    rw [inverse_frameRealMap P' Q _ hz.2, ContinuousLinearEquiv.coe_coe,
      ← frameRealEquiv_apply P' Q _ hz.2, ContinuousLinearEquiv.symm_apply_apply]
  have hrepA := hrep.contDiffAt (hO.mem_nhds hb₀)
  refine ComplexManifold.real_contMDiffAt_of_chartRep ?_ hrepA
  have hc : ContinuousAt ((t ∘ e.symm) ∘ e) b₀ :=
    ContinuousAt.comp (f := e) hrepA.continuousAt (e.continuousAt (mem_chart_source E b₀))
  refine hc.congr ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source E b₀)] with b hb
  simp only [Function.comp_apply, e.left_inv hb]

omit fdV fdW fdF in
/-- The `J`-linearity of the real differential of a smooth map passes between charts. -/
theorem chartRep_split_change {t : B → V'}
    (ht : Smooth a.charts (inferInstance : ChartedSpace V' V') t) (J : V' → V')
    (b b' : B) (hb' : b' ∈ (@chartAt E _ B _ a.charts b).source)
    (h' : ∀ v, fderiv ℝ (t ∘ (@chartAt E _ B _ a.charts b').symm)
        (@chartAt E _ B _ a.charts b' b') (Complex.I • v) =
      J (fderiv ℝ (t ∘ (@chartAt E _ B _ a.charts b').symm) (@chartAt E _ B _ a.charts b' b') v))
    (v : E) :
    fderiv ℝ (t ∘ (@chartAt E _ B _ a.charts b).symm) (@chartAt E _ B _ a.charts b b')
        (Complex.I • v) =
      J (fderiv ℝ (t ∘ (@chartAt E _ B _ a.charts b).symm) (@chartAt E _ B _ a.charts b b') v) := by
  let _i := a.charts
  have _j := a.manifold
  set e := chartAt E b
  set e' := chartAt E b'
  have hz : e b' ∈ (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨e.map_source hb', ?_⟩
    show e.symm (e b') ∈ e'.source
    rw [e.left_inv hb']
    exact mem_chart_source E b'
  have hτ : ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source :=
    (ComplexManifold.mem_contDiffGroupoid_iff.1
      ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible_of_mem_maximalAtlas
        (StructureGroupoid.chart_mem_maximalAtlas _ b)
        (StructureGroupoid.chart_mem_maximalAtlas _ b'))).1
  have hτd : DifferentiableAt ℂ (e.symm.trans e') (e b') :=
    ((hτ.contDiffAt ((e.symm.trans e').open_source.mem_nhds hz)).differentiableAt one_ne_zero)
  have hτz : (e.symm.trans e') (e b') = e' b' := by
    show e' (e.symm (e b')) = e' b'
    rw [e.left_inv hb']
  have hT' : DifferentiableAt ℝ (t ∘ e'.symm) ((e.symm.trans e') (e b')) := by
    rw [hτz]
    exact (real_chartRep_of_smooth ht b' _ (e'.map_source (mem_chart_source E b'))).differentiableAt
      (by simp)
  have heq : (t ∘ e.symm) =ᶠ[𝓝 (e b')] (t ∘ e'.symm) ∘ (e.symm.trans e') := by
    filter_upwards [(e.symm.trans e').open_source.mem_nhds hz] with z hzs
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hzs
    show t (e.symm z) = t (e'.symm (e' (e.symm z)))
    rw [e'.left_inv hzs.2]
  have hd : fderiv ℝ (t ∘ e.symm) (e b') =
      (fderiv ℝ (t ∘ e'.symm) (e' b')).comp
        ((fderiv ℂ (e.symm.trans e') (e b')).restrictScalars ℝ) := by
    rw [heq.fderiv_eq, ← hτz]
    exact (hT'.hasFDerivAt.comp (e b') (hτd.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, h']

/-- A real smooth map is a holomorphic affine section exactly when its real differential
sends `i` to the fibre complex structure. -/
theorem affineSection_iff_differential (h : B → B') (hh : Hol a.charts a'.charts h)
    (t : B → V') (ht : Smooth a.charts (inferInstance : ChartedSpace V' V') t) :
    HolomorphicAffineSection (a := a) P' h t ↔
      (letI := a.charts; ∀ (b : B) (v : E),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V') t b (Complex.I • v) =
          fibreJ P' (h b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V') t b v)) := by
  let _i := a.charts
  have _j := a.manifold
  let _i' := a'.charts
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  -- the key computation in a chart around `b` at a point `z = e b'`
  have key : ∀ (Q : QuotientFrame P') (b b' : B) (hb' : b' ∈ (chartAt E b).source)
      (hbQ : h b' ∈ Q.domain) (v : E),
        fderiv ℝ (fun z => Q.matrix (h ((chartAt E b).symm z))
            (R'.embed (t ((chartAt E b).symm z)))) (chartAt E b b') (Complex.I • v) -
          Complex.I • fderiv ℝ (fun z => Q.matrix (h ((chartAt E b).symm z))
            (R'.embed (t ((chartAt E b).symm z)))) (chartAt E b b') v =
        frameRealEquiv P' Q (h b') hbQ (fderiv ℝ (t ∘ (chartAt E b).symm) (chartAt E b b')
            (Complex.I • v) -
          fibreJ P' (h b') (fderiv ℝ (t ∘ (chartAt E b).symm) (chartAt E b b') v)) := by
    intro Q b b' hb' hbQ v
    have hz : chartAt E b b' ∈ (chartAt E b).target ∩ (chartAt E b).symm ⁻¹' (h ⁻¹' Q.domain) := by
      refine ⟨(chartAt E b).map_source hb', ?_⟩
      show h ((chartAt E b).symm (chartAt E b b')) ∈ Q.domain
      rw [(chartAt E b).left_inv hb']
      exact hbQ
    have hM : DifferentiableAt ℂ (fun z => Q.matrix (h ((chartAt E b).symm z))) (chartAt E b b') :=
      ((frame_comp_contDiffOn P' h hh Q b).contDiffAt
        ((chart_preimage_isOpen P' h hh Q b).mem_nhds hz)).differentiableAt one_ne_zero
    have hT : DifferentiableAt ℝ (t ∘ (chartAt E b).symm) (chartAt E b b') :=
      (real_chartRep_of_smooth ht b _ hz.1).differentiableAt (by simp)
    have hfa := (fderiv_frame_apply (R' := R') hM hT).2 v
    simp only [Function.comp_apply] at hfa
    rw [hfa, (chartAt E b).left_inv hb', map_sub,
      frameRealEquiv_apply, frameRealEquiv_apply, ← Q.matrix_embed_fibreJ hbQ]
  constructor
  · intro hA b v
    let Q := frameAt P' (h b)
    have hbQ : h b ∈ Q.domain := mem_frameAt_domain P' (h b)
    have hU : IsOpen (h ⁻¹' (Q.domain : Set B')) := Q.domain.2.preimage hh'.continuous
    have hgA : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F') 1
        (fun b => Q.matrix (h b) (R'.embed (t b))) b :=
      (hA Q : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 _ _).contMDiffAt (hU.mem_nhds hbQ)
    have hG : DifferentiableAt ℂ (fun z => Q.matrix (h ((chartAt E b).symm z))
        (R'.embed (t ((chartAt E b).symm z)))) (chartAt E b b) :=
      (contDiffAt_chartRep_of_contMDiffAt_hol hgA).differentiableAt one_ne_zero
    have hI : fderiv ℝ (fun z => Q.matrix (h ((chartAt E b).symm z))
          (R'.embed (t ((chartAt E b).symm z)))) (chartAt E b b) (Complex.I • v) -
        Complex.I • fderiv ℝ (fun z => Q.matrix (h ((chartAt E b).symm z))
          (R'.embed (t ((chartAt E b).symm z)))) (chartAt E b b) v = 0 := by
      rw [hG.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', map_smul,
        sub_self]
    rw [key Q b b (mem_chart_source E b) hbQ v, ContinuousLinearEquiv.map_eq_zero_iff] at hI
    rw [mfderiv_eq_chartRep ht b]
    exact sub_eq_zero.1 hI
  · intro hA Q
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 (fun b => Q.matrix (h b) (R'.embed (t b))) _
    intro b hbQ
    refine ContMDiffAt.contMDiffWithinAt (ComplexManifold.contMDiffAt_of_chartRep ?_ ?_)
    · have hQc : ContinuousAt Q.matrix (h b) :=
        (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, W' →L[ℂ] F') 1 _ _).continuousOn.continuousAt
          (Q.domain.2.mem_nhds hbQ)
      have htc : Continuous t := (ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ t).continuous
      exact (hQc.comp hh'.continuous.continuousAt).clm_apply
        (R'.embed.continuous.continuousAt.comp htc.continuousAt)
    · set e := chartAt E b
      let O := e.target ∩ e.symm ⁻¹' (h ⁻¹' Q.domain)
      have hO : IsOpen O := chart_preimage_isOpen P' h hh Q b
      have hbO : e b ∈ O := by
        refine ⟨e.map_source (mem_chart_source E b), ?_⟩
        show h (e.symm (e b)) ∈ Q.domain
        rw [e.left_inv (mem_chart_source E b)]
        exact hbQ
      have hM := frame_comp_contDiffOn P' h hh Q b
      have hTs : ContDiffOn ℝ 1 (t ∘ e.symm) O := fun z hz =>
        ((real_chartRep_of_smooth ht b z hz.1).of_le (by exact_mod_cast le_top)).contDiffWithinAt
      have hGR : ContDiffOn ℝ 1 (fun z => Q.matrix (h (e.symm z)) (R'.embed (t (e.symm z)))) O :=
        ((restrictEmbed (F := F') R').contDiff.comp_contDiffOn
          ((hM.restrict_scalars ℝ).mono le_rfl)).clm_apply hTs
      have hC : ContDiffOn ℂ 1 (fun z => Q.matrix (h (e.symm z)) (R'.embed (t (e.symm z)))) O := by
        refine contDiffOn_complex_of_real hO hGR fun z hz w => ?_
        have hzs : e.symm z ∈ e.source := e.map_target hz.1
        have hz' : e (e.symm z) = z := e.right_inv hz.1
        have hchg := chartRep_split_change ht (fibreJ P' (h (e.symm z))) b (e.symm z) hzs
          (by
            intro v'
            have := hA (e.symm z) v'
            rw [mfderiv_eq_chartRep ht (e.symm z)] at this
            exact this) w
        have hk := key Q b (e.symm z) hzs hz.2 w
        rw [hz'] at hk hchg
        rw [hchg, sub_self, map_zero, sub_eq_zero] at hk
        exact hk
      exact hC.contDiffAt (hO.mem_nhds hbO)

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- It suffices to test the holomorphy of an affine section in frames covering the image. -/
theorem affineSection_frame_independent {J : Type u} (Q : J → QuotientFrame P)
    (h : B → B) (hh : Hol a.charts a.charts h) (t : B → V)
    (hc : ∀ b, ∃ j, h b ∈ (Q j).domain) :
    HolomorphicAffineSection (a := a) P h t ↔
      ∀ j, HolOn a.charts (inferInstance : ChartedSpace F F)
        (fun b => (Q j).matrix (h b) (R.embed (t b))) (h ⁻¹' (Q j).domain) := by
  refine ⟨fun hA j => hA (Q j), fun hA Q' => ?_⟩
  let _i := a.charts
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 h := hh
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 _ _
  refine contMDiffOn_of_locally_contMDiffOn fun b₀ hb₀ => ?_
  obtain ⟨j, hj⟩ := hc b₀
  obtain ⟨C, hC, hCb⟩ := frameChange_holomorphic P (Q j) Q'
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 C (((Q j).domain : Set B) ∩ Q'.domain) := hC
  have hAj : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1
      (fun b => (Q j).matrix (h b) (R.embed (t b))) (h ⁻¹' (Q j).domain) := hA j
  refine ⟨h ⁻¹' (((Q j).domain : Set B) ∩ Q'.domain),
    ((Q j).domain.2.inter Q'.domain.2).preimage hh'.continuous, ⟨hj, hb₀⟩, ?_⟩
  refine ((hC'.comp hh'.contMDiffOn (fun b hb => hb.2)).clm_apply
    (hAj.mono fun b hb => hb.2.1)).congr fun b hb => ?_
  show (Q'.matrix (h b)) (R.embed (t b)) = C (h b) ((Q j).matrix (h b) (R.embed (t b)))
  rw [hCb (h b) hb.2]
  exact (frameChange_apply P (Q j) Q' (h b) hb.2 _).symm

end

end ComplexGeometry

end
