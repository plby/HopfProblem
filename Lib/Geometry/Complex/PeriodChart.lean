/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFrame

/-!
# Explicit coordinate maps

Over a base chart `ζ` inside the domain of a quotient frame `L`, the map
`(b, x) ↦ (ζ b, L_b x)` on `B × V` is a chart with values in `E × F` (`periodChart`): the real
quotient map `V → W ⧸ P_b ≅ F` is a real-linear isomorphism (`frameRealEquiv`), so the inverse is
`(z, w) ↦ (ζ⁻¹ z, (L_{ζ⁻¹ z}|_V)⁻¹ w)` (`periodChart_symm_apply`). These charts are real smooth
with real smooth inverse for the real product structure on `B × V`
(`periodChart_real_smooth`): the base part is holomorphic, the fibre part is the inverse of a
holomorphically varying real-linear isomorphism. The transition between two such charts is
the base transition together with the frame change (`periodChart_transition`).

Normalized period coordinates (`normalized_frame_exists`): near any point there are a real
basis `e_a, f_a = J e_a` of `V` and a quotient frame `L_b : W → ℂⁿ` with `L_b e_a` the standard
basis, so that `L_b(Σ x_a e_a + Σ y_a f_a) = x + Z(b) y` for a holomorphic matrix `Z` with
`Z(b₀) = i`; its imaginary part is invertible, with the explicit real inverse of
`normalized_inverse`. Under a real change of basis `(x, y) = (a x' + b y', c x' + d y')` the
period matrix becomes `(a + Z c)⁻¹ (b + Z d)` and the coordinate `(a + Z c)⁻¹ w`
(`normalized_marking_coordinates`, `normalized_marking_frameChange`,
`normalized_marking_periodChart`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A holomorphic map on an open subset of a finite-dimensional space is real smooth there. -/
theorem contDiffOn_real_of_contMDiffOn {s : Set E} (hs : IsOpen s) {f : E → F}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f s) : ContDiffOn ℝ ∞ f s :=
  (ComplexManifold.contDiffOn_infty_of_one hs (contMDiffOn_iff_contDiffOn.1 hf)).restrict_scalars ℝ

end

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map which is continuous at `x` and whose representation in the preferred charts is real
smooth at the image of `x` is real smooth at `x`. -/
theorem contMDiffAt_real_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℝ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- The real product structure on `B × V`: the complex charts of `B` times the identity of
`V`. -/
def realProductCharts (a : Atlas E B) : ChartedSpace (E × V) (B × V) :=
  letI := a.charts
  prodChartedSpace E B V V

def frameRealEquiv (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : V ≃L[ℝ] F :=
  LinearEquiv.toContinuousLinearEquiv
    ((realQuotientEquiv R (P.plane b) (P.transverse b)).trans
      (LinearEquiv.restrictScalars ℝ
        ((Submodule.quotEquivOfEq _ _ (Q.kernel b hb).symm).trans
          ((Q.matrix b).toLinearMap.quotKerEquivOfSurjective (Q.surjective b hb)))))

theorem frameRealEquiv_apply (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) (x : V) :
    frameRealEquiv P Q b hb x = Q.matrix b (R.embed x) := by
  show ((realQuotientEquiv R (P.plane b) (P.transverse b)).trans
    (LinearEquiv.restrictScalars ℝ
      ((Submodule.quotEquivOfEq _ _ (Q.kernel b hb).symm).trans
        ((Q.matrix b).toLinearMap.quotKerEquivOfSurjective (Q.surjective b hb))))) x = _
  rw [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, LinearEquiv.trans_apply,
    realQuotientEquiv_apply, Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The real-linear map `V → F`, `x ↦ L_b(embed x)`, of a quotient frame at a point. -/
def frameRealMap (Q : QuotientFrame P) (b : B) : V →L[ℝ] F :=
  ((Q.matrix b).restrictScalars ℝ).comp R.embed

theorem frameRealMap_apply (Q : QuotientFrame P) (b : B) (x : V) :
    frameRealMap P Q b x = Q.matrix b (R.embed x) := rfl

theorem coe_frameRealEquiv (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) :
    (frameRealEquiv P Q b hb : V →L[ℝ] F) = frameRealMap P Q b :=
  ContinuousLinearMap.ext fun x => frameRealEquiv_apply P Q b hb x

theorem inverse_frameRealMap (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) :
    (frameRealMap P Q b).inverse = ((frameRealEquiv P Q b hb).symm : F →L[ℝ] V) := by
  rw [← coe_frameRealEquiv P Q b hb, ContinuousLinearMap.inverse_equiv]

/-- Restriction of a complex-linear map `W → F` to the real form, as a continuous linear
operation on the map. -/
def restrictEmbed (R : RealForm V W) : (W →L[ℂ] F) →L[ℝ] (V →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ V W F).flip R.embed).comp
    (ContinuousLinearMap.restrictScalarsL ℂ W F ℝ ℝ)

theorem restrictEmbed_apply (S : W →L[ℂ] F) :
    restrictEmbed (F := F) R S = (S.restrictScalars ℝ).comp R.embed := rfl

theorem frameRealMap_eq (Q : QuotientFrame P) (b : B) :
    frameRealMap P Q b = restrictEmbed R (Q.matrix b) := rfl

def periodChart (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : OpenPartialHomeomorph (B × V) (E × F) where
  toFun p := (e p.1, Q.matrix p.1 (R.embed p.2))
  invFun q := (e.symm q.1, (frameRealMap P Q (e.symm q.1)).inverse q.2)
  source := e.source ×ˢ univ
  target := e.target ×ˢ univ
  map_source' p hp := ⟨e.map_source hp.1, trivial⟩
  map_target' q hq := ⟨e.map_target hq.1, trivial⟩
  left_inv' p hp := by
    have hb : p.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he hp.1
    show (e.symm (e p.1), (frameRealMap P Q (e.symm (e p.1))).inverse
      (Q.matrix p.1 (R.embed p.2))) = p
    rw [e.left_inv hp.1, inverse_frameRealMap P Q _ hb, ContinuousLinearEquiv.coe_coe,
      ← frameRealEquiv_apply P Q _ hb, ContinuousLinearEquiv.symm_apply_apply]
  right_inv' q hq := by
    have hb : e.symm q.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he (e.map_target hq.1)
    show (e (e.symm q.1), Q.matrix (e.symm q.1)
      (R.embed ((frameRealMap P Q (e.symm q.1)).inverse q.2))) = q
    rw [inverse_frameRealMap P Q _ hb, ContinuousLinearEquiv.coe_coe,
      ← frameRealEquiv_apply P Q _ hb, ContinuousLinearEquiv.apply_symm_apply, e.right_inv hq.1]
  open_source := e.open_source.prod isOpen_univ
  open_target := e.open_target.prod isOpen_univ
  continuousOn_toFun := by
    let _i := a.charts
    have hQc : ContinuousOn Q.matrix Q.domain :=
      (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).continuousOn
    refine (e.continuousOn.comp continuousOn_fst fun p hp => hp.1).prodMk ?_
    exact (hQc.comp continuousOn_fst fun p hp => QuotientFrame.mem_domain_of_subset he hp.1).clm_apply
      (R.embed.continuous.comp_continuousOn continuousOn_snd)
  continuousOn_invFun := by
    let _i := a.charts
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hQc : ContinuousOn Q.matrix Q.domain :=
      (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).continuousOn
    have hT : ContinuousOn (fun q : E × F => frameRealMap P Q (e.symm q.1)) (e.target ×ˢ univ) :=
      (restrictEmbed (F := F) R).continuous.comp_continuousOn
        (hQc.comp (e.symm.continuousOn.comp continuousOn_fst fun q hq => hq.1)
          fun q hq => QuotientFrame.mem_domain_of_subset he (e.map_target hq.1))
    refine (e.symm.continuousOn.comp continuousOn_fst fun q hq => hq.1).prodMk
      (ContinuousOn.clm_apply (fun q hq => ?_) continuousOn_snd)
    have hb : e.symm q.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he (e.map_target hq.1)
    have h := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (frameRealEquiv P Q _ hb)).continuousAt
    rw [coe_frameRealEquiv] at h
    exact ContinuousAt.comp_continuousWithinAt (g := ContinuousLinearMap.inverse)
      (f := fun q : E × F => frameRealMap P Q (e.symm q.1)) h (hT q hq)

theorem periodChart_source_target (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) :
    (periodChart P Q e he).source = e.source ×ˢ (univ : Set V) ∧
    (periodChart P Q e he).target = e.target ×ˢ (univ : Set F) := ⟨rfl, rfl⟩

theorem periodChart_apply (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (b : B) (x : V) :
    periodChart P Q e he (b,x) = (e b, Q.matrix b (R.embed x)) := rfl

theorem periodChart_symm_apply (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (z : E) (hz : z ∈ e.target) (w : F) :
    (periodChart P Q e he).symm (z,w) =
      (e.symm z, (frameRealEquiv P Q (e.symm z) (he (e.map_target hz))).symm w) := by
  show (e.symm z, (frameRealMap P Q (e.symm z)).inverse w) = _
  rw [inverse_frameRealMap P Q _ (he (e.map_target hz))]
  rfl

/-- The transition between two period charts: the base transition and the frame change. -/
theorem periodChart_symm_trans (Q₀ Q₁ : QuotientFrame P)
    (e₀ e₁ : OpenPartialHomeomorph B E)
    (h₀ : e₀.source ⊆ Q₀.domain) (h₁ : e₁.source ⊆ Q₁.domain)
    (z : E) (hz : z ∈ e₀.target) (hz₁ : e₀.symm z ∈ e₁.source) (w : F) :
    periodChart P Q₁ e₁ h₁ ((periodChart P Q₀ e₀ h₀).symm (z,w)) =
      (e₁ (e₀.symm z),frameChange P Q₀ Q₁ (e₀.symm z) ⟨h₀ (e₀.map_target hz),h₁ hz₁⟩ w) := by
  rw [periodChart_symm_apply P Q₀ e₀ h₀ z hz w, periodChart_apply]
  refine Prod.ext rfl ?_
  show Q₁.matrix (e₀.symm z) (R.embed ((frameRealEquiv P Q₀ (e₀.symm z)
    (h₀ (e₀.map_target hz))).symm w)) =
      frameChange P Q₀ Q₁ (e₀.symm z) ⟨h₀ (e₀.map_target hz),h₁ hz₁⟩ w
  conv_rhs => rw [← (frameRealEquiv P Q₀ (e₀.symm z) (h₀ (e₀.map_target hz))).apply_symm_apply w]
  rw [frameRealEquiv_apply, frameChange_apply P Q₀ Q₁ (e₀.symm z) ⟨h₀ (e₀.map_target hz),h₁ hz₁⟩]

theorem periodChart_real_smooth (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain)
    (heh : HolOn a.charts (inferInstance : ChartedSpace E E) e e.source)
    (hei : HolOn (inferInstance : ChartedSpace E E) a.charts e.symm e.target) :
    letI := realProductCharts (V := V) a
    ContMDiffOn 𝓘(ℝ, E × V) 𝓘(ℝ, E × F) ∞ (periodChart P Q e he)
      (periodChart P Q e he).source ∧
    ContMDiffOn 𝓘(ℝ, E × F) 𝓘(ℝ, E × V) ∞ (periodChart P Q e he).symm
      (periodChart P Q e he).target := by
  let _i := a.charts
  have _j := a.manifold
  letI := realProductCharts (V := V) a
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have heh' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e e.source := heh
  have hei' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm e.target := hei
  have hQh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
  refine ⟨?_, ?_⟩
  · intro p hp
    have hb : p.1 ∈ e.source := hp.1
    refine (contMDiffAt_real_of_chartRep ?_ ?_).contMDiffWithinAt
    · exact (periodChart P Q e he).continuousOn.continuousAt
        ((periodChart P Q e he).open_source.mem_nhds hp)
    · have hrep : (chartAt (E × F) (periodChart P Q e he p) ∘ periodChart P Q e he ∘
          (chartAt (E × V) p).symm) = fun q : E × V =>
            (e ((chartAt E p.1).symm q.1), frameRealMap P Q ((chartAt E p.1).symm q.1) q.2) := by
        funext q
        rfl
      rw [hrep]
      have hU : IsOpen ((chartAt E p.1).target ∩ (chartAt E p.1).symm ⁻¹' e.source) :=
        (chartAt E p.1).isOpen_inter_preimage_symm e.open_source
      have hmem : ((chartAt E p.1) p.1, p.2) ∈
          ((chartAt E p.1).target ∩ (chartAt E p.1).symm ⁻¹' e.source) ×ˢ univ := by
        refine ⟨⟨(chartAt E p.1).map_source (mem_chart_source E p.1), ?_⟩, trivial⟩
        show (chartAt E p.1).symm ((chartAt E p.1) p.1) ∈ e.source
        rw [(chartAt E p.1).left_inv (mem_chart_source E p.1)]
        exact hb
      refine (ContDiffOn.prodMk ?_ ?_).contDiffAt ((hU.prod isOpen_univ).mem_nhds hmem)
      · have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (e ∘ (chartAt E p.1).symm)
            ((chartAt E p.1).target ∩ (chartAt E p.1).symm ⁻¹' e.source) :=
          heh'.comp ((contMDiffOn_symm_of_mem_maximalAtlas
            (StructureGroupoid.chart_mem_maximalAtlas _ p.1)).mono inter_subset_left)
            inter_subset_right
        exact (contDiffOn_real_of_contMDiffOn hU h₁).comp contDiffOn_fst fun q hq => hq.1
      · have h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 (Q.matrix ∘ (chartAt E p.1).symm)
            ((chartAt E p.1).target ∩ (chartAt E p.1).symm ⁻¹' e.source) :=
          hQh.comp ((contMDiffOn_symm_of_mem_maximalAtlas
            (StructureGroupoid.chart_mem_maximalAtlas _ p.1)).mono inter_subset_left)
            fun q hq => QuotientFrame.mem_domain_of_subset he hq.2
        have h₃ : ContDiffOn ℝ ∞ (fun q : E × V => frameRealMap P Q ((chartAt E p.1).symm q.1))
            (((chartAt E p.1).target ∩ (chartAt E p.1).symm ⁻¹' e.source) ×ˢ univ) :=
          ((restrictEmbed (F := F) R).contDiff.comp_contDiffOn
            (contDiffOn_real_of_contMDiffOn hU h₂)).comp contDiffOn_fst fun q hq => hq.1
        exact h₃.clm_apply contDiffOn_snd
  · intro q hq
    have hz : q.1 ∈ e.target := hq.1
    have hb : e.symm q.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he (e.map_target hz)
    refine (contMDiffAt_real_of_chartRep ?_ ?_).contMDiffWithinAt
    · exact (periodChart P Q e he).symm.continuousOn.continuousAt
        ((periodChart P Q e he).open_target.mem_nhds hq)
    · have hrep : (chartAt (E × V) ((periodChart P Q e he).symm q) ∘ (periodChart P Q e he).symm ∘
          (chartAt (E × F) q).symm) = fun q' : E × F =>
            ((chartAt E (e.symm q.1)) (e.symm q'.1),
              (frameRealMap P Q (e.symm q'.1)).inverse q'.2) := by
        funext q'
        rfl
      rw [hrep]
      have hU : IsOpen (e.target ∩ e.symm ⁻¹' (chartAt E (e.symm q.1)).source) :=
        e.isOpen_inter_preimage_symm (chartAt E (e.symm q.1)).open_source
      have hmem : q ∈ (e.target ∩ e.symm ⁻¹' (chartAt E (e.symm q.1)).source) ×ˢ univ :=
        ⟨⟨hz, mem_chart_source E _⟩, trivial⟩
      refine ContDiffAt.prodMk ?_ ?_
      · have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 ((chartAt E (e.symm q.1)) ∘ e.symm)
            (e.target ∩ e.symm ⁻¹' (chartAt E (e.symm q.1)).source) :=
          contMDiffOn_chart.comp (hei'.mono inter_subset_left) inter_subset_right
        exact (((contDiffOn_real_of_contMDiffOn hU h₁).comp contDiffOn_fst
          fun q' hq' => hq'.1).contDiffAt ((hU.prod isOpen_univ).mem_nhds hmem))
      · have h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 (Q.matrix ∘ e.symm) e.target :=
          hQh.comp hei' fun z hz => QuotientFrame.mem_domain_of_subset he (e.map_target hz)
        have h₃' : ContDiffOn ℝ ∞ (fun q' : E × F => frameRealMap P Q (e.symm q'.1))
            (e.target ×ˢ univ) :=
          ((restrictEmbed (F := F) R).contDiff.comp_contDiffOn
            (contDiffOn_real_of_contMDiffOn e.open_target h₂)).comp contDiffOn_fst
              fun q' hq' => hq'.1
        have h₃ : ContDiffAt ℝ ∞ (fun q' : E × F => frameRealMap P Q (e.symm q'.1)) q :=
          h₃'.contDiffAt ((e.open_target.prod isOpen_univ).mem_nhds hq)
        have h₄ : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (frameRealMap P Q (e.symm q.1)) := by
          have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (frameRealEquiv P Q _ hb)
          rwa [coe_frameRealEquiv] at h
        exact (h₄.comp q h₃).clm_apply contDiffAt_snd

end

section

theorem re_mulVec_ofReal {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) (i : Fin n) :
    (Z.mulVec (fun j => (y j : ℂ)) i).re = (Z.map Complex.re).mulVec y i := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re]

theorem im_mulVec_ofReal {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) (i : Fin n) :
    (Z.mulVec (fun j => (y j : ℂ)) i).im = (Z.map Complex.im).mulVec y i := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

theorem normalized_inverse (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) (w : Fin n → ℂ) :
    let X := Z.map Complex.re
    let Y := Z.map Complex.im
    let y := Y⁻¹.mulVec (fun i => (w i).im)
    let x := (fun i => (w i).re) - X.mulVec y
    (fun i => (x i : ℂ)) + Z.mulVec (fun i => (y i : ℂ)) = w := by
  intro X Y y x
  have hy : Y.mulVec y = fun i => (w i).im := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hZ, Matrix.one_mulVec]
  funext i
  apply Complex.ext
  · rw [Pi.add_apply, Complex.add_re, Complex.ofReal_re, re_mulVec_ofReal]
    show (w i).re - X.mulVec y i + X.mulVec y i = (w i).re
    exact sub_add_cancel _ _
  · rw [Pi.add_apply, Complex.add_im, Complex.ofReal_im, im_mulVec_ofReal, zero_add]
    exact congrFun hy i

theorem normalized_inverse_left (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : IsUnit (Z.map Complex.im).det) (x y : Fin n → ℝ) :
    let w := (fun i => (x i : ℂ)) + Z.mulVec (fun i => (y i : ℂ))
    (Z.map Complex.im)⁻¹.mulVec (fun i => (w i).im) = y ∧
      (fun i => (w i).re) - (Z.map Complex.re).mulVec y = x := by
  intro w
  have hre : ∀ i, (w i).re = x i + (Z.map Complex.re).mulVec y i := fun i => by
    simp only [w, Pi.add_apply, Complex.add_re, Complex.ofReal_re, re_mulVec_ofReal]
  have him : (fun i => (w i).im) = (Z.map Complex.im).mulVec y := funext fun i => by
    simp only [w, Pi.add_apply, Complex.add_im, Complex.ofReal_im, im_mulVec_ofReal, zero_add]
  constructor
  · rw [him, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZ, Matrix.one_mulVec]
  · funext i
    rw [Pi.sub_apply, hre, add_sub_cancel_right]

theorem normalized_marking_change (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (h : IsUnit (A.map Complex.ofReal + Z * C.map Complex.ofReal).det) :
    let M := A.map Complex.ofReal + Z * C.map Complex.ofReal
    let N := B.map Complex.ofReal + Z * D.map Complex.ofReal
    M * (M⁻¹ * N) = N := by
  intro M N
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul]

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

theorem normalized_frame_exists (b₀ : B) :
    let n := Module.finrank ℂ F
    ∃ e : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)),
      ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧
      ∃ Z : B → Matrix (Fin n) (Fin n) ℂ,
      ∃ L : B → (W →L[ℂ] (Fin n → ℂ)),
        (∀ i j, HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) (fun b => Z b i j) U) ∧
        HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] (Fin n → ℂ))
          (W →L[ℂ] (Fin n → ℂ))) L U ∧
        Z b₀ = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        ∀ b ∈ U, (L b).toLinearMap.ker = P.plane b ∧ IsUnit ((Z b).map Complex.im).det ∧
          ∀ x y, L b (R.embed (e.symm (x,y))) =
            (fun i => (x i : ℂ)) + (Z b).mulVec (fun i => (y i : ℂ)) := by
  intro n
  let _i := a.charts
  have _j := a.manifold
  have hcF : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨Q, hb₀Q, -⟩ := quotientFrame_exists P b₀
  have hQh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
  -- complex coordinates on `F` and the frame read in them
  have hn : Module.finrank ℂ F = Module.finrank ℂ (Fin n → ℂ) := by rw [Module.finrank_fin_fun]
  let κ : F ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofFinrankEq F (Fin n → ℂ) hn).toContinuousLinearEquiv
  let L₀ : B → (W →L[ℂ] (Fin n → ℂ)) := fun b => (κ : F →L[ℂ] (Fin n → ℂ)).comp (Q.matrix b)
  have hL₀ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] (Fin n → ℂ)) 1 L₀ Q.domain :=
    contMDiffOn_const.clm_comp hQh
  have hL₀_apply : ∀ b w, L₀ b w = κ (Q.matrix b w) := fun b w => rfl
  -- the real basis `e_i`, `f_i = J e_i` of `V`
  let T₀ : V ≃L[ℝ] F := frameRealEquiv P Q b₀ hb₀Q
  let J : ComplexStructure (V := V) :=
    planeComplexStructureEquiv R ⟨P.plane b₀, P.transverse b₀⟩
  have hJ : ∀ v, Q.matrix b₀ (R.embed (J.val v)) = Complex.I • Q.matrix b₀ (R.embed v) := by
    intro v
    rw [← map_smul]
    apply Q.matrix_eq_of_sub_mem hb₀Q
    have h := quotient_intertwines R (P.plane b₀) (P.transverse b₀) v
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply] at h
    exact (Submodule.Quotient.eq _).1 h
  let ev : Fin n → V := fun i => T₀.symm (κ.symm (Pi.single i 1))
  let fv : Fin n → V := fun i => J.val (ev i)
  have hev : ∀ i, L₀ b₀ (R.embed (ev i)) = Pi.single i 1 := fun i => by
    rw [hL₀_apply, ← frameRealEquiv_apply P Q b₀ hb₀Q]
    show κ (T₀ (T₀.symm (κ.symm (Pi.single i 1)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hfv : ∀ i, L₀ b₀ (R.embed (fv i)) = Complex.I • Pi.single i 1 := fun i => by
    rw [hL₀_apply, hJ, map_smul, ← hev i]
    rfl
  -- the complex extension of the `e_i`, the normalizing matrix `G_b = L₀_b ∘ E₀`
  let E₀ : (Fin n → ℂ) →L[ℂ] W :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ (fun i => R.embed (ev i)))
  have hE₀ : ∀ c, E₀ c = ∑ i, c i • R.embed (ev i) := fun c =>
    Fintype.linearCombination_apply ℂ _ c
  have hE₀_single : ∀ i, E₀ (Pi.single i 1) = R.embed (ev i) := fun i => by
    rw [hE₀]
    simp [Pi.single_apply]
  let G : B → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun b => (L₀ b).comp E₀
  have hG : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 1 G Q.domain :=
    hL₀.clm_comp contMDiffOn_const
  have hG₀ : G b₀ = 1 := by
    refine ContinuousLinearMap.ext fun c => ?_
    show L₀ b₀ (E₀ c) = c
    rw [hE₀, map_sum]
    simp_rw [map_smul, hev]
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  let U : Set B := (Q.domain : Set B) ∩ {b | IsUnit (G b)}
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (f := G)
      (t := {T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) | IsUnit T}) hG.continuousOn Q.domain.isOpen
      Units.isOpen
  have hb₀U : b₀ ∈ U := ⟨hb₀Q, by show IsUnit (G b₀); rw [hG₀]; exact isUnit_one⟩
  -- the normalized quotient frame
  let L : B → (W →L[ℂ] (Fin n → ℂ)) := fun b => (Ring.inverse (G b)).comp (L₀ b)
  have hL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] (Fin n → ℂ)) 1 L U :=
    (holOn_ringInverse a hU (hG.mono inter_subset_left) fun b hb => hb.2).clm_comp
      (hL₀.mono inter_subset_left)
  have hL_apply : ∀ b w, L b w = Ring.inverse (G b) (L₀ b w) := fun b w => rfl
  have hLe : ∀ b ∈ U, ∀ i, L b (R.embed (ev i)) = Pi.single i 1 := fun b hb i => by
    rw [hL_apply, ← hE₀_single, ← ContinuousLinearMap.comp_apply (L₀ b) E₀]
    exact ringInverse_comp_apply hb.2 _
  have hLinj : ∀ b ∈ U, ∀ v, L b (R.embed v) = 0 → v = 0 := by
    intro b hb v hv
    rw [hL_apply] at hv
    have h₁ : L₀ b (R.embed v) = 0 := by
      have h := congrArg (G b) hv
      rwa [comp_ringInverse_apply hb.2, map_zero] at h
    rw [hL₀_apply, map_eq_zero_iff κ κ.injective, ← frameRealEquiv_apply P Q b hb.1] at h₁
    exact (frameRealEquiv P Q b hb.1).injective (h₁.trans (map_zero _).symm)
  -- the period matrix and the real coordinate map
  let Z : B → Matrix (Fin n) (Fin n) ℂ := fun b => Matrix.of fun i j => L b (R.embed (fv j)) i
  let Ψ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] V :=
    (Fintype.linearCombination ℝ ev).comp (LinearMap.fst ℝ _ _) +
      (Fintype.linearCombination ℝ fv).comp (LinearMap.snd ℝ _ _)
  have hΨ : ∀ x y, Ψ (x, y) = ∑ i, x i • ev i + ∑ i, y i • fv i := fun x y => by
    simp [Ψ, Fintype.linearCombination_apply]
  have hformula : ∀ b ∈ U, ∀ x y, L b (R.embed (Ψ (x, y))) =
      (fun i => (x i : ℂ)) + (Z b).mulVec (fun i => (y i : ℂ)) := by
    intro b hb x y
    have h₁ : L b (R.embed (Ψ (x, y))) =
        ∑ i, x i • L b (R.embed (ev i)) + ∑ i, y i • L b (R.embed (fv i)) := by
      rw [hΨ, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
      simp_rw [map_smul, ContinuousLinearMap.map_smul_of_tower]
    rw [h₁]
    funext k
    simp only [hLe b hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      Complex.real_smul, Matrix.mulVec, dotProduct, Z, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    simp [mul_comm]
  have hZ₀ : Z b₀ = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    show L b₀ (R.embed (fv j)) i = _
    rw [hL_apply, hG₀, Ring.inverse_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      hfv]
    simp [Matrix.one_apply, Pi.single_apply]
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hu
    have h := hformula b₀ hb₀U x y
    rw [hu, map_zero, map_zero, hZ₀] at h
    have hk : ∀ k, (0 : ℂ) = (x k : ℂ) + Complex.I * (y k : ℂ) := fun k => by
      have h' := congrFun h k
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply] using h'
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have h' := congrArg Complex.re (hk k)
      simpa using h'.symm
    · have h' := congrArg Complex.im (hk k)
      simpa using h'.symm
  have hdim : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_fin_fun,
      plane_half_dimension R (P.plane b₀) (P.transverse b₀), P.rank b₀]
    omega
  have hΨbij : Function.Bijective Ψ :=
    ⟨hΨinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΨinj⟩
  let e : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective Ψ hΨbij).toContinuousLinearEquiv.symm
  have he : ∀ u, e.symm u = Ψ u := fun u => rfl
  refine ⟨e, ⟨U, hU⟩, hb₀U, Z, L, ?_, hL, hZ₀, fun b hb => ⟨?_, ?_, fun x y => ?_⟩⟩
  · intro i j
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun b => L b (R.embed (fv j)) i) U
    exact (contMDiffOn_const (c := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)).clm_apply
      (hL.clm_apply contMDiffOn_const)
  · ext w
    rw [LinearMap.mem_ker, ← Q.kernel b hb.1, LinearMap.mem_ker]
    show L b w = 0 ↔ Q.matrix b w = 0
    constructor
    · intro hw
      rw [hL_apply] at hw
      have h := congrArg (G b) hw
      rw [comp_ringInverse_apply hb.2, map_zero, hL₀_apply] at h
      exact (map_eq_zero_iff κ κ.injective).1 h
    · intro hw
      rw [hL_apply, hL₀_apply, hw, map_zero, map_zero]
  · have key : ∀ y : Fin n → ℝ, ((Z b).map Complex.im).mulVec y = 0 → y = 0 := by
      intro y hy
      have hv : L b (R.embed (Ψ (-((Z b).map Complex.re).mulVec y, y))) = 0 := by
        rw [hformula b hb]
        funext k
        rw [Pi.add_apply, Pi.zero_apply]
        apply Complex.ext
        · simp [re_mulVec_ofReal]
        · simp [im_mulVec_ofReal, hy]
      have h := hΨinj ((hLinj b hb _ hv).trans (map_zero Ψ).symm)
      exact congrArg Prod.snd h
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro y y' h
    exact sub_eq_zero.1 (key (y - y') (by rw [Matrix.mulVec_sub, h, sub_self]))
  · rw [he]
    exact hformula b hb x y

theorem periodChart_transition (Q₀ Q₁ : QuotientFrame P)
    (e₀ e₁ : OpenPartialHomeomorph B E)
    (h₀ : e₀.source ⊆ Q₀.domain) (h₁ : e₁.source ⊆ Q₁.domain)
    (z : E) (hz : z ∈ e₀.target) (hz₁ : e₀.symm z ∈ e₁.source) (w : F) :
    periodChart P Q₁ e₁ h₁ ((periodChart P Q₀ e₀ h₀).symm (z,w)) =
      (e₁ (e₀.symm z),frameChange P Q₀ Q₁ (e₀.symm z) ⟨h₀ (e₀.map_target hz),h₁ hz₁⟩ w) :=
  periodChart_symm_trans P Q₀ Q₁ e₀ e₁ h₀ h₁ z hz hz₁ w

end

section

def normalizedCoordinate (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℂ :=
  (fun i => (u.1 i : ℂ)) + Z.mulVec (fun i => (u.2 i : ℂ))

def normalizedMarkingMatrix (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (A C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map Complex.ofReal + Z * C.map Complex.ofReal

def normalizedPeriodChange (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (A B C D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (normalizedMarkingMatrix n Z A C)⁻¹ * (B.map Complex.ofReal + Z * D.map Complex.ofReal)

theorem ofReal_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (fun i => ((A.mulVec v) i : ℂ)) = (A.map Complex.ofReal).mulVec (fun i => (v i : ℂ)) :=
  funext fun i => RingHom.map_mulVec Complex.ofRealHom A v i

theorem ofReal_vec_add {n : ℕ} (u v : Fin n → ℝ) :
    (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
  funext fun i => by simp

theorem normalized_marking_coordinates (n : ℕ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit (normalizedMarkingMatrix n Z A C).det)
    (x y x' y' : Fin n → ℝ)
    (hx : x = A.mulVec x' + B.mulVec y') (hy : y = C.mulVec x' + D.mulVec y') :
    normalizedPeriodChange n Z A B C D =
      (A.map Complex.ofReal + Z * C.map Complex.ofReal)⁻¹ *
        (B.map Complex.ofReal + Z * D.map Complex.ofReal) ∧
    normalizedCoordinate n (normalizedPeriodChange n Z A B C D) (x',y') =
      (normalizedMarkingMatrix n Z A C)⁻¹.mulVec (normalizedCoordinate n Z (x,y)) := by
  refine ⟨rfl, ?_⟩
  have hxc : (fun i => (x i : ℂ)) = (A.map Complex.ofReal).mulVec (fun i => (x' i : ℂ)) +
      (B.map Complex.ofReal).mulVec (fun i => (y' i : ℂ)) := by
    rw [hx, ofReal_vec_add, ofReal_mulVec, ofReal_mulVec]
  have hyc : (fun i => (y i : ℂ)) = (C.map Complex.ofReal).mulVec (fun i => (x' i : ℂ)) +
      (D.map Complex.ofReal).mulVec (fun i => (y' i : ℂ)) := by
    rw [hy, ofReal_vec_add, ofReal_mulVec, ofReal_mulVec]
  have hin : (A.map Complex.ofReal).mulVec (fun i => (x' i : ℂ)) +
      (B.map Complex.ofReal).mulVec (fun i => (y' i : ℂ)) +
      Z.mulVec ((C.map Complex.ofReal).mulVec (fun i => (x' i : ℂ)) +
        (D.map Complex.ofReal).mulVec (fun i => (y' i : ℂ))) =
      (normalizedMarkingMatrix n Z A C).mulVec (fun i => (x' i : ℂ)) +
        (B.map Complex.ofReal + Z * D.map Complex.ofReal).mulVec (fun i => (y' i : ℂ)) := by
    rw [normalizedMarkingMatrix, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  show (fun i => (x' i : ℂ)) + (normalizedPeriodChange n Z A B C D).mulVec (fun i => (y' i : ℂ)) =
    (normalizedMarkingMatrix n Z A C)⁻¹.mulVec
      ((fun i => (x i : ℂ)) + Z.mulVec (fun i => (y i : ℂ)))
  rw [hxc, hyc, hin, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  rfl

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {a : Atlas E B} {R : RealForm V W} (n : ℕ)
variable (P : HolomorphicPeriodFamily (Fin n → ℂ) a R)

theorem normalized_marking_frameChange
    (Q Q' : QuotientFrame P)
    (s s' : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)))
    (Z : B → Matrix (Fin n) (Fin n) ℂ)
    (A B₀ C D : Matrix (Fin n) (Fin n) ℝ)
    (hmark : ∀ v : V, (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧
      (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2)
    (hQ : ∀ b ∈ Q.domain, ∀ v : V, Q.matrix b (R.embed v) = normalizedCoordinate n (Z b) (s v))
    (hQ' : ∀ b ∈ Q'.domain, ∀ v : V, Q'.matrix b (R.embed v) =
      normalizedCoordinate n (normalizedPeriodChange n (Z b) A B₀ C D) (s' v))
    (b : B) (hb : b ∈ Q.domain ∧ b ∈ Q'.domain)
    (hM : IsUnit (normalizedMarkingMatrix n (Z b) A C).det) (w : Fin n → ℂ) :
    frameChange P Q Q' b hb w = (normalizedMarkingMatrix n (Z b) A C)⁻¹.mulVec w := by
  obtain ⟨v, rfl⟩ := (frameRealEquiv P Q b hb.1).surjective w
  rw [frameRealEquiv_apply, frameChange_apply P Q Q' b hb (R.embed v), hQ' b hb.2 v, hQ b hb.1 v]
  exact (normalized_marking_coordinates n (Z b) A B₀ C D hM _ _ _ _ (hmark v).1 (hmark v).2).2

theorem normalized_marking_periodChart
    (Q Q' : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (he' : e.source ⊆ Q'.domain)
    (s s' : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)))
    (Z : B → Matrix (Fin n) (Fin n) ℂ)
    (A B₀ C D : Matrix (Fin n) (Fin n) ℝ)
    (hmark : ∀ v : V, (s v).1 = A.mulVec (s' v).1 + B₀.mulVec (s' v).2 ∧
      (s v).2 = C.mulVec (s' v).1 + D.mulVec (s' v).2)
    (hQ : ∀ b ∈ Q.domain, ∀ v : V, Q.matrix b (R.embed v) = normalizedCoordinate n (Z b) (s v))
    (hQ' : ∀ b ∈ Q'.domain, ∀ v : V, Q'.matrix b (R.embed v) =
      normalizedCoordinate n (normalizedPeriodChange n (Z b) A B₀ C D) (s' v))
    (z : E) (hz : z ∈ e.target)
    (hM : IsUnit (normalizedMarkingMatrix n (Z (e.symm z)) A C).det) (w : Fin n → ℂ) :
    periodChart P Q' e he' ((periodChart P Q e he).symm (z,w)) =
      (z,(normalizedMarkingMatrix n (Z (e.symm z)) A C)⁻¹.mulVec w) := by
  rw [periodChart_symm_trans P Q Q' e e he he' z hz (e.map_target hz) w]
  exact Prod.ext (e.right_inv hz)
    (normalized_marking_frameChange n P Q Q' s s' Z A B₀ C D hmark hQ hQ' (e.symm z)
      ⟨he (e.map_target hz), he' (e.map_target hz)⟩ hM w)

end

end ComplexGeometry

end
