/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph
import Lib.Geometry.Complex.Cusp.AffineGauge
import Lib.Topology.MappingTorus.TranslationDefect

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe u v w
section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {J : Type w} [TopologicalSpace J]
theorem real_affine_gauge_sections (M : E ≃L[ℝ] E) (d : E)
    (P : ℝ → J → E ≃L[ℝ] F) (k : ℝ → E) (A : ℝ → J → F)
    (hP : ∀ θ r x, P (θ+1) r (M x) = P θ r x)
    (hk : ∀ θ, k (θ+1) = M (k θ) + d)
    (hA : ∀ θ r, A (θ+1) r = A θ r + P (θ+1) r d)
    (hPc : Continuous (fun p : ℝ × J => (P p.1 p.2).toContinuousLinearMap))
    (hAc : Continuous (fun p : ℝ × J => A p.1 p.2)) (hkc : Continuous k) :
    (∀ θ r, (P (θ+1) r).symm (A (θ+1) r) = M ((P θ r).symm (A θ r)) + d) ∧
    (∀ θ r, ((P (θ+1) r).symm (A (θ+1) r) - k (θ+1)) -
      M ((P θ r).symm (A θ r) - k θ) = 0) ∧
    Continuous (fun p : ℝ × J => (P p.1 p.2).symm (A p.1 p.2) - k p.1) := by
  have he (θ : ℝ) (r : J) : (P (θ+1) r).symm (A (θ+1) r) = M ((P θ r).symm (A θ r)) + d := by
    apply (P (θ+1) r).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,map_add,hP,ContinuousLinearEquiv.apply_symm_apply,hA]
  refine ⟨he,?_,?_⟩
  · intro θ r
    rw [he,hk,map_sub]
    abel
  · apply Continuous.sub ?_ (hkc.comp continuous_fst)
    rw [continuous_iff_continuousAt]
    intro p
    have hinv := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (P p.1 p.2)).continuousAt
    change ContinuousAt ContinuousLinearMap.inverse (P p.1 p.2).toContinuousLinearMap at hinv
    have hi := hinv.comp (x := p) hPc.continuousAt
    have hc := hi.clm_apply hAc.continuousAt
    simpa only [Function.comp_apply,ContinuousLinearMap.inverse_equiv,ContinuousLinearEquiv.coe_coe] using hc
end
end ComplexGeometry

namespace ComplexGeometry
universe uV uW uF
section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable (R : RealForm V W)
def realPeriodEquiv [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F]
    (L : W →L[ℂ] F) (hL : Function.Bijective (L ∘ R.embed)) : V ≃L[ℝ] F :=
  (LinearEquiv.ofBijective (restrictEmbed R L).toLinearMap hL).toContinuousLinearEquiv

theorem realPeriodEquiv_apply (L : W →L[ℂ] F) (hL : Function.Bijective (L ∘ R.embed)) (v : V) :
    realPeriodEquiv R L hL v=L (R.embed v) := rfl

structure RealAffineGaugeData where
  nilpotent : V →L[ℝ] V
  square_zero : nilpotent.comp nilpotent=0
  shift : V
  height : ℝ
  period : ℂ → W →L[ℂ] F
  holomorphic : DifferentiableOn ℂ period (logStripOpen height)
  nondegenerate : ∀ s ∈ logStripOpen height, Function.Bijective (period s ∘ R.embed)
  covariance : ∀ s ∈ logStripOpen height, ∀ x : W,
    period (s+1) (x+complexify R R nilpotent x)=period s x
variable {R} (D : RealAffineGaugeData (F := F) R)
def boundaryPolynomial (s : ℂ) : W := affineCuspPolynomial (complexify R R D.nilpotent) (R.embed D.shift) s
def naturalRealSection (θ : ℝ) : V := θ • D.shift+(θ*(θ-1)/2) • D.nilpotent D.shift
def holomorphicRealSection [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] (s : LogStrip D.height) : V :=
  (realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).symm (D.period s.val (boundaryPolynomial D s.val))
def realGaugeDelta [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F]
    (a b : ℝ) (y : ℝ → ℝ) (hy : ∀ r ∈ Set.Ioo a b, D.height < y r)
    (p : ℝ × Set.Ioo a b) : V :=
  holomorphicRealSection D ⟨p.1+Complex.I*y p.2.val,by simpa [logStripOpen] using hy p.2.val p.2.property⟩-
    naturalRealSection D p.1

/-- The real polynomial embeds as the restriction of the complex cusp polynomial. -/
theorem boundaryPolynomial_real (θ : ℝ) : boundaryPolynomial D (θ:ℂ)=R.embed (naturalRealSection D θ) := by
  simp only [boundaryPolynomial,affineCuspPolynomial,complexify_embed,naturalRealSection,map_add,map_smul]
  rw [← Complex.coe_smul θ,← Complex.coe_smul (θ*(θ-1)/2)]
  push_cast
  rfl

/-- The complexification of the square-zero real operator remains square zero. -/
theorem realGauge_complex_square :
    (complexify R R D.nilpotent).comp (complexify R R D.nilpotent)=0 := by
  have hn (v : V) : D.nilpotent (D.nilpotent v)=0 := DFunLike.congr_fun D.square_zero v
  ext w
  simp only [ContinuousLinearMap.comp_apply,complexify_apply,map_add,R.re_embed,R.re_I_embed,
    R.im_embed,R.im_I_embed,map_zero,add_zero,zero_add,hn,smul_zero,ContinuousLinearMap.zero_apply]

/-- Applying the real period to the lifted section recovers the complex polynomial period. -/
theorem holomorphicRealSection_period (s : LogStrip D.height) :
    D.period s.val (R.embed (holomorphicRealSection D s))=D.period s.val (boundaryPolynomial D s.val) :=
  (realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).apply_symm_apply _

theorem realGaugeDelta_formula (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ) (r : Set.Ioo a b) :
    let s : LogStrip D.height := ⟨θ+Complex.I*y r.val,by simpa [logStripOpen] using hy r.val r.property⟩
    realGaugeDelta D a b y hy (θ,r) =
      (realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).symm
        (D.period s.val (boundaryPolynomial D s.val-boundaryPolynomial D θ)) := by
  dsimp only
  let s : LogStrip D.height := ⟨θ+Complex.I*y r.val,by simpa [logStripOpen] using hy r.val r.property⟩
  change holomorphicRealSection D s-naturalRealSection D θ =
    (realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).symm
      (D.period s.val (boundaryPolynomial D s.val-boundaryPolynomial D θ))
  apply (realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).injective
  rw [map_sub,ContinuousLinearEquiv.apply_symm_apply]
  change D.period s.val (R.embed (holomorphicRealSection D s))-
    D.period s.val (R.embed (naturalRealSection D θ)) = _
  rw [holomorphicRealSection_period,boundaryPolynomial_real,map_sub]

theorem realGauge_sections_covariant (s : LogStrip D.height) (θ : ℝ) :
    naturalRealSection D (θ+1)=naturalRealSection D θ+D.nilpotent (naturalRealSection D θ)+D.shift ∧
    holomorphicRealSection D ⟨s.val+1,by simpa [logStripOpen] using s.property⟩=
      holomorphicRealSection D s+D.nilpotent (holomorphicRealSection D s)+D.shift := by
  constructor
  · have hn : D.nilpotent (D.nilpotent D.shift)=0 := DFunLike.congr_fun D.square_zero D.shift
    simp only [naturalRealSection,map_add,map_smul,hn,smul_zero,add_zero]
    rw [add_smul,one_smul]
    module
  · let s' : LogStrip D.height := ⟨s.val+1,by simpa [logStripOpen] using s.property⟩
    apply (realPeriodEquiv R (D.period s'.val) (D.nondegenerate s'.val s'.property)).injective
    change D.period (s.val+1) (R.embed (holomorphicRealSection D s')) =
      D.period (s.val+1) (R.embed (holomorphicRealSection D s+D.nilpotent (holomorphicRealSection D s)+D.shift))
    rw [holomorphicRealSection_period D s']
    change D.period (s.val+1) (affineCuspPolynomial _ _ (s.val+1)) = _
    rw [affineCuspPolynomial_shift _ (realGauge_complex_square D),map_add, D.covariance s.val s.property]
    rw [map_add R.embed,map_add R.embed,← complexify_embed (R := R) (R' := R) D.nilpotent (holomorphicRealSection D s),map_add,D.covariance s.val s.property]
    rw [holomorphicRealSection_period]
    rfl

theorem realGaugeDelta_exact_covariance (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (θ : ℝ) (r : Set.Ioo a b) :
    realGaugeDelta D a b y hy (θ+1,r)=
      realGaugeDelta D a b y hy (θ,r)+D.nilpotent (realGaugeDelta D a b y hy (θ,r)) := by
  let s : LogStrip D.height := ⟨θ+Complex.I*y r.val,by simpa [logStripOpen] using hy r.val r.property⟩
  have hs : ((θ+1:ℝ):ℂ)+Complex.I*y r.val=s.val+1 := by dsimp [s]; push_cast; ring
  unfold realGaugeDelta
  simp only [hs]
  rw [(realGauge_sections_covariant D s θ).1,(realGauge_sections_covariant D s θ).2,map_sub]
  abel

/-- The real period inverse applied to the polynomial period, on the ambient plane. -/
def realGaugeAmbient (s : ℂ) : V :=
  (restrictEmbed R (D.period s)).inverse (D.period s (boundaryPolynomial D s))

theorem realGaugeAmbient_eq (s : LogStrip D.height) :
    realGaugeAmbient D s.val=holomorphicRealSection D s := by
  change ((realPeriodEquiv R (D.period s.val) (D.nondegenerate s.val s.property)).toContinuousLinearMap).inverse
    (D.period s.val (boundaryPolynomial D s.val)) = _
  rw [ContinuousLinearMap.inverse_equiv]
  rfl

/-- The real inverse section is smooth on the logarithmic half-plane. -/
theorem realGaugeAmbient_smooth : ContDiffOn ℝ ∞ (realGaugeAmbient D) (logStripOpen D.height) := by
  have hp : ContDiffOn ℝ ∞ D.period (logStripOpen D.height) :=
    ((D.holomorphic.analyticOnNhd (logStripOpen D.height).isOpen).contDiffOn
      (logStripOpen D.height).isOpen.uniqueDiffOn).restrict_scalars ℝ
  have hT : ContDiffOn ℝ ∞ (fun s => restrictEmbed R (D.period s)) (logStripOpen D.height) :=
    (restrictEmbed (F := F) R).contDiff.comp_contDiffOn hp
  have hi : ContDiffOn ℝ ∞ (fun s => (restrictEmbed R (D.period s)).inverse) (logStripOpen D.height) := by
    intro s hs
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (realPeriodEquiv R (D.period s) (D.nondegenerate s hs))
    change ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (restrictEmbed R (D.period s)) at h
    exact h.comp_contDiffWithinAt s (hT s hs)
  have ha : ContDiffOn ℝ ∞ (fun s => D.period s (boundaryPolynomial D s)) (logStripOpen D.height) :=
    (((affineCuspGauge_holomorphic (complexify R R D.nilpotent) (R.embed D.shift)
      (logStripOpen D.height) D.period D.holomorphic).analyticOnNhd
        (logStripOpen D.height).isOpen).contDiffOn (logStripOpen D.height).isOpen.uniqueDiffOn).restrict_scalars ℝ
  exact hi.clm_apply ha

theorem naturalRealSection_smooth : ContDiff ℝ ∞ (naturalRealSection D) := by
  unfold naturalRealSection
  fun_prop

theorem realGaugeDelta_continuous (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContinuousOn y (Set.Ioo a b)) :
    Continuous (realGaugeDelta D a b y hy) := by
  have hyc : Continuous (fun p : ℝ × Set.Ioo a b => y p.2.val) :=
    hc.domRestrict.comp continuous_snd
  have hs : Continuous (fun p : ℝ × Set.Ioo a b => (p.1:ℂ)+Complex.I*y p.2.val) := by
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hyc))
  have hr : Continuous (fun p : ℝ × Set.Ioo a b => realGaugeAmbient D ((p.1:ℂ)+Complex.I*y p.2.val)) :=
    ((realGaugeAmbient_smooth D).continuousOn.comp_continuous hs
      (fun p => by simpa [logStripOpen] using hy p.2.val p.2.property))
  have hh := hr.sub ((naturalRealSection_smooth D).continuous.comp continuous_fst)
  apply hh.congr
  intro p
  exact congrArg (fun v => v-naturalRealSection D p.1)
    (realGaugeAmbient_eq D ⟨(p.1:ℂ)+Complex.I*y p.2.val,by simpa [logStripOpen] using hy p.2.val p.2.property⟩)

theorem realGaugeDelta_smooth (a b : ℝ) (y : ℝ → ℝ)
    (hy : ∀ r ∈ Set.Ioo a b, D.height < y r) (hc : ContDiffOn ℝ ∞ y (Set.Ioo a b)) :
    ∃ δ : ℝ × ℝ → V, ContDiffOn ℝ ∞ δ (Set.univ ×ˢ Set.Ioo a b) ∧
      ∀ θ r, r ∈ Set.Ioo a b → ∀ hr : r ∈ Set.Ioo a b,
        δ (θ,r)=realGaugeDelta D a b y hy (θ,⟨r,hr⟩) := by
  let δ : ℝ × ℝ → V := fun p => realGaugeAmbient D ((p.1:ℂ)+Complex.I*y p.2)-naturalRealSection D p.1
  have hyc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => y p.2) (Set.univ ×ˢ Set.Ioo a b) :=
    hc.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1:ℂ)+Complex.I*y p.2) (Set.univ ×ˢ Set.Ioo a b) := by
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn.add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hyc))
  refine ⟨δ,?_,?_⟩
  · exact ((realGaugeAmbient_smooth D).comp hs
      (fun p hp => by simpa [logStripOpen] using hy p.2 hp.2)).sub
      ((naturalRealSection_smooth D).comp contDiff_fst).contDiffOn
  · intro θ r hr hr'
    exact congrArg (fun v => v-naturalRealSection D θ)
      (realGaugeAmbient_eq D ⟨(θ:ℂ)+Complex.I*y r,by simpa [logStripOpen] using hy r hr⟩)

end
end ComplexGeometry
end
