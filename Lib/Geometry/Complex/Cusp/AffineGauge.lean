/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Complex.PeriodQuotient

/-! # Holomorphic affine gauges on a logarithmic strip -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe u v
section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
def affineCuspPolynomial (N : E →L[ℂ] E) (d : E) (s : ℂ) : E :=
  s • d + (s * (s - 1) / 2) • N d
theorem affineCuspPolynomial_shift (N : E →L[ℂ] E)
    (hN : N.comp N = 0) (d : E) (s : ℂ) :
    affineCuspPolynomial N d (s+1) =
      affineCuspPolynomial N d s + N (affineCuspPolynomial N d s) + d := by
  have hNd : N (N d) = 0 := DFunLike.congr_fun hN d
  simp only [affineCuspPolynomial, map_add, map_smul, hNd, smul_zero, add_zero]
  rw [add_smul, one_smul]
  module

theorem affineCuspPolynomial_holomorphic (N : E →L[ℂ] E) (d : E) :
    Differentiable ℂ (affineCuspPolynomial N d) := by
  unfold affineCuspPolynomial
  fun_prop

theorem affineCuspGauge_holomorphic (N : E →L[ℂ] E) (d : E)
    (U : Set ℂ) (P : ℂ → E →L[ℂ] F) (hP : DifferentiableOn ℂ P U) :
    DifferentiableOn ℂ (fun s => P s (affineCuspPolynomial N d s)) U :=
  hP.clm_apply (affineCuspPolynomial_holomorphic N d).differentiableOn

theorem affineCuspGauge_shift (N : E →L[ℂ] E) (hN : N.comp N = 0)
    (d : E) (P : ℂ → E →L[ℂ] F)
    (hP : ∀ s x, P (s+1) (x + N x) = P s x) (s : ℂ) (x : E) :
    P (s+1) (x + N x + d) - P (s+1) (affineCuspPolynomial N d (s+1)) =
      P s x - P s (affineCuspPolynomial N d s) := by
  rw [affineCuspPolynomial_shift N hN, map_add _ (x + N x) d,
    map_add _ (affineCuspPolynomial N d s + N (affineCuspPolynomial N d s)) d, hP, hP]
  abel
end
end ComplexGeometry

namespace ComplexGeometry
universe uF uE
def logStripOpen (Y : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨{s : ℂ | Y < s.im}, isOpen_lt continuous_const Complex.continuous_im⟩
abbrev LogStrip (Y : ℝ) := logStripOpen Y
section
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable (Y : ℝ) (A : ℂ → F) (hA : DifferentiableOn ℂ A (logStripOpen Y))
def logarithmicTranslation (hA : DifferentiableOn ℂ A (logStripOpen Y)) :
    (LogStrip Y × F) ≃ₜ (LogStrip Y × F) where
  toFun p := (p.1,p.2-A p.1.val)
  invFun p := (p.1,p.2+A p.1.val)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (hA.continuousOn.domRestrict.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (hA.continuousOn.domRestrict.comp continuous_fst))

def logProductAtlas : Atlas (ℂ × F) (LogStrip Y × F) where
  charts := prodChartedSpace ℂ (LogStrip Y) F F
  manifold := by
    letI : ChartedSpace (ℂ × F) (LogStrip Y × F) := prodChartedSpace ℂ (LogStrip Y) F F
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, F)) (M := LogStrip Y) (M' := F)

/-- Complex differentiability on an open set gives continuous first derivatives,
even when the normed target is incomplete. -/
theorem contDiffOn_one_of_complex_differentiable {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  let e : F →L[ℂ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have he : Topology.IsInducing e := (UniformSpace.Completion.isUniformInducing_coe F).isInducing
  have hcf : ContDiffOn ℂ 1 (e ∘ f) U :=
    (e.differentiable.comp_differentiableOn hf).contDiffOn hU
  apply (contDiffOn_one_iff_derivWithin hU.uniqueDiffOn).mpr
  refine ⟨hf, he.continuousOn_iff.mpr ?_⟩
  have hcd := hcf.continuousOn_derivWithin hU.uniqueDiffOn (by simp)
  apply hcd.congr
  intro z hz
  have hd := e.hasFDerivAt.comp_hasDerivWithinAt z (hf z hz).hasDerivWithinAt
  exact (hd.derivWithin (hU.uniqueDiffOn z hz)).symm

include hA in
/-- A holomorphic function on the strip is holomorphic on its open-subset manifold. -/
theorem logFunction_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, F) 1 (fun s : LogStrip Y => A s.val) :=
  (contDiffOn_one_of_complex_differentiable (logStripOpen Y).isOpen hA).contMDiffOn.comp_contMDiff
    contMDiff_subtype_val (fun s => s.property)

theorem logarithmicTranslation_biholomorphic :
    Bihol (logProductAtlas (F := F) Y).charts (logProductAtlas (F := F) Y).charts
      (logarithmicTranslation Y A hA) := by
  letI : ChartedSpace (ℂ × F) (LogStrip Y × F) := prodChartedSpace ℂ (LogStrip Y) F F
  have ha : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) 1
      (fun p : LogStrip Y × F => A p.1.val) :=
    (logFunction_holomorphic Y A hA).comp contMDiff_fst
  constructor
  · change ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ, ℂ × F) 1
      (fun p : LogStrip Y × F => (p.1,p.2-A p.1.val))
    rw [modelWithCornersSelf_prod]
    exact
      contMDiff_fst.prodMk (contMDiff_snd.sub ha)
  · change ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ, ℂ × F) 1
      (fun p : LogStrip Y × F => (p.1,p.2+A p.1.val))
    rw [modelWithCornersSelf_prod]
    exact
      contMDiff_fst.prodMk (contMDiff_snd.add ha)

def gaugeOrbitRel : Setoid (LogStrip Y × F) where
  r p q := ∃ n : ℤ, q.1.val=p.1.val+n ∧ q.2=p.2+A q.1.val-A p.1.val
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨0,by simp,by simp⟩
    · rintro p q ⟨n,hn,hv⟩
      refine ⟨-n, ?_, ?_⟩
      · rw [hn]
        simp
      · rw [hv]
        abel
    · rintro p q r ⟨n,hn,hv⟩ ⟨m,hm,hw⟩
      refine ⟨n+m, ?_, ?_⟩
      · rw [hm,hn,Int.cast_add,add_assoc]
      · rw [hw,hv]
        abel

def GaugeOrbit := Quotient (gaugeOrbitRel Y A)
instance gaugeOrbitTopology : TopologicalSpace (GaugeOrbit Y A) :=
  inferInstanceAs (TopologicalSpace (Quotient (gaugeOrbitRel Y A)))
def gaugeOrbitMk (p : LogStrip Y × F) : GaugeOrbit Y A := Quotient.mk _ p

/-- Integer translation with the prescribed holomorphic gauge cocycle. -/
def gaugeAction : MulAction (Multiplicative ℤ) (LogStrip Y × F) where
  smul n p := (⟨p.1.val+n.toAdd, by
    change Y < (p.1.val + (n.toAdd : ℂ)).im
    simpa only [Complex.add_im, Complex.intCast_im, add_zero] using
      (show Y < p.1.val.im from p.1.property)⟩,
    p.2+A (p.1.val+n.toAdd)-A p.1.val)
  one_smul p := by
    apply Prod.ext
    · apply Subtype.ext
      change p.1.val+(0:ℤ) = p.1.val
      simp
    · change p.2 + A (p.1.val+(0:ℤ))-A p.1.val = p.2
      simp
  mul_smul n m p := by
    apply Prod.ext
    · apply Subtype.ext
      change p.1.val+(n.toAdd+m.toAdd:ℤ) = p.1.val+m.toAdd+n.toAdd
      simp [add_assoc, add_comm, add_left_comm]
    · change p.2+A (p.1.val+(n.toAdd+m.toAdd:ℤ))-A p.1.val =
        p.2+A (p.1.val+m.toAdd)-A p.1.val +
          A (p.1.val+m.toAdd+n.toAdd)-A (p.1.val+m.toAdd)
      rw [Int.cast_add]
      have he : p.1.val + (n.toAdd : ℂ) + (m.toAdd : ℂ) =
          p.1.val + (m.toAdd : ℂ) + (n.toAdd : ℂ) := by abel
      simp only [← add_assoc, he]
      abel

/-- Translation of the logarithmic base by an integer. -/
def logShift (n : ℤ) (s : LogStrip Y) : LogStrip Y :=
  ⟨s.val+n, by
    change Y < (s.val + (n : ℂ)).im
    simpa only [Complex.add_im, Complex.intCast_im, add_zero] using
      (show Y < s.val.im from s.property)⟩

/-- Integer translations of the strip are holomorphic. -/
theorem logShift_holomorphic (n : ℤ) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (logShift Y n) := by
  apply (ComplexManifold.holomorphic_into_open_iff (logStripOpen Y) _).mpr
  exact contMDiff_subtype_val.add contMDiff_const

include hA in
/-- The gauge-cocycle action is holomorphic. -/
theorem gaugeAction_holomorphic (n : Multiplicative ℤ) :
    letI := gaugeAction Y A
    Hol (logProductAtlas (F := F) Y).charts (logProductAtlas (F := F) Y).charts
      (fun p => n • p) := by
  letI : ChartedSpace (ℂ × F) (LogStrip Y × F) := prodChartedSpace ℂ (LogStrip Y) F F
  have ha : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, F) 1
      (fun p : LogStrip Y × F => A p.1.val) :=
    (logFunction_holomorphic Y A hA).comp contMDiff_fst
  have hs : ContMDiff (𝓘(ℂ, ℂ).prod 𝓘(ℂ, F)) 𝓘(ℂ, ℂ) 1
      (fun p : LogStrip Y × F => logShift Y n.toAdd p.1) :=
    (logShift_holomorphic Y n.toAdd).comp contMDiff_fst
  change ContMDiff 𝓘(ℂ, ℂ × F) 𝓘(ℂ, ℂ × F) 1
    (fun p : LogStrip Y × F => (logShift Y n.toAdd p.1,p.2+A (p.1.val+n.toAdd)-A p.1.val))
  rw [modelWithCornersSelf_prod]
  exact hs.prodMk ((contMDiff_snd.add ((logFunction_holomorphic Y A hA).comp hs)).sub ha)

include hA in
/-- The gauge quotient is an integer covering of the logarithmic product. -/
theorem gaugeOrbit_covering :
    letI := gaugeAction Y A
    IsQuotientCoveringMap (gaugeOrbitMk Y A) (Multiplicative ℤ) := by
  letI := gaugeAction Y A
  letI : ChartedSpace (ℂ × F) (LogStrip Y × F) := prodChartedSpace ℂ (LogStrip Y) F F
  refine { toIsQuotientMap := isQuotientMap_quotient_mk',
           continuous_const_smul := fun n => (gaugeAction_holomorphic Y A hA n).continuous,
           apply_eq_iff_mem_orbit := ?_, disjoint := ?_ }
  · intro p q
    rw [MulAction.mem_orbit_iff]
    change Quotient.mk (gaugeOrbitRel Y A) p = Quotient.mk (gaugeOrbitRel Y A) q ↔ _
    rw [Quotient.eq]
    constructor
    · rintro ⟨n,hn,hv⟩
      refine ⟨Multiplicative.ofAdd (-n), ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change q.1.val+(-n:ℤ) = p.1.val
        rw [hn]
        simp
      · change q.2 + A (q.1.val+(-n:ℤ))-A q.1.val = p.2
        have he : q.1.val+(-n:ℤ) = p.1.val := by rw [hn]; simp
        rw [he,hv]
        abel
    · rintro ⟨n,rfl⟩
      refine ⟨-n.toAdd, ?_, ?_⟩
      · change q.1.val = q.1.val+n.toAdd+(-n.toAdd:ℤ)
        simp
      · change q.2 = q.2+A (q.1.val+n.toAdd)-A q.1.val+A q.1.val-A (q.1.val+n.toAdd)
        abel
  · intro p
    let U : Set (LogStrip Y × F) := {x | |x.1.val.re-p.1.val.re| < 1/4}
    have hU : IsOpen U := isOpen_lt
      (((Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).sub continuous_const).abs)
      continuous_const
    refine ⟨U,hU.mem_nhds (by simp [U]), ?_⟩
    intro n hn
    obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hn
    have hx' : |x.1.val.re-p.1.val.re| < 1/4 := hx
    have hy' : |x.1.val.re+(n.toAdd:ℝ)-p.1.val.re| < 1/4 := by
      change |(x.1.val+(n.toAdd:ℂ)).re-p.1.val.re| < 1/4 at hy
      simpa only [Complex.add_re, Complex.intCast_re] using hy
    obtain ⟨hx1,hx2⟩ := abs_lt.mp hx'
    obtain ⟨hy1,hy2⟩ := abs_lt.mp hy'
    have hn1 : (-1:ℝ) < n.toAdd := by linarith
    have hn2 : (n.toAdd:ℝ) < 1 := by linarith
    have hi1 : (-1:ℤ) < n.toAdd := by exact_mod_cast hn1
    have hi2 : n.toAdd < (1:ℤ) := by exact_mod_cast hn2
    have he : n.toAdd = 0 := by omega
    exact Multiplicative.toAdd.injective he

def gaugeOrbitAtlas (hA : DifferentiableOn ℂ A (logStripOpen Y)) :
    Atlas (ℂ × F) (GaugeOrbit Y A) :=
  letI := gaugeAction Y A
  quotientAtlas (logProductAtlas (F := F) Y) (gaugeOrbit_covering Y A hA)
    (gaugeAction_holomorphic Y A hA)

theorem gaugeOrbitMk_localBiholomorphic :
    letI := (logProductAtlas (F := F) Y).charts
    letI := (gaugeOrbitAtlas Y A hA).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × F) 𝓘(ℂ, ℂ × F) 1
      (gaugeOrbitMk Y A) := by
  letI := gaugeAction Y A
  letI := (logProductAtlas (F := F) Y).charts
  letI := (logProductAtlas (F := F) Y).manifold
  exact (ComplexManifold.quotient_isManifold (gaugeOrbit_covering Y A hA)
    (gaugeAction_holomorphic Y A hA)).2

def logarithmicTranslationQuotient (hA : DifferentiableOn ℂ A (logStripOpen Y)) :
    GaugeOrbit Y A ≃ₜ GaugeOrbit Y (fun _ => (0:F)) :=
  Homeomorph.Quotient.congr (logarithmicTranslation Y A hA) (by
    intro p q
    change (∃ n : ℤ, q.1.val=p.1.val+n ∧ q.2=p.2+A q.1.val-A p.1.val) ↔
      ∃ n : ℤ, q.1.val=p.1.val+n ∧ q.2-A q.1.val=p.2-A p.1.val+0-0
    simp only [add_zero, sub_zero]
    constructor
    · rintro ⟨n, hn, hv⟩
      refine ⟨n, hn, ?_⟩
      rw [hv]
      abel
    · rintro ⟨n, hn, hv⟩
      refine ⟨n, hn, ?_⟩
      rw [sub_eq_iff_eq_add] at hv
      rw [hv]
      abel)

theorem logarithmicTranslationQuotient_mk (p : LogStrip Y × F) :
    logarithmicTranslationQuotient Y A hA (gaugeOrbitMk Y A p) =
      gaugeOrbitMk Y (fun _ => (0:F)) (logarithmicTranslation Y A hA p) := rfl

/-- The projection of the logarithmic product is holomorphic. -/
theorem gaugeOrbitMk_holomorphic :
    Hol (logProductAtlas (F := F) Y).charts (gaugeOrbitAtlas Y A hA).charts
      (gaugeOrbitMk Y A) := by
  letI := gaugeAction Y A
  exact (quotient_locally_biholomorphic (logProductAtlas (F := F) Y)
    (gaugeOrbit_covering Y A hA) (gaugeAction_holomorphic Y A hA)).1

/-- Holomorphy out of the gauge quotient is tested on the logarithmic product. -/
theorem gaugeOrbit_hol_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {Z : Type*} [TopologicalSpace Z] (b : Atlas G Z) (f : GaugeOrbit Y A → Z) :
    Hol (gaugeOrbitAtlas Y A hA).charts b.charts f ↔
      Hol (logProductAtlas (F := F) Y).charts b.charts (f ∘ gaugeOrbitMk Y A) := by
  letI := gaugeAction Y A
  exact quotient_hol_iff (logProductAtlas (F := F) Y) (gaugeOrbit_covering Y A hA)
    (gaugeAction_holomorphic Y A hA) b f

theorem logarithmicTranslationQuotient_biholomorphic :
    Bihol (gaugeOrbitAtlas Y A hA).charts
      (gaugeOrbitAtlas Y (fun _ => (0:F)) (by fun_prop)).charts
      (logarithmicTranslationQuotient Y A hA) := by
  let h0 : DifferentiableOn ℂ (fun _ : ℂ => (0:F)) (logStripOpen Y) := by fun_prop
  constructor
  · apply (gaugeOrbit_hol_iff Y A hA (gaugeOrbitAtlas Y (fun _ => (0:F)) h0) _).2
    letI := (logProductAtlas (F := F) Y).charts
    letI := (gaugeOrbitAtlas Y (fun _ => (0:F)) h0).charts
    exact (gaugeOrbitMk_holomorphic Y (fun _ => (0:F)) h0).comp
      (logarithmicTranslation_biholomorphic Y A hA).1
  · apply (gaugeOrbit_hol_iff Y (fun _ => (0:F)) h0 (gaugeOrbitAtlas Y A hA) _).2
    letI := (logProductAtlas (F := F) Y).charts
    letI := (gaugeOrbitAtlas Y A hA).charts
    exact (gaugeOrbitMk_holomorphic Y A hA).comp
      (logarithmicTranslation_biholomorphic Y A hA).2

theorem logarithmicTranslation_lattice_unchanged (p : LogStrip Y × F) (l : F) :
    logarithmicTranslation Y A hA (p.1,p.2+l) =
      ((logarithmicTranslation Y A hA p).1,(logarithmicTranslation Y A hA p).2+l) := by
  apply Prod.ext
  · rfl
  · change p.2+l-A p.1.val = p.2-A p.1.val+l
    abel
end
section
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem affineCuspGauge_peripheral (N : E →L[ℂ] E) (hN : N.comp N=0) (d : E)
    (Y : ℝ) (P : ℂ → E →L[ℂ] F) (hP : DifferentiableOn ℂ P (logStripOpen Y))
    (hcov : ∀ s ∈ logStripOpen Y, ∀ x, P (s+1) (x+N x)=P s x) :
    let A := fun s => P s (affineCuspPolynomial N d s)
    ∃ hA : DifferentiableOn ℂ A (logStripOpen Y),
      (∀ s : LogStrip Y, ∀ v : F,
        logarithmicTranslation Y A hA (⟨s.val+1,by
          change Y < (s.val+1).im
          simpa only [Complex.add_im, Complex.one_im, add_zero] using
            (show Y < s.val.im from s.property)⟩,v+P (s.val+1) d) =
          (⟨s.val+1,by
            change Y < (s.val+1).im
            simpa only [Complex.add_im, Complex.one_im, add_zero] using
            (show Y < s.val.im from s.property)⟩,v-A s.val)) ∧
      Bihol (gaugeOrbitAtlas Y A hA).charts
        (gaugeOrbitAtlas Y (fun _ => (0:F)) (by fun_prop)).charts
        (logarithmicTranslationQuotient Y A hA) := by
  let A := fun s => P s (affineCuspPolynomial N d s)
  let hA := affineCuspGauge_holomorphic N d (logStripOpen Y) P hP
  refine ⟨hA, ?_, logarithmicTranslationQuotient_biholomorphic Y A hA⟩
  intro s v
  apply Prod.ext
  · rfl
  · change v+P (s.val+1) d-P (s.val+1) (affineCuspPolynomial N d (s.val+1)) =
      v-P s.val (affineCuspPolynomial N d s.val)
    rw [affineCuspPolynomial_shift N hN, map_add, hcov s.val s.property]
    abel
end
end ComplexGeometry
end
