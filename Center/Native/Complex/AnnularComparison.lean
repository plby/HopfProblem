/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodOpenCenter
import Center.Native.Complex.Fan
import Lib.Geometry.Complex.Cusp.RealGauge
import Center.Native.Complex.CuspLift
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry
def nativeSigma (θ r : ℝ) : ℂ := θ-Complex.I*(Real.log r)/(2*Real.pi)
def nativeS (R θ r : ℝ) : ℂ := θ+Complex.I*(2*R/r)
def nativeVarpi (θ r : ℝ) : ℂ := (r:ℂ)*Complex.exp (2*Real.pi*Complex.I*θ)
def nativeQ (R θ r : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*nativeS R θ r)
def nativeBoundaryMk (θ : ℝ) (x : Center.Native.E 4) : Center.Native.MappingTorus :=
  Quotient.mk _ (Center.Native.toTorus x,θ)
def nativeUncorrectedPeriod (σ : ℂ) (x : Fin 4 → ℂ) : Fin 2 → ℂ :=
  (-σ • Center.Native.B₀.map (Int.cast : ℤ → ℂ)).mulVec ![x 0,x 1]+ ![x 2,x 3]
def nativeCapPeriodPoint (θ : ℝ) (r : Center.Native.Collar) (x : Center.Native.E 4) : Center.Native.ToricCap.Cap :=
  Center.Native.ToricCap.capMk ⟨Center.Native.ToricCap.torusMk (Center.Native.ToricCap.param (x,θ,r.val)),by
    change ‖Center.Native.ToricCap.height (Center.Native.ToricCap.torusMk _)‖ < 1
    rw [Center.Native.ToricCap.height_torusMk (Center.Native.ToricCap.param_ne_zero _),
      Center.Native.ToricCap.norm_param_two r.property.1]
    exact r.property.2⟩
structure NativeAnnularParameters (c : ℂ) where
  R : ℝ
  half_le : 1/2 ≤ R
  inner : ℝ
  outer : ℝ
  inner_positive : 0 < inner
  ordered : inner < outer
  outer_less_one : outer < 1
  disc : ∀ r ∈ Set.Icc inner outer, Real.exp (-4*Real.pi*R/r) < (nativeCuspData c).radius
theorem nativeAnnularParameters_exists (c : ℂ) (R : ℝ) (hR : 1/2 ≤ R) :
    ∃ P : NativeAnnularParameters c, P.R=R := by
  let L := 1+|Real.log (nativeCuspData c).radius|
  have hL : 0 < L := by dsimp [L]; positivity
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let b := min (1/2:ℝ) (2*Real.pi*R/L)
  have hb : 0 < b := lt_min (by norm_num) (by positivity)
  refine ⟨⟨R,hR,b/2,b,half_pos hb,half_lt_self hb,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩,rfl⟩
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (half_pos hb) ht.1
  have htL : t*L ≤ 2*Real.pi*R := (le_div_iff₀ hL).mp (le_trans ht.2 (min_le_right _ _))
  have hlog : -4*Real.pi*R/t < Real.log (nativeCuspData c).radius := by
    apply (div_lt_iff₀ ht0).mpr
    have ha := neg_abs_le (Real.log (nativeCuspData c).radius)
    have hh : -2*L < Real.log (nativeCuspData c).radius := by dsimp [L]; linarith [abs_nonneg (Real.log (nativeCuspData c).radius)]
    have hmul := mul_lt_mul_of_pos_right hh ht0
    nlinarith
  exact (Real.exp_lt_exp.mpr hlog).trans_eq (Real.exp_log (nativeCuspData c).positive)
variable {c : ℂ} (P : NativeAnnularParameters c)
def NativeCapAnnulus := {x : Center.Native.ToricCap.Cap // ‖Center.Native.ToricCap.capHeight x‖ ∈ Set.Ioo P.inner P.outer}
instance nativeCapAnnulusTopology : TopologicalSpace (NativeCapAnnulus P) :=
  inferInstanceAs (TopologicalSpace {x : Center.Native.ToricCap.Cap // ‖Center.Native.ToricCap.capHeight x‖ ∈ Set.Ioo P.inner P.outer})
def nativeCapAnnulusCharts : ChartedSpace Center.Native.ModelSpace (NativeCapAnnulus P) := by
  exact inferInstanceAs (ChartedSpace Center.Native.ModelSpace
    (⟨{x : Center.Native.ToricCap.Cap | ‖Center.Native.ToricCap.capHeight x‖ ∈ Set.Ioo P.inner P.outer},by exact isOpen_Ioo.preimage Center.Native.ToricCap.continuous_capHeight.norm⟩ : TopologicalSpace.Opens Center.Native.ToricCap.Cap))
abbrev NativeBoundaryAnnulus := Center.Native.MappingTorus × Set.Ioo P.inner P.outer
def nativeAnnularCollar : NativeBoundaryAnnulus P → Center.Native.ToricCap.Cap :=
  fun p => Center.Native.ToricCap.collar (p.1,⟨p.2.val,by exact ⟨P.inner_positive.trans p.2.property.1,p.2.property.2.trans P.outer_less_one⟩⟩)
private theorem nativeAnnularInclusion_open : IsOpenEmbedding
    (fun p : NativeBoundaryAnnulus P => (p.1,(⟨p.2.val,by exact ⟨P.inner_positive.trans p.2.property.1,
      p.2.property.2.trans P.outer_less_one⟩⟩ : Center.Native.Collar))) := by
  have h : IsOpenEmbedding (fun r : Set.Ioo P.inner P.outer =>
      (⟨r.val,⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩ : Center.Native.Collar)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · fun_prop
    · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
    · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _
  exact IsOpenEmbedding.id.prodMap h

private theorem nativeAnnularCollar_open : IsOpenEmbedding (nativeAnnularCollar P) :=
  Center.Native.ToricCap.collar_isOpenEmbedding.comp (nativeAnnularInclusion_open P)

private theorem nativeAnnularCollar_range : Set.range (nativeAnnularCollar P)=
    {x | ‖Center.Native.ToricCap.capHeight x‖ ∈ Set.Ioo P.inner P.outer} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    simpa only [Set.mem_ofPred_eq,nativeAnnularCollar,Center.Native.ToricCap.norm_capHeight_collar] using p.2.property
  · intro hx
    obtain ⟨q,hq⟩ := Center.Native.ToricCap.exists_collar_eq
      (norm_pos_iff.mp (P.inner_positive.trans hx.1))
    have hr : (q.2:ℝ) ∈ Set.Ioo P.inner P.outer := by
      rw [← Center.Native.ToricCap.norm_capHeight_collar q,hq]; exact hx
    exact ⟨(q.1,⟨q.2.val,hr⟩),hq⟩

def nativeCollarAnnulusHomeomorph : NativeBoundaryAnnulus P ≃ₜ NativeCapAnnulus P :=
  (nativeAnnularCollar_open P).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (nativeAnnularCollar_range P))
theorem nativeCollarAnnulusHomeomorph_apply (p : NativeBoundaryAnnulus P) :
    (nativeCollarAnnulusHomeomorph P p).val=nativeAnnularCollar P p := rfl
def nativeAnnularEmbedding : NativeBoundaryAnnulus P → Center.Native.OpenCenter :=
  fun p => Center.Native.cuspEnd P.R (by linarith [P.half_le]) (p.1,⟨p.2.val,by exact ⟨P.inner_positive.trans p.2.property.1,p.2.property.2.trans P.outer_less_one⟩⟩)
def NativeCuspAnnulus := {x : Center.Native.OpenCenter // x ∈ Set.range (nativeAnnularEmbedding P)}
instance nativeCuspAnnulusTopology : TopologicalSpace (NativeCuspAnnulus P) :=
  inferInstanceAs (TopologicalSpace {x : Center.Native.OpenCenter // x ∈ Set.range (nativeAnnularEmbedding P)})
private theorem nativeAnnularEmbedding_open : IsOpenEmbedding (nativeAnnularEmbedding P) :=
  (Center.Native.cuspEnd_isOpenEmbedding (by linarith [P.half_le])
    (Center.Native.horoballPreciselyInvariant P.half_le)).comp (nativeAnnularInclusion_open P)

def nativeCuspAnnulusHomeomorph : NativeBoundaryAnnulus P ≃ₜ NativeCuspAnnulus P :=
  (nativeAnnularEmbedding_open P).isEmbedding.toHomeomorph
theorem nativeCuspAnnulusHomeomorph_apply (p : NativeBoundaryAnnulus P) :
    (nativeCuspAnnulusHomeomorph P p).val=nativeAnnularEmbedding P p := rfl
variable (hc : AdmissibleConstant c)
def correctedCuspHeight : CuspToricQuotient (nativeCuspPeriodData c hc) → ℂ := by
  letI := cuspToricAction (nativeCuspPeriodData c hc)
  exact Quotient.lift (fun p : ToricOpen 2 (nativeCuspPeriodData c hc).radius => p.val.2) (by
    intro p q h
    obtain ⟨g,hg⟩ := (MulAction.mem_orbit_iff).mp h
    exact (congrArg (fun x : ToricOpen 2 (nativeCuspPeriodData c hc).radius => x.val.2) hg).symm)
theorem correctedCuspHeight_mk (p : ToricOpen 2 (nativeCuspPeriodData c hc).radius) :
    correctedCuspHeight hc (cuspToricMk (nativeCuspPeriodData c hc) p)=p.val.2 := rfl
def correctedNativeRadius (q : CuspToricQuotient (nativeCuspPeriodData c hc)) : ℝ :=
  -4*Real.pi*P.R/Real.log ‖correctedCuspHeight hc q‖
def CorrectedAnnulus := {x : CuspToricQuotient (nativeCuspPeriodData c hc) //
    correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer}
instance correctedAnnulusTopology : TopologicalSpace (CorrectedAnnulus P hc) :=
  inferInstanceAs (TopologicalSpace {x : CuspToricQuotient (nativeCuspPeriodData c hc) // correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer})

private theorem correctedCuspHeight_continuous : Continuous (correctedCuspHeight hc) := by
  exact (continuous_snd.comp continuous_subtype_val).quotient_lift _

private theorem correctedCuspHeight_bounds (x : CuspToricQuotient (nativeCuspPeriodData c hc)) :
    0 < ‖correctedCuspHeight hc x‖ ∧ ‖correctedCuspHeight hc x‖ < (nativeCuspPeriodData c hc).radius := by
  induction x using Quotient.inductionOn with
  | h p => exact p.property.2

private theorem correctedNativeRadius_continuous : Continuous (correctedNativeRadius P hc) := by
  apply continuous_const.div
  · exact (correctedCuspHeight_continuous hc).norm.log (fun x => ne_of_gt (correctedCuspHeight_bounds hc x).1)
  · intro x
    exact ne_of_lt (Real.log_neg (correctedCuspHeight_bounds hc x).1
      ((correctedCuspHeight_bounds hc x).2.trans (nativeCuspPeriodData c hc).less_one))

private theorem correctedAnnulus_open : IsOpen {x | correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer} :=
  isOpen_Ioo.preimage (correctedNativeRadius_continuous P hc)

def correctedAnnulusAtlas : Atlas ((Fin 2 → ℂ) × ℂ) (CorrectedAnnulus P hc) where
  charts := by
    letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
    exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
      (⟨{x | correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer},by exact correctedAnnulus_open P hc⟩ : TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))
  manifold := by
    letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
    letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).manifold
    exact inferInstanceAs (IsManifold 𝓘(ℂ,((Fin 2 → ℂ) × ℂ)) 1
      (⟨{x | correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer},correctedAnnulus_open P hc⟩ :
        TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))
def nativeCuspAnnulusAtlas (hc : AdmissibleConstant c) : Atlas (EuclideanSpace ℂ (Fin 3)) (NativeCuspAnnulus P) where
  charts := by
    letI := (constructedOpenAtlas c hc).charts
    exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3))
      (⟨Set.range (nativeAnnularEmbedding P),by exact (nativeAnnularEmbedding_open P).isOpen_range⟩ : TopologicalSpace.Opens Center.Native.OpenCenter))
  manifold := by
    letI := (constructedOpenAtlas c hc).charts
    letI := (constructedOpenAtlas c hc).manifold
    exact inferInstanceAs (IsManifold 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1
      (⟨Set.range (nativeAnnularEmbedding P),(nativeAnnularEmbedding_open P).isOpen_range⟩ :
        TopologicalSpace.Opens Center.Native.OpenCenter))
private theorem nativeQ_norm (R θ r : ℝ) :
    ‖nativeQ R θ r‖=Real.exp (-4*Real.pi*R/r) := by
  rw [nativeQ,cuspExp_norm]
  congr 1
  have hs : nativeS R θ r=(θ:ℂ)+Complex.I*((2*R/r:ℝ):ℂ) := by push_cast; rfl
  rw [hs]
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,zero_mul,zero_add,one_mul]
  ring

private theorem correctedPeriodPoint_mem (θ : ℝ) (r : Set.Ioo P.inner P.outer) (v : Center.Native.E 4) :
    ((fun j => Complex.exp (2*Real.pi*Complex.I*nativeLogPeriodMap c (nativeS P.R θ r.val)
      (realForm.embed v) j)),nativeQ P.R θ r.val) ∈ toricOpenSet 2 (nativeCuspPeriodData c hc).radius := by
  refine ⟨fun j => Complex.exp_ne_zero _,?_,?_⟩
  · rw [nativeQ_norm]; exact Real.exp_pos _
  · rw [nativeQ_norm]; exact P.disc r.val ⟨le_of_lt r.property.1,le_of_lt r.property.2⟩

private theorem correctedPeriodPoint_radius (θ : ℝ) (r : Set.Ioo P.inner P.outer) (v : Center.Native.E 4) :
    correctedNativeRadius P hc (cuspToricMk (nativeCuspPeriodData c hc)
      ⟨_,correctedPeriodPoint_mem P hc θ r v⟩)=r.val := by
  rw [correctedNativeRadius,correctedCuspHeight_mk,nativeQ_norm,Real.log_exp]
  have hR : P.R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le)
  have hr : r.val ≠ 0 := ne_of_gt (P.inner_positive.trans r.property.1)
  field_simp

private theorem nativeCapPeriodPoint_norm (θ : ℝ) (r : Center.Native.Collar) (v : Center.Native.E 4) :
    ‖Center.Native.ToricCap.capHeight (nativeCapPeriodPoint θ r v)‖=r.val := by
  change ‖Center.Native.ToricCap.height (Center.Native.ToricCap.torusMk _)‖=r.val
  rw [Center.Native.ToricCap.height_torusMk (Center.Native.ToricCap.param_ne_zero _),
    Center.Native.ToricCap.norm_param_two r.property.1]

def correctedRealPeriodPoint (θ : ℝ) (r : Set.Ioo P.inner P.outer) (v : Center.Native.E 4) : CorrectedAnnulus P hc :=
  ⟨cuspToricMk (nativeCuspPeriodData c hc)
    ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*nativeLogPeriodMap c (nativeS P.R θ r.val) (realForm.embed v) j)),
      nativeQ P.R θ r.val),by exact correctedPeriodPoint_mem P hc θ r v⟩,by
    rw [correctedPeriodPoint_radius P hc]; exact r.property⟩
def nativeRealPeriodPoint (θ : ℝ) (r : Set.Ioo P.inner P.outer) (v : Center.Native.E 4) : NativeCapAnnulus P :=
  ⟨nativeCapPeriodPoint θ ⟨r.val,by exact ⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩ v,by
    rw [nativeCapPeriodPoint_norm]; exact r.property⟩
def nativeBoundaryDelta (c : ℂ) (R θ r : ℝ) : Center.Native.E 4 :=
  let s := nativeS R θ r
  let Z := -s • Center.Native.B₀.map (Int.cast : ℤ → ℂ)+nativeCuspCorrection c (nativeQ R θ r)
  let v := nativeLogPeriodMap c s (nativeCuspPolynomial s-nativeCuspPolynomial θ)
  let δ := realGraphInverse Z v
  ![δ.1 0,δ.1 1,δ.2 0,δ.2 1]
theorem nativeCollar_formula (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeAnnularCollar P (nativeBoundaryMk θ x,r)=
      nativeCapPeriodPoint θ ⟨r.val,by exact ⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩ (x-(fun i => (nativeCuspPolynomial θ i).re)) := by
  rw [nativeAnnularCollar,nativeBoundaryMk,Center.Native.ToricCap.collar_mk_toTorus]
  have he : Center.Native.ToricCap.isotopy θ= -(fun i => (nativeCuspPolynomial θ i).re) := by
    rw [Center.Native.ToricCap.isotopy,nativeCuspShift_coordinates]
    ext i
    fin_cases i <;> simp [Center.Native.ToricCap.nilpotent,nativeCuspPolynomial,
      pow_two,Complex.mul_re,Complex.sub_re] <;> ring
  unfold Center.Native.ToricCap.collarLift nativeCapPeriodPoint
  congr 1
  apply Subtype.ext
  simp only [Center.Native.ToricCap.collarTube_val,Center.Native.ToricCap.affineParam,he,sub_eq_add_neg]
theorem nativeCollar_original_logarithms (θ r : ℝ) (v : Center.Native.E 4) :
    Center.Native.ToricCap.param (v,θ,r)=
      ![Complex.exp (2*Real.pi*Complex.I*nativeUncorrectedPeriod (nativeSigma θ r) (realForm.embed v) 0),
        Complex.exp (2*Real.pi*Complex.I*nativeUncorrectedPeriod (nativeSigma θ r) (realForm.embed v) 1),
        Complex.exp (2*Real.pi*Complex.I*nativeSigma θ r)] := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  ext i
  fin_cases i <;> simp only [Center.Native.ToricCap.param,Center.Native.ToricCap.logParam,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  all_goals congr 1
  all_goals simp [nativeUncorrectedPeriod,nativeSigma,Center.Native.B₀,realForm,piOfRealCLM,
    Center.Native.ToricCap.logHeight,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring
theorem nativeAnnular_coordinates (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    cuspParameter (Center.Native.horoPoint P.R (by linarith [P.half_le]) θ ⟨r.val,by exact ⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩)=nativeS P.R θ r.val ∧
    Complex.exp (2*Real.pi*Complex.I*nativeSigma θ r.val)=nativeVarpi θ r.val ∧
    nativeQ P.R θ r.val=(Real.exp (-4*Real.pi*P.R/r.val):ℂ)*Complex.exp (2*Real.pi*Complex.I*θ) := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨?_,?_,?_⟩
  · rw [cuspParameter,Center.Native.cuspCoord_horoPoint]
    simp only [nativeS,Complex.ofReal_div,Complex.ofReal_ofNat]
    ring
  · have he : 2*(Real.pi:ℂ)*Complex.I*nativeSigma θ r.val=
        (Real.log r.val:ℂ)+2*Real.pi*Complex.I*θ := by
      unfold nativeSigma
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [he,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (P.inner_positive.trans r.property.1)]
    rfl
  · have he : 2*(Real.pi:ℂ)*Complex.I*nativeS P.R θ r.val=
        ((-4*Real.pi*P.R/r.val:ℝ):ℂ)+2*Real.pi*Complex.I*θ := by
      unfold nativeS
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [nativeQ,he,Complex.exp_add,Complex.ofReal_exp]

private def nativeAnnularBase (θ : ℝ) (r : Set.Ioo P.inner P.outer) : UpperHalfPlane :=
  Center.Native.horoPoint P.R (by linarith [P.half_le]) θ
    ⟨r.val,⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩

private theorem nativeAnnularBase_parameter (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    cuspParameter (nativeAnnularBase P θ r)=nativeS P.R θ r.val := (nativeAnnular_coordinates P θ r).1

private theorem nativeAnnularBase_disc (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    ‖cuspExponential (nativeAnnularBase P θ r)‖ < (nativeCuspData c).radius := by
  rw [cuspExponential,nativeAnnularBase_parameter]
  change ‖nativeQ P.R θ r.val‖ < _
  rw [nativeQ_norm]
  exact P.disc r.val ⟨le_of_lt r.property.1,le_of_lt r.property.2⟩

private theorem nativeAnnularFrame (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    (constructedQuotientFrame c hc).matrix (nativeAnnularBase P θ r)=
      nativeLogPeriodMap c (nativeS P.R θ r.val) := by
  ext v i
  change (periodMatrix (scalarLift _) (firstAffineFunction _) (shiftedSecond c _)).mulVec v i=_
  rw [nativeLogPeriodMap_apply,← nativeAnnularBase_parameter P θ r,
    nativeLogPeriod_original_columns c _ (nativeAnnularBase_disc P θ r)]

private def nativeAnnularLinear (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    Center.Native.E 4 ≃L[ℝ] (Fin 2 → ℂ) :=
  frameRealEquiv (constructedPeriodInput c hc).periods (constructedQuotientFrame c hc)
    (nativeAnnularBase P θ r) (by trivial)

private theorem nativeAnnularLinear_apply (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeAnnularLinear P hc θ r x=nativeLogPeriodMap c (nativeS P.R θ r.val) (realForm.embed x) := by
  change (constructedQuotientFrame c hc).matrix (nativeAnnularBase P θ r) (realForm.embed x)=_
  rw [nativeAnnularFrame]

private theorem nativeAnnularStrip (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeS P.R θ r.val ∈ logStripOpen (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)) := by
  have h := P.disc r.val ⟨le_of_lt r.property.1,le_of_lt r.property.2⟩
  rw [← Real.exp_log (nativeCuspData c).positive,Real.exp_lt_exp] at h
  have hr := P.inner_positive.trans r.property.1
  have hs : (nativeS P.R θ r.val).im=2*P.R/r.val := by
    have he : nativeS P.R θ r.val=(θ:ℂ)+Complex.I*((2*P.R/r.val:ℝ):ℂ) := by push_cast; rfl
    rw [he]; simp
  change -Real.log (nativeCuspData c).radius/(2*Real.pi) < (nativeS P.R θ r.val).im
  rw [hs]
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*Real.pi)).mpr
  nlinarith [show -4*Real.pi*P.R/r.val= -(2*P.R/r.val)*(2*Real.pi) by ring]

private def nativeCorrectedPoint (θ : ℝ) (r : Set.Ioo P.inner P.outer) (w : Fin 2 → ℂ) : CorrectedAnnulus P hc :=
  ⟨cuspToricMk (nativeCuspPeriodData c hc) (cuspExpPoint (nativeCuspPeriodData c hc)
    (⟨nativeS P.R θ r.val,nativeAnnularStrip P hc θ r⟩,w)),by
    change -4*Real.pi*P.R/Real.log ‖nativeQ P.R θ r.val‖ ∈ Set.Ioo P.inner P.outer
    rw [nativeQ_norm,Real.log_exp]
    have hR : P.R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le)
    have hr : r.val ≠ 0 := ne_of_gt (P.inner_positive.trans r.property.1)
    have he : -4*Real.pi*P.R/(-4*Real.pi*P.R/r.val)=r.val := by field_simp
    rw [he]; exact r.property⟩

private def nativeGaugePoint (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) : CorrectedAnnulus P hc :=
  nativeCorrectedPoint P hc θ r (nativeAnnularLinear P hc θ r x-A θ r)

private theorem nativeAnnularLinear_integral (θ : ℝ) (r : Set.Ioo P.inner P.outer) (l : Fin 4 → ℤ) :
    nativeAnnularLinear P hc θ r (fun i => (l i:ℝ))=
      (fun j : Fin 2 => (if j=0 then (l 2:ℂ) else l 3))+
      (cuspGraphMatrix (nativeCuspPeriodData c hc) (nativeS P.R θ r.val)).mulVec
        (fun j : Fin 2 => (if j=0 then (l 0:ℂ) else l 1)) := by
  rw [nativeAnnularLinear_apply,nativeLogPeriodMap_apply]
  ext i
  fin_cases i <;> simp [nativeLogPeriodMatrix,cuspGraphMatrix,nativeCuspPeriodData,realForm,piOfRealCLM,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring

private theorem nativeGaugePoint_add_int (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) (l : Fin 4 → ℤ) :
    nativeGaugePoint P hc A θ r (x+fun i => (l i:ℝ))=nativeGaugePoint P hc A θ r x := by
  apply Subtype.ext
  apply Eq.symm
  apply (cuspLog_equiv_toric (nativeCuspPeriodData c hc) _ _).mp
  refine ⟨0,![l 2,l 3],![l 0,l 1],by simp,?_⟩
  change nativeAnnularLinear P hc θ r (x+fun i => (l i:ℝ))-A θ r=_
  rw [map_add,nativeAnnularLinear_integral]
  have h₀ : (fun j : Fin 2 => ((![l 0,l 1] j:ℤ):ℂ))=fun j : Fin 2 => if j=0 then (l 0:ℂ) else l 1 := by
    ext j; fin_cases j <;> simp
  have h₁ : (fun j : Fin 2 => ((![l 2,l 3] j:ℤ):ℂ))=fun j : Fin 2 => if j=0 then (l 2:ℂ) else l 3 := by
    ext j; fin_cases j <;> simp
  rw [h₀,h₁]
  ext j
  dsimp only [nativeGaugePoint,nativeCorrectedPoint,Prod.fst,Prod.snd,Pi.add_apply,Pi.sub_apply]
  ring

private theorem nativeS_shift (R θ r : ℝ) : nativeS R (θ+1) r=nativeS R θ r+1 := by
  simp only [nativeS,Complex.ofReal_add,Complex.ofReal_one]
  ring

private theorem nativeAnnularLinear_monodromy (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeAnnularLinear P hc (θ+1) r ((Center.Native.realMat Center.Native.M₀).mulVec x)=
      nativeAnnularLinear P hc θ r x := by
  rw [nativeAnnularLinear_apply,nativeAnnularLinear_apply,nativeS_shift]
  have he : realForm.embed ((Center.Native.realMat Center.Native.M₀).mulVec x)=
      (Center.Native.M₀.map (Int.cast : ℤ → ℂ)).mulVec (realForm.embed x) := by
    ext i
    fin_cases i <;> simp [realForm,piOfRealCLM,Center.Native.realMat,Center.Native.M₀,
      Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  rw [he,nativeLogPeriodMap_apply,nativeLogPeriodMap_apply,Matrix.mulVec_mulVec,nativeLogPeriod_shift]

private theorem nativeGaugePoint_shift (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeGaugePoint P hc A (θ+1) r ((Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift)=
      nativeGaugePoint P hc A θ r x := by
  have hw : nativeAnnularLinear P hc (θ+1) r
      ((Center.Native.realMat Center.Native.M₀).mulVec x+Center.Native.paperData.cuspShift)-A (θ+1) r=
        nativeAnnularLinear P hc θ r x-A θ r := by
    rw [map_add,nativeAnnularLinear_monodromy,hA]
    abel
  apply Subtype.ext
  apply Eq.symm
  apply (cuspLog_equiv_toric (nativeCuspPeriodData c hc) _ _).mp
  refine ⟨1,0,0,?_,?_⟩
  · simpa using nativeS_shift P.R θ r.val
  · change nativeAnnularLinear P hc (θ+1) r _-A (θ+1) r=_
    rw [hw]
    ext j
    fin_cases j <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_def]

private def nativeGaugeTorus (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.Torus 4) : CorrectedAnnulus P hc :=
  nativeGaugePoint P hc A θ r (Classical.choose (Center.Native.toTorus_surjective x))

private theorem nativeGaugeTorus_toTorus (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeGaugeTorus P hc A θ r (Center.Native.toTorus x)=nativeGaugePoint P hc A θ r x := by
  unfold nativeGaugeTorus
  obtain ⟨l,hl⟩ := Center.Native.exists_int_of_toTorus_eq
    (Classical.choose_spec (Center.Native.toTorus_surjective (Center.Native.toTorus x)))
  rw [hl,nativeGaugePoint_add_int]

private theorem nativeGaugeTorus_glue (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (p : Center.Native.Torus 4 × ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeGaugeTorus P hc A (Center.Native.glueHomeo p).2 r (Center.Native.glueHomeo p).1=
      nativeGaugeTorus P hc A p.2 r p.1 := by
  obtain ⟨x,hx⟩ := Center.Native.toTorus_surjective p.1
  rw [Center.Native.glueHomeo_apply,← hx,Center.Native.ToricCap.cuspMap_toTorus,
    nativeGaugeTorus_toTorus,nativeGaugeTorus_toTorus]
  exact nativeGaugePoint_shift P hc A hA p.2 r x

private def nativeGaugeBoundary (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (p : NativeBoundaryAnnulus P) : CorrectedAnnulus P hc :=
  Quotient.liftOn' p.1 (fun q => nativeGaugeTorus P hc A q.2 p.2 q.1) (by
    intro q q' h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
    obtain ⟨g,k,rfl⟩ := g
    simp only [Center.Native.glueAction,zpowersHom_apply] at hg
    change (Center.Native.glueHomeo^k.toAdd) q'=q at hg
    rw [← hg]
    exact Center.Native.glueHomeo.zpow_invariant (fun q => nativeGaugeTorus P hc A q.2 p.2 q.1)
      (fun q => nativeGaugeTorus_glue P hc A hA q p.2) _ q')

private theorem nativeGaugeBoundary_mk (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeGaugeBoundary P hc A hA (nativeBoundaryMk θ x,r)=nativeGaugePoint P hc A θ r x :=
  nativeGaugeTorus_toTorus P hc A θ r x

private theorem nativeGaugePoint_radius (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    correctedNativeRadius P hc (nativeGaugePoint P hc A θ r x).val=r.val := by
  change -4*Real.pi*P.R/Real.log ‖nativeQ P.R θ r.val‖=r.val
  rw [nativeQ_norm,Real.log_exp]
  have hR : P.R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le)
  have hr : r.val ≠ 0 := ne_of_gt (P.inner_positive.trans r.property.1)
  field_simp

private theorem nativeGaugePoint_torus (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x y : Center.Native.E 4)
    (h : nativeGaugePoint P hc A θ r x=nativeGaugePoint P hc A θ r y) :
    Center.Native.toTorus x=Center.Native.toTorus y := by
  obtain ⟨k,n,m,_,hw⟩ := (cuspLog_equiv_toric (nativeCuspPeriodData c hc) _ _).mpr
    (congrArg Subtype.val h)
  let l : Fin 4 → ℤ := ![m 0,m 1,n 0,n 1]
  have hi : nativeAnnularLinear P hc θ r (fun i => (l i:ℝ))=
      (fun j => (n j:ℂ))+(cuspGraphMatrix (nativeCuspPeriodData c hc) (nativeS P.R θ r.val)).mulVec (fun j => (m j:ℂ)) := by
    rw [nativeAnnularLinear_integral]
    have hn : (fun j : Fin 2 => if j=0 then (l 2:ℂ) else l 3)=fun j => (n j:ℂ) := by
      ext j; fin_cases j <;> simp [l]
    have hm : (fun j : Fin 2 => if j=0 then (l 0:ℂ) else l 1)=fun j => (m j:ℂ) := by
      ext j; fin_cases j <;> simp [l]
    rw [hn,hm]
  have hy : y=x+fun i => (l i:ℝ) := by
    apply (nativeAnnularLinear P hc θ r).injective
    rw [map_add,hi]
    change nativeAnnularLinear P hc θ r y-A θ r=
      nativeAnnularLinear P hc θ r x-A θ r+(fun j => (n j:ℂ))+_ at hw
    calc
      _ = (nativeAnnularLinear P hc θ r y-A θ r)+A θ r := (sub_add_cancel _ _).symm
      _ = (nativeAnnularLinear P hc θ r x-A θ r+(fun j => (n j:ℂ))+
          (cuspGraphMatrix (nativeCuspPeriodData c hc) (nativeS P.R θ r.val)).mulVec (fun j => (m j:ℂ)))+A θ r := congrArg (fun v => v+A θ r) hw
      _ = _ := by abel

  rw [hy,Center.Native.toTorus_add,Center.Native.toTorus_intCast,add_zero]

private theorem nativeGaugeTorus_injective (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) : Injective (nativeGaugeTorus P hc A θ r) := by
  intro x y h
  obtain ⟨u,rfl⟩ := Center.Native.toTorus_surjective x
  obtain ⟨v,rfl⟩ := Center.Native.toTorus_surjective y
  rw [nativeGaugeTorus_toTorus,nativeGaugeTorus_toTorus] at h
  exact nativeGaugePoint_torus P hc A θ r u v h

private theorem nativeGaugeTorus_radius (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.Torus 4) :
    correctedNativeRadius P hc (nativeGaugeTorus P hc A θ r x).val=r.val := by
  obtain ⟨v,rfl⟩ := Center.Native.toTorus_surjective x
  rw [nativeGaugeTorus_toTorus,nativeGaugePoint_radius]

private theorem nativeGaugeBoundary_injective (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift) :
    Injective (nativeGaugeBoundary P hc A hA) := by
  rintro ⟨p,r⟩ ⟨q,t⟩ h
  induction p using Quotient.inductionOn with
  | h p =>
    induction q using Quotient.inductionOn with
    | h q =>
      change nativeGaugeTorus P hc A p.2 r p.1=nativeGaugeTorus P hc A q.2 t q.1 at h
      have hr := congrArg (fun x : CorrectedAnnulus P hc => correctedNativeRadius P hc x.val) h
      rw [nativeGaugeTorus_radius,nativeGaugeTorus_radius] at hr
      have hrt : r=t := Subtype.ext hr
      subst t
      have hq := congrArg (fun x : CorrectedAnnulus P hc => correctedCuspHeight hc x.val) h
      change Complex.exp (2*Real.pi*Complex.I*nativeS P.R p.2 r.val)=
        Complex.exp (2*Real.pi*Complex.I*nativeS P.R q.2 r.val) at hq
      obtain ⟨k,hk⟩ := (cuspExp_eq_iff _ _).mp hq
      have hθ : p.2=q.2+k := by
        have hh := congrArg Complex.re hk
        simpa [nativeS,Complex.mul_re,Complex.mul_im,Complex.div_re] using hh
      have hs : ((Center.Native.glueHomeo^k) q).2=p.2 := by
        rw [Center.Native.glueHomeo_zpow_snd,← hθ]
      have hg := Center.Native.glueHomeo.zpow_invariant
        (fun q => nativeGaugeTorus P hc A q.2 r q.1)
        (fun q => nativeGaugeTorus_glue P hc A hA q r) k q
      rw [hs] at hg
      have he : p=(Center.Native.glueHomeo^k) q := Prod.ext
        (nativeGaugeTorus_injective P hc A p.2 r (h.trans hg.symm)) hs.symm
      apply congrArg (fun z : Center.Native.MappingTorus => (z,r))
      apply Quotient.sound
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨⟨Center.Native.glueHomeo^k,⟨Multiplicative.ofAdd k,by simp [Center.Native.glueAction]⟩⟩,he.symm⟩

private theorem nativeGaugeBoundary_surjective (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift) :
    Surjective (nativeGaugeBoundary P hc A hA) := by
  rintro ⟨q,hq⟩
  induction q using Quotient.inductionOn with
  | h p =>
    obtain ⟨⟨s,w⟩,rfl⟩ := cuspExpPoint_surjective (nativeCuspPeriodData c hc) p
    let r : Set.Ioo P.inner P.outer := ⟨correctedNativeRadius P hc
      (cuspToricMk (nativeCuspPeriodData c hc) (cuspExpPoint (nativeCuspPeriodData c hc) (s,w))),hq⟩
    have hR : P.R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le)
    have hs0 : 0 < s.val.im := by
      have hs := s.property
      change -Real.log (nativeCuspData c).radius/(2*Real.pi) < s.val.im at hs
      exact lt_trans (div_pos (neg_pos.mpr (Real.log_neg (nativeCuspData c).positive (nativeCuspData c).less_one)) (by positivity)) hs
    have hr : r.val=2*P.R/s.val.im := by
      change -4*Real.pi*P.R/Real.log ‖Complex.exp (2*Real.pi*Complex.I*s.val)‖=2*P.R/s.val.im
      rw [cuspExp_norm,Real.log_exp]
      field_simp
      ring
    have hs : nativeS P.R s.val.re r.val=s.val := by
      rw [nativeS,hr]
      have he : 2*(P.R:ℂ)/((2*P.R/s.val.im:ℝ):ℂ)=(s.val.im:ℂ) := by
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hR]
      rw [he]
      simpa only [mul_comm] using Complex.re_add_im s.val
    let x := (nativeAnnularLinear P hc s.val.re r).symm (w+A s.val.re r)
    refine ⟨(nativeBoundaryMk s.val.re x,r),?_⟩
    rw [nativeGaugeBoundary_mk]
    apply Subtype.ext
    change cuspToricMk _ (cuspExpPoint _ (⟨nativeS P.R s.val.re r.val,_⟩,
      nativeAnnularLinear P hc s.val.re r x-A s.val.re r))=cuspToricMk _ (cuspExpPoint _ (s,w))
    have hx : nativeAnnularLinear P hc s.val.re r x-A s.val.re r=w := by
      rw [show nativeAnnularLinear P hc s.val.re r x=w+A s.val.re r from
        (nativeAnnularLinear P hc s.val.re r).apply_symm_apply _,add_sub_cancel_right]
    congr 2
    exact Prod.ext (Subtype.ext hs) hx

private theorem nativeS_parts (R θ r : ℝ) : (nativeS R θ r).re=θ ∧ (nativeS R θ r).im=2*R/r := by
  have h : nativeS R θ r=(θ:ℂ)+Complex.I*((2*R/r:ℝ):ℂ) := by push_cast; rfl
  rw [h]; simp

private theorem nativeAnnularBase_continuous :
    Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => nativeAnnularBase P p.1 p.2) := by
  apply Center.Native.Continuous.horoPoint
  · exact continuous_fst
  · fun_prop

private theorem nativeAnnularLinear_continuous : Continuous
    (fun p : ℝ × Set.Ioo P.inner P.outer => (nativeAnnularLinear P hc p.1 p.2).toContinuousLinearMap) := by
  have hQ : Continuous (constructedQuotientFrame c hc).matrix :=
    continuousOn_univ.mp (constructedQuotientFrame c hc).holomorphic.continuousOn
  change Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => restrictEmbed realForm
    ((constructedQuotientFrame c hc).matrix (nativeAnnularBase P p.1 p.2)))
  exact (restrictEmbed (F := Fin 2 → ℂ) realForm).continuous.comp
    (hQ.comp (nativeAnnularBase_continuous P))

private theorem nativeAnnularLinear_inverse_continuous : Continuous
    (fun p : (ℝ × Set.Ioo P.inner P.outer) × (Fin 2 → ℂ) => (nativeAnnularLinear P hc p.1.1 p.1.2).symm p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hi := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1) (nativeAnnularLinear P hc p.1.1 p.1.2)).continuousAt
  have h := (hi.comp (x := p) ((nativeAnnularLinear_continuous P hc).comp continuous_fst).continuousAt).clm_apply continuousAt_snd
  simpa only [Function.comp_apply,ContinuousLinearMap.inverse_equiv,ContinuousLinearEquiv.coe_coe] using h

private def nativeGaugeCoordinates (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hAc : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => A p.1 p.2)) :
    ((Center.Native.E 4 × ℝ) × Set.Ioo P.inner P.outer) ≃ₜ
      ((ℝ × Set.Ioo P.inner P.outer) × (Fin 2 → ℂ)) where
  toFun p := ((p.1.2,p.2),nativeAnnularLinear P hc p.1.2 p.2 p.1.1-A p.1.2 p.2)
  invFun p := (((nativeAnnularLinear P hc p.1.1 p.1.2).symm (p.2+A p.1.1 p.1.2),p.1.1),p.1.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by
    have hb : Continuous (fun p : (Center.Native.E 4 × ℝ) × Set.Ioo P.inner P.outer => (p.1.2,p.2)) := by fun_prop
    exact hb.prodMk (((nativeAnnularLinear_continuous P hc).comp hb).clm_apply (by fun_prop) |>.sub (hAc.comp hb))
  continuous_invFun := by
    have hi := (nativeAnnularLinear_inverse_continuous P hc).comp
      (continuous_fst.prodMk (continuous_snd.add (hAc.comp continuous_fst)))
    exact (hi.prodMk (by fun_prop)).prodMk (by fun_prop)

private theorem nativeStrip_im_positive (s : LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))) :
    0 < s.val.im := by
  exact lt_trans (div_pos (neg_pos.mpr (Real.log_neg (nativeCuspPeriodData c hc).positive
    (nativeCuspPeriodData c hc).less_one)) (by positivity)) s.property

private def nativeLogRadius (s : LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))) : ℝ := 2*P.R/s.val.im

private theorem nativeLogRadius_continuous : Continuous (nativeLogRadius P hc) :=
  continuous_const.div (Complex.continuous_im.comp continuous_subtype_val)
    (fun s => ne_of_gt (nativeStrip_im_positive hc s))

private theorem nativeLogRadius_nativeS (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeLogRadius P hc ⟨nativeS P.R θ r.val,nativeAnnularStrip P hc θ r⟩=r.val := by
  rw [nativeLogRadius,(nativeS_parts _ _ _).2]
  have hR : P.R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le)
  have hr : r.val ≠ 0 := ne_of_gt (P.inner_positive.trans r.property.1)
  field_simp

private theorem nativeLogRadius_inverse (s : LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))) :
    nativeS P.R s.val.re (nativeLogRadius P hc s)=s.val := by
  have hR : (P.R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) P.half_le))
  unfold nativeS nativeLogRadius
  push_cast
  have he : 2*(P.R:ℂ)/(2*P.R/s.val.im)=(s.val.im:ℂ) := by field_simp
  rw [he]
  simpa only [mul_comm] using Complex.re_add_im s.val

private def nativeAnnularLogHomeomorph : (ℝ × Set.Ioo P.inner P.outer) ≃ₜ
    {s : LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)) // nativeLogRadius P hc s ∈ Set.Ioo P.inner P.outer} where
  toFun p := ⟨⟨nativeS P.R p.1 p.2.val,nativeAnnularStrip P hc p.1 p.2⟩,by
    rw [nativeLogRadius_nativeS]; exact p.2.property⟩
  invFun s := (s.val.val.re,⟨nativeLogRadius P hc s.val,s.property⟩)
  left_inv p := by
    apply Prod.ext (nativeS_parts _ _ _).1
    exact Subtype.ext (nativeLogRadius_nativeS P hc _ _)
  right_inv s := Subtype.ext (Subtype.ext (nativeLogRadius_inverse P hc s.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold nativeS
    fun_prop (disch := exact fun p => Complex.ofReal_ne_zero.mpr (ne_of_gt (P.inner_positive.trans p.2.property.1)))
  continuous_invFun := (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (((nativeLogRadius_continuous P hc).comp continuous_subtype_val).subtype_mk _)

private theorem nativeAnnularLog_open : IsOpenMap
    (fun p : ℝ × Set.Ioo P.inner P.outer => (⟨nativeS P.R p.1 p.2.val,nativeAnnularStrip P hc p.1 p.2⟩ :
      LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)))) :=
  (isOpen_Ioo.preimage (nativeLogRadius_continuous P hc)).isOpenMap_subtype_val.comp
    (nativeAnnularLogHomeomorph P hc).isOpenMap

private theorem nativeAnnularLog_continuous : Continuous
    (fun p : ℝ × Set.Ioo P.inner P.outer => (⟨nativeS P.R p.1 p.2.val,nativeAnnularStrip P hc p.1 p.2⟩ :
      LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)))) :=
  continuous_subtype_val.comp (nativeAnnularLogHomeomorph P hc).continuous

private theorem nativeGaugePoint_continuous (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hAc : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => A p.1 p.2)) :
    Continuous (fun p : (Center.Native.E 4 × ℝ) × Set.Ioo P.inner P.outer => nativeGaugePoint P hc A p.1.2 p.2 p.1.1) := by
  apply Continuous.subtype_mk
  have hq : Continuous (cuspToricMk (nativeCuspPeriodData c hc)) := continuous_quotient_mk'
  exact hq.comp ((cuspExpPoint_continuous (nativeCuspPeriodData c hc)).comp
    (((nativeAnnularLog_continuous P hc).prodMap continuous_id).comp (nativeGaugeCoordinates P hc A hAc).continuous))

private theorem nativeGaugePoint_open (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hAc : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => A p.1 p.2)) :
    IsOpenMap (fun p : (Center.Native.E 4 × ℝ) × Set.Ioo P.inner P.outer => nativeGaugePoint P hc A p.1.2 p.2 p.1.1) := by
  have hq : IsOpenMap (cuspToricMk (nativeCuspPeriodData c hc)) := by
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    exact (cuspToricMk_covering (nativeCuspPeriodData c hc)).isCoveringMap.isOpenMap
  exact (hq.comp ((cuspExpPoint_open (nativeCuspPeriodData c hc)).comp
    (((nativeAnnularLog_open P hc).prodMap IsOpenMap.id).comp (nativeGaugeCoordinates P hc A hAc).isOpenMap))).codRestrict _

private def nativeAnnularProjection : ((Center.Native.E 4 × ℝ) × Set.Ioo P.inner P.outer) → NativeBoundaryAnnulus P :=
  fun p => (nativeBoundaryMk p.1.2 p.1.1,p.2)

private theorem nativeAnnularProjection_quotient : IsOpenQuotientMap (nativeAnnularProjection P) :=
  (Center.Native.ToricCap.isOpenQuotientMap_mappingTorus_mk.comp
    (Center.Native.ToricCap.isOpenQuotientMap_toTorus.prodMap IsOpenQuotientMap.id)).prodMap IsOpenQuotientMap.id

private theorem nativeGaugeBoundary_continuous (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (hAc : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => A p.1 p.2)) :
    Continuous (nativeGaugeBoundary P hc A hA) := by
  rw [(nativeAnnularProjection_quotient P).isQuotientMap.continuous_iff]
  have he : nativeGaugeBoundary P hc A hA ∘ nativeAnnularProjection P=
      fun p => nativeGaugePoint P hc A p.1.2 p.2 p.1.1 := by
    funext p
    exact nativeGaugeBoundary_mk P hc A hA _ _ _
  rw [he]
  exact nativeGaugePoint_continuous P hc A hAc

private def nativeGaugeHomeomorph (A : ℝ → Set.Ioo P.inner P.outer → (Fin 2 → ℂ))
    (hA : ∀ θ r,A (θ+1) r=A θ r+nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift)
    (hAc : Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => A p.1 p.2)) :
    NativeBoundaryAnnulus P ≃ₜ CorrectedAnnulus P hc :=
  Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective (nativeGaugeBoundary P hc A hA)
    ⟨nativeGaugeBoundary_injective P hc A hA,nativeGaugeBoundary_surjective P hc A hA⟩)
    (nativeGaugeBoundary_continuous P hc A hA hAc) (by
      apply IsOpenMap.of_comp (nativeAnnularProjection_quotient P).continuous
        (nativeAnnularProjection_quotient P).surjective
      have he : nativeGaugeBoundary P hc A hA ∘ nativeAnnularProjection P=
          fun p => nativeGaugePoint P hc A p.1.2 p.2 p.1.1 := by
        funext p
        exact nativeGaugeBoundary_mk P hc A hA _ _ _
      change IsOpenMap (nativeGaugeBoundary P hc A hA ∘ nativeAnnularProjection P)
      rw [he]
      exact nativeGaugePoint_open P hc A hAc)

private def nativeRealPolynomial (θ : ℝ) : Center.Native.E 4 := fun i => (nativeCuspPolynomial θ i).re

private theorem nativeRealPolynomial_embed (θ : ℝ) : realForm.embed (nativeRealPolynomial θ)=nativeCuspPolynomial θ := by
  ext i
  fin_cases i <;> simp [nativeRealPolynomial,nativeCuspPolynomial,realForm,piOfRealCLM,pow_two,
    Complex.mul_re,Complex.sub_re] <;> push_cast <;> ring

private theorem nativeRealPolynomial_shift (θ : ℝ) : nativeRealPolynomial (θ+1)=
    (Center.Native.realMat Center.Native.M₀).mulVec (nativeRealPolynomial θ)+Center.Native.paperData.cuspShift := by
  rw [nativeCuspShift_coordinates]
  ext i
  fin_cases i <;> simp [nativeRealPolynomial,nativeCuspPolynomial,Center.Native.realMat,Center.Native.M₀,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pow_two,Complex.mul_re,Complex.sub_re] <;> ring

private theorem nativeRealPolynomial_continuous : Continuous nativeRealPolynomial := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [nativeRealPolynomial,nativeCuspPolynomial,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;> fun_prop

private def nativeNaturalGauge (θ : ℝ) (r : Set.Ioo P.inner P.outer) : Fin 2 → ℂ :=
  nativeAnnularLinear P hc θ r (nativeRealPolynomial θ)

private theorem nativeNaturalGauge_shift (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeNaturalGauge P hc (θ+1) r=nativeNaturalGauge P hc θ r+
      nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift := by
  unfold nativeNaturalGauge
  rw [nativeRealPolynomial_shift,map_add,nativeAnnularLinear_monodromy]

private theorem nativeNaturalGauge_continuous :
    Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => nativeNaturalGauge P hc p.1 p.2) :=
  (nativeAnnularLinear_continuous P hc).clm_apply (nativeRealPolynomial_continuous.comp continuous_fst)

private def nativeHolomorphicGauge (θ : ℝ) (r : Set.Ioo P.inner P.outer) : Fin 2 → ℂ :=
  nativeAffineGauge c (nativeS P.R θ r.val)

private theorem nativeHolomorphicGauge_shift (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeHolomorphicGauge P (θ+1) r=nativeHolomorphicGauge P θ r+
      nativeAnnularLinear P hc (θ+1) r Center.Native.paperData.cuspShift := by
  rw [nativeHolomorphicGauge,nativeHolomorphicGauge,nativeS_shift,nativeAnnularLinear_apply,nativeS_shift]
  have h := (nativeAffineGauge_shift_formula c (nativeS P.R θ r.val)).1
  exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)

include hc in
private theorem nativeHolomorphicGauge_continuous :
    Continuous (fun p : ℝ × Set.Ioo P.inner P.outer => nativeHolomorphicGauge P p.1 p.2) :=
  (nativeAffineGauge_holomorphic c).continuousOn.comp_continuous
    (continuous_subtype_val.comp (nativeAnnularLog_continuous P hc))
    (fun p => nativeAnnularStrip P hc p.1 p.2)

def nativeAnnularComparison : NativeCapAnnulus P ≃ₜ CorrectedAnnulus P hc :=
  (nativeCollarAnnulusHomeomorph P).symm.trans (nativeGaugeHomeomorph P hc (nativeNaturalGauge P hc)
    (nativeNaturalGauge_shift P hc) (nativeNaturalGauge_continuous P hc))

theorem nativeAnnularComparison_real_period (θ : ℝ) (r : Set.Ioo P.inner P.outer) (v : Center.Native.E 4) :
    nativeAnnularComparison P hc (nativeRealPeriodPoint P θ r v)=correctedRealPeriodPoint P hc θ r v ∧
    (nativeAnnularComparison P hc).symm (correctedRealPeriodPoint P hc θ r v)=nativeRealPeriodPoint P θ r v := by
  have he : nativeRealPeriodPoint P θ r v=nativeCollarAnnulusHomeomorph P
      (nativeBoundaryMk θ (v+nativeRealPolynomial θ),r) := by
    apply Subtype.ext
    rw [nativeCollarAnnulusHomeomorph_apply,nativeCollar_formula]
    change nativeCapPeriodPoint θ _ v=nativeCapPeriodPoint θ _ (v+nativeRealPolynomial θ-nativeRealPolynomial θ)
    rw [add_sub_cancel_right]
  have hf : nativeAnnularComparison P hc (nativeRealPeriodPoint P θ r v)=correctedRealPeriodPoint P hc θ r v := by
    rw [he]
    change nativeGaugeHomeomorph P hc (nativeNaturalGauge P hc) (nativeNaturalGauge_shift P hc) (nativeNaturalGauge_continuous P hc) ((nativeCollarAnnulusHomeomorph P).symm
      (nativeCollarAnnulusHomeomorph P _))=_
    rw [Homeomorph.symm_apply_apply]
    change nativeGaugeBoundary P hc (nativeNaturalGauge P hc) (nativeNaturalGauge_shift P hc) (nativeBoundaryMk θ (v+nativeRealPolynomial θ),r)=_
    rw [nativeGaugeBoundary_mk]
    apply Subtype.ext
    have hw : nativeAnnularLinear P hc θ r (v+nativeRealPolynomial θ)-nativeNaturalGauge P hc θ r=
        nativeLogPeriodMap c (nativeS P.R θ r.val) (realForm.embed v) := by
      rw [map_add,nativeNaturalGauge,add_sub_cancel_right,nativeAnnularLinear_apply]
    change cuspToricMk _ (cuspExpPoint _ (⟨_,_⟩,nativeAnnularLinear P hc θ r (v+nativeRealPolynomial θ)-nativeNaturalGauge P hc θ r))=_
    rw [hw]
    rfl
  exact ⟨hf,(nativeAnnularComparison P hc).injective (by rw [Homeomorph.apply_symm_apply,hf])⟩

def nativeHolomorphicCuspIdentification : NativeCuspAnnulus P ≃ₜ CorrectedAnnulus P hc :=
  (nativeCuspAnnulusHomeomorph P).symm.trans (nativeGaugeHomeomorph P hc (nativeHolomorphicGauge P)
    (nativeHolomorphicGauge_shift P hc) (nativeHolomorphicGauge_continuous P hc))

theorem nativeHolomorphicCuspIdentification_formula (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    (nativeHolomorphicCuspIdentification P hc (nativeCuspAnnulusHomeomorph P (nativeBoundaryMk θ x,r))).val =
      cuspToricMk (nativeCuspPeriodData c hc) ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
        (nativeLogPeriodMap c (nativeS P.R θ r.val) (realForm.embed x) j-nativeAffineGauge c (nativeS P.R θ r.val) j))),
        nativeQ P.R θ r.val),by
          refine ⟨fun j => Complex.exp_ne_zero _,?_,?_⟩
          · rw [nativeQ_norm]; exact Real.exp_pos _
          · rw [nativeQ_norm]; exact P.disc r.val ⟨le_of_lt r.property.1,le_of_lt r.property.2⟩⟩ := by
  change (nativeGaugeHomeomorph P hc (nativeHolomorphicGauge P) (nativeHolomorphicGauge_shift P hc) (nativeHolomorphicGauge_continuous P hc) ((nativeCuspAnnulusHomeomorph P).symm
    (nativeCuspAnnulusHomeomorph P _))).val=_
  rw [Homeomorph.symm_apply_apply]
  change (nativeGaugeBoundary P hc (nativeHolomorphicGauge P) (nativeHolomorphicGauge_shift P hc) (nativeBoundaryMk θ x,r)).val=_
  rw [nativeGaugeBoundary_mk]
  change cuspToricMk _ (cuspExpPoint _ (⟨_,_⟩,nativeAnnularLinear P hc θ r x-nativeHolomorphicGauge P θ r))=_
  rw [nativeAnnularLinear_apply]
  rfl

def nativeBoundaryComparison : NativeBoundaryAnnulus P ≃ₜ NativeBoundaryAnnulus P :=
  (((nativeCollarAnnulusHomeomorph P).trans (nativeAnnularComparison P hc)).trans
    (nativeHolomorphicCuspIdentification P hc).symm).trans (nativeCuspAnnulusHomeomorph P).symm

private theorem nativeAnnularLinear_delta (θ : ℝ) (r : Set.Ioo P.inner P.outer) :
    nativeAnnularLinear P hc θ r (nativeBoundaryDelta c P.R θ r.val)=
      nativeHolomorphicGauge P θ r-nativeNaturalGauge P hc θ r := by
  let Z := cuspGraphMatrix (nativeCuspPeriodData c hc) (nativeS P.R θ r.val)
  have hZ : IsUnit (Z.map Complex.im).det := (nativeCuspPeriodData c hc).nondegenerate _ (nativeAnnularStrip P hc θ r)
  have he (x : Center.Native.E 4) : nativeAnnularLinear P hc θ r x=
      realGraphPeriod Z (![x 0,x 1],![x 2,x 3]) := by
    rw [nativeAnnularLinear_apply,nativeLogPeriodMap_apply]
    ext i
    fin_cases i <;> simp [Z,realGraphPeriod,cuspGraphMatrix,nativeLogPeriodMatrix,nativeCuspPeriodData,
      realForm,piOfRealCLM,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_def] <;> ring
  let v := nativeLogPeriodMap c (nativeS P.R θ r.val)
    (nativeCuspPolynomial (nativeS P.R θ r.val)-nativeCuspPolynomial θ)
  have hδ : nativeBoundaryDelta c P.R θ r.val=
      ![(realGraphInverse Z v).1 0,(realGraphInverse Z v).1 1,
        (realGraphInverse Z v).2 0,(realGraphInverse Z v).2 1] := rfl
  have hv : nativeAnnularLinear P hc θ r (nativeBoundaryDelta c P.R θ r.val)=v := by
    rw [he,hδ]
    convert realGraphInverse_right Z hZ v using 1
    congr 1
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  rw [hv]
  dsimp only [v,nativeHolomorphicGauge,nativeNaturalGauge]
  rw [map_sub,nativeAnnularLinear_apply,nativeRealPolynomial_embed,nativeCuspPolynomial_eq]
  rfl

theorem nativeBoundaryComparison_identity (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeBoundaryComparison P hc (nativeBoundaryMk θ x,r)=
      (nativeBoundaryMk θ (x+nativeBoundaryDelta c P.R θ r.val),r) := by
  let H₀ := nativeGaugeHomeomorph P hc (nativeNaturalGauge P hc)
    (nativeNaturalGauge_shift P hc) (nativeNaturalGauge_continuous P hc)
  let H₁ := nativeGaugeHomeomorph P hc (nativeHolomorphicGauge P)
    (nativeHolomorphicGauge_shift P hc) (nativeHolomorphicGauge_continuous P hc)
  have he : nativeBoundaryComparison P hc (nativeBoundaryMk θ x,r)=H₁.symm (H₀ (nativeBoundaryMk θ x,r)) := by
    simp only [nativeBoundaryComparison,nativeAnnularComparison,nativeHolomorphicCuspIdentification,
      Homeomorph.trans_apply,Homeomorph.symm_trans_apply,Homeomorph.symm_symm,Homeomorph.symm_apply_apply,H₀,H₁]
  rw [he]
  apply H₁.injective
  rw [Homeomorph.apply_symm_apply]
  change nativeGaugeBoundary P hc (nativeNaturalGauge P hc) (nativeNaturalGauge_shift P hc) (nativeBoundaryMk θ x,r)=
    nativeGaugeBoundary P hc (nativeHolomorphicGauge P) (nativeHolomorphicGauge_shift P hc)
      (nativeBoundaryMk θ (x+nativeBoundaryDelta c P.R θ r.val),r)
  rw [nativeGaugeBoundary_mk,nativeGaugeBoundary_mk]
  have hw : nativeAnnularLinear P hc θ r (x+nativeBoundaryDelta c P.R θ r.val)-nativeHolomorphicGauge P θ r=
      nativeAnnularLinear P hc θ r x-nativeNaturalGauge P hc θ r := by
    rw [map_add,nativeAnnularLinear_delta]
    abel
  apply Subtype.ext
  change cuspToricMk _ (cuspExpPoint _ (⟨_,_⟩,nativeAnnularLinear P hc θ r x-nativeNaturalGauge P hc θ r))=
    cuspToricMk _ (cuspExpPoint _ (⟨_,_⟩,nativeAnnularLinear P hc θ r (x+nativeBoundaryDelta c P.R θ r.val)-nativeHolomorphicGauge P θ r))
  rw [hw]

/-- The annular embedding at `(θ, x, r)` is the orbit of the horocyclic point of angle `θ` and
radius `r`. -/
theorem nativeAnnularEmbedding_mk (θ : ℝ) (r : Set.Ioo P.inner P.outer) (x : Center.Native.E 4) :
    nativeAnnularEmbedding P (nativeBoundaryMk θ x,r)=Center.Native.openCenterMk
      (Center.Native.horoPoint P.R (by linarith [P.half_le]) θ
        ⟨r.val,⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩,x) := by
  let hR : 0 < P.R := by linarith [P.half_le]
  let t : Center.Native.Collar := ⟨r.val,⟨P.inner_positive.trans r.property.1,r.property.2.trans P.outer_less_one⟩⟩
  let p := Center.Native.horoCoordInv P.R hR ((x,θ),t)
  have he : Center.Native.cuspEndHomeo P.R hR (Center.Native.cuspEndMk P.R p)=(nativeBoundaryMk θ x,t) := by
    change Center.Native.torusProj (Center.Native.horoCoordFun P.R hR
      (Center.Native.horoCoordInv P.R hR ((x,θ),t)))=_
    rw [Center.Native.horoCoordFun_horoCoordInv]
    rfl
  change Center.Native.cuspEnd P.R hR (nativeBoundaryMk θ x,t)=Center.Native.openCenterMk p.val
  rw [← he]
  exact Center.Native.cuspEnd_cuspEndHomeo P.R hR p

private def nativeGlobalCuspChart : OpenPartialHomeomorph UpperHalfPlane ℂ where
  toFun := cuspParameter
  invFun := fun s => nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s)
  source := Set.univ
  target := {s | 0 < s.im}
  map_source' := fun z _ => cuspParameter_positive z
  map_target' := fun _ _ => trivial
  left_inv' := by
    intro z _
    change nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex (nativeCuspHomeomorph z : ℂ))=z
    rw [UpperHalfPlane.ofComplex_apply,nativeCuspHomeomorph.symm_apply_apply]
  right_inv' := by
    intro s hs
    change (nativeCuspHomeomorph (nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex s)) : ℂ)=s
    rw [nativeCuspHomeomorph.apply_symm_apply,UpperHalfPlane.ofComplex_apply_of_im_pos hs]
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const Complex.continuous_im
  continuousOn_toFun := cuspParameter_holomorphic.continuous.continuousOn
  continuousOn_invFun := by
    intro s hs
    exact (nativeCuspHomeomorph.symm.continuous.continuousAt.comp
      (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : WithTop ℕ∞)) hs).continuousAt).continuousWithinAt

private theorem nativeGlobalCuspChart_holomorphic :
    HolOn baseAtlas.charts complexCharts nativeGlobalCuspChart nativeGlobalCuspChart.source ∧
    HolOn complexCharts baseAtlas.charts nativeGlobalCuspChart.symm nativeGlobalCuspChart.target := by
  refine ⟨cuspParameter_holomorphic.contMDiffOn,?_⟩
  intro s hs
  exact ((nativeCuspHomeomorph_biholomorphic.2 _) |>.comp s
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : WithTop ℕ∞)) hs)).contMDiffWithinAt

private def nativeGlobalPeriodChart := periodChart (constructedPeriodInput c hc).periods
  (constructedQuotientFrame c hc) nativeGlobalCuspChart (by intro z _; trivial)

private theorem nativeGlobalPeriodChart_holomorphic :
    HolOn (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ)))
      (nativeGlobalPeriodChart hc) (nativeGlobalPeriodChart hc).source ∧
    HolOn (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ)))
      (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (nativeGlobalPeriodChart hc).symm (nativeGlobalPeriodChart hc).target :=
  vectorAtlas_chart _ _ _ _ nativeGlobalCuspChart_holomorphic.1 nativeGlobalCuspChart_holomorphic.2

private def nativeAnnularBand : TopologicalSpace.Opens (LogStrip (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))) :=
  ⟨{s | nativeLogRadius P hc s ∈ Set.Ioo P.inner P.outer},isOpen_Ioo.preimage (nativeLogRadius_continuous P hc)⟩

private instance nativeAnnularBandProductCharts :
    ChartedSpace (ℂ × (Fin 2 → ℂ)) (nativeAnnularBand P hc × (Fin 2 → ℂ)) :=
  prodChartedSpace ℂ (nativeAnnularBand P hc) (Fin 2 → ℂ) (Fin 2 → ℂ)

private def nativeBandToCusp (p : nativeAnnularBand P hc × (Fin 2 → ℂ)) : NativeCuspAnnulus P :=
  let θ := p.1.val.val.re
  let r : Set.Ioo P.inner P.outer := ⟨nativeLogRadius P hc p.1.val,p.1.property⟩
  nativeCuspAnnulusHomeomorph P (nativeBoundaryMk θ ((nativeAnnularLinear P hc θ r).symm p.2),r)

private theorem nativeBandToCusp_value (p : nativeAnnularBand P hc × (Fin 2 → ℂ)) :
    (nativeBandToCusp P hc p).val=Center.Native.openCenterMk
      ((nativeGlobalPeriodChart hc).symm (p.1.val.val,p.2)) := by
  let θ := p.1.val.val.re
  let r : Set.Ioo P.inner P.outer := ⟨nativeLogRadius P hc p.1.val,p.1.property⟩
  have hs : nativeS P.R θ r.val=p.1.val.val := nativeLogRadius_inverse P hc p.1.val
  have hz : nativeAnnularBase P θ r=nativeGlobalCuspChart.symm p.1.val.val := by
    apply nativeCuspHomeomorph.injective
    apply UpperHalfPlane.ext
    change cuspParameter (nativeAnnularBase P θ r)=cuspParameter (nativeGlobalCuspChart.symm p.1.val.val)
    rw [nativeAnnularBase_parameter,hs]
    exact (nativeGlobalCuspChart.right_inv (nativeStrip_im_positive hc p.1.val)).symm
  rw [nativeBandToCusp,nativeCuspAnnulusHomeomorph_apply,nativeAnnularEmbedding_mk]
  apply congrArg Center.Native.openCenterMk
  change (nativeAnnularBase P θ r,(nativeAnnularLinear P hc θ r).symm p.2)=_
  have hchart := periodChart_symm_apply (constructedPeriodInput c hc).periods
    (constructedQuotientFrame c hc) nativeGlobalCuspChart (by intro z _; trivial)
    p.1.val.val (nativeStrip_im_positive hc p.1.val) p.2
  change (nativeGlobalPeriodChart hc).symm (p.1.val.val,p.2)=_ at hchart
  rw [hchart]
  apply Prod.ext hz
  change (frameRealEquiv _ _ (nativeAnnularBase P θ r) _).symm p.2=_
  rw [hz]

private theorem nativeBandToCusp_surjective : Surjective (nativeBandToCusp P hc) := by
  intro x
  obtain ⟨⟨q,r⟩,rfl⟩ := (nativeCuspAnnulusHomeomorph P).surjective x
  induction q using Quotient.inductionOn with
  | h q =>
    obtain ⟨v,hv⟩ := Center.Native.toTorus_surjective q.1
    let s : nativeAnnularBand P hc := nativeAnnularLogHomeomorph P hc (q.2,r)
    refine ⟨(s,nativeAnnularLinear P hc q.2 r v),?_⟩
    have hθ : s.val.val.re=q.2 := (nativeS_parts _ _ _).1
    have hr : (⟨nativeLogRadius P hc s.val,s.property⟩ : Set.Ioo P.inner P.outer)=r :=
      Subtype.ext (nativeLogRadius_nativeS P hc q.2 r)
    dsimp only [nativeBandToCusp]
    rw [hθ,hr,ContinuousLinearEquiv.symm_apply_apply]
    congr 1
    congr 1
    exact congrArg (fun u : Center.Native.Torus 4 => (Quotient.mk'' (u,q.2) : Center.Native.MappingTorus)) hv

private theorem nativeBandToCusp_formula (p : nativeAnnularBand P hc × (Fin 2 → ℂ)) :
    (nativeHolomorphicCuspIdentification P hc (nativeBandToCusp P hc p)).val=
      cuspToricMk (nativeCuspPeriodData c hc) (cuspExpPoint (nativeCuspPeriodData c hc)
        (p.1.val,p.2-nativeAffineGauge c p.1.val.val)) := by
  let θ := p.1.val.val.re
  let r : Set.Ioo P.inner P.outer := ⟨nativeLogRadius P hc p.1.val,p.1.property⟩
  have hs : nativeS P.R θ r.val=p.1.val.val := nativeLogRadius_inverse P hc p.1.val
  rw [nativeBandToCusp,nativeHolomorphicCuspIdentification_formula]
  have hv : nativeLogPeriodMap c (nativeS P.R θ r.val)
      (realForm.embed ((nativeAnnularLinear P hc θ r).symm p.2))=p.2 := by
    rw [← nativeAnnularLinear_apply P hc,ContinuousLinearEquiv.apply_symm_apply]
  change cuspToricMk _ ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
    (nativeLogPeriodMap c (nativeS P.R θ r.val) (realForm.embed ((nativeAnnularLinear P hc θ r).symm p.2)) j-
      nativeAffineGauge c (nativeS P.R θ r.val) j))),nativeQ P.R θ r.val),_⟩=_
  rw [hs] at hv
  simp only [nativeQ,hs,hv]
  rfl

private theorem nativeOpenQuotient_local :
    letI := (vectorAtlas (constructedPeriodInput c hc).periods).charts
    letI := (constructedOpenAtlas c hc).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1 Center.Native.openCenterMk := by
  let a := periodTotalAtlas (constructedPeriodInput c hc)
  let hG := fun g : Center.Native.DeckGroup => (by
    have h := deck_holomorphic (constructedPeriodInput c hc) g
    have h₁ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).1
    have h₂ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).2
    show Hol a.charts a.charts (id ∘ ((fun p : Center.Native.Total 4 => g • p) ∘ id))
    exact holComp _ _ _ h₁ (holComp _ _ _ h h₂))
  letI := a.charts
  letI := a.manifold
  have hq := (ComplexManifold.quotient_isManifold Center.Native.isQuotientCoveringMap_openCenterMk hG).2
  have h₁ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).1
  have h₂ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).2
  letI := (vectorAtlas (constructedPeriodInput c hc).periods).charts
  letI := (constructedOpenAtlas c hc).charts
  intro p
  obtain ⟨Φ,hp,hΦ⟩ := hq p
  refine ⟨{ Φ.toOpenPartialHomeomorph with
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := ?_ },hp,hΦ⟩
  · exact Φ.contMDiffOn_toFun.comp h₁.contMDiffOn (fun _ h => h)
  · exact h₂.comp_contMDiffOn Φ.contMDiffOn_invFun

private theorem nativeBandInclusion_local :
    letI := (logProductAtlas (F := Fin 2 → ℂ) (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 1
      (fun p : nativeAnnularBand P hc × (Fin 2 → ℂ) => (p.1.val,p.2)) := by
  letI := (logProductAtlas (F := Fin 2 → ℂ) (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))).charts
  rintro ⟨s,w⟩
  exact cusp_localDiffeomorph_prod (ComplexManifold.open_inclusion (nativeAnnularBand P hc) s)
    ((Diffeomorph.refl 𝓘(ℂ,Fin 2 → ℂ) (Fin 2 → ℂ) 1).isLocalDiffeomorph w)

private theorem nativeBandAmbient_local : IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ))
    𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 1 (fun p : nativeAnnularBand P hc × (Fin 2 → ℂ) => (p.1.val.val,p.2)) := by
  rintro ⟨s,w⟩
  have hs := (ComplexManifold.open_inclusion (E := ℂ) (nativeAnnularBand P hc) s).comp 𝓘(ℂ,ℂ) ℂ
    (ComplexManifold.open_inclusion (E := ℂ) (logStripOpen (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc))) s.val)
  have h := cusp_localDiffeomorph_prod hs
    ((Diffeomorph.refl 𝓘(ℂ,Fin 2 → ℂ) (Fin 2 → ℂ) 1).isLocalDiffeomorph w)
  rw [chartedSpaceSelf_prod] at h
  exact h

private theorem nativeBandToCusp_local :
    letI := (nativeCuspAnnulusAtlas P hc).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1 (nativeBandToCusp P hc) := by
  letI := (vectorAtlas (constructedPeriodInput c hc).periods).charts
  letI := (constructedOpenAtlas c hc).charts
  letI := (constructedOpenAtlas c hc).manifold
  letI := (nativeCuspAnnulusAtlas P hc).charts
  let Φ : PartialDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,ℂ × (Fin 2 → ℂ))
      (Center.Native.Total 4) (ℂ × (Fin 2 → ℂ)) 1 :=
    { nativeGlobalPeriodChart hc with
      contMDiffOn_toFun := nativeGlobalPeriodChart_holomorphic hc |>.1
      contMDiffOn_invFun := nativeGlobalPeriodChart_holomorphic hc |>.2 }
  intro p
  have hΦ : (p.1.val.val,p.2) ∈ Φ.symm.source := ⟨nativeStrip_im_positive hc p.1.val,trivial⟩
  have h := ((nativeBandAmbient_local P hc p).comp _ _ (Φ.symm.isLocalDiffeomorphAt _ _ _ hΦ)).comp _ _
    (nativeOpenQuotient_local hc (Φ.symm (p.1.val.val,p.2)))
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1
      (Subtype.val ∘ nativeBandToCusp P hc) p := by
    have he : Subtype.val ∘ nativeBandToCusp P hc=Center.Native.openCenterMk ∘ (Φ.symm ∘
        (fun p : nativeAnnularBand P hc × (Fin 2 → ℂ) => (p.1.val.val,p.2))) := by
      funext p
      exact nativeBandToCusp_value P hc p
    rw [he]
    exact h
  exact cusp_localDiffeomorph_cancel Subtype.val_injective hcomp
    (ComplexManifold.open_inclusion
      (⟨Set.range (nativeAnnularEmbedding P),(nativeAnnularEmbedding_open P).isOpen_range⟩ :
        TopologicalSpace.Opens Center.Native.OpenCenter) (nativeBandToCusp P hc p))

private theorem nativeBandComparison_local :
    letI := (correctedAnnulusAtlas P hc).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 1
      (nativeHolomorphicCuspIdentification P hc ∘ nativeBandToCusp P hc) := by
  let D := nativeCuspPeriodData c hc
  letI := (logProductAtlas (F := Fin 2 → ℂ) (ComplexGeometry.cuspHeight D)).charts
  letI := (cuspToricAtlas D).charts
  letI := (cuspToricAtlas D).manifold
  letI := (correctedAnnulusAtlas P hc).charts
  let e : Diffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,ℂ × (Fin 2 → ℂ))
      (LogStrip (ComplexGeometry.cuspHeight D) × (Fin 2 → ℂ))
      (LogStrip (ComplexGeometry.cuspHeight D) × (Fin 2 → ℂ)) 1 :=
    { (logarithmicTranslation (ComplexGeometry.cuspHeight D) (nativeAffineGauge c) (nativeAffineGauge_holomorphic c)).toEquiv with
      contMDiff_toFun := (logarithmicTranslation_biholomorphic _ _ _).1
      contMDiff_invFun := (logarithmicTranslation_biholomorphic _ _ _).2 }
  intro p
  have h := (((nativeBandInclusion_local P hc p).comp _ _ (e.isLocalDiffeomorph (p.1.val,p.2))).comp _ _
    (cuspExpPoint_local D (e (p.1.val,p.2)))).comp _ _
    (cuspToricMk_localBiholomorphic D (cuspExpPoint D (e (p.1.val,p.2))))
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 1
      (Subtype.val ∘ (nativeHolomorphicCuspIdentification P hc ∘ nativeBandToCusp P hc)) p := by
    have he : Subtype.val ∘ (nativeHolomorphicCuspIdentification P hc ∘ nativeBandToCusp P hc)=
        cuspToricMk D ∘ (cuspExpPoint D ∘ (e ∘ (fun p : nativeAnnularBand P hc × (Fin 2 → ℂ) => (p.1.val,p.2)))) := by
      funext p
      exact nativeBandToCusp_formula P hc p
    rw [he]
    exact h
  exact cusp_localDiffeomorph_cancel Subtype.val_injective hcomp
    (ComplexManifold.open_inclusion
      (⟨{x | correctedNativeRadius P hc x ∈ Set.Ioo P.inner P.outer},correctedAnnulus_open P hc⟩ :
        TopologicalSpace.Opens (CuspToricQuotient D)) (nativeHolomorphicCuspIdentification P hc (nativeBandToCusp P hc p)))

theorem nativeHolomorphicCuspIdentification_biholomorphic :
    Bihol (nativeCuspAnnulusAtlas P hc).charts (correctedAnnulusAtlas P hc).charts (nativeHolomorphicCuspIdentification P hc) := by
  letI := (nativeCuspAnnulusAtlas P hc).charts
  letI := (correctedAnnulusAtlas P hc).charts
  let G := nativeHolomorphicCuspIdentification P hc
  let f := nativeBandToCusp P hc
  have hf := nativeBandToCusp_local P hc
  have hg := nativeBandComparison_local P hc
  constructor
  · intro x
    obtain ⟨p,rfl⟩ := nativeBandToCusp_surjective P hc x
    have hp : (hf p).localInverse (f p)=p := (hf p).localInverse_left_inv (hf p).localInverse_mem_target
    have h := (hg p).contMDiffAt
    rw [← hp] at h
    have hcomp := h.comp (f p) (hf p).localInverse_contMDiffAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hf p).localInverse_eventuallyEq_right] with y hy
    exact (congrArg G hy).symm
  · intro y
    obtain ⟨p,hp⟩ := nativeBandToCusp_surjective P hc (G.symm y)
    have hy : G (f p)=y := by change G (nativeBandToCusp P hc p)=y; rw [hp,G.apply_symm_apply]
    rw [← hy]
    have hpp : (hg p).localInverse (G (f p))=p := (hg p).localInverse_left_inv (hg p).localInverse_mem_target
    have h := (hf p).contMDiffAt
    rw [← hpp] at h
    have hcomp := h.comp (G (f p)) (hg p).localInverse_contMDiffAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hg p).localInverse_eventuallyEq_right] with y hy'
    exact G.injective ((G.apply_symm_apply y).trans hy'.symm)

private def nativeOverlapHomeomorph : NativeCuspAnnulus P ≃ₜ NativeCapAnnulus P :=
  (nativeCuspAnnulusHomeomorph P).symm.trans (nativeCollarAnnulusHomeomorph P)

private def nativeForwardTransition : Center.Native.OpenCenter → Center.Native.ToricCap.Cap :=
  Glue.transitionLR (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd_isOpenEmbedding
    ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar 0)

private def nativeInverseTransition : Center.Native.ToricCap.Cap → Center.Native.OpenCenter :=
  Glue.transitionRL ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar_isOpenEmbedding 0)
    (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd

private theorem nativeOverlap_value (x : NativeCuspAnnulus P) :
    (nativeOverlapHomeomorph P x).val=nativeForwardTransition P x.val := by
  obtain ⟨q,rfl⟩ := (nativeCuspAnnulusHomeomorph P).surjective x
  rw [nativeOverlapHomeomorph,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,
    nativeCollarAnnulusHomeomorph_apply,nativeCuspAnnulusHomeomorph_apply]
  change Center.Native.ToricCap.collar (q.1,⟨q.2.val,_⟩)=
    Glue.transitionLR _ _ ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd (q.1,⟨q.2.val,_⟩))
  exact ((Glue.transitionLR_apply
    (f := (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar 0)
    (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd_isOpenEmbedding
    (q.1,⟨q.2.val,⟨P.inner_positive.trans q.2.property.1,q.2.property.2.trans P.outer_less_one⟩⟩)).trans
      (Center.Native.ToricCap.shearedCollar_zero (Center.Native.ToricCap.toricCuspData P.R P.half_le) _)).symm

private theorem nativeOverlap_inverse_value (x : NativeCapAnnulus P) :
    ((nativeOverlapHomeomorph P).symm x).val=nativeInverseTransition P x.val := by
  obtain ⟨q,rfl⟩ := (nativeCollarAnnulusHomeomorph P).surjective x
  change ((nativeCuspAnnulusHomeomorph P) ((nativeCollarAnnulusHomeomorph P).symm
    ((nativeCollarAnnulusHomeomorph P) q))).val=_
  rw [Homeomorph.symm_apply_apply,nativeCuspAnnulusHomeomorph_apply,nativeCollarAnnulusHomeomorph_apply]
  let t : Center.Native.MappingTorus × Center.Native.Collar :=
    (q.1,⟨q.2.val,⟨P.inner_positive.trans q.2.property.1,q.2.property.2.trans P.outer_less_one⟩⟩)
  have he := Center.Native.ToricCap.shearedCollar_zero (Center.Native.ToricCap.toricCuspData P.R P.half_le) t
  change (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd t=
    Glue.transitionRL _ _ (Center.Native.ToricCap.collar t)
  exact ((congrArg (Glue.transitionRL
    ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar_isOpenEmbedding 0)
    (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd) he).symm.trans
      (Glue.transitionRL_apply _ t)).symm

private theorem nativeOverlap_smooth :
    Smooth (nativeCuspAnnulusAtlas P hc).charts (nativeCapAnnulusCharts P) (nativeOverlapHomeomorph P) ∧
    Smooth (nativeCapAnnulusCharts P) (nativeCuspAnnulusAtlas P hc).charts (nativeOverlapHomeomorph P).symm := by
  let U : TopologicalSpace.Opens Center.Native.OpenCenter :=
    ⟨Set.range (nativeAnnularEmbedding P),(nativeAnnularEmbedding_open P).isOpen_range⟩
  let V : TopologicalSpace.Opens Center.Native.ToricCap.Cap :=
    ⟨{x | ‖Center.Native.ToricCap.capHeight x‖ ∈ Set.Ioo P.inner P.outer},
      isOpen_Ioo.preimage Center.Native.ToricCap.continuous_capHeight.norm⟩
  have hi : Smooth (nativeCuspAnnulusAtlas P hc).charts (constructedOpenAtlas c hc).charts
      (Subtype.val : NativeCuspAnnulus P → Center.Native.OpenCenter) := by
    letI := (constructedOpenAtlas c hc).charts
    exact contMDiff_subtype_val (I := 𝓘(ℝ,EuclideanSpace ℂ (Fin 3))) (U := U)
  letI := (nativeCuspAnnulusAtlas P hc).charts
  letI := nativeCapAnnulusCharts P
  constructor
  · apply (ContMDiff.subtypeVal_comp_iff V (nativeOverlapHomeomorph P)).mp
    intro x
    have hx : x.val ∈ Set.range (Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd := by
      obtain ⟨q,hq⟩ := x.property
      exact ⟨(q.1,⟨q.2.val,⟨P.inner_positive.trans q.2.property.1,q.2.property.2.trans P.outer_less_one⟩⟩),hq⟩
    have ht := (Center.Native.ToricCap.contMDiffOn_transitionLR P.R P.half_le).contMDiffAt
      ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.cuspEnd_isOpenEmbedding.isOpen_range.mem_nhds hx)
    letI := (constructedOpenAtlas c hc).charts
    have h := ht.comp x (((constructedOpen_smooth c hc).1 x.val).comp x (hi x))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (nativeOverlap_value P))
  · letI := (constructedOpenAtlas c hc).charts
    apply (ContMDiff.subtypeVal_comp_iff U (nativeOverlapHomeomorph P).symm).mp
    intro x
    have hx : x.val ∈ Set.range ((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar 0) := by
      obtain ⟨q,hq⟩ := (nativeCollarAnnulusHomeomorph P).surjective x
      subst x
      refine ⟨(q.1,⟨q.2.val,⟨P.inner_positive.trans q.2.property.1,q.2.property.2.trans P.outer_less_one⟩⟩),?_⟩
      rw [Center.Native.ToricCap.shearedCollar_zero,nativeCollarAnnulusHomeomorph_apply]
      rfl
    have ht := (Center.Native.ToricCap.contMDiffOn_transitionRL P.R P.half_le).contMDiffAt
      (((Center.Native.ToricCap.toricCuspData P.R P.half_le).toCuspCapData.shearedCollar_isOpenEmbedding 0).isOpen_range.mem_nhds hx)
    have hinc := contMDiff_subtype_val (I := 𝓘(ℝ,Center.Native.ModelSpace)) (n := ∞) (U := V) x
    have h := ((constructedOpen_smooth c hc).2 (nativeInverseTransition P x.val)).comp x (ht.comp x hinc)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (nativeOverlap_inverse_value P))

private def nativeBandBase (s : nativeAnnularBand P hc) : UpperHalfPlane :=
  nativeGlobalCuspChart.symm s.val.val

private theorem nativeBandBase_eq (s : nativeAnnularBand P hc) :
    nativeBandBase P hc s=nativeAnnularBase P s.val.val.re ⟨nativeLogRadius P hc s.val,s.property⟩ := by
  apply nativeCuspHomeomorph.injective
  apply UpperHalfPlane.ext
  change cuspParameter (nativeBandBase P hc s)=cuspParameter (nativeAnnularBase P _ _)
  rw [nativeAnnularBase_parameter,nativeLogRadius_inverse]
  exact nativeGlobalCuspChart.right_inv (nativeStrip_im_positive hc s.val)

private def nativeBandGauge (s : nativeAnnularBand P hc) : Fin 2 → ℂ :=
  nativeAffineGauge c s.val.val-
    (constructedQuotientFrame c hc).matrix (nativeBandBase P hc s) (nativeCuspPolynomial s.val.val.re)

private theorem nativeBandGauge_smooth :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 2 → ℂ) ∞ (nativeBandGauge P hc) := by
  have hs : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) 1 (fun s : nativeAnnularBand P hc => s.val.val) :=
    (contMDiff_subtype_val (U := logStripOpen (ComplexGeometry.cuspHeight (nativeCuspPeriodData c hc)))).comp
      (contMDiff_subtype_val (U := nativeAnnularBand P hc))
  have hb : Hol (inferInstance : ChartedSpace ℂ (nativeAnnularBand P hc)) baseAtlas.charts (nativeBandBase P hc) :=
    nativeGlobalCuspChart_holomorphic.2.comp_contMDiff hs (fun s => nativeStrip_im_positive hc s.val)
  have hQ : Hol baseAtlas.charts
      (inferInstance : ChartedSpace ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ((Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)))
      (constructedQuotientFrame c hc).matrix := contMDiffOn_univ.mp (constructedQuotientFrame c hc).holomorphic
  have hm := hol_real _ _ (holComp _ _ _ hQ hb)
  have hpoly : ContDiff ℝ ∞ (fun θ : ℝ => nativeCuspPolynomial (θ:ℂ)) := by
    apply contDiff_pi.mpr
    intro i
    have hθ : ContDiff ℝ ∞ (fun θ : ℝ => (θ:ℂ)) := Complex.ofRealCLM.contDiff
    fin_cases i
    · exact (contDiff_const.mul hθ).div_const (24:ℂ)
    · exact (contDiff_const.mul hθ).div_const (24:ℂ)
    · exact ((hθ.pow 2).sub (contDiff_const.mul hθ)).div_const (24:ℂ)
    · exact ((hθ.pow 2).add (contDiff_const.mul hθ)).div_const (24:ℂ)
  have hr : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun s : nativeAnnularBand P hc => s.val.val.re) :=
    Complex.reCLM.contDiff.contMDiff.comp (hol_real _ _ hs)
  have ha := (hol_real _ _ (logFunction_holomorphic _ _ (nativeAffineGauge_holomorphic c))).comp
    (contMDiff_subtype_val (U := nativeAnnularBand P hc))
  have hmr := (ContinuousLinearMap.restrictScalarsL ℂ (Fin 4 → ℂ) (Fin 2 → ℂ) ℝ ℝ).contDiff.contMDiff.comp hm
  exact ha.sub (hmr.clm_apply (hpoly.contMDiff.comp hr))

private def nativeBandTranslation :
    Diffeomorph 𝓘(ℝ,ℂ × (Fin 2 → ℂ)) 𝓘(ℝ,ℂ × (Fin 2 → ℂ))
      (nativeAnnularBand P hc × (Fin 2 → ℂ)) (nativeAnnularBand P hc × (Fin 2 → ℂ)) ∞ where
  toFun p := (p.1,p.2+nativeBandGauge P hc p.1)
  invFun p := (p.1,p.2-nativeBandGauge P hc p.1)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (contMDiff_snd.add ((nativeBandGauge_smooth P hc).comp contMDiff_fst))
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst.prodMk (contMDiff_snd.sub ((nativeBandGauge_smooth P hc).comp contMDiff_fst))

private theorem nativeBandToCusp_realLocal :
    letI := (nativeCuspAnnulusAtlas P hc).charts
    IsLocalDiffeomorph 𝓘(ℝ,ℂ × (Fin 2 → ℂ)) 𝓘(ℝ,EuclideanSpace ℂ (Fin 3)) ∞ (nativeBandToCusp P hc) := by
  letI := (nativeCuspAnnulusAtlas P hc).charts
  intro p
  obtain ⟨Φ,hp,hΦ⟩ := nativeBandToCusp_local P hc p
  refine ⟨{ Φ.toOpenPartialHomeomorph with contMDiffOn_toFun := ?_,contMDiffOn_invFun := ?_ },hp,hΦ⟩
  · intro x hx
    exact (hol_real_at (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx))).contMDiffWithinAt
  · intro y hy
    exact (hol_real_at (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy))).contMDiffWithinAt

private theorem nativeBandComparison_realLocal :
    letI := (correctedAnnulusAtlas P hc).charts
    IsLocalDiffeomorph 𝓘(ℝ,ℂ × (Fin 2 → ℂ)) 𝓘(ℝ,(Fin 2 → ℂ) × ℂ) ∞
      (nativeHolomorphicCuspIdentification P hc ∘ nativeBandToCusp P hc) := by
  letI := (correctedAnnulusAtlas P hc).charts
  intro p
  obtain ⟨Φ,hp,hΦ⟩ := nativeBandComparison_local P hc p
  refine ⟨{ Φ.toOpenPartialHomeomorph with contMDiffOn_toFun := ?_,contMDiffOn_invFun := ?_ },hp,hΦ⟩
  · intro x hx
    exact (hol_real_at (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx))).contMDiffWithinAt
  · intro y hy
    exact (hol_real_at (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy))).contMDiffWithinAt

private theorem nativeBandTranslation_formula (p : nativeAnnularBand P hc × (Fin 2 → ℂ)) :
    nativeAnnularComparison P hc (nativeOverlapHomeomorph P (nativeBandToCusp P hc p))=
      nativeHolomorphicCuspIdentification P hc (nativeBandToCusp P hc (nativeBandTranslation P hc p)) := by
  let θ := p.1.val.val.re
  let r : Set.Ioo P.inner P.outer := ⟨nativeLogRadius P hc p.1.val,p.1.property⟩
  have hs : nativeS P.R θ r.val=p.1.val.val := nativeLogRadius_inverse P hc p.1.val
  have hA : nativeNaturalGauge P hc θ r=
      (constructedQuotientFrame c hc).matrix (nativeBandBase P hc p.1) (nativeCuspPolynomial θ) := by
    rw [nativeNaturalGauge,nativeAnnularLinear_apply,nativeRealPolynomial_embed,nativeBandBase_eq,
      nativeAnnularFrame,hs]
  apply Subtype.ext
  rw [nativeBandToCusp_formula]
  change (nativeGaugeHomeomorph P hc (nativeNaturalGauge P hc) (nativeNaturalGauge_shift P hc)
    (nativeNaturalGauge_continuous P hc) ((nativeCollarAnnulusHomeomorph P).symm
      ((nativeCollarAnnulusHomeomorph P) ((nativeCuspAnnulusHomeomorph P).symm
        ((nativeCuspAnnulusHomeomorph P) (nativeBoundaryMk θ ((nativeAnnularLinear P hc θ r).symm p.2),r)))))).val=_
  rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  change (nativeGaugeBoundary P hc (nativeNaturalGauge P hc) (nativeNaturalGauge_shift P hc)
    (nativeBoundaryMk θ ((nativeAnnularLinear P hc θ r).symm p.2),r)).val=_
  rw [nativeGaugeBoundary_mk]
  change cuspToricMk _ (cuspExpPoint _ (⟨nativeS P.R θ r.val,_⟩,
    nativeAnnularLinear P hc θ r ((nativeAnnularLinear P hc θ r).symm p.2)-nativeNaturalGauge P hc θ r))=
      cuspToricMk _ (cuspExpPoint _ (p.1.val,p.2+nativeBandGauge P hc p.1-nativeAffineGauge c p.1.val.val))
  rw [ContinuousLinearEquiv.apply_symm_apply,hA]
  apply congrArg (cuspToricMk _)
  apply congrArg (cuspExpPoint _)
  apply Prod.ext (Subtype.ext hs)
  dsimp only [nativeBandGauge]
  abel

private def nativeBandToCap : nativeAnnularBand P hc × (Fin 2 → ℂ) → NativeCapAnnulus P :=
  nativeOverlapHomeomorph P ∘ nativeBandToCusp P hc

private theorem nativeBandToCap_surjective : Surjective (nativeBandToCap P hc) :=
  (nativeOverlapHomeomorph P).surjective.comp (nativeBandToCusp_surjective P hc)

private theorem nativeBandToCap_local :
    letI := nativeCapAnnulusCharts P
    IsLocalDiffeomorph 𝓘(ℝ,ℂ × (Fin 2 → ℂ)) 𝓘(ℝ,Center.Native.ModelSpace) ∞ (nativeBandToCap P hc) := by
  letI := (nativeCuspAnnulusAtlas P hc).charts
  letI := nativeCapAnnulusCharts P
  let C : Diffeomorph 𝓘(ℝ,EuclideanSpace ℂ (Fin 3)) 𝓘(ℝ,Center.Native.ModelSpace)
      (NativeCuspAnnulus P) (NativeCapAnnulus P) ∞ :=
    { (nativeOverlapHomeomorph P).toEquiv with
      contMDiff_toFun := (nativeOverlap_smooth P hc).1
      contMDiff_invFun := (nativeOverlap_smooth P hc).2 }
  intro p
  exact (nativeBandToCusp_realLocal P hc p).comp _ _ (C.isLocalDiffeomorph (nativeBandToCusp P hc p))

private theorem nativeBandToCorrected_local :
    letI := (correctedAnnulusAtlas P hc).charts
    IsLocalDiffeomorph 𝓘(ℝ,ℂ × (Fin 2 → ℂ)) 𝓘(ℝ,(Fin 2 → ℂ) × ℂ) ∞
      (nativeAnnularComparison P hc ∘ nativeBandToCap P hc) := by
  letI := (correctedAnnulusAtlas P hc).charts
  have he : nativeAnnularComparison P hc ∘ nativeBandToCap P hc=
      (nativeHolomorphicCuspIdentification P hc ∘ nativeBandToCusp P hc) ∘ nativeBandTranslation P hc := by
    funext p
    exact nativeBandTranslation_formula P hc p
  rw [he]
  intro p
  exact ((nativeBandTranslation P hc).isLocalDiffeomorph p).comp _ _
    (nativeBandComparison_realLocal P hc (nativeBandTranslation P hc p))

theorem nativeAnnularComparison_smooth :
    Smooth (nativeCapAnnulusCharts P) (correctedAnnulusAtlas P hc).charts (nativeAnnularComparison P hc) ∧
    Smooth (correctedAnnulusAtlas P hc).charts (nativeCapAnnulusCharts P) (nativeAnnularComparison P hc).symm := by
  letI := nativeCapAnnulusCharts P
  letI := (correctedAnnulusAtlas P hc).charts
  let T := nativeAnnularComparison P hc
  let f := nativeBandToCap P hc
  have hf := nativeBandToCap_local P hc
  have hg := nativeBandToCorrected_local P hc
  constructor
  · intro x
    obtain ⟨p,rfl⟩ := nativeBandToCap_surjective P hc x
    have hp : (hf p).localInverse (f p)=p := (hf p).localInverse_left_inv (hf p).localInverse_mem_target
    have h := (hg p).contMDiffAt
    rw [← hp] at h
    have hcomp := h.comp (f p) (hf p).localInverse_contMDiffAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hf p).localInverse_eventuallyEq_right] with y hy
    exact (congrArg T hy).symm
  · intro y
    obtain ⟨p,hp⟩ := nativeBandToCap_surjective P hc (T.symm y)
    have hy : T (f p)=y := by change T (nativeBandToCap P hc p)=y; rw [hp,T.apply_symm_apply]
    rw [← hy]
    have hpp : (hg p).localInverse (T (f p))=p := (hg p).localInverse_left_inv (hg p).localInverse_mem_target
    have h := (hf p).contMDiffAt
    rw [← hpp] at h
    have hcomp := h.comp (T (f p)) (hg p).localInverse_contMDiffAt
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(hg p).localInverse_eventuallyEq_right] with y hy'
    exact T.injective ((T.apply_symm_apply y).trans hy'.symm)
end Center.Native.Complex
end
