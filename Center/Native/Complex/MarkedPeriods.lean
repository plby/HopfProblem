/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FixedCarrierTopology
import Center.Native.Complex.CuspInput
import Lib.Geometry.Complex.PeriodChart
import Lib.Geometry.Complex.LogarithmicBound

/-!
# The constructed marked periods and one common small radius

A marked period datum consists of a period input, a radius `0 < ρ₀ < 1`, a matrix function `C`
holomorphic on the disc of radius `ρ₀`, and the logarithmic frame
`F_ζ = [-ζ B₀ + C(e^{2πiζ}), I₂]` whose kernel is the period plane on the cusp horodisc. For every
admissible constant `c` the C3 construction gives such a datum, with input
`constructedPeriodInput c hc`, correction `nativeCuspCorrection c` and frame `nativeLogPeriodMap c`.
Its frame is real-nondegenerate on the horodisc and covariant, `F_{ζ+1} M₀ = F_ζ`. One radius
`ρ < min(ρ₀, e^{-2π})` makes the small-drift estimate `‖-2π Im C(q)/log|q|‖ < 1/4` hold on the
punctured disc, and uniformly `< 1/2` for the real multiples `a C`, `a ∈ [-2, 2]`; the corresponding
native radius is `δ = 2π/(-log ρ) ∈ (0, 1)`. The constant `c_* = i(1 - d_min)` is admissible.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- A marked period datum: a period input together with a holomorphic correction on a disc and
the logarithmic frame whose kernel is the period plane near the cusp. -/
structure MarkedPeriod where
  input : Center.Native.Complex.PeriodInput
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  correction : ℂ → Matrix (Fin 2) (Fin 2) ℂ
  holomorphic : ∀ i j, AnalyticOnNhd ℂ (fun q => correction q i j) (Metric.ball 0 radius)
  frame : ℂ → (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)
  frame_formula : ∀ ζ w,
    frame ζ w = (-ζ • Center.Native.B₀.map (Int.cast : ℤ → ℂ) +
      correction (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec ![w 0,w 1] + ![w 2,w 3]
  kernel : ∀ z : UpperHalfPlane, ‖Center.Native.Complex.cuspExponential z‖ < radius →
    input.periods.plane z=(frame (Center.Native.Complex.cuspParameter z)).toLinearMap.ker

/-- The marked period datum of the C3 construction for an admissible constant. -/
def constructedMarkedPeriod (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) : MarkedPeriod where
  input := Center.Native.Complex.constructedPeriodInput c hc
  radius := (Center.Native.Complex.nativeCuspPeriodData c hc).radius
  positive := (Center.Native.Complex.nativeCuspPeriodData c hc).positive
  less_one := (Center.Native.Complex.nativeCuspPeriodData c hc).less_one
  correction := Center.Native.Complex.nativeCuspCorrection c
  holomorphic := (Center.Native.Complex.nativeCuspPeriodData c hc).holomorphic
  frame := Center.Native.Complex.nativeLogPeriodMap c
  frame_formula := by
    intro ζ w
    rw [Center.Native.Complex.nativeLogPeriodMap_apply]
    funext i
    fin_cases i <;>
      simp [Center.Native.Complex.nativeLogPeriodMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring
  kernel := (Center.Native.Complex.nativeCusp_four_clauses c hc).2.2.1

theorem constructedMarkedPeriod_input (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    (constructedMarkedPeriod c hc).input=Center.Native.Complex.constructedPeriodInput c hc ∧
    (constructedMarkedPeriod c hc).correction=Center.Native.Complex.nativeCuspCorrection c :=
  ⟨rfl, rfl⟩

private theorem realMatrixOperator_smul (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    realMatrixOperator (t • A) = t • realMatrixOperator A :=
  (realMatrixOperatorMap 2).map_smul t A

/-- One radius below the constructed cusp radius and below `e^{-2π}` on whose punctured disc the
small-drift estimate holds, uniformly for real multiples `a ∈ [-2, 2]` of the correction, together
with the corresponding native radius `δ = 2π/(-log ρ)`. -/
theorem marked_common_radius (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    let P := constructedMarkedPeriod c hc
    ∃ ρ δ : ℝ, 0 < ρ ∧ ρ < P.radius ∧ ρ < Real.exp (-2*Real.pi) ∧
      δ=2*Real.pi/(-Real.log ρ) ∧ 0 < δ ∧ δ < 1 ∧
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
        ‖realMatrixOperator ((-2*Real.pi/Real.log ‖q‖) • (P.correction q).map Complex.im)‖ < 1/4) ∧
      ∀ a : ℝ, a ∈ Icc (-2:ℝ) 2 → ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
        ‖realMatrixOperator ((-2*Real.pi/Real.log ‖q‖) •
          ((a:ℂ) • P.correction q).map Complex.im)‖ < 1/2 := by
  intro P
  set D := Center.Native.Complex.nativeCuspPeriodData c hc
  let F : ℂ → ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :=
    fun q => realMatrixOperator ((P.correction q).map Complex.im)
  have hF : ContinuousAt F 0 :=
    (cuspCorrection_continuous D).continuousAt (Metric.ball_mem_nhds 0 D.positive)
  obtain ⟨ρ, hρ, hρm, hbound⟩ := ComplexManifold.uniform_logarithmic_bound F hF
    (min P.radius (Real.exp (-2*Real.pi))) (1/4) (4*Real.pi)
    (lt_min P.positive (Real.exp_pos _)) (by norm_num)
  have hρ1 : ρ < 1 := hρm.trans_le (min_le_right _ _)
  have hρr : ρ < P.radius := hρm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρe : ρ < Real.exp (-2*Real.pi) := hρm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hlog : 2*Real.pi < -Real.log ρ := by
    have := Real.log_lt_log hρ hρe
    rw [Real.log_exp] at this
    linarith
  have hπ := Real.pi_pos
  have hrep : ∀ (t : ℝ) (q : ℂ), 0 < ‖q‖ → ‖q‖ < 1 →
      realMatrixOperator ((-2*Real.pi/Real.log ‖q‖) • (t • (P.correction q).map Complex.im)) =
        (-Real.log ‖q‖)⁻¹ • ((2*Real.pi*t) • F q) := by
    intro t q hq hq1
    rw [smul_smul, realMatrixOperator_smul, smul_smul]
    congr 1
    have hl : Real.log ‖q‖ ≠ 0 := (Real.log_neg hq hq1).ne
    field_simp
  refine ⟨ρ, 2*Real.pi/(-Real.log ρ), hρ, hρr, hρe, rfl, div_pos (by positivity) (by linarith),
    (div_lt_one (by linarith)).2 hlog, ?_, ?_⟩
  · intro q hq hqρ
    have h := hbound (2*Real.pi*1)
      (by rw [abs_of_pos (by positivity)]; linarith) q hq hqρ
    rw [← hrep 1 q hq (hqρ.trans hρ1), one_smul] at h
    linarith
  · intro a ha q hq hqρ
    have hmap : ((a:ℂ) • P.correction q).map Complex.im = a • (P.correction q).map Complex.im := by
      ext i j
      simp
    rw [hmap]
    have h := hbound (2*Real.pi*a)
      (by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
        have : |a| ≤ 2 := abs_le.2 ⟨ha.1, ha.2⟩
        nlinarith)
      q hq hqρ
    rw [← hrep a q hq (hqρ.trans hρ1)] at h
    linarith

/-- On the cusp horodisc the constructed frame is a real-linear isomorphism `ℝ⁴ → ℂ²`. -/
theorem marked_frame_nondegenerate (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (z : UpperHalfPlane)
    (hz : ‖Center.Native.Complex.cuspExponential z‖ < (constructedMarkedPeriod c hc).radius) :
    Bijective ((constructedMarkedPeriod c hc).frame (Center.Native.Complex.cuspParameter z) ∘ Center.Native.Complex.realForm.embed) := by
  set D := Center.Native.Complex.nativeCuspPeriodData c hc
  set s := Center.Native.Complex.cuspParameter z
  have hnorm : ‖Center.Native.Complex.cuspExponential z‖ = Real.exp (-2*Real.pi*s.im) := by
    simpa [Center.Native.Complex.cuspExponential, Function.Periodic.qParam] using
      Function.Periodic.norm_qParam 1 s
  have hs : -Real.log D.radius/(2*Real.pi) < s.im := by
    have h1 : Real.exp (-2*Real.pi*s.im) < D.radius := hnorm ▸ hz
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hZ := D.nondegenerate s hs
  set Z := -s • D.monodromy.map (Int.cast : ℤ → ℂ) + D.correction (Complex.exp (2*Real.pi*Complex.I*s))
  have hform : ∀ x : Center.Native.E 4,
      ((constructedMarkedPeriod c hc).frame s ∘ Center.Native.Complex.realForm.embed) x =
        (fun i => ((![x 2, x 3] i : ℝ) : ℂ)) + Z.mulVec (fun i => ((![x 0, x 1] i : ℝ) : ℂ)) := by
    intro x
    rw [Function.comp_apply, (constructedMarkedPeriod c hc).frame_formula, add_comm]
    have e1 : (![Center.Native.Complex.realForm.embed x 2, Center.Native.Complex.realForm.embed x 3] :
        Fin 2 → ℂ) = fun i => ((![x 2, x 3] i : ℝ) : ℂ) := by
      funext i; fin_cases i <;> rfl
    have e2 : (![Center.Native.Complex.realForm.embed x 0, Center.Native.Complex.realForm.embed x 1] :
        Fin 2 → ℂ) = fun i => ((![x 0, x 1] i : ℝ) : ℂ) := by
      funext i; fin_cases i <;> rfl
    rw [e1, e2]
    rfl
  constructor
  · intro x x' h
    rw [hform, hform] at h
    obtain ⟨hy, hx⟩ := normalized_inverse_left 2 Z hZ ![x 2, x 3] ![x 0, x 1]
    obtain ⟨hy', hx'⟩ := normalized_inverse_left 2 Z hZ ![x' 2, x' 3] ![x' 0, x' 1]
    rw [h] at hy hx
    have e1 := hy.symm.trans hy'
    have e2 : ![x 2, x 3] = ![x' 2, x' 3] := by
      refine hx.symm.trans (Eq.trans ?_ hx')
      rw [e1]
    funext i
    fin_cases i
    · exact congrFun e1 0
    · exact congrFun e1 1
    · exact congrFun e2 0
    · exact congrFun e2 1
  · intro w
    have h := normalized_inverse 2 Z hZ w
    set y := (Z.map Complex.im)⁻¹.mulVec (fun i => (w i).im)
    set x := (fun i => (w i).re) - (Z.map Complex.re).mulVec y
    refine ⟨![y 0, y 1, x 0, x 1], ?_⟩
    rw [hform]
    convert h using 2
    · funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl

/-- The constructed frame is covariant for the native linear monodromy. -/
theorem marked_frame_covariance (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) (ζ : ℂ) (w : Fin 4 → ℂ) :
    (constructedMarkedPeriod c hc).frame (ζ+1) ((Center.Native.M₀.map (Int.cast : ℤ → ℂ)).mulVec w)=
      (constructedMarkedPeriod c hc).frame ζ w := by
  change Center.Native.Complex.nativeLogPeriodMap c (ζ+1) _ = Center.Native.Complex.nativeLogPeriodMap c ζ w
  rw [Center.Native.Complex.nativeLogPeriodMap_apply, Center.Native.Complex.nativeLogPeriodMap_apply,
    Matrix.mulVec_mulVec, Center.Native.Complex.nativeLogPeriod_shift]

theorem constructedMarkedPeriod_frame (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    (constructedMarkedPeriod c hc).radius=(Center.Native.Complex.nativeCuspPeriodData c hc).radius ∧
    (constructedMarkedPeriod c hc).frame=Center.Native.Complex.nativeLogPeriodMap c :=
  ⟨rfl, rfl⟩

/-- The selected admissible constant `c_* = i(1 - d_min)`. -/
def selectedParameter : ℂ := Complex.I * ((1-Center.Native.Complex.nativeDiscriminantMinimum : ℝ) : ℂ)

theorem selectedParameter_admissible : Center.Native.Complex.AdmissibleConstant selectedParameter := by
  change -Center.Native.Complex.nativeDiscriminantMinimum < (Complex.I *
    ((1-Center.Native.Complex.nativeDiscriminantMinimum : ℝ) : ℂ)).im
  rw [Complex.I_mul_im, Complex.ofReal_re]
  linarith

end Center.Native.Complex.FixedCarrier

end
