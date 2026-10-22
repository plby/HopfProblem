/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Marking
import Center.Native.CuspFibre.PositiveGeometry

/-!
# Positive logarithmic coordinates

A positive point of positive height `0 < t < 1` lies on the dense torus, with real positive
character coordinates `(U₀, U₁, t)`. The logarithmic lift `q = (log U₀, log U₁)/log t ∈ ℝ²`
changes by `μ` under the translation by `μ ∈ L`, so on the positive interior of height below `ε`
it descends to a homeomorphism with `T_L × (0, ε)`, whose inverse is `([q], t) ↦ [(e^{(log t)q}, t)]`.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- The positive interior of height in `(0, ε)`. -/
abbrev PositiveInteriorTube (ε : ℝ) := {p : Positive // 0<positiveDepth p ∧ positiveDepth p<ε}

/-! ### The exponential points -/

/-- The real coordinates `(e^{(log t) z₀}, e^{(log t) z₁}, t)`. -/
private def expVector (z : Fin 2 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![Real.exp (Real.log t * z 0), Real.exp (Real.log t * z 1), t]

private theorem expVector_pos (z : Fin 2 → ℝ) {t : ℝ} (ht : 0 < t) (k : Fin 3) :
    0 < expVector z t k := by
  fin_cases k <;> simp [expVector, Real.exp_pos, ht]

private theorem expVector_complex (z : Fin 2 → ℝ) (t : ℝ) :
    (![Complex.exp ((Real.log t)*z 0), Complex.exp ((Real.log t)*z 1),(t:ℂ)] : C3) =
      fun k => ((expVector z t k : ℝ) : ℂ) := by
  funext k
  fin_cases k <;> simp [expVector, Complex.ofReal_exp]

/-- The torus coordinates of a torus point with real positive coordinates are real
nonnegative. -/
private theorem torusCoordinates_real (v : Fin 3 → ℝ) (hv : ∀ k, 0 < v k) (i : Fin 3) :
    (torusCoordinates (fun k => (v k : ℂ)) i).im = 0 ∧
      0 ≤ (torusCoordinates (fun k => (v k : ℂ)) i).re := by
  have : torusCoordinates (fun k => (v k : ℂ)) i =
      ((![v 2 / (v 0 * v 1), v 0, v 1] i : ℝ) : ℂ) := by
    fin_cases i <;> simp [torusCoordinates]
  rw [this, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
  fin_cases i <;> simp <;> positivity

/-- The exponential point `[(e^{(log t) z}, t)]` of the dense torus. -/
private def expPoint (z : Fin 2 → ℝ) (t : ℝ) (ht : 0 < t) : Y :=
  torusPoint (fun k => (expVector z t k : ℂ))
    (fun k => Complex.ofReal_ne_zero.mpr (expVector_pos z ht k).ne')

private theorem height_expPoint (z : Fin 2 → ℝ) (t : ℝ) (ht : 0 < t) :
    height (expPoint z t ht) = (t : ℂ) := by
  rw [expPoint, height_torusPoint]
  rfl

/-- The lift of the inverse of the logarithmic chart: the exponential point in the positive part
of the tube. -/
def positiveExpCover [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) : PositiveCover :=
  ⟨⟨expPoint z t.val t.2.1, by
      rw [height_expPoint, Complex.norm_real, Real.norm_of_nonneg t.2.1.le]
      exact t.2.2.trans hε.2⟩,
    (positiveCover_iff_chart _).mpr ⟨(0,0,true), _,
      torusCoordinates_real _ (expVector_pos z t.2.1), rfl⟩⟩

/-- The exponential lift is the torus point with coordinates `(e^{(log t) z₀}, e^{(log t) z₁}, t)`. -/
theorem positiveExpCover_value [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) :
    ∃ hu : ∀ i, (![Complex.exp ((Real.log t.val)*z 0),
      Complex.exp ((Real.log t.val)*z 1),(t.val:ℂ)] : C3) i≠0,
      (positiveExpCover ε hε z t).val.val=
        torusPoint ![Complex.exp ((Real.log t.val)*z 0),Complex.exp ((Real.log t.val)*z 1),(t.val:ℂ)] hu := by
  refine ⟨fun i => by rw [expVector_complex]; exact
    Complex.ofReal_ne_zero.mpr (expVector_pos z t.2.1 i).ne', ?_⟩
  show expPoint z t.val t.2.1 = _
  exact torusPoint_congr (expVector_complex z t.val).symm
    (fun k => Complex.ofReal_ne_zero.mpr (expVector_pos z t.2.1 k).ne') _

/-! ### The logarithmic lift -/

/-- The logarithmic lift `q = (log U₀, log U₁)/log t` of a positive point of the tube. -/
def positiveLogLift (p : PositiveCover) : Fin 2 → ℝ :=
  fun i => Real.log (surfaceCharacter (Pi.single (Fin.castLE (by decide) i) 1) p.val.val).re /
    Real.log (positiveDepth (positiveCoverProjection p))

/-- The depth of the projection of a positive point of the tube is the real part of its
height. -/
private theorem depth_projection (p : PositiveCover) :
    positiveDepth (positiveCoverProjection p) = (height p.val.val).re := rfl

/-- The last torus coordinate is the height. -/
private theorem torusCoordinate_two' (y : Y) : torusCoordinate y 2 = height y := by
  rw [← chart_out y, torusCoordinate_chart, height_chart, prod_eq_charValue]
  rfl

/-- A positive point of the tube of positive depth has real height and real positive torus
coordinates. -/
private theorem positive_coordinates (p : PositiveCover)
    (hp : 0<positiveDepth (positiveCoverProjection p)) :
    height p.val.val ≠ 0 ∧ height p.val.val = ((positiveDepth (positiveCoverProjection p) : ℝ) : ℂ) ∧
      ∀ k, torusCoordinate p.val.val k = ((torusCoordinate p.val.val k).re : ℂ) ∧
        0 < (torusCoordinate p.val.val k).re := by
  obtain ⟨σ, x, hx, hpx⟩ := (positiveCover_iff_chart p.val).mp p.2
  rw [depth_projection, hpx] at hp ⊢
  have hne : height (chart σ x) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hxne : ∀ i, x i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (show ∏ i, x i ≠ 0 from hne) i (Finset.mem_univ i)
  have hreal : ∀ m, (charValue (σ, x) m).im = 0 ∧ 0 ≤ (charValue (σ, x) m).re :=
    charValue_positive hx
  refine ⟨hne, ?_, fun k => ?_⟩
  · rw [height_chart, show ∏ i, x i = charValue (σ,x) ![0,0,1] from prod_eq_charValue (σ,x)]
    exact Complex.ext (by simp) (by simp [(hreal _).1])
  · rw [torusCoordinate_chart]
    refine ⟨Complex.ext (by simp) (by simp [(hreal _).1]), lt_of_le_of_ne (hreal _).2 fun h => ?_⟩
    have : charValue (σ, x) (Pi.single k 1) = 0 := Complex.ext h.symm (hreal _).1
    exact torusCoordinate_chart_ne_zero σ x hxne k this

/-- The depth of a positive point of the tube is below one. -/
private theorem depth_lt_one (p : PositiveCover) : positiveDepth (positiveCoverProjection p) < 1 := by
  rw [← positiveDepth_norm]
  exact p.val.2

private theorem log_depth_ne_zero (p : PositiveCover)
    (hp : 0<positiveDepth (positiveCoverProjection p)) :
    Real.log (positiveDepth (positiveCoverProjection p)) ≠ 0 :=
  (Real.log_neg hp (depth_lt_one p)).ne

/-- The logarithmic lift changes by `μ` under the translation by `μ`. -/
theorem positiveLogLift_deck [ModelHypotheses] (p p' : PositiveCover)
    (hp : 0<positiveDepth (positiveCoverProjection p)) (μ : L)
    (h : p'.val.val=deck μ p.val.val) :
    positiveLogLift p'=positiveLogLift p+fun i => (μ i:ℝ) := by
  obtain ⟨hne, hheight, hcoord⟩ := positive_coordinates p hp
  have hdepth : positiveDepth (positiveCoverProjection p') = positiveDepth (positiveCoverProjection p) := by
    rw [depth_projection, depth_projection, h, height_deck_apply]
  obtain ⟨hu, hU⟩ := eq_torusPoint_of_height_ne_zero hne
  have hdeck : torusCoordinate p'.val.val = ![torusCoordinate p.val.val 0 *
      torusCoordinate p.val.val 2 ^ μ 0, torusCoordinate p.val.val 1 *
      torusCoordinate p.val.val 2 ^ μ 1, torusCoordinate p.val.val 2] := by
    rw [h, hU, deck_torusPoint, torusCoordinate_torusPoint, torusCoordinate_torusPoint]
  set t := positiveDepth (positiveCoverProjection p) with ht
  have ht2 : torusCoordinate p.val.val 2 = (t : ℂ) := by rw [torusCoordinate_two', hheight]
  have hlog : Real.log t ≠ 0 := log_depth_ne_zero p hp
  funext i
  simp only [positiveLogLift, Pi.add_apply]
  rw [hdepth, ← ht]
  show Real.log (torusCoordinate p'.val.val (Fin.castLE _ i)).re / Real.log t =
    Real.log (torusCoordinate p.val.val (Fin.castLE _ i)).re / Real.log t + (μ i : ℝ)
  rw [hdeck, ht2]
  have key : ∀ (k : Fin 3) (j : Fin 2), (torusCoordinate p.val.val k * (t : ℂ) ^ μ j).re =
      (torusCoordinate p.val.val k).re * t ^ μ j := by
    intro k j
    rw [(hcoord k).1, ← Complex.ofReal_zpow, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_re]
  have hlog' : ∀ (k : Fin 3) (j : Fin 2), Real.log ((torusCoordinate p.val.val k).re * t ^ μ j) =
      Real.log (torusCoordinate p.val.val k).re + μ j * Real.log t := by
    intro k j
    rw [Real.log_mul (hcoord k).2.ne' (zpow_ne_zero _ hp.ne'), Real.log_zpow]
  fin_cases i
  · show Real.log (torusCoordinate p.val.val 0 * (t:ℂ) ^ μ 0).re / Real.log t =
      Real.log (torusCoordinate p.val.val 0).re / Real.log t + (μ 0 : ℝ)
    rw [key, hlog', add_div, mul_div_assoc, div_self hlog, mul_one]
  · show Real.log (torusCoordinate p.val.val 1 * (t:ℂ) ^ μ 1).re / Real.log t =
      Real.log (torusCoordinate p.val.val 1).re / Real.log t + (μ 1 : ℝ)
    rw [key, hlog', add_div, mul_div_assoc, div_self hlog, mul_one]

/-! ### The logarithmic chart -/

/-- The positive interior of height in `(0, ε)`, as a set. -/
private def interiorSet (ε : ℝ) : Set Positive := {p | 0<positiveDepth p ∧ positiveDepth p<ε}

private theorem isQuotientMap_interior [ModelHypotheses] (ε : ℝ) :
    IsQuotientMap ((interiorSet ε).restrictPreimage positiveCoverProjection) := by
  refine (positiveCoverProjection_isCoveringMap.restrictPreimage (interiorSet ε)).isQuotientMap ?_
  rintro ⟨⟨p, hp⟩, hpi⟩
  obtain ⟨t, rfl⟩ := capMk_surjective p
  exact ⟨⟨⟨t, hp⟩, hpi⟩, rfl⟩

private theorem continuous_positiveLogLift [ModelHypotheses] (ε : ℝ) :
    Continuous fun p : positiveCoverProjection ⁻¹' interiorSet ε => positiveLogLift p.1 := by
  have hval : Continuous fun p : positiveCoverProjection ⁻¹' interiorSet ε => p.1.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hne : ∀ p : positiveCoverProjection ⁻¹' interiorSet ε, height p.1.val.val ≠ 0 :=
    fun p => (positive_coordinates p.1 p.2.1).1
  have htc : Continuous fun p : positiveCoverProjection ⁻¹' interiorSet ε =>
      torusCoordinate p.1.val.val :=
    continuousOn_torusCoordinate.comp_continuous hval hne
  have hdepth : Continuous fun p : positiveCoverProjection ⁻¹' interiorSet ε =>
      positiveDepth (positiveCoverProjection p.1) :=
    positiveDepth.continuous.comp (positiveCoverProjection.continuous.comp continuous_subtype_val)
  refine continuous_pi fun i => ?_
  refine Continuous.div ?_ (hdepth.log fun p => p.2.1.ne') fun p => log_depth_ne_zero p.1 p.2.1
  refine Continuous.log (Complex.continuous_re.comp ((continuous_apply _).comp htc)) fun p => ?_
  exact ((positive_coordinates p.1 p.2.1).2.2 _).2.ne'

/-- The logarithmic coordinates of the positive part of the tube over the interior. -/
private def logLiftMap [ModelHypotheses] (ε : ℝ) :
    C(positiveCoverProjection ⁻¹' interiorSet ε, Tf × Set.Ioo (0:ℝ) ε) :=
  ⟨fun p => (PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift p.1),
      ⟨positiveDepth (positiveCoverProjection p.1), p.2⟩),
    ((PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp
      (continuous_positiveLogLift ε)).prodMk (Continuous.subtype_mk (positiveDepth.continuous.comp
        (positiveCoverProjection.continuous.comp continuous_subtype_val)) _)⟩

private theorem logLiftMap_factors [ModelHypotheses] (ε : ℝ) :
    Function.FactorsThrough (logLiftMap ε) ((interiorSet ε).restrictPreimage positiveCoverProjection) := by
  intro a b hab
  have hab' : positiveCoverProjection a.1 = positiveCoverProjection b.1 := congrArg Subtype.val hab
  have hcap : capMk a.1.val = capMk b.1.val := congrArg Subtype.val hab'
  obtain ⟨μ, hμ⟩ := (capMk_eq_capMk_iff _ _).mp hcap
  have hlift := positiveLogLift_deck a.1 b.1 a.2.1 μ hμ.symm
  show (PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift a.1),
      (⟨positiveDepth (positiveCoverProjection a.1), a.2⟩ : Set.Ioo (0:ℝ) ε)) =
    (PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift b.1),
      ⟨positiveDepth (positiveCoverProjection b.1), b.2⟩)
  refine Prod.ext ?_ (Subtype.ext (congrArg positiveDepth hab'))
  show PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift a.1) =
    PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift b.1)
  rw [hlift, coordinateProjection_add_int]

/-- The quotient map `ℝ² × (0, ε) → T_L × (0, ε)`. -/
private theorem isQuotientMap_logBase (ε : ℝ) :
    IsQuotientMap (Prod.map (PeriodTorusHigherHomology.coordinateProjection 2)
      (id : Set.Ioo (0:ℝ) ε → Set.Ioo (0:ℝ) ε)) := by
  have h2 : IsOpenQuotientMap (PeriodTorusHigherHomology.coordinateProjection 2) :=
    ⟨PeriodTorusHigherHomology.coordinateProjection_surjective 2,
      PeriodTorusHigherHomology.coordinateProjection_continuous 2,
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)⟩
  exact (h2.prodMap IsOpenQuotientMap.id).isQuotientMap

private theorem depth_positiveExpCover [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) :
    positiveDepth (positiveCoverProjection (positiveExpCover ε hε z t)) = t.val := by
  rw [depth_projection]
  show (height (expPoint z t.val t.2.1)).re = t.val
  rw [height_expPoint, Complex.ofReal_re]

private theorem continuous_positiveExpCover [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    Continuous fun x : (Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε => positiveExpCover ε hε x.1 x.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  show Continuous fun x : (Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε => expPoint x.1 x.2.val x.2.2.1
  refine Continuous.torusPoint ?_ _
  have ht : Continuous fun x : (Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε => x.2.val :=
    continuous_subtype_val.comp continuous_snd
  have hlog : Continuous fun x : (Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε => Real.log x.2.val :=
    ht.log fun x => x.2.2.1.ne'
  refine continuous_pi fun k => Complex.continuous_ofReal.comp ?_
  fin_cases k
  · exact Real.continuous_exp.comp (hlog.mul ((continuous_apply 0).comp continuous_fst))
  · exact Real.continuous_exp.comp (hlog.mul ((continuous_apply 1).comp continuous_fst))
  · exact ht

/-- The inverse of the logarithmic chart, on the lift. -/
private def expMap [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    C((Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε, PositiveInteriorTube ε) :=
  ⟨fun x => ⟨positiveCoverProjection (positiveExpCover ε hε x.1 x.2), by
      rw [depth_positiveExpCover]; exact x.2.2⟩,
    Continuous.subtype_mk (positiveCoverProjection.continuous.comp
      (continuous_positiveExpCover ε hε)) _⟩

/-- An integral shift of the logarithmic lift translates the exponential point. -/
private theorem positiveExpCover_add [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) (β : L) :
    (positiveExpCover ε hε (z + fun i => (β i : ℝ)) t).val.val =
      deck β (positiveExpCover ε hε z t).val.val := by
  show expPoint _ t.val t.2.1 = deck β (expPoint z t.val t.2.1)
  have hexp : ∀ n : ℤ, Real.exp (Real.log t.val * n) = t.val ^ n := fun n => by
    rw [← Real.rpow_def_of_pos t.2.1, Real.rpow_intCast]
  rw [expPoint, expPoint, deck_torusPoint]
  refine torusPoint_congr ?_ _ _
  funext k
  fin_cases k
  · show ((Real.exp (Real.log t.val * (z 0 + β 0)) : ℝ) : ℂ) =
      ((Real.exp (Real.log t.val * z 0) : ℝ) : ℂ) * ((t.val : ℝ) : ℂ) ^ β 0
    rw [mul_add, Real.exp_add, hexp, Complex.ofReal_mul, Complex.ofReal_zpow]
  · show ((Real.exp (Real.log t.val * (z 1 + β 1)) : ℝ) : ℂ) =
      ((Real.exp (Real.log t.val * z 1) : ℝ) : ℂ) * ((t.val : ℝ) : ℂ) ^ β 1
    rw [mul_add, Real.exp_add, hexp, Complex.ofReal_mul, Complex.ofReal_zpow]
  · rfl

private theorem log_ne_zero_of_mem (ε : ℝ) (hε : 0<ε ∧ ε<1) (t : Set.Ioo (0:ℝ) ε) :
    Real.log t.val ≠ 0 :=
  (Real.log_neg t.2.1 (t.2.2.trans hε.2)).ne

/-- The logarithmic lift of the exponential point is the given point of the plane. -/
private theorem positiveLogLift_positiveExpCover [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) :
    positiveLogLift (positiveExpCover ε hε z t) = z := by
  have hlog := log_ne_zero_of_mem ε hε t
  have hc : torusCoordinate (positiveExpCover ε hε z t).val.val =
      fun k => ((expVector z t.val k : ℝ) : ℂ) := by
    show torusCoordinate (expPoint z t.val t.2.1) = _
    rw [expPoint, torusCoordinate_torusPoint]
  funext i
  simp only [positiveLogLift]
  rw [depth_positiveExpCover]
  show Real.log (torusCoordinate (positiveExpCover ε hε z t).val.val _).re / Real.log t.val = z i
  rw [hc]
  fin_cases i
  · show Real.log ((Real.exp (Real.log t.val * z 0) : ℝ) : ℂ).re / Real.log t.val = z 0
    rw [Complex.ofReal_re, Real.log_exp, mul_div_cancel_left₀ _ hlog]
  · show Real.log ((Real.exp (Real.log t.val * z 1) : ℝ) : ℂ).re / Real.log t.val = z 1
    rw [Complex.ofReal_re, Real.log_exp, mul_div_cancel_left₀ _ hlog]

/-- The exponential point of the logarithmic lift of a positive point of positive depth is the
point itself. -/
private theorem positiveExpCover_positiveLogLift [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (p : positiveCoverProjection ⁻¹' interiorSet ε) :
    (positiveExpCover ε hε (positiveLogLift p.1)
      ⟨positiveDepth (positiveCoverProjection p.1), p.2⟩).val.val = p.1.val.val := by
  obtain ⟨hne, hheight, hcoord⟩ := positive_coordinates p.1 p.2.1
  obtain ⟨hu, hU⟩ := eq_torusPoint_of_height_ne_zero hne
  set d := positiveDepth (positiveCoverProjection p.1) with hd
  have hlog : Real.log d ≠ 0 := log_depth_ne_zero p.1 p.2.1
  show expPoint (positiveLogLift p.1) d p.2.1 = _
  conv_rhs => rw [hU]
  refine torusPoint_congr ?_ _ _
  funext k
  have hexp : ∀ k : Fin 3, ((Real.exp (Real.log d * (Real.log (torusCoordinate p.1.val.val k).re /
      Real.log d)) : ℝ) : ℂ) = torusCoordinate p.1.val.val k := by
    intro k
    rw [mul_div_cancel₀ _ hlog, Real.exp_log (hcoord k).2, ← (hcoord k).1]
  fin_cases k
  · exact hexp 0
  · exact hexp 1
  · show ((d : ℝ) : ℂ) = torusCoordinate p.1.val.val 2
    rw [torusCoordinate_two', hheight]

/-- The projection of the positive part of the tube over the interior. -/
private def restrictC (ε : ℝ) :
    C(positiveCoverProjection ⁻¹' interiorSet ε, PositiveInteriorTube ε) :=
  ⟨(interiorSet ε).restrictPreimage positiveCoverProjection,
    positiveCoverProjection.continuous.restrictPreimage⟩

/-- The projection `ℝ² × (0, ε) → T_L × (0, ε)`. -/
private def baseC (ε : ℝ) : C((Fin 2 → ℝ) × Set.Ioo (0:ℝ) ε, Tf × Set.Ioo (0:ℝ) ε) :=
  ⟨Prod.map (PeriodTorusHigherHomology.coordinateProjection 2) id,
    ((PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp continuous_fst).prodMk
      continuous_snd⟩

/-- The logarithmic chart, as a continuous map. -/
private def logChartFwd [ModelHypotheses] (ε : ℝ) :
    C(PositiveInteriorTube ε, Tf × Set.Ioo (0:ℝ) ε) :=
  (show IsQuotientMap (restrictC ε) from isQuotientMap_interior ε).lift (logLiftMap ε)
    (logLiftMap_factors ε)

private theorem logChartFwd_apply [ModelHypotheses] (ε : ℝ)
    (p : positiveCoverProjection ⁻¹' interiorSet ε) :
    logChartFwd ε ((interiorSet ε).restrictPreimage positiveCoverProjection p) = logLiftMap ε p :=
  DFunLike.congr_fun ((show IsQuotientMap (restrictC ε) from isQuotientMap_interior ε).lift_comp
    (logLiftMap ε) (logLiftMap_factors ε)) p

private theorem expMap_factors [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    Function.FactorsThrough (expMap ε hε) (Prod.map (PeriodTorusHigherHomology.coordinateProjection 2)
      (id : Set.Ioo (0:ℝ) ε → Set.Ioo (0:ℝ) ε)) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ e
  have e1 : PeriodTorusHigherHomology.coordinateProjection 2 z =
      PeriodTorusHigherHomology.coordinateProjection 2 z' := congrArg Prod.fst e
  have e2 : t = t' := congrArg Prod.snd e
  subst e2
  have : PeriodTorusHigherHomology.coordinateProjection 2 (z' - z) = 0 := by
    rw [map_sub, e1, sub_self]
  obtain ⟨β, hβ⟩ := (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff 2 _).mp this
  have hz' : z' = z + fun i => (β i : ℝ) := by rw [← hβ]; abel
  subst hz'
  apply Subtype.ext
  apply Subtype.ext
  show capMk (positiveExpCover ε hε z t).val = capMk (positiveExpCover ε hε _ t).val
  rw [capMk_eq_capMk_iff]
  exact ⟨β, (positiveExpCover_add ε hε z t β).symm⟩

/-- The inverse of the logarithmic chart, as a continuous map. -/
private def logChartInv [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    C(Tf × Set.Ioo (0:ℝ) ε, PositiveInteriorTube ε) :=
  (show IsQuotientMap (baseC ε) from isQuotientMap_logBase ε).lift (expMap ε hε)
    (expMap_factors ε hε)

private theorem logChartInv_apply [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) :
    logChartInv ε hε (PeriodTorusHigherHomology.coordinateProjection 2 z, t) = expMap ε hε (z, t) :=
  DFunLike.congr_fun ((show IsQuotientMap (baseC ε) from isQuotientMap_logBase ε).lift_comp
    (expMap ε hε) (expMap_factors ε hε)) (z, t)

/-- The logarithmic chart `P° ∩ {t < ε} ≃ T_L × (0, ε)`, `[(U,t)] ↦ ([q], t)`. -/
def positiveLogChart [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    PositiveInteriorTube ε ≃ₜ (Tf × Set.Ioo (0:ℝ) ε) where
  toFun := logChartFwd ε
  invFun := logChartInv ε hε
  left_inv p := by
    obtain ⟨p, rfl⟩ := (isQuotientMap_interior ε).surjective p
    rw [logChartFwd_apply]
    show logChartInv ε hε (PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift p.1),
      ⟨positiveDepth (positiveCoverProjection p.1), p.2⟩) = _
    rw [logChartInv_apply]
    apply Subtype.ext
    apply Subtype.ext
    show capMk (positiveExpCover ε hε _ _).val = capMk p.1.val
    exact congrArg capMk (Subtype.ext (positiveExpCover_positiveLogLift ε hε p))
  right_inv x := by
    obtain ⟨⟨z, t⟩, rfl⟩ := (isQuotientMap_logBase ε).surjective x
    show logChartFwd ε (logChartInv ε hε (PeriodTorusHigherHomology.coordinateProjection 2 z, t)) = _
    rw [logChartInv_apply]
    have hmem : positiveExpCover ε hε z t ∈ positiveCoverProjection ⁻¹' interiorSet ε := by
      show 0 < _ ∧ _ < ε
      rw [depth_positiveExpCover]; exact t.2
    have : expMap ε hε (z, t) =
        (interiorSet ε).restrictPreimage positiveCoverProjection ⟨_, hmem⟩ := rfl
    rw [this, logChartFwd_apply]
    show (PeriodTorusHigherHomology.coordinateProjection 2
        (positiveLogLift (positiveExpCover ε hε z t)), _) = _
    rw [positiveLogLift_positiveExpCover]
    exact Prod.ext rfl (Subtype.ext (depth_positiveExpCover ε hε z t))
  continuous_toFun := (logChartFwd ε).continuous
  continuous_invFun := (logChartInv ε hε).continuous

/-- The second coordinate of the logarithmic chart is the depth. -/
theorem positiveLogChart_height [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) (p : PositiveInteriorTube ε) :
    (positiveLogChart ε hε p).2.val=positiveDepth p.val := by
  obtain ⟨p, rfl⟩ := (isQuotientMap_interior ε).surjective p
  show (logChartFwd ε _).2.val = _
  rw [logChartFwd_apply]
  rfl

/-- The first coordinate of the logarithmic chart is the class of the logarithmic lift. -/
theorem positiveLogChart_lift [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (p : PositiveCover) (hp : 0<positiveDepth (positiveCoverProjection p) ∧ positiveDepth (positiveCoverProjection p)<ε) :
    (positiveLogChart ε hε ⟨positiveCoverProjection p,hp⟩).1=
      PeriodTorusHigherHomology.coordinateProjection 2 (positiveLogLift p) := by
  show (logChartFwd ε ((interiorSet ε).restrictPreimage positiveCoverProjection ⟨p, hp⟩)).1 = _
  rw [logChartFwd_apply]
  rfl

/-- The inverse of the logarithmic chart is the projection of the exponential point. -/
theorem positiveLogChart_inverse [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1)
    (z : Fin 2 → ℝ) (t : Set.Ioo (0:ℝ) ε) :
    ((positiveLogChart ε hε).symm (PeriodTorusHigherHomology.coordinateProjection 2 z,t)).val=
      positiveCoverProjection (positiveExpCover ε hε z t) := by
  show (logChartInv ε hε _).val = _
  rw [logChartInv_apply]
  rfl

end Geometry.Toric.A2
