/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.PolarSurface

/-!
# The positive part of the cap

The positive part `P⁺` of the cap is the image of the nonnegative real octants of the charts; its
depth is the real height `r = t ≥ 0`. Its sublevel `{r ≤ 1/2}` is compact, covered by the two real
unit polydiscs of the triangles at the origin. An inward corner field on a manifold with corners
is a smooth vector field on a neighbourhood of the boundary, strictly inward at every boundary
face and increasing the depth in the interior.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The positive part of the cap: the points with a representative whose chart coordinates are
real and nonnegative. -/
def positiveCap : Set Cap := {p | ∃ (σ : Tri) (x : C3) (h : ‖height (chart σ x)‖ < 1),
  (∀ i, (x i).im=0 ∧ 0≤(x i).re) ∧ capMk ⟨chart σ x,h⟩=p}
abbrev Positive := positiveCap
/-- The depth `r = Re t` of a positive point. -/
def positiveDepth : C(Positive,ℝ) := ⟨fun p => (q p.1).re, (Complex.continuous_re.comp q.continuous).comp continuous_subtype_val⟩

/-! ### Compactness of the sublevel `{r ≤ 1/2}` -/

/-- A character monomial of a point with real nonnegative coordinates is real and nonnegative. -/
theorem charValue_positive {σ : Tri} {x : C3} (hx : ∀ i, (x i).im = 0 ∧ 0 ≤ (x i).re) (m : N) :
    (charValue (σ,x) m).im = 0 ∧ 0 ≤ (charValue (σ,x) m).re := by
  have hx' : ∀ i, x i = ((x i).re : ℂ) := fun i => Complex.ext (by simp) (by simp [(hx i).1])
  have : charValue (σ,x) m = ((∏ i, (x i).re ^ pair m (ray σ i) : ℝ) : ℂ) := by
    unfold charValue
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    show x i ^ pair m (ray σ i) = _
    conv_lhs => rw [hx' i]
    rw [← Complex.ofReal_zpow]
  rw [this]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  exact Finset.prod_nonneg fun i _ => zpow_nonneg (hx i).2 _

/-- The norm of a real nonnegative complex number is its real part. -/
theorem norm_eq_re_of_nonneg {z : ℂ} (hz : z.im = 0 ∧ 0 ≤ z.re) : ‖z‖ = z.re := by
  have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hz.1])
  conv_lhs => rw [this]
  rw [Complex.norm_real, Real.norm_of_nonneg hz.2]

/-- The real nonnegative coordinates in the unit polydisc of height at most `1/2`. -/
def positiveBox : Set C3 :=
  (⋂ i, {x : C3 | (x i).im = 0 ∧ 0 ≤ (x i).re ∧ ‖x i‖ ≤ 1}) ∩ {x | ‖∏ i, x i‖ ≤ 1/2}

theorem isCompact_positiveBox : IsCompact positiveBox := by
  refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
    ?_ ?_
  · refine IsClosed.inter (isClosed_iInter fun i => ?_) ?_
    · exact (isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const).inter
        ((isClosed_le continuous_const (Complex.continuous_re.comp (continuous_apply i))).inter
          (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const))
    · exact isClosed_le
        (continuous_norm.comp (continuous_finsetProd _ fun i _ => continuous_apply i))
        continuous_const
  · intro x hx
    simp only [Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    exact fun i => ((Set.mem_iInter.mp hx.1) i).2.2

theorem positiveBox_height {σ : Tri} {x : C3} (hx : x ∈ positiveBox) :
    ‖height (chart σ x)‖ < 1 := by
  rw [height_chart]
  exact lt_of_le_of_lt hx.2 (by norm_num)

/-- The positive points of the chart of `σ` with coordinates in the box. -/
def positiveBoxMap [ModelHypotheses] (σ : Tri) : positiveBox → Positive := fun x =>
  ⟨capMk ⟨chart σ x.1, positiveBox_height x.2⟩,
    σ, x.1, positiveBox_height x.2, fun i => ⟨((Set.mem_iInter.mp x.2.1) i).1,
      ((Set.mem_iInter.mp x.2.1) i).2.1⟩, rfl⟩

theorem continuous_positiveBoxMap [ModelHypotheses] (σ : Tri) : Continuous (positiveBoxMap σ) :=
  Continuous.subtype_mk (capMk.continuous.comp (Continuous.subtype_mk
    ((ModelHypotheses.charts σ).continuous.comp continuous_subtype_val) _)) _

/-- The height of a positive point is real and nonnegative. -/
theorem q_positive (p : Positive) : (q p.1).im = 0 ∧ 0 ≤ (q p.1).re := by
  obtain ⟨σ, x', h, hpos, hp1⟩ := p.2
  rw [← hp1, q_capMk, height_chart]
  have hx' : ∀ i, x' i = ((x' i).re : ℂ) := fun i => Complex.ext (by simp) (by simp [(hpos i).1])
  have : ∏ i, x' i = ((∏ i, (x' i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => hx' i
  rw [this]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun i _ => (hpos i).2⟩

/-- A chart point with the same class in the cap as a nonnegative real chart point is itself
nonnegative real. -/
theorem nonneg_of_capMk_eq {σ τ : Tri} {w x : C3} (hw : ‖height (chart σ w)‖ < 1)
    (hx : ‖height (chart τ x)‖ < 1) (hxpos : ∀ i, (x i).im = 0 ∧ 0 ≤ (x i).re)
    (h : capMk ⟨chart τ x, hx⟩ = capMk ⟨chart σ w, hw⟩) :
    ∀ i, (w i).im = 0 ∧ 0 ≤ (w i).re := by
  obtain ⟨μ, hμ⟩ := exists_deck_of_capMk_eq hw hx h
  have hinv := (chart_eq_chart_iff _ _ _ _).mp hμ
  have hC : charValue (shift μ σ, w) = charValue (τ, x) := congrArg Prod.snd hinv
  intro i
  have hdual : charValue (σ, w) (dualChar σ i) = w i := charValue_dualChar σ w i
  rw [← hdual]
  -- the character values of `w` are those of the shifted point
  have : charValue (σ, w) (dualChar σ i) =
      charValue (shift μ σ, w) (dualChar σ i - (dualChar σ i 0 * μ 0 + dualChar σ i 1 * μ 1) •
        ![0,0,1]) := by
    rw [charValue_shift]
    congr 1
    ext j
    fin_cases j <;> simp [translateChar]; ring
  rw [this, hC]
  exact charValue_positive hxpos _

theorem positive_compact [ModelHypotheses] : IsCompact {p : Positive | positiveDepth p≤1/2} := by
  have hK : IsCompact (⋃ b : Bool, positiveBoxMap (0,0,b) '' Set.univ) :=
    isCompact_iUnion fun b =>
      (isCompact_iff_isCompact_univ.mp isCompact_positiveBox).image (continuous_positiveBoxMap _)
  refine hK.of_isClosed_subset (isClosed_le positiveDepth.continuous continuous_const) ?_
  intro p hp
  obtain ⟨σ, x', h, hpos, hp1⟩ := p.2
  have hnorm : ‖q p.1‖ ≤ 1/2 := by
    rw [norm_eq_re_of_nonneg (q_positive p)]; exact hp
  obtain ⟨b, x, hy, hx1, hcap⟩ := ModelHypotheses.compact_representatives p.1 hnorm
  have hxpos : ∀ i, (x i).im = 0 ∧ 0 ≤ (x i).re :=
    nonneg_of_capMk_eq hy h hpos (hp1.trans hcap.symm)
  have hxbox : x ∈ positiveBox := by
    refine ⟨Set.mem_iInter.mpr fun i => ⟨(hxpos i).1, (hxpos i).2, hx1 i⟩, ?_⟩
    show ‖∏ i, x i‖ ≤ 1/2
    rw [← height_chart (0,0,b) x, ← q_capMk ⟨_, hy⟩, hcap]
    exact hnorm
  refine Set.mem_iUnion.mpr ⟨b, ⟨x, hxbox⟩, Set.mem_univ _, ?_⟩
  apply Subtype.ext
  exact hcap

/-! ### Inward corner fields -/

open scoped Manifold ContDiff
abbrev QuadrantModel (n : ℕ) := modelWithCornersEuclideanQuadrant n
/-- A smooth vector field on a neighbourhood of the boundary of a manifold with corners, strictly
inward at every boundary face and increasing the depth function `ρ` in the interior; the depth
vanishes exactly on the boundary and has a compact sublevel. -/
structure InwardCornerField (n : ℕ) (P : Type) [TopologicalSpace P]
  [ChartedSpace (EuclideanQuadrant n) P] [IsManifold (QuadrantModel n) ∞ P] (ρ : C(P,ℝ)) where
  nonnegative : ∀ p, 0≤ρ p
  compact_bound : ℝ
  compact_bound_pos : 0<compact_bound
  compact_sublevel : IsCompact {p | ρ p≤compact_bound}
  zero_boundary : ∀ p, ρ p=0 ↔ ∃ i : Fin n, (extChartAt (QuadrantModel n) p p) i=0
  neighbourhood : Opens P
  contains_boundary : ∀ p, ρ p=0 → p∈neighbourhood
  field : (p : neighbourhood) → TangentSpace (QuadrantModel n) p.1
  smooth : ∀ p : neighbourhood, ∃ U : Opens P, p.1∈U ∧ U≤neighbourhood ∧
    ∃ V : (q : P) → TangentSpace (QuadrantModel n) q,
      ContMDiffOn (QuadrantModel n) ((QuadrantModel n).prod 𝓘(ℝ,EuclideanSpace ℝ (Fin n))) ∞
        (fun q => (⟨q,V q⟩ : TangentBundle (QuadrantModel n) P)) U ∧
      ∀ (q : neighbourhood), q.1∈U → V q.1=field q
  inward : ∀ (p : neighbourhood), ρ p.1=0 → ∀ i : Fin n,
    (extChartAt (QuadrantModel n) p.1 p.1) i=0 →
    0 < (mvfderiv (QuadrantModel n) (extChartAt (QuadrantModel n) p.1) p.1 (field p)) i
  increasing : ∀ p : neighbourhood, 0<ρ p.1 → 0 < mvfderiv (QuadrantModel n) ρ p.1 (field p)

end Geometry.Toric.A2
