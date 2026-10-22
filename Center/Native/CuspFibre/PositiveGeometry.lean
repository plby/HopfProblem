/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.PolarSurface
import Lib.Geometry.Toric.A2.PositivePart
import Lib.Topology.Homotopy.InwardPush

/-!
# Positive geometry of the cusp cap

The positive part `P` of the cap is the image of the nonnegative real octants of the toric
charts. Positivity of a point does not depend on the chart or the deck representative, so the
positive part of the tube is a covering of `P`; around every positive point the real parts of a
chart of the cap give a corner chart of `P` onto an open subset of `[0,∞)³` in which the
interior `{t > 0}` is the strict interior. The boundary `{t = 0} ∩ P` is compact, as a closed
subset of the compact positive sublevel.

The angular torus `T_L` acts on a toric chart by multiplying the `i`-th coordinate by the phase of
the dual ray character; the product of the three phases is one, so the action preserves the
height, commutes with the translations and descends to a continuous action on the cap, extending
the polar action on the central divisor.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-! ### The positive part -/

/-- The angular action on the coordinates of a toric chart: the `i`-th coordinate is multiplied by
the phase of the `i`-th dual ray character. -/
def inwardAngularChart (y : Tf) (σ : Tri) (x : C3) : C3 :=
  fun k => x k * (AddCircle.toCircle
    ((if σ.2.2 then ![-y 0-y 1,y 0,y 1] else ![-y 1,-y 0,y 0+y 1]) k) : ℂ)

/-- The interior `{t > 0}` of the positive part. -/
def positiveInterior : Set Positive := {p | 0<positiveDepth p}

/-- The positive part of the tube: the points whose class in the cap is positive. -/
abbrev PositiveCover := {p : Tube // capMk p ∈ positiveCap}

/-- The projection of the positive part of the tube onto the positive part of the cap. -/
def positiveCoverProjection : C(PositiveCover,Positive) :=
  ⟨fun p => ⟨capMk p.val,p.property⟩,by fun_prop⟩

/-- The projection of the positive part of the tube onto the positive part of the cap is a
covering map. -/
theorem positiveCoverProjection_isCoveringMap [ModelHypotheses] :
    IsCoveringMap positiveCoverProjection :=
  isQuotientCoveringMap_capMk.isCoveringMap.restrictPreimage positiveCap

/-- A chart point with the same class in the cap as a nonnegative real chart point is itself
nonnegative real. -/
private theorem nonneg_of_capMk_eq {σ τ : Tri} {w x : C3} (hw : ‖height (chart σ w)‖ < 1)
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

/-- A point of the tube has positive class exactly when it is a chart point with nonnegative real
coordinates. -/
theorem positiveCover_iff_chart (p : Tube) : capMk p∈positiveCap ↔
    ∃ (σ : Tri) (x : C3), (∀ i, (x i).im=0 ∧ 0≤(x i).re) ∧ p.val=chart σ x := by
  constructor
  · rintro ⟨τ, x, hx, hpos, hcap⟩
    obtain ⟨μ, hμ⟩ := (capMk_eq_capMk_iff _ _).mp hcap
    refine ⟨shift μ τ, x, hpos, ?_⟩
    rw [← hμ]
    rfl
  · rintro ⟨σ, x, hpos, hp⟩
    have hx : ‖height (chart σ x)‖ < 1 := hp ▸ p.2
    exact ⟨σ, x, hx, hpos, by congr 1; exact Subtype.ext hp.symm⟩

/-- The height of a positive point is real and nonnegative. -/
private theorem q_positive (p : Positive) : (q p.val).im = 0 ∧ 0 ≤ (q p.val).re := by
  obtain ⟨σ, x', h, hpos, hp1⟩ := p.2
  rw [← hp1, q_capMk, height_chart]
  have hx' : ∀ i, x' i = ((x' i).re : ℂ) := fun i => Complex.ext (by simp) (by simp [(hpos i).1])
  have : ∏ i, x' i = ((∏ i, (x' i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => hx' i
  rw [this]
  exact ⟨Complex.ofReal_im _, by
    rw [Complex.ofReal_re]; exact Finset.prod_nonneg fun i _ => (hpos i).2⟩

/-- The depth of a positive point is nonnegative. -/
theorem positiveDepth_nonnegative (p : Positive) : 0≤positiveDepth p := (q_positive p).2

/-- The depth of a positive point is the modulus of its height. -/
theorem positiveDepth_norm (p : Positive) : ‖q p.val‖=positiveDepth p :=
  norm_eq_re_of_nonneg (q_positive p)

/-- The boundary `{t = 0}` of the positive part is compact. -/
theorem positive_boundary_compact [ModelHypotheses] :
    IsCompact {p : Positive | positiveDepth p=0} :=
  positive_compact.of_isClosed_subset (isClosed_eq positiveDepth.continuous continuous_const)
    fun p hp => by
      show positiveDepth p ≤ 1/2
      rw [show positiveDepth p = 0 from hp]
      norm_num

/-! ### Corner charts -/

/-- The real parts of a point of `ℂ³`, cut off at zero, as a point of the corner `[0,∞)³`. -/
private def cornerPart (w : C3) : Topology.InwardPush.Corner 3 3 :=
  ⟨fun i => max 0 (w i).re, fun _ _ => le_max_left _ _⟩

private theorem continuous_cornerPart : Continuous cornerPart :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max (Complex.continuous_re.comp (continuous_apply i))) _

/-- A point of the corner as a point of `ℂ³`. -/
private def cornerPoint (c : Topology.InwardPush.Corner 3 3) : C3 := fun i => (c.val i : ℂ)

private theorem continuous_cornerPoint : Continuous cornerPoint :=
  continuous_pi fun i => Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val)

private theorem cornerPoint_nonneg (c : Topology.InwardPush.Corner 3 3) :
    ∀ i, (cornerPoint c i).im = 0 ∧ 0 ≤ (cornerPoint c i).re :=
  fun i => ⟨by simp [cornerPoint], by simpa [cornerPoint] using c.2 i i.2⟩

private theorem cornerPart_cornerPoint (c : Topology.InwardPush.Corner 3 3) :
    cornerPart (cornerPoint c) = c :=
  Subtype.ext (funext fun i => by simp [cornerPart, cornerPoint, max_eq_right (c.2 i i.2)])

private theorem cornerPoint_cornerPart {w : C3} (hw : ∀ i, (w i).im = 0 ∧ 0 ≤ (w i).re) :
    cornerPoint (cornerPart w) = w :=
  funext fun i => Complex.ext (by simp [cornerPart, cornerPoint, max_eq_right (hw i).2])
    (by simp [cornerPart, cornerPoint, (hw i).1])

open Classical in
/-- The cornerwise restriction of a chart of the cap: on the positive part, a chart of the cap
whose positive points are exactly those with nonnegative real coordinates restricts to an open
partial homeomorphism with the corner `[0,∞)³`. -/
private def positiveRestrict [ModelHypotheses] (e : OpenPartialHomeomorph Cap C3) (p₀ : Positive)
    (he : ∀ z ∈ e.source, z ∈ positiveCap ↔ ∀ i, (e z i).im = 0 ∧ 0 ≤ (e z i).re) :
    OpenPartialHomeomorph Positive (Topology.InwardPush.Corner 3 3) where
  toFun p := cornerPart (e p.val)
  invFun c := if h : cornerPoint c ∈ e.target then
      ⟨e.symm (cornerPoint c), (he _ (e.map_target h)).mpr (by rw [e.right_inv h]; exact cornerPoint_nonneg c)⟩
    else p₀
  source := {p | p.val ∈ e.source}
  target := {c | cornerPoint c ∈ e.target}
  map_source' p hp := by
    show cornerPoint (cornerPart (e p.val)) ∈ e.target
    rw [cornerPoint_cornerPart ((he _ hp).mp p.2)]
    exact e.map_source hp
  map_target' c hc := by
    rw [dif_pos (show cornerPoint c ∈ e.target from hc)]
    exact e.map_target hc
  left_inv' p hp := by
    have hpos := (he _ hp).mp p.2
    have hmem : cornerPoint (cornerPart (e p.val)) ∈ e.target := by
      rw [cornerPoint_cornerPart hpos]; exact e.map_source hp
    rw [dif_pos hmem]
    exact Subtype.ext (by
      show e.symm (cornerPoint (cornerPart (e p.val))) = p.val
      rw [cornerPoint_cornerPart hpos, e.left_inv hp])
  right_inv' c hc := by
    rw [dif_pos (show cornerPoint c ∈ e.target from hc)]
    show cornerPart (e (e.symm (cornerPoint c))) = c
    rw [e.right_inv hc, cornerPart_cornerPoint]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage continuous_cornerPoint
  continuousOn_toFun := continuous_cornerPart.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hp => hp)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Set.domRestrict {c | cornerPoint c ∈ e.target} fun c => if h : cornerPoint c ∈ e.target
        then (⟨e.symm (cornerPoint c), (he _ (e.map_target h)).mpr (by
          rw [e.right_inv h]; exact cornerPoint_nonneg c)⟩ : Positive)
        else p₀) = fun c => ⟨e.symm (cornerPoint c.val), (he _ (e.map_target c.2)).mpr (by
          rw [e.right_inv c.2]; exact cornerPoint_nonneg c.val)⟩ := by
      funext c
      exact dif_pos c.2
    rw [this]
    exact Continuous.subtype_mk (e.continuousOn_symm.comp_continuous
      (continuous_cornerPoint.comp continuous_subtype_val) fun c => c.2) _

set_option linter.unusedVariables false in
/-- Every boundary point of the positive part lies in a corner chart in which the interior
`{t > 0}` is the strict interior. -/
theorem positive_boundary_charts [ModelHypotheses] (p : Positive) (hp : positiveDepth p=0) :
    ∃ e : Topology.InwardPush.BoundaryChart Positive positiveInterior, p∈e.chart.source := by
  obtain ⟨σ, x, hx, hpos, hpx⟩ := p.2
  have hxs : x ∈ (tubeChart σ).source := (mem_tubeChart_source σ x).mpr hx
  obtain ⟨eQ, hy, heQ⟩ := isLocalHomeomorph_capMk (tubeChart σ x)
  set f := (tubeChart σ).trans eQ with hf
  have hxf : x ∈ f.source := by
    rw [hf, OpenPartialHomeomorph.trans_source]
    exact ⟨hxs, hy⟩
  have hfw : ∀ w ∈ f.source, f w = capMk (tubeChart σ w) := fun w _ => by
    rw [hf, OpenPartialHomeomorph.trans_apply, ← heQ]
  have hfs : ∀ w ∈ f.source, w ∈ (tubeChart σ).source := fun w hw => by
    rw [hf, OpenPartialHomeomorph.trans_source] at hw
    exact hw.1
  -- positivity in the chart
  have he : ∀ z ∈ f.symm.source, z ∈ positiveCap ↔
      ∀ i, (f.symm z i).im = 0 ∧ 0 ≤ (f.symm z i).re := by
    intro z hz
    have hw : f.symm z ∈ f.source := f.map_target hz
    have hw1 := (mem_tubeChart_source σ _).mp (hfs _ hw)
    have hz' : z = capMk ⟨chart σ (f.symm z), by rw [height_chart]; exact hw1⟩ := by
      conv_lhs => rw [← f.right_inv hz, hfw _ hw, tubeChart_apply σ _ hw1]
    constructor
    · rintro ⟨τ, x', hx', hpos', hz''⟩
      refine nonneg_of_capMk_eq (σ := σ) (by rw [height_chart]; exact hw1) hx' hpos' ?_
      rw [hz'', ← hz']
    · intro hpos'
      rw [hz']
      exact ⟨σ, _, _, hpos', rfl⟩
  have hpsrc : p.val ∈ f.symm.source := by
    show p.val ∈ f.target
    rw [← hpx, show (⟨chart σ x, hx⟩ : Tube) = tubeChart σ x from (tubeChart_apply σ x hx).symm,
      ← hfw x hxf]
    exact f.map_source hxf
  refine ⟨⟨3, 3, Nat.succ_pos 2, le_rfl, positiveRestrict f.symm p he, ?_⟩, hpsrc⟩
  intro z hz
  have hz' : z.val ∈ f.symm.source := hz
  have hpos' := (he _ hz').mp z.2
  have hw : f.symm z.val ∈ f.source := f.map_target hz'
  have hw1 := (mem_tubeChart_source σ _).mp (hfs _ hw)
  have hdepth : positiveDepth z = ∏ i, (f.symm z.val i).re := by
    show (q z.val).re = _
    conv_lhs => rw [← f.right_inv hz', hfw _ hw, q_capMk, height_tubeChart σ _ (hfs _ hw)]
    have hx' : ∀ i, f.symm z.val i = ((f.symm z.val i).re : ℂ) :=
      fun i => Complex.ext (by simp) (by simp [(hpos' i).1])
    rw [show ∏ i, f.symm z.val i = ((∏ i, (f.symm z.val i).re : ℝ) : ℂ) by
      rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => hx' i, Complex.ofReal_re]
  show 0 < positiveDepth z ↔ ∀ i : Fin 3, i.val < 3 → 0 < max 0 (f.symm z.val i).re
  rw [hdepth]
  simp only [fun i => max_eq_right (hpos' i).2, Fin.is_lt, forall_const]
  constructor
  · intro h i
    by_contra hi
    have : (f.symm z.val i).re = 0 := le_antisymm (not_lt.mp hi) (hpos' i).2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) this] at h
    exact lt_irrefl 0 h
  · intro h
    exact Finset.prod_pos fun i _ => h i

/-! ### The angular action -/

/-- The angular chart formula is the multiplication of each coordinate by the phase of the dual
ray character. -/
private theorem inwardAngularChart_eq (y : Tf) (σ : Tri) (x : C3) :
    inwardAngularChart y σ x = fun k => x k * torusPhase y (dualChar σ k) := by
  funext k
  rcases σ with ⟨a, b, c⟩
  unfold inwardAngularChart torusPhase
  congr 3
  cases c <;> fin_cases k <;> simp [dualChar]
  all_goals abel

/-- The angular action on chart coordinates preserves the height. -/
theorem inwardAngularChart_height (y : Tf) (σ : Tri) (x : C3) :
    height (chart σ (inwardAngularChart y σ x))=height (chart σ x) := by
  rw [inwardAngularChart_eq, height_chart, height_chart,
    prod_eq_charValue (σ, fun k => x k * torusPhase y (dualChar σ k)), prod_eq_charValue (σ, x)]
  show charValue (torusChartAct y (σ, x)) _ = _
  rw [charValue_torusChartAct]
  have : torusPhase y ![0,0,1] = 1 := by simp [torusPhase, AddCircle.toCircle_zero]
  rw [this, mul_one]

/-- The angular action preserves the height. -/
private theorem height_torusAct (y : Tf) (p : Y) : height (torusAct y p) = height p := by
  rw [← chart_out p, torusAct_chart, ← inwardAngularChart_eq, inwardAngularChart_height]

/-- The angular action on the tube. -/
private def tubeAngular (y : Tf) (t : Tube) : Tube :=
  ⟨torusAct y t.1, by rw [height_torusAct]; exact t.2⟩

private theorem capRel_tubeAngular (y : Tf) {a b : Tube} (h : capRel a b) :
    capRel (tubeAngular y a) (tubeAngular y b) := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨μ, by show deck μ (torusAct y a.1) = torusAct y b.1; rw [deck_torusAct, hμ]⟩

/-- The angular action on the cap, as a function. -/
private def capAngularFun (yp : Tf × Cap) : Cap :=
  Quotient.map' (tubeAngular yp.1) (fun _ _ h => capRel_tubeAngular yp.1 h) yp.2

/-- The angular action of `T_L` on the cap. -/
def capAngularAction [ModelHypotheses] : C(Tf × Cap,Cap) :=
  ⟨capAngularFun, by
    refine (isQuotientMap_quotient_mk' (s := capRel)).continuous_lift_prod_right ?_
    show Continuous fun p : Tf × Tube => capMk (tubeAngular p.1 p.2)
    refine capMk.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_torusAct.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))⟩

/-- The angular action on the class of a chart point is the class of the rotated chart point. -/
theorem capAngularAction_mk [ModelHypotheses] (y : Tf) (σ : Tri) (x : C3)
    (hx : ‖height (chart σ x)‖<1) :
    capAngularAction (y,capMk ⟨chart σ x,hx⟩)=
      capMk ⟨chart σ (inwardAngularChart y σ x),by rw [inwardAngularChart_height]; exact hx⟩ := by
  show capMk (tubeAngular y ⟨chart σ x, hx⟩) = _
  congr 1
  exact Subtype.ext (by
    show torusAct y (chart σ x) = chart σ (inwardAngularChart y σ x)
    rw [torusAct_chart, inwardAngularChart_eq])

/-- The angular action on the cap preserves the height. -/
theorem capAngularAction_height [ModelHypotheses] (y : Tf) (p : Cap) :
    q (capAngularAction (y,p))=q p := by
  obtain ⟨t, rfl⟩ := capMk_surjective p
  show height (torusAct y t.1) = height t.1
  exact height_torusAct y t.1

/-- On the central fibre the angular action is the polar action on the positive part of the
divisor. -/
theorem capAngularAction_central [ModelHypotheses] (y : Tf) (h : Hexagon) :
    capAngularAction (y,(normalization h.val).val)=(normalization (polarSurface (h,y))).val :=
  rfl

/-! ### The normalized planar hexagon -/

/-- The ratio `λᵢ = |aᵢ|²/(|aᵢ|²+|bᵢ|²)` of the `i`-th ordered projective-line coordinate
`[aᵢ:bᵢ]` of the three-point blowup presentation. -/
def inwardLambda [ModelHypotheses] (i : Fin 3) (s : S) : ℝ :=
  let p := (surfaceBlowupHomeo s).val.2 i
  ‖p.rep 0‖^2 / (‖p.rep 0‖^2 + ‖p.rep 1‖^2)

/-- The planar hexagon `|X| ≤ 1, |Y| ≤ 1, |Y - X| ≤ 1`. -/
def inwardHexagonRegion : Set (ℝ × ℝ) :=
  {P | |P.1|≤1 ∧ |P.2|≤1 ∧ |P.2-P.1|≤1}

/-- The planar coordinates `X = λ₀ - λ₁`, `Y = λ₂ - λ₁` of a point of the divisor. -/
def inwardHexagonCoordinates [ModelHypotheses] (s : S) : ℝ × ℝ :=
  (inwardLambda 0 s-inwardLambda 1 s,inwardLambda 2 s-inwardLambda 1 s)

/-- The normalized homeomorphism of the positive part of the divisor with the planar hexagon. -/
def inwardHexagonHomeo [ModelHypotheses] : Hexagon ≃ₜ inwardHexagonRegion := hexagonHomeo

/-- The point of the positive part of the divisor with given planar coordinates. -/
def inwardHexagonInverse [ModelHypotheses] (P : inwardHexagonRegion) : Hexagon :=
  inwardHexagonHomeo.symm P

/-- The normalized homeomorphism is given by the planar coordinates. -/
theorem normalized_hexagon_coordinates [ModelHypotheses] (h : Hexagon) :
    (inwardHexagonHomeo h).val=(inwardLambda 0 h.val-inwardLambda 1 h.val,inwardLambda 2 h.val-inwardLambda 1 h.val) :=
  rfl

/-- The inverse of the normalized homeomorphism has the prescribed planar coordinates. -/
theorem normalized_hexagon_inverse [ModelHypotheses] (P : inwardHexagonRegion) :
    inwardHexagonCoordinates (inwardHexagonHomeo.symm P).val=P.val ∧ inwardHexagonHomeo.symm P=inwardHexagonInverse P :=
  ⟨(normalized_hexagon_coordinates _).symm.trans
    (congrArg Subtype.val (inwardHexagonHomeo.apply_symm_apply P)), rfl⟩

/-- For a point of the planar hexagon there is exactly one shift `t` in the allowed interval
balancing the triple product of `(X+t, t, Y+t)` against that of the complements. -/
theorem hexagon_balance_unique (P : inwardHexagonRegion) :
    ∃! t : ℝ, max 0 (max (-P.val.1) (-P.val.2))≤t ∧
      t≤ min 1 (min (1-P.val.1) (1-P.val.2)) ∧
      (P.val.1+t)*t*(P.val.2+t)=(1-P.val.1-t)*(1-t)*(1-P.val.2-t) := by
  obtain ⟨hX, hY, hXY⟩ := P.2
  obtain ⟨t, h0, h0', h1, h1', h2, h2', hbal⟩ := exists_balance P.val.1 P.val.2 hX hY hXY
  refine ⟨t, ⟨max_le h1 (max_le (by linarith) (by linarith)),
    le_min h1' (le_min (by linarith) (by linarith)), by rw [hbal]; ring⟩, ?_⟩
  -- the difference of the two triple products is strictly increasing on the allowed interval
  have key : ∀ a b : ℝ, max 0 (max (-P.val.1) (-P.val.2)) ≤ a →
      b ≤ min 1 (min (1-P.val.1) (1-P.val.2)) → a < b →
      (P.val.1+a)*a*(P.val.2+a) - (1-P.val.1-a)*(1-a)*(1-P.val.2-a) <
        (P.val.1+b)*b*(P.val.2+b) - (1-P.val.1-b)*(1-b)*(1-P.val.2-b) := by
    intro a b ha hb hab
    have ha1 : 0 ≤ a := le_trans (le_max_left _ _) ha
    have ha2 : 0 ≤ P.val.1 + a := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha; linarith
    have ha3 : 0 ≤ P.val.2 + a := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha; linarith
    have hb1 : 0 ≤ 1 - b := by have := le_trans hb (min_le_left _ _); linarith
    have hb2 : 0 ≤ 1 - P.val.1 - b := by
      have := le_trans hb (le_trans (min_le_right _ _) (min_le_left _ _)); linarith
    have hb3 : 0 ≤ 1 - P.val.2 - b := by
      have := le_trans hb (le_trans (min_le_right _ _) (min_le_right _ _)); linarith
    set d := b - a with hd
    have hd0 : 0 < d := by linarith
    have e1 : (P.val.1+b)*b*(P.val.2+b) = (P.val.1+a)*a*(P.val.2+a) +
        d*((P.val.1+a)*a + a*(P.val.2+a) + (P.val.1+a)*(P.val.2+a)) +
        d^2*((P.val.1+a) + a + (P.val.2+a)) + d^3 := by rw [hd]; ring
    have e2 : (1-P.val.1-a)*(1-a)*(1-P.val.2-a) = (1-P.val.1-b)*(1-b)*(1-P.val.2-b) +
        d*((1-P.val.1-b)*(1-b) + (1-b)*(1-P.val.2-b) + (1-P.val.1-b)*(1-P.val.2-b)) +
        d^2*((1-P.val.1-b) + (1-b) + (1-P.val.2-b)) + d^3 := by rw [hd]; ring
    rw [e1, e2]
    have : 0 ≤ d*((P.val.1+a)*a + a*(P.val.2+a) + (P.val.1+a)*(P.val.2+a)) +
        d^2*((P.val.1+a) + a + (P.val.2+a)) := by positivity
    have : 0 ≤ d*((1-P.val.1-b)*(1-b) + (1-b)*(1-P.val.2-b) + (1-P.val.1-b)*(1-P.val.2-b)) +
        d^2*((1-P.val.1-b) + (1-b) + (1-P.val.2-b)) := by positivity
    have : 0 < d^3 := by positivity
    linarith
  have ht : max 0 (max (-P.val.1) (-P.val.2)) ≤ t :=
    max_le h1 (max_le (by linarith) (by linarith))
  have ht' : t ≤ min 1 (min (1-P.val.1) (1-P.val.2)) :=
    le_min h1' (le_min (by linarith) (by linarith))
  have hbal' : (P.val.1+t)*t*(P.val.2+t) - (1-P.val.1-t)*(1-t)*(1-P.val.2-t) = 0 := by
    rw [hbal]; ring
  rintro u ⟨hu, hu', hubal⟩
  rcases lt_trichotomy u t with h | h | h
  · have := key u t hu ht' h; linarith
  · exact h
  · have := key t u ht hu' h; linarith

/-! ### Opposite sides of the planar hexagon -/

/-- The six opposite-side translation vectors `n_k` of the base plane. -/
def inwardSidePair : Fin 6 → L :=
  ![![0,1],![1,1],![1,0],![0,-1],![-1,-1],![-1,0]]

/-- The deck translation of the `k`-th opposite-side pair is `-B₀ n_k = -r_k`. -/
theorem oppShift_eq_neg_B0_sidePair (k : Fin 6) :
    ![-boundaryRay k 0,-boundaryRay k 1]=-(B0 *ᵥ inwardSidePair k) := by
  ext i
  fin_cases k <;> fin_cases i <;> simp [boundaryRay, B0, inwardSidePair]

/-- Along the `k`-th boundary curve two of the three line ratios are fixed at `0` and `1`, and the
third is the free parameter. -/
theorem side_coordinate_triples [ModelHypotheses] (k : Fin 6) (p : CP 1) :
    (fun i => inwardLambda i ((boundaryParam k p).val))=
      let t := inwardLambda ((![2,1,0,2,1,0] : Fin 6 → Fin 3) k) ((boundaryParam k p).val)
      (![![0,1,t],![0,t,1],![t,0,1],![1,0,t],![1,t,0],![t,1,0]] : Fin 6 → Fin 3 → ℝ) k := by
  have hA := curveMap_fixed_lines k p
  have l1 := lam_of_rep_zero _ _ _ hA.1
  have l2 := lam_of_rep_zero _ _ _ hA.2
  change (fun i => lam i (curveMap k p)) =
    (![![0,1,lam (freeLine k) (curveMap k p)],![0,lam (freeLine k) (curveMap k p),1],
      ![lam (freeLine k) (curveMap k p),0,1],![1,0,lam (freeLine k) (curveMap k p)],
      ![1,lam (freeLine k) (curveMap k p),0],![lam (freeLine k) (curveMap k p),1,0]] :
        Fin 6 → Fin 3 → ℝ) k
  funext i
  fin_cases k <;> simp [fixA, fixB, idxA, idxB, freeLine] at l1 l2 ⊢ <;> fin_cases i <;>
    simp [l1, l2]

/-- Points of the planar hexagon differing by the image `G(n)` of a lattice vector are identified
by the deck translation `-B₀ n` in the toric covering space. -/
theorem hexInv_deck [ModelHypotheses] (P Q : inwardHexagonRegion) (n : L)
    (h : Q.val=P.val+(2*(n 1:ℝ)-(n 0:ℝ),(n 1:ℝ)-2*(n 0:ℝ))) :
    (inwardHexagonInverse Q).val.val=deck (-(B0 *ᵥ n)) (inwardHexagonInverse P).val.val := by
  by_cases hn : n = 0
  · subst hn
    have hPQ : Q = P := Subtype.ext (by rw [h]; simp)
    rw [hPQ]
    simp [deck_zero_apply]
  have hP := (normalized_hexagon_inverse P).1
  have hQ := (normalized_hexagon_inverse Q).1
  rw [(normalized_hexagon_inverse P).2] at hP
  rw [(normalized_hexagon_inverse Q).2] at hQ
  have e : hexagonCoords (inwardHexagonInverse Q).1 =
      hexagonCoords (inwardHexagonInverse P).1 + hexInt n := by
    change inwardHexagonCoordinates _ = inwardHexagonCoordinates _ + _
    rw [hP, hQ, h]
    rfl
  obtain ⟨k, rfl, -, hk⟩ := hexagon_pair _ _ hn e
  rw [hk]
  exact congrArg (fun μ => deck μ (inwardHexagonInverse P).val.val) (oppShift_eq_neg_B0_sidePair k)

/-! ### The cells of the base plane -/

/-- The base-coordinate map `G(z₀,z₁) = (2z₁ - z₀, z₁ - 2z₀)`. -/
def inwardHexLinear (z : Fin 2 → ℝ) : ℝ × ℝ := (2*z 1-z 0,z 1-2*z 0)

/-- The side of the planar hexagon facing the `k`-th boundary ray. -/
def inwardOnSide (k : Fin 6) (P : ℝ × ℝ) : Prop :=
  ![P.1 = -1,P.2-P.1 = 1,P.2 = 1,P.1 = 1,P.2-P.1 = -1,P.2 = -1] k

/-- The translate `n + G⁻¹(H)` of the hexagonal cell of the base plane. -/
def boundaryCell (n : L) : Set (Fin 2 → ℝ) :=
  {z | inwardHexLinear (z-fun i => (n i:ℝ))∈inwardHexagonRegion}

/-- The translated cells cover the base plane. -/
theorem boundaryCell_cover (z : Fin 2 → ℝ) : ∃ n, z∈boundaryCell n :=
  hexLin_sub_int_mem z

/-- The translated cells are closed. -/
theorem boundaryCell_closed (n : L) : IsClosed (boundaryCell n) :=
  (isClosed_collapseCell n).preimage (continuous_id.prodMk continuous_const : Continuous
    fun z : Fin 2 → ℝ => (z, (0 : Tf)))

/-- The translated cells form a locally finite family. -/
theorem boundaryCell_locallyFinite : LocallyFinite boundaryCell := by
  have : boundaryCell = fun n => (fun z : Fin 2 → ℝ => (z, (0 : Tf))) ⁻¹' collapseCell n := by
    funext n; ext z; rfl
  rw [this]
  exact locallyFinite_collapseCell.preimage_continuous (continuous_id.prodMk continuous_const)

/-- Two translated cells meet only along opposite sides, paired by one of the six side vectors. -/
theorem boundaryCell_overlap (z : Fin 2 → ℝ) (n m : L)
    (hn : z∈boundaryCell n) (hm : z∈boundaryCell m) :
    n=m ∨ ∃ k : Fin 6, n-m=inwardSidePair k ∧ inwardOnSide k (inwardHexLinear (z-fun i => (n i:ℝ))) := by
  by_cases h : n = m
  · exact Or.inl h
  refine Or.inr ?_
  have e : hexLin (z - fun i => (m i : ℝ)) = hexLin (z - fun i => (n i : ℝ)) + hexInt (n - m) := by
    ext <;> simp [hexLin, hexInt] <;> ring
  have hP := hexGauge_le_one_of_mem hn
  have hP' := hexGauge_le_one_of_mem hm
  change hexGauge (hexLin (z - fun i => (m i : ℝ))) ≤ 1 at hP'
  rw [e] at hP'
  exact hexagon_translate_cases hP hP' (sub_ne_zero.mpr h)

end Geometry.Toric.A2
