/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.UrysohnsLemma

/-!
# Pushing a corner boundary into the interior

A *corner chart* of a space `P` relative to a subset `J` (the "interior") is an open partial
homeomorphism onto an open subset of the corner `{x : ℝⁿ | x₀, …, x_{k-1} ≥ 0}` with `k ≥ 1`,
under which `J` corresponds to the points with all first `k` coordinates strictly positive.

* `exists_supported_push`: near a point of a chart domain there is a homotopy of the identity,
  supported in a compact subset of the chart domain inside a prescribed open set, which in chart
  coordinates translates along the diagonal vector `(1,…,1,0,…,0)` by a radially cut-off amount.
  It preserves `J`, moves a neighbourhood of the point into `J` at every positive time, and a
  point outside `J` which stays outside `J` is not moved.
* `finite_push`: the pointwise composite of finitely many such homotopies.
* `compact_boundary_push`: if the complement of `J` is compact and covered by corner charts,
  there is a homotopy of the identity, supported in a given open neighbourhood of `Jᶜ`, which at
  every positive time moves `Jᶜ` into `J`.
* `collared_boundary_push`: the same conclusion along an open collar of a compact closed set.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Topology
open scoped BigOperators Matrix ContinuousMap

namespace Topology.InwardPush
universe u

/-- The corner `{x : ℝⁿ | xᵢ ≥ 0 for i < k}`. -/
abbrev Corner (n k : ℕ) := {x : Fin n → ℝ // ∀ i, i.val < k → 0 ≤ x i}

/-- A point of the corner whose first `k` coordinates are strictly positive. -/
def strictInterior {n k : ℕ} (x : Corner n k) : Prop := ∀ i, i.val < k → 0 < x.val i

/-- The radial cutoff equal to `1` on the ball of radius `a` about `xp` and to `0` outside the
ball of radius `b`, linear in the distance in between. -/
def radialCutoff {n : ℕ} (a b : ℝ) (xp x : Fin n → ℝ) : ℝ :=
  max 0 (min 1 ((b - ‖x - xp‖) / (b - a)))

/-- The diagonal vector `(1,…,1,0,…,0)` with `k` ones. -/
def cornerVector (n k : ℕ) : Fin n → ℝ := fun i => if i.val < k then 1 else 0

/-- The radially cut-off translation by `s d` along the diagonal vector. -/
def radialPush {n : ℕ} (k : ℕ) (a b d : ℝ) (xp x : Fin n → ℝ) (s : unitInterval) : Fin n → ℝ :=
  x + ((s : ℝ) * d * radialCutoff a b xp x) • cornerVector n k

/-- A corner chart of `P` relative to `J`: an open partial homeomorphism to the corner of
`ℝⁿ` with `0 < k ≤ n` corner coordinates under which `J` is the strict interior. -/
structure BoundaryChart (P : Type u) [TopologicalSpace P] (J : Set P) where
  n : ℕ
  k : ℕ
  k_pos : 0 < k
  k_le : k ≤ n
  chart : OpenPartialHomeomorph P (Corner n k)
  interior_iff : ∀ x ∈ chart.source, x ∈ J ↔ strictInterior (chart x)

/-! ### Corner points of complex space -/

/-- The real parts of a point of `ℂⁿ`, cut off at zero, as a point of the full corner `[0,∞)ⁿ`. -/
def cornerPart {n : ℕ} (w : Fin n → ℂ) : Corner n n :=
  ⟨fun i => max 0 (w i).re, fun _ _ => le_max_left _ _⟩

theorem continuous_cornerPart {n : ℕ} : Continuous (cornerPart (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun i =>
    continuous_const.max (Complex.continuous_re.comp (continuous_apply i))) _

/-- A point of the full corner as a point of `ℂⁿ`. -/
def cornerPoint {n : ℕ} (c : Corner n n) : Fin n → ℂ := fun i => (c.val i : ℂ)

theorem continuous_cornerPoint {n : ℕ} : Continuous (cornerPoint (n := n)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_subtype_val)

theorem cornerPoint_nonneg {n : ℕ} (c : Corner n n) :
    ∀ i, (cornerPoint c i).im = 0 ∧ 0 ≤ (cornerPoint c i).re :=
  fun i => ⟨by simp [cornerPoint], by simpa [cornerPoint] using c.2 i i.2⟩

theorem cornerPart_cornerPoint {n : ℕ} (c : Corner n n) : cornerPart (cornerPoint c) = c :=
  Subtype.ext (funext fun i => by simp [cornerPart, cornerPoint, max_eq_right (c.2 i i.2)])

theorem cornerPoint_cornerPart {n : ℕ} {w : Fin n → ℂ} (hw : ∀ i, (w i).im = 0 ∧ 0 ≤ (w i).re) :
    cornerPoint (cornerPart w) = w :=
  funext fun i => Complex.ext (by simp [cornerPart, cornerPoint, max_eq_right (hw i).2])
    (by simp [cornerPart, cornerPoint, (hw i).1])

section Push

variable {n k : ℕ}

private lemma radialCutoff_nonneg (a b : ℝ) (xp x : Fin n → ℝ) : 0 ≤ radialCutoff a b xp x :=
  le_max_left _ _

private lemma radialCutoff_le_one (a b : ℝ) (xp x : Fin n → ℝ) : radialCutoff a b xp x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_zero {a b : ℝ} (hab : a < b) {xp x : Fin n → ℝ}
    (hx : b ≤ ‖x - xp‖) : radialCutoff a b xp x = 0 := by
  have : (b - ‖x - xp‖) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left (le_trans (min_le_right _ _) this)

private lemma radialCutoff_eq_one {a b : ℝ} (hab : a < b) {xp x : Fin n → ℝ}
    (hx : ‖x - xp‖ < a) : radialCutoff a b xp x = 1 := by
  have : 1 ≤ (b - ‖x - xp‖) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  rw [radialCutoff, min_eq_left this, max_eq_right zero_le_one]

private lemma cornerVector_nonneg (i : Fin n) : 0 ≤ cornerVector n k i := by
  unfold cornerVector; split_ifs <;> norm_num

private lemma norm_cornerVector_le : ‖cornerVector n k‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
    unfold cornerVector; split_ifs <;> simp

private lemma continuous_radialPush (a b d : ℝ) (xp : Fin n → ℝ) :
    Continuous fun sx : unitInterval × (Fin n → ℝ) => radialPush k a b d xp sx.2 sx.1 := by
  unfold radialPush radialCutoff
  fun_prop

private lemma radialPush_mem (a b d : ℝ) (hd : 0 ≤ d) (xp : Fin n → ℝ) (x : Corner n k)
    (s : unitInterval) : ∀ i, i.val < k → 0 ≤ radialPush k a b d xp x.val s i := by
  intro i hi
  simp only [radialPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (x.2 i hi) (mul_nonneg (mul_nonneg (mul_nonneg s.2.1 hd)
    (radialCutoff_nonneg a b xp x.val)) (cornerVector_nonneg i))

/-- The radial push as a self-map of the corner. -/
private def pushC (a b d : ℝ) (hd : 0 ≤ d) (xp : Fin n → ℝ) (s : unitInterval) (x : Corner n k) :
    Corner n k :=
  ⟨radialPush k a b d xp x.val s, radialPush_mem a b d hd xp x s⟩

private lemma continuous_pushC (a b d : ℝ) (hd : 0 ≤ d) (xp : Fin n → ℝ) :
    Continuous fun sx : unitInterval × Corner n k => pushC a b d hd xp sx.1 sx.2 :=
  ((continuous_radialPush (k := k) a b d xp).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

private lemma pushC_eq_self {a b d : ℝ} (hab : a < b) (hd : 0 ≤ d) {xp : Fin n → ℝ}
    {s : unitInterval} {x : Corner n k} (hx : b ≤ ‖x.val - xp‖) :
    pushC a b d hd xp s x = x := by
  apply Subtype.ext
  simp [pushC, radialPush, radialCutoff_eq_zero hab hx]

/-- The radial push either fixes a point or lands within distance `c` of the centre. -/
private lemma pushC_cases {a b c d : ℝ} (hab : a < b) (hd : 0 ≤ d) (hc : d * 1 < c - b)
    {xp : Fin n → ℝ} (s : unitInterval) (x : Corner n k) :
    pushC a b d hd xp s x = x ∨ ‖(pushC a b d hd xp s x).val - xp‖ ≤ c := by
  by_cases hx : b ≤ ‖x.val - xp‖
  · exact Or.inl (pushC_eq_self hab hd hx)
  · right
    push Not at hx
    have hcoef : |(s : ℝ) * d * radialCutoff a b xp x.val| ≤ d := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg s.2.1 hd) (radialCutoff_nonneg _ _ _ _))]
      calc (s : ℝ) * d * radialCutoff a b xp x.val ≤ 1 * d * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right s.2.2 hd) (radialCutoff_le_one _ _ _ _)
              (radialCutoff_nonneg _ _ _ _) (by positivity)
        _ = d := by ring
    calc ‖(pushC a b d hd xp s x).val - xp‖
        = ‖(x.val - xp) + ((s : ℝ) * d * radialCutoff a b xp x.val) • cornerVector n k‖ := by
          simp only [pushC, radialPush]; congr 1; abel
      _ ≤ ‖x.val - xp‖ + |(s : ℝ) * d * radialCutoff a b xp x.val| * ‖cornerVector n k‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ b + d * 1 := by
          gcongr
          exact norm_cornerVector_le
      _ ≤ c := by linarith

end Push

/-- **Supported push in a corner chart.** Near a point `p` of the domain of a corner chart and
inside an open set `V ∋ p`, there is a homotopy `ψ` of the identity, supported in a compact set
`K ⊆ e.chart.source ∩ V`, which in chart coordinates is the radially cut-off translation along
the diagonal vector.  It preserves `V`, `J` and the chart domain, moves the neighbourhood `U` of
`p` into `J` at every positive time, and a point outside `J` whose image is outside `J` is fixed.
-/
theorem exists_supported_push {P : Type u} [TopologicalSpace P] [T2Space P]
    (J V : Set P) (e : BoundaryChart P J) (p : P) (hp : p ∈ e.chart.source)
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ (U : Set P) (K : Set P) (ψ : C(unitInterval × P,P)) (a b c d : ℝ),
      IsOpen U ∧ p ∈ U ∧ U ⊆ e.chart.source ∩ V ∧ IsCompact K ∧ K ⊆ e.chart.source ∩ V ∧
      0 < a ∧ a < b ∧ b < c ∧ 0 < d ∧ d * ‖cornerVector e.n e.k‖ < c - b ∧
      (∀ x : Corner e.n e.k, ‖x.val - (e.chart p).val‖ ≤ c → x ∈ e.chart.target) ∧
      (∀ x, ψ (0,x) = x) ∧
      (∀ (s : unitInterval) x, x ∉ K → ψ (s,x) = x) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => ψ (s,x)) V V) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => ψ (s,x)) J J) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => ψ (s,x)) e.chart.source e.chart.source) ∧
      (∀ (s : unitInterval), 0 < (s : ℝ) → Set.MapsTo (fun x => ψ (s,x)) U J) ∧
      (∀ (s : unitInterval) x, 0 < (s : ℝ) → x ∉ J → ψ (s,x) ∉ J → ψ (s,x) = x) ∧
      (∀ (s : unitInterval) x, x ∈ e.chart.source →
        (e.chart (ψ (s,x))).val = radialPush e.k a b d (e.chart p).val (e.chart x).val s) := by
  classical
  set φ := e.chart with hφ
  set xp : Fin e.n → ℝ := (φ p).val with hxp
  -- the open set of chart points whose preimage lies in `V`
  set W : Set (Corner e.n e.k) := φ.target ∩ φ.symm ⁻¹' V with hW
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm hV
  have hpW : φ p ∈ W := ⟨φ.map_source hp, by simpa [φ.left_inv hp] using hpV⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo (φ p) hpW
  set c : ℝ := ε / 2
  have hc : 0 < c := half_pos hε
  have hcW : ∀ x : Corner e.n e.k, ‖x.val - xp‖ ≤ c → x ∈ W := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact lt_of_le_of_lt hx (half_lt_self hε)
  set a : ℝ := c / 4
  set b : ℝ := c / 2
  set d : ℝ := c / 4
  have ha : 0 < a := by positivity
  have hab : a < b := by simp only [a, b]; linarith
  have hbc : b < c := by simp only [b]; linarith
  have hd : 0 < d := by positivity
  have hdc : d * 1 < c - b := by simp only [d, b]; linarith
  have hdc' : d * ‖cornerVector e.n e.k‖ < c - b :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left norm_cornerVector_le hd.le) hdc
  -- the push in chart coordinates
  let push : unitInterval → Corner e.n e.k → Corner e.n e.k := pushC a b d hd.le xp
  have hpush_target : ∀ s, ∀ y ∈ φ.target, push s y ∈ φ.target := by
    intro s y hy
    rcases pushC_cases (k := e.k) (xp := xp) hab hd.le hdc s y with h | h
    · have h' : push s y = y := h
      rw [h']; exact hy
    · exact (hcW _ h).1
  have hpush_V : ∀ s, ∀ x ∈ φ.source, φ.symm (push s (φ x)) = x ∨
      φ.symm (push s (φ x)) ∈ V := by
    intro s x hx
    rcases pushC_cases (k := e.k) (xp := xp) hab hd.le hdc s (φ x) with h | h
    · left; simp only [push, h, φ.left_inv hx]
    · exact Or.inr (hcW _ h).2
  -- the closed ball of radius `b` in the corner, and its preimage `K`
  set Sb : Set (Corner e.n e.k) := {y | ‖y.val - xp‖ ≤ b} with hSb
  have hSbW : Sb ⊆ W := fun y hy => hcW y (le_trans hy hbc.le)
  have hCorner : IsClosed {x : Fin e.n → ℝ | ∀ i, i.val < e.k → 0 ≤ x i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply i)
  have hSbc : IsCompact Sb := by
    have : Sb = Subtype.val ⁻¹' Metric.closedBall xp b := by
      ext y; simp [Sb, Metric.mem_closedBall, dist_eq_norm]
    rw [this]
    exact hCorner.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall xp b)
  set K : Set P := φ.symm '' Sb with hK
  have hKc : IsCompact K :=
    hSbc.image_of_continuousOn (φ.continuousOn_symm.mono fun y hy => (hSbW hy).1)
  have hKsub : K ⊆ φ.source ∩ V := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨φ.map_target (hSbW hy).1, (hSbW hy).2⟩
  have hKclosed : IsClosed K := hKc.isClosed
  -- the homotopy
  let ψf : unitInterval × P → P := fun sx =>
    if sx.2 ∈ φ.source then φ.symm (push sx.1 (φ sx.2)) else sx.2
  have hψ_out : ∀ s x, x ∉ K → ψf (s, x) = x := by
    intro s x hx
    simp only [ψf]
    split_ifs with hxs
    · have : b ≤ ‖(φ x).val - xp‖ := by
        by_contra hlt
        exact hx ⟨φ x, le_of_lt (not_le.1 hlt), φ.left_inv hxs⟩
      simp only [push, pushC_eq_self hab hd.le this, φ.left_inv hxs]
    · rfl
  have hψ_src : ∀ s x, x ∈ φ.source → ψf (s, x) = φ.symm (push s (φ x)) := by
    intro s x hx; simp [ψf, hx]
  have hψ_cont : Continuous ψf := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hxs : x ∈ φ.source
    · have hev : ψf =ᶠ[𝓝 (s, x)] fun sx => φ.symm (push sx.1 (φ sx.2)) := by
        filter_upwards [(φ.open_source.preimage continuous_snd).mem_nhds hxs] with sx hsx
        exact hψ_src sx.1 sx.2 hsx
      refine ContinuousAt.congr ?_ hev.symm
      show ContinuousAt (φ.symm ∘ fun sx : unitInterval × P => push sx.1 (φ sx.2)) (s, x)
      refine ContinuousAt.comp (x := (s, x)) (f := fun sx : unitInterval × P => push sx.1 (φ sx.2))
        (φ.continuousAt_symm (hpush_target s _ (φ.map_source hxs))) ?_
      exact (continuous_pushC (k := e.k) a b d hd.le xp).continuousAt.comp
        (continuousAt_fst.prodMk ((φ.continuousAt hxs).comp continuousAt_snd))
    · have hxK : x ∉ K := fun h => hxs (hKsub h).1
      have hev : ψf =ᶠ[𝓝 (s, x)] Prod.snd := by
        filter_upwards [(hKclosed.isOpen_compl.preimage continuous_snd).mem_nhds hxK] with sx hsx
        exact hψ_out sx.1 sx.2 hsx
      exact continuous_snd.continuousAt.congr hev.symm
  let ψ : C(unitInterval × P, P) := ⟨ψf, hψ_cont⟩
  have hψ_chart : ∀ s x, x ∈ φ.source → φ (ψ (s, x)) = push s (φ x) := by
    intro s x hx
    change φ (ψf (s, x)) = _
    rw [hψ_src s x hx, φ.right_inv (hpush_target s _ (φ.map_source hx))]
  have hψ_source : ∀ s x, x ∈ φ.source → ψ (s, x) ∈ φ.source := by
    intro s x hx
    change ψf (s, x) ∈ _
    rw [hψ_src s x hx]
    exact φ.map_target (hpush_target s _ (φ.map_source hx))
  -- interior is preserved and entered when the cutoff is positive
  have hpush_int : ∀ (s : unitInterval) (y : Corner e.n e.k), 0 < (s : ℝ) →
      0 < radialCutoff a b xp y.val → strictInterior (push s y) := by
    intro s y hs hcut i hi
    simp only [push, pushC, radialPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVector,
      if_pos hi, mul_one]
    exact add_pos_of_nonneg_of_pos (y.2 i hi) (mul_pos (mul_pos hs hd) hcut)
  have hpush_int' : ∀ (s : unitInterval) (y : Corner e.n e.k), strictInterior y →
      strictInterior (push s y) := by
    intro s y hy i hi
    simp only [push, pushC, radialPush, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hy i hi) (mul_nonneg (mul_nonneg (mul_nonneg s.2.1 hd.le)
      (radialCutoff_nonneg a b xp y.val)) (cornerVector_nonneg i))
  set U : Set P := φ.source ∩ φ ⁻¹' {y | ‖y.val - xp‖ < a} with hU
  refine ⟨U, K, ψ, a, b, c, d, ?_, ?_, ?_, hKc, hKsub, ha, hab, hbc, hd, hdc', ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact φ.isOpen_inter_preimage (isOpen_lt (continuous_norm.comp
      (continuous_subtype_val.sub continuous_const)) continuous_const)
  · exact ⟨hp, by simp [xp, ha]⟩
  · rintro x ⟨hxs, hxa⟩
    refine ⟨hxs, ?_⟩
    have := (hcW (φ x) (le_of_lt (lt_trans hxa (lt_trans hab hbc)))).2
    simpa [φ.left_inv hxs] using this
  · exact fun x hx => (hcW x hx).1
  · intro x
    change ψf (0, x) = x
    simp only [ψf]
    split_ifs with hxs
    · have : push 0 (φ x) = φ x := Subtype.ext (by simp [push, pushC, radialPush])
      rw [this, φ.left_inv hxs]
    · rfl
  · exact fun s x hx => hψ_out s x hx
  · intro s x hx
    by_cases hxs : x ∈ φ.source
    · change ψf (s, x) ∈ V
      rw [hψ_src s x hxs]
      rcases hpush_V s x hxs with h | h
      · rw [h]; exact hx
      · exact h
    · change ψf (s, x) ∈ V
      simpa [ψf, hxs] using hx
  · intro s x hx
    by_cases hxs : x ∈ φ.source
    · show ψ (s, x) ∈ J
      rw [e.interior_iff _ (hψ_source s x hxs)]
      change strictInterior (φ (ψ (s, x)))
      rw [hψ_chart s x hxs]
      exact hpush_int' s _ ((e.interior_iff x hxs).1 hx)
    · change ψf (s, x) ∈ J
      simpa [ψf, hxs] using hx
  · exact fun s x hx => hψ_source s x hx
  · intro s hs x ⟨hxs, hxa⟩
    show ψ (s, x) ∈ J
    rw [e.interior_iff _ (hψ_source s x hxs)]
    change strictInterior (φ (ψ (s, x)))
    rw [hψ_chart s x hxs]
    apply hpush_int s _ hs
    rw [radialCutoff_eq_one hab hxa]; exact one_pos
  · intro s x hs hxJ hψJ
    by_cases hxs : x ∈ φ.source
    · have hcut : radialCutoff a b xp (φ x).val = 0 := by
        by_contra hne
        apply hψJ
        rw [e.interior_iff _ (hψ_source s x hxs)]
        change strictInterior (φ (ψ (s, x)))
        rw [hψ_chart s x hxs]
        exact hpush_int s _ hs (lt_of_le_of_ne (radialCutoff_nonneg _ _ _ _) (Ne.symm hne))
      change ψf (s, x) = x
      rw [hψ_src s x hxs]
      have : push s (φ x) = φ x := Subtype.ext (by simp [push, pushC, radialPush, hcut])
      rw [this, φ.left_inv hxs]
    · change ψf (s, x) = x
      simp [ψf, hxs]
  · intro s x hxs
    rw [hψ_chart s x hxs]
    rfl

/-- The pointwise composite at time `s` of a finite list of homotopies, applied in list order. -/
def composeAt {P : Type u} [TopologicalSpace P] (ψ : List C(unitInterval × P,P))
    (s : unitInterval) (x : P) : P := ψ.foldl (fun y f => f (s,y)) x

section Compose

variable {P : Type u} [TopologicalSpace P]

private lemma composeAt_cons (f : C(unitInterval × P, P)) (L : List C(unitInterval × P, P))
    (s : unitInterval) (x : P) : composeAt (f :: L) s x = composeAt L s (f (s, x)) := rfl

private lemma continuous_composeAt (L : List C(unitInterval × P, P)) :
    Continuous fun sx : unitInterval × P => composeAt L sx.1 sx.2 := by
  induction L with
  | nil => exact continuous_snd
  | cons f L ih =>
    simp only [composeAt_cons]
    exact ih.comp (continuous_fst.prodMk f.continuous)

private lemma composeAt_eq_self (L : List C(unitInterval × P, P)) (s : unitInterval) (x : P)
    (h : ∀ f ∈ L, f (s, x) = x) : composeAt L s x = x := by
  induction L with
  | nil => rfl
  | cons f L ih =>
    rw [composeAt_cons, h f List.mem_cons_self]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

private lemma composeAt_mapsTo (L : List C(unitInterval × P, P)) (s : unitInterval) (S : Set P)
    (h : ∀ f ∈ L, Set.MapsTo (fun x => f (s, x)) S S) : Set.MapsTo (composeAt L s) S S := by
  induction L with
  | nil => exact fun x hx => hx
  | cons f L ih =>
    intro x hx
    rw [composeAt_cons]
    exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) (h f List.mem_cons_self hx)

/-- A point outside `J` stays put under every homotopy until one of them moves it into `J`;
afterwards it stays in `J`. -/
private lemma composeAt_mem (J : Set P) (L : List C(unitInterval × P, P)) (s : unitInterval)
    (x : P)
    (hJ : ∀ f ∈ L, Set.MapsTo (fun x => f (s, x)) J J)
    (hboundary : ∀ f ∈ L, f (s, x) ∉ J → f (s, x) = x) :
    ∀ y, (y ∈ J ∨ (y = x ∧ ∃ f ∈ L, f (s, x) ∈ J)) → composeAt L s y ∈ J := by
  induction L with
  | nil =>
    rintro y (hy | ⟨-, f, hf, -⟩)
    · exact hy
    · simp at hf
  | cons g L ih =>
    have hJ' : ∀ f ∈ L, Set.MapsTo (fun x => f (s, x)) J J :=
      fun f hf => hJ f (List.mem_cons_of_mem _ hf)
    have hb' : ∀ f ∈ L, f (s, x) ∉ J → f (s, x) = x :=
      fun f hf => hboundary f (List.mem_cons_of_mem _ hf)
    rintro y (hy | ⟨rfl, f, hf, hfJ⟩)
    · rw [composeAt_cons]
      exact ih hJ' hb' _ (Or.inl (hJ g List.mem_cons_self hy))
    · rw [composeAt_cons]
      by_cases hg : g (s, y) ∈ J
      · exact ih hJ' hb' _ (Or.inl hg)
      · have hgy : g (s, y) = y := hboundary g List.mem_cons_self hg
        rw [hgy]
        rcases List.mem_cons.1 hf with rfl | hfL
        · exact absurd hfJ hg
        · exact ih hJ' hb' _ (Or.inr ⟨rfl, f, hfL, hfJ⟩)

end Compose

/-- **Finite composition of supported pushes.** The composite of finitely many homotopies of the
identity, each fixing the complement of `V`, preserving `V` and `J`, and fixing a point outside
`J` whose image is outside `J`, is a homotopy of the identity with the same properties; if every
point outside `J` is moved into `J` by one of them at every positive time, then so is it by the
composite, and it lands in `V ∩ J`. -/
theorem finite_push {P : Type u} [TopologicalSpace P] (J V : Set P)
    (ψ : List C(unitInterval × P,P))
    (hstart : ∀ f ∈ ψ, ∀ x, f (0,x)=x)
    (hfix : ∀ f ∈ ψ, ∀ (s : unitInterval) x, x ∉ V → f (s,x)=x)
    (hV : ∀ f ∈ ψ, ∀ (s : unitInterval), Set.MapsTo (fun x => f (s,x)) V V)
    (hJ : ∀ f ∈ ψ, ∀ (s : unitInterval), Set.MapsTo (fun x => f (s,x)) J J)
    (hboundary : ∀ f ∈ ψ, ∀ (s : unitInterval) x, 0 < (s : ℝ) → x ∉ J → f (s,x) ∉ J →
      f (s,x)=x)
    (hcover : ∀ x ∉ J, ∃ f ∈ ψ, ∀ (s : unitInterval), 0 < (s : ℝ) → f (s,x) ∈ J) :
    Continuous (fun sx : unitInterval × P => composeAt ψ sx.1 sx.2) ∧
    (∀ x, composeAt ψ 0 x=x) ∧
    (∀ (s : unitInterval) x, x ∉ V → composeAt ψ s x=x) ∧
    (∀ (s : unitInterval), Set.MapsTo (composeAt ψ s) V V) ∧
    (∀ (s : unitInterval), Set.MapsTo (composeAt ψ s) J J) ∧
    (∀ (s : unitInterval), 0 < (s : ℝ) → Set.MapsTo (composeAt ψ s) Jᶜ (V ∩ J)) := by
  have hfixV : ∀ (s : unitInterval) x, x ∉ V → composeAt ψ s x = x :=
    fun s x hx => composeAt_eq_self ψ s x fun f hf => hfix f hf s x hx
  refine ⟨continuous_composeAt ψ, fun x => composeAt_eq_self ψ 0 x fun f hf => hstart f hf x,
    hfixV, fun s => composeAt_mapsTo ψ s V fun f hf => hV f hf s,
    fun s => composeAt_mapsTo ψ s J fun f hf => hJ f hf s, ?_⟩
  intro s hs x hx
  have hxJ : x ∉ J := hx
  have hmem : composeAt ψ s x ∈ J := by
    obtain ⟨f, hf, hfJ⟩ := hcover x hxJ
    exact composeAt_mem J ψ s x (fun f hf => hJ f hf s)
      (fun f hf => hboundary f hf s x hs hxJ) x (Or.inr ⟨rfl, f, hf, hfJ s hs⟩)
  refine ⟨?_, hmem⟩
  by_cases hxV : x ∈ V
  · exact composeAt_mapsTo ψ s V (fun f hf => hV f hf s) hxV
  · rw [hfixV s x hxV] at hmem
    exact absurd hmem hxJ

/-- **Pushing a compact corner boundary into the interior.** If the complement of `J` is compact
and every point outside `J` lies in a corner chart, then for every open `V ⊇ Jᶜ` there is a
homotopy of the identity fixing the complement of `V`, preserving `V` and `J`, which at every
positive time moves `Jᶜ` into `V ∩ J`. -/
theorem compact_boundary_push {P : Type u} [TopologicalSpace P] [T2Space P]
    (J : Set P) (hB : IsCompact Jᶜ)
    (charts : ∀ p ∉ J, ∃ e : BoundaryChart P J, p ∈ e.chart.source)
    (V : Set P) (hV : IsOpen V) (hBV : Jᶜ ⊆ V) :
    ∃ H : C(unitInterval × P,P), (∀ x, H (0,x)=x) ∧
      (∀ (s : unitInterval) x, x ∉ V → H (s,x)=x) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => H (s,x)) V V) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => H (s,x)) J J) ∧
      (∀ (s : unitInterval), 0 < (s : ℝ) → Set.MapsTo (fun x => H (s,x)) Jᶜ (V ∩ J)) := by
  classical
  have hloc : ∀ p : {p : P // p ∉ J}, ∃ (U : Set P) (ψ : C(unitInterval × P, P)),
      IsOpen U ∧ p.1 ∈ U ∧ (∀ x, ψ (0, x) = x) ∧
      (∀ (s : unitInterval) x, x ∉ V → ψ (s, x) = x) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => ψ (s, x)) V V) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => ψ (s, x)) J J) ∧
      (∀ (s : unitInterval) x, 0 < (s : ℝ) → x ∉ J → ψ (s, x) ∉ J → ψ (s, x) = x) ∧
      (∀ (s : unitInterval), 0 < (s : ℝ) → Set.MapsTo (fun x => ψ (s, x)) U J) := by
    rintro ⟨p, hp⟩
    obtain ⟨e, he⟩ := charts p hp
    obtain ⟨U, K, ψ, a, b, c, d, hUo, hpU, -, -, hKsub, -, -, -, -, -, -, h0, hK, hVV, hJJ, -,
      hUJ, hbd, -⟩ := exists_supported_push J V e p he hV (hBV hp)
    exact ⟨U, ψ, hUo, hpU, h0, fun s x hx => hK s x fun hk => hx (hKsub hk).2, hVV, hJJ, hbd,
      hUJ⟩
  choose U ψ hUo hpU h0 hfix hVV hJJ hbd hUJ using hloc
  obtain ⟨t, ht⟩ := hB.elim_finite_subcover U hUo
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hpU _⟩)
  set L := t.toList.map ψ with hL
  have hmem : ∀ f ∈ L, ∃ i, f = ψ i := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
    exact ⟨i, rfl⟩
  obtain ⟨hc, hz, hf, hv, hj, hin⟩ := finite_push J V L
    (fun f hf => by obtain ⟨i, rfl⟩ := hmem f hf; exact h0 i)
    (fun f hf => by obtain ⟨i, rfl⟩ := hmem f hf; exact hfix i)
    (fun f hf => by obtain ⟨i, rfl⟩ := hmem f hf; exact hVV i)
    (fun f hf => by obtain ⟨i, rfl⟩ := hmem f hf; exact hJJ i)
    (fun f hf => by obtain ⟨i, rfl⟩ := hmem f hf; exact hbd i)
    (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨ψ i, List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩,
        fun s hs => hUJ i s hs hxi⟩)
  exact ⟨⟨fun sx => composeAt L sx.1 sx.2, hc⟩, hz, hf, hv, hj, hin⟩

set_option linter.unusedVariables false in
/-- **Pushing along a collar.** Let `B` be compact and closed and let `h` be an open collar of `B`
whose positive levels lie in `J`.  For every open `V ⊇ B` there is a level `0 < d < a` such that
the collar flow `H (s, b) = h (b, s d)` starts at the inclusion and at every positive time lies in
`V ∩ J`. -/
theorem collared_boundary_push {P : Type u} [TopologicalSpace P] (B J : Set P)
    (hB : IsCompact B) (hBclosed : IsClosed B) (a : ℝ) (ha : 0<a)
    (h : C(B × Set.Ico (0:ℝ) a,P)) (hcollar : IsOpenEmbedding h)
    (hzero : ∀ b : B, h (b,⟨0,le_rfl,ha⟩)=b.val)
    (hpositive : ∀ b t, 0<t.val → h (b,t)∈J)
    (V : Set P) (hV : IsOpen V) (hBV : B⊆V) :
    ∃ (d : ℝ) (hd : 0<d ∧ d<a) (H : C(unitInterval × B,P)),
      (∀ (s : unitInterval) b, H (s,b)=h (b,⟨(s:ℝ)*d,mul_nonneg s.2.1 hd.1.le,
        lt_of_le_of_lt (mul_le_of_le_one_left hd.1.le s.2.2) hd.2⟩)) ∧
      (∀ b, H (0,b)=b.val) ∧
      (∀ (s : unitInterval) b, 0<(s:ℝ) → H (s,b)∈V∩J) := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB
  let z : Set.Ico (0:ℝ) a := ⟨0, le_rfl, ha⟩
  have hev : ∀ᶠ t in 𝓝 z, ∀ b ∈ (Set.univ : Set B), h (b, t) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun b _ => ?_
    have hcont : Continuous fun w : Set.Ico (0:ℝ) a × B => h (w.2, w.1) :=
      h.continuous.comp continuous_swap
    have hbV : h (b, z) ∈ V := by rw [hzero]; exact hBV b.2
    exact hcont.continuousAt.preimage_mem_nhds (hV.mem_nhds hbV)
  obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.1 hev
  set d : ℝ := min (ε / 2) (a / 2) with hd_def
  have hd0 : 0 < d := lt_min (half_pos hε) (half_pos ha)
  have hda : d < a := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha)
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let lev : unitInterval → Set.Ico (0:ℝ) a := fun s =>
    ⟨(s:ℝ) * d, mul_nonneg s.2.1 hd0.le, lt_of_le_of_lt (mul_le_of_le_one_left hd0.le s.2.2) hda⟩
  have hlev : Continuous lev := (continuous_subtype_val.mul continuous_const).subtype_mk _
  refine ⟨d, ⟨hd0, hda⟩, ⟨fun sb => h (sb.2, lev sb.1),
    h.continuous.comp (continuous_snd.prodMk (hlev.comp continuous_fst))⟩, fun s b => rfl, ?_, ?_⟩
  · intro b
    change h (b, lev 0) = b.val
    have : lev 0 = z := Subtype.ext (zero_mul d)
    rw [this, hzero]
  · intro s b hs
    change h (b, lev s) ∈ V ∩ J
    refine ⟨hεV ?_ b (Set.mem_univ b), hpositive b (lev s) (mul_pos hs hd0)⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(s:ℝ) * d - 0| < ε
    rw [sub_zero, abs_of_nonneg (mul_nonneg s.2.1 hd0.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left hd0.le s.2.2) hdε

end Topology.InwardPush
