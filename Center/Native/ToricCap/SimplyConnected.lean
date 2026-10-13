/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover
import Center.Native.ToricCap.Freeness

/-!
# The tube `Y_{<1}` is simply connected: `π₁(Y_ε) = 0`

The paper's Lemma 2.6: "the fan rays span `Λ_tor ⊕ ℤ`, so the standard toric fundamental-group
calculation gives `π₁(Y_ε) = 0`".  Here the computation is made with the open-cover criterion of
`Lib` (`simplyConnectedSpace_of_open_cover`): the tube is covered by the charts
`C_σ = {x ∈ ℂ³ : |x₀x₁x₂| < 1}`, each star-shaped (so contractible, so simply connected), all
containing the torus point `o = (1, 1, 1/2)`, and any two of them meet in the image of
`{x' ∈ Dom σ' σ : |x'₀x'₁x'₂| < 1}` (the chart of the common face), which is path connected: a
point is joined to `(1/2, 1/2, 1/2)` by shrinking the coordinates of the common rays to `0`,
moving the remaining nonzero coordinates to `1/2` through the exponential, and growing the
shrunk coordinates back to `1/2` (`isPathConnected_domBall`).

(The "standard calculation" `π₁(X_Σ) = N/⟨rays⟩` is this argument: once the charts are simply
connected and their overlaps connected, the loops of the torus die in the charts of the rays.)

Everything in this module is proved.
-/

open Topology Filter Set Complex

noncomputable section

namespace Center.Native.ToricCap

/-! ## The chart balls of the tube -/

/-- The chart `{|x₀x₁x₂| < 1}` of the tube. -/
def tubeChart : Set (Fin 3 → ℂ) := {x | ‖x 0 * x 1 * x 2‖ < 1}

theorem chart_mem_tubeSet {σ : Tri} {x : Fin 3 → ℂ} (hx : x ∈ tubeChart) : chart σ x ∈ tubeSet := by
  show ‖height (chart σ x)‖ < 1
  rw [height_chart]; exact hx

/-- The chart of `σ` as a map `tubeChart → Tube`. -/
def tubeChartMap (σ : Tri) (x : tubeChart) : Tube := ⟨chart σ x.1, chart_mem_tubeSet x.2⟩

theorem tubeChartMap_isEmbedding (σ : Tri) : Topology.IsEmbedding (tubeChartMap σ) := by
  have : tubeChartMap σ = Set.codRestrict (chart σ ∘ Subtype.val) tubeSet
      fun x => chart_mem_tubeSet x.2 := rfl
  rw [this]
  exact ((chart_isOpenEmbedding σ).isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _

/-- The open cover of the tube by the charts. -/
def tubeCover (σ : Tri) : Set Tube := Set.range (tubeChartMap σ)

theorem tubeCover_eq (σ : Tri) : tubeCover σ = Subtype.val ⁻¹' Set.range (chart σ) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
  · rintro ⟨x, hx⟩
    have hx' : x ∈ tubeChart := by
      show ‖x 0 * x 1 * x 2‖ < 1
      rw [← height_chart, hx]; exact y.2
    exact ⟨⟨x, hx'⟩, Subtype.ext hx⟩

theorem isOpen_tubeCover (σ : Tri) : IsOpen (tubeCover σ) := by
  rw [tubeCover_eq]
  exact (chart_isOpenEmbedding σ).isOpen_range.preimage continuous_subtype_val

theorem iUnion_tubeCover : ⋃ σ, tubeCover σ = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro y
  induction hy : y.1 using Threefold.ind with
  | h σ x =>
  exact Set.mem_iUnion.mpr ⟨σ, by rw [tubeCover_eq]; exact ⟨x, hy.symm⟩⟩

/-- The chart is star-shaped around the origin. -/
theorem starConvex_tubeChart : StarConvex ℝ 0 tubeChart := by
  intro x hx a b ha hb hab
  show ‖(a • (0 : Fin 3 → ℂ) + b • x) 0 * (a • (0 : Fin 3 → ℂ) + b • x) 1 *
    (a • (0 : Fin 3 → ℂ) + b • x) 2‖ < 1
  simp only [smul_zero, zero_add, Pi.smul_apply, Complex.real_smul]
  rw [show (b : ℂ) * x 0 * ((b : ℂ) * x 1) * ((b : ℂ) * x 2) = (b : ℂ) ^ 3 * (x 0 * x 1 * x 2) by ring,
    norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  have hx' : ‖x 0 * x 1 * x 2‖ < 1 := hx
  have hb1 : b ≤ 1 := by linarith
  calc b ^ 3 * ‖x 0 * x 1 * x 2‖ ≤ 1 * ‖x 0 * x 1 * x 2‖ := by
        gcongr; exact pow_le_one₀ hb hb1
    _ < 1 := by rw [one_mul]; exact hx'

theorem isSimplyConnected_tubeCover (σ : Tri) : IsSimplyConnected (tubeCover σ) := by
  have h1 : ContractibleSpace tubeChart :=
    starConvex_tubeChart.contractibleSpace ⟨0, by show ‖(0 : ℂ) * 0 * 0‖ < 1; simp⟩
  have h2 : ContractibleSpace (tubeCover σ) :=
    (tubeChartMap_isEmbedding σ).toHomeomorph.symm.contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

/-! ## The common base point -/

/-- The torus point `(1, 1, 1/2)`. -/
def baseTorus : Fin 3 → ℂ := ![1, 1, 1 / 2]

theorem baseTorus_ne_zero (k : Fin 3) : baseTorus k ≠ 0 := by
  fin_cases k <;> simp [baseTorus]

theorem torusMk_baseTorus_mem : torusMk baseTorus ∈ tubeSet := by
  show ‖height (torusMk baseTorus)‖ < 1
  rw [height_torusMk baseTorus_ne_zero]
  simp [baseTorus]; norm_num

/-- The base point of the tube. -/
def tubeBase : Tube := ⟨torusMk baseTorus, torusMk_baseTorus_mem⟩

theorem tubeBase_mem_tubeCover (σ : Tri) : tubeBase ∈ tubeCover σ := by
  rw [tubeCover_eq]
  exact ⟨_, (torusMk_eq_chart σ baseTorus_ne_zero).symm⟩

/-! ## The overlaps are path connected -/

/-- The domain of a transition map inside the tube chart. -/
def domBall (σ' σ : Tri) : Set (Fin 3 → ℂ) := {x' | x' ∈ Dom σ' σ ∧ ‖x' 0 * x' 1 * x' 2‖ < 1}

/-- Whether the `j`-th ray of `σ'` is a ray of `σ` (a decidable test, kept irreducible). -/
irreducible_def inCommon (σ' σ : Tri) (j : Fin 3) : Bool := decide (∃ i, ray σ i = ray σ' j)

theorem inCommon_eq_true_iff (σ' σ : Tri) (j : Fin 3) :
    inCommon σ' σ j = true ↔ ∃ i, ray σ i = ray σ' j := by rw [inCommon_def]; simp

theorem mem_Dom_iff_inCommon (σ' σ : Tri) (x' : Fin 3 → ℂ) :
    x' ∈ Dom σ' σ ↔ ∀ j, x' j = 0 → inCommon σ' σ j = true := by
  simp only [Dom, Set.mem_ofPred_eq, inCommon_eq_true_iff]

/-- A path in `ℂ³` given by continuous coordinate functions. -/
def coordPath {x y : Fin 3 → ℂ} (f : ℝ → Fin 3 → ℂ) (hf : Continuous f) (h0 : f 0 = x)
    (h1 : f 1 = y) : Path x y where
  toFun t := f t
  continuous_toFun := hf.comp continuous_subtype_val
  source' := h0
  target' := h1

theorem coordPath_apply {x y : Fin 3 → ℂ} (f : ℝ → Fin 3 → ℂ) (hf : Continuous f) (h0 : f 0 = x)
    (h1 : f 1 = y) (t : unitInterval) : coordPath f hf h0 h1 t = f t := rfl

/-- The half point `(1/2, 1/2, 1/2)`. -/
def halfPoint : Fin 3 → ℂ := fun _ => 1 / 2

theorem norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]

/-- A product of three coordinates vanishes with any one of them. -/
theorem prod3_eq_zero (x : Fin 3 → ℂ) (j : Fin 3) (h : x j = 0) : x 0 * x 1 * x 2 = 0 := by
  fin_cases j
  · have h' : x 0 = 0 := h; simp [h']
  · have h' : x 1 = 0 := h; simp [h']
  · have h' : x 2 = 0 := h; simp [h']

/-- Norms of products of three numbers, each bounded by `1/2`. -/
theorem norm_prod_lt_one_of_le_half {a0 a1 a2 : ℂ} (h0 : ‖a0‖ ≤ 1 / 2) (h1 : ‖a1‖ ≤ 1 / 2)
    (h2 : ‖a2‖ ≤ 1 / 2) : ‖a0 * a1 * a2‖ < 1 := by
  rw [norm_mul, norm_mul]
  have := norm_nonneg a0; have := norm_nonneg a1; have := norm_nonneg a2
  nlinarith [mul_nonneg (norm_nonneg a0) (norm_nonneg a1)]

theorem norm_prod3_le {a0 a1 a2 b0 b1 b2 : ℂ} (h0 : ‖a0‖ ≤ ‖b0‖) (h1 : ‖a1‖ ≤ ‖b1‖)
    (h2 : ‖a2‖ ≤ ‖b2‖) : ‖a0 * a1 * a2‖ ≤ ‖b0 * b1 * b2‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr

theorem halfPoint_mem_domBall (σ' σ : Tri) : halfPoint ∈ domBall σ' σ := by
  refine ⟨fun j hj => absurd hj (by simp [halfPoint]), ?_⟩
  exact norm_prod_lt_one_of_le_half (by rw [halfPoint, norm_half]) (by rw [halfPoint, norm_half])
    (by rw [halfPoint, norm_half])

/-- The exponential interpolation from a nonzero `z` to `1/2`: `exp ((1-t) log z + t log (1/2))`. -/
def expInterp (z : ℂ) (t : ℝ) : ℂ := exp (((1 - t : ℝ) : ℂ) * log z + (t : ℂ) * log (1 / 2))

theorem continuous_expInterp (z : ℂ) : Continuous (expInterp z) := by
  unfold expInterp; fun_prop

theorem expInterp_zero {z : ℂ} (hz : z ≠ 0) : expInterp z 0 = z := by
  simp [expInterp, exp_log hz]

theorem expInterp_one (z : ℂ) : expInterp z 1 = 1 / 2 := by
  unfold expInterp
  rw [show ((1 - (1 : ℝ) : ℝ) : ℂ) = 0 by norm_num, zero_mul, zero_add, ofReal_one, one_mul,
    exp_log (by norm_num)]

theorem expInterp_ne_zero (z : ℂ) (t : ℝ) : expInterp z t ≠ 0 := exp_ne_zero _

/-- The norm of the interpolation is at most `1/2` when `|z| ≤ 1/2` and `0 ≤ t ≤ 1`. -/
theorem norm_expInterp_le {z : ℂ} (hz : z ≠ 0) (hz' : ‖z‖ ≤ 1 / 2) {t : ℝ} (_ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : ‖expInterp z t‖ ≤ 1 / 2 := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [expInterp, norm_exp, add_re, re_ofReal_mul, re_ofReal_mul, log_re, log_re, Real.exp_add,
    mul_comm (1 - t) _, mul_comm t _, Real.exp_mul, Real.exp_mul, Real.exp_log hpos, norm_half,
    Real.exp_log (by norm_num)]
  calc ‖z‖ ^ (1 - t) * (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ (1 - t) * (1 / 2 : ℝ) ^ t := by
        gcongr
    _ = 1 / 2 := by rw [← Real.rpow_add (by norm_num)]; simp

/-! ### The three coordinate motions, selected by a Boolean -/

/-- Shrink a coordinate to `0` when selected: `(1 - t) z`, else keep `z`. -/
def coordA (b : Bool) (t : ℝ) (z : ℂ) : ℂ := if b then ((1 - t : ℝ) : ℂ) * z else z

/-- Keep `0` when selected, else interpolate exponentially to `1/2`. -/
def coordB (b : Bool) (t : ℝ) (z : ℂ) : ℂ := if b then 0 else expInterp z t

/-- Grow from `0` to `1/2` when selected, else keep `1/2`. -/
def coordC (b : Bool) (t : ℝ) : ℂ := if b then (t : ℂ) * (1 / 2 : ℂ) else (1 / 2 : ℂ)

theorem continuous_coordA (b : Bool) (z : ℂ) : Continuous fun t => coordA b t z := by
  cases b <;> simp [coordA] <;> fun_prop

theorem continuous_coordB (b : Bool) (z : ℂ) : Continuous fun t => coordB b t z := by
  cases b
  · simp only [coordB, Bool.false_eq_true, if_false]; exact continuous_expInterp z
  · simp only [coordB, if_true]; exact continuous_const

theorem continuous_coordC (b : Bool) : Continuous fun t => coordC b t := by
  cases b <;> simp [coordC] <;> fun_prop

theorem coordA_zero (b : Bool) (z : ℂ) : coordA b 0 z = z := by cases b <;> simp [coordA]

theorem coordA_one (b : Bool) (z : ℂ) : coordA b 1 z = if b then 0 else z := by
  cases b <;> simp [coordA]

theorem coordB_zero {b : Bool} {z : ℂ} (hz : b = false → z ≠ 0) :
    coordB b 0 z = if b then 0 else z := by
  cases b
  · simp [coordB, expInterp_zero (hz rfl)]
  · simp [coordB]

theorem coordB_one (b : Bool) (z : ℂ) : coordB b 1 z = if b then 0 else (1 / 2 : ℂ) := by
  cases b <;> simp [coordB, expInterp_one]

theorem coordC_zero (b : Bool) : coordC b 0 = if b then 0 else (1 / 2 : ℂ) := by
  cases b <;> simp [coordC]

theorem coordC_one (b : Bool) : coordC b 1 = 1 / 2 := by cases b <;> simp [coordC]

theorem coordA_eq_zero {b : Bool} {t : ℝ} {z : ℂ} (h : coordA b t z = 0) (hz : b = false → z ≠ 0) :
    b = true := by
  cases b
  · simp [coordA] at h; exact absurd h (hz rfl)
  · rfl

theorem coordB_eq_zero {b : Bool} {t : ℝ} {z : ℂ} (h : coordB b t z = 0) : b = true := by
  cases b
  · simp [coordB] at h; exact absurd h (expInterp_ne_zero _ _)
  · rfl

theorem coordC_eq_zero {b : Bool} {t : ℝ} (h : coordC b t = 0) : b = true := by
  cases b
  · simp [coordC] at h
  · rfl

theorem norm_coordA_le (b : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℂ) :
    ‖coordA b t z‖ ≤ ‖z‖ := by
  cases b
  · simp [coordA]
  · simp only [coordA, if_true, norm_mul, norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

theorem norm_coordC_le (b : Bool) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖coordC b t‖ ≤ 1 / 2 := by
  cases b
  · simp only [coordC, Bool.false_eq_true, if_false, norm_half, le_refl]
  · simp only [coordC, if_true, norm_mul, norm_real, Real.norm_eq_abs, norm_half]
    rw [abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (by norm_num) ht1

theorem coordB_of_true {b : Bool} (hb : b = true) (t : ℝ) (z : ℂ) : coordB b t z = 0 := by
  rw [hb]; rfl

/-- Every point of the domain ball is joined to the half point inside it. -/
theorem joinedIn_domBall_halfPoint (σ' σ : Tri) {x' : Fin 3 → ℂ} (hx' : x' ∈ domBall σ' σ) :
    JoinedIn (domBall σ' σ) x' halfPoint := by
  obtain ⟨hdom, hnorm⟩ := hx'
  rw [mem_Dom_iff_inCommon] at hdom
  have hnz : ∀ j, inCommon σ' σ j = false → x' j ≠ 0 := fun j hj hx => by
    have := hdom j hx; rw [this] at hj; exact Bool.noConfusion hj
  by_cases hJ : ∃ j, inCommon σ' σ j = true
  · obtain ⟨j₀, hj₀⟩ := hJ
    -- Step A: shrink the common coordinates to `0`
    have stepA : JoinedIn (domBall σ' σ) x' (fun j => if inCommon σ' σ j then 0 else x' j) := by
      refine ⟨coordPath (fun t j => coordA (inCommon σ' σ j) t (x' j))
        (continuous_pi fun j => continuous_coordA _ _) (funext fun j => coordA_zero _ _)
        (funext fun j => coordA_one _ _), fun t => ?_⟩
      rw [coordPath_apply]
      refine ⟨(mem_Dom_iff_inCommon _ _ _).mpr fun j hj => coordA_eq_zero hj (hnz j), ?_⟩
      exact lt_of_le_of_lt (norm_prod3_le (norm_coordA_le _ t.2.1 t.2.2 _)
        (norm_coordA_le _ t.2.1 t.2.2 _) (norm_coordA_le _ t.2.1 t.2.2 _)) hnorm
    -- Step B: move the other coordinates to `1/2`; the product vanishes at `j₀`
    have stepB : JoinedIn (domBall σ' σ) (fun j => if inCommon σ' σ j then 0 else x' j)
        (fun j => if inCommon σ' σ j then 0 else (1 / 2 : ℂ)) := by
      refine ⟨coordPath (fun t j => coordB (inCommon σ' σ j) t (x' j))
        (continuous_pi fun j => continuous_coordB _ _) (funext fun j => coordB_zero (hnz j))
        (funext fun j => coordB_one _ _), fun t => ?_⟩
      rw [coordPath_apply]
      refine ⟨(mem_Dom_iff_inCommon _ _ _).mpr fun j hj => coordB_eq_zero hj, ?_⟩
      rw [prod3_eq_zero (fun j => coordB (inCommon σ' σ j) (t : ℝ) (x' j)) j₀
        (coordB_of_true hj₀ _ _), norm_zero]
      exact one_pos
    -- Step C: grow the common coordinates to `1/2`
    have stepC : JoinedIn (domBall σ' σ) (fun j => if inCommon σ' σ j then 0 else (1 / 2 : ℂ))
        halfPoint := by
      refine ⟨coordPath (fun t j => coordC (inCommon σ' σ j) t)
        (continuous_pi fun j => continuous_coordC _) (funext fun j => coordC_zero _)
        (funext fun j => coordC_one _), fun t => ?_⟩
      rw [coordPath_apply]
      refine ⟨(mem_Dom_iff_inCommon _ _ _).mpr fun j hj => coordC_eq_zero hj, ?_⟩
      exact norm_prod_lt_one_of_le_half (norm_coordC_le _ t.2.1 t.2.2) (norm_coordC_le _ t.2.1 t.2.2)
        (norm_coordC_le _ t.2.1 t.2.2)
    exact (stepA.trans stepB).trans stepC
  · -- no common coordinates: every coordinate is nonzero
    push Not at hJ
    have hnz' : ∀ j, x' j ≠ 0 := fun j => hnz j (by simpa using hJ j)
    have hdom' : ∀ (w : Fin 3 → ℂ), (∀ j, w j ≠ 0) → w ∈ Dom σ' σ := fun w hw =>
      (mem_Dom_iff_inCommon _ _ _).mpr fun j hj => absurd hj (hw j)
    -- Step (i): scale all coordinates down by `1/(2M)`
    set M : ℝ := max 1 (max ‖x' 0‖ (max ‖x' 1‖ ‖x' 2‖)) with hM
    have hM1 : 1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := by linarith
    have hMj : ∀ j, ‖x' j‖ ≤ M := fun j => by
      fin_cases j
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    let sc : ℝ → ℝ := fun t => 1 - t * (1 - 1 / (2 * M))
    have hsc : ∀ t : unitInterval, 1 / (2 * M) ≤ sc t ∧ sc t ≤ 1 := fun t => by
      have h1 : 1 / (2 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have := t.2.1; have := t.2.2
      constructor <;> simp only [sc] <;> nlinarith
    let x'' : Fin 3 → ℂ := fun j => ((1 / (2 * M) : ℝ) : ℂ) * x' j
    have hx''nz : ∀ j, x'' j ≠ 0 := fun j =>
      mul_ne_zero (by exact_mod_cast (by positivity : (1 / (2 * M) : ℝ) ≠ 0)) (hnz' j)
    have hx''le : ∀ j, ‖x'' j‖ ≤ 1 / 2 := fun j => by
      simp only [x'', norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * M))]
      calc 1 / (2 * M) * ‖x' j‖ ≤ 1 / (2 * M) * M := by gcongr; exact hMj j
        _ = 1 / 2 := by field_simp
    have stepI : JoinedIn (domBall σ' σ) x' x'' := by
      refine ⟨coordPath (fun t j => ((sc t : ℝ) : ℂ) * x' j) (by fun_prop) ?_ ?_, fun t => ?_⟩
      · funext j; simp [sc]
      · funext j; simp [sc, x'']
      · rw [coordPath_apply]
        obtain ⟨hc1, hc2⟩ := hsc t
        have hcpos : 0 < sc t := lt_of_lt_of_le (by positivity) hc1
        refine ⟨hdom' _ fun j => mul_ne_zero (by exact_mod_cast hcpos.ne') (hnz' j), ?_⟩
        have hb : ∀ j, ‖((sc t : ℝ) : ℂ) * x' j‖ ≤ ‖x' j‖ := fun j => by
          rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hcpos]
          exact mul_le_of_le_one_left (norm_nonneg _) hc2
        exact lt_of_le_of_lt (norm_prod3_le (hb 0) (hb 1) (hb 2)) hnorm
    -- Step (ii): interpolate exponentially to `1/2`
    have stepII : JoinedIn (domBall σ' σ) x'' halfPoint := by
      refine ⟨coordPath (fun t j => expInterp (x'' j) t)
        (continuous_pi fun j => continuous_expInterp _) ?_ ?_, fun t => ?_⟩
      · funext j; exact expInterp_zero (hx''nz j)
      · funext j; exact expInterp_one _
      · rw [coordPath_apply]
        have hb : ∀ j, ‖expInterp (x'' j) t‖ ≤ 1 / 2 := fun j =>
          norm_expInterp_le (hx''nz j) (hx''le j) t.2.1 t.2.2
        exact ⟨hdom' _ fun j => expInterp_ne_zero _ _, norm_prod_lt_one_of_le_half (hb 0) (hb 1) (hb 2)⟩
    exact stepI.trans stepII

theorem isPathConnected_domBall (σ' σ : Tri) : IsPathConnected (domBall σ' σ) := by
  rw [isPathConnected_iff]
  refine ⟨⟨halfPoint, halfPoint_mem_domBall σ' σ⟩, fun x hx y hy => ?_⟩
  exact (joinedIn_domBall_halfPoint σ' σ hx).trans (joinedIn_domBall_halfPoint σ' σ hy).symm

/-- The domain ball mapped into the tube through the chart of `σ'`. -/
def domMap (σ' σ : Tri) (x : domBall σ' σ) : Tube := ⟨chart σ' x.1, chart_mem_tubeSet x.2.2⟩

theorem continuous_domMap (σ' σ : Tri) : Continuous (domMap σ' σ) :=
  ((continuous_chart σ').comp continuous_subtype_val).subtype_mk _

/-- The overlap of two chart balls of the tube is the image of the domain ball. -/
theorem tubeCover_inter (σ σ' : Tri) : tubeCover σ ∩ tubeCover σ' = Set.range (domMap σ' σ) := by
  ext y
  constructor
  · rintro ⟨hσ, hσ'⟩
    rw [tubeCover_eq] at hσ hσ'
    obtain ⟨x, hx⟩ := hσ
    obtain ⟨x', hx'⟩ := hσ'
    have h := (chart_eq_chart_iff σ σ' x x').mp (hx.trans hx'.symm)
    have hx'1 : x' ∈ tubeChart := by
      show ‖x' 0 * x' 1 * x' 2‖ < 1
      rw [← height_chart, hx']; exact y.2
    exact ⟨⟨x', h.1, hx'1⟩, Subtype.ext hx'⟩
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [tubeCover_eq]
      exact ⟨transition σ' σ x.1, (chart_eq_chart_iff σ σ' _ _).mpr ⟨x.2.1, rfl⟩⟩
    · rw [tubeCover_eq]
      exact ⟨x.1, rfl⟩

theorem isPathConnected_tubeCover_inter (σ σ' : Tri) : IsPathConnected (tubeCover σ ∩ tubeCover σ') := by
  rw [tubeCover_inter]
  have : PathConnectedSpace (domBall σ' σ) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_domBall σ' σ)
  exact isPathConnected_range (continuous_domMap σ' σ)

/-! ## The tube is simply connected -/

/-- **`π₁(Y_{<1}) = 0`.** -/
instance : SimplyConnectedSpace Tube :=
  simplyConnectedSpace_of_open_cover tubeCover isOpen_tubeCover iUnion_tubeCover
    isSimplyConnected_tubeCover tubeBase tubeBase_mem_tubeCover isPathConnected_tubeCover_inter

instance : PathConnectedSpace Tube := inferInstance

/-- The cap is path connected. -/
instance : PathConnectedSpace Cap := by
  rw [pathConnectedSpace_iff_univ, ← Set.image_univ_of_surjective capMk_surjective]
  exact (pathConnectedSpace_iff_univ.mp inferInstance).image continuous_capMk

/-- **`π₁(N₀) ≅ Λ̄ᵐᵒᵖ`** by monodromy at a point of the tube. -/
def capFundamentalGroupEquiv (y : Tube) : FundamentalGroup Cap (capMk y) ≃* Deckᵐᵒᵖ :=
  isQuotientCoveringMap_capMk.fundamentalGroupEquiv ⟨y, rfl⟩

end Center.Native.ToricCap
