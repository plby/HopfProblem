/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Homotopy.LocalCollapse
import Lib.Geometry.Toric.A2.Model

/-!
# The local collapse of a normal crossing

Let `f : X → ℂ` be continuous on a metrizable space and suppose that near `p ∈ f⁻¹(0)` a chart
`e : X → ℂ³` writes `f` as the product of the coordinates.  Let `I` be the coordinates vanishing
at `p`, choose a polydisc around `e p` in the chart on which the other coordinates stay away
from zero, and a cutoff `χ` equal to one on the half polydisc and vanishing near its boundary.
With `m(x) = min_{i ∈ I} |xᵢ|`, the coordinate shrink

  `h_s(x)_i = (1 − s χ(x) m(x)/|xᵢ|) xᵢ` for `i ∈ I`, `h_s(x)_j = x_j` for `j ∉ I`

(`coordinateShrink`) is continuous (`coordinateShrink_continuous`): at a vanishing coordinate the
displacement is at most `|xᵢ|`.  Extended by the identity off the polydisc it starts at the
identity, fixes `f⁻¹(0)`, never increases `|f|` (the shrink factors lie in `[0,1]`), and at time
one sends the half polydisc into `f⁻¹(0)`, since a coordinate of minimum modulus becomes zero
(`coordinateProduct_localCollapse`).

## Main results

* `Geometry.Toric.A2.coordinateShrink_continuous`: continuity of the coordinate shrink.
* `Geometry.Toric.A2.coordinateProduct_localCollapse`: the local collapse of `|f|` at a normal
  crossing point.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Filter
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- The coordinate shrink: the coordinates in `I` are scaled by `1 − s χ(x) m(x)/|xᵢ|`, where
`m(x)` is the minimum modulus of the coordinates in `I`; the other coordinates are unchanged. -/
def coordinateShrink (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ)) (s : unitInterval) (x : C3) : C3 :=
  fun i => if i∈I then (1-(s:ℝ)*χ x*(I.inf' hI (fun j => ‖x j‖))/‖x i‖) • x i else x i

/-- The minimum modulus of the coordinates in `I`. -/
def minModulus (I : Finset (Fin 3)) (hI : I.Nonempty) (x : C3) : ℝ := I.inf' hI (fun j => ‖x j‖)

theorem minModulus_nonneg (I : Finset (Fin 3)) (hI : I.Nonempty) (x : C3) :
    0 ≤ minModulus I hI x := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' hI (fun j => ‖x j‖)
  rw [minModulus, h]
  exact norm_nonneg _

theorem minModulus_le (I : Finset (Fin 3)) (hI : I.Nonempty) (x : C3) {i : Fin 3} (hi : i ∈ I) :
    minModulus I hI x ≤ ‖x i‖ :=
  Finset.inf'_le _ hi

theorem continuous_minModulus (I : Finset (Fin 3)) (hI : I.Nonempty) :
    Continuous (minModulus I hI) :=
  continuous_iff_continuousAt.mpr fun _ =>
    ContinuousAt.finset_inf'_apply hI fun i _ => (continuous_apply i).norm.continuousAt

/-- The shrink factor of a coordinate in `I`. -/
def shrinkFactor (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ)) (s : unitInterval) (x : C3)
    (i : Fin 3) : ℝ :=
  1-(s:ℝ)*χ x*(I.inf' hI (fun j => ‖x j‖))/‖x i‖

theorem coordinateShrink_apply_of_mem (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (s : unitInterval) (x : C3) {i : Fin 3} (hi : i ∈ I) :
    coordinateShrink I hI χ s x i = shrinkFactor I hI χ s x i • x i := by
  simp [coordinateShrink, shrinkFactor, hi]

theorem coordinateShrink_apply_of_not_mem (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (s : unitInterval) (x : C3) {i : Fin 3} (hi : i ∉ I) :
    coordinateShrink I hI χ s x i = x i := by
  simp [coordinateShrink, hi]

/-- The shrink factor lies in `[0, 1]`. -/
theorem shrinkFactor_mem_Icc (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (s : unitInterval) (x : C3) {i : Fin 3} (hi : i ∈ I) :
    shrinkFactor I hI χ s x i ∈ Set.Icc 0 1 := by
  unfold shrinkFactor
  have hs := s.2
  have hχx := hχ x
  have hm := minModulus_nonneg I hI x
  have hmi := minModulus_le I hI x hi
  unfold minModulus at hm hmi
  by_cases h0 : ‖x i‖ = 0
  · rw [h0, div_zero, sub_zero]
    exact ⟨zero_le_one, le_rfl⟩
  · have hpos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 : (s:ℝ) * χ x * I.inf' hI (fun j => ‖x j‖) / ‖x i‖ ≤ 1 := by
      rw [div_le_one hpos]
      calc (s:ℝ) * χ x * I.inf' hI (fun j => ‖x j‖)
          ≤ 1 * 1 * ‖x i‖ :=
            mul_le_mul (mul_le_mul hs.2 hχx.2 hχx.1 zero_le_one) hmi hm (by norm_num)
        _ = ‖x i‖ := by ring
    have h2 : 0 ≤ (s:ℝ) * χ x * I.inf' hI (fun j => ‖x j‖) / ‖x i‖ :=
      div_nonneg (mul_nonneg (mul_nonneg hs.1 hχx.1) hm) (norm_nonneg _)
    exact ⟨by linarith, by linarith⟩

/-- The shrink does not increase the modulus of any coordinate. -/
theorem norm_coordinateShrink_le (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (s : unitInterval) (x : C3) (i : Fin 3) :
    ‖coordinateShrink I hI χ s x i‖ ≤ ‖x i‖ := by
  by_cases hi : i ∈ I
  · rw [coordinateShrink_apply_of_mem I hI χ s x hi, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (shrinkFactor_mem_Icc I hI χ hχ s x hi).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (shrinkFactor_mem_Icc I hI χ hχ s x hi).2
  · rw [coordinateShrink_apply_of_not_mem I hI χ s x hi]

theorem coordinateShrink_continuous (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) : Continuous (fun p : unitInterval × C3 => coordinateShrink I hI χ p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ I
  · simp only [coordinateShrink, hi, if_true]
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have hxi : ContinuousAt (fun q : unitInterval × C3 => q.2 i) p :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    by_cases h0 : p.2 i = 0
    · have hT : Tendsto (fun q : unitInterval × C3 =>
          (1 - (q.1:ℝ) * χ q.2 * I.inf' hI (fun j => ‖q.2 j‖) / ‖q.2 i‖) • q.2 i) (𝓝 p) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine squeeze_zero (g := fun q : unitInterval × C3 => ‖q.2 i‖) (fun _ => norm_nonneg _)
          (fun q => ?_) ?_
        · have := norm_coordinateShrink_le I hI χ hχ q.1 q.2 i
          rwa [coordinateShrink_apply_of_mem I hI χ q.1 q.2 hi] at this
        · have h := hxi.norm
          rw [ContinuousAt] at h
          simp only [h0, norm_zero] at h
          exact h
      have hval : (1 - (p.1:ℝ) * χ p.2 * I.inf' hI (fun j => ‖p.2 j‖) / ‖p.2 i‖) • p.2 i = 0 := by
        rw [h0, smul_zero]
      unfold ContinuousAt
      beta_reduce
      rw [hval]
      exact hT
    · have hn : ‖p.2 i‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      refine ContinuousAt.smul (f := fun q : unitInterval × C3 =>
        1 - (q.1:ℝ) * χ q.2 * I.inf' hI (fun j => ‖q.2 j‖) / ‖q.2 i‖) ?_ hxi
      refine continuousAt_const.sub (ContinuousAt.div ?_ hxi.norm hn)
      refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
      · exact (continuous_subtype_val.comp continuous_fst).continuousAt
      · exact (χ.continuous.comp continuous_snd).continuousAt
      · exact ((continuous_minModulus I hI).comp continuous_snd).continuousAt
  · simp only [coordinateShrink, hi, if_false]
    exact (continuous_apply i).comp continuous_snd

/-- At time zero the shrink is the identity. -/
theorem coordinateShrink_zero (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ)) (x : C3) :
    coordinateShrink I hI χ 0 x = x := by
  funext i
  by_cases hi : i ∈ I
  · rw [coordinateShrink_apply_of_mem I hI χ 0 x hi]
    simp [shrinkFactor]
  · exact coordinateShrink_apply_of_not_mem I hI χ 0 x hi

/-- Where the cutoff vanishes the shrink is the identity. -/
theorem coordinateShrink_of_cutoff_zero (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (s : unitInterval) {x : C3} (hx : χ x = 0) : coordinateShrink I hI χ s x = x := by
  funext i
  by_cases hi : i ∈ I
  · rw [coordinateShrink_apply_of_mem I hI χ s x hi]
    simp [shrinkFactor, hx]
  · exact coordinateShrink_apply_of_not_mem I hI χ s x hi

/-- Where a coordinate in `I` vanishes the shrink is the identity. -/
theorem coordinateShrink_of_exists_zero (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (s : unitInterval) {x : C3} (hx : ∃ k ∈ I, x k = 0) : coordinateShrink I hI χ s x = x := by
  obtain ⟨k, hk, hxk⟩ := hx
  have hm : I.inf' hI (fun j => ‖x j‖) = 0 :=
    le_antisymm ((Finset.inf'_le (fun j => ‖x j‖) hk).trans (by rw [hxk, norm_zero]))
      (minModulus_nonneg I hI x)
  funext i
  by_cases hi : i ∈ I
  · rw [coordinateShrink_apply_of_mem I hI χ s x hi]
    simp [shrinkFactor, hm]
  · exact coordinateShrink_apply_of_not_mem I hI χ s x hi

/-- Where the cutoff is one, the shrink at time one kills the coordinate of minimum modulus. -/
theorem prod_coordinateShrink_one (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    {x : C3} (hx : χ x = 1) : ∏ i, coordinateShrink I hI χ 1 x i = 0 := by
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' hI (fun j => ‖x j‖)
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  rw [coordinateShrink_apply_of_mem I hI χ 1 x hk]
  by_cases hxk : x k = 0
  · rw [hxk, smul_zero]
  · have hn : ‖x k‖ ≠ 0 := norm_ne_zero_iff.mpr hxk
    have : shrinkFactor I hI χ 1 x k = 0 := by
      simp [shrinkFactor, hx, hmin, div_self hn]
    rw [this, zero_smul]

/-- The shrink does not increase the modulus of the product of the coordinates. -/
theorem norm_prod_coordinateShrink_le (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (s : unitInterval) (x : C3) :
    ‖∏ i, coordinateShrink I hI χ s x i‖ ≤ ‖∏ i, x i‖ := by
  rw [norm_prod, norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
    fun i _ => norm_coordinateShrink_le I hI χ hχ s x i

/-- The shrink maps a polydisc centred at a point whose `I`-coordinates vanish into itself. -/
theorem coordinateShrink_mem_ball (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) (s : unitInterval) {c : C3} (hc : ∀ i ∈ I, c i = 0) {r : ℝ}
    (hr : 0 < r) {x : C3} (hx : x ∈ Metric.ball c r) :
    coordinateShrink I hI χ s x ∈ Metric.ball c r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx ⊢
  intro i
  by_cases hi : i ∈ I
  · have := hx i
    rw [hc i hi, dist_zero_right] at this ⊢
    exact lt_of_le_of_lt (norm_coordinateShrink_le I hI χ hχ s x i) this
  · rw [coordinateShrink_apply_of_not_mem I hI χ s x hi]
    exact hx i

/-- The radial cutoff of a polydisc: one on the half polydisc, zero outside three quarters. -/
def radialCutoff (c : C3) (r : ℝ) : C(C3,ℝ) :=
  ⟨fun x => max 0 (min 1 (3 - 4 * dist x c / r)), by fun_prop⟩

theorem radialCutoff_mem_Icc (c : C3) (r : ℝ) (x : C3) : radialCutoff c r x ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem radialCutoff_eq_one (c : C3) {r : ℝ} (hr : 0 < r) {x : C3} (hx : dist x c ≤ r / 2) :
    radialCutoff c r x = 1 := by
  show max 0 (min 1 (3 - 4 * dist x c / r)) = 1
  have h4 : 4 * dist x c / r ≤ 2 := by
    rw [div_le_iff₀ hr]
    linarith
  have : 1 ≤ 3 - 4 * dist x c / r := by linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem radialCutoff_eq_zero (c : C3) {r : ℝ} (hr : 0 < r) {x : C3} (hx : 3 * r / 4 < dist x c) :
    radialCutoff c r x = 0 := by
  show max 0 (min 1 (3 - 4 * dist x c / r)) = 0
  have h4 : 3 ≤ 4 * dist x c / r := by
    rw [le_div_iff₀ hr]
    linarith
  have : 3 - 4 * dist x c / r ≤ 0 := by linarith
  rw [max_eq_left (le_trans (min_le_right _ _) this)]

attribute [local irreducible] coordinateShrink in
/-- The coordinate shrink composed with continuous parameter and coordinate maps. -/
theorem coordinateShrink_continuousOn (I : Finset (Fin 3)) (hI : I.Nonempty) (χ : C(C3,ℝ))
    (hχ : ∀ x, χ x ∈ Set.Icc 0 1) {Y : Type} [TopologicalSpace Y] {a : Y → unitInterval}
    {b : Y → C3} {s : Set Y} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun y => coordinateShrink I hI χ (a y) (b y)) s := by
  have h := (coordinateShrink_continuous I hI χ hχ).comp_continuousOn (ha.prodMk hb)
  exact h

attribute [local irreducible] coordinateShrink in
theorem coordinateProduct_localCollapse {X : Type} [TopologicalSpace X] [MetrizableSpace X]
  (f : C(X,ℂ)) (p : X) (hp : f p=0) (e : OpenPartialHomeomorph X C3) (he : p∈e.source)
  (hf : ∀ x∈e.source, f x = ∏ i, e x i) :
  ∃ A : LocalCollapse.Collapse ⟨fun x => ‖f x‖,f.continuous.norm⟩, p ∈ A.collapseSet := by
  classical
  -- the vanishing coordinates
  obtain ⟨c, hc⟩ : ∃ c : C3, e p = c := ⟨_, rfl⟩
  have hc0 : ∏ i, c i = 0 := by rw [← hc, ← hf p he, hp]
  obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.mp hc0
  obtain ⟨I, hI, hmemI⟩ : ∃ I : Finset (Fin 3), I.Nonempty ∧ ∀ i, i ∈ I ↔ c i = 0 :=
    ⟨Finset.univ.filter fun i => c i = 0, ⟨i₀, by simp [hi₀]⟩, fun i => by simp⟩
  have hcI : ∀ i ∈ I, c i = 0 := fun i hi => (hmemI i).mp hi
  -- the polydisc: inside the chart target, with the other coordinates away from zero
  obtain ⟨r, hr, hball, hrle⟩ : ∃ r : ℝ, 0 < r ∧ Metric.ball c r ⊆ e.target ∧
      ∀ j, j ∉ I → r ≤ ‖c j‖ := by
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp e.open_target c (hc ▸ e.map_source he)
    obtain ⟨r₁, hr₁pos, hr₁le⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ j, j ∉ I → r₁ ≤ ‖c j‖ := by
      refine ⟨Finset.univ.inf' Finset.univ_nonempty fun j => if j ∈ I then r₀ else ‖c j‖, ?_, ?_⟩
      · rw [Finset.lt_inf'_iff]
        intro j _
        by_cases hj : j ∈ I
        · simp [hj, hr₀]
        · simp only [hj, if_false]
          exact norm_pos_iff.mpr fun h => hj ((hmemI j).mpr h)
      · intro j hj
        have := Finset.inf'_le (fun j => if j ∈ I then r₀ else ‖c j‖) (Finset.mem_univ j)
        rw [if_neg hj] at this
        exact this
    exact ⟨min r₀ r₁, lt_min hr₀ hr₁pos,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀,
      fun j hj => (min_le_right _ _).trans (hr₁le j hj)⟩
  have hnonzero : ∀ x ∈ Metric.ball c r, ∀ j, j ∉ I → x j ≠ 0 := by
    intro x hx j hj h
    have h1 : dist (x j) (c j) < r := (dist_le_pi_dist x c j).trans_lt hx
    rw [h, dist_zero_left] at h1
    exact absurd (hrle j hj) (not_le.mpr h1)
  -- the cutoff
  obtain ⟨χ, hχ, hχ1, hχ0⟩ : ∃ χ : C(C3,ℝ), (∀ x, χ x ∈ Set.Icc 0 1) ∧
      (∀ x, dist x c ≤ r / 2 → χ x = 1) ∧ (∀ x, 3 * r / 4 < dist x c → χ x = 0) :=
    ⟨radialCutoff c r, radialCutoff_mem_Icc c r, fun _ hx => radialCutoff_eq_one c hr hx,
      fun _ hx => radialCutoff_eq_zero c hr hx⟩
  have hmem : ∀ s, ∀ x ∈ Metric.ball c r, coordinateShrink I hI χ s x ∈ Metric.ball c r :=
    fun s x hx => coordinateShrink_mem_ball I hI χ hχ s hcI hr hx
  -- the open set of the chart over the polydisc and the global homotopy
  obtain ⟨U, hUdef⟩ : ∃ U : Set X, U = e.source ∩ e ⁻¹' Metric.ball c r := ⟨_, rfl⟩
  have hUopen : IsOpen U := by
    rw [hUdef]
    exact e.isOpen_inter_preimage Metric.isOpen_ball
  have hU_source : ∀ x ∈ U, x ∈ e.source := fun x hx => by
    rw [hUdef] at hx
    exact hx.1
  have hU_ball : ∀ x ∈ U, e x ∈ Metric.ball c r := fun x hx => by
    rw [hUdef] at hx
    exact hx.2
  obtain ⟨H, hH_of_mem, hH_of_not_mem⟩ : ∃ H : unitInterval × X → X,
      (∀ (s : unitInterval) (x : X), x ∈ U → H (s, x) = e.symm (coordinateShrink I hI χ s (e x))) ∧
      (∀ (s : unitInterval) (x : X), x ∉ U → H (s, x) = x) :=
    ⟨fun q => if q.2 ∈ U then e.symm (coordinateShrink I hI χ q.1 (e q.2)) else q.2,
      fun s x hx => by simp [hx], fun s x hx => by simp [hx]⟩
  -- the compact support of the cutoff in `X`
  obtain ⟨K, hKdef⟩ : ∃ K : Set X, K = e.symm '' Metric.closedBall c (3 * r / 4) := ⟨_, rfl⟩
  have hKsub : K ⊆ U := by
    rw [hKdef, hUdef]
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ Metric.ball c r := by
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      linarith
    exact ⟨e.map_target (hball hw'), by
      show e (e.symm w) ∈ Metric.ball c r
      rw [e.right_inv (hball hw')]
      exact hw'⟩
  have hKclosed : IsClosed K := by
    rw [hKdef]
    exact ((isCompact_closedBall c _).image_of_continuousOn
      (e.continuousOn_symm.mono (Metric.closedBall_subset_ball (by linarith) |>.trans hball))).isClosed
  -- off `K` the homotopy is the identity
  have hH_of_not_mem_K : ∀ (s : unitInterval) (x : X), x ∉ K → H (s, x) = x := by
    intro s x hx
    by_cases hxU : x ∈ U
    · rw [hH_of_mem s x hxU]
      have hdist : 3 * r / 4 < dist (e x) c := by
        by_contra hle
        refine hx ?_
        rw [hKdef]
        exact ⟨e x, Metric.mem_closedBall.mpr (not_lt.mp hle), e.left_inv (hU_source x hxU)⟩
      rw [coordinateShrink_of_cutoff_zero I hI χ s (hχ0 _ hdist), e.left_inv (hU_source x hxU)]
    · exact hH_of_not_mem s x hxU
  have hS1 : ∀ q : unitInterval × X, q.2 ∈ U → (univ ×ˢ U : Set (unitInterval × X)) ∈ 𝓝 q :=
    fun q hq => (isOpen_univ.prod hUopen).mem_nhds ⟨mem_univ _, hq⟩
  have hS2 : ∀ q : unitInterval × X, q.2 ∉ U → (univ ×ˢ Kᶜ : Set (unitInterval × X)) ∈ 𝓝 q :=
    fun q hq => (isOpen_univ.prod hKclosed.isOpen_compl).mem_nhds
      ⟨mem_univ _, fun hK => hq (hKsub hK)⟩
  have h1 : ContinuousOn (fun q : unitInterval × X => coordinateShrink I hI χ q.1 (e q.2))
      (univ ×ˢ U) :=
    coordinateShrink_continuousOn I hI χ hχ continuousOn_fst
      (e.continuousOn.comp continuousOn_snd fun q hq => hU_source _ hq.2)
  have h3 : MapsTo (fun q : unitInterval × X => coordinateShrink I hI χ q.1 (e q.2))
      (univ ×ˢ U) e.target :=
    fun q hq => hball (hmem q.1 (e q.2) (hU_ball _ hq.2))
  have hC1 : ContinuousOn H (univ ×ˢ U) :=
    (e.continuousOn_symm.comp h1 h3).congr fun q hq => hH_of_mem q.1 q.2 hq.2
  have hC2 : ContinuousOn H (univ ×ˢ Kᶜ) :=
    continuousOn_snd.congr fun q hq => hH_of_not_mem_K q.1 q.2 hq.2
  have hHcont : Continuous H := by
    refine continuous_of_cover_nhds (s := ![univ ×ˢ U, univ ×ˢ Kᶜ]) (fun q => ?_) (fun i => ?_)
    · by_cases hq : q.2 ∈ U
      · exact ⟨0, hS1 q hq⟩
      · exact ⟨1, hS2 q hq⟩
    · fin_cases i
      · exact hC1
      · exact hC2
  -- the value of `f` after the shrink
  have hfH : ∀ (s : unitInterval) (x : X), x ∈ U →
      f (H (s, x)) = ∏ i, coordinateShrink I hI χ s (e x) i := by
    intro s x hx
    rw [hH_of_mem s x hx, hf _ (e.map_target (hball (hmem s (e x) (hU_ball x hx)))),
      e.right_inv (hball (hmem s (e x) (hU_ball x hx)))]
  refine ⟨{ homotopy := ⟨H, hHcont⟩
            map_zero := fun x => ?_
            fixes_zero := fun s x hx => ?_
            nonincreasing := fun s x => ?_
            collapseSet := e.source ∩ e ⁻¹' Metric.ball c (r / 2)
            isOpen_collapseSet := e.isOpen_inter_preimage Metric.isOpen_ball
            map_one_zero := fun x hx => ?_ }, ?_⟩
  · by_cases hxU : x ∈ U
    · show H (0, x) = x
      rw [hH_of_mem 0 x hxU, coordinateShrink_zero, e.left_inv (hU_source x hxU)]
    · exact hH_of_not_mem 0 x hxU
  · show H (s, x) = x
    by_cases hxU : x ∈ U
    · rw [hH_of_mem s x hxU]
      have hfx : ∏ i, e x i = 0 := by
        rw [← hf x (hU_source x hxU)]
        exact norm_eq_zero.mp hx
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp hfx
      have hkI : k ∈ I := by
        by_contra hkI
        exact hnonzero (e x) (hU_ball x hxU) k hkI hk
      rw [coordinateShrink_of_exists_zero I hI χ s ⟨k, hkI, hk⟩, e.left_inv (hU_source x hxU)]
    · exact hH_of_not_mem s x hxU
  · show ‖f (H (s, x))‖ ≤ ‖f x‖
    by_cases hxU : x ∈ U
    · rw [hfH s x hxU, hf x (hU_source x hxU)]
      exact norm_prod_coordinateShrink_le I hI χ hχ s (e x)
    · rw [hH_of_not_mem s x hxU]
  · show ‖f (H (1, x))‖ = 0
    have hxU : x ∈ U := by
      rw [hUdef]
      exact ⟨hx.1, Metric.ball_subset_ball (by linarith) hx.2⟩
    rw [hfH 1 x hxU, prod_coordinateShrink_one I hI χ, norm_zero]
    exact hχ1 _ (le_of_lt hx.2)
  · exact ⟨he, by
      show e p ∈ Metric.ball c (r / 2)
      rw [hc]
      exact Metric.mem_ball_self (by linarith)⟩

end Geometry.Toric.A2
