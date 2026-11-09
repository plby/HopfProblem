/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Filling

/-!
# One logarithmic estimate for actions on a periodic toric tube

Let `P` be a periodic fan of rank `g` and let `ℤ^g` act on the filled height tube `|q| < R`,
`R ≤ 1`, by height-preserving biholomorphisms whose effect on the logarithmic position
`p(u, q) = log |u| / log |q|` of the dense torus is `p ↦ p + L(q) m` (`LogarithmicToric.Action`).
If `‖L(q)‖ ≤ M` and `‖L(q) v‖ ≥ s ‖v‖` for `0 < |q| < R`, the action is free and properly
discontinuous, its quotient is a Hausdorff second-countable complex manifold, and the height
descends to a proper holomorphic map to the disc (`logarithmic_proper_and_compact`). The same
holds jointly over a compact parameter space (`logarithmic_joint_proper`), and over an open real
interval the joint quotient is a smooth manifold with product charts in which the height is the
product of the coordinates (`logarithmic_joint_smooth`).

Chart bounds give the estimate: in a maximal chart with coordinates bounded by `S` and height at
most `η < 1`, the barycentric coefficients `α_j = log |x_j| / log |q|` sum to one and are bounded,
so the position is bounded; a return between two such chart pieces forces
`s ‖m‖ ≤ C_σ + C_τ`. For properness, a translation by integer parts moves every point of nonzero
height into one of finitely many maximal charts with coordinates of modulus at most one.

The corrected actions `aC` are instances with `L(q) = B - 2π Im (a C(q)) / log |q|`, with uniform
bounds on compact parameter intervals for small radius (`correctedLogarithmic_uniform_bounds`);
the pure action (`C = 0`) has `L = B` on the whole tube `|q| < 1` (`pure_wholeTube`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Matrix

universe u v w

namespace RealizationFunctor

namespace LogarithmicToric

open ComplexGeometry ComplexGeometry.CuspFilling

/-- The logarithmic position `log |u| / log |q|` of a dense-torus point. -/
def position {g : ℕ} {R : ℝ} (t : ToricOpen g R) : Fin g → ℝ :=
  fun i => Real.log ‖t.val.1 i‖ / Real.log ‖t.val.2‖

/-- An action of `ℤ^g` on the height tube by height-preserving biholomorphisms which moves the
logarithmic position of the dense torus by `L(q) m`. -/
structure Action {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (R : ℝ) where
  action : MulAction (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R)
  holomorphic : letI := action
    ∀ m : Multiplicative (Fin g → ℤ),
      Hol (toricTubeAtlas P.fan P.heightOne R).charts (toricTubeAtlas P.fan P.heightOne R).charts
        (fun x : ToricTube P.fan P.heightOne R => m • x)
  height : letI := action
    ∀ (m : Multiplicative (Fin g → ℤ)) (x : ToricTube P.fan P.heightOne R),
      toricHeight P.fan P.heightOne (m • x).val = toricHeight P.fan P.heightOne x.val
  displacement : ℂ → ((Fin g → ℝ) →L[ℝ] (Fin g → ℝ))
  logarithmic : letI := action
    ∀ (m : Fin g → ℤ) (t : ToricOpen g R), ∃ t' : ToricOpen g R,
      Multiplicative.ofAdd m • denseTorusPoint P R t = denseTorusPoint P R t' ∧
      position t' = position t + displacement t.val.2 (fun i => (m i : ℝ))

section Position

variable {g : ℕ} {ι : Type u}

/-- The position `log |u| / log |q|` of a pair `(u, q)`. -/
private def pairPosition (v : (Fin g → ℂ) × ℂ) : Fin g → ℝ :=
  fun l => Real.log ‖v.1 l‖ / Real.log ‖v.2‖

/-- The real ray vector of a cone at height one. -/
private def rayVec (P : PeriodicFan g ι) (i : ι) (k : Fin (g+1)) : Fin g → ℝ :=
  fun l => ((P.fan.cone i).basis k l.castSucc : ℝ)

private theorem log_norm_prod_zpow {κ : Type*} (s : Finset κ) (z : κ → ℂ) (hz : ∀ k, z k ≠ 0)
    (e : κ → ℤ) : Real.log ‖∏ k ∈ s, z k ^ e k‖ = ∑ k ∈ s, (e k : ℝ) * Real.log ‖z k‖ := by
  rw [norm_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_zpow, Real.log_zpow]
  · intro k _
    exact norm_ne_zero_iff.mpr (zpow_ne_zero _ (hz k))

private theorem position_torusOf (P : PeriodicFan g ι) (i : ι) {z : Fin (g+1) → ℂ}
    (hz : ∀ k, z k ≠ 0) :
    pairPosition (maximalTorusCoordinates P i z) =
      ∑ k, (Real.log ‖z k‖ / Real.log ‖∏ k, z k‖) • rayVec P i k := by
  funext l
  simp only [pairPosition, maximalTorusCoordinates, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    rayVec]
  rw [log_norm_prod_zpow _ _ hz, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Positions of chart points with bounded coordinates and height below `ρ < 1` are bounded. -/
private theorem position_bound (P : PeriodicFan g ι) (i : ι) {z : Fin (g+1) → ℂ}
    (hz : ∀ k, z k ≠ 0) {S ρ : ℝ} (hS1 : 1 ≤ S) (hS : ∀ k, ‖z k‖ ≤ S) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hq : ‖∏ k, z k‖ < ρ) :
    ‖pairPosition (maximalTorusCoordinates P i z)‖ ≤
      (1 + (g+1) * (Real.log S / -Real.log ρ)) * ∑ k, ‖rayVec P i k‖ := by
  set ℓ := Real.log ‖∏ k, z k‖
  have hq0 : 0 < ‖∏ k, z k‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => hz k)
  have hℓρ : ℓ < Real.log ρ := Real.log_lt_log hq0 hq
  have hρneg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hℓ : ℓ < 0 := hℓρ.trans hρneg
  set β := Real.log S / -Real.log ρ
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hβ : 0 ≤ β := div_nonneg hlogS (by linarith)
  set α : Fin (g+1) → ℝ := fun k => Real.log ‖z k‖ / ℓ
  have hsum : ∑ k, α k = 1 := by
    simp only [α, ← Finset.sum_div]
    have : ∑ k, Real.log ‖z k‖ = ℓ := by
      simp only [ℓ]
      rw [norm_prod, Real.log_prod]
      intro k _; exact norm_ne_zero_iff.mpr (hz k)
    rw [this, div_self hℓ.ne]
  have hlow (k : Fin (g+1)) : -β ≤ α k := by
    have h1 : Real.log ‖z k‖ ≤ Real.log S := Real.log_le_log (norm_pos_iff.mpr (hz k)) (hS k)
    have h2 : -β ≤ Real.log S / ℓ := by
      rw [show Real.log S / ℓ = -(Real.log S / -ℓ) by ring, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hlogS (by linarith) (by linarith)
    exact h2.trans (div_le_div_of_nonpos_of_le hℓ.le h1)
  have habs (k : Fin (g+1)) : |α k| ≤ 1 + (g+1) * β := by
    rw [abs_le]
    constructor
    · have := hlow k
      have : 0 ≤ g * β := mul_nonneg (Nat.cast_nonneg _) hβ
      nlinarith
    · have hrest : ∑ l ∈ Finset.univ.erase k, α l ≥ -(g * β) := by
        have hcard : (Finset.univ.erase k).card = g := by simp
        calc ∑ l ∈ Finset.univ.erase k, α l ≥ ∑ l ∈ Finset.univ.erase k, -β :=
              Finset.sum_le_sum fun l _ => hlow l
          _ = -(g * β) := by rw [Finset.sum_const, hcard]; simp
      have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)
      nlinarith
  rw [position_torusOf P i hz]
  calc ‖∑ k, α k • rayVec P i k‖ ≤ ∑ k, ‖α k • rayVec P i k‖ := norm_sum_le _ _
    _ = ∑ k, |α k| * ‖rayVec P i k‖ := by simp [norm_smul]
    _ ≤ ∑ k, (1 + (g+1) * β) * ‖rayVec P i k‖ :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (habs k) (norm_nonneg _)
    _ = (1 + (g+1) * β) * ∑ k, ‖rayVec P i k‖ := by rw [Finset.mul_sum]

end Position

section Returns

variable {g : ℕ} {ι : Type u}

private theorem dense_torus (g : ℕ) : Dense {z : Fin (g+1) → ℂ | ∀ k, z k ≠ 0} := by
  have : {z : Fin (g+1) → ℂ | ∀ k, z k ≠ 0} = Set.pi Set.univ (fun _ => ({0}ᶜ : Set ℂ)) := by
    ext z; simp
  rw [this]
  exact dense_pi Set.univ fun _ _ => dense_compl_singleton 0

/-- A maximal chart neighbourhood with coordinates bounded by `S`. -/
private def chartBall (P : PeriodicFan g ι) (i : ι) (S : ℝ) : Set (ToricFanSpace P.fan) :=
  toricChartMap P.fan i '' {p | ∀ k, ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S}

private theorem isOpen_chartBall (P : PeriodicFan g ι) (i : ι) (S : ℝ) :
    IsOpen (chartBall P i S) := by
  apply toricChartMap_isOpenMap
  have : {p : (P.fan.cone i).characterPoint |
      ∀ k, ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S} =
      ⋂ k, {p | ‖((P.fan.cone i).coordinateHomeomorph p).val k‖ < S} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun k => isOpen_lt
    (((continuous_apply k).comp continuous_subtype_val).comp
      (P.fan.cone i).coordinateHomeomorph.continuous).norm continuous_const

private theorem mem_chartBall (P : PeriodicFan g ι) (x : ToricFanSpace P.fan) :
    ∃ i, IsMaximalCone P i ∧ ∃ n : ℕ, x ∈ chartBall P i (n+1) := by
  obtain ⟨i, hi, z, rfl⟩ := exists_maximalChartPoint P x
  refine ⟨i, hi, ⌈‖z‖⌉₊, maximalChartPoint P hi z, fun k => ?_, rfl⟩
  rw [coordinates_maximalChartPoint]
  calc ‖z k‖ ≤ ‖z‖ := norm_le_pi_norm z k
    _ ≤ ⌈‖z‖⌉₊ := Nat.le_ceil _
    _ < ⌈‖z‖⌉₊ + 1 := by linarith

/-- The position bound for a maximal chart ball. -/
private def ballBound (P : PeriodicFan g ι) (i : ι) (S ρ : ℝ) : ℝ :=
  (1 + (g+1) * (Real.log S / -Real.log ρ)) * ∑ k, ‖rayVec P i k‖

private theorem position_eq_pair {R : ℝ} (t : ToricOpen g R) :
    position t = pairPosition t.val := rfl

private theorem tube_continuous_smul (P : PeriodicFan g ι) {R : ℝ} (A : Action P R)
    (m : Multiplicative (Fin g → ℤ)) :
    Continuous (fun x : ToricTube P.fan P.heightOne R => @HSMul.hSMul _ _ _
      (@instHSMul _ _ A.action.toSMul) m x) := by
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  exact (A.holomorphic m).continuous

/-- A return between two maximal chart balls at height below `η < 1` bounds the translation:
`s ‖m‖ ≤ C_σ + C_τ`. -/
private theorem return_bound (P : PeriodicFan g ι) {R : ℝ} (A : Action P R) {s η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖)
    {i j : ι} (hi : IsMaximalCone P i) (hj : IsMaximalCone P j)
    {S S' : ℝ} (hS : 1 ≤ S) (hS' : 1 ≤ S') {m : Fin g → ℤ} (x : ToricTube P.fan P.heightOne R)
    (hx : x.val ∈ chartBall P i S) (hxη : ‖toricHeight P.fan P.heightOne x.val‖ < η)
    (hy : (letI := A.action; (Multiplicative.ofAdd m • x)).val ∈ chartBall P j S') :
    s * ‖(fun l => (m l : ℝ))‖ ≤ ballBound P i S η + ballBound P j S' η := by
  letI := A.action
  set T : ToricTube P.fan P.heightOne R → ToricTube P.fan P.heightOne R :=
    fun x => Multiplicative.ofAdd m • x
  have hTc : Continuous T := tube_continuous_smul P A _
  let φ : (Fin (g+1) → ℂ) → ToricFanSpace P.fan := fun z => toricChartMap P.fan i (maximalChartPoint P hi z)
  have hφ : Continuous φ := (toricChartMap_continuous P.fan i).comp
    ((P.fan.cone i).coordinateHomeomorph.symm.continuous.comp
      (continuous_id.subtype_mk fun z => mem_smoothChartOpen_of_maximal P hi z))
  let V : Set (ToricFanSpace P.fan) :=
    Subtype.val '' (T ⁻¹' (Subtype.val ⁻¹' chartBall P j S') ∩
      {y : ToricTube P.fan P.heightOne R | ‖toricHeight P.fan P.heightOne y.val‖ < η})
  have hV : IsOpen V := by
    let _ := (toricFanAtlas P.fan).charts
    have ho : IsOpen {y : ToricFanSpace P.fan | ‖toricHeight P.fan P.heightOne y‖ < R} :=
      isOpen_lt (toricHeight_holomorphic P.fan P.heightOne).continuous.norm continuous_const
    refine ho.isOpenMap_subtype_val _ (IsOpen.inter ?_ ?_)
    · exact ((isOpen_chartBall P j S').preimage continuous_subtype_val).preimage hTc
    · exact isOpen_lt ((toricHeight_holomorphic P.fan P.heightOne).continuous.comp
        continuous_subtype_val).norm continuous_const
  let O : Set (Fin (g+1) → ℂ) := {z | ∀ k, ‖z k‖ < S} ∩ φ ⁻¹' V
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ (hV.preimage hφ)
    have : {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ < S} = ⋂ k, {z | ‖z k‖ < S} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_apply k).norm continuous_const
  have hOne : O.Nonempty := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨((P.fan.cone i).coordinateHomeomorph p).val, hp, ?_⟩
    change φ _ ∈ V
    simp only [φ, maximalChartPoint_coordinates P hi]
    exact ⟨x, ⟨hy, hxη⟩, hpx.symm⟩
  obtain ⟨z, hzO, hz⟩ := (dense_torus g).inter_open_nonempty O hO hOne
  obtain ⟨hzS, ⟨x', ⟨hx'T, hx'η⟩, hx'⟩⟩ := hzO
  have hz' : ∀ k, z k ≠ 0 := hz
  have hq0 : ∏ k, z k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hz' k
  have hheight : toricHeight P.fan P.heightOne x'.val = ∏ k, z k := by
    rw [hx']; exact toricHeight_maximalChartPoint P hi z
  have hqR : ‖∏ k, z k‖ < R := by rw [← hheight]; exact x'.property
  have hqη : ‖∏ k, z k‖ < η := by rw [← hheight]; exact hx'η
  let pt : ToricOpen g R := ⟨maximalTorusCoordinates P i z, fun l => by
    simp only [maximalTorusCoordinates]; exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz' k),
    norm_pos_iff.mpr hq0, hqR⟩
  have hx'd : x' = denseTorusPoint P R pt := by
    apply Subtype.ext
    rw [hx']
    exact denseTorusPoint_of_characters P R pt i _ (maximalChartPoint_characters P hi hz')
  obtain ⟨t', ht'd, ht'pos⟩ := A.logarithmic m pt
  have hTx' : T x' = denseTorusPoint P R t' := by rw [hx'd]; exact ht'd
  obtain ⟨p', hp'S, hp'⟩ := hx'T
  have hp'd : toricChartMap P.fan j p' = (denseTorusPoint P R t').val := by
    rw [hp', ← hTx']
  have hchar := denseTorusPoint_characters P R t' j p' hp'd
  set z' := ((P.fan.cone j).coordinateHomeomorph p').val
  have ht'q : t'.val.2 ≠ 0 := norm_pos_iff.mp t'.property.2.1
  have hz'0 : ∀ k, z' k ≠ 0 := by
    intro k
    change p' (Multiplicative.ofAdd ((P.fan.cone j).characterCoordinate k)) ≠ 0
    rw [hchar]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (t'.property.1 l))
      (zpow_ne_zero _ ht'q)
  have hp'eq : maximalChartPoint P hj z' = p' := maximalChartPoint_coordinates P hj p'
  have huniq := torusCharacters_unique P hj p' ht'q hchar
    (fun m' => by rw [← hp'eq]; exact maximalChartPoint_characters P hj hz'0 m')
  have htor : maximalTorusCoordinates P j z' = t'.val := by
    ext1
    · exact huniq.1.symm
    · exact huniq.2.symm
  -- the image has the same height
  have hqz' : ∏ k, z' k = ∏ k, z k := by
    have h1 : toricHeight P.fan P.heightOne (T x').val = ∏ k, z' k := by
      rw [hp'.symm, ← hp'eq, toricHeight_maximalChartPoint]
    have h2 : toricHeight P.fan P.heightOne (T x').val = toricHeight P.fan P.heightOne x'.val :=
      A.height _ x'
    rw [← h1, h2, hheight]
  have hb1 : ‖pairPosition (maximalTorusCoordinates P i z)‖ ≤ ballBound P i S η :=
    position_bound P i hz' hS (fun k => (hzS k).le) hη0 hη1 hqη
  have hb2 : ‖pairPosition (maximalTorusCoordinates P j z')‖ ≤ ballBound P j S' η := by
    refine position_bound P j hz'0 hS' (fun k => (hp'S k).le) hη0 hη1 ?_
    rw [hqz']; exact hqη
  have hL := hl pt.val.2 pt.property.2.1 pt.property.2.2 (fun l => (m l : ℝ))
  have hdisp : A.displacement pt.val.2 (fun l => (m l : ℝ)) =
      pairPosition (maximalTorusCoordinates P j z') - pairPosition (maximalTorusCoordinates P i z) := by
    rw [htor, ← position_eq_pair, ht'pos, position_eq_pair]
    simp [pt]
  rw [hdisp] at hL
  calc s * ‖(fun l => (m l : ℝ))‖
      ≤ ‖pairPosition (maximalTorusCoordinates P j z') - pairPosition (maximalTorusCoordinates P i z)‖ := hL
    _ ≤ ‖pairPosition (maximalTorusCoordinates P j z')‖ +
        ‖pairPosition (maximalTorusCoordinates P i z)‖ := norm_sub_le _ _
    _ ≤ ballBound P i S η + ballBound P j S' η := by linarith

private theorem finite_bounded (g : ℕ) (R : ℝ) :
    {m : Fin g → ℤ | ‖(fun l => (m l : ℝ))‖ ≤ R}.Finite := by
  apply (Set.Finite.pi (t := fun _ : Fin g => Set.Icc (-⌈R⌉) ⌈R⌉)
    (fun _ => Set.finite_Icc _ _)).subset
  intro m hm l _
  have h := (norm_le_pi_norm (fun l => (m l:ℝ)) l).trans hm
  rw [Real.norm_eq_abs, abs_le] at h
  have hc := Int.le_ceil R
  constructor
  · have : ((-⌈R⌉ : ℤ) : ℝ) ≤ (m l : ℝ) := by push_cast; linarith [h.1]
    exact_mod_cast this
  · have : (m l : ℝ) ≤ ((⌈R⌉ : ℤ) : ℝ) := by linarith [h.2]
    exact_mod_cast this

/-- A compact subset of the open disc of radius `ρ` lies in a smaller closed disc. -/
private theorem compact_in_ball {ρ : ℝ} (hρ : 0 < ρ) {K : Set (Metric.ball (0:ℂ) ρ)}
    (hK : IsCompact K) : ∃ η, 0 < η ∧ η < ρ ∧ ∀ v ∈ K, ‖(v : ℂ)‖ ≤ η := by
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball hK'.isClosed (x := (0:ℂ)) (r := ρ) (by
    rintro _ ⟨v, -, rfl⟩; exact v.property)
  refine ⟨max r (ρ/2), lt_max_of_lt_right (by linarith), max_lt hr (by linarith), fun v hv => ?_⟩
  have := hsub ⟨v, hv, rfl⟩
  rw [mem_ball_zero_iff] at this
  exact this.le.trans (le_max_left _ _)

/-- The height of the tube is continuous as a map into the disc. -/
private theorem continuous_height (P : PeriodicFan g ι) (R : ℝ) :
    Continuous (fun x : ToricTube P.fan P.heightOne R =>
      (⟨toricHeight P.fan P.heightOne x.val, mem_ball_zero_iff.mpr x.property⟩ :
        Metric.ball (0:ℂ) R)) :=
  continuous_tubeHeight P R

/-- Finitely many translations move a compact set of the tube to meet another one: the
translations are bounded uniformly for a family of actions with one lower bound. -/
private theorem finite_returns (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    {s : ℝ} (hs : 0 < s) {K L : Set (ToricTube P.fan P.heightOne R)}
    (hK : IsCompact K) (hL : IsCompact L) :
    ∃ N : ℝ, ∀ (A : Action P R),
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) →
      ∀ (m : Fin g → ℤ) (x : ToricTube P.fan P.heightOne R), x ∈ K →
        (letI := A.action; Multiplicative.ofAdd m • x) ∈ L → ‖(fun l => (m l : ℝ))‖ ≤ N := by
  have hc := continuous_height P R
  obtain ⟨η₀, hη₀, hη₀R, hKη⟩ := compact_in_ball hR ((hK.union hL).image hc)
  have hη0 : 0 < (η₀ + R) / 2 := by positivity
  have hη1 : (η₀ + R) / 2 < 1 := by linarith
  have hηlt : η₀ < (η₀ + R) / 2 := by linarith
  set η := (η₀ + R) / 2
  let W : {i // IsMaximalCone P i} × ℕ → Set (ToricFanSpace P.fan) :=
    fun t => chartBall P t.1.1 (t.2+1)
  have hWo : ∀ t, IsOpen (W t) := fun t => isOpen_chartBall P _ _
  have hcov : ∀ y, ∃ t, y ∈ W t := by
    intro y
    obtain ⟨i, hi, n, hn⟩ := mem_chartBall P y
    exact ⟨(⟨i, hi⟩, n), hn⟩
  obtain ⟨T₁, hT₁⟩ := (hK.image continuous_subtype_val).elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr (hcov y))
  obtain ⟨T₂, hT₂⟩ := (hL.image continuous_subtype_val).elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr (hcov y))
  refine ⟨(∑ t ∈ T₁, |ballBound P t.1.1 (t.2+1) η| + ∑ t ∈ T₂, |ballBound P t.1.1 (t.2+1) η|) / s,
    fun A hl m x hx hy => ?_⟩
  obtain ⟨t₁, ht₁, hxt⟩ := Set.mem_iUnion₂.mp (hT₁ ⟨x, hx, rfl⟩)
  letI := A.action
  obtain ⟨t₂, ht₂, hyt⟩ := Set.mem_iUnion₂.mp (hT₂ ⟨_, hy, rfl⟩)
  have hxη : ‖toricHeight P.fan P.heightOne x.val‖ < η :=
    lt_of_le_of_lt (hKη _ ⟨x, Or.inl hx, rfl⟩) hηlt
  have hb := return_bound P A hη0 hη1 hl t₁.1.2 t₂.1.2 (S := t₁.2+1) (S' := t₂.2+1)
    (by have := t₁.2.cast_nonneg (α := ℝ); linarith)
    (by have := t₂.2.cast_nonneg (α := ℝ); linarith) (m := m) x hxt hxη hyt
  rw [le_div_iff₀ hs, mul_comm]
  refine hb.trans (add_le_add ?_ ?_)
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |ballBound P t.1.1 (t.2+1) η|)
      (fun _ _ => abs_nonneg _) ht₁)
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |ballBound P t.1.1 (t.2+1) η|)
      (fun _ _ => abs_nonneg _) ht₂)

private theorem pow_injective_of_ne_one {γ : Multiplicative (Fin g → ℤ)} (hγ : γ ≠ 1) :
    Function.Injective (fun k : ℕ => γ ^ k) := by
  intro k k' h
  simp only at h
  by_contra hk
  apply hγ
  have h' : ((k : ℤ) - k') • Multiplicative.toAdd γ = 0 := by
    have := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow] at this
    rw [sub_smul, natCast_zsmul, natCast_zsmul, this, sub_self]
  apply Multiplicative.toAdd.injective
  funext l
  have := congrFun h' l
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  rcases this with h0 | h0
  · exact absurd (by omega : k = k') hk
  · simpa using h0

/-- An action with the logarithmic lower bound is properly discontinuous and free. -/
private theorem action_proper_free (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (A : Action P R) {s : ℝ} (hs : 0 < s)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    letI := A.action
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) ∧
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) := by
  letI := A.action
  have hpd : ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne R) := by
    refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨N, hN⟩ := finite_returns P hR hR1 hs hK hL
    refine ((finite_bounded g N).image Multiplicative.ofAdd).subset ?_
    rintro γ ⟨_, ⟨x, hx, rfl⟩, hLx⟩
    exact ⟨Multiplicative.toAdd γ, hN A hl _ x hx hLx, rfl⟩
  refine ⟨hpd, isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ x hγ => ?_⟩
  by_contra hne
  have hfin := hpd.finite_disjoint_inter_image (isCompact_singleton (x := x))
    (isCompact_singleton (x := x))
  apply Set.infinite_range_of_injective (pow_injective_of_ne_one hne)
  refine hfin.subset ?_
  rintro _ ⟨k, rfl⟩
  have hk : γ ^ k • x = x := by
    induction k with
    | zero => rw [pow_zero]; exact one_smul (Multiplicative (Fin g → ℤ)) x
    | succ k ih => rw [pow_succ, mul_smul, hγ, ih]
  exact ⟨x, ⟨x, rfl, hk⟩, rfl⟩

end Returns

section Translate

variable {g : ℕ} {ι : Type u}

/-- Points of nonzero height have translates in finitely many maximal charts with coordinates of
modulus at most one; the finite set of charts depends only on the upper bound `M`. -/
private theorem translate_into_charts (P : PeriodicFan g ι) {R : ℝ} (hR1 : R ≤ 1) (M : ℝ) :
    ∃ J₀ : Finset ι, ∀ (A : Action P R) (s : ℝ), 0 < s →
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ‖A.displacement q‖ ≤ M) →
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) →
      ∀ x : ToricTube P.fan P.heightOne R, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ∃ m : Fin g → ℤ, ∃ j ∈ J₀, ∃ hj : IsMaximalCone P j, ∃ w : Fin (g+1) → ℂ, (∀ k, ‖w k‖ ≤ 1) ∧
        (letI := A.action; Multiplicative.ofAdd m • x).val =
          toricChartMap P.fan j (maximalChartPoint P hj w) := by
  classical
  have hF := P.locallyFinite.finite_nonempty_inter_compact
    (isCompact_closedBall (0 : Fin g → ℝ) M)
  choose jmax hjmax hjface using P.pure
  refine ⟨hF.toFinset.image jmax, ?_⟩
  intro A s hs hu hl x hx
  letI := A.action
  obtain ⟨i, hi, z, hz⟩ := exists_maximalChartPoint P x.val
  have hheight : toricHeight P.fan P.heightOne x.val = ∏ k, z k := by
    rw [← hz]; exact toricHeight_maximalChartPoint P hi z
  have hq0 : ∏ k, z k ≠ 0 := by rw [← hheight]; exact hx
  have hz' : ∀ k, z k ≠ 0 := fun k => (Finset.prod_ne_zero_iff.mp hq0) k (Finset.mem_univ k)
  have hqR : ‖∏ k, z k‖ < R := by rw [← hheight]; exact x.property
  let pt : ToricOpen g R := ⟨maximalTorusCoordinates P i z, fun l => by
    simp only [maximalTorusCoordinates]; exact Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hz' k),
    norm_pos_iff.mpr hq0, hqR⟩
  have hxd : x = denseTorusPoint P R pt := by
    apply Subtype.ext
    rw [← hz]
    exact denseTorusPoint_of_characters P R pt i _ (maximalChartPoint_characters P hi hz')
  set q := pt.val.2
  have hq0' : 0 < ‖q‖ := pt.property.2.1
  have hqR' : ‖q‖ < R := pt.property.2.2
  set L := A.displacement q
  -- solve `L α = p`
  have hinj : Function.Injective L := by
    intro v w hvw
    have h := hl q hq0' hqR' (v - w)
    rw [map_sub, hvw, sub_self, norm_zero] at h
    have : ‖v - w‖ = 0 := le_antisymm
      (by nlinarith [norm_nonneg (v - w)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : (Fin g → ℝ) →ₗ[ℝ] (Fin g → ℝ)))).mp hinj
  obtain ⟨α, hα⟩ := hsurj (position pt)
  set m : Fin g → ℤ := fun l => -⌊α l⌋
  obtain ⟨t', ht'd, ht'pos⟩ := A.logarithmic m pt
  have hT : Multiplicative.ofAdd m • x = denseTorusPoint P R t' := by rw [hxd]; exact ht'd
  have ht'q : t'.val.2 ≠ 0 := norm_pos_iff.mp t'.property.2.1
  have hlog : Real.log ‖t'.val.2‖ < 0 :=
    Real.log_neg t'.property.2.1 (lt_of_lt_of_le t'.property.2.2 hR1)
  -- the translated position lies in the bounded ball
  have hpos : position t' = L (α - fun l => (⌊α l⌋ : ℝ)) := by
    rw [ht'pos, map_sub, ← hα]
    have hm : (fun l => (m l : ℝ)) = -(fun l => (⌊α l⌋ : ℝ)) := by funext l; simp [m]
    rw [hm, map_neg, ← sub_eq_add_neg]
  have hball : position t' ∈ Metric.closedBall (0 : Fin g → ℝ) M := by
    rw [mem_closedBall_zero_iff, hpos]
    calc ‖L (α - fun l => (⌊α l⌋ : ℝ))‖
        ≤ ‖L‖ * ‖α - fun l => (⌊α l⌋ : ℝ)‖ := L.le_opNorm _
      _ ≤ M * 1 := by
          refine mul_le_mul (hu q hq0' hqR') ?_ (norm_nonneg _)
            ((norm_nonneg _).trans (hu q hq0' hqR'))
          refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
          simp only [Pi.sub_apply, Real.norm_eq_abs]
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (α l), Int.lt_floor_add_one (α l)]
      _ = M := mul_one _
  have hcov : position t' ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp hcov
  have hi'F : i' ∈ hF.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact ⟨_, hi', hball⟩
  set j := jmax i'
  have hj : IsMaximalCone P j := hjmax i'
  have hslice : Fin.lastCases 1 (position t') ∈ (P.fan.cone j).realCone :=
    (hjface i').subset hi'
  let tc := torusCharacter P.fan j t'.val.1 t'.val.2 t'.property.1 ht'q
  have hyc : (Multiplicative.ofAdd m • x).val = toricChartMap P.fan j tc := by
    rw [hT]
    exact (denseTorusPoint_of_characters P R t' j tc
      (torusCharacter_apply P.fan j t'.val.1 t'.val.2 t'.property.1 ht'q)).symm
  refine ⟨m, j, Finset.mem_image.mpr ⟨i', hi'F, rfl⟩, hj,
    ((P.fan.cone j).coordinateHomeomorph tc).val, fun k => ?_, ?_⟩
  · set c := (P.fan.cone j).characterCoordinate k
    change ‖tc (Multiplicative.ofAdd c)‖ ≤ 1
    rw [torusCharacter_apply]
    have hpos' : 0 < ‖(∏ l : Fin g, t'.val.1 l ^ c.val l.castSucc) * t'.val.2 ^ c.val (Fin.last g)‖ :=
      norm_pos_iff.mpr (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ =>
        zpow_ne_zero _ (t'.property.1 l)) (zpow_ne_zero _ ht'q))
    rw [← Real.log_nonpos_iff hpos'.le]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun l _ =>
        zpow_ne_zero _ (t'.property.1 l)))
      (norm_ne_zero_iff.mpr (zpow_ne_zero (c.val (Fin.last g)) ht'q)),
      log_norm_prod_zpow _ _ t'.property.1, norm_zpow, Real.log_zpow]
    have hnn := (P.fan.cone j).character_nonneg c _ hslice
    have hdot : dotProduct (fun t => (c.val t : ℝ)) (Fin.lastCases 1 (position t')) =
        ∑ l : Fin g, (c.val l.castSucc : ℝ) * (Real.log ‖t'.val.1 l‖ / Real.log ‖t'.val.2‖) +
          c.val (Fin.last g) := by
      rw [dotProduct, Fin.sum_univ_castSucc]
      simp [position]
    rw [hdot] at hnn
    have key : ∑ l : Fin g, (c.val l.castSucc : ℝ) * Real.log ‖t'.val.1 l‖ +
        c.val (Fin.last g) * Real.log ‖t'.val.2‖ =
        Real.log ‖t'.val.2‖ * (∑ l : Fin g, (c.val l.castSucc : ℝ) *
          (Real.log ‖t'.val.1 l‖ / Real.log ‖t'.val.2‖) + c.val (Fin.last g)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hl := hlog.ne
        field_simp
      · ring
    rw [key]
    exact mul_nonpos_of_nonpos_of_nonneg hlog.le hnn
  · rw [hyc, maximalChartPoint_coordinates]

end Translate

section Sublevel

variable {g : ℕ} {ι : Type u}

private def unitCompact (g : ℕ) (η : ℝ) : Set (Fin (g+1) → ℂ) :=
  {z | (∀ k, ‖z k‖ ≤ 1) ∧ ‖∏ k, z k‖ ≤ η}

private theorem isCompact_unitCompact (g : ℕ) (η : ℝ) : IsCompact (unitCompact g η) := by
  refine (isCompact_closedBall (0 : Fin (g+1) → ℂ) 1).of_isClosed_subset ?_ ?_
  · refine IsClosed.inter ?_ ?_
    · show IsClosed {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ ≤ 1}
      have : {z : Fin (g+1) → ℂ | ∀ k, ‖z k‖ ≤ 1} = ⋂ k, {z | ‖z k‖ ≤ 1} := by ext; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_le (continuous_apply k).norm continuous_const
    · exact isClosed_le (continuous_finsetProd _ fun k _ => continuous_apply k).norm continuous_const
  · intro z hz
    rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hz.1

/-- The union of the unit polydisc pieces of height at most `η` in finitely many maximal charts. -/
private def chartCompact (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ) :
    Set (ToricFanSpace P.fan) :=
  ⋃ j ∈ J₀, {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η,
    toricChartMap P.fan j (maximalChartPoint P hj z) = y}

private theorem continuous_maxPoint_chart (P : PeriodicFan g ι) {j : ι} (hj : IsMaximalCone P j) :
    Continuous (fun z => toricChartMap P.fan j (maximalChartPoint P hj z)) :=
  (toricChartMap_continuous P.fan j).comp
    ((P.fan.cone j).coordinateHomeomorph.symm.continuous.comp
      (continuous_id.subtype_mk fun z => mem_smoothChartOpen_of_maximal P hj z))

private theorem isCompact_chartCompact (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ) :
    IsCompact (chartCompact P J₀ η) := by
  refine J₀.isCompact_biUnion fun j _ => ?_
  by_cases hj : IsMaximalCone P j
  · have : {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η,
        toricChartMap P.fan j (maximalChartPoint P hj z) = y} =
        (fun z => toricChartMap P.fan j (maximalChartPoint P hj z)) '' unitCompact g η := by
      ext y; constructor
      · rintro ⟨_, z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨hj, z, hz, rfl⟩
    rw [this]
    exact (isCompact_unitCompact g η).image (continuous_maxPoint_chart P hj)
  · have : {y | ∃ hj : IsMaximalCone P j, ∃ z ∈ unitCompact g η,
        toricChartMap P.fan j (maximalChartPoint P hj z) = y} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩; exact hj h
    rw [this]; exact isCompact_empty

private theorem chartCompact_height (P : PeriodicFan g ι) (J₀ : Finset ι) (η : ℝ)
    {y : ToricFanSpace P.fan} (hy : y ∈ chartCompact P J₀ η) :
    ‖toricHeight P.fan P.heightOne y‖ ≤ η := by
  obtain ⟨j, -, hj, z, hz, rfl⟩ := Set.mem_iUnion₂.mp hy
  rw [toricHeight_maximalChartPoint]
  exact hz.2

/-- The compact part of the tube over the chart pieces. -/
private def tubeCompact (P : PeriodicFan g ι) (ρ : ℝ) (J₀ : Finset ι) (η : ℝ) :
    Set (ToricTube P.fan P.heightOne ρ) :=
  Subtype.val ⁻¹' chartCompact P J₀ η

private theorem isCompact_tubeCompact (P : PeriodicFan g ι) {ρ η : ℝ} (hη : η < ρ)
    (J₀ : Finset ι) : IsCompact (tubeCompact P ρ J₀ η) := by
  refine (Topology.IsInducing.isCompact_iff
    (f := (Subtype.val : ToricTube P.fan P.heightOne ρ → ToricFanSpace P.fan))
    Topology.IsInducing.subtypeVal).mpr ?_
  have : Subtype.val '' tubeCompact P ρ J₀ η = chartCompact P J₀ η := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      exact ⟨⟨y, lt_of_le_of_lt (chartCompact_height P J₀ η hy) hη⟩, hy, rfl⟩
  rw [this]
  exact isCompact_chartCompact P J₀ η

/-- Every central point is a limit of nearby positive-height points of small height in a
maximal chart, all lying in a prescribed closed set. -/
private theorem central_limit (P : PeriodicFan g ι) {ρ η : ℝ} (hη0 : 0 < η) (hηρ : η < ρ)
    {Y : Type*} [TopologicalSpace Y] (F : ToricTube P.fan P.heightOne ρ → Y) (hF : Continuous F)
    (t : Set Y) (ht : IsClosed t)
    (hpos : ∀ x : ToricTube P.fan P.heightOne ρ, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η → F x ∈ t)
    (x : ToricTube P.fan P.heightOne ρ) (hx0 : toricHeight P.fan P.heightOne x.val = 0) :
    F x ∈ t := by
  obtain ⟨j, hj, z₀, hz₀⟩ := exists_maximalChartPoint P x.val
  have hprod : ∏ k, z₀ k = 0 := by rw [← toricHeight_maximalChartPoint P hj, hz₀, hx0]
  let V : Set (Fin (g+1) → ℂ) := {z | ‖∏ k, z k‖ < ρ}
  let G : V → ToricTube P.fan P.heightOne ρ := fun v =>
    ⟨toricChartMap P.fan j (maximalChartPoint P hj v.val), by
      rw [toricHeight_maximalChartPoint]; exact v.property⟩
  have hG : Continuous G :=
    ((continuous_maxPoint_chart P hj).comp continuous_subtype_val).subtype_mk _
  let v₀ : V := ⟨z₀, by show ‖∏ k, z₀ k‖ < ρ; rw [hprod, norm_zero]; linarith⟩
  have hGv₀ : G v₀ = x := Subtype.ext hz₀
  let O : Set (Fin (g+1) → ℂ) := {z | ‖∏ k, z k‖ < η}
  have hO : IsOpen O := isOpen_lt (continuous_finsetProd _ fun k _ => continuous_apply k).norm
    continuous_const
  let A : Set V := Subtype.val ⁻¹' (O ∩ {z | ∀ k, z k ≠ 0})
  have hA : v₀ ∈ closure A := by
    rw [closure_subtype]
    have hsub : Subtype.val '' A = O ∩ {z | ∀ k, z k ≠ 0} := by
      ext z; constructor
      · rintro ⟨v, hv, rfl⟩; exact hv
      · intro hz
        exact ⟨⟨z, lt_trans hz.1 hηρ⟩, hz, rfl⟩
    rw [hsub]
    exact (dense_torus g).open_subset_closure_inter hO
      (show ‖∏ k, z₀ k‖ < η by rw [hprod, norm_zero]; exact hη0)
  have hmap : Set.MapsTo (F ∘ G) A t := by
    intro v hv
    have hne : ∏ k, v.val k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hv.2 k
    apply hpos
    · change toricHeight P.fan P.heightOne (toricChartMap P.fan j (maximalChartPoint P hj v.val)) ≠ 0
      rw [toricHeight_maximalChartPoint]; exact hne
    · change ‖toricHeight P.fan P.heightOne (toricChartMap P.fan j (maximalChartPoint P hj v.val))‖ ≤ η
      rw [toricHeight_maximalChartPoint]; exact hv.1.le
  have := map_mem_closure (hF.comp hG) hA hmap
  rw [ht.closure_eq, Function.comp_apply, hGv₀] at this
  exact this

end Sublevel

section Quotient

variable {g : ℕ} {ι : Type u}

private theorem tube_t2_secondCountable [Countable ι] (P : PeriodicFan g ι) (ρ : ℝ) :
    T2Space (ToricTube P.fan P.heightOne ρ) ∧
      SecondCountableTopology (ToricTube P.fan P.heightOne ρ) := by
  obtain ⟨h1, h2⟩ := toricFan_hausdorff_secondCountable P.fan
  exact ⟨inferInstanceAs (T2Space {x : ToricFanSpace P.fan // _}),
    Topology.IsInducing.subtypeVal.secondCountableTopology⟩

private theorem tube_locallyCompact (P : PeriodicFan g ι) (ρ : ℝ) :
    LocallyCompactSpace (ToricTube P.fan P.heightOne ρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  exact ChartedSpace.locallyCompactSpace (Fin (g+1) → ℂ) _

private theorem action_continuousConstSMul (P : PeriodicFan g ι) {R : ℝ} (A : Action P R) :
    letI := A.action
    ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) :=
  letI := A.action
  ⟨fun m => tube_continuous_smul P A m⟩

/-- The orbit projection of an action with the logarithmic bounds is a quotient covering map onto
a Hausdorff second-countable space. -/
private theorem action_covering [Countable ι] (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (A : Action P R) {s : ℝ} (hs : 0 < s)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    letI := A.action
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne R))) (Multiplicative (Fin g → ℤ)) ∧
    T2Space (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne R)) ∧
    SecondCountableTopology (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne R)) := by
  letI := A.action
  obtain ⟨hpd, hfree⟩ := action_proper_free P hR hR1 A hs hl
  obtain ⟨ht2, hsc⟩ := tube_t2_secondCountable P R
  have := tube_locallyCompact P R
  have := action_continuousConstSMul P A
  exact free_quotient_topology

/-- The complex atlas of the quotient by an action with the logarithmic bounds. -/
private def orbitAtlas [Countable ι] (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (A : Action P R) {s : ℝ} (hs : 0 < s)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    letI := A.action
    Atlas (Fin (g+1) → ℂ)
      (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R)) :=
  letI := A.action
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  haveI := (toricTubeAtlas P.fan P.heightOne R).manifold
  ⟨CoveringQuotient.chartedSpace (E := Fin (g+1) → ℂ) (action_covering P hR hR1 A hs hl).1,
    (ComplexManifold.quotient_isManifold (action_covering P hR hR1 A hs hl).1 A.holomorphic).1⟩

private theorem orbitAtlas_local [Countable ι] (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (A : Action P R) {s : ℝ} (hs : 0 < s)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    letI := A.action
    letI := (toricTubeAtlas P.fan P.heightOne R).charts
    letI := (orbitAtlas P hR hR1 A hs hl).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
        (ToricTube P.fan P.heightOne R))) := by
  letI := A.action
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  haveI := (toricTubeAtlas P.fan P.heightOne R).manifold
  exact (ComplexManifold.quotient_isManifold (action_covering P hR hR1 A hs hl).1 A.holomorphic).2

/-- The height on the quotient by a height-preserving action. -/
private def orbitHeight (P : PeriodicFan g ι) {R : ℝ} (A : Action P R) :
    (letI := A.action;
      MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R)) →
      Metric.ball (0:ℂ) R :=
  letI := A.action
  Quotient.lift (fun x : ToricTube P.fan P.heightOne R =>
      (⟨toricHeight P.fan P.heightOne x.val, mem_ball_zero_iff.mpr x.property⟩ :
        Metric.ball (0:ℂ) R)) (by
    rintro x y ⟨m, rfl⟩
    exact Subtype.ext (A.height m y))

private theorem tubeHeight_holomorphic (P : PeriodicFan g ι) (ρ : ℝ) :
    Hol (toricTubeAtlas P.fan P.heightOne ρ).charts complexCharts
      (fun x : ToricTube P.fan P.heightOne ρ => toricHeight P.fan P.heightOne x.val) := by
  let _ := (toricFanAtlas P.fan).charts
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  exact (toricHeight_holomorphic P.fan P.heightOne).comp
    (toricTube_inclusion_localBiholomorphic P.fan P.heightOne ρ).contMDiff

/-- The height of the quotient is proper. -/
private theorem orbitHeight_proper [Countable ι] (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R)
    (hR1 : R ≤ 1) (A : Action P R) {M s : ℝ} (hs : 0 < s)
    (hu : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ‖A.displacement q‖ ≤ M)
    (hl : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    IsProperMap (orbitHeight P A) := by
  letI := A.action
  obtain ⟨hq, hT2, -⟩ := action_covering P hR hR1 A hs hl
  obtain ⟨J₀, hJ⟩ := translate_into_charts P hR1 M
  have hcont : Continuous (orbitHeight P A) :=
    (continuous_height P R).quotient_lift _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont, fun K hK => ?_⟩
  obtain ⟨η, hη0, hηR, hKη⟩ := compact_in_ball hR hK
  have himage : IsCompact (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne R)) '' tubeCompact P R J₀ η) :=
    (isCompact_tubeCompact P hηR J₀).image hq.continuous
  refine himage.of_isClosed_subset (hK.isClosed.preimage hcont) ?_
  intro y hy
  have hyη := hKη _ hy
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hpos : ∀ x : ToricTube P.fan P.heightOne R, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η →
      Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
        (ToricTube P.fan P.heightOne R)) x ∈
        Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
          (ToricTube P.fan P.heightOne R)) '' tubeCompact P R J₀ η := by
    intro x hx0 hxη
    obtain ⟨m, j, hjJ, hj, w, hw, hT⟩ := hJ A s hs hu hl x hx0
    refine ⟨_, Set.mem_iUnion₂.mpr ⟨j, hjJ, hj, w, ⟨hw, ?_⟩, hT.symm⟩,
      Quotient.sound ⟨Multiplicative.ofAdd m, rfl⟩⟩
    rw [← toricHeight_maximalChartPoint P hj w, ← hT, A.height]
    exact hxη
  by_cases hx0 : toricHeight P.fan P.heightOne x.val = 0
  · exact central_limit P hη0 hηR _ hq.continuous _ himage.isClosed hpos x hx0
  · exact hpos x hx0 hyη

end Quotient

/-- The logarithmic estimate: an action whose logarithmic displacement satisfies a uniform upper
bound and a uniform lower bound `‖L(q) v‖ ≥ s ‖v‖` is free and properly discontinuous; its
quotient is a Hausdorff second-countable complex manifold with holomorphic local diffeomorphic
projection, and the height descends to a proper holomorphic map to the disc. -/
theorem logarithmic_proper_and_compact {g : ℕ} {ι : Type u} [Countable ι]
    (P : PeriodicFan g ι) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (A : Action P R) (M s : ℝ) (hs : 0 < s)
    (hupper : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R → ‖A.displacement q‖ ≤ M)
    (hlower : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
      ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖A.displacement q v‖) :
    letI := A.action
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) ∧
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) ∧
    ∃ a : Atlas (Fin (g+1) → ℂ)
      (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R)),
      letI := a.charts
      T2Space (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R)) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
        (ToricTube P.fan P.heightOne R)) ∧
      ∃ h : MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
          (ToricTube P.fan P.heightOne R) → Metric.ball (0:ℂ) R,
        IsProperMap h ∧
        (∀ x, (h (Quotient.mk _ x)).val = toricHeight P.fan P.heightOne x.val) ∧
        Hol a.charts complexCharts (fun x => (h x).val) ∧
        letI := (toricTubeAtlas P.fan P.heightOne R).charts
        IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1
          (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
            (ToricTube P.fan P.heightOne R))) := by
  letI := A.action
  obtain ⟨hpd, hfree⟩ := action_proper_free P hR hR1 A hs hlower
  obtain ⟨hq, hT2, hSC⟩ := action_covering P hR hR1 A hs hlower
  refine ⟨hfree, hpd, orbitAtlas P hR hR1 A hs hlower, hT2, hSC, orbitHeight P A,
    orbitHeight_proper P hR hR1 A hs hupper hlower, fun x => rfl, ?_,
    orbitAtlas_local P hR hR1 A hs hlower⟩
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  haveI := (toricTubeAtlas P.fan P.heightOne R).manifold
  exact (ComplexManifold.holomorphic_quotient_iff hq A.holomorphic _).mpr
    (tubeHeight_holomorphic P R)

/-- A family of actions parametrized by `J`, acting on `J × tube` fibrewise. -/
@[instance_reducible]
def parameterAction {g : ℕ} {ι J : Type u} (P : PeriodicFan g ι) (R : ℝ)
    (A : J → Action P R) :
    MulAction (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) where
  smul m p := (p.1, @SMul.smul _ _ (A p.1).action.toSMul m p.2)
  one_smul p := Prod.ext rfl (by letI := (A p.1).action; exact one_smul _ p.2)
  mul_smul m n p := Prod.ext rfl (by letI := (A p.1).action; exact mul_smul m n p.2)

theorem parameterAction_apply {g : ℕ} {ι J : Type u} (P : PeriodicFan g ι) (R : ℝ)
    (A : J → Action P R) (m : Multiplicative (Fin g → ℤ))
    (a : J) (x : ToricTube P.fan P.heightOne R) :
    letI := parameterAction P R A
    m • (a,x) = (a,@SMul.smul _ _ (A a).action.toSMul m x) := rfl

section Parameter

variable {g : ℕ} {ι J : Type u}

/-- The parameter action is free and properly discontinuous under a uniform lower bound. -/
private theorem parameter_proper_free (P : PeriodicFan g ι) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    [TopologicalSpace J] (A : J → Action P R) {s : ℝ} (hs : 0 < s)
    (hl : ∀ a q, 0 < ‖q‖ → ‖q‖ < R →
      ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖(A a).displacement q v‖) :
    letI := parameterAction P R A
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) ∧
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) := by
  letI := parameterAction P R A
  constructor
  · refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨N, hN⟩ := finite_returns P hR hR1 hs (hK.image continuous_snd) (hL.image continuous_snd)
    refine ((finite_bounded g N).image Multiplicative.ofAdd).subset ?_
    rintro γ ⟨_, ⟨p, hp, rfl⟩, hLp⟩
    refine ⟨Multiplicative.toAdd γ, hN (A p.1) (hl p.1) _ p.2 ⟨p, hp, rfl⟩ ⟨_, hLp, rfl⟩, rfl⟩
  · refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ p hγ => ?_
    letI := (A p.1).action
    have hfree := (action_proper_free P hR hR1 (A p.1) hs (hl p.1)).2
    exact IsCancelSMul.eq_one_of_smul (congrArg Prod.snd hγ)

end Parameter

/-- Jointly over a compact parameter space with uniform bounds, the parameter action is free and
properly discontinuous, its quotient is Hausdorff and second countable, and the parameter and the
height descend to a proper map. -/
theorem logarithmic_joint_proper {g : ℕ} {ι J : Type u} [Countable ι]
    [TopologicalSpace J] [T2Space J] [SecondCountableTopology J] [CompactSpace J]
    (P : PeriodicFan g ι) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (A : J → Action P R)
    (hcont : letI := parameterAction P R A
      ∀ m : Multiplicative (Fin g → ℤ),
        Continuous (fun x : J × ToricTube P.fan P.heightOne R => m • x))
    (M s : ℝ) (hs : 0 < s)
    (hu : ∀ a q, 0 < ‖q‖ → ‖q‖ < R → ‖(A a).displacement q‖ ≤ M)
    (hl : ∀ a q, 0 < ‖q‖ → ‖q‖ < R →
      ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖(A a).displacement q v‖) :
    letI := parameterAction P R A
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) ∧
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) ∧
    T2Space (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (J × ToricTube P.fan P.heightOne R)) ∧
    SecondCountableTopology (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (J × ToricTube P.fan P.heightOne R)) ∧
    ∃ h : MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
        (J × ToricTube P.fan P.heightOne R) → J × Metric.ball (0:ℂ) R,
      IsProperMap h ∧ ∀ a x,
        (h (Quotient.mk _ (a,x))).1 = a ∧
        (h (Quotient.mk _ (a,x))).2.val = toricHeight P.fan P.heightOne x.val := by
  letI := parameterAction P R A
  obtain ⟨hpd, hfree⟩ := parameter_proper_free P hR hR1 A hs hl
  obtain ⟨ht2, hsc⟩ := tube_t2_secondCountable P R
  have := tube_locallyCompact P R
  have hcc : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (J × ToricTube P.fan P.heightOne R) :=
    ⟨hcont⟩
  have hT2 : T2Space (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (J × ToricTube P.fan P.heightOne R)) := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  refine ⟨hfree, hpd, hT2, ContinuousConstSMul.secondCountableTopology, ?_⟩
  let mk := Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
    (J × ToricTube P.fan P.heightOne R))
  have hmk : Continuous mk := continuous_quot_mk
  let h : MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
      (J × ToricTube P.fan P.heightOne R) → J × Metric.ball (0:ℂ) R :=
    Quotient.lift (fun p : J × ToricTube P.fan P.heightOne R =>
        (p.1, (⟨toricHeight P.fan P.heightOne p.2.val, mem_ball_zero_iff.mpr p.2.property⟩ :
          Metric.ball (0:ℂ) R))) (by
      rintro p p' ⟨m, rfl⟩
      exact Prod.ext rfl (Subtype.ext ((A p'.1).height m p'.2)))
  refine ⟨h, ?_, fun a x => ⟨rfl, rfl⟩⟩
  obtain ⟨J₀, hJ⟩ := translate_into_charts P hR1 M
  have hcont' : Continuous h :=
    (continuous_fst.prodMk ((continuous_height P R).comp continuous_snd)).quotient_lift _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hcont', fun K hK => ?_⟩
  obtain ⟨η, hη0, hηR, hKη⟩ := compact_in_ball hR (hK.image continuous_snd)
  have himage : IsCompact (mk '' (Set.univ ×ˢ tubeCompact P R J₀ η)) :=
    (isCompact_univ.prod (isCompact_tubeCompact P hηR J₀)).image hmk
  refine himage.of_isClosed_subset (hK.isClosed.preimage hcont') ?_
  intro y hy
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.mk_surjective y
  have hyη := hKη _ ⟨_, hy, rfl⟩
  have hpos : ∀ x : ToricTube P.fan P.heightOne R, toricHeight P.fan P.heightOne x.val ≠ 0 →
      ‖toricHeight P.fan P.heightOne x.val‖ ≤ η →
      mk (a, x) ∈ mk '' (Set.univ ×ˢ tubeCompact P R J₀ η) := by
    intro x hx0 hxη
    obtain ⟨m, j, hjJ, hj, w, hw, hT⟩ := hJ (A a) s hs (hu a) (hl a) x hx0
    refine ⟨(a, @SMul.smul _ _ (A a).action.toSMul (Multiplicative.ofAdd m) x),
      ⟨Set.mem_univ a, Set.mem_iUnion₂.mpr ⟨j, hjJ, hj, w, ⟨hw, ?_⟩, hT.symm⟩⟩,
      Quotient.sound ⟨Multiplicative.ofAdd m, rfl⟩⟩
    rw [← toricHeight_maximalChartPoint P hj w, ← hT]
    letI := (A a).action
    rw [(A a).height]
    exact hxη
  by_cases hx0 : toricHeight P.fan P.heightOne x.val = 0
  · exact central_limit P hη0 hηR (fun x => mk (a, x)) (hmk.comp (continuous_const.prodMk continuous_id))
      _ himage.isClosed hpos x hx0
  · exact hpos x hx0 hyη

/-- The orbit map of a quotient covering by smooth deck transformations is a local
diffeomorphism for the quotient charts. -/
private theorem covering_project_isLocalDiffeomorph {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  let Φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M Q ∞ :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (CoveringQuotient.localInverse hq x).symm
          (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
      contMDiffOn_invFun :=
        CoveringQuotient.contMDiffOn_of_comp hq 𝓘(ℝ,E) ∞
          (CoveringQuotient.localInverse hq x).open_source
          (CoveringQuotient.contMDiffOn_lift hq ∞ hG x) }
  refine ⟨Φ, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, fun y _ => ?_⟩
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

/-- Over an open real parameter interval with uniform bounds and smooth parameter action, the
joint quotient is a real smooth manifold with local diffeomorphic projection, and it has product
charts in which the parameter is the first coordinate and the height is the product of the
remaining coordinates. -/
theorem logarithmic_joint_smooth {g : ℕ} {ι : Type} [Countable ι]
    (P : PeriodicFan g ι) (R a b M s : ℝ) (hab : a < b)
    (hR : 0 < R) (hR1 : R ≤ 1) (hs : 0 < s)
    (A : Set.Ioo a b → Action P R)
    (hu : ∀ t q, 0 < ‖q‖ → ‖q‖ < R → ‖(A t).displacement q‖ ≤ M)
    (hl : ∀ t q, 0 < ‖q‖ → ‖q‖ < R →
      ∀ v : Fin g → ℝ, s * ‖v‖ ≤ ‖(A t).displacement q v‖)
    (hsm : letI : ChartedSpace ℝ (Set.Ioo a b) :=
        inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo a b,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      letI := (toricTubeAtlas P.fan P.heightOne R).charts
      letI : ChartedSpace (ℝ × (Fin (g+1) → ℂ)) (Set.Ioo a b × ToricTube P.fan P.heightOne R) := prodChartedSpace _ _ _ _
      letI := parameterAction P R A
      ∀ m : Multiplicative (Fin g → ℤ),
        ContMDiff 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) ∞
          (fun x : Set.Ioo a b × ToricTube P.fan P.heightOne R => m • x)) :
    letI := parameterAction P R A
    ∃ c : ChartedSpace (ℝ × (Fin (g+1) → ℂ))
      (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
        (Set.Ioo a b × ToricTube P.fan P.heightOne R)),
      letI := c
      IsManifold 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) ∞
        (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
          (Set.Ioo a b × ToricTube P.fan P.heightOne R)) ∧
      letI : ChartedSpace ℝ (Set.Ioo a b) :=
        inferInstanceAs (ChartedSpace ℝ (⟨Set.Ioo a b,isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ))
      letI := (toricTubeAtlas P.fan P.heightOne R).charts
      letI : ChartedSpace (ℝ × (Fin (g+1) → ℂ)) (Set.Ioo a b × ToricTube P.fan P.heightOne R) := prodChartedSpace _ _ _ _
      IsLocalDiffeomorph 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) ∞
        (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
          (Set.Ioo a b × ToricTube P.fan P.heightOne R))) ∧

      ∀ q : MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
          (Set.Ioo a b × ToricTube P.fan P.heightOne R),
        ∃ e : OpenPartialHomeomorph
          (MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ))
            (Set.Ioo a b × ToricTube P.fan P.heightOne R)) (ℝ × (Fin (g+1) → ℂ)),
          q ∈ e.source ∧
          ContMDiffOn 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ,ℝ × (Fin (g+1) → ℂ)) ∞ e.symm e.target ∧
          ∀ t x, Quotient.mk _ (t,x) ∈ e.source →
            (e (Quotient.mk _ (t,x))).1 = t.val ∧
            toricHeight P.fan P.heightOne x.val = ∏ i, (e (Quotient.mk _ (t,x))).2 i := by
  letI := parameterAction P R A
  let Iopen : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  letI : ChartedSpace ℝ (Set.Ioo a b) := inferInstanceAs (ChartedSpace ℝ Iopen)
  letI := (toricTubeAtlas P.fan P.heightOne R).charts
  letI : ChartedSpace (ℝ × (Fin (g+1) → ℂ)) (Set.Ioo a b × ToricTube P.fan P.heightOne R) :=
    prodChartedSpace _ _ _ _
  haveI hTm := (toricTubeAtlas P.fan P.heightOne R).manifold
  haveI hTr : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (ToricTube P.fan P.heightOne R) :=
    ComplexManifold.induced_real_isManifold
  haveI hIm : IsManifold 𝓘(ℝ) ∞ (Set.Ioo a b) := inferInstanceAs (IsManifold 𝓘(ℝ) ∞ Iopen)
  haveI hY : IsManifold 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) ∞ (Set.Ioo a b × ToricTube P.fan P.heightOne R) := by
    have h : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, Fin (g+1) → ℂ)) ∞
        (Set.Ioo a b × ToricTube P.fan P.heightOne R) := inferInstance
    rw [modelWithCornersSelf_prod]
    exact h
  obtain ⟨hpd, hfree⟩ := parameter_proper_free P hR hR1 A hs hl
  obtain ⟨ht2, hsc⟩ := tube_t2_secondCountable P R
  have := tube_locallyCompact P R
  haveI : LocallyCompactSpace (Set.Ioo a b) := isOpen_Ioo.locallyCompactSpace
  have hcc : ContinuousConstSMul (Multiplicative (Fin g → ℤ))
      (Set.Ioo a b × ToricTube P.fan P.heightOne R) := ⟨fun m => (hsm m).continuous⟩
  have hcov : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (Set.Ioo a b × ToricTube P.fan P.heightOne R))) (Multiplicative (Fin g → ℤ)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  letI c := CoveringQuotient.chartedSpace (E := ℝ × (Fin (g+1) → ℂ)) hcov
  refine ⟨c, CoveringQuotient.isManifold hcov ∞ hsm, covering_project_isLocalDiffeomorph hcov hsm, ?_⟩
  -- product charts
  intro q
  obtain ⟨w, rfl⟩ := hcov.surjective q
  obtain ⟨j, hj, z₀, hz₀⟩ := exists_maximalChartPoint P w.2.val
  obtain ⟨hθs, -, hθv, -, -⟩ := toricChartPartialHomeomorph_spec P.fan j
  set θ := toricChartPartialHomeomorph P.fan j
  have hU : Nonempty (toricTubeOpen P.fan P.heightOne R) := ⟨w.2⟩
  set θT := tubeChart P R j hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := tubeChart_source P R j hU
  obtain ⟨hθTh, hθTh'⟩ := tubeChart_holomorphic P R j hU
  have hI : Nonempty Iopen := ⟨w.1⟩
  set τI := (OpenPartialHomeomorph.refl ℝ).subtypeRestr hI
  have hτIs : τI.source = Set.univ := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]; simp
  set e₂ : OpenPartialHomeomorph (Set.Ioo a b × ToricTube P.fan P.heightOne R)
      (ℝ × (Fin (g+1) → ℂ)) := τI.prod θT
  set σ := CoveringQuotient.localInverse hcov w
  have hσs : Quotient.mk _ w ∈ σ.source :=
    hcov.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hσv : σ (Quotient.mk _ w) = w :=
    hcov.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
  have hσh : ContMDiffOn 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) ∞ σ σ.source :=
    CoveringQuotient.contMDiffOn_of_comp hcov _ ∞ σ.open_source
      (CoveringQuotient.contMDiffOn_lift hcov ∞ hsm w)
  have hθTr : ∀ y ∈ θT.source, ContMDiffAt 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ θT y :=
    fun y hy => ComplexManifold.contMDiffAt_real_of_holomorphic
      (hθTh.contMDiffAt (θT.open_source.mem_nhds hy))
  have hθTr' : ∀ v ∈ θT.target, ContMDiffAt 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ θT.symm v :=
    fun v hv => ComplexManifold.contMDiffAt_real_of_holomorphic
      (hθTh'.contMDiffAt (θT.open_target.mem_nhds hv))
  have hτr : ∀ t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τI t := fun t =>
    (contMDiff_subtype_val (U := Iopen)) t
  have hτr' : ∀ r ∈ τI.target, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ τI.symm r := by
    intro r hr
    apply (ContMDiffAt.subtypeVal_comp_iff Iopen _ r).mp
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [τI.open_target.mem_nhds hr] with r' hr'
    exact (OpenPartialHomeomorph.refl ℝ).subtypeRestr_symm_apply hI hr'
  have hqs : ContMDiff 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) ∞
      (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
        (Set.Ioo a b × ToricTube P.fan P.heightOne R))) :=
    CoveringQuotient.contMDiff_project hcov ∞ hsm
  refine ⟨σ.trans e₂, ?_, ?_, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨hσs, ?_⟩
    rw [hσv, OpenPartialHomeomorph.prod_source]
    refine ⟨by rw [hτIs]; trivial, ?_⟩
    rw [hθTs]; show w.2.val ∈ θ.source; rw [hθs, ← hz₀]; exact Set.mem_range_self _
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, -, hyθ⟩ := hy
    have h1 := hσh.contMDiffAt (σ.open_source.mem_nhds hyσ)
    have hfst : ContMDiff 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ) ∞
        (Prod.fst : Set.Ioo a b × ToricTube P.fan P.heightOne R → Set.Ioo a b) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_fst
    have hsnd : ContMDiff 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ, Fin (g+1) → ℂ) ∞
        (Prod.snd : Set.Ioo a b × ToricTube P.fan P.heightOne R → ToricTube P.fan P.heightOne R) := by
      rw [modelWithCornersSelf_prod]; exact contMDiff_snd
    have hA := (hτr _).comp y ((hfst _).comp y h1)
    have hB := (hθTr _ hyθ).comp y ((hsnd _).comp y h1)
    exact (hA.prodMk_space hB).contMDiffWithinAt
  · intro v hv
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] at hv
    obtain ⟨⟨hvτ, hvθ⟩, -⟩ := hv
    have hA := (hτr' _ hvτ).comp v (contDiff_fst.contMDiff (n := ∞) v)
    have hB := (hθTr' _ hvθ).comp v (contDiff_snd.contMDiff (n := ∞) v)
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) 𝓘(ℝ, ℝ × (Fin (g+1) → ℂ)) ∞
        (fun v : ℝ × (Fin (g+1) → ℂ) => ((τI.symm v.1, θT.symm v.2) :
          Set.Ioo a b × ToricTube P.fan P.heightOne R)) v := by
      rw [modelWithCornersSelf_prod]; exact hA.prodMk hB
    have hσsymm : (σ.symm : Set.Ioo a b × ToricTube P.fan P.heightOne R → _) =
        Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
          (Set.Ioo a b × ToricTube P.fan P.heightOne R)) :=
      CoveringQuotient.localInverse_symm hcov w
    have := (hqs _).comp v hpair
    simp only [OpenPartialHomeomorph.coe_trans_symm, hσsymm]
    exact this.contMDiffWithinAt
  · intro t x hy
    simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage] at hy
    obtain ⟨hyσ, -, hyθ⟩ := hy
    have hqy : Quotient.mk _ (σ (Quotient.mk _ (t, x))) = Quotient.mk _ (t, x) :=
      hcov.isCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hyσ
    obtain ⟨γ, hγ⟩ := Quotient.exact hqy
    change γ • (t, x) = σ (Quotient.mk _ (t, x)) at hγ
    have ht : (σ (Quotient.mk _ (t, x))).1 = t := by rw [← hγ]; rfl
    have hx : toricHeight P.fan P.heightOne (σ (Quotient.mk _ (t, x))).2.val =
        toricHeight P.fan P.heightOne x.val := by
      rw [← hγ]
      letI := (A t).action
      exact (A t).height γ x
    have hmem : (σ (Quotient.mk _ (t, x))).2.val ∈ θ.source := by rw [hθTs] at hyθ; exact hyθ
    rw [hθs] at hmem
    obtain ⟨p, hp⟩ := hmem
    refine ⟨?_, ?_⟩
    · change ((σ (Quotient.mk _ (t, x))).1 : ℝ) = t.val
      rw [ht]
    · change toricHeight P.fan P.heightOne x.val = ∏ i, θ (σ (Quotient.mk _ (t, x))).2.val i
      rw [← hx, ← hp, hθv, ← maximalChartPoint_coordinates P hj p, toricHeight_maximalChartPoint,
        coordinates_maximalChartPoint]

section Dense

variable {g : ℕ} {ι : Type u}

private theorem periodicFan_nonempty' (P : PeriodicFan g ι) : Nonempty ι := by
  have h : (0 : Fin g → ℝ) ∈ ⋃ i, fanSlice P.fan i := by rw [P.complete]; trivial
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp h
  exact ⟨i⟩

private theorem torusCharacter_eq' (fan : SmoothFan (g+1) ι) (i j : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricChartMap fan i (torusCharacter fan i u q hu hq) =
      toricChartMap fan j (torusCharacter fan j u q hu hq) := by
  obtain ⟨k, hi, hj, -⟩ := fan.intersections i j
  exact Quotient.sound ⟨k, hi, hj, torusCharacter fan k u q hu hq, MonoidHom.ext fun _ => rfl,
    MonoidHom.ext fun _ => rfl⟩

private theorem torusCharacter_height' (P : PeriodicFan g ι) (i : ι) (u : Fin g → ℂ) (q : ℂ)
    (hu : ∀ j, u j ≠ 0) (hq : q ≠ 0) :
    toricHeight P.fan P.heightOne (toricChartMap P.fan i (torusCharacter P.fan i u q hu hq))=q := by
  rw [toricHeight_chart, torusCharacter_apply]
  simp [heightCharacter, Fin.castSucc_ne_last]

/-- On the dense torus the action of a unit cocycle multiplies by `q^{Bm}` and the units. -/
private theorem unit_dense_formula (P : PeriodicFan g ι) {ρ : ℝ} (U : HolomorphicUnitCocycle g ρ)
    (m : Fin g → ℤ) (p : ToricOpen g ρ) :
    correctedToricAction P.fan P.heightOne P.block P.shears ρ U m (denseTorusPoint P ρ p) =
      denseTorusPoint P ρ ⟨((fun j => p.val.1 j * p.val.2 ^ (P.block.mulVec m j) *
        U.value m p.val.2 j), p.val.2), by
          refine ⟨fun j => ?_, p.property.2⟩
          exact mul_ne_zero (mul_ne_zero (p.property.1 j)
            (zpow_ne_zero _ (norm_pos_iff.mp p.property.2.1)))
            (U.nonzero m _ p.property.2.2 j)⟩ := by
  have : Nonempty ι := periodicFan_nonempty' P
  have hu : ∀ j, p.val.1 j ≠ 0 := p.property.1
  have hq : p.val.2 ≠ 0 := norm_pos_iff.mp p.property.2.1
  set i := Classical.arbitrary ι
  have hp : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i
      (torusCharacter P.fan i p.val.1 p.val.2 hu hq))‖ < ρ := by
    rw [torusCharacter_height']; exact p.property.2.2
  apply Subtype.ext
  change (correctedToricAction P.fan P.heightOne P.block P.shears ρ U m
    ⟨toricChartMap P.fan i (torusCharacter P.fan i p.val.1 p.val.2 hu hq), hp⟩).val = _
  rw [correctedToricAction_chart]
  refine Eq.trans ?_ (torusCharacter_eq' P.fan (P.shears.permutation (Multiplicative.ofAdd m) i) i _ _ _ _)
  congr 1
  refine MonoidHom.ext fun n => ?_
  rw [show n = Multiplicative.ofAdd (Multiplicative.toAdd n) from rfl,
    correctedChartAction_character, torusCharacter_apply, torusCharacter_apply,
    torusCharacter_height']
  simp only [shearCharacter, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [zpow_add₀ hq, zpow_sum_of_ne hq]
  have h1 : ∀ x : Fin g, (Multiplicative.toAdd n).val x.castSucc * (P.block *ᵥ m) x =
      (P.block *ᵥ m) x * (Multiplicative.toAdd n).val x.castSucc := fun _ => mul_comm _ _
  simp only [mul_zpow, Finset.prod_mul_distrib, h1, zpow_mul]
  ring

end Dense

/-- The corrected action `T^{aC}` as an action with logarithmic displacement
`B - 2π Im (a C(q)) / log |q|`. -/
def correctedLogarithmicAction {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (R : ℝ) (hR : R ≤ C.radius) (a : ℝ) : Action P R where
  action := correctedAction P (scaledCorrection C a) R hR
  holomorphic := fun m => (correctedAction_holomorphic P (scaledCorrection C a) R hR m.toAdd).1
  height := fun m x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears R
      (correctionUnits (scaledCorrection C a) R hR) m.toAdd 0 x).2.2.2
  displacement q := realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ) -
    (2*Real.pi/Real.log ‖q‖) • (a • C.value q).map Complex.im)
  logarithmic := by
    intro m t
    letI := correctedAction P (scaledCorrection C a) R hR
    refine ⟨_, correctedAction_dense_formula P (scaledCorrection C a) R hR m t, ?_⟩
    have hq : t.val.2 ≠ 0 := norm_pos_iff.mp t.property.2.1
    have hlog : Real.log ‖t.val.2‖ ≠ 0 :=
      (Real.log_neg t.property.2.1 (lt_of_lt_of_le t.property.2.2
        (hR.trans C.less_one.le))).ne
    funext l
    have h1 : t.val.1 l * t.val.2 ^ (P.block.mulVec m l) ≠ 0 :=
      mul_ne_zero (t.property.1 l) (zpow_ne_zero _ hq)
    simp only [position, Pi.add_apply, realMatrixOperator_apply]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h1) (by simp [Complex.exp_ne_zero]),
      norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (t.property.1 l))
        (norm_ne_zero_iff.mpr (zpow_ne_zero _ hq)),
      norm_zpow, Real.log_zpow, Complex.norm_exp, Real.log_exp]
    have hre : (2*Real.pi*Complex.I*((scaledCorrection C a).value t.val.2).mulVec
        (fun i => (m i:ℂ)) l).re = -2*Real.pi * (a * ∑ j, (C.value t.val.2 l j).im * m j) := by
      simp only [scaledCorrection, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      simp only [Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hre]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    push_cast
    have hs : ∑ x, ((P.block l x : ℝ) - 2 * Real.pi / Real.log ‖t.val.2‖ *
          (a * (C.value t.val.2 l x).im)) * (m x : ℝ) =
        ∑ x, (P.block l x : ℝ) * (m x : ℝ) -
          2 * Real.pi / Real.log ‖t.val.2‖ * (a * ∑ x, (C.value t.val.2 l x).im * (m x : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hs]
    field_simp
    ring

theorem correctedLogarithmicAction_values {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (R : ℝ) (hR : R ≤ C.radius) (a : ℝ) :
    (correctedLogarithmicAction P C R hR a).action = correctedAction P (scaledCorrection C a) R hR ∧
    ∀ q v, (correctedLogarithmicAction P C R hR a).displacement q v =
      (P.block.map (Int.cast : ℤ → ℝ)).mulVec v -
        (2*Real.pi/Real.log ‖q‖) • ((a • C.value q).map Complex.im).mulVec v := by
  refine ⟨rfl, fun q v => ?_⟩
  change realMatrixOperator _ v = _
  rw [realMatrixOperator_apply, Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- For any compact parameter interval there is a radius on which the corrected displacements are
uniformly bounded above and below. -/
theorem correctedLogarithmic_uniform_bounds {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (C : Correction g) (a b : ℝ) (hab : a ≤ b) :
    ∃ R : ℝ, 0 < R ∧ ∃ hR : R ≤ C.radius, ∃ M s : ℝ, 0 < s ∧
      (∀ t ∈ Set.Icc a b, ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
        ‖(correctedLogarithmicAction P C R hR t).displacement q‖ ≤ M) ∧
      (∀ t ∈ Set.Icc a b, ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < R →
        ∀ v, s * ‖v‖ ≤ ‖(correctedLogarithmicAction P C R hR t).displacement q v‖) := by
  set ε := max 1 (max (-a) b)
  have hε : 0 < ε := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨hmarg, ρ, hρ0, hρlt, -, hunif⟩ :=
    uniform_radius P.positive_rank P.block P.unimodular C ε hε
  have hsub : ∀ t ∈ Set.Icc a b, t ∈ Set.Icc (-ε) (1+ε) := by
    intro t ht
    have h1 : -a ≤ ε := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : b ≤ ε := (le_max_right _ _).trans (le_max_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  have hdisp : ∀ t q, (correctedLogarithmicAction P C ρ hρlt.le t).displacement q =
      realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ) + t • perturbation C q) := by
    intro t q
    change realMatrixOperator _ = _
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
      perturbation, smul_eq_mul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  refine ⟨ρ, hρ0, hρlt.le, ‖realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ))‖ + margin P.block,
    margin P.block, hmarg, ?_, ?_⟩
  · intro t ht q h0 h1
    rw [hdisp]
    exact (hunif t (hsub t ht) q h0 h1).2.1
  · intro t ht q h0 h1 v
    rw [hdisp, realMatrixOperator_apply]
    exact (hunif t (hsub t ht) q h0 h1).1 v

end LogarithmicToric

namespace MarkedRealization

open ComplexGeometry ComplexGeometry.CuspFilling

/-- The trivial unit cocycle. -/
def pureUnits (g : ℕ) (R : ℝ) : HolomorphicUnitCocycle g R where
  value _ _ _ := 1
  holomorphic _ _ := analyticOnNhd_const
  nonzero _ _ _ _ := one_ne_zero
  zero _ _ _ := rfl
  add _ _ _ _ _ := (mul_one 1).symm

/-- The pure action of `ℤ^g` on the height tube by fan translations. -/
@[instance_reducible]
def pureAction {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (R : ℝ) :
    MulAction (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne R) where
  smul m x := correctedToricAction P.fan P.heightOne P.block P.shears R (pureUnits g R) m.toAdd x
  one_smul := fun x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears R (pureUnits g R) 0 0 x).1
  mul_smul := fun m n x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears R (pureUnits g R)
      m.toAdd n.toAdd x).2.1

theorem pureAction_apply {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (R : ℝ)
    (m : Multiplicative (Fin g → ℤ)) (x : ToricTube P.fan P.heightOne R) :
    letI := pureAction P R
    m • x = correctedToricAction P.fan P.heightOne P.block P.shears R (pureUnits g R) m.toAdd x :=
  rfl

/-- The pure cap: the quotient of the whole tube `|q| < 1` by the fan translations. -/
abbrev PureCap {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) :=
  letI := pureAction P 1
  MulAction.orbitRel.Quotient (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne 1)

/-- The height on the pure cap. -/
def pureHeight {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) : PureCap P → ℂ :=
  letI := pureAction P 1
  Quotient.lift (fun x : ToricTube P.fan P.heightOne 1 => toricHeight P.fan P.heightOne x.val) (by
    rintro x y ⟨m, rfl⟩
    exact (correctedToricAction_laws P.fan P.heightOne P.block P.shears 1 (pureUnits g 1)
      m.toAdd 0 y).2.2.2)

theorem pureHeight_mk {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)
    (x : ToricTube P.fan P.heightOne 1) :
    letI := pureAction P 1
    pureHeight P (Quotient.mk _ x) = toricHeight P.fan P.heightOne x.val := rfl

section Pure

variable {g : ℕ} {ι : Type u}

/-- The pure action as an action with constant logarithmic displacement `B`. -/
private def pureLogAction (P : PeriodicFan g ι) (R : ℝ) (hR1 : R ≤ 1) :
    LogarithmicToric.Action P R where
  action := pureAction P R
  holomorphic := fun m => (correctedToricAction_biholomorphic P.fan P.heightOne P.block P.shears R
    (pureUnits g R) m.toAdd).1
  height := fun m x =>
    (correctedToricAction_laws P.fan P.heightOne P.block P.shears R (pureUnits g R)
      m.toAdd 0 x).2.2.2
  displacement _ := realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ))
  logarithmic := by
    intro m t
    refine ⟨_, LogarithmicToric.unit_dense_formula P (pureUnits g R) m t, ?_⟩
    have hq : t.val.2 ≠ 0 := norm_pos_iff.mp t.property.2.1
    funext l
    have hlog : Real.log ‖t.val.2‖ ≠ 0 :=
      (Real.log_neg t.property.2.1 (lt_of_lt_of_le t.property.2.2 hR1)).ne
    simp only [LogarithmicToric.position, Pi.add_apply, realMatrixOperator_apply, pureUnits,
      mul_one]
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (t.property.1 l))
        (norm_ne_zero_iff.mpr (zpow_ne_zero _ hq)), norm_zpow, Real.log_zpow]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    field_simp

/-- The margin `(2‖B⁻¹‖)⁻¹` of a unimodular block bounds it below. -/
private theorem pure_lower (P : PeriodicFan g ι) :
    0 < margin P.block ∧ ∀ v : Fin g → ℝ,
      margin P.block * ‖v‖ ≤ ‖(P.block.map (Int.cast : ℤ → ℝ)).mulVec v‖ := by
  set BR := P.block.map (Int.cast : ℤ → ℝ) with hBR
  have hdet : IsUnit BR.det := by
    rw [hBR, ← Int.cast_det]
    exact (Int.isUnit_iff.mp P.unimodular).elim (fun h => by simp [h]) (fun h => by simp [h])
  set N := ‖realMatrixOperator BR⁻¹‖ with hN
  have hinv (v : Fin g → ℝ) : ‖v‖ ≤ N * ‖BR.mulVec v‖ := by
    have hv : v = realMatrixOperator BR⁻¹ (BR.mulVec v) := by
      rw [realMatrixOperator_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec]
    calc ‖v‖ = ‖realMatrixOperator BR⁻¹ (BR.mulVec v)‖ := by rw [← hv]
      _ ≤ N * ‖BR.mulVec v‖ := (realMatrixOperator BR⁻¹).le_opNorm _
  have hNpos : 0 < N := by
    obtain ⟨i⟩ : Nonempty (Fin g) := ⟨⟨0, P.positive_rank⟩⟩
    by_contra hcon
    have hN0 : N = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    have h1 := hinv (Pi.single i 1)
    rw [hN0, zero_mul] at h1
    have h2 : (Pi.single i (1:ℝ) : Fin g → ℝ) = 0 := norm_le_zero_iff.mp h1
    have h3 := congrFun h2 i
    simp at h3
  have hm : margin P.block = (2 * N)⁻¹ := by rw [margin, ← hBR, ← hN]
  refine ⟨by rw [hm]; positivity, fun v => ?_⟩
  rw [hm]
  have h := hinv v
  have hBv := norm_nonneg (BR.mulVec v)
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

private theorem pure_lower' (P : PeriodicFan g ι) :
    ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → ∀ v : Fin g → ℝ,
      margin P.block * ‖v‖ ≤ ‖(pureLogAction P 1 le_rfl).displacement q v‖ := fun _ _ _ v => by
  change _ ≤ ‖realMatrixOperator _ v‖
  rw [realMatrixOperator_apply]
  exact (pure_lower P).2 v

private theorem pure_upper (P : PeriodicFan g ι) :
    ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      ‖(pureLogAction P 1 le_rfl).displacement q‖ ≤
        ‖realMatrixOperator (P.block.map (Int.cast : ℤ → ℝ))‖ := fun _ _ _ => le_rfl

end Pure

/-- The complex atlas of the pure cap. -/
def pureAtlas {g : ℕ} {ι : Type u} [Countable ι] (P : PeriodicFan g ι) :
    Atlas (Fin (g+1) → ℂ) (PureCap P) :=
  LogarithmicToric.orbitAtlas P one_pos le_rfl (pureLogAction P 1 le_rfl) (pure_lower P).1
    (pure_lower' P)

/-- The pure action is free and properly discontinuous on the whole tube `|q| < 1`; the pure cap
is a Hausdorff second-countable complex manifold, the height is holomorphic with compact closed
sublevels below one, and the projection is a holomorphic local diffeomorphism. -/
theorem pure_wholeTube {g : ℕ} {ι : Type u} [Countable ι] (P : PeriodicFan g ι) :
    letI := pureAction P 1
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne 1) ∧
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne 1) ∧
    T2Space (PureCap P) ∧ SecondCountableTopology (PureCap P) ∧
    Hol (pureAtlas P).charts complexCharts (pureHeight P) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → IsCompact {x : PureCap P | ‖pureHeight P x‖ ≤ r}) ∧
    letI := (toricTubeAtlas P.fan P.heightOne 1).charts
    letI := (pureAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1
      (fun x : ToricTube P.fan P.heightOne 1 => (Quotient.mk _ x : PureCap P)) := by
  letI := pureAction P 1
  set A := pureLogAction P 1 le_rfl
  obtain ⟨hpd, hfree⟩ := LogarithmicToric.action_proper_free P one_pos le_rfl A (pure_lower P).1
    (pure_lower' P)
  obtain ⟨hq, hT2, hSC⟩ := LogarithmicToric.action_covering P one_pos le_rfl A (pure_lower P).1
    (pure_lower' P)
  have hprop := LogarithmicToric.orbitHeight_proper P one_pos le_rfl A (pure_lower P).1
    (pure_upper P) (pure_lower' P)
  refine ⟨hfree, hpd, hT2, hSC, ?_, ?_, LogarithmicToric.orbitAtlas_local P one_pos le_rfl A
    (pure_lower P).1 (pure_lower' P)⟩
  · letI := (toricTubeAtlas P.fan P.heightOne 1).charts
    haveI := (toricTubeAtlas P.fan P.heightOne 1).manifold
    exact (ComplexManifold.holomorphic_quotient_iff hq A.holomorphic _).mpr
      (LogarithmicToric.tubeHeight_holomorphic P 1)
  · intro r hr0 hr1
    have hK : IsCompact {v : Metric.ball (0:ℂ) 1 | ‖(v : ℂ)‖ ≤ r} := by
      refine (Topology.IsInducing.isCompact_iff (f := (Subtype.val : Metric.ball (0:ℂ) 1 → ℂ))
        Topology.IsInducing.subtypeVal).mpr ?_
      have : Subtype.val '' {v : Metric.ball (0:ℂ) 1 | ‖(v : ℂ)‖ ≤ r} = Metric.closedBall 0 r := by
        ext z; constructor
        · rintro ⟨v, hv, rfl⟩; rw [mem_closedBall_zero_iff]; exact hv
        · intro hz
          rw [mem_closedBall_zero_iff] at hz
          exact ⟨⟨z, mem_ball_zero_iff.mpr (lt_of_le_of_lt hz hr1)⟩, hz, rfl⟩
      rw [this]
      exact isCompact_closedBall 0 r
    have h := hprop.isCompact_preimage hK
    have heq : {x : PureCap P | ‖pureHeight P x‖ ≤ r} =
        LogarithmicToric.orbitHeight P A ⁻¹' {v : Metric.ball (0:ℂ) 1 | ‖(v : ℂ)‖ ≤ r} := by
      ext x
      induction x using Quotient.inductionOn with
      | h y => rfl
    rw [heq]
    exact h

theorem pureHeight_lt_one {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (x : PureCap P) :
    ‖pureHeight P x‖ < 1 := by
  letI := pureAction P 1
  induction x using Quotient.inductionOn with
  | h y => exact y.property

end MarkedRealization

end RealizationFunctor
