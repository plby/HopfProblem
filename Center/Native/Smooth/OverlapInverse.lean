/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Center.Native.Smooth.Overlap

/-!
# The overlap of the open center and the toric cap is smooth: the inverse direction

The transition `cuspEnd ∘ collar⁻¹` from the torus part of the cap `N₀` to the cusp end of
`X°` is smooth: near a torus point `y₀ = torusMk u₀` of `Y_{<1}` choose a logarithm `w₀` of `u₀`
(`exp (w₀ k) = u₀ k`); the branch `u ↦ w₀ + log (u / u₀)` of the logarithm is holomorphic near
`u₀`, and `logInv` of it followed by the affine isotopy and the inverse horocyclic coordinates
is a smooth local section `localPoint : ℂ³ → ℍ × ℝ⁴` of the collar lift
(`affineParam_localParam`), so that on the torus coordinates `torusCoordMap` of the cap the
transition is `openCenterMk ∘ localPoint ∘ torusCoordMap` (`transitionRL_capMk`), smooth
(`contMDiffOn_transitionRL`).
-/

open Set Function Manifold Topology Complex

open scoped ContDiff UpperHalfPlane MatrixGroups
open UpperHalfPlane (mobius coe_sl_smul mobius_denom_ne_zero contDiffOn_mobius mobius_im_pos)

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The torus coordinates as a map on `Y` -/

/-- The torus coordinates `χ^{e_k}` of a point of `Y` (zero on the toric divisors). -/
def torusCoordMap : Threefold → Fin 3 → ℂ :=
  Quotient.lift torusCoord fun p q (h : chartInv p = chartInv q) => by
    funext k
    simp only [torusCoord]
    rw [show charValue p = charValue q from congrArg Prod.snd h]

@[simp] theorem torusCoordMap_chart (σ : Tri) (x : Fin 3 → ℂ) :
    torusCoordMap (chart σ x) = torusCoord (σ, x) := rfl

theorem torusCoordMap_torusMk {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) : torusCoordMap (torusMk u) = u := by
  funext k
  show charValue (baseCone, fun i => monomial u (dual baseCone i)) (Pi.single k 1) = u k
  rw [charValue_torusMk hu, monomial_single]

theorem torusMk_torusCoordMap {y : Threefold} (hy : height y ≠ 0) :
    torusMk (torusCoordMap y) = y := by
  induction y using Threefold.ind with
  | h σ x =>
    rw [torusCoordMap_chart]
    exact (chart_eq_torusMk σ ((height_chart_ne_zero_iff σ x).mp hy)).symm

theorem torusCoordMap_ne_zero {y : Threefold} (hy : height y ≠ 0) (k : Fin 3) :
    torusCoordMap y k ≠ 0 := by
  induction y using Threefold.ind with
  | h σ x =>
    rw [torusCoordMap_chart]
    exact torusCoord_ne_zero ((height_chart_ne_zero_iff σ x).mp hy) k

theorem torusCoordMap_two {y : Threefold} (hy : height y ≠ 0) : torusCoordMap y 2 = height y := by
  conv_rhs => rw [← torusMk_torusCoordMap hy]
  rw [height_torusMk (torusCoordMap_ne_zero hy)]

/-- The torus coordinates are smooth on the chart of `σ` where the coordinates do not vanish. -/
theorem contDiffAt_torusCoord (σ : Tri) {x : Fin 3 → ℂ} (hx : ∀ i, x i ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Fin 3 → ℂ => torusCoord (σ, x)) x := by
  have h : ContDiffAt ℂ ∞ (fun x : Fin 3 → ℂ => torusCoord (σ, x)) x := by
    refine contDiffAt_pi.mpr fun k => ?_
    simp only [torusCoord_apply]
    refine contDiffAt_prod fun i _ => ?_
    exact (contDiffAt_zpow_complex _ (Or.inl (hx i)) ∞).comp x (contDiff_apply ℂ ℂ i).contDiffAt
  exact h.restrict_scalars ℝ

theorem contMDiffAt_torusCoordMap {y : Threefold} (hy : height y ≠ 0) :
    ContMDiffAt (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      torusCoordMap y := by
  induction y using Threefold.ind with
  | h σ x =>
    have hx := (height_chart_ne_zero_iff σ x).mp hy
    have h1 : ContMDiffAt (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace)
        ∞ ((fun x : Fin 3 → ℂ => torusCoord (σ, x)) ∘ coordChart σ) (chart σ x) := by
      refine ContMDiffAt.comp (chart σ x) ?_ ((contMDiffOn_coordChart σ).contMDiffAt
        ((chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)))
      rw [coordChart_chart]
      exact (contDiffAt_torusCoord σ hx).contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chart_isOpenEmbedding σ).isOpen_range.mem_nhds (mem_range_self x)]
      with y hy
    obtain ⟨x', rfl⟩ := hy
    simp

/-! ## The local branch of the logarithm and the local section -/

variable (R : ℝ)

/-- The branch `w₀ + log (u / u₀)` of the logarithm near `u₀`, given a logarithm `w₀` of `u₀`. -/
def branch (u₀ w₀ : Fin 3 → ℂ) (u : Fin 3 → ℂ) : Fin 3 → ℂ := fun k => w₀ k + log (u k / u₀ k)

/-- The domain of the branch: `u / u₀` in the slit plane. -/
def branchDom (u₀ : Fin 3 → ℂ) : Set (Fin 3 → ℂ) := {u | ∀ k, u k / u₀ k ∈ slitPlane}

theorem isOpen_branchDom (u₀ : Fin 3 → ℂ) : IsOpen (branchDom u₀) := by
  have : branchDom u₀ = ⋂ k, (fun u : Fin 3 → ℂ => u k / u₀ k) ⁻¹' slitPlane := by
    ext u; simp [branchDom]
  rw [this]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_slitPlane.preimage ((continuous_apply k).div_const _)

theorem self_mem_branchDom {u₀ : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) : u₀ ∈ branchDom u₀ :=
  fun k => by rw [div_self (hu₀ k)]; exact one_mem_slitPlane

theorem exp_branch {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) (hu : ∀ k, u k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (k : Fin 3) : exp (branch u₀ w₀ u k) = u k := by
  simp only [branch, exp_add, hw₀, exp_log (div_ne_zero (hu k) (hu₀ k))]
  exact mul_div_cancel₀ _ (hu₀ k)

theorem branch_two_re {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) (hu : ∀ k, u k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) : (branch u₀ w₀ u 2).re = Real.log ‖u 2‖ := by
  have h0 : (w₀ 2).re = Real.log ‖u₀ 2‖ := by
    rw [← hw₀ 2, norm_exp, Real.log_exp]
  simp only [branch, add_re, h0, log_re, norm_div]
  rw [Real.log_div (norm_ne_zero_iff.mpr (hu 2)) (norm_ne_zero_iff.mpr (hu₀ 2))]
  ring

theorem contDiffAt_branch {u₀ : Fin 3 → ℂ} (w₀ : Fin 3 → ℂ) {u : Fin 3 → ℂ}
    (hu : u ∈ branchDom u₀) : ContDiffAt ℝ ∞ (branch u₀ w₀) u := by
  have h : ContDiffAt ℂ ∞ (branch u₀ w₀) u := by
    refine contDiffAt_pi.mpr fun k => ?_
    refine contDiffAt_const.add ?_
    exact (Complex.contDiffAt_log (hu k)).comp u ((contDiff_apply ℂ ℂ k).div_const _).contDiffAt
  exact h.restrict_scalars ℝ

/-- The parameters `(x, s, r)` with `affineParam (x, s, r) = u` near `u₀`. -/
def localParam (u₀ w₀ : Fin 3 → ℂ) (u : Fin 3 → ℂ) : (Fin 4 → ℝ) × ℝ × ℝ :=
  ((logInv (branch u₀ w₀ u)).1 - isotopy (logInv (branch u₀ w₀ u)).2.1,
    (logInv (branch u₀ w₀ u)).2.1, (logInv (branch u₀ w₀ u)).2.2)

theorem localParam_radius (u₀ w₀ u : Fin 3 → ℂ) :
    (localParam u₀ w₀ u).2.2 = Real.exp (branch u₀ w₀ u 2).re := rfl

theorem localParam_radius_eq {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) (hu : ∀ k, u k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) : (localParam u₀ w₀ u).2.2 = ‖u 2‖ := by
  rw [localParam_radius, branch_two_re hu₀ hu hw₀, Real.exp_log (norm_pos_iff.mpr (hu 2))]

/-- `localParam` is a local section of `affineParam`. -/
theorem affineParam_localParam {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) (hu : ∀ k, u k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu2 : ‖u 2‖ < 1) :
    affineParam (localParam u₀ w₀ u) = u := by
  have hre : (branch u₀ w₀ u 2).re < 0 := by
    rw [branch_two_re hu₀ hu hw₀]
    exact Real.log_neg (norm_pos_iff.mpr (hu 2)) hu2
  simp only [affineParam, localParam, sub_add_cancel]
  funext k
  show exp (logParam (logInv (branch u₀ w₀ u)) k) = u k
  rw [logParam_logInv hre]
  exact exp_branch hu₀ hu hw₀ k

/-- The logarithmic inverse is smooth where `Re w₂ ≠ 0`. -/
theorem contDiffAt_logInv {w : Fin 3 → ℂ} (hw : (w 2).re ≠ 0) : ContDiffAt ℝ ∞ logInv w := by
  have hre : ∀ k, ContDiffAt ℝ ∞ (fun w : Fin 3 → ℂ => (w k).re) w := fun k =>
    (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)).contDiffAt
  have him : ∀ k, ContDiffAt ℝ ∞ (fun w : Fin 3 → ℂ => (w k).im) w := fun k =>
    (Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)).contDiffAt
  have hq : ∀ k, ContDiffAt ℝ ∞ (fun w : Fin 3 → ℂ => (w k).re / (w 2).re) w := fun k =>
    (hre k).div (hre 2) hw
  have hq' : ContDiffAt ℝ ∞ (fun w : Fin 3 → ℂ => -(w 0).re / (w 2).re) w :=
    (hre 0).neg.div (hre 2) hw
  unfold logInv
  refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
  · refine contDiffAt_pi.mpr fun i => ?_
    fin_cases i
    · simpa using hq 1
    · simpa using hq'
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact ((him 0).add (hq'.mul (him 2))).div_const _
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact ((him 1).sub ((hq 1).mul (him 2))).div_const _
  · exact (him 2).div_const _
  · exact Real.contDiff_exp.contDiffAt.comp w (hre 2)

theorem contDiffAt_localParam {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0) (hu : ∀ k, u k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu2 : ‖u 2‖ < 1) (hdom : u ∈ branchDom u₀) :
    ContDiffAt ℝ ∞ (localParam u₀ w₀) u := by
  have hre : (branch u₀ w₀ u 2).re ≠ 0 := by
    rw [branch_two_re hu₀ hu hw₀]
    exact (Real.log_neg (norm_pos_iff.mpr (hu 2)) hu2).ne
  have hb := contDiffAt_branch w₀ hdom
  have hl : ContDiffAt ℝ ∞ (fun u => logInv (branch u₀ w₀ u)) u :=
    (contDiffAt_logInv hre).comp u hb
  have hx : ContDiffAt ℝ ∞ (fun u => (logInv (branch u₀ w₀ u)).1) u := contDiffAt_fst.comp u hl
  have hs : ContDiffAt ℝ ∞ (fun u => (logInv (branch u₀ w₀ u)).2.1) u :=
    contDiffAt_fst.comp u (contDiffAt_snd.comp u hl)
  have hr : ContDiffAt ℝ ∞ (fun u => (logInv (branch u₀ w₀ u)).2.2) u :=
    contDiffAt_snd.comp u (contDiffAt_snd.comp u hl)
  have hi : ContDiffAt ℝ ∞ (fun u => isotopy (logInv (branch u₀ w₀ u)).2.1) u :=
    contDiff_isotopy.contDiffAt.comp u hs
  exact ContDiffAt.prodMk (hx.sub hi) (ContDiffAt.prodMk hs hr)

/-! ## The local section of the collar lift -/

/-- A horoball point from parameters `(s, r)` with `0 < r < 1`, or a default point. -/
def horoPointOf (hR : 0 < R) (s r : ℝ) : ℍ :=
  if h : 0 < r ∧ r < 1 then horoPoint R hR s ⟨r, h.1, h.2⟩ else UpperHalfPlane.I

theorem horoPointOf_of_mem (hR : 0 < R) (s : ℝ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    horoPointOf R hR s r = horoPoint R hR s ⟨r, h0, h1⟩ := by
  simp [horoPointOf, h0, h1]

/-- The local section `ℂ³ → ℍ × ℝ⁴` of the collar lift near `u₀`. -/
def localPoint (hR : 0 < R) (u₀ w₀ : Fin 3 → ℂ) (u : Fin 3 → ℂ) : Total 4 :=
  (horoPointOf R hR (localParam u₀ w₀ u).2.1 (localParam u₀ w₀ u).2.2, (localParam u₀ w₀ u).1)

theorem coe_cuspCoord_symm (z : ℍ) : (cuspCoord.symm z : ℂ) = mobius cuspCoordMat⁻¹ z := by
  show (((slToHomeo cuspCoordMat)⁻¹ : ℍ ≃ₜ ℍ) z : ℂ) = _
  rw [← map_inv, slToHomeo_apply, coe_sl_smul]

theorem coe_horoPoint (hR : 0 < R) (s : ℝ) (t : Collar) :
    (horoPoint R hR s t : ℂ) =
      mobius cuspCoordMat⁻¹ (((s / 2 : ℝ) : ℂ) + ((R / t : ℝ) : ℂ) * I) := by
  rw [horoPoint, coe_cuspCoord_symm]

/-- The chart representation of the local section. -/
def localChart (u₀ w₀ : Fin 3 → ℂ) (u : Fin 3 → ℂ) : ModelSpace :=
  tripleEquiv (mobius cuspCoordMat⁻¹ ((((localParam u₀ w₀ u).2.1 / 2 : ℝ) : ℂ) +
    ((R / (localParam u₀ w₀ u).2.2 : ℝ) : ℂ) * I), fibreEquiv (localParam u₀ w₀ u).1)

theorem totalChart_localPoint (hR : 0 < R) (u₀ w₀ : Fin 3 → ℂ) {u : Fin 3 → ℂ}
    (h0 : 0 < (localParam u₀ w₀ u).2.2) (h1 : (localParam u₀ w₀ u).2.2 < 1) :
    totalChart (localPoint R hR u₀ w₀ u) = localChart R u₀ w₀ u := by
  simp only [totalChart, localPoint, localChart, horoPointOf_of_mem R hR _ h0 h1, coe_horoPoint]

theorem contDiffAt_localChart {u₀ w₀ u : Fin 3 → ℂ} (hR : 0 < R) (hu₀ : ∀ k, u₀ k ≠ 0)
    (hu : ∀ k, u k ≠ 0) (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu2 : ‖u 2‖ < 1)
    (hdom : u ∈ branchDom u₀) : ContDiffAt ℝ ∞ (localChart R u₀ w₀) u := by
  have hp := contDiffAt_localParam hu₀ hu hw₀ hu2 hdom
  have hs : ContDiffAt ℝ ∞ (fun u => (localParam u₀ w₀ u).2.1) u :=
    contDiffAt_fst.comp u (contDiffAt_snd.comp u hp)
  have hr : ContDiffAt ℝ ∞ (fun u => (localParam u₀ w₀ u).2.2) u :=
    contDiffAt_snd.comp u (contDiffAt_snd.comp u hp)
  have hr0 : (localParam u₀ w₀ u).2.2 ≠ 0 := by
    rw [localParam_radius_eq hu₀ hu hw₀]
    exact (norm_pos_iff.mpr (hu 2)).ne'
  have harg : ContDiffAt ℝ ∞ (fun u => (((localParam u₀ w₀ u).2.1 / 2 : ℝ) : ℂ) +
      ((R / (localParam u₀ w₀ u).2.2 : ℝ) : ℂ) * I) u := by
    refine ContDiffAt.add ?_ (ContDiffAt.mul ?_ contDiffAt_const)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp u (hs.div_const _)
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp u (contDiffAt_const.div hr hr0)
  have him : 0 < ((((localParam u₀ w₀ u).2.1 / 2 : ℝ) : ℂ) +
      ((R / (localParam u₀ w₀ u).2.2 : ℝ) : ℂ) * I).im := by
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    rw [localParam_radius_eq hu₀ hu hw₀]
    exact div_pos hR (norm_pos_iff.mpr (hu 2))
  refine tripleEquiv.contDiff.contDiffAt.comp u (ContDiffAt.prodMk ?_ ?_)
  · refine ((contDiffOn_mobius cuspCoordMat⁻¹).contDiffAt ?_).comp u harg
    exact (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him
  · exact fibreEquiv.contDiff.contDiffAt.comp u (contDiffAt_fst.comp u hp)

/-- The good set near `u₀`: nonvanishing coordinates, height below one, in the branch domain. -/
def goodSet (u₀ : Fin 3 → ℂ) : Set (Fin 3 → ℂ) :=
  {u | (∀ k, u k ≠ 0) ∧ ‖u 2‖ < 1} ∩ branchDom u₀

theorem isOpen_goodSet (u₀ : Fin 3 → ℂ) : IsOpen (goodSet u₀) := by
  have h1 : IsOpen {u : Fin 3 → ℂ | ∀ k, u k ≠ 0} := by
    have : {u : Fin 3 → ℂ | ∀ k, u k ≠ 0} = ⋂ k, (fun u : Fin 3 → ℂ => u k) ⁻¹' {0}ᶜ := by
      ext u; simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_compl_singleton.preimage (continuous_apply k)
  have h2 : IsOpen {u : Fin 3 → ℂ | ‖u 2‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const
  show IsOpen (({u : Fin 3 → ℂ | ∀ k, u k ≠ 0} ∩ {u : Fin 3 → ℂ | ‖u 2‖ < 1}) ∩ branchDom u₀)
  exact (h1.inter h2).inter (isOpen_branchDom u₀)

theorem contMDiffAt_localPoint (hR : 0 < R) {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu : u ∈ goodSet u₀) :
    ContMDiffAt (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (localPoint R hR u₀ w₀) u := by
  rw [contMDiffAt_into_total_iff]
  have h := (contDiffAt_localChart R hR hu₀ hu.1.1 hw₀ hu.1.2 hu.2).contMDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_goodSet u₀).mem_nhds hu] with v hv
  have h0 : 0 < (localParam u₀ w₀ v).2.2 := by
    rw [localParam_radius_eq hu₀ hv.1.1 hw₀]; exact norm_pos_iff.mpr (hv.1.1 2)
  have h1 : (localParam u₀ w₀ v).2.2 < 1 := by
    rw [localParam_radius_eq hu₀ hv.1.1 hw₀]; exact hv.1.2
  exact totalChart_localPoint R hR u₀ w₀ h0 h1

/-! ## The local section inverts the collar lift -/

theorem localPoint_mem_horoball (hR : 0 < R) {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu : u ∈ goodSet u₀) :
    (localPoint R hR u₀ w₀ u).1 ∈ horoball R := by
  have h0 : 0 < (localParam u₀ w₀ u).2.2 := by
    rw [localParam_radius_eq hu₀ hu.1.1 hw₀]; exact norm_pos_iff.mpr (hu.1.1 2)
  have h1 : (localParam u₀ w₀ u).2.2 < 1 := by
    rw [localParam_radius_eq hu₀ hu.1.1 hw₀]; exact hu.1.2
  show horoPointOf R hR _ _ ∈ horoball R
  rw [horoPointOf_of_mem R hR _ h0 h1]
  exact horoPoint_mem_horoball R hR _ _

/-- The collar lift of the local section of `u` is the torus point `torusMk u`. -/
theorem collarLiftHoro_localPoint (hR : 0 < R) {u₀ w₀ u : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hu : u ∈ goodSet u₀) :
    (collarLiftHoro R hR ⟨localPoint R hR u₀ w₀ u, localPoint_mem_horoball R hR hu₀ hw₀ hu⟩).1 =
      torusMk u := by
  have h0 : 0 < (localParam u₀ w₀ u).2.2 := by
    rw [localParam_radius_eq hu₀ hu.1.1 hw₀]; exact norm_pos_iff.mpr (hu.1.1 2)
  have h1 : (localParam u₀ w₀ u).2.2 < 1 := by
    rw [localParam_radius_eq hu₀ hu.1.1 hw₀]; exact hu.1.2
  have hpt : (⟨localPoint R hR u₀ w₀ u, localPoint_mem_horoball R hR hu₀ hw₀ hu⟩ : HoroTotal R) =
      horoCoordInv R hR (((localParam u₀ w₀ u).1, (localParam u₀ w₀ u).2.1),
        ⟨(localParam u₀ w₀ u).2.2, h0, h1⟩) := by
    apply Subtype.ext
    simp only [localPoint, horoCoordInv, horoPointOf_of_mem R hR _ h0 h1]
  rw [hpt]
  show (collarTube _ _ _).1 = _
  rw [collarTube_val]
  have hc : horoCoord R hR (horoCoordInv R hR (((localParam u₀ w₀ u).1, (localParam u₀ w₀ u).2.1),
      ⟨(localParam u₀ w₀ u).2.2, h0, h1⟩)) =
      (((localParam u₀ w₀ u).1, (localParam u₀ w₀ u).2.1), ⟨(localParam u₀ w₀ u).2.2, h0, h1⟩) :=
    horoCoordFun_horoCoordInv R hR _
  simp only [hc]
  rw [affineParam_localParam hu₀ hu.1.1 hw₀ hu.1.2]

variable (hR : 1 / 2 ≤ R)

/-- The torus part of the tube. -/
def torusTube : Set Tube := {y | height y.1 ≠ 0}

theorem isOpen_torusTube : IsOpen torusTube :=
  isOpen_compl_singleton.preimage (continuous_height.comp continuous_subtype_val)

theorem range_shearedCollar_zero :
    range ((toricCuspData R hR).toCuspCapData.shearedCollar 0) = capMk '' torusTube := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rw [shearedCollar_zero]
    obtain ⟨y, hy⟩ := capMk_surjective (collar q)
    refine ⟨y, ?_, hy⟩
    show height y.1 ≠ 0
    have := capHeight_collar_ne_zero q
    rwa [← hy] at this
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨q, hq⟩ := exists_collar_eq (p := capMk y) hy
    exact ⟨q, by rw [shearedCollar_zero]; exact hq⟩

/-- The inverse transition on the torus part, through the local section. -/
theorem transitionRL_capMk {y : Tube} {u₀ w₀ : Fin 3 → ℂ} (hu₀ : ∀ k, u₀ k ≠ 0)
    (hw₀ : ∀ k, exp (w₀ k) = u₀ k) (hy : height y.1 ≠ 0)
    (hu : torusCoordMap y.1 ∈ goodSet u₀) :
    Glue.transitionRL ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0)
      (toricCuspData R hR).toCuspCapData.cuspEnd (capMk y) =
      openCenterMk (localPoint R (lt_of_lt_of_le one_half_pos hR) u₀ w₀ (torusCoordMap y.1)) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  set p : HoroTotal R := ⟨localPoint R hR0 u₀ w₀ (torusCoordMap y.1),
    localPoint_mem_horoball R hR0 hu₀ hw₀ hu⟩ with hp
  have hy' : y = collarLiftHoro R hR0 p := by
    apply Subtype.ext
    rw [hp, collarLiftHoro_localPoint R hR0 hu₀ hw₀ hu, torusMk_torusCoordMap hy]
  have key : capMk y = collar (cuspEndHomeo R hR0 (cuspEndMk R p)) := by
    rw [hy', capMk_collarLiftHoro]; rfl
  rw [key]
  have h2 : Glue.transitionRL ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0)
      (toricCuspData R hR).toCuspCapData.cuspEnd
      ((toricCuspData R hR).toCuspCapData.shearedCollar 0 (cuspEndHomeo R hR0 (cuspEndMk R p))) =
      openCenterMk p.1 := by
    simp only [Glue.transitionRL, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact cuspEnd_cuspEndHomeo R hR0 p
  exact (congrArg (Glue.transitionRL
    ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0)
    (toricCuspData R hR).toCuspCapData.cuspEnd)
    (shearedCollar_zero (toricCuspData R hR) _)).symm.trans h2

/-- **The inverse transition is smooth on the collar.** -/
theorem contMDiffOn_transitionRL :
    ContMDiffOn (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (Glue.transitionRL ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0)
        (toricCuspData R hR).toCuspCapData.cuspEnd)
      (range ((toricCuspData R hR).toCuspCapData.shearedCollar 0)) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  refine CoveringQuotient.contMDiffOn_of_comp_of_image isQuotientCoveringMap_capMk
    (modelWithCornersSelf ℝ ModelSpace) ∞ contMDiff_tube_smul
    ((toricCuspData R hR).toCuspCapData.shearedCollar_isOpenEmbedding 0).isOpen_range
    isOpen_torusTube (range_shearedCollar_zero R hR).symm ?_
  intro y₀ hy₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  -- the logarithm of the torus coordinates of `y₀`
  obtain ⟨u₀, hu₀, hu₀y⟩ := exists_torusMk_of_height_ne_zero hy₀
  have hu₀2 : ‖u₀ 2‖ < 1 := by
    have h : ‖height y₀.1‖ < 1 := y₀.2
    rwa [← hu₀y, height_torusMk hu₀] at h
  obtain ⟨⟨x₀, s₀, r₀⟩, _, _, hp₀⟩ := exists_affineParam_eq hu₀ hu₀2
  set w₀ : Fin 3 → ℂ := logParam (x₀ + isotopy s₀, s₀, r₀) with hw₀def
  have hw₀ : ∀ k, exp (w₀ k) = u₀ k := fun k => by
    rw [← hp₀]; rfl
  have hu₀good : torusCoordMap y₀.1 ∈ goodSet u₀ := by
    rw [← hu₀y, torusCoordMap_torusMk hu₀]
    exact ⟨⟨hu₀, hu₀2⟩, self_mem_branchDom hu₀⟩
  -- smoothness of `openCenterMk ∘ localPoint ∘ torusCoordMap ∘ val` at `y₀`
  have hval : ContMDiffAt (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace)
      ∞ (fun y : Tube => torusCoordMap y.1) y₀ :=
    (contMDiffAt_torusCoordMap hy₀).comp y₀ contMDiff_tube_val.contMDiffAt
  have hloc := (contMDiffAt_localPoint R hR0 hu₀ hw₀ hu₀good).comp y₀ hval
  have h := contMDiff_openCenterMk.contMDiffAt.comp y₀ hloc
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_torusTube.mem_nhds hy₀,
    hval.continuousAt.preimage_mem_nhds ((isOpen_goodSet u₀).mem_nhds hu₀good)] with y hy hyg
  exact transitionRL_capMk R hR hu₀ hw₀ hy hyg

end Center.Native.ToricCap

end
