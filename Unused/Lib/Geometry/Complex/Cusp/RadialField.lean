/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Lib.Geometry.Complex.Cusp.Filling
import Lib.Geometry.Manifold.Flow.SmoothDependence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Lib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Unused radial vector fields near a reduced normal-crossing fibre

Radial fields for the height `h` near its zero fibre: the radial change `radialChange F` of a
complex number, normal-coordinate radial fields and their derivatives, a proper small sublevel,
uniform local fields on a finite cover, convex gluing of sections on an open submanifold, and
`uniform_radial_field` (a smooth field on `0 < ‖h‖ < δ` with `dh(V) = h/‖h‖` and
`‖V‖ ≤ C ‖h‖^(1/d-1)`).  Proved towards a radial lift that was retired before it was finished;
nothing uses it.  Moved here verbatim.
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff
open scoped BigOperators
namespace ComplexGeometry.CuspFilling
universe u

def radialChange (F : ℝ → ℝ) (q : ℂ) : ℂ := if q=0 then 0 else (F ‖q‖/‖q‖ : ℝ)*q

private theorem radialChange_zero (F : ℝ → ℝ) : radialChange F 0 = 0 := by
  simp [radialChange]

private theorem norm_radialChange (F : ℝ → ℝ) {q : ℂ} (hq : q ≠ 0)
    (hF : 0 ≤ F ‖q‖) : ‖radialChange F q‖ = F ‖q‖ := by
  rw [radialChange, if_neg hq, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hF (norm_nonneg q))]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hq)

private theorem radialChange_comp (F G : ℝ → ℝ) {q : ℂ} (hq : q ≠ 0)
    (hF : 0 < F ‖q‖) (hGF : G (F ‖q‖) = ‖q‖) :
    radialChange G (radialChange F q) = q := by
  have hn := norm_radialChange F hq hF.le
  have hne : radialChange F q ≠ 0 := norm_pos_iff.mp (hn ▸ hF)
  rw [radialChange, if_neg hne, hn, hGF, radialChange, if_neg hq,
    ← mul_assoc, ← Complex.ofReal_mul]
  have he : ‖q‖ / F ‖q‖ * (F ‖q‖ / ‖q‖) = 1 := by
    field_simp
  rw [he, Complex.ofReal_one, one_mul]

private theorem continuousAt_radialChange (F : ℝ → ℝ) {q : ℂ} (hq : q ≠ 0)
    (hF : ContinuousAt F ‖q‖) : ContinuousAt (radialChange F) q := by
  have hc : ContinuousAt (fun z : ℂ => (F ‖z‖ / ‖z‖ : ℝ) * z) q :=
    ((Complex.continuous_ofReal.continuousAt.comp
      ((hF.comp continuous_norm.continuousAt).div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hq))).mul continuous_id.continuousAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hq] with z hz
  simp [radialChange, hz]

private theorem radialChange_norm_le (F : ℝ → ℝ) {q : ℂ}
    (hF : 0 ≤ F ‖q‖) (hle : F ‖q‖ ≤ ‖q‖) : ‖radialChange F q‖ ≤ ‖q‖ := by
  by_cases hq : q = 0
  · simp [hq, radialChange_zero]
  · exact (norm_radialChange F hq hF).le.trans hle

private def modelRadialVector {d : ℕ} (S : Finset (Fin d)) (i : Fin d)
    (z : Fin d → ℂ) : Fin d → ℂ :=
  Pi.single i (z i / (‖∏ j ∈ S, z j‖ : ℂ))

private theorem modelRadialVector_deriv {d : ℕ} (S : Finset (Fin d))
    (i : Fin d) (hi : i ∈ S) (z : Fin d → ℂ) :
    fderiv ℝ (fun w : Fin d → ℂ => ∏ j ∈ S, w j) z (modelRadialVector S i z) =
      (∏ j ∈ S, z j) / (‖∏ j ∈ S, z j‖ : ℂ) := by
  rw [hasFDerivAt_finsetProd.fderiv]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, modelRadialVector, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, ← mul_div_assoc, Finset.prod_erase_mul _ _ hi]
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · exact fun hn => (hn hi).elim

private theorem norm_modelRadialVector {d : ℕ} (S : Finset (Fin d))
    (i : Fin d) (z : Fin d → ℂ) :
    ‖modelRadialVector S i z‖ = ‖z i‖ / ‖∏ j ∈ S, z j‖ := by
  simp [modelRadialVector, Pi.norm_single]

private theorem contDiffOn_modelRadialVector {d : ℕ} (S : Finset (Fin d)) (i : Fin d) :
    ContDiffOn ℝ ∞ (modelRadialVector S i) {z | ∏ j ∈ S, z j ≠ 0} := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  unfold modelRadialVector
  apply (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℂ) i).contDiff.contDiffAt.comp
  have hp : ContDiffAt ℝ ∞ (fun z : Fin d → ℂ => ∏ j ∈ S, z j) z := by fun_prop
  have hv : ContDiffAt ℝ ∞ (fun z : Fin d → ℂ => z i) z := by fun_prop
  convert ((hp.norm ℂ hz).inv (norm_ne_zero_iff.mpr hz)).smul hv using 1
  ext w
  simp [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem exists_small_coordinate {d : ℕ} (S : Finset (Fin d))
    (hS : S.Nonempty) (z : Fin d → ℂ) (hz : ∏ j ∈ S, z j ≠ 0) :
    ∃ i ∈ S, ‖z i‖ ≤ ‖∏ j ∈ S, z j‖ ^ (S.card : ℝ)⁻¹ := by
  by_contra! hn
  have hr : 0 < ‖∏ j ∈ S, z j‖ := norm_pos_iff.mpr hz
  have hp := Finset.prod_lt_prod_of_nonempty
    (s := S) (f := fun _ => ‖∏ j ∈ S, z j‖ ^ (S.card : ℝ)⁻¹)
    (g := fun i => ‖z i‖) (fun _ _ => Real.rpow_pos_of_pos hr _) hn hS
  rw [Finset.prod_const, Real.rpow_inv_natCast_pow hr.le (Finset.card_ne_zero.mpr hS),
    ← norm_prod] at hp
  exact lt_irrefl _ hp

private theorem modelRadialVector_bound {d : ℕ} (S : Finset (Fin d))
    (hS : S.Nonempty) (z : Fin d → ℂ) (hz : ∏ j ∈ S, z j ≠ 0)
    (hsmall : ‖∏ j ∈ S, z j‖ ≤ 1) :
    ∃ i ∈ S, ‖modelRadialVector S i z‖ ≤
      ‖∏ j ∈ S, z j‖ ^ ((d : ℝ)⁻¹ - 1) := by
  obtain ⟨i, hi, hzi⟩ := exists_small_coordinate S hS z hz
  have hr : 0 < ‖∏ j ∈ S, z j‖ := norm_pos_iff.mpr hz
  have hcard : (S.card : ℝ) ≤ d := by
    exact_mod_cast (show S.card ≤ d by simpa using S.card_le_univ)
  have hk : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hexp : (d : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ := inv_anti₀ hk hcard
  refine ⟨i, hi, ?_⟩
  rw [norm_modelRadialVector, Real.rpow_sub hr, Real.rpow_one]
  exact div_le_div_of_nonneg_right (hzi.trans
    (Real.rpow_le_rpow_of_exponent_ge hr hsmall hexp)) hr.le

private theorem continuousOn_of_radial_bound {X : Type u} [PseudoMetricSpace X]
    {h : X → ℂ} (hh : Continuous h) {S : Set X} {f : X → X}
    (hf : ContinuousOn f {x | h x ≠ 0})
    (hfix : ∀ x ∈ S, h x = 0 → f x = x)
    (C α : ℝ) (hα : 0 < α)
    (hbound : ∀ x ∈ S, dist (f x) x ≤ C * ‖h x‖ ^ α) : ContinuousOn f S := by
  intro x hx
  by_cases hz : h x = 0
  · rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero, hfix x hx hz]
    have hlim : Filter.Tendsto (fun y => C * ‖h y‖ ^ α + dist y x)
        (nhdsWithin x S) (nhds 0) := by
      have hc : ContinuousAt (fun y => C * ‖h y‖ ^ α + dist y x) x :=
        (continuousAt_const.mul (hh.continuousAt.norm.rpow_const (Or.inr hα.le))).add
          (continuousAt_id.dist continuousAt_const)
      simpa [hz, Real.zero_rpow hα.ne'] using hc.continuousWithinAt.tendsto (s := S)
    refine squeeze_zero' (Filter.Eventually.of_forall fun y => dist_nonneg)
      (Filter.mem_of_superset self_mem_nhdsWithin fun y hy => ?_) hlim
    exact (dist_triangle (f y) y x).trans (add_le_add (hbound y hy) le_rfl)
  · exact ((hf x hz).continuousAt
      ((isOpen_ne_fun hh continuous_const).mem_nhds hz)).continuousWithinAt

private theorem proper_small_sublevel {X : Type u} [TopologicalSpace X]
    {a : ℝ} (ha : 0 < a) (h : X → ℂ) (hb : ∀ x, ‖h x‖ < a)
    (hp : IsProperMap (fun x => (⟨h x, mem_ball_zero_iff.mpr (hb x)⟩ :
      Metric.ball (0 : ℂ) a)))
    {U : Set X} (hU : IsOpen U) (hzero : {x | h x = 0} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < a ∧ {x | ‖h x‖ < δ} ⊆ U := by
  let f : X → Metric.ball (0 : ℂ) a := fun x => ⟨h x, mem_ball_zero_iff.mpr (hb x)⟩
  let z : Metric.ball (0 : ℂ) a := ⟨0, Metric.mem_ball_self ha⟩
  have hV : IsOpen (Set.kernImage f U) := isClosedMap_iff_kernImage.mp hp.isClosedMap hU
  have hz : z ∈ Set.kernImage f U := by
    intro x hx
    apply hzero
    exact congrArg Subtype.val hx
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hz)
  refine ⟨min ε (a / 2), lt_min hε (half_pos ha), (min_le_right _ _).trans_lt
    (half_lt_self ha), ?_⟩
  intro x hx
  have hfx : f x ∈ Metric.ball z ε := by
    change dist (h x) 0 < ε
    simpa only [dist_zero_right] using hx.trans_le (min_le_left ε (a / 2))
  exact he hfx rfl

private theorem radial_speed_integral {d : ℕ} (hd : 0 < d)
    {l r C : ℝ} (hl : 0 ≤ l) (hC : 0 ≤ C) :
    (∫ s in l..r, C * s ^ ((d : ℝ)⁻¹ - 1)) ≤ (d : ℝ) * C * r ^ (d : ℝ)⁻¹ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : -1 < (d : ℝ)⁻¹ - 1 := by linarith [inv_pos.mpr hd']
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl he), sub_add_cancel,
    div_eq_mul_inv, inv_inv]
  nlinarith [mul_nonneg (mul_nonneg hd'.le hC) (Real.rpow_nonneg hl (d : ℝ)⁻¹)]

private theorem norm_map_single_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : (Fin d → ℂ) →L[ℝ] E) (i : Fin d) (z : ℂ) :
    ‖L (Pi.single i z)‖ ≤ ‖z‖ * (‖L (Pi.single i 1)‖ + ‖L (Pi.single i Complex.I)‖) := by
  have he : Pi.single i z = z.re • (Pi.single i 1 : Fin d → ℂ) +
      z.im • (Pi.single i Complex.I : Fin d → ℂ) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
        mul_one, Complex.re_add_im]
    · simp [Pi.single_eq_of_ne hj]
  rw [he, map_add, map_smul, map_smul]
  calc
    ‖z.re • L (Pi.single i 1) + z.im • L (Pi.single i Complex.I)‖ ≤
        ‖z.re • L (Pi.single i 1)‖ + ‖z.im • L (Pi.single i Complex.I)‖ := norm_add_le _ _
    _ = |z.re| * ‖L (Pi.single i 1)‖ + |z.im| * ‖L (Pi.single i Complex.I)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖z‖ * ‖L (Pi.single i 1)‖ + ‖z‖ * ‖L (Pi.single i Complex.I)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))
    _ = _ := (mul_add _ _ _).symm

section ChartField

variable {d : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
private theorem chart_deriv_invertible
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    {x : X} (hx : x ∈ e.source) :
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x).IsInvertible := by
  have he : e.toOpenPartialHomeomorph.MDifferentiable
      𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
    ⟨e.contMDiffOn.mdifferentiableOn (by simp),
      e.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  exact ⟨he.mfderiv hx, rfl⟩

private def chartRadialField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (S : Finset (Fin d)) (i : Fin d) : (x : X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  VectorField.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (modelRadialVector S i)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
private theorem mfderiv_chartRadialField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (S : Finset (Fin d)) (i : Fin d) {x : X} (hx : x ∈ e.source) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x (chartRadialField e S i x) =
      modelRadialVector S i (e x) := by
  obtain ⟨L, hL⟩ := chart_deriv_invertible e hx
  change mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x
    ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x).inverse
      (modelRadialVector S i (e x))) = _
  rw [← hL, ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

private theorem smooth_chartRadialField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (S : Finset (Fin d)) (i : Fin d) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
      (fun x => (⟨x, chartRadialField e S i x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      {x | x ∈ e.source ∧ ∏ j ∈ S, e x j ≠ 0} := by
  intro x hx
  have hc := (e.contMDiffOn x hx.1).contMDiffAt (e.open_source.mem_nhds hx.1)
  have hW : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
      (fun z => (⟨z, modelRadialVector S i z⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) (e x) := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact (contDiffOn_modelRadialVector S i (e x) hx.2).contDiffAt
      ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds hx.2)
  have hp := ContMDiffWithinAt.mpullback_vectorField_preimage
    (hW.contMDiffWithinAt (s := Set.univ)) hc
    (chart_deriv_invertible e hx.1) (by simp)
  rw [Set.preimage_univ, contMDiffWithinAt_univ] at hp
  exact hp.contMDiffWithinAt

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
private theorem height_chartRadialField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (S : Finset (Fin d)) (i : Fin d) (hi : i ∈ S)
    (h : X → ℂ) (heq : ∀ x ∈ e.source, h x = ∏ j ∈ S, e x j)
    {x : X} (hx : x ∈ e.source) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h x (chartRadialField e S i x) =
      h x / (‖h x‖ : ℂ) := by
  have he := ((e.contMDiffOn x hx).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hP : DifferentiableAt ℝ (fun w : Fin d → ℂ => ∏ j ∈ S, w j) (e x) := by fun_prop
  have hchain := hP.hasFDerivAt.hasMFDerivAt.comp x he.hasMFDerivAt
  have hh := hchain.congr_of_eventuallyEq (by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact heq y hy)
  rw [hh.mfderiv]
  change fderiv ℝ (fun w : Fin d → ℂ => ∏ j ∈ S, w j) (e x)
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x (chartRadialField e S i x)) = _
  rw [mfderiv_chartRadialField e S i hx, modelRadialVector_deriv S i hi, heq x hx]

private def chartConstantField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (v : Fin d → ℂ) : (x : X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  VectorField.mpullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (fun _ => v)

private theorem smooth_chartConstantField
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (v : Fin d → ℂ) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
      (fun x => (⟨x, chartConstantField e v x⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      e.source := by
  intro x hx
  have hc := (e.contMDiffOn x hx).contMDiffAt (e.open_source.mem_nhds hx)
  have hW : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
      (fun z => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ))) (e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hp := ContMDiffWithinAt.mpullback_vectorField_preimage
    (hW.contMDiffWithinAt (s := Set.univ)) hc (chart_deriv_invertible e hx) (by simp)
  rw [Set.preimage_univ, contMDiffWithinAt_univ] at hp
  exact hp.contMDiffWithinAt

open scoped Bundle in
private theorem continuous_norm_chartConstantField
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (v : Fin d → ℂ) :
    let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      ⟨G.toRiemannianMetric⟩
    ContinuousOn (fun x => ‖chartConstantField e v x‖) e.source := by
  let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Fin d → ℂ)
      (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hc := (smooth_chartConstantField e v).continuousOn
  have hi := hc.inner_bundle hc
  simpa only [← norm_eq_sqrt_real_inner] using hi.sqrt

open scoped Bundle in
private theorem chartRadialField_norm_bound
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x))
    (e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞)
    (x₀ : X) (hx₀ : x₀ ∈ e.source) :
    letI : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      ⟨G.toRiemannianMetric⟩
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧
      ∀ x ∈ U, ∀ S : Finset (Fin d), ∀ i : Fin d,
        ‖chartRadialField e S i x‖ ≤ C * (‖e x i‖ / ‖∏ j ∈ S, e x j‖) := by
  let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.toRiemannianMetric⟩
  let B : X → ℝ := fun x => ∑ i : Fin d,
    (‖chartConstantField e (Pi.single i 1) x‖ + ‖chartConstantField e (Pi.single i Complex.I) x‖)
  have hB : ContinuousOn B e.source := continuousOn_finsetSum _ fun i _ =>
    (continuous_norm_chartConstantField G e _).add (continuous_norm_chartConstantField G e _)
  have hB0 : 0 ≤ B x₀ := Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  let C := B x₀ + 1
  let U := e.source ∩ B ⁻¹' Set.Iio C
  have hU : IsOpen U := hB.isOpen_inter_preimage e.open_source isOpen_Iio
  refine ⟨C, by dsimp [C]; linarith, U, hU, ⟨hx₀, by change B x₀ < C; dsimp [C]; linarith⟩,
    Set.inter_subset_left, ?_⟩
  intro x hx S i
  have hi : ‖chartConstantField e (Pi.single i 1) x‖ +
      ‖chartConstantField e (Pi.single i Complex.I) x‖ ≤ C :=
    (Finset.single_le_sum (f := fun j => ‖chartConstantField e (Pi.single j 1) x‖ +
      ‖chartConstantField e (Pi.single j Complex.I) x‖)
      (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ i)).trans (le_of_lt hx.2)
  have hb := norm_map_single_le
    ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e x).inverse) i
    (e x i / (‖∏ j ∈ S, e x j‖ : ℂ))
  change ‖chartRadialField e S i x‖ ≤ ‖e x i / (‖∏ j ∈ S, e x j‖ : ℂ)‖ *
    (‖chartConstantField e (Pi.single i 1) x‖ +
      ‖chartConstantField e (Pi.single i Complex.I) x‖) at hb
  have hnorm : ‖e x i / (‖∏ j ∈ S, e x j‖ : ℂ)‖ =
      ‖e x i‖ / ‖∏ j ∈ S, e x j‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [hnorm] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hi (div_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (mul_comm _ C))

end ChartField

private theorem normal_crossing_smooth_chart {d : ℕ} {X : Type u} [TopologicalSpace X]
    (A : Atlas (Fin d → ℂ) X) (h : X → ℂ) (hcross : NormalCrossings A h)
    (x : X) (hx : h x = 0) :
    letI := A.charts
    ∃ e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞,
      x ∈ e.source ∧ ∃ S : Finset (Fin d), S.Nonempty ∧
        ∀ y ∈ e.source, h y = ∏ j ∈ S, e y j := by
  let := A.charts
  obtain ⟨φ, hxφ, k, hk, hkd, hφ, hφ', -, hprod⟩ := hcross x hx
  let e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞ :=
    { φ.toPartialEquiv with
      open_source := φ.open_source
      open_target := φ.open_target
      contMDiffOn_toFun := fun y hy =>
        (ComplexManifold.contMDiffAt_real_of_holomorphic
          ((hφ y hy).contMDiffAt (φ.open_source.mem_nhds hy))).contMDiffWithinAt
      contMDiffOn_invFun := fun z hz =>
        (ComplexManifold.contMDiffAt_real_of_holomorphic
          ((hφ' z hz).contMDiffAt (φ.open_target.mem_nhds hz))).contMDiffWithinAt }
  refine ⟨e, hxφ, Finset.univ.filter (fun i : Fin d => i.val < k), ?_, hprod⟩
  exact ⟨⟨0, hk.trans_le hkd⟩, by simp [hk]⟩

open scoped Bundle in
private theorem uniform_local_radial_fields {d : ℕ} {X : Type u}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Atlas (Fin d → ℂ) X) (a : ℝ) (ha : 0 < a)
    (h : X → ℂ) (hh : Continuous h) (hb : ∀ x, ‖h x‖ < a)
    (hp : IsProperMap (fun x => (⟨h x, mem_ball_zero_iff.mpr (hb x)⟩ : Metric.ball (0 : ℂ) a)))
    (hcross : NormalCrossings A h) :
    letI := A.charts
    letI := atlas_real_smooth A
    ∀ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
    letI : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      ⟨G.toRiemannianMetric⟩
    ∃ δ C : ℝ, 0 < δ ∧ δ < a ∧ δ < 1 ∧ 0 < C ∧
      ∀ x : X, 0 < ‖h x‖ → ‖h x‖ < δ →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          ∃ V : (y : X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y,
            ContMDiffOn 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
              (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) U ∧
            ∀ y ∈ U, 0 < ‖h y‖ ∧ ‖h y‖ < δ ∧
              mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h y (V y) = h y / (‖h y‖ : ℂ) ∧
              ‖V y‖ ≤ C * ‖h y‖ ^ ((d : ℝ)⁻¹ - 1) := by
  classical
  let := A.charts
  have := atlas_real_smooth A
  intro G
  let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.toRiemannianMetric⟩
  let Z : Set X := {x | h x = 0}
  have hZ : IsCompact Z := by
    have hc := hp.isCompact_preimage
      (isCompact_singleton (x := (⟨0, Metric.mem_ball_self ha⟩ : Metric.ball (0 : ℂ) a)))
    convert hc using 1
    ext x
    simp [Z, Subtype.ext_iff]
  have hcharts : ∀ x : Z,
      ∃ e : PartialDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) X (Fin d → ℂ) ∞,
      ∃ S : Finset (Fin d), S.Nonempty ∧
        (∀ y ∈ e.source, h y = ∏ j ∈ S, e y j) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ U ⊆ e.source ∧
        ∀ y ∈ U, ∀ i : Fin d,
          ‖chartRadialField e S i y‖ ≤ C * (‖e y i‖ / ‖h y‖) := by
    intro x
    obtain ⟨e, hxe, S, hS, heq⟩ := normal_crossing_smooth_chart A h hcross x.val x.property
    obtain ⟨C, hC, U, hU, hxU, hUe, hbound⟩ := chartRadialField_norm_bound G e x.val hxe
    refine ⟨e, S, hS, heq, C, hC, U, hU, hxU, hUe, ?_⟩
    intro y hy i
    simpa only [← heq y (hUe hy)] using hbound y hy S i
  choose e S hS heq c hc U hU hxU hUe hnorm using hcharts
  obtain ⟨s, hs⟩ := hZ.elim_finite_subcover U hU (fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hUnion : IsOpen (⋃ i ∈ s, U i) := isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  obtain ⟨δ₀, hδ₀, hδ₀a, hδ₀U⟩ := proper_small_sublevel ha h hb hp hUnion hs
  let δ := min δ₀ (1 / 2 : ℝ)
  let C := 2 * (1 + ∑ i ∈ s, c i)
  have hsum : 0 ≤ ∑ i ∈ s, c i := Finset.sum_nonneg fun i _ => (hc i).le
  refine ⟨δ, C, lt_min hδ₀ (by norm_num), (min_le_left _ _).trans_lt hδ₀a,
    (min_le_right _ _).trans_lt (by norm_num), by dsimp [C]; positivity, ?_⟩
  intro x hx0 hxδ
  obtain ⟨j, hjs, hxj⟩ := Set.mem_iUnion₂.mp (hδ₀U (hxδ.trans_le (min_le_left _ _)))
  have hxsource := hUe j hxj
  have hprod : ∏ i ∈ S j, e j x i ≠ 0 := by rw [← heq j x hxsource]; exact norm_pos_iff.mp hx0
  obtain ⟨i, hi, hsmall⟩ := exists_small_coordinate (S j) (hS j) (e j x) hprod
  have hcard : ((S j).card : ℝ) ≤ d := by
    exact_mod_cast (show (S j).card ≤ d by simpa using (S j).card_le_univ)
  have hcard0 : (0 : ℝ) < (S j).card := by exact_mod_cast Finset.card_pos.mpr (hS j)
  have hroot : ‖e j x i‖ ≤ ‖h x‖ ^ (d : ℝ)⁻¹ := by
    rw [← heq j x hxsource] at hsmall
    exact hsmall.trans (Real.rpow_le_rpow_of_exponent_ge hx0
      (hxδ.le.trans ((min_le_right δ₀ (1 / 2 : ℝ)).trans (by norm_num)))
      (inv_anti₀ hcard0 hcard))
  let Q : Set X := {y | 0 < ‖h y‖ ∧ ‖h y‖ < δ}
  have hQ : IsOpen Q := (isOpen_lt continuous_const hh.norm).inter (isOpen_lt hh.norm continuous_const)
  let R : Set X := {y | ‖e j y i‖ < 2 * ‖h y‖ ^ (d : ℝ)⁻¹}
  have hR : IsOpen (U j ∩ R) := by
    have hl : ContinuousOn (fun y => ‖e j y i‖) (U j) :=
      ((continuous_apply i).comp_continuousOn ((e j).contMDiffOn.continuousOn.mono (hUe j))).norm
    have hr : Continuous (fun y => 2 * ‖h y‖ ^ (d : ℝ)⁻¹) :=
      continuous_const.mul (hh.norm.rpow_const (fun _ => Or.inr (inv_nonneg.mpr (Nat.cast_nonneg d))))
    convert (hl.sub hr.continuousOn).isOpen_inter_preimage (hU j) (isOpen_Iio (a := 0)) using 1
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Pi.sub_apply, sub_neg, R, Set.mem_ofPred_eq]
  have hxR : x ∈ R := lt_of_le_of_lt hroot (by
    have := Real.rpow_pos_of_pos hx0 (d : ℝ)⁻¹
    linarith)
  refine ⟨(U j ∩ R) ∩ Q, hR.inter hQ, ⟨⟨hxj, hxR⟩, hx0, hxδ⟩,
    chartRadialField (e j) (S j) i,
    (smooth_chartRadialField (e j) (S j) i).mono (fun y hy => ?_), ?_⟩
  · exact ⟨hUe j hy.1.1, by rw [← heq j y (hUe j hy.1.1)]; exact norm_pos_iff.mp hy.2.1⟩
  intro y hy
  refine ⟨hy.2.1, hy.2.2, height_chartRadialField (e j) (S j) i hi h (heq j) (hUe j hy.1.1), ?_⟩
  have hcj : c j ≤ 1 + ∑ i ∈ s, c i :=
    (Finset.single_le_sum (f := c) (fun i _ => (hc i).le) hjs).trans (by linarith)
  have hratio : ‖e j y i‖ / ‖h y‖ ≤ 2 * ‖h y‖ ^ ((d : ℝ)⁻¹ - 1) := by
    rw [Real.rpow_sub hy.2.1, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hy.1.2.le hy.2.1.le
  calc
    ‖chartRadialField (e j) (S j) i y‖ ≤ c j * (‖e j y i‖ / ‖h y‖) := hnorm j y hy.1.1 i
    _ ≤ c j * (2 * ‖h y‖ ^ ((d : ℝ)⁻¹ - 1)) := mul_le_mul_of_nonneg_left hratio (hc j).le
    _ ≤ C * ‖h y‖ ^ ((d : ℝ)⁻¹ - 1) := by
      dsimp [C]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ∑ i ∈ s, c i - c j)
        (Real.rpow_nonneg (norm_nonneg (h y)) ((d : ℝ)⁻¹ - 1))]


open Set Function Topology Manifold Bundle
open scoped ContDiff

private theorem smooth_pullback_section_iff
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (U : TopologicalSpace.Opens M)
    (f : ContMDiffMap 𝓘(ℝ,E) 𝓘(ℝ,E) U M ∞)
    (s : (x : U) → TangentSpace 𝓘(ℝ,E) (f x)) (x : U) :
    ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun y : U => (⟨y, s y⟩ : TotalSpace E (f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)))) x ↔
    ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
      (fun y : U => (⟨f y, s y⟩ : TangentBundle 𝓘(ℝ,E) M)) x := by
  let e := trivializationAt E (fun z : M => TangentSpace 𝓘(ℝ,E) z) (f x)
  have he : f x ∈ e.baseSet := mem_baseSet_trivializationAt E _ _
  have hep : x ∈ (e.pullback f).baseSet := he
  let : MemTrivializationAtlas (e.pullback f) := ⟨e, inferInstance, rfl⟩
  erw [(e.pullback f).contMDiffAt_section_iff hep, e.contMDiffAt_iff (by exact he)]
  change _ ↔ ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f x ∧ _
  rw [and_iff_right (f.contMDiff x)]
  rfl

private theorem smooth_convex_section_on_open
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
    (U : TopologicalSpace.Opens M)
    (t : (x : M) → Set (TangentSpace 𝓘(ℝ,E) x))
    (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧
      ∃ V : (y : M) → TangentSpace 𝓘(ℝ,E) y,
        ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
          (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ,E) M)) W ∧
        ∀ y ∈ W, V y ∈ t y) :
    ∃ V : (y : M) → TangentSpace 𝓘(ℝ,E) y,
      ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
        (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ,E) M)) U ∧
      ∀ y ∈ U, V y ∈ t y := by
  classical
  let f : ContMDiffMap 𝓘(ℝ,E) 𝓘(ℝ,E) U M ∞ := ⟨Subtype.val, contMDiff_subtype_val⟩
  let (x : U) : AddCommGroup ((f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)) x) :=
    inferInstanceAs (AddCommGroup (TangentSpace 𝓘(ℝ,E) (f x)))
  let (x : U) : TopologicalSpace ((f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)) x) :=
    inferInstanceAs (TopologicalSpace (TangentSpace 𝓘(ℝ,E) (f x)))
  let : FiberBundle E (f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)) := FiberBundle.pullback f
  let : VectorBundle ℝ E (f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)) := VectorBundle.pullback ℝ f
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E U
  have : SigmaCompactSpace U := inferInstance
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := 𝓘(ℝ,E)) (n := ⊤) (F_fiber := E) (f *ᵖ (fun z : M => TangentSpace 𝓘(ℝ,E) z)) (fun x : U => t x.val)
    (fun x => ht x.val) (by
      intro x
      obtain ⟨W, hW, hxW, V, hV, hVt⟩ := hloc x.val x.property
      refine ⟨Subtype.val ⁻¹' W, (hW.preimage continuous_subtype_val).mem_nhds hxW,
        fun y => V y.val, ?_, fun y hy => hVt y.val hy⟩
      intro y hy
      apply ((smooth_pullback_section_iff U f (fun z => V z.val) y).mpr ?_).contMDiffWithinAt
      exact ((hV y.val hy).contMDiffAt (hW.mem_nhds hy)).comp y (contMDiff_subtype_val y))
  let V : (y : M) → TangentSpace 𝓘(ℝ,E) y := fun y => if hy : y ∈ U then s ⟨y, hy⟩ else 0
  refine ⟨V, ?_, fun y hy => ?_⟩
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (x := (⟨y,hy⟩ : U))]
    have h := (smooth_pullback_section_iff U f (fun z => s z) ⟨y,hy⟩).mp (s.contMDiff ⟨y,hy⟩)
    apply h.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [V]
    erw [dif_pos z.property]
    rfl
  · dsimp only [V]
    erw [dif_pos hy]
    exact hs ⟨y,hy⟩

open scoped Bundle in
private theorem uniform_radial_field {d : ℕ} {X : Type u}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    (A : Atlas (Fin d → ℂ) X) (a : ℝ) (ha : 0 < a)
    (h : X → ℂ) (hh : Continuous h) (hb : ∀ x, ‖h x‖ < a)
    (hp : IsProperMap (fun x => (⟨h x, mem_ball_zero_iff.mpr (hb x)⟩ : Metric.ball (0 : ℂ) a)))
    (hcross : NormalCrossings A h) :
    letI := A.charts
    letI := atlas_real_smooth A
    ∀ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
    letI : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
      ⟨G.toRiemannianMetric⟩
    ∃ δ C : ℝ, 0 < δ ∧ δ < a ∧ δ < 1 ∧ 0 < C ∧
      ∃ V : (y : X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) y,
        ContMDiffOn 𝓘(ℝ, Fin d → ℂ) (𝓘(ℝ, Fin d → ℂ)).tangent ∞
          (fun y => (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
          {x | 0 < ‖h x‖ ∧ ‖h x‖ < δ} ∧
        ∀ y, 0 < ‖h y‖ → ‖h y‖ < δ →
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h y (V y) = h y / (‖h y‖ : ℂ) ∧
          ‖V y‖ ≤ C * ‖h y‖ ^ ((d : ℝ)⁻¹ - 1) := by
  classical
  let := A.charts
  have := atlas_real_smooth A
  intro G
  let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :=
    ⟨G.toRiemannianMetric⟩
  obtain ⟨δ, C, hδ, hδa, hδ1, hC, hlocal⟩ := uniform_local_radial_fields A a ha h hh hb hp hcross G
  let U : TopologicalSpace.Opens X :=
    ⟨{x | 0 < ‖h x‖ ∧ ‖h x‖ < δ},
      (isOpen_lt continuous_const hh.norm).inter (isOpen_lt hh.norm continuous_const)⟩
  let t : (x : X) → Set (TangentSpace 𝓘(ℝ, Fin d → ℂ) x) := fun x =>
    {v | mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) h x v = h x / (‖h x‖ : ℂ) ∧
      ‖v‖ ≤ C * ‖h x‖ ^ ((d : ℝ)⁻¹ - 1)}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v hv w hw α β hα hβ hab
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hv.1, hw.1]
      change α • (h x / (‖h x‖ : ℂ)) + β • (h x / (‖h x‖ : ℂ)) = h x / (‖h x‖ : ℂ)
      rw [← add_smul, hab, one_smul]
    · calc
        ‖α • v + β • w‖ ≤ ‖α • v‖ + ‖β • w‖ := norm_add_le _ _
        _ = α * ‖v‖ + β * ‖w‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hα, abs_of_nonneg hβ]
        _ ≤ α * (C * ‖h x‖ ^ ((d : ℝ)⁻¹ - 1)) +
            β * (C * ‖h x‖ ^ ((d : ℝ)⁻¹ - 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left hv.2 hα) (mul_le_mul_of_nonneg_left hw.2 hβ)
        _ = C * ‖h x‖ ^ ((d : ℝ)⁻¹ - 1) := by rw [← add_mul, hab, one_mul]
  obtain ⟨V, hV, hVt⟩ := smooth_convex_section_on_open U t ht (by
    intro x hx
    obtain ⟨W, hW, hxW, V, hV, hVt⟩ := hlocal x hx.1 hx.2
    exact ⟨W, hW, hxW, V, hV, fun y hy => (hVt y hy).2.2⟩)
  exact ⟨δ, C, hδ, hδa, hδ1, hC, V, hV, fun y hy0 hyδ => hVt y ⟨hy0, hyδ⟩⟩

#print axioms uniform_local_radial_fields
#print axioms smooth_convex_section_on_open
#print axioms uniform_radial_field
end ComplexGeometry.CuspFilling
end
