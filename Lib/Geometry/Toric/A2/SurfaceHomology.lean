/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.ComplexProjectivePlane
import Lib.AlgebraicTopology.SingularHomology.PuncturedProjectivePlane
import Lib.Geometry.Toric.A2.CentralHomology
import Lib.Geometry.Toric.A2.Divisors
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Surface

/-!
# Homology of the blown-up plane

The blowdown `S → ℙ²` collapses the three exceptional curves `E = C₀ ∪ C₂ ∪ C₄` onto the three
coordinate points and is a homeomorphism elsewhere.  The coordinate points have a collar in `ℙ²`
(shrinking the non-dominant homogeneous coordinates), which lifts to a collar of `E` in `S`, so
`H_*(S, E) ≅ H_*(ℙ², pts)`.  With `E ≅ ℙ¹ ⊔ ℙ¹ ⊔ ℙ¹` the pair sequence of `(S, E)` gives
`H₀(S) = ℤ`, `H₂(S) = ℤ⁴` with basis the generic line and the three exceptional curves,
`H₄(S) = ℤ` (mapped isomorphically to `H₄(ℙ²)` by the blowdown), and zero otherwise.  Universal
coefficients and the unimodular intersection matrix give the cohomology coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### The coordinate points and their collar -/

section Points

/-- The coordinate point `eᵢ`. -/
def coordPt (i : Fin 3) : CP 2 := Projectivization.mk ℂ (Pi.single i 1) (by simp)

/-- The three coordinate points. -/
def coordPts : Set (CP 2) := Set.range coordPt

/-- The largest coordinate norm. -/
def maxNorm (v : Fin 3 → ℂ) : ℝ := max ‖v 0‖ (max ‖v 1‖ ‖v 2‖)

theorem le_maxNorm (v : Fin 3 → ℂ) (k : Fin 3) : ‖v k‖ ≤ maxNorm v := by
  unfold maxNorm; fin_cases k <;> simp

theorem maxNorm_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) : 0 < maxNorm v := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (le_maxNorm v k)

theorem maxNorm_smul (c : ℂ) (v : Fin 3 → ℂ) : maxNorm (c • v) = ‖c‖ * maxNorm v := by
  simp only [maxNorm, Pi.smul_apply, smul_eq_mul, norm_mul]
  rw [mul_max_of_nonneg _ _ (norm_nonneg c), mul_max_of_nonneg _ _ (norm_nonneg c)]

theorem continuous_maxNorm : Continuous maxNorm := by unfold maxNorm; fun_prop

/-- The relative size `‖v k‖ / max ‖v j‖`. -/
def ratio (k : Fin 3) (v : Fin 3 → ℂ) : ℝ := ‖v k‖ / maxNorm v

theorem ratio_smul (k : Fin 3) (c : ℂ) (hc : c ≠ 0) (v : Fin 3 → ℂ) : ratio k (c • v) = ratio k v := by
  simp only [ratio, maxNorm_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
  rw [mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- The cutoff `s ↦ clamp(4s - 2)`. -/
def cutoff (s : ℝ) : ℝ := max 0 (min 1 (4 * s - 2))

theorem cutoff_of_le {s : ℝ} (h : s < 1 / 2) : cutoff s = 0 := by
  unfold cutoff; rw [min_eq_right (by linarith)]; exact max_eq_left (by linarith)

theorem cutoff_one : cutoff 1 = 1 := by unfold cutoff; norm_num

theorem continuous_cutoff : Continuous cutoff := by unfold cutoff; fun_prop

/-- The scaling factor `t + (1 - t) cutoff(ratio)`. -/
def collarShrinkFactor (t : ℝ) (v : Fin 3 → ℂ) (k : Fin 3) : ℝ := t + (1 - t) * cutoff (ratio k v)

/-- The shrunk vector. -/
def shrinkVec (t : ℝ) (v : Fin 3 → ℂ) : Fin 3 → ℂ := fun k => (collarShrinkFactor t v k : ℂ) * v k

theorem exists_max (v : Fin 3 → ℂ) : ∃ k, ‖v k‖ = maxNorm v := by
  unfold maxNorm
  rcases le_total ‖v 1‖ ‖v 2‖ with h | h
  · rw [max_eq_right h]
    rcases le_total ‖v 0‖ ‖v 2‖ with h' | h'
    · exact ⟨2, (max_eq_right h').symm⟩
    · exact ⟨0, (max_eq_left h').symm⟩
  · rw [max_eq_left h]
    rcases le_total ‖v 0‖ ‖v 1‖ with h' | h'
    · exact ⟨1, (max_eq_right h').symm⟩
    · exact ⟨0, (max_eq_left h').symm⟩

theorem shrinkVec_ne_zero (t : unitInterval) {v : Fin 3 → ℂ} (hv : v ≠ 0) : shrinkVec t v ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_max v
  intro h
  have := congrFun h k
  simp only [shrinkVec, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
  have hr : ratio k v = 1 := by rw [ratio, hk, div_self (maxNorm_pos hv).ne']
  rcases this with h1 | h1
  · rw [collarShrinkFactor, hr, cutoff_one] at h1; linarith
  · exact (maxNorm_pos hv).ne' (hk ▸ norm_eq_zero.mpr h1)

theorem shrinkVec_smul (t : ℝ) (c : ℂ) (hc : c ≠ 0) (v : Fin 3 → ℂ) :
    shrinkVec t (c • v) = c • shrinkVec t v := by
  funext k
  simp only [shrinkVec, collarShrinkFactor, ratio_smul k c hc, Pi.smul_apply, smul_eq_mul]
  ring

/-- Shrinking the non-dominant coordinates. -/
def shrink (q : unitInterval × CP 2) : CP 2 :=
  Projectivization.mk ℂ (shrinkVec q.1 q.2.rep) (shrinkVec_ne_zero q.1 q.2.rep_nonzero)

theorem shrink_mk (t : unitInterval) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    shrink (t, Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (shrinkVec t v) (shrinkVec_ne_zero t hv) := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  rw [shrink, Projectivization.mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  show c • shrinkVec t v = shrinkVec t (Projectivization.mk ℂ v hv).rep
  rw [h, shrinkVec_smul _ _ hc]

theorem continuous_shrinkVec : Continuous fun p : unitInterval × {v : Fin 3 → ℂ // v ≠ 0} =>
    shrinkVec p.1 p.2.1 := by
  have hm : Continuous fun p : unitInterval × {v : Fin 3 → ℂ // v ≠ 0} => maxNorm p.2.1 :=
    continuous_maxNorm.comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_pi fun k => ?_
  have hr : Continuous fun p : unitInterval × {v : Fin 3 → ℂ // v ≠ 0} => ratio k p.2.1 :=
    (continuous_norm.comp ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))).div hm
      fun p => (maxNorm_pos p.2.2).ne'
  have hf : Continuous fun p : unitInterval × {v : Fin 3 → ℂ // v ≠ 0} => collarShrinkFactor p.1 p.2.1 k :=
    (continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_cutoff.comp hr))
  exact (Complex.continuous_ofReal.comp hf).mul ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))

theorem continuous_shrink : Continuous shrink := by
  refine isQuotientMap_mk'.continuous_lift_prod_right ?_
  have : (fun p : unitInterval × {v : Fin 3 → ℂ // v ≠ 0} => shrink (p.1, Projectivization.mk' ℂ p.2)) =
      fun p => Projectivization.mk ℂ (shrinkVec p.1 p.2.1) (shrinkVec_ne_zero p.1 p.2.2) := by
    funext p; exact shrink_mk p.1 p.2.1 p.2.2
  rw [this]
  exact continuous_projMk continuous_shrinkVec _

/-- In the ball `i` the coordinate `i` dominates. -/
theorem ratio_of_inBall {i : Fin 3} {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : InBall i v) :
    ratio i v = 1 ∧ ratio (i+1) v < 1/2 ∧ ratio (i+2) v < 1/2 := by
  have hall : ∀ k, ‖v k‖ ≤ ‖v i‖ := fun k => by
    by_cases hk : k = i
    · rw [hk]
    · have hk' : k = i + 1 ∨ k = i + 2 := by fin_cases i <;> fin_cases k <;> simp_all
      have := norm_nonneg (v (i+1)); have := norm_nonneg (v (i+2))
      rcases hk' with rfl | rfl
      · linarith [h.1]
      · linarith [h.2]
  have hmax : maxNorm v = ‖v i‖ :=
    le_antisymm (max_le (hall 0) (max_le (hall 1) (hall 2))) (le_maxNorm v i)
  have hpos : 0 < ‖v i‖ := hmax ▸ maxNorm_pos hv
  refine ⟨by rw [ratio, hmax, div_self hpos.ne'], ?_, ?_⟩
  · rw [ratio, hmax, div_lt_iff₀ hpos]; linarith [h.1]
  · rw [ratio, hmax, div_lt_iff₀ hpos]; linarith [h.2]

theorem shrinkVec_inBall {i : Fin 3} {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : InBall i v) (t : ℝ) :
    shrinkVec t v = fun k => if k = i then v k else (t : ℂ) * v k := by
  obtain ⟨h0, h1, h2⟩ := ratio_of_inBall hv h
  funext k
  by_cases hk : k = i
  · subst hk; simp [shrinkVec, collarShrinkFactor, h0, cutoff_one]
  · have hk' : k = i + 1 ∨ k = i + 2 := by fin_cases i <;> fin_cases k <;> simp_all
    rcases hk' with rfl | rfl
    · simp [shrinkVec, collarShrinkFactor, cutoff_of_le h1, hk]
    · simp [shrinkVec, collarShrinkFactor, cutoff_of_le h2, hk]

theorem inBall_shrinkVec {i : Fin 3} {v : Fin 3 → ℂ} (hv : v ≠ 0) (h : InBall i v) (t : unitInterval) :
    InBall i (shrinkVec t v) := by
  rw [shrinkVec_inBall hv h]
  have hi1 : i + 1 ≠ i := ne_one i
  have hi2 : i + 2 ≠ i := ne_two i
  simp only [InBall, hi1, hi2, if_true, if_false, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg t.2.1]
  have := t.2.2
  have := norm_nonneg (v (i+1)); have := norm_nonneg (v (i+2))
  exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩

/-- The union of the three balls. -/
def ballUnion : Set (CP 2) := ⋃ i, projectiveBall i (1/2)

theorem isOpen_ballUnion : IsOpen ballUnion := isOpen_iUnion fun i => isOpen_projectiveBall i

theorem mem_ballUnion (p : CP 2) : p ∈ ballUnion ↔ ∃ i, InBall i p.rep := by
  simp only [ballUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩; rw [← projMk_rep p, mem_projectiveBall_iff] at hi; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; refine ⟨i, ?_⟩; rw [← projMk_rep p, mem_projectiveBall_iff]; exact hi

theorem inBall_single (i : Fin 3) (c : ℂ) (hc : c ≠ 0) : InBall i (c • Pi.single i 1) := by
  have hi1 : i + 1 ≠ i := ne_one i
  have hi2 : i + 2 ≠ i := ne_two i
  simp [InBall, hi1, hi2, hc]

theorem coordPt_rep (i : Fin 3) : ∃ c : ℂ, c ≠ 0 ∧ (coordPt i).rep = c • Pi.single i 1 :=
  rep_projMk _

theorem coordPts_subset : coordPts ⊆ ballUnion := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc, h⟩ := coordPt_rep i
  rw [mem_ballUnion]; exact ⟨i, h ▸ inBall_single i c hc⟩

theorem shrink_mem (t : unitInterval) (p : CP 2) (hp : p ∈ ballUnion) : shrink (t, p) ∈ ballUnion := by
  obtain ⟨i, hi⟩ := (mem_ballUnion p).mp hp
  simp only [ballUnion, mem_iUnion]
  refine ⟨i, ?_⟩
  rw [shrink, mem_projectiveBall_iff]
  exact inBall_shrinkVec p.rep_nonzero hi t

/-- The collar of the coordinate points. -/
def pointsCollar (q : unitInterval × ballUnion) : ballUnion := ⟨shrink (q.1, q.2.1), shrink_mem q.1 q.2.1 q.2.2⟩

theorem isCollar_points : IsCollar coordPts ballUnion pointsCollar := by
  refine ⟨isOpen_ballUnion, coordPts_subset, ?_, fun u => ?_, fun u => ?_, fun t u hu => ?_⟩
  · exact (continuous_shrink.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  · apply Subtype.ext
    show shrink (1, u.1) = u.1
    rw [shrink]
    conv_rhs => rw [← projMk_rep u.1]
    congr 1
    funext k; simp [shrinkVec, collarShrinkFactor]
  · obtain ⟨i, hi⟩ := (mem_ballUnion u.1).mp u.2
    refine ⟨i, ?_⟩
    show coordPt i = shrink (0, u.1)
    rw [shrink, coordPt, Projectivization.mk_eq_mk_iff']
    refine ⟨(u.1.rep i)⁻¹, ?_⟩
    rw [shrinkVec_inBall u.1.rep_nonzero hi]
    have hvi : u.1.rep i ≠ 0 := by
      intro h0; have := hi.1; rw [h0, norm_zero] at this; linarith [norm_nonneg (u.1.rep (i+1))]
    funext k
    by_cases hk : k = i
    · subst hk; simp [hvi]
    · simp [hk]
  · obtain ⟨i, hi⟩ := hu
    apply Subtype.ext
    show shrink (t, u.1) = u.1
    rw [← hi]
    obtain ⟨c, hc, h⟩ := coordPt_rep i
    rw [shrink]
    conv_rhs => rw [← projMk_rep (coordPt i)]
    congr 1
    rw [h, shrinkVec_inBall (by simpa using hc) (inBall_single i c hc)]
    funext k
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]

theorem coordPt_injective : Function.Injective coordPt := by
  intro i j e
  rw [coordPt, coordPt, Projectivization.mk_eq_mk_iff'] at e
  obtain ⟨a, ha⟩ := e
  by_contra h
  have := congrFun ha i
  simp [h] at this

theorem isClosed_coordPts : IsClosed coordPts := (Set.finite_range coordPt).isClosed

theorem coordPts_goodPair : GoodPair coordPts :=
  goodPair_of_collar isClosed_coordPts ⟨_, ⟨0, rfl⟩⟩ isCollar_points

end Points

/-! ### Scaling a projective line -/

section ScaleLine

/-- The scaled vector `(α w₀, β w₁)`. -/
def scaleVec2 (a : ℝ × ℝ) (w : Fin 2 → ℂ) : Fin 2 → ℂ := ![(a.1 : ℂ) * w 0, (a.2 : ℂ) * w 1]

/-- The scaled vector does not vanish. -/
abbrev LineNZ (q : (ℝ × ℝ) × CP 1) : Prop := scaleVec2 q.1 q.2.rep ≠ 0

theorem scaleVec2_smul (a : ℝ × ℝ) (c : ℂ) (w : Fin 2 → ℂ) : scaleVec2 a (c • w) = c • scaleVec2 a w := by
  funext k; fin_cases k <;> simp [scaleVec2] <;> ring

theorem lineNZ_mk (a : ℝ × ℝ) (w : Fin 2 → ℂ) (hw : w ≠ 0) :
    LineNZ (a, Projectivization.mk ℂ w hw) ↔ scaleVec2 a w ≠ 0 := by
  obtain ⟨c, hc, h⟩ := rep_projMk hw
  show scaleVec2 a (Projectivization.mk ℂ w hw).rep ≠ 0 ↔ _
  rw [h, scaleVec2_smul]
  constructor
  · intro h1 h2; apply h1; rw [h2, smul_zero]
  · intro h1 h2; apply h1
    have := congrArg (fun x => c⁻¹ • x) h2
    simpa [smul_smul, hc] using this

/-- `[α w₀ : β w₁]`. -/
def scaleLine (q : {q : (ℝ × ℝ) × CP 1 // LineNZ q}) : CP 1 :=
  Projectivization.mk ℂ (scaleVec2 q.1.1 q.1.2.rep) (show scaleVec2 q.1.1 q.1.2.rep ≠ 0 from q.2)

theorem scaleLine_mk (a : ℝ × ℝ) (w : Fin 2 → ℂ) (hw : w ≠ 0) (h : LineNZ (a, Projectivization.mk ℂ w hw)) :
    scaleLine ⟨_, h⟩ = Projectivization.mk ℂ (scaleVec2 a w) ((lineNZ_mk a w hw).mp h) := by
  obtain ⟨c, hc, hr⟩ := rep_projMk hw
  rw [scaleLine, Projectivization.mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  show c • scaleVec2 a w = scaleVec2 a (Projectivization.mk ℂ w hw).rep
  rw [hr, scaleVec2_smul]

theorem continuous_scaleLine : Continuous scaleLine := by
  let π : (ℝ × ℝ) × {w : Fin 2 → ℂ // w ≠ 0} → (ℝ × ℝ) × CP 1 := Prod.map id (Projectivization.mk' ℂ)
  have hπ : IsOpenQuotientMap π := IsOpenQuotientMap.id.prodMap isOpenQuotientMap_projMk'
  have hr := hπ.restrictPreimage {q | LineNZ q}
  rw [← hr.continuous_comp_iff]
  have : scaleLine ∘ ({q | LineNZ q} : Set _).restrictPreimage π =
      fun x => Projectivization.mk ℂ (scaleVec2 x.1.1 x.1.2.1) ((lineNZ_mk _ _ x.1.2.2).mp x.2) := by
    funext x
    exact scaleLine_mk x.1.1 x.1.2.1 x.1.2.2 x.2
  rw [this]
  refine continuous_projMk (continuous_pi fun k => ?_) _
  fin_cases k
  · simp only [scaleVec2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact (Complex.continuous_ofReal.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  · simp only [scaleVec2, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (Complex.continuous_ofReal.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).mul
      ((continuous_apply 1).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))

theorem scaleLine_one (q : {q : (ℝ × ℝ) × CP 1 // LineNZ q}) (h : q.1.1 = (1, 1)) : scaleLine q = q.1.2 := by
  rw [scaleLine]
  conv_rhs => rw [← projMk_rep q.1.2]
  congr 1
  rw [h]; funext k; fin_cases k <;> simp [scaleVec2]

/-- The ratio functions on the projective plane. -/
def ratioCP (k : Fin 3) (p : CP 2) : ℝ := ratio k p.rep

theorem ratioCP_mk (k : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) : ratioCP k (Projectivization.mk ℂ v hv) = ratio k v := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  rw [ratioCP, h, ratio_smul k c hc]

theorem continuous_ratioCP (k : Fin 3) : Continuous (ratioCP k) := by
  rw [continuous_CP_iff]
  have : ratioCP k ∘ Projectivization.mk' ℂ = fun v : {v : Fin 3 → ℂ // v ≠ 0} => ratio k v.1 := by
    funext v; exact ratioCP_mk k v.1 v.2
  rw [this]
  exact (continuous_norm.comp ((continuous_apply k).comp continuous_subtype_val)).div
    (continuous_maxNorm.comp continuous_subtype_val) fun v => (maxNorm_pos v.2).ne'

end ScaleLine

/-! ### The collar of the exceptional curves in the blowup -/

section BlowupCollar

theorem fin3_succ_eq : ∀ i j : Fin 3, j + 1 = i → j + 2 = i + 1 := by decide
theorem fin3_other : ∀ i j : Fin 3, j ≠ i → j + 1 ≠ i → j + 2 = i := by decide
theorem fin3_two_eq : ∀ i j : Fin 3, j + 2 = i → j + 1 = i + 2 := by decide

/-- The scaling of the `j`-th exceptional coordinate. -/
def lineCoeffs (t : unitInterval) (p : CP 2) (j : Fin 3) : ℝ × ℝ :=
  ((t : ℝ) + (1 - t) * cutoff (ratioCP (j+1) p) +
      (1 - t) * (1 - cutoff (ratioCP (j+1) p)) * (1 - cutoff (ratioCP (j+2) p)),
    (t : ℝ) + (1 - t) * cutoff (ratioCP (j+2) p) +
      (1 - t) * (1 - cutoff (ratioCP (j+1) p)) * (1 - cutoff (ratioCP (j+2) p)))

theorem continuous_lineCoeffs (j : Fin 3) :
    Continuous fun q : unitInterval × CP 2 => lineCoeffs q.1 q.2 j := by
  have h1 := continuous_cutoff.comp ((continuous_ratioCP (j+1)).comp (continuous_snd (X := unitInterval)))
  have h2 := continuous_cutoff.comp ((continuous_ratioCP (j+2)).comp (continuous_snd (X := unitInterval)))
  have ht : Continuous fun q : unitInterval × CP 2 => (q.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  unfold lineCoeffs
  exact Continuous.prodMk ((ht.add ((continuous_const.sub ht).mul h1)).add
      (((continuous_const.sub ht).mul (continuous_const.sub h1)).mul (continuous_const.sub h2)))
    ((ht.add ((continuous_const.sub ht).mul h2)).add
      (((continuous_const.sub ht).mul (continuous_const.sub h1)).mul (continuous_const.sub h2)))

theorem inBall_rep {i : Fin 3} {p : CP 2} (h : p ∈ projectiveBall i (1/2)) : InBall i p.rep := by
  rw [← projMk_rep p, mem_projectiveBall_iff] at h; exact h

theorem ratioCP_of_ball {i : Fin 3} {p : CP 2} (h : p ∈ projectiveBall i (1/2)) :
    cutoff (ratioCP i p) = 1 ∧ cutoff (ratioCP (i+1) p) = 0 ∧ cutoff (ratioCP (i+2) p) = 0 := by
  obtain ⟨h0, h1, h2⟩ := ratio_of_inBall p.rep_nonzero (inBall_rep h)
  exact ⟨by rw [ratioCP, h0, cutoff_one], cutoff_of_le h1, cutoff_of_le h2⟩

theorem lineCoeffs_ball {i : Fin 3} {p : CP 2} (h : p ∈ projectiveBall i (1/2)) (t : unitInterval) (j : Fin 3) :
    lineCoeffs t p j = if j = i then (1, 1) else if j + 1 = i then (1, (t : ℝ)) else ((t : ℝ), 1) := by
  obtain ⟨c0, c1, c2⟩ := ratioCP_of_ball h
  split_ifs with h1 h2
  · subst h1; simp only [lineCoeffs, c1, c2]; ext <;> simp
  · have e2 := fin3_succ_eq i j h2
    simp only [lineCoeffs, h2, e2, c0, c1]; ext <;> simp
  · have e2 := fin3_other i j h1 h2
    have e1 := fin3_two_eq i j e2
    simp only [lineCoeffs, e1, e2, c0, c2]; ext <;> simp

theorem shrinkVec_ball {i : Fin 3} {p : CP 2} (h : p ∈ projectiveBall i (1/2)) (t : ℝ) (k : Fin 3) :
    shrinkVec t p.rep k = if k = i then p.rep k else (t : ℂ) * p.rep k := by
  rw [shrinkVec_inBall p.rep_nonzero (inBall_rep h)]

theorem ball_rep_ne {i : Fin 3} {p : CP 2} (h : p ∈ projectiveBall i (1/2)) : p.rep i ≠ 0 := by
  intro h0; have := (inBall_rep h).1; rw [h0, norm_zero] at this; linarith [norm_nonneg (p.rep (i+1))]

/-- The neighbourhood of the exceptional curves. -/
def blowupBallSet : Set BlowupThree := {b | b.1.1 ∈ ballUnion}

/-- The exceptional curves in the blowup. -/
def blowupExc : Set BlowupThree := {b | b.1.1 ∈ coordPts}

theorem line_coord_ne (b : BlowupThree) (j : Fin 3) (h : b.1.1.rep (j+1) ≠ 0) : (b.1.2 j).rep 0 ≠ 0 := by
  intro h0
  have E := b.2 j
  rw [h0, mul_zero] at E
  apply (b.1.2 j).rep_nonzero
  funext k; fin_cases k
  · exact h0
  · exact (mul_eq_zero.mp E).resolve_left h

theorem line_coord_ne' (b : BlowupThree) (j : Fin 3) (h : b.1.1.rep (j+2) ≠ 0) : (b.1.2 j).rep 1 ≠ 0 := by
  intro h1
  have E := b.2 j
  rw [h1, mul_zero] at E
  apply (b.1.2 j).rep_nonzero
  funext k; fin_cases k
  · exact (mul_eq_zero.mp E.symm).resolve_left h
  · exact h1

theorem lineNZ_of_ball (t : unitInterval) (b : BlowupThree) (hb : b ∈ blowupBallSet) (j : Fin 3) :
    LineNZ (lineCoeffs t b.1.1 j, b.1.2 j) := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hb
  have hv := ball_rep_ne hi
  have hw := (b.1.2 j).rep_nonzero
  show scaleVec2 _ _ ≠ 0
  rw [lineCoeffs_ball hi]
  intro hz
  have z0 := congrFun hz 0; have z1 := congrFun hz 1
  simp only [scaleVec2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at z0 z1
  split_ifs at z0 z1 with h1 h2
  · apply hw; funext k; fin_cases k
    · simpa using z0
    · simpa using z1
  · subst h2
    exact line_coord_ne b j hv (by simpa using z0)
  · have e2 := fin3_other i j h1 h2
    subst e2
    exact line_coord_ne' b j hv (by simpa using z1)

end BlowupCollar

section BlowupCollar2

theorem shrink_one (p : CP 2) : shrink (1, p) = p := by
  rw [shrink]
  conv_rhs => rw [← projMk_rep p]
  congr 1
  funext k; simp [shrinkVec, collarShrinkFactor]

theorem shrink_zero_mem (p : CP 2) (hp : p ∈ ballUnion) : shrink (0, p) ∈ coordPts :=
  (isCollar_points.2.2.2.2.1 ⟨p, hp⟩ : _)

theorem shrink_coordPt (t : unitInterval) (i : Fin 3) : shrink (t, coordPt i) = coordPt i :=
  congrArg Subtype.val (isCollar_points.2.2.2.2.2 t ⟨coordPt i, coordPts_subset ⟨i, rfl⟩⟩ ⟨i, rfl⟩)

theorem fin3_succ_ne : ∀ i j : Fin 3, j + 1 = i → j + 2 ≠ i := by decide
theorem fin3_ne_a : ∀ j : Fin 3, j ≠ j + 1 := by decide
theorem fin3_ne_b : ∀ j : Fin 3, j + 2 ≠ j + 1 := by decide
theorem fin3_ne_c : ∀ j : Fin 3, j ≠ j + 2 := by decide
theorem fin3_ne_d : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide

theorem blowupShrink_eq (t : unitInterval) (b : BlowupThree) (hb : b ∈ blowupBallSet) (j : Fin 3) :
    (shrink (t, b.1.1)).rep (j+1) * (scaleLine ⟨_, lineNZ_of_ball t b hb j⟩).rep 1 =
      (shrink (t, b.1.1)).rep (j+2) * (scaleLine ⟨_, lineNZ_of_ball t b hb j⟩).rep 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hb
  rw [shrink, scaleLine, rep_mul_rep_eq_iff, shrinkVec_ball hi, shrinkVec_ball hi]
  have E := b.2 j
  simp only [scaleVec2, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [lineCoeffs_ball hi]
  by_cases h1 : j = i
  · subst h1
    simp only [ne_one j, ne_two j, if_true, if_false, Complex.ofReal_one, one_mul]
    linear_combination (t : ℂ) * E
  · by_cases h2 : j + 1 = i
    · subst h2
      simp only [fin3_ne_a j, fin3_ne_b j, if_true, if_false, Complex.ofReal_one, one_mul]
      linear_combination (t : ℂ) * E
    · have h3 := fin3_other i j h1 h2
      subst h3
      simp only [fin3_ne_c j, fin3_ne_d j, if_true, if_false, Complex.ofReal_one, one_mul]
      linear_combination (t : ℂ) * E

/-- The collar of the exceptional curves. -/
def blowupShrink (q : unitInterval × blowupBallSet) : blowupBallSet :=
  ⟨⟨(shrink (q.1, q.2.1.1.1), fun j => scaleLine ⟨_, lineNZ_of_ball q.1 q.2.1 q.2.2 j⟩),
    fun j => blowupShrink_eq q.1 q.2.1 q.2.2 j⟩, shrink_mem q.1 _ q.2.2⟩

theorem lineCoeffs_one (p : CP 2) (j : Fin 3) : lineCoeffs 1 p j = (1, 1) := by
  simp [lineCoeffs]

theorem isCollar_blowup : IsCollar blowupExc blowupBallSet blowupShrink := by
  have hcb : Continuous fun b : BlowupThree => b.1.1 := continuous_fst.comp continuous_subtype_val
  refine ⟨isOpen_ballUnion.preimage hcb, fun b hb => coordPts_subset hb, ?_, fun u => ?_, fun u => ?_,
    fun t u hu => ?_⟩
  · have hp : Continuous fun q : unitInterval × blowupBallSet => (q.1, q.2.1.1.1) :=
      continuous_fst.prodMk (hcb.comp (continuous_subtype_val.comp continuous_snd))
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk (continuous_shrink.comp hp)
      (continuous_pi fun j => continuous_scaleLine.comp (Continuous.subtype_mk
        (((continuous_lineCoeffs j).comp hp).prodMk ((continuous_apply j).comp
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))) _))) _) _
  · apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (shrink_one _) (funext fun j => ?_)
    exact scaleLine_one _ (lineCoeffs_one _ j)
  · exact shrink_zero_mem _ u.2
  · obtain ⟨i, hi⟩ := hu
    apply Subtype.ext; apply Subtype.ext
    refine Prod.ext (by show shrink (t, u.1.1.1) = u.1.1.1; rw [← hi, shrink_coordPt]) (funext fun j => ?_)
    have hball : u.1.1.1 ∈ projectiveBall i (1/2) := by
      rw [← hi, coordPt, mem_projectiveBall_iff]
      have := inBall_single i 1 one_ne_zero
      simpa using this
    show scaleLine _ = u.1.1.2 j
    rw [scaleLine]
    conv_rhs => rw [← projMk_rep (u.1.1.2 j)]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul]
    show (u.1.1.2 j).rep = scaleVec2 (lineCoeffs t u.1.1.1 j) (u.1.1.2 j).rep
    rw [lineCoeffs_ball hball]
    obtain ⟨c, hc, hr⟩ := coordPt_rep i
    have hv : u.1.1.1.rep = c • Pi.single i 1 := by rw [← hi]; exact hr
    have E := u.1.2 j
    rw [hv] at E
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul] at E
    funext k
    by_cases h1 : j = i
    · subst h1; fin_cases k <;> simp [scaleVec2]
    · by_cases h2 : j + 1 = i
      · have h3 := fin3_succ_ne i j h2
        simp only [h2, h3, if_true, if_false, mul_one, mul_zero, zero_mul] at E
        have hw1 : (u.1.1.2 j).rep 1 = 0 := (mul_eq_zero.mp E).resolve_left hc
        fin_cases k <;> simp [scaleVec2, h1, h2, hw1]
      · have h3 := fin3_other i j h1 h2
        simp only [h2, h3, if_true, if_false, mul_one, mul_zero, zero_mul] at E
        have hw0 : (u.1.1.2 j).rep 0 = 0 := (mul_eq_zero.mp E.symm).resolve_left hc
        fin_cases k <;> simp [scaleVec2, h1, h2, hw0]

end BlowupCollar2

/-! ### The blowdown -/

section Blowdown

theorem pairVec_ne_zero {p : CP 2} {j : Fin 3} (h : p.rep (j+1) ≠ 0 ∨ p.rep (j+2) ≠ 0) :
    (![p.rep (j+1), p.rep (j+2)] : Fin 2 → ℂ) ≠ 0 := by
  intro e
  have e0 := congrFun e 0; have e1 := congrFun e 1
  simp at e0 e1
  rcases h with h | h
  · exact h e0
  · exact h e1

theorem line_det (b : BlowupThree) (j : Fin 3) (h : b.1.1.rep (j+1) ≠ 0 ∨ b.1.1.rep (j+2) ≠ 0) :
    b.1.2 j = Projectivization.mk ℂ _ (pairVec_ne_zero h) := by
  have E := b.2 j
  conv_lhs => rw [← projMk_rep (b.1.2 j)]
  rw [projMk_eq_projMk_iff]
  intro a c
  fin_cases a <;> fin_cases c <;> simp <;>
    first | ring1 | linear_combination E | linear_combination -E

theorem blowupThree_ext (b b' : BlowupThree) (hp : b.1.1 = b'.1.1) (hl : ∀ j, b.1.2 j = b'.1.2 j) : b = b' :=
  Subtype.ext (Prod.ext hp (funext hl))

theorem eq_coordPt_of (p : CP 2) (j : Fin 3) (h1 : p.rep (j+1) = 0) (h2 : p.rep (j+2) = 0) : p = coordPt j := by
  rw [← projMk_rep p, coordPt, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep j, ?_⟩
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · have hk' : k = j + 1 ∨ k = j + 2 := by fin_cases j <;> fin_cases k <;> simp_all
    rcases hk' with rfl | rfl
    · simp [h1, hk]
    · simp [h2, hk]

theorem others_ne_of_not_mem (p : CP 2) (hp : p ∉ coordPts) (j : Fin 3) :
    p.rep (j+1) ≠ 0 ∨ p.rep (j+2) ≠ 0 := by
  by_contra h
  push Not at h
  exact hp ⟨j, (eq_coordPt_of p j h.1 h.2).symm⟩

theorem blowupThree_eq_of (b b' : BlowupThree) (hp : b.1.1 = b'.1.1) (hn : b.1.1 ∉ coordPts) : b = b' := by
  refine blowupThree_ext b b' hp fun j => ?_
  have h := others_ne_of_not_mem _ hn j
  rw [line_det b j h, line_det b' j (hp ▸ h)]
  congr 1
  rw [hp]

/-- A point of the blowup over `p`. -/
def blowupLift (p : CP 2) : BlowupThree :=
  ⟨(p, fun j => if h : p.rep (j+1) ≠ 0 ∨ p.rep (j+2) ≠ 0 then Projectivization.mk ℂ _ (pairVec_ne_zero h)
      else Projectivization.mk ℂ ![1, 0] (by simp)), fun j => by
    dsimp only
    by_cases h : p.rep (j+1) ≠ 0 ∨ p.rep (j+2) ≠ 0
    · rw [dif_pos h]
      obtain ⟨c, -, hr⟩ := rep_projMk (pairVec_ne_zero h)
      rw [hr]; simp; ring
    · rw [dif_neg h]
      push Not at h
      rw [h.1, h.2]; ring⟩

attribute [local fun_prop] continuous_blowupMap continuous_projCharMap

def blowdown [ModelHypotheses] : C(S,CP 2) := ⟨fun s => (surfaceBlowupHomeo s).1.1,by fun_prop⟩

theorem blowdown_apply [ModelHypotheses] (s : S) : blowdown s = (surfaceBlowupHomeo s).1.1 := rfl

/-- The exceptional curves of `S`. -/
def excSet [ModelHypotheses] : Set S := blowdown ⁻¹' coordPts

theorem blowdown_surjective [ModelHypotheses] : Function.Surjective blowdown := fun p =>
  ⟨surfaceBlowupHomeo.symm (blowupLift p), by rw [blowdown_apply, Homeomorph.apply_symm_apply]; rfl⟩

theorem blowdown_inj [ModelHypotheses] (s s' : S) (e : blowdown s = blowdown s') : s = s' ∨ blowdown s ∈ coordPts := by
  by_cases h : blowdown s ∈ coordPts
  · exact Or.inr h
  · exact Or.inl (surfaceBlowupHomeo.injective (blowupThree_eq_of _ _ e h))

theorem excSet_goodPair [ModelHypotheses] : GoodPair excSet := by
  have hB : (surfaceBlowupHomeo.symm : BlowupThree ≃ₜ S) ⁻¹' excSet = blowupExc := by
    ext b
    show blowdown (surfaceBlowupHomeo.symm b) ∈ coordPts ↔ b.1.1 ∈ coordPts
    rw [blowdown_apply, Homeomorph.apply_symm_apply]
  obtain ⟨U, G, hG⟩ := collar_homeomorph surfaceBlowupHomeo.symm hB isCollar_blowup
  refine goodPair_of_collar (isClosed_coordPts.preimage blowdown.continuous) ?_ hG
  obtain ⟨s, hs⟩ := blowdown_surjective (coordPt 0)
  exact ⟨s, show blowdown s ∈ coordPts from hs ▸ ⟨0, rfl⟩⟩

theorem blowdown_mapsTo [ModelHypotheses] : Set.MapsTo blowdown excSet coordPts := fun _ h => h

/-- `H_n(S, E) ≅ H_n(ℙ², pts)`. -/
def excRelEquiv [ModelHypotheses] (n : ℕ) : HR excSet n ≃ₗ[ℤ] HR coordPts n :=
  LinearEquiv.ofBijective _ (relativeMap_bijective_of_collapse blowdown excSet coordPts excSet_goodPair
    coordPts_goodPair rfl blowdown_surjective blowdown_inj blowdown_mapsTo n)

end Blowdown

/-! ### The exceptional curves -/

section Exceptional

/-- The boundary curve over the coordinate point `j`. -/
def excIdx : Fin 3 → Fin 6 := ![2, 4, 0]

theorem freeLine_excIdx (j : Fin 3) : freeLine (excIdx j) = j := by fin_cases j <;> rfl

theorem blowdownVec_coordPt (c : Fin 6) (y : C2) (j : Fin 3) (hv : blowdownVec c y = Pi.single j 1) :
    Projectivization.mk ℂ (blowdownVec c y) (blowdownVec_ne_zero c y) = coordPt j := by
  rw [coordPt]; congr 1

theorem blowdown_curveMap [ModelHypotheses] (j : Fin 3) (p : CP 1) :
    blowdown (curveMap (excIdx j) p) = coordPt j := by
  rcases mem_range_projectiveNorth_or_south p with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · rw [curveMap_north, curveNorthPt, blowdown_apply, surfaceBlowupHomeo_apply, blowupMap_facePoint_P]
    apply blowdownVec_coordPt
    funext k
    fin_cases j <;> fin_cases k <;> simp [blowdownVec, curveNorth, curveNorthPos, excIdx]
  · rw [curveMap_south, curveSouthPt, blowdown_apply, surfaceBlowupHomeo_apply, blowupMap_facePoint_P]
    apply blowdownVec_coordPt
    funext k
    fin_cases j <;> fin_cases k <;> simp [blowdownVec, curveSouth, curveSouthPos, excIdx]

theorem coordPt_rep_ne (j k : Fin 3) (hk : k ≠ j) : (coordPt j).rep (k+1) ≠ 0 ∨ (coordPt j).rep (k+2) ≠ 0 := by
  obtain ⟨c, hc, h⟩ := coordPt_rep j
  rw [h]
  have : j = k + 1 ∨ j = k + 2 := by fin_cases j <;> fin_cases k <;> simp_all
  rcases this with rfl | rfl
  · left; simp [hc]
  · right; simp [hc]

/-- The three exceptional curves, parametrized. -/
def excParam [ModelHypotheses] : C(CP 1 × Fin 3, S) :=
  ⟨fun q => curveMap (excIdx q.2) q.1,
    continuous_prod_of_discrete_right.mpr fun j => continuous_curveMap (excIdx j)⟩

theorem excParam_mem [ModelHypotheses] (q : CP 1 × Fin 3) : excParam q ∈ excSet :=
  ⟨q.2, (blowdown_curveMap q.2 q.1).symm⟩

theorem excParam_injective [ModelHypotheses] : Function.Injective excParam := by
  rintro ⟨q, j⟩ ⟨q', j'⟩ e
  have hj : j = j' := coordPt_injective ((blowdown_curveMap j q).symm.trans
    ((congrArg blowdown e).trans (blowdown_curveMap j' q')))
  subst hj
  have h1 := curveMap_freeLine (excIdx j) q
  have h2 := curveMap_freeLine (excIdx j) q'
  have e' : curveMap (excIdx j) q = curveMap (excIdx j) q' := e
  rw [e'] at h1
  exact Prod.ext (h1.symm.trans h2) rfl

theorem excParam_surj [ModelHypotheses] (s : S) (hs : s ∈ excSet) : ∃ q, excParam q = s := by
  obtain ⟨j, hj⟩ := hs
  rw [blowdown_apply] at hj
  refine ⟨((surfaceBlowupHomeo s).1.2 j, j), ?_⟩
  apply surfaceBlowupHomeo.injective
  have hp : (surfaceBlowupHomeo (excParam ((surfaceBlowupHomeo s).1.2 j, j))).1.1 =
      (surfaceBlowupHomeo s).1.1 := (blowdown_curveMap j _).trans hj
  refine blowupThree_ext _ _ hp fun k => ?_
  by_cases hk : k = j
  · subst hk
    have := curveMap_freeLine (excIdx k) ((surfaceBlowupHomeo s).1.2 k)
    rw [freeLine_excIdx] at this
    exact this
  · have h := coordPt_rep_ne j k hk
    rw [line_det _ k (by rw [hp, ← hj]; exact h), line_det _ k (by rw [← hj]; exact h)]
    congr 1
    rw [hp]

instance [ModelHypotheses] : CompactSpace excSet :=
  isCompact_iff_compactSpace.mp (isClosed_coordPts.preimage blowdown.continuous).isCompact

/-- `ℙ¹ × Fin 3 ≅ E`. -/
def excHomeo [ModelHypotheses] : CP 1 × Fin 3 ≃ₜ excSet :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (fun q => ⟨excParam q, excParam_mem q⟩)
      ⟨fun q q' e => excParam_injective (congrArg Subtype.val e),
       fun s => by obtain ⟨q, hq⟩ := excParam_surj s.1 s.2; exact ⟨q, Subtype.ext hq⟩⟩)
    (excParam.continuous.subtype_mk _)

theorem inclusion_comp_excHomeo [ModelHypotheses] :
    (inclusion excSet).comp (excHomeo : C(CP 1 × Fin 3, excSet)) = excParam := by ext; rfl

theorem cp1_subsingleton (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) : Subsingleton (H (CP 1) n) := by
  have := SphereHomology.unitSphere_homology_subsingleton 1 n h0 h2
  exact (SingularHomology.homeomorphHomologyEquiv projectiveLineSphere n).injective.subsingleton

theorem exc_subsingleton [ModelHypotheses] (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) : Subsingleton (H excSet n) := by
  have := copy_subsingleton (Y := CP 1) n (cp1_subsingleton n h0 h2)
  exact (SingularHomology.homeomorphHomologyEquiv excHomeo n).symm.injective.subsingleton

/-- The coordinate points as three copies of a point. -/
def ptsHomeo : PUnit × Fin 3 ≃ₜ coordPts :=
  haveI : CompactSpace coordPts := isCompact_iff_compactSpace.mp isClosed_coordPts.isCompact
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ _ _
    (Equiv.ofBijective (fun q => ⟨coordPt q.2, q.2, rfl⟩)
      ⟨fun q q' e => Prod.ext rfl (coordPt_injective (congrArg Subtype.val e)),
       fun s => by obtain ⟨j, hj⟩ := s.2; exact ⟨(PUnit.unit, j), Subtype.ext hj⟩⟩)
    (continuous_prod_of_discrete_right.mpr fun _ => continuous_of_discreteTopology)

theorem pts_subsingleton (n : ℕ) (h0 : n ≠ 0) : Subsingleton (H coordPts n) := by
  have := copy_subsingleton (Y := PUnit) n (SingularHomology.contractible_homology_subsingleton _ n h0)
  exact (SingularHomology.homeomorphHomologyEquiv ptsHomeo n).symm.injective.subsingleton

/-- `H_{n+2}(ℙ²) ≅ H_{n+2}(ℙ², pts)`. -/
def ptsProjEquiv (n : ℕ) : H (CP 2) (n+2) ≃ₗ[ℤ] HR coordPts (n+2) :=
  pairProjectionEquiv _ (n+1) (pts_subsingleton _ (by omega)) (pts_subsingleton _ (by omega))

theorem ptsRel_subsingleton (n : ℕ) (h2 : n ≠ 2) (h4 : n ≠ 4) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    Subsingleton (HR coordPts n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have := plane_subsingleton (m+2) (by omega) h2 h4
  exact (ptsProjEquiv m).symm.injective.subsingleton

theorem excRel_subsingleton [ModelHypotheses] (n : ℕ) (h2 : n ≠ 2) (h4 : n ≠ 4) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    Subsingleton (HR excSet n) :=
  have := ptsRel_subsingleton n h2 h4 h0 h1
  (excRelEquiv n).injective.subsingleton

end Exceptional

/-! ### The pair sequence of the blowup -/

section BlowupSequence

theorem relativeMap_pairProjection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ) (y : H X n) :
    relativeMap f A B h n (pairProjection A n y) = pairProjection B n (Hmap f n y) := by
  rw [show relativeMap f A B h n (pairProjection A n y) =
    (HomologicalComplex.homologyMap (cokernel.π (SingularChains.singularChainMap (inclusion A)) ≫
      relativeComplexMap f A B h) n).hom y by rw [HomologicalComplex.homologyMap_comp]; rfl,
    relativeComplexMap_quotient, HomologicalComplex.homologyMap_comp]
  rfl

/-- The map of pair sequences induced by a map of pairs. -/
def pairSequenceMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (A : Set X)
    (B : Set Y) (h : Set.MapsTo f A B) : relativeSequence A ⟶ relativeSequence B where
  τ₁ := SingularChains.singularChainMap (pairRestrict f h)
  τ₂ := SingularChains.singularChainMap f
  τ₃ := relativeComplexMap f A B h
  comm₁₂ := (chainMap_inclusion_comp f A B h).symm
  comm₂₃ := (relativeComplexMap_quotient f A B h).symm

theorem relativeBoundary_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ) (a : HR A (n+1)) :
    Hmap (pairRestrict f h) n (relativeBoundary A n a) = relativeBoundary B n (relativeMap f A B h (n+1) a) :=
  LinearMap.congr_fun (connectingMap_naturality (relativeSequence_shortExact A) (pairSequenceMap f A B h)
    (relativeSequence_shortExact B) n) a

theorem relativeBoundary_projection {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) (y : H X (n+1)) :
    relativeBoundary A n (pairProjection A (n+1) y) = 0 := by
  have := exact_at_rightHomology (relativeSequence_shortExact A) n
  have hy : pairProjection A (n+1) y ∈ LinearMap.ker (connectingMap (relativeSequence_shortExact A) n) := by
    rw [← this]; exact ⟨y, rfl⟩
  exact hy

theorem pts_boundary_injective : Function.Injective (relativeBoundary coordPts 0) := by
  rw [← LinearMap.ker_eq_bot]
  show LinearMap.ker (connectingMap (relativeSequence_shortExact coordPts) 0) = ⊥
  rw [← exact_at_rightHomology (relativeSequence_shortExact coordPts) 0, LinearMap.range_eq_bot]
  have := plane_subsingleton 1 (by norm_num) (by norm_num) (by norm_num)
  have : Subsingleton ((relativeSequence coordPts).X₂.homology (0+1)) := this
  exact LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero]; rfl

instance pathConnectedSpace_cubeN (n : ℕ) : PathConnectedSpace (Fin n → unitInterval) := by
  have : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact ⟨⟨0⟩, fun x y => ⟨Path.pi fun i => PathConnectedSpace.somePath (x i) (y i)⟩⟩

instance pathConnectedSpace_CP1 : PathConnectedSpace (CP 1) :=
  isCubeCollapse_squareLine.1.pathConnectedSpace squareProjectiveLine.continuous

theorem copy_map_injective {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (g : C(Y, Y')) (n : ℕ)
    (hg : Function.Injective (Hmap g n)) : Function.Injective (Hmap (g.prodMap (ContinuousMap.id (Fin 3))) n) := by
  intro a b e
  obtain ⟨f, rfl⟩ := (copySum_bijective Y n).2 a
  obtain ⟨f', rfl⟩ := (copySum_bijective Y n).2 b
  rw [copySum_natural, copySum_natural] at e
  have := (copySum_bijective Y' n).1 e
  rw [show f = f' from funext fun i => hg (congrFun this i)]

variable [ModelHypotheses]

/-- The blowdown restricted to the exceptional curves. -/
abbrev excRestrict : C(excSet, coordPts) := pairRestrict blowdown blowdown_mapsTo

theorem excRestrict_zero_injective : Function.Injective (Hmap excRestrict 0) := by
  let c : C(CP 1, PUnit) := ⟨fun _ => PUnit.unit, continuous_const⟩
  have hfac : excRestrict.comp (excHomeo : C(CP 1 × Fin 3, excSet)) =
      (ptsHomeo : C(PUnit × Fin 3, coordPts)).comp (c.prodMap (ContinuousMap.id (Fin 3))) := by
    ext q
    exact blowdown_curveMap q.2 q.1
  have hc : Function.Injective (Hmap c 0) := SphereHomology.singularHomologyMap_zero_injective c
  have h1 : Function.Injective (singularHomologyMap (excRestrict.comp (excHomeo : C(CP 1 × Fin 3, excSet))) 0) := by
    rw [hfac, SingularHomology.singularHomologyMap_comp, LinearMap.coe_comp]
    exact (SingularHomology.homeomorphHomologyEquiv ptsHomeo 0).injective.comp (copy_map_injective c 0 hc)
  rw [SingularHomology.singularHomologyMap_comp, LinearMap.coe_comp] at h1
  intro a b e
  obtain ⟨a', rfl⟩ := (SingularHomology.homeomorphHomologyEquiv excHomeo 0).surjective a
  obtain ⟨b', rfl⟩ := (SingularHomology.homeomorphHomologyEquiv excHomeo 0).surjective b
  exact congrArg _ (h1 e)

theorem surface_one_subsingleton : Subsingleton (H S 1) := by
  have hz : ∀ x : H S 1, x = 0 := fun x => by
    have hb := relativeBoundary_projection excSet 0 x
    have h2 := relativeBoundary_natural blowdown excSet coordPts blowdown_mapsTo 0 (pairProjection excSet 1 x)
    rw [hb, map_zero] at h2
    have h3 : relativeMap blowdown excSet coordPts blowdown_mapsTo 1 (pairProjection excSet 1 x) = 0 :=
      pts_boundary_injective (h2.symm.trans (map_zero _).symm)
    have h4 : pairProjection excSet 1 x = 0 := (excRelEquiv 1).injective (h3.trans (map_zero _).symm)
    obtain ⟨b, rfl⟩ := (pair_exact' excSet 1 x).mp h4
    have := exc_subsingleton 1 (by norm_num) (by norm_num)
    rw [Subsingleton.elim b 0, map_zero]
  exact ⟨fun a b => by rw [hz a, hz b]⟩

theorem blowdown_zero_bijective : Function.Bijective (Hmap blowdown 0) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hR0 : Subsingleton (HR excSet 0) := by
      have : Subsingleton (HR coordPts 0) :=
        pair_zero_subsingleton _ (inclusion_zero_surjective _ ⟨_, ⟨0, rfl⟩⟩)
      exact (excRelEquiv 0).injective.subsingleton
    obtain ⟨b, rfl⟩ := (pair_exact' excSet 0 x).mp (Subsingleton.elim _ _)
    have hcomm : (inclusion coordPts).comp excRestrict = blowdown.comp (inclusion excSet) := by ext; rfl
    have hb : Hmap (inclusion coordPts) 0 (Hmap excRestrict 0 b) = 0 := by
      rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, hcomm,
        SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply]; exact hx
    have hS := relativeSequence_shortExact coordPts
    have hm : Hmap excRestrict 0 b ∈ LinearMap.range (connectingMap hS 0) := by
      rw [exact_at_leftHomology hS 0]; exact hb
    obtain ⟨r, hr⟩ := hm
    obtain ⟨a, rfl⟩ := (excRelEquiv 1).surjective r
    have hn := relativeBoundary_natural blowdown excSet coordPts blowdown_mapsTo 0 a
    have hb' : b = relativeBoundary excSet 0 a :=
      excRestrict_zero_injective (hr.symm.trans hn.symm)
    rw [hb']
    have hS' := relativeSequence_shortExact excSet
    have : relativeBoundary excSet 0 a ∈ LinearMap.ker (homologyLinearMap (relativeSequence excSet).f 0) := by
      rw [← exact_at_leftHomology hS' 0]; exact ⟨a, rfl⟩
    exact this
  · intro y
    obtain ⟨s, hs⟩ := blowdown_surjective (coordPt 0)
    refine ⟨SingularHomology.connectedHomologyZeroEquiv (CP 2) y • SingularHomology.pointClass s, ?_⟩
    rw [map_zsmul, SingularHomology.singularHomologyMap_pointClass, hs]
    exact (SingularHomology.eq_zsmul_pointClass (coordPt 0) y).symm

theorem blowdown_four_bijective : Function.Bijective (Hmap blowdown 4) := by
  have hp : Function.Bijective (pairProjection excSet 4) :=
    (pairProjectionEquiv excSet 3 (exc_subsingleton 4 (by norm_num) (by norm_num))
      (exc_subsingleton 3 (by norm_num) (by norm_num))).bijective
  have he : ⇑(Hmap blowdown 4) = (ptsProjEquiv 2).symm ∘ (excRelEquiv 4) ∘ (pairProjection excSet 4) := by
    funext x
    simp only [Function.comp_apply]
    rw [LinearEquiv.eq_symm_apply]
    exact (relativeMap_pairProjection blowdown excSet coordPts blowdown_mapsTo 4 x).symm
  rw [he]
  exact (ptsProjEquiv 2).symm.bijective.comp ((excRelEquiv 4).bijective.comp hp)

theorem surface_subsingleton (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) (h4 : n ≠ 4) :
    Subsingleton (H S n) :=
  pair_subsingleton excSet n (exc_subsingleton n h0 h2) (excRel_subsingleton n h2 h4 h0 h1)

end BlowupSequence

/-! ### Degree two -/

section DegreeTwo

theorem isQuotientMap_mk1 : IsQuotientMap (Projectivization.mk' ℂ : {v : Fin 2 → ℂ // v ≠ 0} → CP 1) :=
  ⟨⟨rfl⟩, fun p => ⟨⟨p.rep, p.rep_nonzero⟩, Projectivization.mk_rep p⟩⟩

theorem lineHomotopyVec_ne_zero (t : ℝ) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (![v 0, v 1, -(((1 - t : ℝ)) : ℂ) * (v 0 + v 1)] : Fin 3 → ℂ) ≠ 0 := by
  intro h
  apply hv
  funext k; fin_cases k
  · simpa using congrFun h 0
  · simpa using congrFun h 1

/-- From the generic line to the line `z₂ = 0`. -/
def lineHomotopyMap (q : unitInterval × CP 1) : CP 2 :=
  Projectivization.mk ℂ _ (lineHomotopyVec_ne_zero q.1 q.2.rep_nonzero)

theorem lineHomotopyMap_mk (t : unitInterval) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    lineHomotopyMap (t, Projectivization.mk ℂ v hv) = Projectivization.mk ℂ _ (lineHomotopyVec_ne_zero t hv) := by
  obtain ⟨c, hc, h⟩ := rep_projMk hv
  rw [lineHomotopyMap, Projectivization.mk_eq_mk_iff']
  refine ⟨c, ?_⟩
  show _ = (![(Projectivization.mk ℂ v hv).rep 0, _, _] : Fin 3 → ℂ)
  rw [h]
  funext k; fin_cases k <;> simp; ring

theorem continuous_lineHomotopyMap : Continuous lineHomotopyMap := by
  refine isQuotientMap_mk1.continuous_lift_prod_right ?_
  have : (fun p : unitInterval × {v : Fin 2 → ℂ // v ≠ 0} => lineHomotopyMap (p.1, Projectivization.mk' ℂ p.2)) =
      fun p => Projectivization.mk ℂ _ (lineHomotopyVec_ne_zero p.1 p.2.2) := by
    funext p; exact lineHomotopyMap_mk p.1 p.2.1 p.2.2
  rw [this]
  refine continuous_projMk (continuous_pi fun k => ?_) _
  have h0 : Continuous fun p : unitInterval × {v : Fin 2 → ℂ // v ≠ 0} => p.2.1 0 :=
    (continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)
  have h1 : Continuous fun p : unitInterval × {v : Fin 2 → ℂ // v ≠ 0} => p.2.1 1 :=
    (continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases k
  · exact h0
  · exact h1
  · exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).neg.mul
      (h0.add h1)

theorem genericLine_homotopic :
    (⟨genericLinePoint, continuous_genericLinePoint⟩ : C(CP 1, CP 2)).Homotopic projectiveHyperplane :=
  ⟨{ toFun := lineHomotopyMap
     continuous_toFun := continuous_lineHomotopyMap
     map_zero_left := fun p => by
       show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
       congr 1; funext k; fin_cases k <;> simp; ring
     map_one_left := fun p => by
       show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
       congr 1; funext k; fin_cases k <;> simp }⟩

theorem planeLineCoordinate_hyperplane :
    planeLineCoordinate (Hmap projectiveHyperplane 2 projectiveLineClass) = 1 := by
  have := projectiveHomologyCoordinates_line
  rw [projectiveHomologyCoordinates_two] at this
  have h := congrFun this (0 : Fin 1)
  simpa using h

variable [ModelHypotheses]

/-- The degree-two blowdown coordinate. -/
def surfaceBase : H S 2 →ₗ[ℤ] ℤ := planeLineCoordinate.toLinearMap.comp (Hmap blowdown 2)

theorem blowdown_lineParam : blowdown.comp lineParam = ⟨genericLinePoint, continuous_genericLinePoint⟩ := by
  ext p
  show (surfaceBlowupHomeo (surfaceBlowupHomeo.symm (genericLineBlowup p))).1.1 = genericLinePoint p
  rw [Homeomorph.apply_symm_apply]; rfl

theorem surfaceBase_line : surfaceBase lineClass = 1 := by
  show planeLineCoordinate (Hmap blowdown 2 (Hmap lineParam 2 projectiveLineClass)) = 1
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, blowdown_lineParam,
    SingularHomology.homotopic_homologyMap genericLine_homotopic 2]
  exact planeLineCoordinate_hyperplane

/-- The class of the exceptional curve over `eⱼ`. -/
def excClass (j : Fin 3) : H S 2 :=
  Hmap (inclusion excSet) 2 (Hmap (excHomeo : C(CP 1 × Fin 3, excSet)) 2 (Hmap (copyIncl (CP 1) j) 2 projectiveLineClass))

theorem boundaryFundamentalClass_exc (j : Fin 3) : boundaryFundamentalClass (excIdx j) = excClass j := by
  rw [excClass, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, ← LinearMap.comp_apply,
    ← SingularHomology.singularHomologyMap_comp]
  rfl

theorem surfaceBase_incl (b : H excSet 2) : surfaceBase (Hmap (inclusion excSet) 2 b) = 0 := by
  have hcomm : (inclusion coordPts).comp excRestrict = blowdown.comp (inclusion excSet) := by ext; rfl
  show planeLineCoordinate (Hmap blowdown 2 (Hmap (inclusion excSet) 2 b)) = 0
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp, ← hcomm,
    SingularHomology.singularHomologyMap_comp, LinearMap.comp_apply]
  have := pts_subsingleton 2 (by norm_num)
  rw [Subsingleton.elim (Hmap excRestrict 2 b) 0, map_zero, map_zero]

theorem surfaceBase_ker (x : H S 2) (hx : surfaceBase x = 0) : ∃ b, Hmap (inclusion excSet) 2 b = x := by
  have h1 : Hmap blowdown 2 x = 0 := planeLineCoordinate.injective (hx.trans (map_zero _).symm)
  have h2 := relativeMap_pairProjection blowdown excSet coordPts blowdown_mapsTo 2 x
  rw [h1, map_zero] at h2
  have h3 : pairProjection excSet 2 x = 0 := (excRelEquiv 2).injective (h2.trans (map_zero _).symm)
  exact (pair_exact' excSet 2 x).mp h3

theorem excIncl_injective : Function.Injective (Hmap (inclusion excSet) 2) :=
  pairInclusion_injective excSet 2 (excRel_subsingleton 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The exceptional classes with integer weights. -/
def excWeights : (Fin 3 → ℤ) →+ H excSet 2 where
  toFun w := Hmap (excHomeo : C(CP 1 × Fin 3, excSet)) 2 (copySum (CP 1) 2 fun j => w j • projectiveLineClass)
  map_zero' := by
    show Hmap _ 2 (copySum (CP 1) 2 (fun j => (0 : ℤ) • projectiveLineClass)) = 0
    simp only [zero_zsmul]
    rw [show (fun _ : Fin 3 => (0 : H (CP 1) 2)) = 0 from rfl, map_zero, map_zero]
  map_add' w w' := by
    rw [← map_add, ← map_add]; congr 2; funext j; simp [add_zsmul]

theorem excWeights_bijective : Function.Bijective excWeights := by
  have hl : Function.Bijective fun w : Fin 3 → ℤ => fun j => w j • projectiveLineClass := by
    refine ⟨fun w w' e => funext fun j => ?_, fun f => ⟨fun j => lineDegree (f j), funext fun j => ?_⟩⟩
    · have := congrArg lineDegree (congrFun e j)
      simpa [map_zsmul, lineDegree_projectiveLineClass] using this
    · apply lineDegree.injective
      simp [map_zsmul, lineDegree_projectiveLineClass]
  exact (SingularHomology.homeomorphHomologyEquiv excHomeo 2).bijective.comp ((copySum_bijective _ 2).comp hl)

theorem excIncl_weights (w : Fin 3 → ℤ) :
    Hmap (inclusion excSet) 2 (excWeights w) = ∑ j, w j • excClass j := by
  show Hmap _ 2 (Hmap _ 2 (copySum (CP 1) 2 _)) = _
  rw [copySum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul]
  rfl

/-- The basis of `H₂(S)`. -/
def surfaceBasisMap : (Fin 4 → ℤ) →+ H S 2 where
  toFun v := ∑ i, v i • surfaceGenerator i
  map_zero' := by simp
  map_add' v v' := by simp [add_zsmul, Finset.sum_add_distrib]

theorem surfaceBasisMap_eq (v : Fin 4 → ℤ) :
    surfaceBasisMap v = v 0 • lineClass + Hmap (inclusion excSet) 2 (excWeights ![v 2, v 3, v 1]) := by
  rw [excIncl_weights]
  show ∑ i, v i • surfaceGenerator i = _
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, surfaceGenerator, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [show boundaryFundamentalClass 0 = excClass 2 from boundaryFundamentalClass_exc 2,
    show boundaryFundamentalClass 2 = excClass 0 from boundaryFundamentalClass_exc 0,
    show boundaryFundamentalClass 4 = excClass 1 from boundaryFundamentalClass_exc 1]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one]
  abel

theorem surfaceBasisMap_bijective : Function.Bijective surfaceBasisMap := by
  constructor
  · intro v v' e
    rw [surfaceBasisMap_eq, surfaceBasisMap_eq] at e
    have h0 := congrArg surfaceBase e
    rw [map_add, map_add, surfaceBase_incl, surfaceBase_incl, map_zsmul, map_zsmul, surfaceBase_line] at h0
    simp at h0
    rw [h0] at e
    have e2 := excWeights_bijective.1 (excIncl_injective (add_left_cancel e))
    have a2 := congrFun e2 0; have a3 := congrFun e2 1; have a1 := congrFun e2 2
    simp at a1 a2 a3
    funext i; fin_cases i
    · exact h0
    · exact a1
    · exact a2
    · exact a3
  · intro x
    obtain ⟨b, hb⟩ := surfaceBase_ker (x - surfaceBase x • lineClass) (by
      rw [map_sub, map_zsmul, surfaceBase_line]; simp)
    obtain ⟨w, rfl⟩ := excWeights_bijective.2 b
    refine ⟨![surfaceBase x, w 2, w 0, w 1], ?_⟩
    rw [surfaceBasisMap_eq]
    have hw : (![(![surfaceBase x, w 2, w 0, w 1] : Fin 4 → ℤ) 2, (![surfaceBase x, w 2, w 0, w 1] : Fin 4 → ℤ) 3,
        (![surfaceBase x, w 2, w 0, w 1] : Fin 4 → ℤ) 1] : Fin 3 → ℤ) = w := by
      funext j; fin_cases j <;> rfl
    rw [hw, hb]
    exact add_sub_cancel _ x

/-- The degree-two coordinates. -/
def surfaceTwoCoords : H S 2 ≃ₗ[ℤ] (Fin 4 → ℤ) :=
  intLinearEquiv (AddEquiv.ofBijective surfaceBasisMap surfaceBasisMap_bijective).symm

theorem surfaceTwoCoords_generator (i : Fin 4) : surfaceTwoCoords (surfaceGenerator i) = Pi.single i 1 := by
  rw [surfaceTwoCoords, intLinearEquiv_apply, AddEquiv.symm_apply_eq]
  show surfaceGenerator i = ∑ k, (Pi.single i 1 : Fin 4 → ℤ) k • surfaceGenerator k
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

end DegreeTwo

def surfaceHomologyCoordinates [ModelHypotheses] (n : ℕ) : H S n ≃ₗ[ℤ] (Fin (if n=0 ∨ n=4 then 1 else if n=2 then 4 else 0) → ℤ) :=
  match n with
  | 0 => (LinearEquiv.ofBijective _ blowdown_zero_bijective).trans (projectiveHomologyCoordinates 0)
  | 1 =>
    haveI := surface_one_subsingleton
    haveI : IsEmpty (Fin (if 1=0 ∨ 1=4 then 1 else if 1=2 then 4 else 0)) := by show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | 2 => surfaceTwoCoords
  | 3 =>
    haveI := surface_subsingleton 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    haveI : IsEmpty (Fin (if 3=0 ∨ 3=4 then 1 else if 3=2 then 4 else 0)) := by show IsEmpty (Fin 0); infer_instance
    LinearEquiv.ofSubsingleton _ _
  | 4 => (LinearEquiv.ofBijective _ blowdown_four_bijective).trans (projectiveHomologyCoordinates 4)
  | m + 5 =>
    haveI := surface_subsingleton (m + 5) (by omega) (by omega) (by omega) (by omega)
    haveI : IsEmpty (Fin (if m+5=0 ∨ m+5=4 then 1 else if m+5=2 then 4 else 0)) := by
      simp only [if_neg (by omega : ¬(m+5=0 ∨ m+5=4)), if_neg (by omega : ¬(m+5=2))]; exact Fin.isEmpty'
    LinearEquiv.ofSubsingleton _ _

section Cohomology

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

theorem surfaceHomology_one_projective [ModelHypotheses] : Module.Projective ℤ ((chains S).homology 1) := by
  have := surface_one_subsingleton
  exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → ℤ) (H S 1))

/-- The Kronecker evaluation in degree two. -/
def surfaceEvaluation [ModelHypotheses] : Hco S 2 ≃+ (H S 2 →ₗ[ℤ] ℤ) :=
  haveI := surfaceHomology_one_projective
  haveI := singularUliftIntCohomologyEvaluation_isIso_of_projective S 1
  (asIso (uliftIntCohomologyEvaluation (chains S) 1)).addCommGroupIsoToAddEquiv

/-- Multiplication by the intersection matrix, an involution. -/
def intersectionEquiv : (Fin 4 → ℤ) ≃+ (Fin 4 → ℤ) where
  toFun v := intersectionMatrix *ᵥ v
  invFun v := intersectionMatrix *ᵥ v
  left_inv v := by funext i; fin_cases i <;> simp [intersectionMatrix, Matrix.mulVec_diagonal]
  right_inv v := by funext i; fin_cases i <;> simp [intersectionMatrix, Matrix.mulVec_diagonal]
  map_add' v w := Matrix.mulVec_add _ _ _

theorem intersection_dot (v c : Fin 4 → ℤ) : (intersectionMatrix *ᵥ v) ⬝ᵥ c = v ⬝ᵥ (intersectionMatrix *ᵥ c) := by
  simp [intersectionMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]

end Cohomology

def surfaceCohomologyCoordinates [ModelHypotheses] : Hco S 2 ≃+ (Fin 4 → ℤ) :=
  surfaceEvaluation.trans ((dualCoords surfaceTwoCoords).trans intersectionEquiv)
theorem surfaceHomologyCoordinates_generators [ModelHypotheses] (i : Fin 4) :
  surfaceHomologyCoordinates 2 (surfaceGenerator i) = Pi.single i 1 :=
  surfaceTwoCoords_generator i

def surfaceDivisorCohomology [ModelHypotheses] (v : Fin 4 → ℤ) : Hco S 2 := (surfaceCohomologyCoordinates).symm v
theorem surfaceDivisorCohomology_intersection [ModelHypotheses] (v : Fin 4 → ℤ) (z : H S 2) :
  (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
    (SingularChains.singularComplex S) 1).hom (surfaceDivisorCohomology v) z =
  v ⬝ᵥ (intersectionMatrix *ᵥ surfaceHomologyCoordinates 2 z) := by
  have h := dualCoords_spec surfaceTwoCoords (surfaceEvaluation (surfaceDivisorCohomology v)) z
  have hd : dualCoords surfaceTwoCoords (surfaceEvaluation (surfaceDivisorCohomology v)) =
      intersectionMatrix *ᵥ v := by
    simp only [surfaceDivisorCohomology, surfaceCohomologyCoordinates, AddEquiv.symm_trans_apply,
      AddEquiv.apply_symm_apply]
    rfl
  rw [hd, intersection_dot] at h
  exact h

theorem surfaceHomologyCoordinates_top [ModelHypotheses] (a : H S 4) :
  projectiveHomologyCoordinates 4 (Hmap blowdown 4 a) = surfaceHomologyCoordinates 4 a := rfl

end Geometry.Toric.A2
