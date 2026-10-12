/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.BaseDiscrete
import Center.Native.CuspCoordinate

/-!
# The cusp stabiliser of `Γ` and precise invariance of the horoball (P3a)

In the horocyclic coordinate `w = cuspCoord z` every `g ∈ Γ` acts by a matrix
`N = cuspCoordMat · M · cuspCoordMat⁻¹` (`M` a matrix of `g`, determined up to sign), and `a₀` acts
by the translation `w ↦ w + 1/2`.  This module proves, from the discreteness of `Γ`
(`Center/Native/BaseDiscrete.lean`):

* **Shimizu's lemma** (`two_le_abs_entry`): if `N` does not fix `∞` (`N 1 0 ≠ 0`) then
  `|N 1 0| ≥ 2` — otherwise the conjugates `g_{n+1} = g_n a₀ g_n⁻¹` have lower-left entries
  `c_{n+1} = -c_n²/2 → 0` and converge to `a₀`, giving infinitely many distinct elements moving a
  point by less and less, against proper discontinuity;
* hence, for `R ≥ 1/2`, an element moving a point of the horoball `B_R` into `B_R` fixes `∞`
  (`im (N w) ≤ 1/(4 im w) < 1/2`);
* the elements fixing `∞` act by translations (a hyperbolic element fixing `∞` would conjugate
  `a₀` to arbitrarily small translations), and the translation amounts form a discrete subgroup
  `t₀ ℤ` of `ℝ` containing `1/2`; `t₀ = 1/2` because a translation by `0 < t < 1/4` moves the cusp
  strip of the free region `pingRegion` into itself (its width at the cusp is `1/4`), and a
  translation by `1/4` would be a square root of `a₀`, impossible in `Γ → ℤ/4`, `a₁ ↦ 0`,
  `a₂ ↦ 1` (where `a₀ ↦ 3` is not a square).

So `Stab_Γ(c₁) = ⟨a₀⟩` and `HoroballPreciselyInvariant R` holds for every `R ≥ 1/2`
(`horoballPreciselyInvariant`): placeholder P3a is discharged.
-/

open Complex UpperHalfPlane Topology Filter Set
open scoped MatrixGroups Pointwise

noncomputable section

namespace Center.Native

/-! ## Matrices of the elements of `Γ` -/

/-- Every element of `Γ` acts through some matrix of `SL(2,ℝ)`. -/
theorem exists_sl_of_baseAction (g : Γ) : ∃ M : SL(2, ℝ), baseAction g = slToHomeo M := by
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    refine ⟨ell₁ ^ m.toAdd.val, ?_⟩
    conv_lhs => rw [Multiplicative.zmod_eq_pow m]
    rw [map_pow, ← a₁, map_pow, baseAction_a₁, ← map_pow]
  | inr m =>
    refine ⟨ell₂ ^ m.toAdd.val, ?_⟩
    conv_lhs => rw [Multiplicative.zmod_eq_pow m]
    rw [map_pow, ← a₂, map_pow, baseAction_a₂, ← map_pow]
  | mul x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨N, hN⟩ := hy
    exact ⟨M * N, by rw [map_mul, hM, hN, map_mul]⟩

theorem slToHomeo_neg (M : SL(2, ℝ)) : slToHomeo (-M) = slToHomeo M :=
  Homeomorph.ext fun z => by rw [slToHomeo_apply, slToHomeo_apply]; exact sl_neg_smul M z

/-- A matrix acting trivially on `ℍ` is `±1`. -/
theorem eq_one_or_neg_one_of_slToHomeo_eq_one {N : SL(2, ℝ)} (h : slToHomeo N = 1) :
    N = 1 ∨ N = -1 := by
  have h1 : ((N • UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := by
    have := congrArg (fun f : ℍ ≃ₜ ℍ => (f UpperHalfPlane.I : ℂ)) h
    simpa using this
  set z₂ : ℍ := ⟨2 * Complex.I, by simp⟩
  have h2 : ((N • z₂ : ℍ) : ℂ) = 2 * Complex.I := by
    have := congrArg (fun f : ℍ ≃ₜ ℍ => (f z₂ : ℂ)) h
    simpa [z₂] using this
  rw [coe_specialLinearGroup_apply] at h1 h2
  simp only [Algebra.algebraMap_self, RingHom.id_apply, UpperHalfPlane.coe_I] at h1 h2
  have hdet := N.2
  rw [Matrix.det_fin_two] at hdet
  have hd1 : ((N 1 0 : ℝ) : ℂ) * Complex.I + ((N 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rw [hre, him] at hdet
    simp at hdet
  have hd2 : ((N 1 0 : ℝ) : ℂ) * (2 * Complex.I) + ((N 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rw [hre, him] at hdet
    simp at hdet
  have hz₂ : (z₂ : ℂ) = 2 * Complex.I := rfl
  rw [hz₂] at h2
  rw [div_eq_iff hd1] at h1
  rw [div_eq_iff hd2] at h2
  -- real and imaginary parts
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h1
  have e3 := congrArg Complex.re h2
  have e4 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at e1 e2 e3 e4
  have hb : N 0 1 = -(N 1 0) := by nlinarith
  have hc : N 1 0 = 0 := by nlinarith
  have ha : N 0 0 = N 1 1 := by nlinarith
  rw [hc, ← ha] at hdet
  simp only [hb, hc, neg_zero, mul_zero, sub_zero] at hdet
  have hsq : N 0 0 = 1 ∨ N 0 0 = -1 := by
    rcases mul_self_eq_one_iff.mp hdet with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hsq with h | h
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, hb, hc, ← ha]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h, hb, hc, ← ha]

/-- Two matrices with the same action differ by a sign. -/
theorem eq_or_eq_neg_of_slToHomeo_eq {M M' : SL(2, ℝ)} (h : slToHomeo M = slToHomeo M') :
    M' = M ∨ M' = -M := by
  have : slToHomeo (M⁻¹ * M') = 1 := by rw [map_mul, map_inv, ← h, inv_mul_cancel]
  rcases eq_one_or_neg_one_of_slToHomeo_eq_one this with h1 | h1
  · left; exact (inv_mul_eq_one.mp h1).symm
  · right
    have := congrArg (M * ·) h1
    simpa [mul_neg] using this

/-! ## No sequence of distinct elements moves a point less and less -/

/-- Proper discontinuity in the form used below: a sequence of pairwise distinct elements of `Γ`
cannot move a point `z₀` to a sequence converging to `z₀`. -/
theorem not_tendsto_of_injective {γ : ℕ → Γ} (hγ : Function.Injective γ) (z₀ : ℍ)
    (h : Tendsto (fun n => γ n • z₀) atTop (𝓝 z₀)) : False := by
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (T := ℍ)
    (isCompact_closedBall z₀ 1) (isCompact_closedBall z₀ 1)
  have hev : ∀ᶠ n in atTop, γ n • z₀ ∈ Metric.closedBall z₀ 1 :=
    h (Metric.closedBall_mem_nhds z₀ one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsub : γ '' Set.Ici N ⊆ {g : Γ | ((g • ·) '' Metric.closedBall z₀ 1 ∩
      Metric.closedBall z₀ 1).Nonempty} := by
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨γ n • z₀, ⟨z₀, Metric.mem_closedBall_self zero_le_one, rfl⟩, hN n hn⟩
  have hinf : (γ '' Set.Ici N).Infinite :=
    (Set.Ici_infinite N).image (hγ.injOn)
  exact hinf (hfin.subset hsub)

/-! ## Acting through a matrix in the horocyclic coordinate -/

/-- `g ∈ Γ` acts in the horocyclic coordinate through the matrix `N`. -/
def ActsAs (g : Γ) (N : SL(2, ℝ)) : Prop :=
  baseAction g = slToHomeo (cuspCoordMat⁻¹ * N * cuspCoordMat)

theorem exists_actsAs (g : Γ) : ∃ N, ActsAs g N := by
  obtain ⟨M, hM⟩ := exists_sl_of_baseAction g
  refine ⟨cuspCoordMat * M * cuspCoordMat⁻¹, ?_⟩
  rw [ActsAs, hM]
  congr 1
  group

theorem ActsAs.mul {g h : Γ} {N N' : SL(2, ℝ)} (hg : ActsAs g N) (hh : ActsAs h N') :
    ActsAs (g * h) (N * N') := by
  rw [ActsAs, map_mul, hg, hh, ← map_mul]
  congr 1
  group

theorem ActsAs.inv {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) : ActsAs g⁻¹ N⁻¹ := by
  rw [ActsAs, map_inv, hg, ← map_inv]
  congr 1
  group

theorem ActsAs.neg {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) : ActsAs g (-N) := by
  rw [ActsAs, hg, mul_neg, neg_mul, slToHomeo_neg]

theorem ActsAs.pow {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (n : ℕ) : ActsAs (g ^ n) (N ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ActsAs, map_one, mul_one, inv_mul_cancel, map_one]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hg

theorem actsAs_a₀ : ActsAs a₀ halfTranslation := by
  rw [ActsAs, baseAction_a₀]
  have h : ell₀ = cuspCoordMat⁻¹ * (-halfTranslation * cuspCoordMat) := by
    rw [← cuspCoordMat_mul_ell₀, inv_mul_cancel_left]
  rw [h, show cuspCoordMat⁻¹ * (-halfTranslation * cuspCoordMat) =
    -(cuspCoordMat⁻¹ * halfTranslation * cuspCoordMat) by simp [mul_assoc, mul_neg, neg_mul],
    slToHomeo_neg]

/-- The action in the coordinate. -/
theorem ActsAs.cuspCoord_smul {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (z : ℍ) :
    cuspCoord (baseAction g z) = N • cuspCoord z := by
  rw [hg, slToHomeo_apply, cuspCoord_apply, cuspCoord_apply, ← mul_smul, ← mul_smul]
  congr 1
  group

theorem ActsAs.eq_or_eq_neg {g : Γ} {N N' : SL(2, ℝ)} (h : ActsAs g N) (h' : ActsAs g N') :
    N' = N ∨ N' = -N := by
  rw [ActsAs] at h h'
  rcases eq_or_eq_neg_of_slToHomeo_eq (h.symm.trans h') with e | e
  · left
    have := congrArg (fun X => cuspCoordMat * X * cuspCoordMat⁻¹) e
    simpa [mul_assoc] using this
  · right
    have := congrArg (fun X => cuspCoordMat * X * cuspCoordMat⁻¹) e
    simpa [mul_assoc, mul_neg, neg_mul] using this

theorem ActsAs.eq_of_eq {g g' : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (h' : ActsAs g' N) : g = g' :=
  baseAction_injective (h.trans h'.symm)

/-- The action formula, in `ℂ`. -/
theorem ActsAs.coe_cuspCoord {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (z : ℍ) :
    (cuspCoord (baseAction g z) : ℂ) =
      ((N 0 0 : ℂ) * cuspCoord z + N 0 1) / ((N 1 0 : ℂ) * cuspCoord z + N 1 1) := by
  rw [hg.cuspCoord_smul, coe_specialLinearGroup_apply]
  simp

/-! ## Shimizu's lemma -/

/-- The entries of `P · T · P⁻¹`. -/
theorem conj_halfTranslation_val (P : SL(2, ℝ)) :
    ((P * halfTranslation * P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![1 - P 0 0 * P 1 0 / 2, P 0 0 ^ 2 / 2; -(P 1 0 ^ 2 / 2), 1 + P 0 0 * P 1 0 / 2] := by
  have hdet := P.2
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [halfTranslation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

namespace Shimizu

/-- The iterated conjugates `g_{n+1} = g_n a₀ g_n⁻¹`. -/
def seq (g : Γ) : ℕ → Γ
  | 0 => g
  | n + 1 => seq g n * a₀ * (seq g n)⁻¹

/-- Their matrices `P_{n+1} = P_n T P_n⁻¹`. -/
def mat (N : SL(2, ℝ)) : ℕ → SL(2, ℝ)
  | 0 => N
  | n + 1 => mat N n * halfTranslation * (mat N n)⁻¹

theorem seq_actsAs {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (n : ℕ) : ActsAs (seq g n) (mat N n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.mul actsAs_a₀).mul ih.inv

/-- The lower-left entries. -/
abbrev c (N : SL(2, ℝ)) (n : ℕ) : ℝ := mat N n 1 0
/-- The upper-left entries. -/
abbrev a (N : SL(2, ℝ)) (n : ℕ) : ℝ := mat N n 0 0
/-- The upper-right entries. -/
abbrev b (N : SL(2, ℝ)) (n : ℕ) : ℝ := mat N n 0 1
/-- The lower-right entries. -/
abbrev d (N : SL(2, ℝ)) (n : ℕ) : ℝ := mat N n 1 1

theorem c_succ (N : SL(2, ℝ)) (n : ℕ) : c N (n + 1) = -(c N n ^ 2 / 2) := by
  show (mat N n * halfTranslation * (mat N n)⁻¹ : SL(2, ℝ)) 1 0 = _
  rw [conj_halfTranslation_val]; rfl

theorem a_succ (N : SL(2, ℝ)) (n : ℕ) : a N (n + 1) = 1 - a N n * c N n / 2 := by
  show (mat N n * halfTranslation * (mat N n)⁻¹ : SL(2, ℝ)) 0 0 = _
  rw [conj_halfTranslation_val]; rfl

theorem b_succ (N : SL(2, ℝ)) (n : ℕ) : b N (n + 1) = a N n ^ 2 / 2 := by
  show (mat N n * halfTranslation * (mat N n)⁻¹ : SL(2, ℝ)) 0 1 = _
  rw [conj_halfTranslation_val]; rfl

theorem d_succ (N : SL(2, ℝ)) (n : ℕ) : d N (n + 1) = 1 + a N n * c N n / 2 := by
  show (mat N n * halfTranslation * (mat N n)⁻¹ : SL(2, ℝ)) 1 1 = _
  rw [conj_halfTranslation_val]; rfl

theorem abs_c_succ (N : SL(2, ℝ)) (n : ℕ) : |c N (n + 1)| = |c N n| ^ 2 / 2 := by
  rw [c_succ, abs_neg, abs_div, abs_pow]; norm_num

/-- Under `0 < |c₀| < 2` the entries `|c_n|` stay in `(0, 2)` and strictly decrease. -/
theorem abs_c_lt_two {N : SL(2, ℝ)} (h0 : c N 0 ≠ 0) (h2 : |c N 0| < 2) (n : ℕ) :
    0 < |c N n| ∧ |c N n| < 2 := by
  induction n with
  | zero => exact ⟨abs_pos.mpr h0, h2⟩
  | succ n ih =>
    rw [abs_c_succ]
    constructor
    · exact div_pos (pow_pos ih.1 2) two_pos
    · nlinarith [ih.1, ih.2]

theorem abs_c_succ_lt {N : SL(2, ℝ)} (h0 : c N 0 ≠ 0) (h2 : |c N 0| < 2) (n : ℕ) :
    |c N (n + 1)| < |c N n| := by
  obtain ⟨hp, hl⟩ := abs_c_lt_two h0 h2 n
  rw [abs_c_succ]
  nlinarith

theorem strictAnti_abs_c {N : SL(2, ℝ)} (h0 : c N 0 ≠ 0) (h2 : |c N 0| < 2) :
    StrictAnti fun n => |c N n| :=
  strictAnti_nat_of_succ_lt (abs_c_succ_lt h0 h2)

/-- The iterates are pairwise distinct elements of `Γ`. -/
theorem seq_injective {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (h0 : c N 0 ≠ 0)
    (h2 : |c N 0| < 2) : Function.Injective (seq g) := by
  intro n m hnm
  have h1 := seq_actsAs h n
  have h2' := seq_actsAs h m
  rw [hnm] at h1
  have : |c N n| = |c N m| := by
    rcases h1.eq_or_eq_neg h2' with e | e
    · show |mat N n 1 0| = |mat N m 1 0|; rw [e]
    · show |mat N n 1 0| = |mat N m 1 0|
      rw [e]
      simp
  exact (strictAnti_abs_c h0 h2).injective this

/-- `|c_n| ≤ |c_0| (|c_0|/2)^n`. -/
theorem abs_c_le {N : SL(2, ℝ)} (h0 : c N 0 ≠ 0) (h2 : |c N 0| < 2) (n : ℕ) :
    |c N n| ≤ |c N 0| * (|c N 0| / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [abs_c_succ, pow_succ]
    have hle : |c N n| ≤ |c N 0| := (strictAnti_abs_c h0 h2).antitone (Nat.zero_le n)
    have hp := (abs_c_lt_two h0 h2 n).1
    calc |c N n| ^ 2 / 2 = |c N n| * (|c N n| / 2) := by ring
      _ ≤ (|c N 0| * (|c N 0| / 2) ^ n) * (|c N 0| / 2) :=
          mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

theorem tendsto_c {N : SL(2, ℝ)} (h0 : c N 0 ≠ 0) (h2 : |c N 0| < 2) :
    Tendsto (fun n => |c N n|) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => abs_nonneg _) (abs_c_le h0 h2) ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ |c N 0| / 2)
    (by linarith)).const_mul |c N 0|
  simpa using this

/-! ### The small case: `|c₀| ≤ 1/2` -/

theorem quarter_pow_le_one (n : ℕ) : (1 / 4 : ℝ) ^ n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem abs_c_le_small {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) (n : ℕ) :
    |c N n| ≤ 1 / 2 * (1 / 4) ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [abs_c_succ, pow_succ]
    have hn : |c N n| ≤ 1 / 2 := ih.trans (by nlinarith [quarter_pow_le_one n])
    calc |c N n| ^ 2 / 2 = |c N n| * (|c N n| / 2) := by ring
      _ ≤ (1 / 2 * (1 / 4) ^ n) * (1 / 4) :=
          mul_le_mul ih (by linarith) (by positivity) (by positivity)
      _ = _ := by ring

theorem abs_c_le_half {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) (n : ℕ) : |c N n| ≤ 1 / 2 :=
  (abs_c_le_small h n).trans (by nlinarith [quarter_pow_le_one n])

theorem abs_a_le {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) (n : ℕ) : |a N n| ≤ |a N 0| + 2 := by
  induction n with
  | zero => linarith [abs_nonneg (a N 0)]
  | succ n ih =>
    rw [a_succ]
    have hc := abs_c_le_half h n
    calc |1 - a N n * c N n / 2| ≤ |1| + |a N n * c N n / 2| := abs_sub _ _
      _ = 1 + |a N n| * |c N n| / 2 := by rw [abs_one, abs_div, abs_mul]; norm_num
      _ ≤ 1 + (|a N 0| + 2) * (1 / 2) / 2 := by gcongr
      _ ≤ |a N 0| + 2 := by linarith [abs_nonneg (a N 0)]

theorem tendsto_c_small {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) : Tendsto (c N) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => 1 / 2 * (1 / 4 : ℝ) ^ n) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs]; exact abs_c_le_small h n
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (1 / 2 : ℝ)
    simpa using this

theorem tendsto_a_succ {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) :
    Tendsto (fun n => a N (n + 1)) atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (a := fun n => (|a N 0| + 2) * (1 / 2 * (1 / 4) ^ n) / 2)
    (fun n => ?_) ?_
  · rw [Real.norm_eq_abs, a_succ, show (1 : ℝ) - a N n * c N n / 2 - 1 = -(a N n * c N n / 2) by ring,
      abs_neg, abs_div, abs_mul]
    norm_num
    gcongr
    · exact abs_a_le h n
    · exact abs_c_le_small h n
  · have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (1 / 2 : ℝ)).const_mul (|a N 0| + 2) |>.div_const 2
    simpa using this

theorem tendsto_a {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) : Tendsto (a N) atTop (𝓝 1) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_a_succ h)

theorem tendsto_b {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) : Tendsto (b N) atTop (𝓝 (1 / 2)) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have := ((tendsto_a h).pow 2).div_const 2
  simp only [one_pow] at this
  refine this.congr fun n => ?_
  rw [b_succ]

theorem tendsto_d {N : SL(2, ℝ)} (h : |c N 0| ≤ 1 / 2) : Tendsto (d N) atTop (𝓝 1) := by
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  have := tendsto_const_nhds (x := (1 : ℝ)) |>.add (((tendsto_a h).mul (tendsto_c_small h)).div_const 2)
  simp only [mul_zero, zero_div, add_zero] at this
  refine this.congr fun n => ?_
  rw [d_succ]

/-- The elements `g_n a₀⁻¹`, which converge to `1`. -/
def seq' (g : Γ) (n : ℕ) : Γ := seq g n * a₀⁻¹

theorem seq'_injective {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (h0 : c N 0 ≠ 0)
    (h2 : |c N 0| < 2) : Function.Injective (seq' g) := by
  intro n m hnm
  exact seq_injective h h0 h2 (mul_right_cancel hnm)

theorem seq'_actsAs {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (n : ℕ) :
    ActsAs (seq' g n) (mat N n * halfTranslation⁻¹) :=
  (seq_actsAs h n).mul actsAs_a₀.inv

theorem halfTranslation_inv_val :
    ((halfTranslation⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, -(1 / 2); 0, 1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, halfTranslation, Matrix.adjugate_fin_two_of]
  simp

theorem mat_mul_halfTranslation_inv_val (N : SL(2, ℝ)) (n : ℕ) :
    ((mat N n * halfTranslation⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a N n, b N n - a N n / 2; c N n, d N n - c N n / 2] := by
  rw [Matrix.SpecialLinearGroup.coe_mul, halfTranslation_inv_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The base point `cuspCoord⁻¹ i`. -/
def basePoint : ℍ := cuspCoord.symm UpperHalfPlane.I

theorem tendsto_ofReal {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (x : ℂ)) :=
  (Complex.continuous_ofReal.tendsto x).comp h

/-- In the small case the elements `g_n a₀⁻¹` move the base point back to itself in the limit. -/
theorem tendsto_seq'_small {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (hh : |c N 0| ≤ 1 / 2) :
    Tendsto (fun n => seq' g n • basePoint) atTop (𝓝 basePoint) := by
  -- the coordinate formula
  have hcoe : ∀ n, ((cuspCoord (seq' g n • basePoint) : ℍ) : ℂ) =
      ((a N n : ℂ) * Complex.I + ((b N n - a N n / 2 : ℝ) : ℂ)) /
        ((c N n : ℂ) * Complex.I + ((d N n - c N n / 2 : ℝ) : ℂ)) := by
    intro n
    rw [Γ_smul_def, (seq'_actsAs h n).coe_cuspCoord, basePoint, Homeomorph.apply_symm_apply,
      UpperHalfPlane.coe_I]
    have e := mat_mul_halfTranslation_inv_val N n
    simp only [e, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.empty_val']
  -- convergence of the coordinates in `ℂ`
  have hlim : Tendsto (fun n => ((cuspCoord (seq' g n • basePoint) : ℍ) : ℂ)) atTop
      (𝓝 Complex.I) := by
    simp_rw [hcoe]
    have ha := tendsto_ofReal (tendsto_a hh)
    have hb := tendsto_ofReal ((tendsto_b hh).sub ((tendsto_a hh).div_const 2))
    have hc := tendsto_ofReal (tendsto_c_small hh)
    have hd := tendsto_ofReal ((tendsto_d hh).sub ((tendsto_c_small hh).div_const 2))
    have h1 : Tendsto (fun n => (a N n : ℂ) * Complex.I + ((b N n - a N n / 2 : ℝ) : ℂ)) atTop
        (𝓝 ((1 : ℝ) * Complex.I + ((1 / 2 - 1 / 2 : ℝ) : ℂ))) :=
      (ha.mul (tendsto_const_nhds (x := Complex.I))).add hb
    have h2 : Tendsto (fun n => (c N n : ℂ) * Complex.I + ((d N n - c N n / 2 : ℝ) : ℂ)) atTop
        (𝓝 ((0 : ℝ) * Complex.I + ((1 - 0 / 2 : ℝ) : ℂ))) :=
      (hc.mul (tendsto_const_nhds (x := Complex.I))).add hd
    have := h1.div h2 (by push_cast; norm_num)
    have hI : ((((1 : ℝ) : ℂ) * Complex.I + ((1 / 2 - 1 / 2 : ℝ) : ℂ)) /
        (((0 : ℝ) : ℂ) * Complex.I + ((1 - 0 / 2 : ℝ) : ℂ))) = Complex.I := by
      push_cast; norm_num
    rw [hI] at this
    exact this
  have hlim' : Tendsto (fun n => cuspCoord (seq' g n • basePoint)) atTop (𝓝 (cuspCoord basePoint)) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    simpa [basePoint, UpperHalfPlane.coe_I, Function.comp_def] using hlim
  have := (cuspCoord.symm.continuous.tendsto _).comp hlim'
  simpa [Function.comp_def] using this

theorem small_false {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (h0 : c N 0 ≠ 0)
    (hh : |c N 0| ≤ 1 / 2) : False :=
  not_tendsto_of_injective (seq'_injective h h0 (by linarith)) basePoint (tendsto_seq'_small h hh)

end Shimizu

/-- **Shimizu's lemma** for `Γ`: an element not fixing the cusp has `|c| ≥ 2` in the horocyclic
coordinate. -/
theorem two_le_abs_entry {g : Γ} {N : SL(2, ℝ)} (h : ActsAs g N) (h0 : N 1 0 ≠ 0) :
    2 ≤ |N 1 0| := by
  by_contra hlt
  rw [not_le] at hlt
  have h0' : Shimizu.c N 0 ≠ 0 := h0
  have h2 : |Shimizu.c N 0| < 2 := hlt
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (Shimizu.tendsto_c h0' h2)).2 (1 / 2) (by norm_num)).exists
  have hact := Shimizu.seq_actsAs h n
  have hn0 : Shimizu.c (Shimizu.mat N n) 0 ≠ 0 := by
    intro e
    have := (Shimizu.abs_c_lt_two h0' h2 n).1
    rw [show Shimizu.c N n = Shimizu.c (Shimizu.mat N n) 0 from rfl, e] at this
    simp at this
  exact Shimizu.small_false hact hn0 hn.le

/-! ## Elements moving the horoball into itself fix the cusp -/

/-- The imaginary part of the action in the coordinate: `im (N w) = im w / |c w + d|²`. -/
theorem im_cuspCoord_baseAction {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (z : ℍ) :
    (cuspCoord (baseAction g z)).im =
      (cuspCoord z).im / normSq ((N 1 0 : ℂ) * (cuspCoord z : ℂ) + N 1 1) := by
  have hdet := N.2
  rw [Matrix.det_fin_two] at hdet
  have hd : ((N 1 0 : ℝ) : ℂ) * (cuspCoord z : ℂ) + (N 1 1 : ℝ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
    have hy := (cuspCoord z).im_pos
    rw [UpperHalfPlane.coe_im] at him
    rcases mul_eq_zero.mp him with h | h
    · rw [h] at hre hdet; simp at hre; rw [hre] at hdet; simp at hdet
    · exact hy.ne' h
  rw [← UpperHalfPlane.coe_im, hg.coe_cuspCoord, Complex.div_im, div_sub_div_same]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero, UpperHalfPlane.coe_im]
  linear_combination ((cuspCoord z).im) * hdet

/-- For `R ≥ 1/2`, an element moving a point of `B_R` into `B_R` fixes the cusp
(`N 1 0 = 0`), by Shimizu's lemma. -/
theorem entry_eq_zero_of_mem_horoball {R : ℝ} (hR : 1 / 2 ≤ R) {g : Γ} {N : SL(2, ℝ)}
    (hg : ActsAs g N) {z : ℍ} (hz : z ∈ horoball R) (hgz : baseAction g z ∈ horoball R) :
    N 1 0 = 0 := by
  by_contra hc
  have h2 := two_le_abs_entry hg hc
  rw [mem_horoball_iff] at hz hgz
  rw [im_cuspCoord_baseAction hg] at hgz
  set y := (cuspCoord z).im with hy
  set x := (cuspCoord z).re
  have hypos : 0 < y := (cuspCoord z).im_pos
  have hns : normSq ((N 1 0 : ℂ) * (cuspCoord z : ℂ) + N 1 1) ≥ (N 1 0) ^ 2 * y ^ 2 := by
    simp only [normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
    nlinarith [sq_nonneg (N 1 0 * x + N 1 1)]
  have h4 : (4 : ℝ) ≤ (N 1 0) ^ 2 := by
    nlinarith [abs_nonneg (N 1 0), sq_abs (N 1 0)]
  have hpos : 0 < normSq ((N 1 0 : ℂ) * (cuspCoord z : ℂ) + N 1 1) := by nlinarith
  rw [lt_div_iff₀ hpos] at hgz
  nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg y)]

/-! ## Translations in the coordinate -/

/-- The translation `w ↦ w + t` as an element of `SL(2,ℝ)`. -/
def transl (t : ℝ) : SL(2, ℝ) := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem transl_val (t : ℝ) : ((transl t : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, t; 0, 1] :=
  rfl

theorem transl_zero : transl 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [transl]

theorem transl_add (s t : ℝ) : transl s * transl t = transl (s + t) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [transl, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem transl_inv (t : ℝ) : (transl t)⁻¹ = transl (-t) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_inv, transl_val, Matrix.adjugate_fin_two_of, transl_val]
  simp

theorem halfTranslation_eq : halfTranslation = transl (1 / 2) := rfl

theorem transl_ne_neg (s t : ℝ) : transl s ≠ -transl t := by
  intro h
  have := congrArg (fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, transl_val] at this
  simp at this
  norm_num at this

/-- Conjugating a translation by an upper-triangular matrix scales it by the square of the
diagonal entry. -/
theorem conj_transl (N : SL(2, ℝ)) (hc : N 1 0 = 0) (s : ℝ) :
    N * transl s * N⁻¹ = transl ((N 0 0) ^ 2 * s) := by
  have hdet := N.2
  rw [Matrix.det_fin_two, hc] at hdet
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transl, Matrix.mul_apply, Fin.sum_univ_two, hc] <;>
    first | ring1 | linear_combination hdet

theorem ActsAs.transl_coe {g : Γ} {t : ℝ} (hg : ActsAs g (transl t)) (z : ℍ) :
    ((cuspCoord (baseAction g z) : ℍ) : ℂ) = (cuspCoord z : ℂ) + t := by
  rw [hg.coe_cuspCoord]
  simp [transl]

/-- Translations by amounts tending to `0` move the base point back to itself. -/
theorem tendsto_basePoint_of_transl {δ : ℕ → Γ} {s : ℕ → ℝ} (hδ : ∀ n, ActsAs (δ n) (transl (s n)))
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => δ n • Shimizu.basePoint) atTop (𝓝 Shimizu.basePoint) := by
  have hlim : Tendsto (fun n => ((cuspCoord (δ n • Shimizu.basePoint) : ℍ) : ℂ)) atTop
      (𝓝 Complex.I) := by
    have : ∀ n, ((cuspCoord (δ n • Shimizu.basePoint) : ℍ) : ℂ) = Complex.I + (s n : ℂ) := by
      intro n
      rw [Γ_smul_def, (hδ n).transl_coe, Shimizu.basePoint, Homeomorph.apply_symm_apply,
        UpperHalfPlane.coe_I]
    simp_rw [this]
    have := (tendsto_const_nhds (x := Complex.I)).add (Shimizu.tendsto_ofReal hs)
    simpa using this
  have hlim' : Tendsto (fun n => cuspCoord (δ n • Shimizu.basePoint)) atTop
      (𝓝 (cuspCoord Shimizu.basePoint)) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    simpa [Shimizu.basePoint, UpperHalfPlane.coe_I, Function.comp_def] using hlim
  have := (cuspCoord.symm.continuous.tendsto _).comp hlim'
  simpa [Function.comp_def] using this

/-- A sequence of distinct translation amounts tending to `0` is impossible. -/
theorem not_tendsto_transl {δ : ℕ → Γ} {s : ℕ → ℝ} (hδ : ∀ n, ActsAs (δ n) (transl (s n)))
    (hs : Tendsto s atTop (𝓝 0)) (hinj : Function.Injective s) : False := by
  refine not_tendsto_of_injective ?_ Shimizu.basePoint (tendsto_basePoint_of_transl hδ hs)
  intro n m hnm
  apply hinj
  have h1 := hδ n
  rw [hnm] at h1
  rcases h1.eq_or_eq_neg (hδ m) with e | e
  · have := congrArg (fun M : SL(2, ℝ) => (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) e
    simpa [transl] using this.symm
  · exact absurd e (transl_ne_neg _ _)

/-! ## Elements fixing the cusp are translations -/

/-- An element fixing the cusp with `(N 0 0)² < 1` would conjugate `a₀` to arbitrarily small
translations. -/
theorem not_lt_one_of_entry_eq_zero {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (hc : N 1 0 = 0)
    (hq : (N 0 0) ^ 2 < 1) : False := by
  set q := (N 0 0) ^ 2 with hq_def
  have hdet := N.2
  rw [Matrix.det_fin_two, hc] at hdet
  have hq0 : 0 < q := by
    rw [hq_def]
    have : N 0 0 ≠ 0 := by intro h; rw [h] at hdet; simp at hdet
    positivity
  -- `g^n a₀ g^{-n}` acts as the translation by `q^n / 2`
  have hconj : ∀ n : ℕ, ActsAs (g ^ n * a₀ * (g ^ n)⁻¹) (transl (q ^ n * (1 / 2))) := by
    intro n
    induction n with
    | zero => simpa [halfTranslation_eq] using actsAs_a₀
    | succ n ih =>
      have := (hg.mul ih).mul hg.inv
      have e : g ^ (n + 1) * a₀ * (g ^ (n + 1))⁻¹ = g * (g ^ n * a₀ * (g ^ n)⁻¹) * g⁻¹ := by
        rw [pow_succ']; group
      rw [e, conj_transl N hc] at *
      convert this using 2
      rw [pow_succ]; ring
  refine not_tendsto_transl hconj ?_ ?_
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).mul_const (1 / 2 : ℝ)
    simpa using this
  · intro n m hnm
    have hanti : StrictAnti fun n : ℕ => q ^ n :=
      strictAnti_nat_of_succ_lt fun n => by
        rw [pow_succ]; exact mul_lt_of_lt_one_right (pow_pos hq0 n) hq
    exact hanti.injective (by simpa using hnm)

/-- The inverse of an upper-triangular matrix has the inverse diagonal entry. -/
theorem inv_entry_of_entry_eq_zero (N : SL(2, ℝ)) (hc : N 1 0 = 0) :
    (N⁻¹ : SL(2, ℝ)) 1 0 = 0 ∧ (N⁻¹ : SL(2, ℝ)) 0 0 = N 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [hc]

/-- An element fixing the cusp has `(N 0 0)² = 1`: it acts as a translation. -/
theorem sq_eq_one_of_entry_eq_zero {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (hc : N 1 0 = 0) :
    (N 0 0) ^ 2 = 1 := by
  have hdet := N.2
  rw [Matrix.det_fin_two, hc] at hdet
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_one_of_entry_eq_zero hg hc hlt
  · obtain ⟨hc', he⟩ := inv_entry_of_entry_eq_zero N hc
    refine not_lt_one_of_entry_eq_zero hg.inv hc' ?_
    rw [he]
    have ha : N 0 0 ≠ 0 := by intro h; rw [h] at hdet; simp at hdet
    have : N 1 1 = (N 0 0)⁻¹ := by field_simp; linarith
    rw [this, inv_pow]
    exact inv_lt_one_of_one_lt₀ hgt

/-- An element fixing the cusp acts as a translation (up to sign). -/
theorem exists_transl_of_entry_eq_zero {g : Γ} {N : SL(2, ℝ)} (hg : ActsAs g N) (hc : N 1 0 = 0) :
    ∃ t, ActsAs g (transl t) := by
  have hsq := sq_eq_one_of_entry_eq_zero hg hc
  have hdet := N.2
  rw [Matrix.det_fin_two, hc] at hdet
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · refine ⟨N 0 1, ?_⟩
    convert hg using 1
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transl, hc, h1] <;> nlinarith
  · refine ⟨-(N 0 1), ?_⟩
    have := hg.neg
    convert this using 1
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [transl, hc, h1] <;> nlinarith

/-! ## The translation subgroup -/

/-- The translation amounts of the elements of `Γ` fixing the cusp. -/
def translations : AddSubgroup ℝ where
  carrier := {t | ∃ g : Γ, ActsAs g (transl t)}
  zero_mem' := ⟨1, by rw [transl_zero]; show baseAction 1 = _; rw [map_one, mul_one, inv_mul_cancel, map_one]⟩
  add_mem' := by
    rintro s t ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g * h, by rw [← transl_add]; exact hg.mul hh⟩
  neg_mem' := by
    rintro t ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← transl_inv]; exact hg.inv⟩

theorem mem_translations {t : ℝ} : t ∈ translations ↔ ∃ g : Γ, ActsAs g (transl t) := Iff.rfl

theorem half_mem_translations : (1 / 2 : ℝ) ∈ translations := ⟨a₀, actsAs_a₀⟩

/-- The translation subgroup is not dense. -/
theorem not_dense_translations : ¬ Dense (translations : Set ℝ) := by
  intro hd
  -- choose `t n ∈ (1/(n+2), 1/(n+1))` in the subgroup
  have hex : ∀ n : ℕ, ∃ t ∈ translations, 1 / ((n : ℝ) + 2) < t ∧ t < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨t, ht, h1, h2⟩ := hd.exists_between (x := 1 / ((n : ℝ) + 2)) (y := 1 / ((n : ℝ) + 1))
      (by gcongr <;> linarith)
    exact ⟨t, ht, h1, h2⟩
  choose t ht h1 h2 using hex
  choose g hg using fun n => (mem_translations.mp (ht n))
  refine not_tendsto_transl hg ?_ ?_
  · refine squeeze_zero (fun n => (by linarith [h1 n, show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]))
      (fun n => (h2 n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · -- `n < m`: `t m < 1/(m+1) ≤ 1/(n+2) < t n`
      have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [h1 n, h2 m]
    · have hnm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [h1 m, h2 n]

/-- The translation subgroup is cyclic, generated by a positive `t₀` with `1/2 = m t₀`. -/
theorem exists_generator_translations :
    ∃ t₀ : ℝ, 0 < t₀ ∧ translations = AddSubgroup.zmultiples t₀ := by
  rcases AddSubgroup.dense_or_cyclic translations with hd | ⟨t₀, ht₀⟩
  · exact absurd hd not_dense_translations
  · rw [← AddSubgroup.zmultiples_eq_closure] at ht₀
    have hne : t₀ ≠ 0 := by
      intro h
      have := half_mem_translations
      rw [ht₀, h] at this
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp this
      simp at hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨-t₀, by linarith, ?_⟩
      rw [ht₀]
      ext x
      simp only [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨-k, by simp⟩
      · rintro ⟨k, rfl⟩; exact ⟨-k, by simp⟩
    · exact ⟨t₀, hgt, ht₀⟩

/-! ## The strip of the free region at the cusp -/

/-- The inverse horocyclic coordinate: `z = c₁ - 1/w`. -/
theorem coe_cuspCoord_symm (w : ℍ) : ((cuspCoord.symm w : ℍ) : ℂ) = c₁ - 1 / (w : ℂ) := by
  have h : cuspCoord.symm w = cuspCoordMat⁻¹ • w := by
    rw [cuspCoord.symm_apply_eq, cuspCoord_apply, ← mul_smul, mul_inv_cancel, one_smul]
  rw [h, coe_specialLinearGroup_apply, Matrix.SpecialLinearGroup.coe_inv, cuspCoordMat,
    Matrix.adjugate_fin_two_of]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
  have hw := UpperHalfPlane.ne_zero w
  push_cast
  field_simp
  rw [add_zero, div_neg, eq_comm, ← neg_eq_iff_eq_neg, mul_div_assoc, mul_div_cancel₀ _ hw]
  ring

/-- The point with horocyclic coordinate `s + Y i`. -/
def stripPoint (s Y : ℝ) (hY : 0 < Y) : ℍ :=
  cuspCoord.symm ⟨(s : ℂ) + (Y : ℂ) * Complex.I, by simpa using hY⟩

theorem cuspCoord_stripPoint (s Y : ℝ) (hY : 0 < Y) :
    ((cuspCoord (stripPoint s Y hY) : ℍ) : ℂ) = (s : ℂ) + (Y : ℂ) * Complex.I := by
  simp [stripPoint]

/-- A translation by `t` in the coordinate moves `stripPoint s Y` to `stripPoint (s + t) Y`. -/
theorem baseAction_stripPoint {g : Γ} {t : ℝ} (hg : ActsAs g (transl t)) (s Y : ℝ) (hY : 0 < Y) :
    baseAction g (stripPoint s Y hY) = stripPoint (s + t) Y hY := by
  apply cuspCoord.injective
  apply UpperHalfPlane.ext
  rw [hg.transl_coe, cuspCoord_stripPoint, cuspCoord_stripPoint]
  push_cast
  ring

/-- The strip `(√2 - 1)/4 < Re w < √2/4`, `Im w ≥ 1` lies in the free region. -/
theorem stripPoint_mem_pingRegion {s Y : ℝ} (hs1 : (√2 - 1) / 4 < s) (hs2 : s < √2 / 4)
    (hY : 1 ≤ Y) : stripPoint s Y (by linarith) ∈ pingRegion := by
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  have hY0 : 0 < Y := by linarith
  have hD : 0 < s ^ 2 + Y ^ 2 := by positivity
  -- the coordinates of the point
  have hz : ((stripPoint s Y hY0 : ℍ) : ℂ) = c₁ - 1 / ((s : ℂ) + (Y : ℂ) * Complex.I) := by
    rw [stripPoint, coe_cuspCoord_symm]
  have hw : (s : ℂ) + (Y : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, Complex.zero_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at this
    linarith
  have hns : normSq ((s : ℂ) + (Y : ℂ) * Complex.I) = s ^ 2 + Y ^ 2 := by
    simp [normSq_apply]; ring
  have hre : ((stripPoint s Y hY0 : ℍ) : ℂ).re = c₁ - s / (s ^ 2 + Y ^ 2) := by
    rw [hz, Complex.sub_re, one_div, Complex.inv_re, hns]; simp
  have him : ((stripPoint s Y hY0 : ℍ) : ℂ).im = Y / (s ^ 2 + Y ^ 2) := by
    rw [hz, Complex.sub_im, one_div, Complex.inv_im, hns]; simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero, add_zero,
      hre, him]
  · -- inside the large circle at `c₁`: `|1/w|² = 1/D < r₁²`
    have hD1 : 1 ≤ s ^ 2 + Y ^ 2 := by nlinarith
    rw [r₁]
    have e : (c₁ - s / (s ^ 2 + Y ^ 2) - c₁) * (c₁ - s / (s ^ 2 + Y ^ 2) - c₁) +
        Y / (s ^ 2 + Y ^ 2) * (Y / (s ^ 2 + Y ^ 2)) = 1 / (s ^ 2 + Y ^ 2) := by
      field_simp; ring
    rw [e]
    have : 1 / (s ^ 2 + Y ^ 2) ≤ 1 := by rw [div_le_one hD]; exact hD1
    nlinarith
  · -- inside the large circle at `-c₁`: `s > 1/(4 c₁)`
    rw [r₁, c₁]
    have hc : (0 : ℝ) < 1 + √2 := by positivity
    have e : (1 + √2 - s / (s ^ 2 + Y ^ 2) + (1 + √2)) * (1 + √2 - s / (s ^ 2 + Y ^ 2) + (1 + √2)) +
        Y / (s ^ 2 + Y ^ 2) * (Y / (s ^ 2 + Y ^ 2)) =
        4 * (1 + √2) ^ 2 + (1 - 4 * (1 + √2) * s) / (s ^ 2 + Y ^ 2) := by
      field_simp; ring
    rw [e]
    have : 1 - 4 * (1 + √2) * s < 0 := by nlinarith
    have : (1 - 4 * (1 + √2) * s) / (s ^ 2 + Y ^ 2) < 0 := div_neg_of_neg_of_pos this hD
    nlinarith
  · -- outside the small circle at `1`: `s < 1/(2√2)`
    rw [c₁]
    have e : (1 + √2 - s / (s ^ 2 + Y ^ 2) - 1) * (1 + √2 - s / (s ^ 2 + Y ^ 2) - 1) +
        Y / (s ^ 2 + Y ^ 2) * (Y / (s ^ 2 + Y ^ 2)) = 2 + (1 - 2 * √2 * s) / (s ^ 2 + Y ^ 2) := by
      field_simp; ring_nf; rw [show √2 ^ 2 = 2 by nlinarith]; ring
    rw [e]
    have : 0 < 1 - 2 * √2 * s := by nlinarith
    have : 0 < (1 - 2 * √2 * s) / (s ^ 2 + Y ^ 2) := div_pos this hD
    linarith
  · -- outside the small circle at `-1`
    rw [c₁]
    have e : (1 + √2 - s / (s ^ 2 + Y ^ 2) + 1) * (1 + √2 - s / (s ^ 2 + Y ^ 2) + 1) +
        Y / (s ^ 2 + Y ^ 2) * (Y / (s ^ 2 + Y ^ 2)) =
        (2 + √2) ^ 2 + (1 - 2 * (2 + √2) * s) / (s ^ 2 + Y ^ 2) := by
      field_simp; ring
    rw [e]
    have hD1 : 1 ≤ s ^ 2 + Y ^ 2 := by nlinarith
    have hs0 : 0 < s := by linarith
    have h3 : 1 - 2 * (2 + √2) * s > -(2 + √2) := by nlinarith
    have h4 : (1 - 2 * (2 + √2) * s) / (s ^ 2 + Y ^ 2) ≥ -(2 + √2) := by
      rw [ge_iff_le, le_div_iff₀ hD]
      nlinarith
    nlinarith

/-- No element of `Γ` is a translation by `0 < t < 1/4` in the coordinate: it would move the
strip of the free region into itself. -/
theorem not_translation_small {g : Γ} {t : ℝ} (hg : ActsAs g (transl t)) (ht0 : 0 < t)
    (ht1 : t < 1 / 4) : False := by
  obtain ⟨h2, h2l, h2u⟩ := sqrt2_facts
  set s : ℝ := (√2 - 1) / 4 + (1 / 4 - t) / 2 with hs
  have hs1 : (√2 - 1) / 4 < s := by rw [hs]; linarith
  have hs2 : s + t < √2 / 4 := by rw [hs]; linarith
  have hne : g ≠ 1 := by
    rintro rfl
    have := hg.transl_coe (stripPoint s 1 one_pos)
    rw [map_one] at this
    change ((cuspCoord (stripPoint s 1 one_pos) : ℍ) : ℂ) = _ + (t : ℂ) at this
    have := congrArg Complex.re this
    simp at this
    linarith
  have hmem : baseAction g (stripPoint s 1 one_pos) ∈ pingRegion := by
    rw [baseAction_stripPoint hg]
    exact stripPoint_mem_pingRegion (by linarith) hs2 le_rfl
  have hmem' : stripPoint s 1 one_pos ∈ pingRegion :=
    stripPoint_mem_pingRegion hs1 (by linarith) le_rfl
  exact (disjoint_smul_pingRegion g hne).le_bot ⟨⟨_, hmem', rfl⟩, hmem⟩

/-! ## No square root of `a₀` -/

/-- The character `Γ → ℤ/4`, `a₁ ↦ 0`, `a₂ ↦ 1`. -/
def parity : Γ →* Multiplicative (ZMod 4) :=
  Γ.lift 1 (Multiplicative.ofAdd 1) (by simp) (by decide)

theorem parity_a₀ : parity a₀ = Multiplicative.ofAdd 3 := by
  rw [a₀, map_inv, map_mul, parity, Γ.lift_a₁, Γ.lift_a₂]
  decide

theorem not_sq_eq_a₀ (g : Γ) : g ^ 2 ≠ a₀ := by
  intro h
  have := congrArg parity h
  rw [map_pow, parity_a₀] at this
  revert this
  generalize parity g = x
  revert x
  decide

/-! ## The cusp stabiliser is `⟨a₀⟩` -/

/-- The generator of the translation subgroup is `1/2`. -/
theorem translations_eq : translations = AddSubgroup.zmultiples (1 / 2 : ℝ) := by
  obtain ⟨t₀, ht₀, heq⟩ := exists_generator_translations
  have hhalf := half_mem_translations
  rw [heq] at hhalf
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hhalf
  simp only [zsmul_eq_mul] at hm
  have hm0 : 0 < m := by
    by_contra h
    push Not at h
    have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  obtain ⟨g₀, hg₀⟩ : ∃ g : Γ, ActsAs g (transl t₀) := by
    have : t₀ ∈ translations := by rw [heq]; exact AddSubgroup.mem_zmultiples t₀
    exact this
  have hm3 : m < 3 := by
    by_contra h
    push Not at h
    have : (3 : ℝ) ≤ m := by exact_mod_cast h
    exact not_translation_small hg₀ ht₀ (by nlinarith)
  have hm2 : m ≠ 2 := by
    rintro rfl
    have ht : t₀ = 1 / 4 := by norm_num at hm; linarith
    have hsq : ActsAs (g₀ ^ 2) (transl (1 / 2)) := by
      have := hg₀.pow 2
      rw [sq (transl t₀), transl_add, ht] at this
      convert this using 2
      norm_num
    exact not_sq_eq_a₀ g₀ (hsq.eq_of_eq actsAs_a₀)
  have hm1 : m = 1 := by omega
  rw [hm1] at hm
  simp at hm
  rw [heq, hm]
  norm_num

theorem actsAs_one : ActsAs 1 1 := by
  show baseAction 1 = _
  rw [map_one, mul_one, inv_mul_cancel, map_one]

theorem actsAs_a₀_zpow (k : ℤ) : ActsAs (a₀ ^ k) (transl (k / 2)) := by
  induction k using Int.induction_on with
  | zero => simpa [transl_zero] using actsAs_one
  | succ n ih =>
    rw [zpow_add_one]
    have := ih.mul actsAs_a₀
    rw [halfTranslation_eq, transl_add] at this
    convert this using 2
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one]
    have := ih.mul actsAs_a₀.inv
    rw [halfTranslation_eq, transl_inv, transl_add] at this
    convert this using 2
    push_cast; ring

/-- An element of `Γ` acting as a translation in the coordinate is a power of `a₀`. -/
theorem mem_zpowers_a₀_of_transl {g : Γ} {t : ℝ} (hg : ActsAs g (transl t)) :
    g ∈ Subgroup.zpowers a₀ := by
  have ht : t ∈ translations := ⟨g, hg⟩
  rw [translations_eq] at ht
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  have hk' : ActsAs (a₀ ^ k) (transl t) := by
    rw [← hk, zsmul_eq_mul]
    convert actsAs_a₀_zpow k using 2
    ring
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, hk'.eq_of_eq hg⟩

/-- **Precise invariance of the horoball** (placeholder P3a): for `R ≥ 1/2`, an element of `Γ`
moving a point of `B_R` into `B_R` is a power of the cusp loop. -/
theorem horoballPreciselyInvariant {R : ℝ} (hR : 1 / 2 ≤ R) : HoroballPreciselyInvariant R := by
  intro g z hz hgz
  obtain ⟨N, hN⟩ := exists_actsAs g
  have hc := entry_eq_zero_of_mem_horoball hR hN hz hgz
  obtain ⟨t, ht⟩ := exists_transl_of_entry_eq_zero hN hc
  exact mem_zpowers_a₀_of_transl ht

end Center.Native
