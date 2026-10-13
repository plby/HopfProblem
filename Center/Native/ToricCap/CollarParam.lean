/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Center.Native.ToricCap.Action
import Center.Native.CuspShear

/-!
# The logarithmic parametrisation of the torus part of the cap

Over `0 < |t| < 1` the torus `(ℂ^×)² × D^×` is parametrised by `(x, s, r) ∈ ℝ⁴ × ℝ × (0,1)`:
with `L = log r + 2πi s` (so `t = e^L`, `|t| = r`, `arg t = 2πs`) and `x = (z₀, z₁, y₂, y₃)` the
coordinates of the paper's lattice `Λ = ℤγ̃ ⊕ ℤũ ⊕ ℤw̃ ⊕ ℤd̃` (so `z ∈ Λ̄ ⊗ ℝ`, `y ∈ Λ_tor ⊗ ℝ`),

  `logParam (x, s, r) = (2πi y₂ - z₁ L, 2πi y₃ + z₀ L, L)`,   `param = exp ∘ logParam`.

This is the paper's identification of the fibre `(Λ_tor ⊗ ℂ)/(2πi Λ_tor + (log t) B₀ Λ̄)` with
`T⁴`, written with the exchange `-B₀ : (z₀, z₁) ↦ (-z₁, z₀)` so that one turn `s ↦ s + 1` of the
`t`-coordinate acts by the monodromy `M₀ = I + ι B₀ π` in the convention `(x, s) ∼ (M₀ x, s + 1)`
of the mapping torus (`param_M₀`; with `+B₀` it would be `M₀⁻¹`, the two differing by the fibre
automorphism `-1 ⊕ 1` of `Λ̄ ⊕ Λ_tor`).  Translating `x` by `l ∈ ℤ⁴` twists the torus point by
`(-l₁, l₀) ∈ ℤ²`, the action of `Λ̄` on `Y` (`param_add_int`).

The affine isotopy `isotopy s = -s c₀ - (s(s-1)/2)(M₀ - I) c₀` turns the affine cusp map
`g₀ = x ↦ M₀ x + c₀` into `M₀`: `affineParam (x, s, r) = param (x + isotopy s, s, r)` satisfies
`affineParam (g₀ x, s + 1, r) = affineParam (x, s, r)` (`affineParam_glue`), so it descends to
the mapping torus `MT(g₀)` of `Center/Native/CuspShear.lean`.

The module also proves that `logParam` is a homeomorphism of `ℝ⁴ × ℝ × (0,1)` onto the open set
`{Re w₂ < 0}` (explicit inverse `logInv`), hence `param` is an open map onto the torus part
`{u | uₖ ≠ 0, |u₂| < 1}` (`isOpenMap_param_on`, `exists_param_eq`), and the injectivity lemma
`param_twist_eq_same`: two parameter points with the same `(s, r)` whose torus points differ by
the `Λ̄`-twist differ by an integer vector.

Everything in this module is proved.
-/

open Topology Filter Set Complex

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The parametrisation -/

/-- The logarithm of the height coordinate, `L = log r + 2πi s`. -/
def logHeight (s r : ℝ) : ℂ := (Real.log r : ℂ) + 2 * Real.pi * s * I

/-- The logarithmic coordinates `(2πi x₂ - x₁ L, 2πi x₃ + x₀ L, L)`. -/
def logParam (p : (Fin 4 → ℝ) × ℝ × ℝ) : Fin 3 → ℂ :=
  ![2 * Real.pi * p.1 2 * I - p.1 1 * logHeight p.2.1 p.2.2,
    2 * Real.pi * p.1 3 * I + p.1 0 * logHeight p.2.1 p.2.2, logHeight p.2.1 p.2.2]

/-- The torus point of the parameters, `param = exp ∘ logParam`. -/
def param (p : (Fin 4 → ℝ) × ℝ × ℝ) : Fin 3 → ℂ := fun k => exp (logParam p k)

theorem param_ne_zero (p : (Fin 4 → ℝ) × ℝ × ℝ) (k : Fin 3) : param p k ≠ 0 := exp_ne_zero _

theorem logHeight_re (s r : ℝ) : (logHeight s r).re = Real.log r := by simp [logHeight]

theorem logHeight_im (s r : ℝ) : (logHeight s r).im = 2 * Real.pi * s := by simp [logHeight]

theorem logHeight_add_one (s r : ℝ) : logHeight (s + 1) r = logHeight s r + 2 * Real.pi * I := by
  simp only [logHeight]; push_cast; ring

theorem param_two (p : (Fin 4 → ℝ) × ℝ × ℝ) : param p 2 = exp (logHeight p.2.1 p.2.2) := rfl

theorem norm_param_two {p : (Fin 4 → ℝ) × ℝ × ℝ} (hr : 0 < p.2.2) : ‖param p 2‖ = p.2.2 := by
  rw [param_two, norm_exp, logHeight_re, Real.exp_log hr]

/-- The positive-radius region of the parameter space. -/
def posRadius : Set ((Fin 4 → ℝ) × ℝ × ℝ) := {p | 0 < p.2.2}

theorem isOpen_posRadius : IsOpen posRadius := isOpen_lt continuous_const (by fun_prop)

theorem continuousOn_logHeight : ContinuousOn (fun q : ℝ × ℝ => logHeight q.1 q.2) {q | 0 < q.2} := by
  unfold logHeight
  refine ContinuousOn.add ?_ (by fun_prop)
  exact continuous_ofReal.comp_continuousOn
    (Real.continuousOn_log.comp continuous_snd.continuousOn fun q hq => hq.ne')

theorem continuousOn_logParam : ContinuousOn logParam posRadius := by
  have hL : ContinuousOn (fun p : (Fin 4 → ℝ) × ℝ × ℝ => logHeight p.2.1 p.2.2) posRadius :=
    continuousOn_logHeight.comp continuous_snd.continuousOn fun p hp => hp
  unfold logParam
  refine continuousOn_pi.mpr fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact ContinuousOn.sub (by fun_prop) ((by fun_prop : Continuous fun p : (Fin 4 → ℝ) × ℝ × ℝ =>
      ((p.1 1 : ℝ) : ℂ)).continuousOn.mul hL)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
    exact ContinuousOn.add (by fun_prop) ((by fun_prop : Continuous fun p : (Fin 4 → ℝ) × ℝ × ℝ =>
      ((p.1 0 : ℝ) : ℂ)).continuousOn.mul hL)
  · simpa using hL

theorem continuousOn_param : ContinuousOn param posRadius :=
  continuousOn_pi.mpr fun k =>
    continuous_exp.comp_continuousOn ((continuous_apply k).comp_continuousOn continuousOn_logParam)

/-! ## Monodromy and lattice translations -/

/-- The nilpotent part `M₀ - I`: `(x₀, x₁, x₂, x₃) ↦ (0, 0, x₁, -x₀)`. -/
def nilpotent (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, x 1, -x 0]

theorem M₀ℝ_mulVec_eq (x : Fin 4 → ℝ) : M₀ℝ.mulVec x = x + nilpotent x := by
  rw [M₀ℝ_mulVec]; funext i; fin_cases i <;> simp [nilpotent] <;> ring

theorem nilpotent_nilpotent (x : Fin 4 → ℝ) : nilpotent (nilpotent x) = 0 := by
  funext i; fin_cases i <;> simp [nilpotent]

theorem nilpotent_add (x y : Fin 4 → ℝ) : nilpotent (x + y) = nilpotent x + nilpotent y := by
  funext i; fin_cases i <;> simp [nilpotent]
  ring

theorem nilpotent_smul (a : ℝ) (x : Fin 4 → ℝ) : nilpotent (a • x) = a • nilpotent x := by
  funext i; fin_cases i <;> simp [nilpotent]

theorem nilpotent_neg (x : Fin 4 → ℝ) : nilpotent (-x) = -nilpotent x := by
  funext i; fin_cases i <;> simp [nilpotent]

/-- One turn of the `t`-coordinate acts on the parameters by the monodromy `M₀`:
`param (M₀ x, s + 1, r) = param (x, s, r)`. -/
theorem param_M₀ (x : Fin 4 → ℝ) (s r : ℝ) :
    param (M₀ℝ.mulVec x, s + 1, r) = param (x, s, r) := by
  funext k
  fin_cases k
  · simp only [param, logParam, M₀ℝ_mulVec, logHeight_add_one, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    congr 1; push_cast; ring
  · simp only [param, logParam, M₀ℝ_mulVec, logHeight_add_one, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    congr 1; push_cast; ring
  · simp only [param, logParam, M₀ℝ_mulVec, logHeight_add_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact exp_eq_exp_iff_exists_int.mpr ⟨1, by push_cast; ring⟩

/-- Translating the parameters by an integer vector `l` twists the torus point by
`(-l₁, l₀)`: the action of `Λ̄`. -/
theorem param_add_int (x : Fin 4 → ℝ) (l : Fin 4 → ℤ) (s r : ℝ) :
    param (x + fun i => (l i : ℝ), s, r) = twist (-l 1, l 0) (param (x, s, r)) := by
  funext k
  fin_cases k
  · simp only [param, logParam, twist, Pi.add_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    rw [← exp_int_mul, ← exp_add]
    exact exp_eq_exp_iff_exists_int.mpr ⟨l 2, by push_cast; ring⟩
  · simp only [param, logParam, twist, Pi.add_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    rw [← exp_int_mul, ← exp_add]
    exact exp_eq_exp_iff_exists_int.mpr ⟨l 3, by push_cast; ring⟩
  · simp [param, logParam, twist]

/-- The affine isotopy `-s c₀ - (s(s-1)/2)(M₀ - I) c₀` from the affine cusp map to `M₀`. -/
def isotopy (s : ℝ) : Fin 4 → ℝ :=
  -(s • paperData.cuspShift) - ((s * (s - 1) / 2) • nilpotent paperData.cuspShift)

/-- The isotopy identity `isotopy (s + 1) = M₀ (isotopy s) - c₀`. -/
theorem isotopy_add_one (s : ℝ) :
    isotopy (s + 1) = M₀ℝ.mulVec (isotopy s) - paperData.cuspShift := by
  simp only [isotopy, M₀ℝ_mulVec_eq, sub_eq_add_neg, nilpotent_add, nilpotent_neg, nilpotent_smul,
    nilpotent_nilpotent, smul_zero, neg_zero, add_zero]
  funext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

@[fun_prop]
theorem continuous_isotopy : Continuous isotopy := by
  unfold isotopy; fun_prop

/-- The parametrisation of the torus part by the mapping-torus coordinates of the affine cusp
map: `param (x + isotopy s, s, r)`. -/
def affineParam (p : (Fin 4 → ℝ) × ℝ × ℝ) : Fin 3 → ℂ := param (p.1 + isotopy p.2.1, p.2.1, p.2.2)

theorem continuousOn_affineParam : ContinuousOn affineParam posRadius :=
  continuousOn_param.comp (f := fun p : (Fin 4 → ℝ) × ℝ × ℝ => (p.1 + isotopy p.2.1, p.2.1, p.2.2))
    (by unfold isotopy; fun_prop : Continuous fun p : (Fin 4 → ℝ) × ℝ × ℝ =>
      (p.1 + isotopy p.2.1, p.2.1, p.2.2)).continuousOn fun p hp => hp

theorem affineParam_ne_zero (p : (Fin 4 → ℝ) × ℝ × ℝ) (k : Fin 3) : affineParam p k ≠ 0 :=
  param_ne_zero _ k

theorem norm_affineParam_two {p : (Fin 4 → ℝ) × ℝ × ℝ} (hr : 0 < p.2.2) :
    ‖affineParam p 2‖ = p.2.2 := norm_param_two hr

theorem affineParam_two (p : (Fin 4 → ℝ) × ℝ × ℝ) :
    affineParam p 2 = exp (logHeight p.2.1 p.2.2) := rfl

/-- The gluing identity: the affine cusp map `g₀ = x ↦ M₀ x + c₀` with `s ↦ s + 1` fixes the
parametrisation. -/
theorem affineParam_glue (x : Fin 4 → ℝ) (s r : ℝ) :
    affineParam (M₀ℝ.mulVec x + paperData.cuspShift, s + 1, r) = affineParam (x, s, r) := by
  simp only [affineParam, isotopy_add_one]
  have : M₀ℝ.mulVec x + paperData.cuspShift + (M₀ℝ.mulVec (isotopy s) - paperData.cuspShift) =
      M₀ℝ.mulVec (x + isotopy s) := by
    rw [Matrix.mulVec_add]; abel
  rw [this, param_M₀]

theorem affineParam_add_int (x : Fin 4 → ℝ) (l : Fin 4 → ℤ) (s r : ℝ) :
    affineParam (x + fun i => (l i : ℝ), s, r) = twist (-l 1, l 0) (affineParam (x, s, r)) := by
  simp only [affineParam]
  rw [show x + (fun i => (l i : ℝ)) + isotopy s = (x + isotopy s) + fun i => (l i : ℝ) by abel]
  exact param_add_int _ l s r

/-! ## The inverse of the logarithmic coordinates -/

/-- The inverse of `logParam` on `{Re w₂ < 0}`. -/
def logInv (w : Fin 3 → ℂ) : (Fin 4 → ℝ) × ℝ × ℝ :=
  (![(w 1).re / (w 2).re, -(w 0).re / (w 2).re,
      ((w 0).im + (-(w 0).re / (w 2).re) * (w 2).im) / (2 * Real.pi),
      ((w 1).im - ((w 1).re / (w 2).re) * (w 2).im) / (2 * Real.pi)],
    (w 2).im / (2 * Real.pi), Real.exp (w 2).re)

theorem continuousOn_logInv : ContinuousOn logInv {w | (w 2).re < 0} := by
  have hne : ∀ w ∈ {w : Fin 3 → ℂ | (w 2).re < 0}, (w 2).re ≠ 0 := fun w hw => hw.ne
  have h2 : ∀ k : Fin 3, Continuous fun w : Fin 3 → ℂ => (w k).re :=
    fun k => continuous_re.comp (continuous_apply k)
  have h3 : ∀ k : Fin 3, Continuous fun w : Fin 3 → ℂ => (w k).im :=
    fun k => continuous_im.comp (continuous_apply k)
  unfold logInv
  refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
  · refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · exact (h2 1).continuousOn.div (h2 2).continuousOn hne
    · exact (h2 0).continuousOn.neg.div (h2 2).continuousOn hne
    · exact ((h3 0).continuousOn.add (((h2 0).continuousOn.neg.div (h2 2).continuousOn hne).mul
        (h3 2).continuousOn)).div_const _
    · exact ((h3 1).continuousOn.sub (((h2 1).continuousOn.div (h2 2).continuousOn hne).mul
        (h3 2).continuousOn)).div_const _
  · exact ((h3 2).div_const _).continuousOn
  · exact (Real.continuous_exp.comp (h2 2)).continuousOn

theorem logParam_re_im (p : (Fin 4 → ℝ) × ℝ × ℝ) :
    (logParam p 0).re = -p.1 1 * Real.log p.2.2 ∧
    (logParam p 0).im = 2 * Real.pi * p.1 2 - p.1 1 * (2 * Real.pi * p.2.1) ∧
    (logParam p 1).re = p.1 0 * Real.log p.2.2 ∧
    (logParam p 1).im = 2 * Real.pi * p.1 3 + p.1 0 * (2 * Real.pi * p.2.1) ∧
    (logParam p 2).re = Real.log p.2.2 ∧ (logParam p 2).im = 2 * Real.pi * p.2.1 := by
  simp only [logParam, logHeight]
  simp

/-- `logInv` is a left inverse of `logParam` on `{0 < r, r ≠ 1}`. -/
theorem logInv_logParam {p : (Fin 4 → ℝ) × ℝ × ℝ} (hr : 0 < p.2.2) (hr1 : p.2.2 ≠ 1) :
    logInv (logParam p) = p := by
  obtain ⟨h0r, h0i, h1r, h1i, h2r, h2i⟩ := logParam_re_im p
  have hlog : Real.log p.2.2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hr hr1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨x, s, r⟩ := p
  simp only at h0r h0i h1r h1i h2r h2i hlog hr ⊢
  simp only [logInv, h0r, h0i, h1r, h1i, h2r, h2i, Real.exp_log hr]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i <;> simp <;> field_simp <;> ring
  · simp

/-- `logParam` is a right inverse of `logInv` on `{Re w₂ < 0}`. -/
theorem logParam_logInv {w : Fin 3 → ℂ} (hw : (w 2).re < 0) : logParam (logInv w) = w := by
  have hne : (w 2).re ≠ 0 := hw.ne
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨h0r, h0i, h1r, h1i, h2r, h2i⟩ := logParam_re_im (logInv w)
  have hl : Real.log (logInv w).2.2 = (w 2).re := Real.log_exp _
  have c0 : logParam (logInv w) 0 = w 0 := by
    apply Complex.ext
    · rw [h0r, hl]; simp [logInv]; field_simp
    · rw [h0i]; simp [logInv]; field_simp; ring
  have c1 : logParam (logInv w) 1 = w 1 := by
    apply Complex.ext
    · rw [h1r, hl]; simp [logInv]; field_simp
    · rw [h1i]; simp [logInv]; field_simp; ring
  have c2 : logParam (logInv w) 2 = w 2 := by
    apply Complex.ext
    · rw [h2r, hl]
    · rw [h2i]; simp [logInv]; field_simp
  funext k
  fin_cases k
  · exact c0
  · exact c1
  · exact c2

/-- The image under `logParam` of an open subset of `ℝ⁴ × ℝ × (0,1)` is open. -/
theorem isOpen_logParam_image {U : Set ((Fin 4 → ℝ) × ℝ × ℝ)} (hU : IsOpen U)
    (hU' : ∀ p ∈ U, 0 < p.2.2 ∧ p.2.2 < 1) : IsOpen (logParam '' U) := by
  have : logParam '' U = {w | (w 2).re < 0} ∩ logInv ⁻¹' U := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hr, hr1⟩ := hU' p hp
      refine ⟨?_, ?_⟩
      · show (logParam p 2).re < 0
        rw [(logParam_re_im p).2.2.2.2.1]
        exact Real.log_neg hr hr1
      · show logInv (logParam p) ∈ U
        rw [logInv_logParam hr hr1.ne]; exact hp
    · rintro ⟨hw, hp⟩
      exact ⟨logInv w, hp, logParam_logInv hw⟩
  rw [this]
  exact continuousOn_logInv.isOpen_inter_preimage (isOpen_lt (continuous_re.comp (continuous_apply 2))
    continuous_const) hU

/-- The exponential map is open on `ℂ³`. -/
theorem isOpenMap_exp_pi : IsOpenMap fun w : Fin 3 → ℂ => fun k => exp (w k) :=
  IsOpenMap.piMap (fun _ => isOpenMap_exp) (by simp [Filter.cofinite_eq_bot])

/-- The parametrisation is open on `ℝ⁴ × ℝ × (0,1)`. -/
theorem isOpen_param_image {U : Set ((Fin 4 → ℝ) × ℝ × ℝ)} (hU : IsOpen U)
    (hU' : ∀ p ∈ U, 0 < p.2.2 ∧ p.2.2 < 1) : IsOpen (param '' U) := by
  have : param '' U = (fun w : Fin 3 → ℂ => fun k => exp (w k)) '' (logParam '' U) := by
    rw [Set.image_image]; rfl
  rw [this]
  exact isOpenMap_exp_pi _ (isOpen_logParam_image hU hU')

/-- The affine parametrisation is open on `ℝ⁴ × ℝ × (0,1)`. -/
theorem isOpen_affineParam_image {U : Set ((Fin 4 → ℝ) × ℝ × ℝ)} (hU : IsOpen U)
    (hU' : ∀ p ∈ U, 0 < p.2.2 ∧ p.2.2 < 1) : IsOpen (affineParam '' U) := by
  let e : (Fin 4 → ℝ) × ℝ × ℝ ≃ₜ (Fin 4 → ℝ) × ℝ × ℝ :=
    { toFun := fun p => (p.1 + isotopy p.2.1, p.2)
      invFun := fun p => (p.1 - isotopy p.2.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : affineParam '' U = param '' (e '' U) := by
    rw [Set.image_image]; rfl
  rw [this]
  refine isOpen_param_image (e.isOpenMap U hU) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hU' p hp

/-- Every torus point with `|u₂| < 1` is a value of the parametrisation. -/
theorem exists_param_eq {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (hu2 : ‖u 2‖ < 1) :
    ∃ p : (Fin 4 → ℝ) × ℝ × ℝ, 0 < p.2.2 ∧ p.2.2 < 1 ∧ param p = u := by
  set w : Fin 3 → ℂ := fun k => log (u k)
  have hw : (w 2).re < 0 := by
    show (log (u 2)).re < 0
    rw [log_re]
    exact Real.log_neg (norm_pos_iff.mpr (hu 2)) hu2
  refine ⟨logInv w, Real.exp_pos _, ?_, ?_⟩
  · show Real.exp (w 2).re < 1
    rw [Real.exp_lt_one_iff]; exact hw
  · funext k
    show exp (logParam (logInv w) k) = u k
    rw [logParam_logInv hw]
    exact exp_log (hu k)

theorem exists_affineParam_eq {u : Fin 3 → ℂ} (hu : ∀ k, u k ≠ 0) (hu2 : ‖u 2‖ < 1) :
    ∃ p : (Fin 4 → ℝ) × ℝ × ℝ, 0 < p.2.2 ∧ p.2.2 < 1 ∧ affineParam p = u := by
  obtain ⟨⟨x, s, r⟩, hr, hr1, hp⟩ := exists_param_eq hu hu2
  exact ⟨(x - isotopy s, s, r), hr, hr1, by simp [affineParam, hp]⟩

/-! ## Injectivity -/

/-- Two real numbers with `exp (a + bI) = exp (a' + b'I)` have `a = a'` and `b' = b + 2πn`. -/
theorem exp_eq_exp_real_imag {z z' : ℂ} (h : exp z = exp z') :
    z.re = z'.re ∧ ∃ n : ℤ, z.im = z'.im + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨?_, n, ?_⟩
  · have := congrArg Complex.re hn; simpa using this
  · have := congrArg Complex.im hn; simpa using this

/-- The injectivity lemma: two parameter points with the same `(s, r)`, `0 < r < 1`, whose torus
points differ by the twist of `Λ̄`, differ by an integer vector. -/
theorem param_twist_eq_same {x x' : Fin 4 → ℝ} {s r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (μ : ℤ × ℤ) (h : twist μ (param (x, s, r)) = param (x', s, r)) :
    ∃ l : Fin 4 → ℤ, x' = x + fun i => (l i : ℝ) := by
  have hlog : Real.log r ≠ 0 := (Real.log_neg hr hr1).ne
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  -- the first coordinate
  have h0 := congrFun h 0
  simp only [twist, param, Matrix.cons_val_zero] at h0
  rw [← exp_int_mul, ← exp_add] at h0
  obtain ⟨e0, n0, hn0⟩ := exp_eq_exp_real_imag h0
  -- the second coordinate
  have h1 := congrFun h 1
  simp only [twist, param, Matrix.cons_val_one] at h1
  rw [← exp_int_mul, ← exp_add] at h1
  obtain ⟨e1, n1, hn1⟩ := exp_eq_exp_real_imag h1
  simp only [logParam, logHeight] at e0 hn0 e1 hn1
  simp at e0 hn0 e1 hn1
  -- real parts: `x'₁ = x₁ - μ₁`, `x'₀ = x₀ + μ₂`
  have hx1 : x' 1 = x 1 - μ.1 := by
    have : (x' 1 - (x 1 - μ.1)) * Real.log r = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hlog
  have hx0 : x' 0 = x 0 + μ.2 := by
    have : (x' 0 - (x 0 + μ.2)) * Real.log r = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hlog
  -- imaginary parts: `x'₂ = x₂ - n₀`, `x'₃ = x₃ - n₁`
  have hx2 : x' 2 = x 2 - n0 := by
    rw [hx1] at hn0
    have : (x' 2 - (x 2 - n0)) * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpi
  have hx3 : x' 3 = x 3 - n1 := by
    rw [hx0] at hn1
    have : (x' 3 - (x 3 - n1)) * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpi
  refine ⟨![μ.2, -μ.1, -n0, -n1], ?_⟩
  funext i
  fin_cases i <;> simp [hx0, hx1, hx2, hx3] <;> ring

theorem affineParam_twist_eq_same {x x' : Fin 4 → ℝ} {s r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (μ : ℤ × ℤ) (h : twist μ (affineParam (x, s, r)) = affineParam (x', s, r)) :
    ∃ l : Fin 4 → ℤ, x' = x + fun i => (l i : ℝ) := by
  obtain ⟨l, hl⟩ := param_twist_eq_same hr hr1 μ h
  refine ⟨l, ?_⟩
  have : x' + isotopy s = x + isotopy s + fun i => (l i : ℝ) := hl
  have := congrArg (· - isotopy s) this
  rw [add_sub_cancel_right] at this
  rw [this]; abel

end Center.Native.ToricCap
