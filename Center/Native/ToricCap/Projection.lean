/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Center.Native.ToricCap.Collar
import Center.Native.ClosedCenterGluing

/-!
# The projection of the cap to the compactified base `ℍ/Γ ∪ {cusp}`

The paper's `f : X_ℓ → S²` restricted to the cap is the height `t` to the disc around the cusp
point.  In the horocyclic coordinates of `Center/Native/BaseCuspEnd.lean` the cusp end of the
base is `baseCuspEnd R (s, r) = [s/2 + iR/r]` with `s ∈ ℝ/ℤ` the circle coordinate and
`r ∈ (0,1)` the depth; the collar of the cap has `t = r e^{2πis}` (`capHeight_collar_mk`), so the
projection of a point `p` of the cap is

  `capProjection R p = baseCuspEnd R (arg t / 2π, |t|)`  for `t = t(p) ≠ 0`,   `cusp` for `t = 0`.

The angle `arg t / 2π ∈ ℝ/ℤ` is taken continuously through the circle (`angle`).  The projection
is continuous (`continuous_capProjection`): on the torus part it is a composition of continuous
maps, and at the central fibre every compact subset of `ℍ/Γ` is missed by the horoball end of
depth `< δ` for some `δ` (`exists_depth_of_isCompact`, from the closedness of the images of the
closed horoballs, `Center/Native/CuspEndProper.lean`, and the injectivity of the cusp end of the
base).  On the collar the projection is the cusp end of the base at `(mtProj q.1, q.2)`
(`capProjection_collar`), which is the field `CuspData.capProjection_collar`.

Everything in this module is proved.
-/

open Topology Filter Set Complex

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The angle of a nonzero complex number in `ℝ/ℤ` -/

theorem div_norm_mem_unitSphere {z : ℂ} (hz : z ≠ 0) : z / ‖z‖ ∈ Submonoid.unitSphere ℂ := by
  show z / ‖z‖ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, norm_real, Real.norm_eq_abs, abs_norm,
    div_self (norm_ne_zero_iff.mpr hz)]

/-- The unit vector `z/|z|` of a nonzero complex number, as a point of the circle (`1` at `0`). -/
def unitOf (z : ℂ) : Circle := if h : z = 0 then 1 else ⟨z / ‖z‖, div_norm_mem_unitSphere h⟩

theorem coe_unitOf {z : ℂ} (hz : z ≠ 0) : (unitOf z : ℂ) = z / ‖z‖ := by
  simp [unitOf, hz]

theorem continuousOn_unitOf : ContinuousOn unitOf {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : {z : ℂ | z ≠ 0}.domRestrict unitOf =
      fun z => ⟨(z : ℂ) / ‖(z : ℂ)‖, div_norm_mem_unitSphere z.2⟩ := by
    funext z
    apply Circle.ext
    exact coe_unitOf z.2
  rw [this]
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.div (continuous_ofReal.comp continuous_subtype_val.norm)
    fun z => by exact_mod_cast norm_ne_zero_iff.mpr z.2

/-- The angle `arg z / 2π ∈ ℝ/ℤ` of a nonzero complex number. -/
def angle (z : ℂ) : Circle₁ := (AddCircle.homeomorphCircle one_ne_zero).symm (unitOf z)

theorem continuousOn_angle : ContinuousOn angle {z | z ≠ 0} :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp_continuousOn continuousOn_unitOf

/-- The angle of `e^{log r + 2πis}` is `s mod 1`. -/
theorem angle_exp_logHeight (s : ℝ) {r : ℝ} (hr : 0 < r) :
    angle (exp (logHeight s r)) = (s : Circle₁) := by
  unfold angle
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  apply Circle.ext
  have h1 : exp (logHeight s r) = (r : ℂ) * exp (2 * Real.pi * s * I) := by
    rw [logHeight, exp_add, ← ofReal_exp, Real.exp_log hr]
  have h2 : ‖exp (2 * Real.pi * s * I)‖ = 1 := by
    rw [norm_exp]; simp
  rw [coe_unitOf (exp_ne_zero _), Circle.coe_exp, h1, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hr, h2, mul_one, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
  congr 1; push_cast; ring

/-! ## The base: compact sets miss the deep end -/

/-- The saturation of a set under `Γ` is the preimage of its image in `ℍ/Γ`. -/
theorem baseMk_preimage_image (S : Set UpperHalfPlane) :
    baseMk ⁻¹' (baseMk '' S) = ⋃ γ : Γ, baseAction γ ⁻¹' S := by
  ext z
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
  constructor
  · rintro ⟨z', hz', h⟩
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h)
    exact ⟨γ, by rw [← Γ_smul_def, hγ]; exact hz'⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨baseAction γ z, hγ, baseMk_smul γ z⟩

/-- The image of a closed horoball `{im w ≥ 2R'}`, `R' ≥ 1/2`, is closed in the base. -/
theorem isClosed_baseMk_image_closedHoroball {R' : ℝ} (hR' : 1 / 2 ≤ R') :
    IsClosed (baseMk '' closedHoroball (2 * R')) := by
  have hq : IsQuotientMap baseMk := isQuotientMap_quotient_mk'
  rw [← hq.isCoinducing.isClosed_preimage, baseMk_preimage_image, ← Set.biUnion_univ]
  exact isClosed_iUnion_preimage_closedHoroball (lt_of_lt_of_le one_half_pos hR')
    (horoballPreciselyInvariant hR') _

/-- The horoball end of depth `≤ δ < 1` in the base is the image of the closed horoball
`{im w ≥ R/δ}`. -/
theorem baseCuspEnd_image_le (R : ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    baseCuspEnd R hR '' {q | (q.2 : ℝ) ≤ δ} = baseMk '' closedHoroball (R / δ) := by
  ext b
  constructor
  · rintro ⟨⟨θ, r⟩, hr, rfl⟩
    induction θ using QuotientAddGroup.induction_on with
    | H s =>
    rw [baseCuspEnd_coe]
    refine ⟨_, ?_, rfl⟩
    rw [mem_closedHoroball_iff, im_cuspCoord_horoPoint]
    exact div_le_div_of_nonneg_left hR.le r.2.1 hr
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedHoroball_iff] at hz
    have hzpos : 0 < (cuspCoord z).im := UpperHalfPlane.im_pos _
    have hz' : z ∈ horoball R := by
      rw [mem_horoball_iff]
      calc R < R / δ := by rw [lt_div_iff₀ hδ]; nlinarith
        _ ≤ _ := hz
    set q := horoBaseCoord R hR ⟨z, hz'⟩ with hq
    refine ⟨((q.1 : Circle₁), q.2), ?_, ?_⟩
    · show (q.2 : ℝ) ≤ δ
      show R / (cuspCoord z).im ≤ δ
      rw [div_le_iff₀ hzpos]
      rwa [div_le_iff₀ hδ, mul_comm] at hz
    · rw [baseCuspEnd_coe]
      have := (horoBaseCoord R hR).symm_apply_apply ⟨z, hz'⟩
      rw [← hq] at this
      have h2 := congrArg Subtype.val this
      exact congrArg baseMk h2

/-- Every compact subset of the base is missed by the horoball end of some positive depth. -/
theorem exists_depth_of_isCompact {R : ℝ} (hR : 1 / 2 ≤ R) {K : Set BaseOrbifold}
    (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ (θ : Circle₁) (r : Collar), (r : ℝ) < δ →
      baseCuspEnd R (lt_of_lt_of_le one_half_pos hR) (θ, r) ∉ K := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  let t : ℕ → Set BaseOrbifold := fun n =>
    baseCuspEnd R hR0 '' {q | (q.2 : ℝ) ≤ 1 / ((n : ℝ) + 2)}
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 2) := fun n => by positivity
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n => by
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]; linarith [n.cast_nonneg (α := ℝ)]
  have htc : ∀ n, IsClosed (t n) := fun n => by
    show IsClosed (baseCuspEnd R hR0 '' {q | (q.2 : ℝ) ≤ 1 / ((n : ℝ) + 2)})
    rw [baseCuspEnd_image_le R hR0 (hpos n) (by linarith [hle n])]
    have : R / (1 / ((n : ℝ) + 2)) = 2 * (R * ((n : ℝ) + 2) / 2) := by field_simp
    rw [this]
    refine isClosed_baseMk_image_closedHoroball ?_
    nlinarith [n.cast_nonneg (α := ℝ)]
  have hdir : Directed (fun x1 x2 : Set BaseOrbifold => x1 ⊇ x2) t := by
    intro i j
    refine ⟨max i j, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨q, ?_, rfl⟩
      show (q.2 : ℝ) ≤ 1 / ((i : ℝ) + 2)
      refine le_trans hq (one_div_le_one_div_of_le (by positivity) ?_)
      gcongr; exact le_max_left i j
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨q, ?_, rfl⟩
      show (q.2 : ℝ) ≤ 1 / ((j : ℝ) + 2)
      refine le_trans hq (one_div_le_one_div_of_le (by positivity) ?_)
      gcongr; exact le_max_right i j
  have hempty : K ∩ ⋂ n, t n = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro b ⟨-, hb⟩
    rw [Set.mem_iInter] at hb
    obtain ⟨q₀, _, hq₀⟩ := hb 0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt q₀.2.2.1
    obtain ⟨q, hq, hqb⟩ := hb n
    have hq' : (q.2 : ℝ) ≤ 1 / ((n : ℝ) + 2) := hq
    have := baseCuspEnd_injective hR0 (horoballPreciselyInvariant hR) (hqb.trans hq₀.symm)
    rw [this] at hq'
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_family_closed t htc hempty hdir
  refine ⟨1 / ((n : ℝ) + 2), hpos n, hle n, fun θ r hr hK' => ?_⟩
  have : baseCuspEnd R hR0 (θ, r) ∈ K ∩ t n := ⟨hK', ⟨(θ, r), hr.le, rfl⟩⟩
  rw [hn] at this
  exact this

/-! ## The projection -/

/-- The depth `|t| ∈ (0,1)` of a point of the cap (`1/2` on the central fibre). -/
def depth (p : Cap) : Collar :=
  if h : capHeight p = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
  else ⟨‖capHeight p‖, norm_pos_iff.mpr h, norm_capHeight_lt_one p⟩

theorem depth_val {p : Cap} (h : capHeight p ≠ 0) : (depth p : ℝ) = ‖capHeight p‖ := by
  simp [depth, h]

/-- The torus part `{t ≠ 0}` of the cap. -/
def torusPart : Set Cap := {p | capHeight p ≠ 0}

theorem isOpen_torusPart : IsOpen torusPart := isOpen_ne_fun continuous_capHeight continuous_const

theorem continuousOn_depth : ContinuousOn depth torusPart := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : torusPart.domRestrict depth = fun p =>
      ⟨‖capHeight p.1‖, norm_pos_iff.mpr p.2, norm_capHeight_lt_one p.1⟩ := by
    funext p
    apply Subtype.ext
    exact depth_val p.2
  rw [this]
  exact Continuous.subtype_mk (continuous_capHeight.comp continuous_subtype_val).norm _

/-- The projection of the cap to the compactified base: the angle and depth of the height on the
torus part, the cusp point on the central fibre. -/
def capProjection (R : ℝ) (hR : 0 < R) (p : Cap) : CompactBase :=
  if capHeight p = 0 then cuspPoint
  else (baseCuspEnd R hR (angle (capHeight p), depth p) : CompactBase)

theorem capProjection_of_ne {R : ℝ} (hR : 0 < R) {p : Cap} (h : capHeight p ≠ 0) :
    capProjection R hR p = (baseCuspEnd R hR (angle (capHeight p), depth p) : CompactBase) := by
  simp [capProjection, h]

theorem capProjection_of_eq {R : ℝ} (hR : 0 < R) {p : Cap} (h : capHeight p = 0) :
    capProjection R hR p = cuspPoint := by
  simp [capProjection, h]

/-- On the collar the projection is the cusp end of the base. -/
theorem capProjection_collar {R : ℝ} (hR : 0 < R) (q : MappingTorus × Collar) :
    capProjection R hR (collar q) = (baseCuspEnd R hR (mtProj q.1, q.2) : CompactBase) := by
  have h1 : angle (capHeight (collar q)) = mtProj q.1 := by
    obtain ⟨m, r⟩ := q
    induction m using Quotient.inductionOn' with
    | h p =>
    obtain ⟨x, hx⟩ := toTorus_surjective p.1
    have : p = (toTorus x, p.2) := by rw [hx]
    rw [this, capHeight_collar_mk, angle_exp_logHeight _ r.2.1, mtProj_mk]
  have h2 : depth (collar q) = q.2 := by
    apply Subtype.ext
    rw [depth_val (capHeight_collar_ne_zero q), norm_capHeight_collar]
  rw [capProjection_of_ne hR (capHeight_collar_ne_zero q), h1, h2]

/-- The projection is continuous. -/
theorem continuous_capProjection {R : ℝ} (hR : 1 / 2 ≤ R) :
    Continuous (capProjection R (lt_of_lt_of_le one_half_pos hR)) := by
  have hR0 : 0 < R := lt_of_lt_of_le one_half_pos hR
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : capHeight p = 0
  · -- at the central fibre: the projection tends to the cusp point
    rw [ContinuousAt, capProjection_of_eq hR0 h, cuspPoint, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hKc⟩
    obtain ⟨δ, hδ, -, hmiss⟩ := exists_depth_of_isCompact hR hKc
    have hmem : {p' : Cap | ‖capHeight p'‖ < δ} ∈ 𝓝 p :=
      (isOpen_lt continuous_capHeight.norm continuous_const).mem_nhds (by simp [h, hδ])
    filter_upwards [hmem] with p' hp'
    by_cases h' : capHeight p' = 0
    · rw [capProjection_of_eq hR0 h']; exact Or.inr rfl
    · rw [capProjection_of_ne hR0 h']
      refine Or.inl ⟨_, ?_, rfl⟩
      refine hmiss _ _ ?_
      rw [depth_val h']; exact hp'
  · -- on the torus part: a composition of continuous maps
    have hU : torusPart ∈ 𝓝 p := isOpen_torusPart.mem_nhds h
    have hg : ContinuousAt (fun p => baseCuspEnd R hR0 (angle (capHeight p), depth p)) p := by
      refine (continuous_baseCuspEnd R hR0).continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
      · exact (continuousOn_angle.comp continuous_capHeight.continuousOn
          (fun p hp => hp : Set.MapsTo capHeight torusPart {z | z ≠ 0})).continuousAt hU
      · exact continuousOn_depth.continuousAt hU
    refine (OnePoint.continuous_coe.continuousAt.comp hg).congr ?_
    filter_upwards [hU] with p' hp'
    exact (capProjection_of_ne hR0 hp').symm

end Center.Native.ToricCap
