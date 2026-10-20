/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib

/-!
# The end neighbourhoods of a one-point compactification

Let `B` be a locally compact Hausdorff space with an open embedding `e : (ℝ/ℤ) × (0, r₀) → B`
of a punctured disc as an end, such that the complement of `e((ℝ/ℤ) × (0, ε))` is compact and
`e((ℝ/ℤ) × (0, ε])` is closed for every `0 < ε < r₀`.  In the one-point compactification the
sets `V_ε = {∞} ∪ e((ℝ/ℤ) × (0, ε))` are open, and they are cofinal among the neighbourhoods
of `∞`: a compact set of `B` misses a deep enough tail (`endNeighbourhood_cofinal`), with any
prescribed positive upper bound on `ε`.  The radial map `∞ ↦ 0`, `e(s, r) ↦ r e^{2πis}`
identifies `V_ε` with the open disc of radius `ε` (`radialDiscHomeo`): it is a homeomorphism
away from `∞` by the end embedding, and continuity of it and of its inverse at `∞` follows from
the cofinal neighbourhoods `V_δ` and the concentric discs.

## Main definitions and results

* `Geometry.Toric.A2.endNeighbourhood`, `endNeighbourhood_cofinal`.
* `Geometry.Toric.A2.radialDiscHomeo` with its values `radialDiscHomeo_infty`,
  `radialDiscHomeo_end`.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits Filter
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
universe u

/-- The end neighbourhood `V_ε = {∞} ∪ e((ℝ/ℤ) × (0, ε))` of the point at infinity. -/
def endNeighbourhood {B : Type u} [TopologicalSpace B] {r0 : ℝ}
  (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B)) (ε : ℝ) : Set (OnePoint B) :=
  {OnePoint.infty} ∪ (OnePoint.some '' (e '' {x | x.2.1<ε}))

section EndNeighbourhood

variable {B : Type u} [TopologicalSpace B] {r0 : ℝ} (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))

theorem infty_mem_endNeighbourhood (ε : ℝ) : OnePoint.infty ∈ endNeighbourhood e ε :=
  Or.inl rfl

theorem some_mem_endNeighbourhood {ε : ℝ} (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) (hx : x.2.1 < ε) :
    OnePoint.some (e x) ∈ endNeighbourhood e ε :=
  Or.inr ⟨e x, ⟨x, hx, rfl⟩, rfl⟩

theorem endNeighbourhood_mono {ε η : ℝ} (h : η ≤ ε) : endNeighbourhood e η ⊆ endNeighbourhood e ε := by
  rintro v (hv | ⟨b, ⟨x, hx, rfl⟩, rfl⟩)
  · exact Or.inl hv
  · exact Or.inr ⟨e x, ⟨x, lt_of_lt_of_le hx h, rfl⟩, rfl⟩

theorem coe_preimage_endNeighbourhood (ε : ℝ) :
    OnePoint.some ⁻¹' endNeighbourhood e ε = e '' {x | x.2.1<ε} := by
  ext b
  constructor
  · rintro (h | ⟨b', hb', hb⟩)
    · exact absurd h (OnePoint.coe_ne_infty b)
    · rw [OnePoint.coe_injective hb] at hb'
      exact hb'
  · intro h
    exact Or.inr ⟨b, h, rfl⟩

/-- The end neighbourhoods are open. -/
theorem isOpen_endNeighbourhood [LocallyCompactSpace B] [T2Space B] (he : IsOpenEmbedding e)
    (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ) {ε : ℝ} (hε : 0 < ε ∧ ε < r0) :
    IsOpen (endNeighbourhood e ε) := by
  rw [OnePoint.isOpen_iff_of_mem (infty_mem_endNeighbourhood e ε), coe_preimage_endNeighbourhood]
  refine ⟨(he.isOpenMap _ ?_).isClosed_compl, hc ε hε.1 hε.2⟩
  exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

/-- The end neighbourhoods eventually miss any compact set of `B`. -/
theorem exists_endNeighbourhood_disjoint_compact (he : IsOpenEmbedding e)
    (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε})) {K : Set B} (hK : IsCompact K)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀ ∧ ε₀ < r0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ Disjoint K (e '' {x | x.2.1≤ε}) := by
  classical
  let ι := {ε : ℝ // 0 < ε ∧ ε < r0}
  have hcover : K ⊆ ⋃ i : ι, (e '' {x | x.2.1 ≤ i.1})ᶜ := by
    intro b _
    rw [mem_iUnion]
    by_cases hb : b ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hb
      refine ⟨⟨x.2.1 / 2, half_pos x.2.2.1, (half_lt_self x.2.2.1).trans x.2.2.2⟩, ?_⟩
      rintro ⟨x', hx', hxx'⟩
      rw [he.injective hxx'] at hx'
      exact absurd hx' (not_le.mpr (half_lt_self x.2.2.1))
    · refine ⟨⟨ε₀, hε₀⟩, ?_⟩
      rintro ⟨x', -, hx'⟩
      exact hb ⟨x', hx'⟩
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover (fun i : ι => (e '' {x | x.2.1 ≤ i.1})ᶜ)
    (fun i => (ht i.1 i.2.1 i.2.2).isOpen_compl) hcover
  obtain ⟨ε, hε, hεε₀, hεt⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ i ∈ t, ε ≤ i.1 := by
    by_cases ht0 : t.Nonempty
    · refine ⟨min ε₀ (t.inf' ht0 fun i => i.1), lt_min hε₀.1 ?_, min_le_left _ _,
        fun i hi => (min_le_right _ _).trans (Finset.inf'_le _ hi)⟩
      rw [Finset.lt_inf'_iff]
      exact fun i _ => i.2.1
    · exact ⟨ε₀, hε₀.1, le_rfl, fun i hi => absurd ⟨i, hi⟩ ht0⟩
  refine ⟨ε, hε, hεε₀, Set.disjoint_left.mpr fun b hb hbε => ?_⟩
  obtain ⟨i, hi, hbi⟩ := Set.mem_iUnion₂.mp (htK hb)
  refine hbi ?_
  obtain ⟨x, hx, rfl⟩ := hbε
  exact ⟨x, hx.trans (hεt i hi), rfl⟩

theorem endNeighbourhood_cofinal {B : Type u} [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
  (r0 : ℝ) (hr0 : 0<r0) (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))
  (he : IsOpenEmbedding e)
  (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ)
  (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε}))
  (U : Opens (OnePoint B)) (hU : OnePoint.infty∈U) (δ : ℝ) (hδ : 0<δ) :
  ∃ ε : ℝ, 0<ε ∧ ε < min r0 δ ∧ IsOpen (endNeighbourhood e ε) ∧ endNeighbourhood e ε ⊆ U := by
  have hK : IsCompact (OnePoint.some ⁻¹' (U : Set (OnePoint B)))ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hU).mp U.isOpen).2
  have hε₀ : 0 < min r0 δ / 2 ∧ min r0 δ / 2 < r0 :=
    ⟨half_pos (lt_min hr0 hδ), (half_lt_self (lt_min hr0 hδ)).trans_le (min_le_left _ _)⟩
  obtain ⟨ε, hε, hεε₀, hdisj⟩ := exists_endNeighbourhood_disjoint_compact e he ht hK hε₀
  have hεr0 : ε < min r0 δ := hεε₀.trans_lt (half_lt_self (lt_min hr0 hδ))
  refine ⟨ε, hε, hεr0, isOpen_endNeighbourhood e he hc ⟨hε, hεr0.trans_le (min_le_left _ _)⟩, ?_⟩
  rintro v (hv | ⟨b, ⟨x, hx, rfl⟩, rfl⟩)
  · rw [mem_singleton_iff.mp hv]
    exact hU
  · by_contra hb
    exact Set.disjoint_left.mp hdisj hb ⟨x, (le_of_lt hx : x.2.1 ≤ ε), rfl⟩

end EndNeighbourhood

/-! ### The radial map -/

/-- The point of the unit circle of a class in `ℝ/ℤ`, as a complex number. -/
def circleExp (a : AddCircle (1:ℝ)) : ℂ := (AddCircle.toCircle a : ℂ)

theorem circleExp_coe (s : ℝ) : circleExp (s : AddCircle (1:ℝ)) = Complex.exp (2*Real.pi*s*Complex.I) := by
  rw [circleExp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem continuous_circleExp : Continuous circleExp :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem norm_circleExp (a : AddCircle (1:ℝ)) : ‖circleExp a‖ = 1 :=
  (AddCircle.toCircle a).norm_coe

/-- The class of the argument of a complex number in `ℝ/ℤ`. -/
def argCircle (z : ℂ) : AddCircle (1:ℝ) :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero
    (Complex.arg z : Real.Angle)

theorem argCircle_def (z : ℂ) :
    argCircle z = ((Complex.arg z * ((2 * Real.pi)⁻¹ * 1) : ℝ) : AddCircle (1:ℝ)) := rfl

theorem continuousAt_argCircle {z : ℂ} (hz : z ≠ 0) : ContinuousAt argCircle z :=
  (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero).continuous.continuousAt.comp
    (Complex.continuousAt_arg_coe_angle hz)

/-- The argument of an exponential is its imaginary part, as an angle. -/
theorem arg_exp_coe_angle' (w : ℂ) : (Complex.arg (Complex.exp w) : Real.Angle) = (w.im : Real.Angle) := by
  rw [Complex.arg_exp, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) w.im, ?_⟩
  rw [toIocMod_sub_self, zsmul_eq_mul]
  push_cast
  ring

/-- The circle point of the argument of `z` is `z/|z|`. -/
theorem circleExp_argCircle (z : ℂ) : circleExp (argCircle z) = Complex.exp (Complex.arg z * Complex.I) := by
  rw [argCircle_def, circleExp_coe]
  congr 1
  push_cast
  field_simp

/-- The argument class of `r e^{2πis}` is `s`. -/
theorem argCircle_polar {r : ℝ} (hr : 0 < r) (s : ℝ) :
    argCircle ((r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)) = (s : AddCircle (1:ℝ)) := by
  have him : (2*Real.pi*s*Complex.I : ℂ).im = 2*Real.pi*s := by simp
  rw [argCircle, Complex.arg_real_mul _ hr, arg_exp_coe_angle', him]
  show (AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero)
    ((2*Real.pi*s : ℝ) : AddCircle (2*Real.pi)) = (s : AddCircle (1:ℝ))
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  congr 1
  field_simp

theorem norm_polar {r : ℝ} (hr : 0 < r) (s : ℝ) :
    ‖(r:ℂ) * Complex.exp (2*Real.pi*s*Complex.I)‖ = r := by
  have : (2*Real.pi*s*Complex.I : ℂ) = ((2*Real.pi*s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp [this, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

section Radial

variable {B : Type u} [TopologicalSpace B] {r0 : ℝ} (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))

/-- The polar value `r e^{2πis}` of a parameter `(s, r)` of the end. -/
def polarValue (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) : ℂ := (x.2.1 : ℂ) * circleExp x.1

theorem continuous_polarValue : Continuous (polarValue (r0 := r0)) :=
  (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_circleExp.comp continuous_fst)

theorem norm_polarValue (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) : ‖polarValue x‖ = x.2.1 := by
  rw [polarValue, norm_mul, norm_circleExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos x.2.2.1]

theorem polarValue_ne_zero (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) : polarValue x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_polarValue]
  exact x.2.2.1.ne'

/-- The radial value of a point of `B`: the polar value of its end parameter, or zero. -/
def radialOfB (b : B) : ℂ := by
  classical
  exact if h : b ∈ Set.range e then polarValue (Classical.choose h) else 0

theorem radialOfB_apply (he : IsOpenEmbedding e) (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) :
    radialOfB e (e x) = polarValue x := by
  classical
  have h : e x ∈ Set.range e := ⟨x, rfl⟩
  rw [radialOfB, dif_pos h]
  congr 1
  exact he.injective (Classical.choose_spec h)

theorem continuousAt_radialOfB (he : IsOpenEmbedding e) (x : AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0) :
    ContinuousAt (radialOfB e) (e x) := by
  rw [← he.continuousAt_iff]
  have : radialOfB e ∘ e = polarValue := funext fun x => radialOfB_apply e he x
  rw [this]
  exact continuous_polarValue.continuousAt

/-- The radial value on the one-point compactification: zero at infinity. -/
def radialFun : OnePoint B → ℂ :=
  OnePoint.rec 0 (radialOfB e)

theorem radialFun_infty : radialFun e OnePoint.infty = 0 := rfl

theorem radialFun_some (b : B) : radialFun e (OnePoint.some b) = radialOfB e b := rfl

/-- The radial map on an end neighbourhood lands in the open disc. -/
theorem norm_radialFun_lt (he : IsOpenEmbedding e) {ε : ℝ} (hε : 0 < ε) {v : OnePoint B}
    (hv : v ∈ endNeighbourhood e ε) : ‖radialFun e v‖ < ε := by
  rcases hv with hv | ⟨b, ⟨x, hx, rfl⟩, rfl⟩
  · rw [mem_singleton_iff.mp hv, radialFun_infty, norm_zero]
    exact hε
  · rw [radialFun_some, radialOfB_apply e he, norm_polarValue]
    exact hx

/-- The radial map of an end neighbourhood into the open disc. -/
def radialMap (he : IsOpenEmbedding e) {ε : ℝ} (hε : 0 < ε) (v : endNeighbourhood e ε) : {z : ℂ // ‖z‖<ε} :=
  ⟨radialFun e v.1, norm_radialFun_lt e he hε v.2⟩

theorem continuous_radialMap [LocallyCompactSpace B] [T2Space B] (he : IsOpenEmbedding e)
    (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ) {ε : ℝ} (hε : 0 < ε ∧ ε < r0) :
    Continuous (radialMap e he hε.1) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_iff_continuousAt.mpr fun v => ?_
  obtain ⟨v, hv⟩ := v
  rcases hv with hv | ⟨b, ⟨x, hx, rfl⟩, rfl⟩
  · rw [mem_singleton_iff] at hv
    subst hv
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro η hη
    have hopen : IsOpen (endNeighbourhood e (min η ε)) :=
      isOpen_endNeighbourhood e he hc ⟨lt_min hη hε.1, (min_le_right _ _).trans_lt hε.2⟩
    have hmem : (⟨OnePoint.infty, Or.inl rfl⟩ : endNeighbourhood e ε) ∈
        Subtype.val ⁻¹' endNeighbourhood e (min η ε) := infty_mem_endNeighbourhood e _
    refine Filter.eventually_of_mem ((hopen.preimage continuous_subtype_val).mem_nhds hmem)
      fun w hw => ?_
    show dist (radialFun e w.1) (radialFun e OnePoint.infty) < η
    rw [radialFun_infty, dist_zero_right]
    exact (norm_radialFun_lt e he (lt_min hη hε.1) hw).trans_le (min_le_left _ _)
  · refine ContinuousAt.comp (f := Subtype.val) (g := radialFun e) ?_ continuousAt_subtype_val
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_radialOfB e he x

/-- The inverse radial map: `0 ↦ ∞`, `z ↦ e(arg z/2π, |z|)`. -/
def radialInv {ε : ℝ} (hε : 0 < ε ∧ ε < r0) (w : {z : ℂ // ‖z‖<ε}) :
    endNeighbourhood e ε := by
  classical
  exact if h : w.1 = 0 then ⟨OnePoint.infty, infty_mem_endNeighbourhood e ε⟩
    else ⟨OnePoint.some (e (argCircle w.1, ⟨‖w.1‖, norm_pos_iff.mpr h, w.2.trans hε.2⟩)),
      some_mem_endNeighbourhood e (argCircle w.1, ⟨‖w.1‖, norm_pos_iff.mpr h, w.2.trans hε.2⟩) w.2⟩

theorem radialInv_zero {ε : ℝ} (hε : 0 < ε ∧ ε < r0) (w : {z : ℂ // ‖z‖<ε})
    (h : w.1 = 0) : (radialInv e hε w).1 = OnePoint.infty := by
  classical
  simp [radialInv, h]

theorem radialInv_ne_zero {ε : ℝ} (hε : 0 < ε ∧ ε < r0) (w : {z : ℂ // ‖z‖<ε})
    (h : w.1 ≠ 0) : (radialInv e hε w).1 =
      OnePoint.some (e (argCircle w.1, ⟨‖w.1‖, norm_pos_iff.mpr h, w.2.trans hε.2⟩)) := by
  classical
  simp [radialInv, h]

/-- The polar value of the argument-modulus parameter of `z` is `z`. -/
theorem polarValue_argCircle (z : ℂ) (h : ‖z‖ ∈ Set.Ioo (0:ℝ) r0) :
    polarValue (r0 := r0) (argCircle z, ⟨‖z‖, h⟩) = z := by
  rw [polarValue]
  show (‖z‖ : ℂ) * circleExp (argCircle z) = z
  rw [circleExp_argCircle, Complex.norm_mul_exp_arg_mul_I]

theorem radialMap_radialInv (he : IsOpenEmbedding e) {ε : ℝ} (hε : 0 < ε ∧ ε < r0)
    (w : {z : ℂ // ‖z‖<ε}) : radialMap e he hε.1 (radialInv e hε w) = w := by
  refine Subtype.ext ?_
  show radialFun e (radialInv e hε w).1 = w.1
  by_cases h : w.1 = 0
  · rw [radialInv_zero e hε w h, radialFun_infty, h]
  · rw [radialInv_ne_zero e hε w h, radialFun_some, radialOfB_apply e he]
    exact polarValue_argCircle _ _

theorem radialInv_radialMap (he : IsOpenEmbedding e) {ε : ℝ} (hε : 0 < ε ∧ ε < r0)
    (v : endNeighbourhood e ε) : radialInv e hε (radialMap e he hε.1 v) = v := by
  refine Subtype.ext ?_
  obtain ⟨v, hv⟩ := v
  rcases hv with hv | ⟨b, ⟨x, hx, rfl⟩, rfl⟩
  · rw [mem_singleton_iff] at hv
    subst hv
    exact radialInv_zero e hε _ rfl
  · have hne : (radialMap e he hε.1 ⟨OnePoint.some (e x), some_mem_endNeighbourhood e x hx⟩).1 ≠ 0 := by
      show radialFun e (OnePoint.some (e x)) ≠ 0
      rw [radialFun_some, radialOfB_apply e he]
      exact polarValue_ne_zero x
    rw [radialInv_ne_zero e hε _ hne]
    have hval : radialFun e (OnePoint.some (e x)) = polarValue x := by
      rw [radialFun_some, radialOfB_apply e he]
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective x.1
    have hpolar : polarValue x = (x.2.1 : ℂ) * Complex.exp (2*Real.pi*s*Complex.I) := by
      rw [polarValue, ← hs, circleExp_coe]
    refine congrArg OnePoint.some (congrArg e (Prod.ext ?_ (Subtype.ext ?_)))
    · show argCircle (radialFun e (OnePoint.some (e x))) = x.1
      rw [hval, hpolar, argCircle_polar x.2.2.1, hs]
    · show ‖radialFun e (OnePoint.some (e x))‖ = x.2.1
      rw [hval, norm_polarValue]

theorem continuous_radialInv [LocallyCompactSpace B] [T2Space B] (he : IsOpenEmbedding e)
    (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ)
    (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε})) {ε : ℝ} (hε : 0 < ε ∧ ε < r0) :
    Continuous (radialInv e hε) := by
  have hr0 : 0 < r0 := hε.1.trans hε.2
  refine continuous_iff_continuousAt.mpr fun w => ?_
  rw [IsInducing.subtypeVal.continuousAt_iff]
  by_cases h : w.1 = 0
  · rw [ContinuousAt]
    have hw : (Subtype.val ∘ radialInv e hε) w = OnePoint.infty := radialInv_zero e hε w h
    rw [hw]
    intro O hO
    obtain ⟨O', hO'O, hO'open, hinf⟩ := mem_nhds_iff.mp hO
    obtain ⟨η, hη, -, -, hsub⟩ :=
      endNeighbourhood_cofinal r0 hr0 e he hc ht ⟨O', hO'open⟩ hinf ε hε.1
    have hnhd : {w' : {z : ℂ // ‖z‖<ε} | ‖w'.1‖ < η} ∈ 𝓝 w := by
      refine (isOpen_lt (continuous_subtype_val.norm) continuous_const).mem_nhds ?_
      show ‖w.1‖ < η
      rw [h, norm_zero]
      exact hη
    rw [Filter.mem_map]
    refine Filter.mem_of_superset hnhd fun w' hw' => ?_
    show (radialInv e hε w').1 ∈ O
    refine hO'O (hsub ?_)
    by_cases h' : w'.1 = 0
    · rw [radialInv_zero e hε w' h']
      exact infty_mem_endNeighbourhood e η
    · rw [radialInv_ne_zero e hε w' h']
      exact some_mem_endNeighbourhood e
        (argCircle w'.1, ⟨‖w'.1‖, norm_pos_iff.mpr h', w'.2.trans hε.2⟩) hw'
  · have hpos : 0 < ‖w.1‖ := norm_pos_iff.mpr h
    have hm : 0 < ‖w.1‖ / 2 := half_pos hpos
    have hmr : ‖w.1‖ / 2 < r0 := (half_lt_self hpos).trans (w.2.trans hε.2)
    let F : {z : ℂ // ‖z‖<ε} → OnePoint B := fun w' =>
      OnePoint.some (e (argCircle w'.1, ⟨max ‖w'.1‖ (‖w.1‖ / 2), lt_max_of_lt_right hm,
        max_lt (w'.2.trans hε.2) hmr⟩))
    have hF : ContinuousAt F w := by
      refine OnePoint.continuous_coe.continuousAt.comp (e.continuous.continuousAt.comp ?_)
      refine ContinuousAt.prodMk ((continuousAt_argCircle h).comp continuousAt_subtype_val) ?_
      exact ((continuous_subtype_val.norm.max continuous_const).subtype_mk _).continuousAt
    refine hF.congr ?_
    have hopen : IsOpen {w' : {z : ℂ // ‖z‖<ε} | ‖w.1‖ / 2 < ‖w'.1‖} :=
      isOpen_lt continuous_const continuous_subtype_val.norm
    refine Filter.eventually_of_mem (hopen.mem_nhds (half_lt_self hpos)) fun w' hw' => ?_
    have h' : w'.1 ≠ 0 := norm_pos_iff.mp (hm.trans hw')
    show F w' = (radialInv e hε w').1
    rw [radialInv_ne_zero e hε w' h']
    refine congrArg OnePoint.some (congrArg e (Prod.ext rfl (Subtype.ext ?_)))
    exact max_eq_left (le_of_lt hw')

end Radial

set_option linter.unusedVariables false in
def radialDiscHomeo {B : Type u} [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
  (r0 : ℝ) (hr0 : 0<r0) (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))
  (he : IsOpenEmbedding e)
  (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ)
  (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε}))
  (ε : ℝ) (hε : 0<ε ∧ ε<r0) : endNeighbourhood e ε ≃ₜ {z : ℂ // ‖z‖<ε} where
  toFun := radialMap e he hε.1
  invFun := radialInv e hε
  left_inv := radialInv_radialMap e he hε
  right_inv := radialMap_radialInv e he hε
  continuous_toFun := continuous_radialMap e he hc hε
  continuous_invFun := continuous_radialInv e he hc ht hε

theorem radialDiscHomeo_infty {B : Type u} [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
  (r0 : ℝ) (hr0 : 0<r0) (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))
  (he : IsOpenEmbedding e)
  (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ)
  (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε}))
  (ε : ℝ) (hε : 0<ε ∧ ε<r0) :
  (radialDiscHomeo r0 hr0 e he hc ht ε hε ⟨OnePoint.infty,by left; rfl⟩).1=0 := rfl

theorem radialDiscHomeo_end {B : Type u} [TopologicalSpace B] [LocallyCompactSpace B] [T2Space B]
  (r0 : ℝ) (hr0 : 0<r0) (e : C(AddCircle (1:ℝ) × Set.Ioo (0:ℝ) r0,B))
  (he : IsOpenEmbedding e)
  (hc : ∀ ε : ℝ, 0<ε → ε<r0 → IsCompact (e '' {x | x.2.1<ε})ᶜ)
  (ht : ∀ ε : ℝ, 0<ε → ε<r0 → IsClosed (e '' {x | x.2.1≤ε}))
  (ε : ℝ) (hε : 0<ε ∧ ε<r0) (s r : ℝ) (hr : 0<r ∧ r<ε) :
  (radialDiscHomeo r0 hr0 e he hc ht ε hε
    ⟨OnePoint.some (e ((s:AddCircle (1:ℝ)),⟨r,hr.1,lt_trans hr.2 hε.2⟩)),
      some_mem_endNeighbourhood e _ hr.2⟩).1 =
      (r:ℂ)*Complex.exp (2*Real.pi*s*Complex.I) := by
  show radialFun e (OnePoint.some (e _)) = _
  rw [radialFun_some, radialOfB_apply e he, polarValue]
  show (r : ℂ) * circleExp (s : AddCircle (1:ℝ)) = _
  rw [circleExp_coe]

end Geometry.Toric.A2
