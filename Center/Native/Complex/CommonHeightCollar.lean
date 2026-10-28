/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Collar.Scalar
import Center.Native.Complex.AnnularComparison
import Center.Native.Complex.NaturalCusp
import Center.Native.Complex.RelativeAttachment
import Lib.Geometry.Complex.BaseChange

/-!
# The native exponential collar

The radius change `F(r) = exp (-2π/r)` of the native collar is positive, increasing and below one,
its inverse `t ↦ -2π / log t` tends to zero at zero, and below any `a < b < 1` it extends to a
homeomorphism of the collar which is the identity beyond `b`. The collar at height radius `F(r)`
over the boundary annulus has exactly the analytic cusp height `exp (2πi (s + i/r))`. The natural
cap restricted to `‖t‖ < ρ` carries the restricted atlas.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry

/-- The exponential radius change `r ↦ exp (-2π/r)`. -/
def commonHeightRadius (r : ℝ) : ℝ := Real.exp (-2*Real.pi/r)

/-- The exponential radius change is positive. -/
theorem commonHeightRadius_pos (r : ℝ) : 0 < commonHeightRadius r := Real.exp_pos _

/-- The exponential radius change is below one on positive radii. -/
theorem commonHeightRadius_lt_one (r : ℝ) (hr : 0 < r) : commonHeightRadius r < 1 := by
  rw [commonHeightRadius, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hr

/-- The exponential radius change is strictly increasing on positive radii. -/
theorem commonHeightRadius_strictMono : StrictMonoOn commonHeightRadius (Ioi 0) := by
  intro r hr s hs hrs
  apply Real.exp_lt_exp.mpr
  have hr' : (0:ℝ) < r := hr
  have hs' : (0:ℝ) < s := hs
  rw [div_lt_div_iff₀ hr' hs']
  nlinarith [Real.pi_pos]

/-- The inverse `t ↦ -2π / log t` of the radius change tends to zero at zero. -/
theorem commonHeightRadius_inv_limit :
    Tendsto (fun t : ℝ => -2*Real.pi/Real.log t) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero

/-- The exponential radius change on the collar `(0, 1)`. -/
def commonHeightCollarRadius (r : Center.Native.Collar) : Center.Native.Collar :=
  ⟨commonHeightRadius r.val,commonHeightRadius_pos _,commonHeightRadius_lt_one _ r.property.1⟩

/-- The exponential radius change lies below the identity: `exp (-2π/r) < r`. -/
private theorem commonHeightRadius_lt_self (r : ℝ) (hr : 0 < r) : commonHeightRadius r < r := by
  have h1 : 2*Real.pi/r + 1 ≤ Real.exp (2*Real.pi/r) := Real.add_one_le_exp _
  have h2 : 1/r < 2*Real.pi/r + 1 := by
    rw [div_add_one hr.ne', div_lt_div_iff_of_pos_right hr]
    nlinarith [Real.pi_gt_three]
  have h3 : 1/r < Real.exp (2*Real.pi/r) := h2.trans_le h1
  rw [commonHeightRadius, show -2*Real.pi/r = -(2*Real.pi/r) by ring, Real.exp_neg,
    inv_lt_comm₀ (Real.exp_pos _) hr, ← one_div]
  exact h3

/-- Below `a < b < 1` the radius change extends to a homeomorphism of the collar which is the
identity beyond `b`. -/
theorem commonHeightScalar_exists (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ F : Center.Native.Collar ≃ₜ Center.Native.Collar,
      (∀ r, r.val ≤ a → F r=commonHeightCollarRadius r) ∧
      (∀ r, b ≤ r.val → F r=r) := by
  have hcont : ContinuousOn commonHeightRadius (Ioc 0 a) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id (fun r hr => hr.1.ne'))
  have hlim : Tendsto commonHeightRadius (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h : Tendsto (fun r : ℝ => -2*Real.pi/r) (nhdsWithin 0 (Ioi 0)) atBot := by
      simp only [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    exact Real.tendsto_exp_atBot.comp h
  obtain ⟨F, hF1, hF2, -⟩ := Collar.supported_scalar_homeomorph a b ha hab hb commonHeightRadius
    hcont (commonHeightRadius_strictMono.mono fun r hr => hr.1)
    (fun r _ => commonHeightRadius_pos r)
    ((commonHeightRadius_lt_self a ha).trans hab) hlim
  exact ⟨F, fun r hr => Subtype.ext (hF1 r hr), hF2⟩

/-- The collar at height radius `exp (-2π/r)` over the boundary annulus. -/
def commonHeightAnnularCollar {c : ℂ} (P : NativeAnnularParameters c)
    (p : NativeBoundaryAnnulus P) : Center.Native.ToricCap.Cap :=
  Center.Native.ToricCap.collar (p.1, commonHeightCollarRadius
    ⟨p.2.val,P.inner_positive.trans p.2.property.1,p.2.property.2.trans P.outer_less_one⟩)

/-- The collar over the boundary annulus has height modulus `exp (-2π/r)`. -/
theorem commonHeightAnnularCollar_norm {c : ℂ} (P : NativeAnnularParameters c)
    (p : NativeBoundaryAnnulus P) :
    ‖Center.Native.ToricCap.capHeight (commonHeightAnnularCollar P p)‖=
      commonHeightRadius p.2.val := by
  rw [commonHeightAnnularCollar, Center.Native.ToricCap.norm_capHeight_collar]
  rfl

/-- The collar over the boundary annulus lies below the height `exp (-2π/a)` for `a` beyond
its outer radius. -/
theorem commonHeightAnnularCollar_mem {c : ℂ} (P : NativeAnnularParameters c)
    (a : ℝ) (ha : P.outer < a) (p : NativeBoundaryAnnulus P) :
    ‖Center.Native.ToricCap.capHeight (commonHeightAnnularCollar P p)‖ < commonHeightRadius a := by
  rw [commonHeightAnnularCollar_norm]
  have h0 : 0 < p.2.val := P.inner_positive.trans p.2.property.1
  exact commonHeightRadius_strictMono h0 (h0.trans (p.2.property.2.trans ha)) (p.2.property.2.trans ha)

/-- For horocyclic radius `1/2` the collar over the boundary annulus has exactly the analytic
cusp height `exp (2πi (s + i/r))`. -/
theorem commonHeightAnnularCollar_height {c : ℂ} (P : NativeAnnularParameters c)
    (hP : P.R=1/2) (s : ℝ) (x : Center.Native.E 4) (r : Ioo P.inner P.outer) :
    Center.Native.ToricCap.capHeight (commonHeightAnnularCollar P (nativeBoundaryMk s x,r))=
      nativeQ P.R s r.val := by
  rw [commonHeightAnnularCollar, nativeBoundaryMk, Center.Native.ToricCap.capHeight_collar_mk, hP]
  unfold Center.Native.ToricCap.logHeight nativeQ nativeS
  change Complex.exp ((Real.log (Real.exp (-2*Real.pi/r.val)) : ℂ) + _) = _
  rw [Real.log_exp]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : (r.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.inner_positive.trans r.property.1).ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- The annular comparison of the collar point at radius `r < a` lies below the height
`exp (-2π/a)`. -/
theorem commonHeightAnnularComparison_mem {c : ℂ} (hc : AdmissibleConstant c)
    (P : NativeAnnularParameters c) (hP : P.R=1/2)
    (a : ℝ) (ha : P.outer < a) (p : NativeBoundaryAnnulus P) :
    ‖correctedCuspHeight hc
      (nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P p)).val‖ <
        commonHeightRadius a := by
  set q := (nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P p))
  have hq := q.property
  change correctedNativeRadius P hc q.val ∈ Ioo P.inner P.outer at hq
  rw [correctedNativeRadius, hP] at hq
  have hpos : 0 < ‖correctedCuspHeight hc q.val‖ := by
    induction q.val using Quotient.inductionOn with
    | h t => exact t.property.2.1
  have hlt1 : ‖correctedCuspHeight hc q.val‖ < 1 := by
    induction q.val using Quotient.inductionOn with
    | h t => exact t.property.2.2.trans (nativeCuspPeriodData c hc).less_one
  have hlog : Real.log ‖correctedCuspHeight hc q.val‖ < 0 := Real.log_neg hpos hlt1
  set ρq := -4*Real.pi*(1/2)/Real.log ‖correctedCuspHeight hc q.val‖ with hρq
  have hρpos : 0 < ρq := div_pos_of_neg_of_neg (by nlinarith [Real.pi_pos]) hlog
  have heq : ‖correctedCuspHeight hc q.val‖ = commonHeightRadius ρq := by
    rw [commonHeightRadius, hρq]
    have : -2*Real.pi/(-4*Real.pi*(1/2)/Real.log ‖correctedCuspHeight hc q.val‖) =
        Real.log ‖correctedCuspHeight hc q.val‖ := by
      field_simp
      ring
    rw [this, Real.exp_log hpos]
  rw [heq]
  exact commonHeightRadius_strictMono hρpos (hρpos.trans (hq.2.trans ha)) (hq.2.trans ha)

/-- The natural complex structure on the part `‖t‖ < ρ` of the natural cap. -/
def naturalFilledAtlas (ρ : ℝ) : Atlas (Fin 3 → ℂ) (NativeFilledNeighborhood ρ) :=
  restrictedAtlas naturalCapAtlas
    ⟨{x | ‖Center.Native.ToricCap.capHeight x‖ < ρ},
      isOpen_lt Center.Native.ToricCap.continuous_capHeight.norm continuous_const⟩

end Center.Native.Complex.CuspFilling
end
