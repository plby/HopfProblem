/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.AffineDeckComparison
import Center.Native.Complex.NativeRealization
import Center.Native.FinitePointCharts
import Center.Native.Realization.CanonicalCap
import Center.Native.Realization.Integral
import Center.Native.Realization.PeriodConvention
import Lib.Geometry.Complex.NormalCrossingRemovability
import Lib.Geometry.Complex.Cusp.MarkedAssembly
import Lib.Geometry.Complex.Cusp.MarkedAttachment
import Lib.Geometry.Complex.Cusp.MarkedCap
import Lib.Geometry.Complex.Cusp.MarkedGerm
import Lib.Geometry.Complex.Cusp.MarkedInput
import Lib.Geometry.Complex.Cusp.MarkedOpen
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.Topology.Gluing.CompactCompletion

/-!
# The analytic assembly of the native center

For a canonical radius `r` (below the native cusp radius, below `e^{-2π}`, with free properly
discontinuous native action on the toric tube of height radius `r`) the native end of collar
radius `δ = -2π / log r` is attached to the native cap of radius `r`
(`RealizationFunctor.Native.intrinsicAttachment`): on horoball representatives `[z, x]` the
attached point is the class of the dense-torus point `(exp (2πi L(ζ)(x - k(ζ))), e^{2πiζ})`,
`ζ = ζ(z)`. The end is the part `‖h‖ < r` of the corrected cusp quotient, patched from annular
identifications, and the nonvanishing-height part of the cap is the same part of the corrected
cusp quotient; both identifications are biholomorphic, so the glued space
(`IntrinsicAssembly`) carries the complex structure glued from the open center and the cap
(`intrinsicAtlas`), with a holomorphic projection to the compact base through the cusp disc
`q = e^{2πiζ} ↦ [ζ]`. Smaller radii give biholomorphic assemblies by restricting the cap
(`intrinsicShrinking`), coherently, and any two radii compare through the smaller one
(`intrinsicRadiusComparison`).

The native data form an input of the marked analytic assembly: the base `ℍ` with the triangle
group action, the compact base and its cusp disc (`analyticBase`), and the native period planes
in the marked coordinates `z ↦ ((z₀, z₁), (z₂, z₃))` with the native cusp correction
(`analyticInput`). For every radius of that input the marked assembly is biholomorphic to the
native assembly of the same radius (`generalAssemblyEvaluation`): the open pieces agree, the
corrected action of the sign-reversed fan with label `m` is the native action with label `-m`, so
the caps agree on representatives, and the untwisting polynomial of the native datum is the
native cusp polynomial, so the attachments agree. In particular the native assembly is compact,
Hausdorff and second countable (`intrinsicAssembly_properties`).
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff
open scoped Matrix

universe u v w

namespace RealizationFunctor

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
structure CanonicalRadius (c : ℂ) (hc : AdmissibleConstant c) where
  radius : ℝ
  positive : 0 < radius
  smaller : radius < (nativeCuspPeriodData c hc).radius
  less_one : radius < 1
  physical_small : -2*Real.pi / Real.log radius < 1
  free : letI := nativeFilledToricAction c hc radius smaller.le
    IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne radius)
  proper : letI := nativeFilledToricAction c hc radius smaller.le
    ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ))
      (ToricTube nativeSmoothFan nativeFanHeightOne radius)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev IntrinsicCap {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) := RadiusCap R.radius R.smaller.le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev intrinsicHeight {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    IntrinsicCap R → ℂ :=
  radiusCapHeight R.radius R.smaller.le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicHeight_mk {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc)
    (x : ToricTube nativeSmoothFan nativeFanHeightOne R.radius) :
    letI := nativeFilledToricAction c hc R.radius R.smaller.le
    intrinsicHeight R (Quotient.mk _ x) = toricHeight nativeSmoothFan nativeFanHeightOne x.val := radiusCapHeight_mk R.radius R.smaller.le x
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev intrinsicCapAtlas {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    Atlas (Fin 3 → ℂ) (IntrinsicCap R) :=
  radiusCapAtlas R.radius R.smaller.le R.free R.proper
end Native


namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling


section Patching
variable {c : ℂ} (hc : AdmissibleConstant c) {δ : ℝ} (hδ1 : δ < 1)
  (hρ : Real.exp (-2*Real.pi/δ) < (nativeCuspData c).radius)

private theorem halfPos : (0:ℝ) < 1/2 := by norm_num

/-- The annulus parameters `(r/2, (r+δ)/2)` with horocyclic radius `1/2`. -/
private def annulusAt (r : Set.Ioo (0:ℝ) δ) : NativeAnnularParameters c where
  R := 1/2
  half_le := le_rfl
  inner := r.val/2
  outer := (r.val+δ)/2
  inner_positive := by linarith [r.property.1]
  ordered := by linarith [r.property.1, r.property.2]
  outer_less_one := by linarith [r.property.2]
  disc := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1, r.property.1]
    have htδ : t < δ := by linarith [ht.2, r.property.2]
    have h1 : 2*Real.pi/δ < 2*Real.pi/t := div_lt_div_of_pos_left (by positivity) ht0 htδ
    refine lt_trans (Real.exp_lt_exp.mpr ?_) hρ
    have e1 : -4*Real.pi*(1/2)/t = -(2*Real.pi/t) := by ring
    have e2 : -2*Real.pi/δ = -(2*Real.pi/δ) := by ring
    rw [e1, e2]; linarith

private theorem annulusAt_mem (r : Set.Ioo (0:ℝ) δ) {t : ℝ} :
    t ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer ↔
      r.val/2 < t ∧ t < (r.val+δ)/2 := Iff.rfl

private theorem annulusAt_center (r : Set.Ioo (0:ℝ) δ) :
    r.val ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer := by
  rw [annulusAt_mem]
  constructor <;> linarith [r.property.1, r.property.2]

private theorem nativeQ_half_norm (θ t : ℝ) :
    ‖nativeQ (1/2) θ t‖ = Real.exp (-2*Real.pi/t) := by
  rw [nativeQ, cuspExp_norm]
  congr 1
  have hs : nativeS (1/2) θ t = (θ:ℂ)+Complex.I*((1/t:ℝ):ℂ) := by
    simp only [nativeS]; push_cast; ring
  rw [hs]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, zero_mul, zero_add, one_mul]
  ring

/-- The cusp end map with horocyclic radius `1/2`. -/
private abbrev endMap := Center.Native.cuspEnd (1/2) halfPos

private theorem endMap_open : IsOpenEmbedding endMap :=
  Center.Native.cuspEnd_isOpenEmbedding halfPos (Center.Native.horoballPreciselyInvariant le_rfl)

/-- The collar part `t < δ` of `MT(g₀) × (0,1)`. -/
private abbrev EndBase (δ : ℝ) := {p : Center.Native.MappingTorus × Center.Native.Collar // (p.2:ℝ) < δ}

private theorem endBase_open (δ : ℝ) :
    IsOpenEmbedding (Subtype.val : EndBase δ → Center.Native.MappingTorus × Center.Native.Collar) :=
  (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).isOpenEmbedding_subtypeVal

private theorem endBase_range (δ : ℝ) :
    Set.range (endMap ∘ (Subtype.val : EndBase δ → _)) = (nativeEndOpen δ : Set Center.Native.OpenCenter) := by
  rw [Set.range_comp, Subtype.range_coe_subtype]
  rfl

/-- The collar coordinates of the native end. -/
private def endHomeo (δ : ℝ) : EndBase δ ≃ₜ nativeEndOpen δ :=
  (endMap_open.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (endBase_range δ))

private theorem endHomeo_val (p : EndBase δ) : ((endHomeo δ p : nativeEndOpen δ) : Center.Native.OpenCenter) =
    endMap p.val := rfl

/-- The inclusion of the boundary annulus around `r` into the collar part. -/
private def annulusIncl (r : Set.Ioo (0:ℝ) δ) :
    NativeBoundaryAnnulus (annulusAt hδ1 hρ r) → EndBase δ :=
  fun q => ⟨(q.1, ⟨q.2.val, (annulusAt hδ1 hρ r).inner_positive.trans q.2.property.1,
    q.2.property.2.trans (annulusAt hδ1 hρ r).outer_less_one⟩),
    by have h := q.2.property.2; change q.2.val < (r.val+δ)/2 at h; linarith [r.property.2]⟩

private theorem annulusIncl_open (r : Set.Ioo (0:ℝ) δ) : IsOpenEmbedding (annulusIncl hδ1 hρ r) := by
  let P := annulusAt hδ1 hρ r
  have h : IsOpenEmbedding (fun t : Set.Ioo P.inner P.outer =>
      (⟨t.val,⟨P.inner_positive.trans t.property.1,t.property.2.trans P.outer_less_one⟩⟩ :
        Center.Native.Collar)) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · fun_prop
    · intro x y h; exact Subtype.ext (congrArg (fun z : Center.Native.Collar => z.val) h)
    · exact isOpen_Ioo.isOpenMap_subtype_val.codRestrict _
  exact (IsOpenEmbedding.of_comp_iff _ (endBase_open δ)).mp (IsOpenEmbedding.id.prodMap h)

/-- The open annulus around `r` in the open center. -/
private def annulusOpen (r : Set.Ioo (0:ℝ) δ) : TopologicalSpace.Opens Center.Native.OpenCenter :=
  ⟨Set.range (nativeAnnularEmbedding (annulusAt hδ1 hρ r)),
    (endMap_open.comp ((endBase_open δ).comp (annulusIncl_open hδ1 hρ r))).isOpen_range⟩

private theorem annulusOpen_le (r : Set.Ioo (0:ℝ) δ) : annulusOpen hδ1 hρ r ≤ nativeEndOpen δ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨(annulusIncl hδ1 hρ r q).val, (annulusIncl hδ1 hρ r q).property, rfl⟩

/-- The patched map on the collar part: the annular identification around the point's own
radius. -/
private def patch (p : EndBase δ) : CuspToricQuotient (nativeCuspPeriodData c hc) :=
  let r : Set.Ioo (0:ℝ) δ := ⟨p.val.2.val, p.val.2.property.1, p.property⟩
  (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
    (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (p.val.1, ⟨p.val.2.val, annulusAt_center hδ1 hρ r⟩))).val

/-- Two annular identifications with horocyclic radius `1/2` agree on common points. -/
private theorem annular_agree (r r' : Set.Ioo (0:ℝ) δ) (b : Center.Native.MappingTorus) (t : ℝ)
    (ht : t ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer)
    (ht' : t ∈ Set.Ioo (annulusAt hδ1 hρ r').inner (annulusAt hδ1 hρ r').outer) :
    (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (b, ⟨t, ht⟩))).val =
    (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r') hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r') (b, ⟨t, ht'⟩))).val := by
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective b
  rw [nativeHolomorphicCuspIdentification_formula, nativeHolomorphicCuspIdentification_formula]
  rfl

private theorem patch_eq (r : Set.Ioo (0:ℝ) δ) (p : EndBase δ)
    (hp : (p.val.2:ℝ) ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer) :
    patch hc hδ1 hρ p = (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc
      (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) (p.val.1, ⟨p.val.2.val, hp⟩))).val :=
  annular_agree hc hδ1 hρ _ r _ _ _ hp

private theorem patch_annulusIncl (r : Set.Ioo (0:ℝ) δ) :
    patch hc hδ1 hρ ∘ annulusIncl hδ1 hρ r = Subtype.val ∘ nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc ∘
      nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r) := by
  funext q
  exact patch_eq hc hδ1 hρ r _ q.2.property

/-- The explicit formula of the patched map. -/
private theorem patch_formula (θ : ℝ) (x : Center.Native.E 4) (t : Center.Native.Collar) (ht : (t:ℝ) < δ) :
    ∃ h, patch hc hδ1 hρ ⟨(nativeBoundaryMk θ x, t), ht⟩ = cuspToricMk (nativeCuspPeriodData c hc)
      ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
        (nativeLogPeriodMap c (nativeS (1/2) θ t) (realForm.embed x) j-nativeAffineGauge c (nativeS (1/2) θ t) j))),
        nativeQ (1/2) θ t), h⟩ := by
  refine ⟨⟨fun j => Complex.exp_ne_zero _, ?_, ?_⟩, ?_⟩
  · rw [nativeQ_half_norm]; exact Real.exp_pos _
  · rw [nativeQ_half_norm]
    let r : Set.Ioo (0:ℝ) δ := ⟨t.val, t.property.1, ht⟩
    have h := (annulusAt hδ1 hρ r).disc t.val
      ⟨le_of_lt (annulusAt_center hδ1 hρ r).1, le_of_lt (annulusAt_center hδ1 hρ r).2⟩
    have e : -4*Real.pi*(1/2:ℝ)/t.val = -2*Real.pi/t.val := by ring
    change Real.exp (-4*Real.pi*(1/2:ℝ)/t.val) < _ at h
    rw [e] at h
    exact h
  · simp only [patch]
    rw [nativeHolomorphicCuspIdentification_formula]
    rfl

private theorem patch_height (p : EndBase δ) :
    ‖correctedCuspHeight hc (patch hc hδ1 hρ p)‖ = Real.exp (-2*Real.pi/p.val.2) := by
  obtain ⟨⟨b, t⟩, hp⟩ := p
  obtain ⟨θ, x, rfl⟩ := nativeBoundaryMk_surjective b
  obtain ⟨h, he⟩ := patch_formula hc hδ1 hρ θ x t hp
  rw [he, correctedCuspHeight_mk]
  exact nativeQ_half_norm θ t

private theorem patch_injective : Injective (patch hc hδ1 hρ) := by
  intro p p' h
  have hh := congrArg (fun q => ‖correctedCuspHeight hc q‖) h
  simp only [patch_height] at hh
  have ht : (p.val.2:ℝ) = p'.val.2 := by
    have h1 := Real.exp_injective hh
    have h0 := p.val.2.property.1
    have h0' := p'.val.2.property.1
    field_simp at h1
    linarith
  let r : Set.Ioo (0:ℝ) δ := ⟨p.val.2.val, p.val.2.property.1, p.property⟩
  have hp' : (p'.val.2:ℝ) ∈ Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer := by
    rw [← ht]; exact annulusAt_center hδ1 hρ r
  rw [patch_eq hc hδ1 hρ r p (annulusAt_center hδ1 hρ r), patch_eq hc hδ1 hρ r p' hp'] at h
  have h2 := (nativeCuspAnnulusHomeomorph _).injective
    ((nativeHolomorphicCuspIdentification _ hc).injective (Subtype.ext h))
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg (fun q : NativeBoundaryAnnulus _ => (q.2 : ℝ)) h2
  apply Subtype.ext
  exact Prod.ext h3 (Subtype.ext h4)

private theorem patch_cover (p : EndBase δ) :
    ∃ (r : Set.Ioo (0:ℝ) δ) (q : NativeBoundaryAnnulus (annulusAt hδ1 hρ r)), annulusIncl hδ1 hρ r q = p :=
  ⟨⟨p.val.2.val, p.val.2.property.1, p.property⟩, (p.val.1, ⟨p.val.2.val, annulusAt_center hδ1 hρ _⟩), rfl⟩

private theorem patch_continuous : Continuous (patch hc hδ1 hρ) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
  rw [← (annulusIncl_open hδ1 hρ r).continuousAt_iff, patch_annulusIncl]
  exact (continuous_subtype_val.comp ((nativeHolomorphicCuspIdentification _ hc).continuous.comp
    (nativeCuspAnnulusHomeomorph _).continuous)).continuousAt

private theorem height_continuous : Continuous (correctedCuspHeight hc) :=
  (continuous_snd.comp continuous_subtype_val).quotient_lift _

private theorem height_bounds (q : CuspToricQuotient (nativeCuspPeriodData c hc)) :
    0 < ‖correctedCuspHeight hc q‖ ∧ ‖correctedCuspHeight hc q‖ < (nativeCuspPeriodData c hc).radius := by
  induction q using Quotient.inductionOn with
  | h p => exact p.property.2

private theorem radius_continuous (P : NativeAnnularParameters c) : Continuous (correctedNativeRadius P hc) := by
  apply continuous_const.div
  · exact (height_continuous hc).norm.log (fun x => ne_of_gt (height_bounds hc x).1)
  · intro x
    exact ne_of_lt (Real.log_neg (height_bounds hc x).1
      ((height_bounds hc x).2.trans (nativeCuspPeriodData c hc).less_one))

/-- The corrected annulus around `r`, as an open subset of the toric quotient. -/
private def correctedOpen (r : Set.Ioo (0:ℝ) δ) :
    TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc)) :=
  ⟨{x | correctedNativeRadius (annulusAt hδ1 hρ r) hc x ∈
      Set.Ioo (annulusAt hδ1 hρ r).inner (annulusAt hδ1 hρ r).outer},
    isOpen_Ioo.preimage (radius_continuous hc _)⟩

private theorem patch_open : IsOpenMap (patch hc hδ1 hρ) := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨p, hpU, rfl⟩
  obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
  refine ⟨(patch hc hδ1 hρ ∘ annulusIncl hδ1 hρ r) '' (annulusIncl hδ1 hρ r ⁻¹' U), ?_, ?_, ⟨q, hpU, rfl⟩⟩
  · rintro _ ⟨q', hq', rfl⟩
    exact ⟨_, hq', rfl⟩
  · rw [patch_annulusIncl]
    have hv : IsOpenMap (Subtype.val : CorrectedAnnulus (annulusAt hδ1 hρ r) hc → _) :=
      (correctedOpen hc hδ1 hρ r).isOpen.isOpenMap_subtype_val
    exact (hv.comp ((nativeHolomorphicCuspIdentification _ hc).isOpenMap.comp
      (nativeCuspAnnulusHomeomorph _).isOpenMap)) _ (hU.preimage (annulusIncl_open hδ1 hρ r).continuous)

/-- Points of `‖h‖ < exp (-2π/δ)` and their corrected radii. -/
private theorem target_radius (hδ : 0 < δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc)) :
    ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ) ↔
      0 < -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ ∧
        -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ < δ := by
  have hb := height_bounds hc q
  have hL : Real.log ‖correctedCuspHeight hc q‖ < 0 :=
    Real.log_neg hb.1 (hb.2.trans (nativeCuspPeriodData c hc).less_one)
  rw [← Real.log_lt_iff_lt_exp hb.1]
  constructor
  · intro h
    refine ⟨div_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hL, ?_⟩
    rw [div_lt_iff_of_neg hL]
    have := (lt_div_iff₀ hδ).mp h
    linarith
  · rintro ⟨-, h⟩
    rw [div_lt_iff_of_neg hL] at h
    rw [lt_div_iff₀ hδ]
    linarith

private theorem correctedOpen_le (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc))
    (hq : q ∈ correctedOpen hc hδ1 hρ r) : ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ) := by
  rw [target_radius hc hδ]
  have hq' : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ ∈
      Set.Ioo (r.val/2) ((r.val+δ)/2) := hq
  have e : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ =
      -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ := by ring
  rw [e] at hq'
  constructor <;> linarith [hq'.1, hq'.2, r.property.1, r.property.2]

private theorem correctedOpen_cover (hδ : 0 < δ) (q : CuspToricQuotient (nativeCuspPeriodData c hc))
    (hq : ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)) :
    ∃ r : Set.Ioo (0:ℝ) δ, q ∈ correctedOpen hc hδ1 hρ r := by
  obtain ⟨h0, h1⟩ := (target_radius hc hδ q).mp hq
  refine ⟨⟨_, h0, h1⟩, ?_⟩
  change -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ ∈
    Set.Ioo ((-2*Real.pi/Real.log ‖correctedCuspHeight hc q‖)/2)
      ((-2*Real.pi/Real.log ‖correctedCuspHeight hc q‖+δ)/2)
  have e : -4*Real.pi*(1/2:ℝ)/Real.log ‖correctedCuspHeight hc q‖ =
      -2*Real.pi/Real.log ‖correctedCuspHeight hc q‖ := by ring
  rw [e]
  constructor <;> linarith

private theorem patch_range (hδ : 0 < δ) : Set.range (patch hc hδ1 hρ) =
    {q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    change ‖correctedCuspHeight hc (patch hc hδ1 hρ p)‖ < _
    rw [patch_height]
    have h0 := p.val.2.property.1
    have h1 : 2*Real.pi/δ < 2*Real.pi/p.val.2 := div_lt_div_of_pos_left (by positivity) h0 p.property
    apply Real.exp_lt_exp.mpr
    have e1 : -2*Real.pi/(p.val.2:ℝ) = -(2*Real.pi/p.val.2) := by ring
    have e2 : -2*Real.pi/δ = -(2*Real.pi/δ) := by ring
    rw [e1, e2]; linarith
  · intro hq
    obtain ⟨r, hr⟩ := correctedOpen_cover hc hδ1 hρ hδ q hq
    let w : CorrectedAnnulus (annulusAt hδ1 hρ r) hc := ⟨q, hr⟩
    obtain ⟨b, hb⟩ := (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r)).surjective
      ((nativeHolomorphicCuspIdentification _ hc).symm w)
    refine ⟨annulusIncl hδ1 hρ r b, ?_⟩
    have h : patch hc hδ1 hρ (annulusIncl hδ1 hρ r b) =
        (nativeHolomorphicCuspIdentification _ hc (nativeCuspAnnulusHomeomorph _ b)).val :=
      patch_eq hc hδ1 hρ r _ b.2.property
    rw [h, hb, Homeomorph.apply_symm_apply]

private theorem patch_openEmbedding : IsOpenEmbedding (patch hc hδ1 hρ) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (patch_continuous hc hδ1 hρ)
    (patch_injective hc hδ1 hρ) (patch_open hc hδ1 hρ)

/-- The patched homeomorphism of the native end. -/
private def endIdentification (hδ : 0 < δ) : nativeEndOpen δ ≃ₜ
    {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)} :=
  (endHomeo δ).symm.trans ((patch_openEmbedding hc hδ1 hρ).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (patch_range hc hδ1 hρ hδ)))

private theorem endIdentification_val (hδ : 0 < δ) (p : EndBase δ) :
    (endIdentification hc hδ1 hρ hδ (endHomeo δ p)).val = patch hc hδ1 hρ p := by
  simp only [endIdentification, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

/-- On each annulus the patched map is the annular identification. -/
private theorem endIdentification_annulus (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ) (y : nativeEndOpen δ)
    (v : NativeCuspAnnulus (annulusAt hδ1 hρ r)) (h : y.val = v.val) :
    (endIdentification hc hδ1 hρ hδ y).val = (nativeHolomorphicCuspIdentification _ hc v).val := by
  obtain ⟨q, rfl⟩ := (nativeCuspAnnulusHomeomorph (annulusAt hδ1 hρ r)).surjective v
  have hy : endHomeo δ (annulusIncl hδ1 hρ r q) = y := Subtype.ext h.symm
  rw [← hy, endIdentification_val]
  exact congrFun (patch_annulusIncl hc hδ1 hρ r) q

private theorem endIdentification_symm_annulus (hδ : 0 < δ) (r : Set.Ioo (0:ℝ) δ)
    (q : {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)})
    (w : CorrectedAnnulus (annulusAt hδ1 hρ r) hc) (h : q.val = w.val) :
    ((endIdentification hc hδ1 hρ hδ).symm q).val = ((nativeHolomorphicCuspIdentification _ hc).symm w).val := by
  let v := (nativeHolomorphicCuspIdentification _ hc).symm w
  let y : nativeEndOpen δ := ⟨v.val, annulusOpen_le hδ1 hρ r v.property⟩
  have hy := endIdentification_annulus hc hδ1 hρ hδ r y v rfl
  rw [show nativeHolomorphicCuspIdentification _ hc v = w from Homeomorph.apply_symm_apply _ _, ← h] at hy
  rw [show q = endIdentification hc hδ1 hρ hδ y from (Subtype.ext hy).symm, Homeomorph.symm_apply_apply]

end Patching



/-- The native end `e(A_c × (0, δ))` is biholomorphic to the part `‖h‖ < exp (-2π/δ)` of the
corrected toric cusp quotient, by `[z, x] ↦ [(exp (2πi L(ζ)(x - k(ζ))), exp (2πi ζ))]` on horoball
representatives, `ζ = ζ(z)`. -/
private theorem nativeEnd_identification (c : ℂ) (hc : AdmissibleConstant c) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ : Real.exp (-2*Real.pi/δ) < (nativeCuspPeriodData c hc).radius) :
    ∃ G : nativeEndOpen δ ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},
      Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := (Fin 2 → ℂ) × ℂ)
        (by letI := (constructedOpenAtlas c hc).charts
            exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ)))
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) G ∧
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4) (hz : 1 / δ < (cuspParameter z).im),
        (G ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩).val =
          cuspToricMk (nativeCuspPeriodData c hc)
            ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
              (nativeLogPeriodMap c (cuspParameter z)
                (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
              refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
              exact (cuspExponential_norm_lt δ z hz).trans hρ⟩ := by
  let D := nativeCuspPeriodData c hc
  let G := endIdentification hc hδ1 hρ hδ
  let _ := (constructedOpenAtlas c hc).charts
  let _ := (cuspToricAtlas D).charts
  have : IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 Center.Native.OpenCenter :=
    (constructedOpenAtlas c hc).manifold
  have : IsManifold 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1 (CuspToricQuotient D) := (cuspToricAtlas D).manifold
  let T : TopologicalSpace.Opens (CuspToricQuotient D) :=
    ⟨{q | ‖correctedCuspHeight hc q‖ < Real.exp (-2*Real.pi/δ)},
      isOpen_lt (height_continuous hc).norm continuous_const⟩
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · suffices key : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
        (fun y : nativeEndOpen δ => (⟨(G y).val, (G y).property⟩ : T)) from key
    apply (ComplexManifold.holomorphic_into_open_iff T _).mpr
    let W : Set.Ioo (0:ℝ) δ → TopologicalSpace.Opens (nativeEndOpen δ) := fun r =>
      ⟨Subtype.val ⁻¹' (annulusOpen hδ1 hρ r : Set Center.Native.OpenCenter),
        (annulusOpen hδ1 hρ r).isOpen.preimage continuous_subtype_val⟩
    have hcov : ∀ y : nativeEndOpen δ, ∃ r, y ∈ W r := by
      intro y
      obtain ⟨p, rfl⟩ := (endHomeo δ).surjective y
      obtain ⟨r, q, rfl⟩ := patch_cover hδ1 hρ p
      exact ⟨r, q, rfl⟩
    apply (ComplexManifold.holomorphic_iff_on_openCover W hcov _).mpr
    intro r
    obtain ⟨d, hd⟩ := ComplexManifold.open_restriction_trans (E := EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ) (annulusOpen hδ1 hρ r)
      (annulusOpen_le hδ1 hρ r)
    have h1 : ContMDiff (M := annulusOpen hδ1 hρ r) (M' := correctedOpen hc hδ1 hρ r)
        𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 1
        (fun v => nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc v) :=
      (nativeHolomorphicCuspIdentification_biholomorphic (annulusAt hδ1 hρ r) hc).1
    have h2 := ((contMDiff_subtype_val (I := 𝓘(ℂ, (Fin 2 → ℂ) × ℂ)) (n := 1)
      (U := correctedOpen hc hδ1 hρ r)).comp h1).comp d.symm.contMDiff
    refine (contMDiff_congr (fun w => ?_)).mpr h2
    obtain ⟨v, rfl⟩ := d.surjective w
    have e1 := endIdentification_annulus hc hδ1 hρ hδ r (d v : nativeEndOpen δ) v (hd v)
    have e2 : d.symm (d v) = v := d.symm_apply_apply v
    show (G (d v : nativeEndOpen δ)).val =
      (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc (d.symm (d v))).val
    rw [e2]
    exact e1
  · suffices key : ContMDiff 𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (fun q : T => G.symm ⟨q.val, q.property⟩) from key
    apply (ComplexManifold.holomorphic_into_open_iff (nativeEndOpen δ) _).mpr
    let W : Set.Ioo (0:ℝ) δ → TopologicalSpace.Opens T := fun r =>
      ⟨Subtype.val ⁻¹' (correctedOpen hc hδ1 hρ r : Set (CuspToricQuotient D)),
        (correctedOpen hc hδ1 hρ r).isOpen.preimage continuous_subtype_val⟩
    have hcov : ∀ q : T, ∃ r, q ∈ W r := fun q => correctedOpen_cover hc hδ1 hρ hδ q.val q.property
    apply (ComplexManifold.holomorphic_iff_on_openCover W hcov _).mpr
    intro r
    obtain ⟨d, hd⟩ := ComplexManifold.open_restriction_trans (E := (Fin 2 → ℂ) × ℂ) T (correctedOpen hc hδ1 hρ r)
      (fun q hq => correctedOpen_le hc hδ1 hρ hδ r q hq)
    have h1 : ContMDiff (M := correctedOpen hc hδ1 hρ r) (M' := annulusOpen hδ1 hρ r)
        𝓘(ℂ, (Fin 2 → ℂ) × ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (fun w => (nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc).symm w) :=
      (nativeHolomorphicCuspIdentification_biholomorphic (annulusAt hδ1 hρ r) hc).2
    have h2 := ((contMDiff_subtype_val (I := 𝓘(ℂ, EuclideanSpace ℂ (Fin 3))) (n := 1)
      (U := annulusOpen hδ1 hρ r)).comp h1).comp d.symm.contMDiff
    refine (contMDiff_congr (fun w => ?_)).mpr h2
    obtain ⟨v, rfl⟩ := d.surjective w
    have e1 := endIdentification_symm_annulus hc hδ1 hρ hδ r (d v : T) v (hd v)
    have e2 : d.symm (d v) = v := d.symm_apply_apply v
    show (G.symm (d v : T)).val =
      ((nativeHolomorphicCuspIdentification (annulusAt hδ1 hρ r) hc).symm (d.symm (d v))).val
    rw [e2]
    exact e1
  · intro z x hz
    let θ := (cuspParameter z).re
    have hi : 0 < (cuspParameter z).im := by
      have := (Center.Native.cuspCoord z).im_pos
      have he : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by simp [cuspParameter]
      linarith
    have hlarge : 1 < (cuspParameter z).im := ((one_lt_div hδ).mpr hδ1).trans hz
    let t : Center.Native.Collar := ⟨1/(cuspParameter z).im, by positivity,
      (div_lt_one hi).mpr hlarge⟩
    have ht : (t:ℝ) < δ := by
      change 1/(cuspParameter z).im < δ
      rw [div_lt_iff₀ hi]
      rw [div_lt_iff₀ hδ] at hz
      linarith
    have he : endHomeo δ ⟨(nativeBoundaryMk θ x, t), ht⟩ =
        ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩ := by
      apply Subtype.ext
      rw [endHomeo_val]
      have hcc : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by simp [cuspParameter]
      have hcr : (cuspParameter z).re = 2*(Center.Native.cuspCoord z).re := by simp [cuspParameter]
      let hp : Center.Native.HoroTotal (1/2) := ⟨(z,x), by
        change (1/2:ℝ) < (Center.Native.cuspCoord z).im
        linarith⟩
      have hq : ((nativeBoundaryMk θ x, t) : Center.Native.MappingTorus × Center.Native.Collar) =
          Center.Native.cuspEndHomeo (1/2) halfPos (Center.Native.cuspEndMk (1/2) hp) := by
        change _ = Center.Native.torusProj (Center.Native.horoCoordFun (1/2) halfPos hp)
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change nativeBoundaryMk θ x = nativeBoundaryMk (2*(Center.Native.cuspCoord z).re) x
          rw [← hcr]
        · change 1/(cuspParameter z).im = (1/2:ℝ)/(Center.Native.cuspCoord z).im
          rw [hcc]
          field_simp
      change endMap (nativeBoundaryMk θ x, t) = _
      rw [hq]
      exact Center.Native.cuspEnd_cuspEndHomeo (1/2) halfPos hp
    change (G ⟨Center.Native.openCenterMk (z,x), _⟩).val = _
    rw [← he]
    refine (endIdentification_val hc hδ1 hρ hδ _).trans ?_
    obtain ⟨h, hf⟩ := patch_formula hc hδ1 hρ θ x t ht
    rw [hf]
    have hs : nativeS (1/2) θ t = cuspParameter z := by
      have hne : ((cuspParameter z).im:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
      change (θ:ℂ)+Complex.I*(2*(1/2:ℝ)/((1/(cuspParameter z).im:ℝ):ℂ)) = _
      push_cast
      field_simp
      rw [mul_comm]
      exact Complex.re_add_im _
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext j
      change Complex.exp (2*Real.pi*Complex.I*(nativeLogPeriodMap c (nativeS (1/2) θ t) (realForm.embed x) j -
        nativeAffineGauge c (nativeS (1/2) θ t) j)) = _
      rw [hs, nativeAffineGauge, ← nativeCuspPolynomial_eq, map_sub]
      rfl
    · change Complex.exp (2*Real.pi*Complex.I*nativeS (1/2) θ t) = cuspExponential z
      rw [hs]
      rfl


/-- The native end identification for a radius `ρ = exp (-2π/δ)` given as a variable. -/
private theorem nativeEnd_identification_at (c : ℂ) (hc : AdmissibleConstant c) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (ρ : ℝ) (hρδ : Real.exp (-2*Real.pi/δ) = ρ)
    (hρ : ρ < (nativeCuspPeriodData c hc).radius) :
    ∃ G : nativeEndOpen δ ≃ₜ {q : CuspToricQuotient (nativeCuspPeriodData c hc) //
        ‖correctedCuspHeight hc q‖ < ρ},
      Bihol (E := EuclideanSpace ℂ (Fin 3)) (F := (Fin 2 → ℂ) × ℂ)
        (by letI := (constructedOpenAtlas c hc).charts
            exact inferInstanceAs (ChartedSpace (EuclideanSpace ℂ (Fin 3)) (nativeEndOpen δ)))
        (by letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
            exact inferInstanceAs (ChartedSpace ((Fin 2 → ℂ) × ℂ)
              (⟨{q | ‖correctedCuspHeight hc q‖ < ρ},by
                have hh : Continuous (correctedCuspHeight hc) :=
                  (continuous_snd.comp continuous_subtype_val).quotient_lift _
                exact isOpen_lt hh.norm continuous_const⟩ :
                TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc))))) G ∧
      ∀ (z : UpperHalfPlane) (x : Center.Native.E 4) (hz : 1 / δ < (cuspParameter z).im),
        (G ⟨Center.Native.openCenterMk (z,x), nativeEndOpen_mk_mem δ hδ hδ1 z x hz⟩).val =
          cuspToricMk (nativeCuspPeriodData c hc)
            ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
              (nativeLogPeriodMap c (cuspParameter z)
                (realForm.embed x-nativeCuspPolynomial (cuspParameter z))) j)),cuspExponential z),by
              refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
              exact ((cuspExponential_norm_lt δ z hz).trans_eq hρδ).trans hρ⟩ := by
  subst hρδ
  exact nativeEnd_identification c hc δ hδ hδ1 hρ


end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
section Generic

/-- A homeomorphism of open subsets is biholomorphic when it is read, through two holomorphic
local diffeomorphisms out of one manifold whose images exhaust the two subsets, as the identity. -/
private theorem bihol_of_square {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    [ChartedSpace G X] (cA : ChartedSpace E A) (cB : ChartedSpace F B)
    (mA : letI := cA; IsManifold 𝓘(ℂ,E) 1 A) (mB : letI := cB; IsManifold 𝓘(ℂ,F) 1 B)
    (U : TopologicalSpace.Opens A) (V : TopologicalSpace.Opens B) (f : U ≃ₜ V)
    (p : X → A) (q : X → B)
    (hp : letI := cA; IsLocalDiffeomorph 𝓘(ℂ,G) 𝓘(ℂ,E) 1 p)
    (hq : letI := cB; IsLocalDiffeomorph 𝓘(ℂ,G) 𝓘(ℂ,F) 1 q)
    (hpU : ∀ x, p x ∈ U) (hqV : ∀ x, q x ∈ V)
    (hpS : ∀ y ∈ U, ∃ x, p x = y) (hqS : ∀ y ∈ V, ∃ x, q x = y)
    (h : ∀ x, (f ⟨p x, hpU x⟩).val = q x) :
    Bihol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ cA U)
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ cB V) f := by
  letI := cA
  letI := cB
  have hinv : ∀ x, (f.symm ⟨q x, hqV x⟩).val = p x := by
    intro x
    have : f.symm ⟨q x, hqV x⟩ = ⟨p x, hpU x⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (h x).symm
    rw [this]
  refine ⟨?_, ?_⟩
  · show ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (f : U → V)
    rw [ComplexManifold.holomorphic_into_open_iff]
    intro u
    classical
    obtain ⟨x, hx⟩ := hpS u.val u.property
    let Fx : A → B := fun a => if ha : a ∈ U then (f ⟨a, ha⟩).val else (f u).val
    have hF : ∀ x', Fx (p x') = q x' := fun x' => by
      simp only [Fx, dif_pos (hpU x')]
      exact h x'
    have hFat : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) 1 Fx (p x) :=
      ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hp x)
        ((hq x).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => hF x'))
    rw [hx] at hFat
    have he : (Subtype.val ∘ (f : U → V)) = Fx ∘ Subtype.val := by
      funext w
      simp only [Function.comp_apply, Fx, dif_pos w.property]
    rw [he]
    exact hFat.comp u contMDiff_subtype_val.contMDiffAt
  · show ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) 1 (f.symm : V → U)
    rw [ComplexManifold.holomorphic_into_open_iff]
    intro v
    classical
    obtain ⟨x, hx⟩ := hqS v.val v.property
    let Fx : B → A := fun b => if hb : b ∈ V then (f.symm ⟨b, hb⟩).val else (f.symm v).val
    have hF : ∀ x', Fx (q x') = p x' := fun x' => by
      simp only [Fx, dif_pos (hqV x')]
      exact hinv x'
    have hFat : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) 1 Fx (q x) :=
      ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hq x)
        ((hp x).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => hF x'))
    rw [hx] at hFat
    have he : (Subtype.val ∘ (f.symm : V → U)) = Fx ∘ Subtype.val := by
      funext w
      simp only [Function.comp_apply, Fx, dif_pos w.property]
    rw [he]
    exact hFat.comp v contMDiff_subtype_val.contMDiffAt


private theorem bihol_of_isLocalDiffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace E X) (cY : ChartedSpace F Y) (f : X ≃ₜ Y)
    (h : letI := cX; letI := cY; IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) : Bihol cX cY f := by
  letI := cX
  letI := cY
  let d := IsLocalDiffeomorph.diffeomorphOfBijective h f.bijective
  have hd : ∀ x, d x = f x := fun _ => rfl
  refine ⟨IsLocalDiffeomorph.contMDiff h, ?_⟩
  have hs : ∀ y, d.symm y = f.symm y := fun y => by
    apply f.injective
    rw [Homeomorph.apply_symm_apply, ← hd, Diffeomorph.apply_symm_apply]
  exact d.symm.contMDiff.congr fun y => (hs y).symm

private theorem isLocalDiffeomorph_of_bihol {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (cX : ChartedSpace E X) (cY : ChartedSpace F Y) (f : X ≃ₜ Y) (hb : Bihol cX cY f) :
    letI := cX; letI := cY; IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f := by
  letI := cX
  letI := cY
  exact (Diffeomorph.mk f.toEquiv hb.1 hb.2).isLocalDiffeomorph

private theorem glue_isLocalDiffeomorph {E E' F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {A X Y Z : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace E' Y] [ChartedSpace F' Z] {e : A → X} {j : A → Y}
    (cG : ChartedSpace F (_root_.Glue e j)) (Φ : _root_.Glue e j → Z)
    (hl : letI := cG; IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (_root_.Glue.inl e j))
    (hr : letI := cG; IsLocalDiffeomorph 𝓘(ℂ,E') 𝓘(ℂ,F) 1 (_root_.Glue.inr e j))
    (h1 : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F') 1 (Φ ∘ _root_.Glue.inl e j))
    (h2 : IsLocalDiffeomorph 𝓘(ℂ,E') 𝓘(ℂ,F') 1 (Φ ∘ _root_.Glue.inr e j)) :
    letI := cG; IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,F') 1 Φ := by
  letI := cG
  intro z
  rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
  · exact ComplexManifold.isLocalDiffeomorphAt_of_comp (hl x) (h1 x)
  · exact ComplexManifold.isLocalDiffeomorphAt_of_comp (hr y) (h2 y)

private theorem glue_ext {A X Y Z : Type*} {e : A → X} {j : A → Y} {Φ Ψ : _root_.Glue e j → Z}
    (h1 : ∀ x, Φ (_root_.Glue.inl e j x) = Ψ (_root_.Glue.inl e j x))
    (h2 : ∀ y, Φ (_root_.Glue.inr e j y) = Ψ (_root_.Glue.inr e j y)) : Φ = Ψ := by
  funext z
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | y
    · exact h1 x
    · exact h2 y

end Generic

section Attachment

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The collar radius `δ = -2π / log r` of a canonical radius lies in `(0, 1)` and
`exp (-2π/δ) = r`. -/
private theorem collar_radius (R : CanonicalRadius c hc) :
    0 < -2*Real.pi / Real.log R.radius ∧ -2*Real.pi / Real.log R.radius < 1 ∧
      Real.exp (-2*Real.pi/(-2*Real.pi / Real.log R.radius)) = R.radius := by
  have hlog : Real.log R.radius < 0 := Real.log_neg R.positive R.less_one
  have hpi := Real.pi_pos
  refine ⟨div_pos_of_neg_of_neg (by linarith) hlog, R.physical_small, ?_⟩
  have he : -2*Real.pi/(-2*Real.pi / Real.log R.radius) = Real.log R.radius := by
    field_simp
  rw [he, Real.exp_log R.positive]

/-- The height of the cap is continuous. -/
private theorem height_cont (R : CanonicalRadius c hc) : Continuous (intrinsicHeight R) := by
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  letI := (toricFanAtlas nativeSmoothFan).charts
  exact continuous_quot_lift _ ((toricHeight_holomorphic nativeSmoothFan nativeFanHeightOne).continuous.comp
    continuous_subtype_val)

/-- The nonvanishing-height part of the cap. -/
private def capPunct (R : CanonicalRadius c hc) : TopologicalSpace.Opens (IntrinsicCap R) :=
  ⟨{x | intrinsicHeight R x ≠ 0}, isOpen_ne_fun (height_cont R) continuous_const⟩

private theorem cuspHeight_cont : Continuous (correctedCuspHeight hc) :=
  (continuous_snd.comp continuous_subtype_val).quotient_lift _

/-- The part of norm `< r` of the corrected cusp quotient. -/
private def toricPunct (R : CanonicalRadius c hc) :
    TopologicalSpace.Opens (CuspToricQuotient (nativeCuspPeriodData c hc)) :=
  ⟨{q | ‖correctedCuspHeight hc q‖ < R.radius}, isOpen_lt cuspHeight_cont.norm continuous_const⟩

/-- The inclusion of the smaller punctured toric domain. -/
private def toricIncl (R : CanonicalRadius c hc) (t : ToricOpen 2 R.radius) :
    ToricOpen 2 (nativeCuspPeriodData c hc).radius :=
  ⟨t.val, ⟨t.property.1, t.property.2.1, t.property.2.2.trans R.smaller⟩⟩

private theorem toricIncl_local (R : CanonicalRadius c hc) :
    IsLocalDiffeomorph 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 1 (toricIncl R) :=
  ComplexManifold.IsLocalDiffeomorph.restrictOpens
    (Diffeomorph.refl 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) ((Fin 2 → ℂ) × ℂ) 1).isLocalDiffeomorph
    (toricOpenSet 2 R.radius) (toricOpenSet 2 (nativeCuspPeriodData c hc).radius)
    (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans R.smaller⟩)

/-- The punctured cap is biholomorphic to the part of norm `< r` of the corrected cusp
quotient. -/
private theorem puncture_bihol (R : CanonicalRadius c hc) :
    Bihol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts (capPunct R))
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _
        (cuspToricAtlas (nativeCuspPeriodData c hc)).charts (toricPunct R))
      (radiusCapPuncture R.radius R.smaller.le R.positive) := by
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  letI := (intrinsicCapAtlas R).charts
  letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
  have hloc := radiusCapAtlas_local R.radius R.smaller.le R.free R.proper
  letI : ChartedSpace (Fin 3 → ℂ)
      (ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne R.radius) :=
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  have hd : IsLocalDiffeomorph 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1
      (denseTorusPoint nativePeriodicFan R.radius) :=
    denseTorusPoint_localBiholomorphic nativePeriodicFan R.radius
  have hm := cuspToricMk_localBiholomorphic (nativeCuspPeriodData c hc)
  have hi := toricIncl_local R
  have hne : ∀ t : ToricOpen 2 R.radius, intrinsicHeight R
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t)) ≠ 0 := by
    intro t
    have h1 := radiusCapHeight_mk (c := c) (hc := hc) R.radius R.smaller.le
      (denseTorusPoint nativePeriodicFan R.radius t)
    have h2 := toricHeight_dense nativePeriodicFan t
    exact fun h => norm_pos_iff.mp t.property.2.1 (h2.symm.trans (h1.symm.trans h))
  refine bihol_of_square (X := ToricOpen 2 R.radius) (intrinsicCapAtlas R).charts
    (cuspToricAtlas (nativeCuspPeriodData c hc)).charts (intrinsicCapAtlas R).manifold
    (cuspToricAtlas (nativeCuspPeriodData c hc)).manifold (capPunct R) (toricPunct R)
    (radiusCapPuncture R.radius R.smaller.le R.positive)
    (fun t => (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t) : IntrinsicCap R))
    (fun t => cuspToricMk (nativeCuspPeriodData c hc) (toricIncl R t))
    (fun t => (hd t).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := IntrinsicCap R) (hloc _))
    (fun t => (hi t).comp (K := 𝓘(ℂ, (Fin 2 → ℂ) × ℂ))
      (P := CuspToricQuotient (nativeCuspPeriodData c hc)) (hm _)) hne
    (fun t => t.property.2.2) ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨t, ht⟩ := exists_dense nativePeriodicFan x (by
      have h1 := radiusCapHeight_mk (c := c) (hc := hc) R.radius R.smaller.le x
      exact fun h => hy (h1.trans h))
    exact ⟨t, by rw [ht]⟩
  · intro y hy
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨⟨x.val, x.property.1, x.property.2.1, hy⟩, rfl⟩
  · intro t
    exact radiusCapPuncture_mk R.radius R.smaller.le R.positive t (hne t)

/-- The identification of the native end with the part of norm `< r` of the corrected cusp
quotient. -/
private def endIdent (R : CanonicalRadius c hc) :
    nativeEndOpen (-2*Real.pi / Real.log R.radius) ≃ₜ
      {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < R.radius} :=
  Classical.choose (nativeEnd_identification_at c hc (-2*Real.pi / Real.log R.radius)
    (collar_radius R).1 (collar_radius R).2.1 R.radius (collar_radius R).2.2 R.smaller)

end Attachment

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def intrinsicAttachment {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    nativeEndOpen (-2*Real.pi / Real.log R.radius) ≃ₜ {q : IntrinsicCap R // intrinsicHeight R q ≠ 0} :=
  (endIdent R).trans (radiusCapPuncture R.radius R.smaller.le R.positive).symm
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicAttachment_exponential {c : ℂ} {hc : AdmissibleConstant c}
    (R : CanonicalRadius c hc) (z : UpperHalfPlane) (x : E 4)
    (hrep : 1 / (-2*Real.pi / Real.log R.radius) < (cuspParameter z).im)
    (hz : openCenterMk (z,x) ∈ nativeEndOpen (-2*Real.pi / Real.log R.radius)) :
    ∃ t : ToricOpen 2 R.radius,
      t.val = ((fun j => Complex.exp (2*Real.pi*Complex.I*
        nativeLogPeriodMap c (cuspParameter z)
          (realForm.embed x - nativeCuspPolynomial (cuspParameter z)) j)), cuspExponential z) ∧
      letI := nativeFilledToricAction c hc R.radius R.smaller.le
      (intrinsicAttachment R ⟨openCenterMk (z,x),hz⟩).val =
        (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t) : IntrinsicCap R) := by
  have hspec := (Classical.choose_spec (nativeEnd_identification_at c hc
    (-2*Real.pi / Real.log R.radius) (collar_radius R).1 (collar_radius R).2.1 R.radius
    (collar_radius R).2.2 R.smaller)).2 z x hrep
  let t : ToricOpen 2 R.radius := ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*
      nativeLogPeriodMap c (cuspParameter z)
        (realForm.embed x - nativeCuspPolynomial (cuspParameter z)) j)), cuspExponential z),
    fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _),
    (cuspExponential_norm_lt _ z hrep).trans_eq (collar_radius R).2.2⟩
  refine ⟨t, rfl, ?_⟩
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  have ht : radiusCapHeight R.radius R.smaller.le
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t)) ≠ 0 := by
    have h1 := radiusCapHeight_mk (c := c) (hc := hc) R.radius R.smaller.le
      (denseTorusPoint nativePeriodicFan R.radius t)
    have h2 := toricHeight_dense nativePeriodicFan t
    exact fun h => norm_pos_iff.mp t.property.2.1 (h2.symm.trans (h1.symm.trans h))
  have hP : radiusCapPuncture R.radius R.smaller.le R.positive
      ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t), ht⟩ =
      endIdent R ⟨openCenterMk (z,x),hz⟩ :=
    Subtype.ext ((radiusCapPuncture_mk R.radius R.smaller.le R.positive t ht).trans hspec.symm)
  change ((radiusCapPuncture R.radius R.smaller.le R.positive).symm
    (endIdent R ⟨openCenterMk (z,x),hz⟩)).val = _
  rw [← hP, Homeomorph.symm_apply_apply]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev IntrinsicAssembly {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :=
  _root_.Glue (Subtype.val : nativeEndOpen (-2*Real.pi / Real.log R.radius) → OpenCenter)
    (fun u => (intrinsicAttachment R u).val)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section Gluing

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The attachment is biholomorphic onto the punctured cap. -/
private theorem attachment_bihol (R : CanonicalRadius c hc) :
    Bihol (E := E₃) (F := Fin 3 → ℂ)
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts
        (nativeEndOpen (-2*Real.pi / Real.log R.radius)))
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts (capPunct R))
      (intrinsicAttachment R) :=
  Bihol.trans _ _ _ (Classical.choose_spec (nativeEnd_identification_at c hc
    (-2*Real.pi / Real.log R.radius) (collar_radius R).1 (collar_radius R).2.1 R.radius
    (collar_radius R).2.2 R.smaller)).1 (Bihol.symm _ _ (puncture_bihol R))

/-- The complex structure of the cap in the model of the open center. -/
private def capAtlasE (R : CanonicalRadius c hc) : Atlas E₃ (IntrinsicCap R) :=
  changeModelAtlas fillingModel (intrinsicCapAtlas R)

private theorem end_open (R : CanonicalRadius c hc) :
    IsOpenEmbedding (Subtype.val : nativeEndOpen (-2*Real.pi / Real.log R.radius) → OpenCenter) :=
  (nativeEndOpen _).isOpen.isOpenEmbedding_subtypeVal

private theorem attach_open (R : CanonicalRadius c hc) :
    IsOpenEmbedding (fun u : nativeEndOpen (-2*Real.pi / Real.log R.radius) =>
      (intrinsicAttachment R u).val) :=
  (capPunct R).isOpen.isOpenEmbedding_subtypeVal.comp (intrinsicAttachment R).isOpenEmbedding

/-- The identification of the end with the punctured cap is biholomorphic in the model of the
open center. -/
private theorem attach_overlap (R : CanonicalRadius c hc) :
    letI := (constructedOpenAtlas c hc).charts
    letI := (capAtlasE R).charts
    ComplexManifold.overlapHolomorphic (E := E₃) (end_open R) (attach_open R) := by
  classical
  let _ := (constructedOpenAtlas c hc).charts
  have := (constructedOpenAtlas c hc).manifold
  let _ := (capAtlasE R).charts
  have := (capAtlasE R).manifold
  let U := nativeEndOpen (-2*Real.pi / Real.log R.radius)
  let V := capPunct R
  have hid := changeModelAtlas_identity fillingModel (intrinsicCapAtlas R)
  have hG := attachment_bihol R
  by_cases hA : Nonempty U
  · have := hA
    have : Nonempty OpenCenter := hA.map Subtype.val
    have : Nonempty (IntrinsicCap R) := hA.map (fun x => (intrinsicAttachment R x).val)
    rw [ComplexManifold.overlapHolomorphic_iff]
    constructor
    · have hr : range (Subtype.val : U → OpenCenter) = (U : Set OpenCenter) :=
        Subtype.range_coe
      rw [hr, ComplexManifold.holomorphic_on_open_iff]
      have h : (fun x : U => Glue.transitionLR (end_open R)
          (fun x : U => (intrinsicAttachment R x).val) (x : OpenCenter)) =
          fun x => (intrinsicAttachment R x).val := by
        funext x
        exact Glue.transitionLR_apply (end_open R) x
      rw [h]
      have h1 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
          (intrinsicCapAtlas R).charts (fun x => (intrinsicAttachment R x).val) := by
        have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
            (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts V)
            (intrinsicAttachment R) := hG.1
        let _ := (intrinsicCapAtlas R).charts
        have := (intrinsicCapAtlas R).manifold
        unfold Hol at h2 ⊢
        exact (ComplexManifold.holomorphic_into_open_iff V (intrinsicAttachment R)).1 h2
      exact hol_comp (f := fun x : U => (intrinsicAttachment R x).val) (g := id) _ _ _ h1 hid.1
    · have hr : range (fun x : U => (intrinsicAttachment R x).val) = (V : Set (IntrinsicCap R)) := by
        ext y
        constructor
        · rintro ⟨a, rfl⟩
          exact (intrinsicAttachment R a).2
        · intro hy
          exact ⟨(intrinsicAttachment R).symm ⟨y, hy⟩, by simp⟩
      rw [hr, ComplexManifold.holomorphic_on_open_iff]
      have h : (fun y : V => Glue.transitionRL (attach_open R) (Subtype.val : U → OpenCenter)
          (y : IntrinsicCap R)) = fun y => ((intrinsicAttachment R).symm y).val := by
        funext y
        have hy : (y : IntrinsicCap R) =
            (fun x : U => (intrinsicAttachment R x).val) ((intrinsicAttachment R).symm y) := by
          exact (congrArg Subtype.val ((intrinsicAttachment R).apply_symm_apply y)).symm
        rw [hy, Glue.transitionRL_apply (attach_open R)]
      rw [h]
      have hV : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (capAtlasE R).charts V)
          (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts V)
          (id : V → V) := by
        let _ := (intrinsicCapAtlas R).charts
        have := (intrinsicCapAtlas R).manifold
        have h2 := hid.2
        unfold Hol at h2 ⊢
        rw [ComplexManifold.holomorphic_into_open_iff]
        exact h2.comp contMDiff_subtype_val
      have h3 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts V)
          (constructedOpenAtlas c hc).charts (fun y : V => ((intrinsicAttachment R).symm y).val) := by
        have h2 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (intrinsicCapAtlas R).charts V)
            (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (constructedOpenAtlas c hc).charts U)
            (intrinsicAttachment R).symm := hG.2
        let _ := (intrinsicCapAtlas R).charts
        unfold Hol at h2 ⊢
        exact (ComplexManifold.holomorphic_into_open_iff U
          (fun y : V => (intrinsicAttachment R).symm y)).1 h2
      exact hol_comp (f := (id : V → V)) (g := fun y : V => ((intrinsicAttachment R).symm y).val)
        _ _ _ hV h3
  · have : IsEmpty U := not_nonempty_iff.1 hA
    refine ⟨fun x => ?_, fun y => ?_⟩
    · exact absurd x.2 (by rintro ⟨a, -⟩; exact isEmptyElim a)
    · exact absurd y.2 (by rintro ⟨a, -⟩; exact isEmptyElim a)

end Gluing

def intrinsicAtlas {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    Atlas E₃ (IntrinsicAssembly R) :=
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (capAtlasE R).charts
  haveI := (capAtlasE R).manifold
  ⟨ComplexManifold.glueAtlas (E := E₃) (end_open R) (attach_open R),
    (ComplexManifold.holomorphic_gluing (end_open R) (attach_open R) (attach_overlap R)).1⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier

section CuspDisc

/-- The point of `ℍ` with a given cusp parameter. -/
private def cuspPt (ζ : ℂ) (h : 0 < ζ.im) : UpperHalfPlane :=
  nativeCuspHomeomorph.symm ⟨ζ, h⟩

private theorem cuspParameter_cuspPt (ζ : ℂ) (h : 0 < ζ.im) : cuspParameter (cuspPt ζ h) = ζ :=
  congrArg (fun w : UpperHalfPlane => (w : ℂ)) (nativeCuspHomeomorph.apply_symm_apply ⟨ζ, h⟩)

private theorem cuspParameter_injective : Injective cuspParameter := by
  intro z w h
  exact nativeCuspHomeomorph.injective (UpperHalfPlane.ext h)

private theorem cuspPt_eq_iff (ζ : ℂ) (h : 0 < ζ.im) (z : UpperHalfPlane) :
    cuspPt ζ h = z ↔ cuspParameter z = ζ := by
  constructor
  · rintro rfl
    exact cuspParameter_cuspPt ζ h
  · intro hz
    exact cuspParameter_injective ((cuspParameter_cuspPt ζ h).trans hz.symm)

/-- The horoball `Im ζ > 1` of the cusp parameter lies in the precisely invariant horoball. -/
private theorem mem_horoball_of_one_lt {z : UpperHalfPlane} (hz : 1 < (cuspParameter z).im) :
    z ∈ horoball (1/2) := by
  have he : (cuspParameter z).im = 2*(Center.Native.cuspCoord z).im := by simp [cuspParameter]
  change (1/2:ℝ) < (Center.Native.cuspCoord z).im
  linarith

/-- The cusp disc of the compact base: `q = e^{2πiζ} ↦ [ζ]`, and the cusp at `q = 0`. -/
private def cuspDisc (q : ℂ) : CompactBase :=
  if h : 0 < (Complex.log q / (2*Real.pi*Complex.I)).im then
    ((baseMk (cuspPt _ h) : BaseOrbifold) : CompactBase) else cuspPoint

private theorem cuspDisc_zero : cuspDisc 0 = cuspPoint := by
  simp [cuspDisc]

/-- On exponentials the cusp disc is the class of the point with that cusp parameter. -/
private theorem cuspDisc_exp (ζ : ℂ) (hζ : 0 < ζ.im) :
    cuspDisc (Complex.exp (2*Real.pi*Complex.I*ζ)) =
      ((baseMk (cuspPt ζ hζ) : BaseOrbifold) : CompactBase) := by
  set q := Complex.exp (2*Real.pi*Complex.I*ζ)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  set s := Complex.log q / (2*Real.pi*Complex.I)
  have hs : Complex.exp (2*Real.pi*Complex.I*s) = Complex.exp (2*Real.pi*Complex.I*ζ) := by
    rw [mul_div_cancel₀ _ cuspPhase_ne_zero, Complex.exp_log hq0]
  obtain ⟨k, hk⟩ := (cuspExp_eq_iff s ζ).1 hs
  have hsim : 0 < s.im := by
    rw [hk]; simpa using hζ
  rw [cuspDisc, dif_pos hsim]
  have hpt : cuspPt s hsim = Center.Native.a₀ ^ k • cuspPt ζ hζ := by
    rw [cuspPt_eq_iff, cuspParameter_zpow, cuspParameter_cuspPt, hk]
  rw [hpt, baseMk_smul]

/-- A nonzero point of the disc of radius `e^{-2π}` is the exponential of a point of the strip
`Im ζ > 1`. -/
private theorem exists_log (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < Real.exp (-2*Real.pi*1)) :
    ∃ ζ : ℂ, 1 < ζ.im ∧ Complex.exp (2*Real.pi*Complex.I*ζ) = q := by
  refine ⟨Complex.log q / (2*Real.pi*Complex.I), ?_, ?_⟩
  · rw [cuspLog_im]
    have hl : Real.log ‖q‖ < -2*Real.pi*1 :=
      (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)).mpr hq1
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [mul_div_cancel₀ _ cuspPhase_ne_zero, Complex.exp_log hq]

private theorem exp_norm_lt (ζ : ℂ) (hζ : 1 < ζ.im) :
    ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < Real.exp (-2*Real.pi*1) := by
  rw [cuspExp_norm]
  apply Real.exp_lt_exp.mpr
  nlinarith [Real.pi_pos]

private theorem cuspDisc_ne_cusp (q : ℂ) (hq : q ≠ 0) (hq1 : ‖q‖ < Real.exp (-2*Real.pi*1)) :
    cuspDisc q ≠ cuspPoint := by
  obtain ⟨ζ, hζ, rfl⟩ := exists_log q hq hq1
  rw [cuspDisc_exp ζ (by linarith)]
  exact OnePoint.coe_ne_infty _

private theorem cuspDisc_injOn :
    Set.InjOn cuspDisc (Metric.ball 0 (Real.exp (-2*Real.pi*1))) := by
  intro q hq q' hq' h
  rw [Metric.mem_ball, dist_zero_right] at hq hq'
  by_cases h0 : q = 0
  · by_cases h0' : q' = 0
    · rw [h0, h0']
    · rw [h0, cuspDisc_zero] at h
      exact absurd h.symm (cuspDisc_ne_cusp q' h0' hq')
  · by_cases h0' : q' = 0
    · rw [h0', cuspDisc_zero] at h
      exact absurd h (cuspDisc_ne_cusp q h0 hq)
    obtain ⟨ζ, hζ, rfl⟩ := exists_log q h0 hq
    obtain ⟨ζ', hζ', rfl⟩ := exists_log q' h0' hq'
    rw [cuspDisc_exp ζ (by linarith), cuspDisc_exp ζ' (by linarith)] at h
    have hb := Quotient.exact (OnePoint.coe_injective h)
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hb)
    have h1 : cuspPt ζ' (by linarith) ∈ horoball (1/2) :=
      mem_horoball_of_one_lt (by rw [cuspParameter_cuspPt]; exact hζ')
    have h2 : baseAction g (cuspPt ζ' (by linarith)) ∈ horoball (1/2) := by
      rw [← Γ_smul_def, hg]
      exact mem_horoball_of_one_lt (by rw [cuspParameter_cuspPt]; exact hζ)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (horoballPreciselyInvariant le_rfl g _ h1 h2)
    have he : ζ = ζ' + n := by
      have := congrArg cuspParameter hg
      rw [cuspParameter_zpow, cuspParameter_cuspPt, cuspParameter_cuspPt] at this
      exact this.symm
    rw [he, cuspExp_add_int]

/-- The orbit map to the compact base, read on cusp parameters, is holomorphic and open. -/
private theorem cuspChart_inverse :
    ∀ ζ₀ : ℂ, 0 < ζ₀.im →
      letI := markedCompactBaseAtlas.charts
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1
        (@id (ℂ → CompactBase) fun ζ => ((baseMk (nativeCuspHomeomorph.symm
          (UpperHalfPlane.ofComplex ζ)) : BaseOrbifold) : CompactBase)) ζ₀ := by
  intro ζ₀ hζ₀
  letI := coarseBaseAtlas.charts
  letI := markedCompactBaseAtlas.charts
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 UpperHalfPlane.ofComplex ζ₀ :=
    UpperHalfPlane.contMDiffAt_ofComplex hζ₀
  have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 nativeCuspHomeomorph.symm :=
    nativeCuspHomeomorph_biholomorphic.2
  have h3 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 baseMk := baseMk_holomorphic
  have h4 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (OnePoint.some : BaseOrbifold → CompactBase) :=
    marked_compact_inclusion
  exact (h4.contMDiffAt.comp ζ₀ (h3.contMDiffAt.comp ζ₀ (h2.contMDiffAt.comp ζ₀ h1)))

private theorem cuspChart_open (S : Set ℂ) (hS : IsOpen S) (hS0 : ∀ ζ ∈ S, 0 < ζ.im) :
    IsOpen ((fun ζ => ((baseMk (nativeCuspHomeomorph.symm
      (UpperHalfPlane.ofComplex ζ)) : BaseOrbifold) : CompactBase)) '' S) := by
  have h1 : UpperHalfPlane.ofComplex '' S = (fun z : UpperHalfPlane => (z : ℂ)) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change ((UpperHalfPlane.ofComplex w : UpperHalfPlane) : ℂ) ∈ S
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hS0 w hw)]
      exact hw
    · intro hz
      exact ⟨z, hz, UpperHalfPlane.ofComplex_apply z⟩
  have h2 : IsOpen (UpperHalfPlane.ofComplex '' S) := by
    rw [h1]; exact hS.preimage UpperHalfPlane.continuous_coe
  have h3 := nativeCuspHomeomorph.symm.isOpenMap _ h2
  have h4 : IsOpenMap baseMk := isOpenMap_quotient_mk'_mul
  have h5 := OnePoint.isOpenEmbedding_coe.isOpenMap _ (h4 _ h3)
  rw [Set.image_image, Set.image_image] at h5
  rw [← Set.image_image (g := fun z => ((baseMk (nativeCuspHomeomorph.symm z) : BaseOrbifold) :
    CompactBase)) (f := UpperHalfPlane.ofComplex)]
  simpa only [Set.image_image] using h5

/-- Near each point of the disc of radius `e^{-2π}` the cusp disc agrees with a holomorphic map
which is open on that neighbourhood. -/
private theorem cuspDisc_local (q₀ : ℂ) (hq₀ : q₀ ∈ Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*1))) :
    ∃ W : Set ℂ, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ Metric.ball 0 (Real.exp (-2*Real.pi*1)) ∧
      ∃ G : ℂ → CompactBase, (∀ q ∈ W, cuspDisc q = G q) ∧
        HolOn complexCharts markedCompactBaseAtlas.charts G W ∧
        ∀ V : Set ℂ, IsOpen V → V ⊆ W → IsOpen (G '' V) := by
  letI := markedCompactBaseAtlas.charts
  have hpi := Real.pi_pos
  by_cases h0 : q₀ = 0
  · subst h0
    obtain ⟨φ, hs0, hφ0, -, hφs, Y₀, hY⟩ := compactBase_compatibility.2.2
    set Y := max Y₀ 1
    set ρ₀ := Real.exp (-2*Real.pi*Y)
    have hρ₀ : ρ₀ ≤ Real.exp (-2*Real.pi*1) :=
      Real.exp_le_exp.mpr (by nlinarith [le_max_right Y₀ 1])
    have h0t : (0:ℂ) ∈ φ.target := hφ0 ▸ φ.map_source hs0
    have heq : ∀ q ∈ Metric.ball (0:ℂ) ρ₀, q ∈ φ.target ∧ cuspDisc q = φ.symm q := by
      intro q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      by_cases hq0 : q = 0
      · subst hq0
        refine ⟨h0t, ?_⟩
        rw [cuspDisc_zero, ← hφ0, φ.left_inv hs0]
      · obtain ⟨ζ, -, rfl⟩ := exists_log q hq0 (hq.trans_le hρ₀)
        have hζY : Y < ζ.im := by
          rw [cuspExp_norm] at hq
          have := Real.exp_lt_exp.mp hq
          nlinarith
        have hζ0 : 0 < ζ.im := lt_of_lt_of_le zero_lt_one (le_max_right Y₀ 1) |>.trans hζY
        obtain ⟨hzs, hzv⟩ := hY (cuspPt ζ hζ0) (by
          rw [cuspParameter_cuspPt]; exact (le_max_left Y₀ 1).trans_lt hζY)
        have he : cuspExponential (cuspPt ζ hζ0) = Complex.exp (2*Real.pi*Complex.I*ζ) := by
          rw [cuspExponential, cuspParameter_cuspPt]
        rw [he] at hzv
        refine ⟨hzv ▸ φ.map_source hzs, ?_⟩
        rw [cuspDisc_exp ζ hζ0, ← hzv, φ.left_inv hzs]
    refine ⟨Metric.ball 0 ρ₀ ∩ φ.target, Metric.isOpen_ball.inter φ.open_target,
      ⟨Metric.mem_ball_self (Real.exp_pos _), h0t⟩,
      fun q (hq : q ∈ Metric.ball 0 ρ₀ ∩ φ.target) => Metric.ball_subset_ball hρ₀ hq.1, φ.symm,
      fun q (hq : q ∈ Metric.ball 0 ρ₀ ∩ φ.target) => (heq q hq.1).2, ?_, ?_⟩
    · exact (hφs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 φ.symm φ.target).mono fun q hq => hq.2
    · intro V hV hVW
      exact φ.symm.isOpen_image_of_subset_source hV fun q hq => (hVW hq).2
  · obtain ⟨ζ₀, hζ₀, rfl⟩ := exists_log q₀ h0 (by simpa using hq₀)
    have hf : ContDiffOn ℂ 1 (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ))
        (logStripOpen 1 : Set ℂ) :=
      ((contDiff_const.mul contDiff_id).cexp).contDiffOn
    have hd : deriv (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ)) ζ₀ ≠ 0 := by
      have h : HasDerivAt (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ))
          (Complex.exp (2*Real.pi*Complex.I*ζ₀) * (2*Real.pi*Complex.I)) ζ₀ := by
        have := ((hasDerivAt_id ζ₀).const_mul (2*Real.pi*Complex.I)).cexp
        simpa using this
      rw [h.deriv]
      exact mul_ne_zero (Complex.exp_ne_zero _) cuspPhase_ne_zero
    obtain ⟨ψ, hψ, hζψ, hsub, hψs⟩ :=
      holomorphic_inverse_chart (logStripOpen 1).isOpen hf hζ₀ hd
    let G : ℂ → CompactBase := fun q => ((baseMk (nativeCuspHomeomorph.symm
      (UpperHalfPlane.ofComplex (ψ.symm q))) : BaseOrbifold) : CompactBase)
    have him : ∀ q ∈ ψ.target, 1 < (ψ.symm q).im := fun q hq => hsub (ψ.map_target hq)
    have hval : ∀ q ∈ ψ.target, Complex.exp (2*Real.pi*Complex.I*ψ.symm q) = q := by
      intro q hq
      have := ψ.right_inv hq
      rw [hψ] at this
      exact this
    have hball : ψ.target ⊆ Metric.ball 0 (Real.exp (-2*Real.pi*1)) := by
      intro q hq
      rw [Metric.mem_ball, dist_zero_right, ← hval q hq]
      exact exp_norm_lt _ (him q hq)
    have hq₀t : Complex.exp (2*Real.pi*Complex.I*ζ₀) ∈ ψ.target := by
      have := ψ.map_source hζψ
      rw [hψ] at this
      exact this
    refine ⟨ψ.target, ψ.open_target, hq₀t, hball, G, ?_, ?_, ?_⟩
    · intro q hq
      have h0' : 0 < (ψ.symm q).im := zero_lt_one.trans (him q hq)
      have he : cuspDisc q = cuspDisc (Complex.exp (2*Real.pi*Complex.I*ψ.symm q)) := by
        rw [hval q hq]
      rw [he, cuspDisc_exp _ h0']
      simp only [G, cuspPt, UpperHalfPlane.ofComplex_apply_of_im_pos h0']
    · intro q hq
      have hc := cuspChart_inverse (ψ.symm q) (zero_lt_one.trans (him q hq))
      have hs : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 ψ.symm q :=
        ((hψs q hq).contDiffAt (ψ.open_target.mem_nhds hq)).contMDiffAt
      exact (hc.comp q hs).contMDiffWithinAt
    · intro V hV hVW
      have hV' : IsOpen (ψ.symm '' V) := ψ.symm.isOpen_image_of_subset_source hV hVW
      have h := cuspChart_open (ψ.symm '' V) hV' (by
        rintro _ ⟨q, hq, rfl⟩; exact zero_lt_one.trans (him q (hVW hq)))
      rw [Set.image_image] at h
      exact h

private theorem cuspDisc_holOn :
    HolOn complexCharts markedCompactBaseAtlas.charts cuspDisc
      (Metric.ball 0 (Real.exp (-2*Real.pi*1))) := by
  letI := markedCompactBaseAtlas.charts
  intro q hq
  obtain ⟨W, hW, hqW, -, G, hG, hGh, -⟩ := cuspDisc_local q hq
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 G q :=
    (hGh : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 G W).contMDiffAt (hW.mem_nhds hqW)
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 cuspDisc q :=
    h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hW.mem_nhds hqW) fun x hx => hG x hx)
  exact h2.contMDiffWithinAt

private theorem cuspDisc_isOpenEmbedding :
    IsOpenEmbedding (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*1)) => cuspDisc q.val) := by
  letI := markedCompactBaseAtlas.charts
  have hcont : Continuous (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*1)) => cuspDisc q.val) := by
    have := (continuousOn_iff_continuous_restrict.mp
      (cuspDisc_holOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 cuspDisc _).continuousOn)
    exact this
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont
    (fun a b h => Subtype.ext (cuspDisc_injOn a.property b.property h)) ?_
  intro U hU
  obtain ⟨U', hU', rfl⟩ := hU
  have himg : (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*1)) => cuspDisc q.val) ''
      (Subtype.val ⁻¹' U') = cuspDisc '' (U' ∩ Metric.ball 0 (Real.exp (-2*Real.pi*1))) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, ⟨hq, q.property⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
      exact ⟨⟨q, hqb⟩, hq, rfl⟩
  rw [himg, isOpen_iff_forall_mem_open]
  rintro _ ⟨q₀, ⟨hq₀, hq₀b⟩, rfl⟩
  obtain ⟨W, hW, hq₀W, hWb, G, hG, -, hGo⟩ := cuspDisc_local q₀ hq₀b
  refine ⟨G '' (U' ∩ W), ?_, hGo _ (hU'.inter hW) Set.inter_subset_right,
    ⟨q₀, ⟨hq₀, hq₀W⟩, (hG q₀ hq₀W).symm⟩⟩
  rintro _ ⟨q, ⟨hq, hqW⟩, rfl⟩
  exact ⟨q, ⟨hq, hWb hqW⟩, hG q hqW⟩

end CuspDisc

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section CapProjection

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- A canonical radius is below `e^{-2π}`. -/
private theorem radius_lt_disc (R : CanonicalRadius c hc) :
    R.radius < Real.exp (-2*Real.pi*1) := by
  have hlog : Real.log R.radius < 0 := Real.log_neg R.positive R.less_one
  have h := R.physical_small
  rw [div_lt_one_of_neg hlog] at h
  rw [← Real.exp_log R.positive]
  exact Real.exp_lt_exp.mpr (by linarith)

private theorem height_lt (R : CanonicalRadius c hc) (x : IntrinsicCap R) :
    ‖intrinsicHeight R x‖ < R.radius := by
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  induction x using Quotient.inductionOn with
  | h p => exact p.property

private theorem height_dense (R : CanonicalRadius c hc) (t : ToricOpen 2 R.radius) :
    letI := nativeFilledToricAction c hc R.radius R.smaller.le
    intrinsicHeight R (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t)) = t.val.2 :=
  (radiusCapHeight_mk (c := c) (hc := hc) R.radius R.smaller.le
    (denseTorusPoint nativePeriodicFan R.radius t)).trans (toricHeight_dense nativePeriodicFan t)

/-- The height of the attached point of `[z, x]` is the cusp exponential of `z`. -/
private theorem height_attachment (R : CanonicalRadius c hc)
    (u : nativeEndOpen (-2*Real.pi / Real.log R.radius)) :
    ∃ z : UpperHalfPlane, ∃ x : E 4, openCenterMk (z,x) = u.val ∧
      1 / (-2*Real.pi / Real.log R.radius) < (cuspParameter z).im ∧
      intrinsicHeight R (intrinsicAttachment R u).val = cuspExponential z := by
  obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ (collar_radius R).1 u
  refine ⟨z, x, hzx, hz, ?_⟩
  have hu : u = ⟨openCenterMk (z,x), hzx ▸ u.property⟩ := Subtype.ext hzx.symm
  obtain ⟨t, ht, he⟩ := intrinsicAttachment_exponential R z x hz (hzx ▸ u.property)
  rw [hu, he, height_dense, ht]

end CapProjection

def intrinsicCapProjection {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    IntrinsicCap R → CompactBase :=
  fun x => cuspDisc (intrinsicHeight R x)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicCapProjection_values {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    (∀ x, intrinsicHeight R x = 0 → intrinsicCapProjection R x = cuspPoint) ∧
    (∀ u, intrinsicCapProjection R (intrinsicAttachment R u).val = (baseProjection u.val : CompactBase)) := by
  refine ⟨fun x hx => ?_, fun u => ?_⟩
  · change cuspDisc _ = _
    rw [hx, cuspDisc_zero]
  · obtain ⟨z, x, hzx, -, hh⟩ := height_attachment R u
    change cuspDisc _ = _
    rw [hh, cuspExponential, cuspDisc_exp _ (cuspParameter_positive z), ← hzx]
    have hz : cuspPt (cuspParameter z) (cuspParameter_positive z) = z :=
      (cuspPt_eq_iff _ _ z).2 rfl
    rw [hz]
    rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def intrinsicProjection {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    IntrinsicAssembly R → CompactBase :=
  _root_.Glue.lift (fun o => (baseProjection o : CompactBase)) (intrinsicCapProjection R)
    (fun u => ((intrinsicCapProjection_values R).2 u).symm)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicAtlas_local {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    letI := (constructedOpenAtlas c hc).charts
    letI := (intrinsicCapAtlas R).charts
    letI := (intrinsicAtlas R).charts
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1
      (_root_.Glue.inl (Subtype.val : nativeEndOpen (-2*Real.pi/Real.log R.radius) → OpenCenter)
        (fun x => (intrinsicAttachment R x).val)) ∧
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,E₃) 1
      (_root_.Glue.inr (Subtype.val : nativeEndOpen (-2*Real.pi/Real.log R.radius) → OpenCenter)
        (fun x => (intrinsicAttachment R x).val)) := by
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (capAtlasE R).charts
  haveI := (capAtlasE R).manifold
  obtain ⟨-, hL, hR⟩ :=
    ComplexManifold.holomorphic_gluing (end_open R) (attach_open R) (attach_overlap R)
  letI := (intrinsicCapAtlas R).charts
  have hid := isLocalDiffeomorph_of_bihol _ _ _
    (changeModelAtlas_identity fillingModel (intrinsicCapAtlas R))
  letI := (intrinsicAtlas R).charts
  refine ⟨hL, fun x => ?_⟩
  exact (hid x).comp (K := 𝓘(ℂ,E₃)) (P := IntrinsicAssembly R) (hR x)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section CapRestriction

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The class of a point of the tube in the cap. -/
private def capMk (R : CanonicalRadius c hc) (t : ToricTube nativeSmoothFan nativeFanHeightOne R.radius) :
    IntrinsicCap R :=
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  Quotient.mk _ t

private theorem capMk_surjective (R : CanonicalRadius c hc) (y : IntrinsicCap R) :
    ∃ t, capMk R t = y := by
  letI := nativeFilledToricAction c hc R.radius R.smaller.le
  exact Quotient.exists_rep y

private theorem capMk_local (R : CanonicalRadius c hc) :
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
    letI := (intrinsicCapAtlas R).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (capMk R) :=
  radiusCapAtlas_local R.radius R.smaller.le R.free R.proper

/-- The native corrected shears of two radii agree at points of smaller height. -/
private theorem native_shear_congr (r s : ℝ) (hr : r ≤ (nativeCuspPeriodData c hc).radius)
    (hs : s ≤ (nativeCuspPeriodData c hc).radius) (ell : Fin 2 → ℤ)
    (x : ToricFanSpace nativeSmoothFan)
    (hx : ‖toricHeight nativeSmoothFan nativeFanHeightOne x‖ < min r s) :
    toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
        (nativeRestrictedUnits c hc r hr) ell x =
      toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears s
        (nativeRestrictedUnits c hc s hs) ell x := by
  obtain ⟨i, p, rfl⟩ := toricChartMap_covered nativeSmoothFan x
  rw [toricUnitShear_chart, toricUnitShear_chart]
  congr 2
  funext k
  unfold toricUnitValue
  rw [dif_pos (lt_of_lt_of_le hx (min_le_left _ _)), dif_pos (lt_of_lt_of_le hx (min_le_right _ _))]
  rfl

/-- The inclusion of the tube of a smaller radius. -/
private def tubeIncl {r s : ℝ} (hsr : s ≤ r)
    (t : ToricTube nativeSmoothFan nativeFanHeightOne s) : ToricTube nativeSmoothFan nativeFanHeightOne r :=
  ⟨t.val, t.property.trans_le hsr⟩

private theorem tubeIncl_smul (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius)
    (m : Multiplicative (Fin 2 → ℤ)) (t : ToricTube nativeSmoothFan nativeFanHeightOne S.radius) :
    tubeIncl hSR (letI := nativeFilledToricAction c hc S.radius S.smaller.le; m • t) =
      (letI := nativeFilledToricAction c hc R.radius R.smaller.le; m • tubeIncl hSR t) := by
  apply Subtype.ext
  change toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears S.radius
      (nativeRestrictedUnits c hc S.radius S.smaller.le) m.toAdd t.val =
    toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears R.radius
      (nativeRestrictedUnits c hc R.radius R.smaller.le) m.toAdd t.val
  exact native_shear_congr _ _ _ _ m.toAdd t.val (lt_min t.property (t.property.trans_le hSR))

private theorem tubeIncl_local {r s : ℝ} (hsr : s ≤ r) :
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne s).charts
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (tubeIncl hsr) := by
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne s).charts
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
  letI := (toricFanAtlas nativeSmoothFan).charts
  intro t
  have hS := toricTube_inclusion_localBiholomorphic nativeSmoothFan nativeFanHeightOne s
  have hR := toricTube_inclusion_localBiholomorphic nativeSmoothFan nativeFanHeightOne r
  exact ComplexGeometry.cusp_localDiffeomorph_cancel
    (X := ToricTube nativeSmoothFan nativeFanHeightOne s)
    (Y := ToricTube nativeSmoothFan nativeFanHeightOne r) (Z := ToricFanSpace nativeSmoothFan)
    (f := tubeIncl hsr) (g := Subtype.val) Subtype.val_injective (hS t) (hR _)

/-- The part of the cap of height below `ρ`. -/
private def capU (R : CanonicalRadius c hc) (ρ : ℝ) : TopologicalSpace.Opens (IntrinsicCap R) :=
  ⟨{x | ‖intrinsicHeight R x‖ < ρ}, isOpen_lt (height_cont R).norm continuous_const⟩

private theorem capRestriction_exists (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    letI := (intrinsicCapAtlas R).charts
    ∃ e : IntrinsicCap S ≃ₜ capU R S.radius,
      Bihol (intrinsicCapAtlas S).charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (capU R S.radius)) e ∧
      ∀ t, (e (capMk S t)).val = capMk R (tubeIncl hSR t) := by
  letI := (intrinsicCapAtlas R).charts
  haveI := (intrinsicCapAtlas R).manifold
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne S.radius).charts
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  letI := nativeFilledToricAction c hc S.radius S.smaller.le
  haveI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
      (ToricTube nativeSmoothFan nativeFanHeightOne S.radius) :=
    ⟨fun m => (correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears S.radius
      (nativeRestrictedUnits c hc S.radius S.smaller.le) m.toAdd).continuous⟩
  let ψ : ToricTube nativeSmoothFan nativeFanHeightOne S.radius → capU R S.radius := fun t =>
    ⟨capMk R (tubeIncl hSR t), t.property⟩
  have hincl := tubeIncl_local hSR
  have qR := capMk_local R
  have qS := capMk_local S
  have hψ' : IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (capMk R ∘ tubeIncl hSR) :=
    fun t => IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ,Fin 3 → ℂ)) (P := IntrinsicCap R) (hincl t) (qR _)
  have hψ : IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 ψ := fun t =>
    ComplexGeometry.cusp_localDiffeomorph_cancel (X := ToricTube nativeSmoothFan nativeFanHeightOne S.radius)
      (Y := capU R S.radius) (Z := IntrinsicCap R) (f := ψ) (g := Subtype.val)
      Subtype.val_injective (hψ' t) (ComplexManifold.open_inclusion (capU R S.radius) (ψ t))
  have hinj : Function.Injective (tubeIncl (r := R.radius) hSR) :=
    fun a b hab => Subtype.ext (by have h' := congrArg Subtype.val hab; exact h')
  let e : IntrinsicCap S ≃ₜ capU R S.radius :=
    ComplexManifold.orbitHomeomorph (G := Multiplicative (Fin 2 → ℤ)) ψ
    (IsLocalDiffeomorph.contMDiff hψ).continuous (IsLocalDiffeomorph.isOpenMap hψ)
    (by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := capMk_surjective R y
      exact ⟨⟨x.val, hy⟩, rfl⟩)
    (by
      intro a b
      constructor
      · intro hab
        have h1 := congrArg Subtype.val hab
        letI := nativeFilledToricAction c hc R.radius R.smaller.le
        obtain ⟨m, hm⟩ := Quotient.exact h1.symm
        refine ⟨m, hinj ?_⟩
        rw [tubeIncl_smul R S hSR]
        exact hm.symm
      · rintro ⟨m, rfl⟩
        apply Subtype.ext
        change capMk R (tubeIncl hSR a) = capMk R (tubeIncl hSR (m • a))
        rw [tubeIncl_smul R S hSR]
        letI := nativeFilledToricAction c hc R.radius R.smaller.le
        exact Quotient.sound ⟨m⁻¹, by
          show m⁻¹ • m • tubeIncl hSR a = tubeIncl hSR a
          rw [inv_smul_smul]⟩)
  refine ⟨e, ⟨fun y => ?_, fun u => ?_⟩, fun t => rfl⟩
  · letI := (intrinsicCapAtlas S).charts
    obtain ⟨t, rfl⟩ := capMk_surjective S y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (qS t)
      (IsLocalDiffeomorph.contMDiff hψ t)
  · letI := (intrinsicCapAtlas S).charts
    obtain ⟨y, rfl⟩ := e.surjective u
    obtain ⟨t, rfl⟩ := capMk_surjective S y
    have hc : ContMDiffAt 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (e.symm ∘ ψ) t :=
      (qS.contMDiff t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t' => e.symm_apply_apply (capMk S t'))
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (φ := ψ) (hψ t) hc

/-- The identification of the cap of a smaller radius with the low part of the cap. -/
private def capRestrictionHom (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    IntrinsicCap S ≃ₜ capU R S.radius :=
  Classical.choose (capRestriction_exists R S hSR)

private theorem capRestrictionHom_mk (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) (t) :
    (capRestrictionHom R S hSR (capMk S t)).val = capMk R (tubeIncl hSR t) :=
  (Classical.choose_spec (capRestriction_exists R S hSR)).2 t

private theorem capRestrictionHom_bihol (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    letI := (intrinsicCapAtlas R).charts
    Bihol (intrinsicCapAtlas S).charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (capU R S.radius))
      (capRestrictionHom R S hSR) :=
  (Classical.choose_spec (capRestriction_exists R S hSR)).1

end CapRestriction

def intrinsicCapInclusion {c : ℂ} {hc : AdmissibleConstant c}
    (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) : IntrinsicCap S → IntrinsicCap R :=
  fun x => (capRestrictionHom R S hSR x).val
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicCapInclusion_mk {c : ℂ} {hc : AdmissibleConstant c}
    (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius)
    (t : ToricTube nativeSmoothFan nativeFanHeightOne S.radius) :
    letI := nativeFilledToricAction c hc S.radius S.smaller.le
    letI := nativeFilledToricAction c hc R.radius R.smaller.le
    intrinsicCapInclusion R S hSR (Quotient.mk _ t) =
      (Quotient.mk _ (⟨t.val,lt_of_lt_of_le t.property hSR⟩ : ToricTube nativeSmoothFan nativeFanHeightOne R.radius) : IntrinsicCap R) :=
  capRestrictionHom_mk R S hSR t
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section Shrink

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem delta_mono (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    -2*Real.pi / Real.log S.radius ≤ -2*Real.pi / Real.log R.radius := by
  have hR : Real.log R.radius < 0 := Real.log_neg R.positive R.less_one
  have hl : Real.log S.radius ≤ Real.log R.radius := Real.log_le_log S.positive hSR
  have hS : Real.log S.radius < 0 := Real.log_neg S.positive S.less_one
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_left ((inv_le_inv_of_neg hR hS).2 hl) (by linarith [Real.pi_pos])

private theorem endOpen_mono (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius)
    (x : OpenCenter) (hx : x ∈ nativeEndOpen (-2*Real.pi / Real.log S.radius)) :
    x ∈ nativeEndOpen (-2*Real.pi / Real.log R.radius) := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨p, lt_of_lt_of_le hp (delta_mono R S hSR), rfl⟩

private theorem dense_val_eq {ρ ρ' : ℝ} (t : ToricOpen 2 ρ) (t' : ToricOpen 2 ρ')
    (h : t.val = t'.val) :
    (denseTorusPoint nativePeriodicFan ρ t).val = (denseTorusPoint nativePeriodicFan ρ' t').val := by
  obtain ⟨v, hv⟩ := t
  obtain ⟨v', hv'⟩ := t'
  simp only at h
  subst h
  rfl

/-- For any horoball representative of a point of the end, the height of the attached point is
the cusp exponential. -/
private theorem height_attachment_rep (R : CanonicalRadius c hc) (z : UpperHalfPlane) (x : E 4)
    (hz : 1 / (-2*Real.pi / Real.log R.radius) < (cuspParameter z).im)
    (u : nativeEndOpen (-2*Real.pi / Real.log R.radius)) (hu : openCenterMk (z,x) = u.val) :
    intrinsicHeight R (intrinsicAttachment R u).val = cuspExponential z := by
  have hu' : u = ⟨openCenterMk (z,x), hu ▸ u.property⟩ := Subtype.ext hu.symm
  obtain ⟨t, ht, he⟩ := intrinsicAttachment_exponential R z x hz (hu ▸ u.property)
  rw [hu', he, height_dense, ht]

/-- A point of the end of `R` lies in the end of `S` exactly when it is attached at height below
the radius of `S`. -/
private theorem deep_end_iff (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius)
    (a : nativeEndOpen (-2*Real.pi / Real.log R.radius)) :
    a.val ∈ nativeEndOpen (-2*Real.pi / Real.log S.radius) ↔
      ‖intrinsicHeight R (intrinsicAttachment R a).val‖ < S.radius := by
  have hpi := Real.pi_pos
  have hinv : 1 / (-2*Real.pi / Real.log R.radius) ≤ 1 / (-2*Real.pi / Real.log S.radius) :=
    one_div_le_one_div_of_le (collar_radius S).1 (delta_mono R S hSR)
  constructor
  · intro ha
    obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ (collar_radius S).1 ⟨a.val, ha⟩
    rw [height_attachment_rep R z x (lt_of_le_of_lt hinv hz) a hzx]
    exact (cuspExponential_norm_lt _ z hz).trans_eq (collar_radius S).2.2
  · intro ha
    obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ (collar_radius R).1 a
    rw [height_attachment_rep R z x hz a hzx] at ha
    rw [← hzx]
    refine nativeEndOpen_mk_mem _ (collar_radius S).1 (collar_radius S).2.1 z x ?_
    rw [← (collar_radius S).2.2, cuspExponential, cuspExp_norm] at ha
    have h := Real.exp_lt_exp.mp ha
    have hd := (collar_radius S).1
    rw [one_div_div]
    have hlog : Real.log S.radius < 0 := Real.log_neg S.positive S.less_one
    have he : -2*Real.pi/(-2*Real.pi / Real.log S.radius) = Real.log S.radius := by field_simp
    rw [he] at h
    rw [div_lt_iff_of_neg (by linarith)]
    linarith

/-- The end of a smaller radius is the part of the end of the larger radius attached at height
below the smaller radius. -/
private def shrinkEnd (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    nativeEndOpen (-2*Real.pi / Real.log S.radius) ≃
      {a : nativeEndOpen (-2*Real.pi / Real.log R.radius) //
        (intrinsicAttachment R a).val ∈ capU R S.radius} where
  toFun a := ⟨⟨a.val, endOpen_mono R S hSR a.val a.property⟩,
    (deep_end_iff R S hSR ⟨a.val, endOpen_mono R S hSR a.val a.property⟩).1 a.property⟩
  invFun b := ⟨b.val.val, (deep_end_iff R S hSR b.val).2 b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem shrink_cover (R S : CanonicalRadius c hc) :
    (capU R S.radius : Set (IntrinsicCap R)) ∪
      Set.range (fun u : nativeEndOpen (-2*Real.pi / Real.log R.radius) => (intrinsicAttachment R u).val) =
        Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : intrinsicHeight R x = 0
  · left
    change ‖intrinsicHeight R x‖ < S.radius
    rw [hx, norm_zero]
    exact S.positive
  · right
    exact ⟨(intrinsicAttachment R).symm ⟨x, hx⟩, by simp⟩

private theorem shrink_attachment (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius)
    (a : nativeEndOpen (-2*Real.pi / Real.log S.radius)) :
    capRestrictionHom R S hSR (intrinsicAttachment S a).val =
      ⟨(intrinsicAttachment R (shrinkEnd R S hSR a).val).val, (shrinkEnd R S hSR a).property⟩ := by
  apply Subtype.ext
  change (capRestrictionHom R S hSR (intrinsicAttachment S a).val).val =
    (intrinsicAttachment R (shrinkEnd R S hSR a).val).val
  have hinv : 1 / (-2*Real.pi / Real.log R.radius) ≤ 1 / (-2*Real.pi / Real.log S.radius) :=
    one_div_le_one_div_of_le (collar_radius S).1 (delta_mono R S hSR)
  obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ (collar_radius S).1 a
  have ha : a = ⟨openCenterMk (z,x), hzx ▸ a.property⟩ := Subtype.ext hzx.symm
  obtain ⟨t, ht, he⟩ := intrinsicAttachment_exponential S z x hz (hzx ▸ a.property)
  have hb : (shrinkEnd R S hSR a).val = ⟨openCenterMk (z,x), hzx ▸ (shrinkEnd R S hSR a).val.property⟩ :=
    Subtype.ext hzx.symm
  obtain ⟨t', ht', he'⟩ := intrinsicAttachment_exponential R z x (lt_of_le_of_lt hinv hz)
    (hzx ▸ (shrinkEnd R S hSR a).val.property)
  rw [hb, he']
  conv_lhs => rw [ha, he]
  change (capRestrictionHom R S hSR (capMk S _)).val = capMk R _
  exact (capRestrictionHom_mk R S hSR (denseTorusPoint nativePeriodicFan S.radius t)).trans
    (congrArg (capMk R) (Subtype.ext (dense_val_eq t t' (ht.trans ht'.symm))))

/-- The comparison of the assembly of a smaller radius with the restricted gluing. -/
private def shrinkDiagram (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) :
    IntrinsicAssembly S ≃ₜ
      Completion.RestrictedSpace (Subtype.val : nativeEndOpen (-2*Real.pi / Real.log R.radius) → OpenCenter)
        (fun u => (intrinsicAttachment R u).val) (capU R S.radius) :=
  _root_.Glue.diagramHomeomorph _ _ _ _ (shrinkEnd R S hSR)
    (Homeomorph.refl OpenCenter) (capRestrictionHom R S hSR) (fun _ => rfl)
    (fun a => shrink_attachment R S hSR a)

end Shrink

def intrinsicShrinking {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc)
    (hSR : S.radius ≤ R.radius) : IntrinsicAssembly S ≃ₜ IntrinsicAssembly R :=
  (shrinkDiagram R S hSR).trans (Completion.shrinkHomeomorph _ _ (end_open R) (attach_open R)
    (capU R S.radius) (shrink_cover R S))
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicShrinking_values {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc)
    (hSR : S.radius ≤ R.radius) :
    Bihol (intrinsicAtlas S).charts (intrinsicAtlas R).charts (intrinsicShrinking R S hSR) ∧
    (∀ o, intrinsicShrinking R S hSR (_root_.Glue.inl _ _ o) = _root_.Glue.inl _ _ o) ∧
    intrinsicProjection R ∘ intrinsicShrinking R S hSR = intrinsicProjection S := by
  have hl : ∀ o, intrinsicShrinking R S hSR (_root_.Glue.inl _ _ o) = _root_.Glue.inl _ _ o :=
    fun o => rfl
  have hr : ∀ x, intrinsicShrinking R S hSR (_root_.Glue.inr _ _ x) =
      _root_.Glue.inr _ _ (intrinsicCapInclusion R S hSR x) := fun x => rfl
  have hheight : ∀ x, intrinsicHeight R (intrinsicCapInclusion R S hSR x) = intrinsicHeight S x := by
    intro x
    obtain ⟨t, rfl⟩ := capMk_surjective S x
    change intrinsicHeight R (capRestrictionHom R S hSR (capMk S t)).val = _
    rw [capRestrictionHom_mk]
    rfl
  refine ⟨?_, hl, ?_⟩
  · apply bihol_of_isLocalDiffeomorph
    letI := (constructedOpenAtlas c hc).charts
    letI := (intrinsicCapAtlas S).charts
    letI := (intrinsicCapAtlas R).charts
    letI := (intrinsicAtlas R).charts
    haveI := (intrinsicCapAtlas R).manifold
    have hP := intrinsicAtlas_local S
    have hQ := intrinsicAtlas_local R
    have hC := isLocalDiffeomorph_of_bihol _ _ _ (capRestrictionHom_bihol R S hSR)
    have hV := ComplexManifold.open_inclusion (E := Fin 3 → ℂ) (M := IntrinsicCap R) (capU R S.radius)
    refine glue_isLocalDiffeomorph (intrinsicAtlas S).charts _ hP.1 hP.2 ?_ ?_
    · have heq : intrinsicShrinking R S hSR ∘ _root_.Glue.inl _ _ = _root_.Glue.inl _ _ := funext hl
      rw [heq]
      exact hQ.1
    · have heq : intrinsicShrinking R S hSR ∘ _root_.Glue.inr _ _ =
          _root_.Glue.inr _ _ ∘ Subtype.val ∘ capRestrictionHom R S hSR := funext hr
      rw [heq]
      intro x
      exact ((hC x).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := IntrinsicCap R) (hV _)).comp
        (K := 𝓘(ℂ, E₃)) (P := IntrinsicAssembly R) (hQ.2 _)
  · funext z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · rfl
    · change intrinsicCapProjection R (intrinsicCapInclusion R S hSR y) = intrinsicCapProjection S y
      change cuspDisc _ = cuspDisc _
      rw [hheight]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicShrinking_coherence {c : ℂ} {hc : AdmissibleConstant c}
    (R S T : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) (hTS : T.radius ≤ S.radius) :
    (intrinsicShrinking S T hTS).trans (intrinsicShrinking R S hSR) =
      intrinsicShrinking R T (hTS.trans hSR) ∧
    intrinsicShrinking R R le_rfl = Homeomorph.refl _ := by
  refine ⟨Homeomorph.ext fun z => ?_, Homeomorph.ext fun z => ?_⟩
  · revert z
    rw [← funext_iff]
    refine glue_ext (fun x => rfl) (fun y => ?_)
    change _root_.Glue.inr _ _ (intrinsicCapInclusion R S hSR (intrinsicCapInclusion S T hTS y)) =
      _root_.Glue.inr _ _ (intrinsicCapInclusion R T (hTS.trans hSR) y)
    obtain ⟨t, rfl⟩ := capMk_surjective T y
    congr 1
    change (capRestrictionHom R S hSR (capRestrictionHom S T hTS (capMk T t)).val).val =
      (capRestrictionHom R T (hTS.trans hSR) (capMk T t)).val
    rw [capRestrictionHom_mk, capRestrictionHom_mk, capRestrictionHom_mk]
    rfl
  · revert z
    rw [← funext_iff]
    refine glue_ext (fun x => rfl) (fun y => ?_)
    change _root_.Glue.inr _ _ (intrinsicCapInclusion R R le_rfl y) = _root_.Glue.inr _ _ y
    obtain ⟨t, rfl⟩ := capMk_surjective R y
    congr 1
    change (capRestrictionHom R R le_rfl (capMk R t)).val = _
    rw [capRestrictionHom_mk]
    rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicShrinking_cap {c : ℂ} {hc : AdmissibleConstant c}
    (R S : CanonicalRadius c hc) (hSR : S.radius ≤ R.radius) (x : IntrinsicCap S) :
    intrinsicShrinking R S hSR (_root_.Glue.inr _ _ x) =
      _root_.Glue.inr _ _ (intrinsicCapInclusion R S hSR x) := rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev intrinsicPuncture {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    {x : IntrinsicCap R // intrinsicHeight R x ≠ 0} ≃ₜ
      {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < R.radius} :=
  radiusCapPuncture R.radius R.smaller.le R.positive
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicPuncture_mk {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc)
    (t : ToricOpen 2 R.radius) :
    letI := nativeFilledToricAction c hc R.radius R.smaller.le
    ∀ ht : intrinsicHeight R (Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t)) ≠ 0,
      (intrinsicPuncture R ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan R.radius t),ht⟩).val =
        cuspToricMk (nativeCuspPeriodData c hc)
          ⟨t.val,⟨t.property.1,t.property.2.1,t.property.2.2.trans R.smaller⟩⟩ := radiusCapPuncture_mk R.radius R.smaller.le R.positive t
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section NativeBase

open Center.Native.Algebra

private theorem cfp_peripheral :
    nativeCFPEquiv ((cyclicGenerator nativeAffineData.order 0 *
      cyclicGenerator nativeAffineData.order 1)⁻¹) = a₀ := by
  rw [map_inv, map_mul, nativeCFPEquiv_gen_zero, nativeCFPEquiv_gen_one]
  rfl

private theorem basePerm_apply (g : CyclicFreeProduct nativeAffineData.order) (z : UpperHalfPlane) :
    nativeBasePerm g z = nativeCFPEquiv g • z := rfl

private theorem basePerm_proper :
    letI := MulAction.compHom UpperHalfPlane nativeBasePerm
    ProperlyDiscontinuousSMul (CyclicFreeProduct nativeAffineData.order) UpperHalfPlane := by
  letI := MulAction.compHom UpperHalfPlane nativeBasePerm
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK₁ hK₂
  refine (h.preimage nativeCFPEquiv.injective.injOn).subset ?_
  intro g hg
  exact hg

private theorem baseProj_open :
    IsOpenMap (fun z : UpperHalfPlane => ((baseMk z : BaseOrbifold) : CompactBase)) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap.comp isOpenMap_quotient_mk'_mul

private theorem baseProj_fibres (x y : UpperHalfPlane) :
    ((baseMk x : BaseOrbifold) : CompactBase) = ((baseMk y : BaseOrbifold) : CompactBase) ↔
      ∃ g, nativeBasePerm g x = y := by
  constructor
  · intro h
    have hb := Quotient.exact (OnePoint.coe_injective h)
    obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hb)
    refine ⟨nativeCFPEquiv.symm γ⁻¹, ?_⟩
    rw [basePerm_apply, MulEquiv.apply_symm_apply, ← hγ, inv_smul_smul]
  · rintro ⟨g, rfl⟩
    rw [basePerm_apply, baseMk_smul]

private theorem baseProj_range :
    Set.range (fun z : UpperHalfPlane => ((baseMk z : BaseOrbifold) : CompactBase)) =
      {x | x ≠ cuspPoint} := by
  ext b
  induction b using OnePoint.rec with
  | infty =>
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, hz⟩
      exact absurd hz (OnePoint.coe_ne_infty _)
    · intro h
      exact absurd rfl h
  | coe y =>
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro -
      exact OnePoint.coe_ne_infty _
    · intro _
      obtain ⟨z, rfl⟩ := baseMk_surjective y
      exact ⟨z, rfl⟩

/-- The cusp map of the strip `Im ζ > 1`. -/
private def stripCusp (ζ : LogStrip 1) : UpperHalfPlane :=
  cuspPt ζ.val (zero_lt_one.trans ζ.property)

private theorem stripCusp_open : IsOpenEmbedding stripCusp := by
  let j : LogStrip 1 → UpperHalfPlane := fun ζ => ⟨ζ.val, zero_lt_one.trans ζ.property⟩
  have hj : IsOpenEmbedding j := by
    rw [← IsOpenEmbedding.of_comp_iff _ UpperHalfPlane.isOpenEmbedding_coe]
    exact (logStripOpen 1).isOpen.isOpenEmbedding_subtypeVal
  exact nativeCuspHomeomorph.symm.isOpenEmbedding.comp hj

private theorem stripCusp_holomorphic :
    Hol (inferInstance : ChartedSpace ℂ (LogStrip 1)) Center.Native.Complex.baseAtlas.charts
      stripCusp := by
  intro ζ
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun w : LogStrip 1 => UpperHalfPlane.ofComplex w.val) ζ :=
    (UpperHalfPlane.contMDiffAt_ofComplex (zero_lt_one.trans ζ.property)).comp ζ
      contMDiff_subtype_val.contMDiffAt
  have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 nativeCuspHomeomorph.symm := nativeCuspHomeomorph_biholomorphic.2
  refine (h2.contMDiffAt.comp ζ h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  change cuspPt w.val _ = nativeCuspHomeomorph.symm (UpperHalfPlane.ofComplex w.val)
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (zero_lt_one.trans w.property)]
  rfl

private theorem stripCusp_peripheral (ζ : LogStrip 1) :
    nativeBasePerm ((cyclicGenerator nativeAffineData.order 0 *
      cyclicGenerator nativeAffineData.order 1)⁻¹) (stripCusp ζ) =
      stripCusp ⟨ζ.val+1, by
        change (1:ℝ) < (ζ.val+1).im
        simpa only [Complex.add_im, Complex.one_im, add_zero] using (show (1:ℝ) < ζ.val.im from ζ.property)⟩ := by
  rw [basePerm_apply, cfp_peripheral]
  symm
  rw [stripCusp, cuspPt_eq_iff, cuspParameter_shift, stripCusp, cuspParameter_cuspPt]

private theorem stripCusp_precise (g : CyclicFreeProduct nativeAffineData.order) (ζ η : LogStrip 1) :
    nativeBasePerm g (stripCusp ζ) = stripCusp η ↔
      ∃ n : ℤ, g = ((cyclicGenerator nativeAffineData.order 0 *
        cyclicGenerator nativeAffineData.order 1)⁻¹)^n ∧ η.val = ζ.val+n := by
  have hpow : ∀ n : ℤ, nativeCFPEquiv (((cyclicGenerator nativeAffineData.order 0 *
      cyclicGenerator nativeAffineData.order 1)⁻¹)^n) = a₀^n := fun n => by
    rw [map_zpow, cfp_peripheral]
  constructor
  · intro h
    rw [basePerm_apply] at h
    have h1 : stripCusp ζ ∈ horoball (1/2) :=
      mem_horoball_of_one_lt (by rw [stripCusp, cuspParameter_cuspPt]; exact ζ.property)
    have h2 : baseAction (nativeCFPEquiv g) (stripCusp ζ) ∈ horoball (1/2) := by
      rw [← Γ_smul_def, h]
      exact mem_horoball_of_one_lt (by rw [stripCusp, cuspParameter_cuspPt]; exact η.property)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (horoballPreciselyInvariant le_rfl _ _ h1 h2)
    refine ⟨n, nativeCFPEquiv.injective ((hpow n).trans hn).symm, ?_⟩
    have := congrArg cuspParameter h
    rw [← hn, cuspParameter_zpow, stripCusp, stripCusp, cuspParameter_cuspPt,
      cuspParameter_cuspPt] at this
    exact this.symm
  · rintro ⟨n, rfl, hn⟩
    rw [basePerm_apply, hpow]
    symm
    rw [stripCusp, cuspPt_eq_iff, cuspParameter_zpow, stripCusp, cuspParameter_cuspPt, hn]

end NativeBase

def analyticBase : AnalyticAssembly.Base (nativeDatum 0).affine.order UpperHalfPlane CompactBase where
  coverAtlas := Center.Native.Complex.baseAtlas
  compactAtlas := markedCompactBaseAtlas
  action := Center.Native.Algebra.nativeBasePerm
  holomorphic g := gamma_holomorphic (Center.Native.Algebra.nativeCFPEquiv g)
  proper := basePerm_proper
  projection z := (baseMk z : CompactBase)
  projection_holomorphic := hol_comp (f := baseMk) (g := OnePoint.some) _ _ _
    baseMk_holomorphic marked_compact_inclusion
  projection_open := baseProj_open
  orbit_fibres := baseProj_fibres
  cuspPoint := cuspPoint
  range_projection := baseProj_range
  height := 1
  cusp := stripCusp
  cusp_open := stripCusp_open
  cusp_holomorphic := stripCusp_holomorphic
  peripheral := (cyclicGenerator _ 0 * cyclicGenerator _ 1)⁻¹
  peripheral_eq := rfl
  peripheral_cusp := stripCusp_peripheral
  precise := stripCusp_precise
  disc := cuspDisc
  disc_open := cuspDisc_isOpenEmbedding
  disc_holomorphic := cuspDisc_holOn
  disc_zero := cuspDisc_zero
  cusp_projection ζ := (cuspDisc_exp ζ.val _).symm
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem analyticBase_values :
    analyticBase.coverAtlas = Center.Native.Complex.baseAtlas ∧
    analyticBase.compactAtlas = markedCompactBaseAtlas ∧
    analyticBase.projection = (fun z => (baseMk z : CompactBase)) ∧
    analyticBase.height = 1 ∧
    (∀ (i : Fin 2) (z : UpperHalfPlane),
      analyticBase.action (cyclicGenerator (nativeDatum 0).affine.order i) z =
        Center.Native.Algebra.nativeBasePerm (cyclicGenerator Center.Native.Algebra.nativeAffineData.order i) z) ∧
    ∀ ζ, cuspParameter (analyticBase.cusp ζ) = ζ.val :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun ζ => cuspParameter_cuspPt _ _⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def complexMarking : (Fin 4 → ℂ) ≃L[ℂ] AnalyticAssembly.ComplexFibre :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (![z 0,z 1],![z 2,z 3])
      invFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun z w => by ext i <;> fin_cases i <;> rfl
      map_smul' := fun a z => by ext i <;> fin_cases i <;> rfl
      left_inv := fun z => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by ext i <;> fin_cases i <;> rfl }
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem complexMarking_apply (z : Fin 4 → ℂ) :
    complexMarking z = (![z 0,z 1],![z 2,z 3]) := rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization

section MarkedPeriods

/-- The marking intertwines the two complex conjugations. -/
private theorem complexMarking_conj (w : Fin 4 → ℂ) :
    (normalizedRealForm 2).conjMap (complexMarking w) = complexMarking (realForm.conjMap w) := by
  ext i <;> fin_cases i <;>
    simp [RealForm.conjMap_apply, complexMarking_apply, normalizedRealForm, realForm, piReCLM,
      piImCLM, piOfRealCLM]

/-- A period family transported along a linear isomorphism intertwining the conjugations. -/
private def transportFamily {B : Type} [TopologicalSpace B] (a : Atlas ℂ B)
    (P : HolomorphicPeriodFamily (Fin 2 → ℂ) a realForm) :
    HolomorphicPeriodFamily (Fin 2 → ℂ) a (normalizedRealForm 2) where
  plane b := (P.plane b).map complexMarking.toLinearMap
  transverse b := by
    have hc : conjugate (normalizedRealForm 2) ((P.plane b).map complexMarking.toLinearMap) =
        (conjugate realForm (P.plane b)).map complexMarking.toLinearMap := by
      ext w
      have hsymm : complexMarking.symm ((normalizedRealForm 2).conjMap w) =
          realForm.conjMap (complexMarking.symm w) := by
        apply complexMarking.injective
        rw [ContinuousLinearEquiv.apply_symm_apply, ← complexMarking_conj,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [Submodule.map_equiv_eq_comap_symm, Submodule.map_equiv_eq_comap_symm]
      change complexMarking.symm ((normalizedRealForm 2).conjMap w) ∈ P.plane b ↔
        realForm.conjMap (complexMarking.symm w) ∈ P.plane b
      rw [hsymm]
    rw [hc]
    exact (P.transverse b).map (Submodule.orderIsoMapComap complexMarking.toLinearEquiv)
  rank b := by
    rw [← P.rank b]
    exact LinearEquiv.finrank_map_eq complexMarking.toLinearEquiv (P.plane b)
  localQuotient b := by
    obtain ⟨U, hb, L, hL, hLz⟩ := P.localQuotient b
    refine ⟨U, hb, fun z => (L z).comp (complexMarking.symm : AnalyticAssembly.ComplexFibre →L[ℂ] (Fin 4 → ℂ)),
      ?_, fun z hz => ⟨?_, ?_⟩⟩
    · let _ := a.charts
      exact (hL : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, (Fin 4 → ℂ) →L[ℂ] (Fin 2 → ℂ)) 1 L U).clm_comp
        contMDiffOn_const
    · intro y
      obtain ⟨x, hx⟩ := (hLz z hz).1 y
      exact ⟨complexMarking x, by simp [hx]⟩
    · rw [← (hLz z hz).2, Submodule.map_equiv_eq_comap_symm]
      ext w
      simp

private theorem transportFamily_plane {B : Type} [TopologicalSpace B] (a : Atlas ℂ B)
    (P : HolomorphicPeriodFamily (Fin 2 → ℂ) a realForm) (b : B) :
    (transportFamily a P).plane b = (P.plane b).map complexMarking.toLinearMap := rfl

end MarkedPeriods

attribute [local instance] C5CorrectedFilling.topology

section Input

variable (c : ℂ) (hc : AdmissibleConstant c)

private theorem nativeRealEquiv_lattice' (k : Λ) :
    Center.Native.Algebra.nativeRealEquiv (latticeInclusion k) = realVec k := by
  rw [latticeInclusion_apply, Center.Native.Algebra.nativeRealEquiv_tmul, one_smul]

private theorem realCoordinates_native' (v : RealSpace Λ) :
    realCoordinates (nativeDatum 0) v =
      (![Center.Native.Algebra.nativeRealEquiv v 0, Center.Native.Algebra.nativeRealEquiv v 1],
        ![Center.Native.Algebra.nativeRealEquiv v 2, Center.Native.Algebra.nativeRealEquiv v 3]) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    ext i <;> fin_cases i <;> rfl
  | tmul r k =>
    have h1 : (r ⊗ₜ[ℤ] k : RealSpace Λ) = r • latticeInclusion k := by
      rw [latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, realCoordinates_lattice, map_smul, nativeRealEquiv_lattice',
      (nativeDatum_spec 0).2.2.2.2 k]
    ext i <;> fin_cases i <;> simp [realVec]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    ext i <;> fin_cases i <;> simp

/-- The real splitting `ℝ⁴ ≅ ℝ² × ℝ²`. -/
private def realSplit (x : E 4) : AnalyticAssembly.RealFibre := (![x 0,x 1],![x 2,x 3])

private theorem realCoordinates_symm_split (x : E 4) :
    (realCoordinates (nativeDatum 0)).symm (realSplit x) =
      Center.Native.Algebra.nativeRealEquiv.symm x := by
  rw [LinearEquiv.symm_apply_eq, realCoordinates_native', LinearEquiv.apply_symm_apply]
  rfl

private theorem marking_embed (x : E 4) :
    complexMarking (realForm.embed x) = (normalizedRealForm 2).embed (realSplit x) := by
  ext i <;> fin_cases i <;> rfl

private theorem monodromy_native (g : CyclicFreeProduct (nativeDatum 0).affine.order)
    (x : E 4) :
    monodromy (Center.Native.Algebra.nativeCFPEquiv g) x =
      (realMat (Center.Native.Algebra.nativeMatrix g : M4)).mulVec x := by
  rw [monodromy_apply, LatticeData.linRepReal, paperData_linRep]

/-- The marked linear coordinates of the free product are the complexified monodromy. -/
private theorem linearCoordinates_marking
    (g : CyclicFreeProduct (nativeDatum 0).affine.order) (w : Fin 4 → ℂ) :
    AnalyticAssembly.linearCoordinates (nativeDatum 0) g (complexMarking w) =
      complexMarking (complexify realForm realForm
        (monodromy (Center.Native.Algebra.nativeCFPEquiv g)) w) := by
  have hreal : ∀ x : E 4, AnalyticAssembly.linearCoordinates (nativeDatum 0) g (complexMarking (realForm.embed x)) =
      complexMarking (realForm.embed (monodromy (Center.Native.Algebra.nativeCFPEquiv g) x)) := by
    intro x
    rw [marking_embed, marking_embed]
    have h := AnalyticAssembly.linearCoordinates_real (nativeDatum 0) g
      (Center.Native.Algebra.nativeRealEquiv.symm x)
    rw [realCoordinates_native', LinearEquiv.apply_symm_apply] at h
    change AnalyticAssembly.linearCoordinates (nativeDatum 0) g ((normalizedRealForm 2).embed (realSplit x)) = _ at h
    have h2 : Center.Native.Algebra.nativeRealEquiv (realAction (nativeDatum 0).affine g
        (Center.Native.Algebra.nativeRealEquiv.symm x)) =
        (realMat (Center.Native.Algebra.nativeMatrix g : M4)).mulVec x := by
      have := Center.Native.Algebra.nativeRealEquiv_realAction g
        (Center.Native.Algebra.nativeRealEquiv.symm x)
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
    rw [h, realCoordinates_native', h2, monodromy_native]
    rfl
  conv_lhs => rw [← realForm.decompose w]
  rw [map_add, map_smul, map_add, map_smul, hreal, hreal, complexify_apply, map_add, map_smul]

private theorem inputRadius_pos : 0 < (nativeCuspPeriodData c hc).radius / 2 :=
  half_pos (nativeCuspPeriodData c hc).positive

private theorem inputRadius_lt : (nativeCuspPeriodData c hc).radius / 2 < (nativeCuspPeriodData c hc).radius :=
  half_lt_self (nativeCuspPeriodData c hc).positive

/-- The correction of the native input: the native cusp correction on half the cusp disc. -/
private def inputCorrection : Correction 2 where
  radius := (nativeCuspPeriodData c hc).radius / 2
  positive := inputRadius_pos c hc
  less_one := (inputRadius_lt c hc).trans (nativeCuspPeriodData c hc).less_one
  value := (nativeCuspPeriodData c hc).correction
  holomorphic i j := ((nativeCuspPeriodData c hc).holomorphic i j).mono
    (Metric.ball_subset_ball (inputRadius_lt c hc).le)

/-- The cusp height of the native input. -/
private def inputHeight : ℝ :=
  max 1 (-Real.log ((nativeCuspPeriodData c hc).radius / 2) / (2*Real.pi))

private theorem one_le_inputHeight : (1:ℝ) ≤ inputHeight c hc := le_max_left _ _

private theorem inputHeight_disc (ζ : ℂ) (hζ : inputHeight c hc < ζ.im) :
    ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < (nativeCuspPeriodData c hc).radius / 2 := by
  rw [cuspExp_norm, ← Real.exp_log (inputRadius_pos c hc)]
  apply Real.exp_lt_exp.mpr
  have h := (le_max_right _ _).trans_lt hζ
  have hpi := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at h
  nlinarith

/-- The native period matrices in marked coordinates. -/
private def inputMatrix (ζ : ℂ) : AnalyticAssembly.ComplexFibre →L[ℂ] (Fin 2 → ℂ) :=
  (nativeLogPeriodMap c ζ).comp (complexMarking.symm : AnalyticAssembly.ComplexFibre →L[ℂ] (Fin 4 → ℂ))

private theorem inputMatrix_formula (ζ : ℂ) (w : AnalyticAssembly.ComplexFibre) :
    inputMatrix c ζ w =
      (-ζ • (B₀.map (Int.cast : ℤ → ℂ)) + (nativeCuspPeriodData c hc).correction
        (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec
          ((ContinuousLinearEquiv.refl ℂ AnalyticAssembly.ComplexFibre) w).1 +
        ((ContinuousLinearEquiv.refl ℂ AnalyticAssembly.ComplexFibre) w).2 := by
  obtain ⟨w₁, w₂⟩ := w
  funext j
  fin_cases j <;>
    simp [inputMatrix, nativeLogPeriodMap_apply, nativeLogPeriodMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, complexMarking, nativeCuspPeriodData] <;> ring

/-- The native period family in marked coordinates. -/
private def inputPeriods : HolomorphicPeriodFamily (Fin 2 → ℂ) Center.Native.Complex.baseAtlas
    (normalizedRealForm 2) :=
  transportFamily Center.Native.Complex.baseAtlas (constructedPeriodInput c hc).periods

/-- Over the cusp the native plane is the kernel of the native period matrix. -/
private theorem native_cusp_kernel (z : UpperHalfPlane)
    (hz : ‖cuspExponential z‖ < (nativeCuspData c).radius) :
    (constructedPeriodInput c hc).periods.plane z =
      (nativeLogPeriodMap c (cuspParameter z)).toLinearMap.ker := by
  have hm : (constructedQuotientFrame c hc).matrix z = nativeLogPeriodMap c (cuspParameter z) := by
    ext x i
    change (periodMatrix (scalarLift z) (firstAffineFunction z) (shiftedSecond c z)).mulVec x i = _
    rw [nativeLogPeriodMap_apply, nativeLogPeriod_original_columns c z hz]
  rw [← (constructedQuotientFrame c hc).kernel z trivial, hm]

private theorem inputPeriods_cusp (ζ : LogStrip (inputHeight c hc)) :
    (inputPeriods c hc).plane (analyticBase.cusp ⟨ζ.val, lt_of_le_of_lt (one_le_inputHeight c hc) ζ.property⟩) =
      (inputMatrix c ζ.val).toLinearMap.ker := by
  have hp : cuspParameter (analyticBase.cusp ⟨ζ.val, lt_of_le_of_lt (one_le_inputHeight c hc) ζ.property⟩) =
      ζ.val := cuspParameter_cuspPt _ _
  have hn : ‖cuspExponential (analyticBase.cusp
      ⟨ζ.val, lt_of_le_of_lt (one_le_inputHeight c hc) ζ.property⟩)‖ < (nativeCuspData c).radius := by
    rw [cuspExponential, hp]
    exact (inputHeight_disc c hc ζ.val ζ.property).trans (inputRadius_lt c hc)
  rw [inputPeriods, transportFamily_plane, native_cusp_kernel c hc _ hn, hp,
    Submodule.map_equiv_eq_comap_symm]
  ext w
  simp [inputMatrix]

private theorem inputPeriods_equivariant
    (g : CyclicFreeProduct (nativeDatum 0).affine.order) (z : UpperHalfPlane)
    (w : AnalyticAssembly.ComplexFibre) :
    w ∈ (inputPeriods c hc).plane z ↔
      AnalyticAssembly.linearCoordinates (nativeDatum 0) g w ∈ (inputPeriods c hc).plane (analyticBase.action g z) := by
  obtain ⟨u, rfl⟩ := complexMarking.surjective w
  have hinj : Function.Injective
      (complexify realForm realForm (monodromy (Center.Native.Algebra.nativeCFPEquiv g))) := by
    intro a b hab
    have h1 : AnalyticAssembly.linearCoordinates (nativeDatum 0) g (complexMarking a) =
        AnalyticAssembly.linearCoordinates (nativeDatum 0) g (complexMarking b) := by
      rw [linearCoordinates_marking, linearCoordinates_marking, hab]
    exact complexMarking.injective ((AnalyticAssembly.linearCoordinates (nativeDatum 0) g).injective h1)
  have hact : analyticBase.action g z = Center.Native.Algebra.nativeCFPEquiv g • z := rfl
  rw [inputPeriods, transportFamily_plane, transportFamily_plane, hact, linearCoordinates_marking,
    constructedPeriodInput_equivariant, Submodule.mem_map_equiv, Submodule.mem_map_equiv]
  change complexMarking.symm (complexMarking u) ∈ _ ↔
    complexMarking.symm (complexMarking _) ∈ _
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · intro hu
    exact ⟨u, hu, rfl⟩
  · rintro ⟨v, hv, hvu⟩
    rwa [← hinj hvu]

end Input

def analyticInput (c : ℂ) (hc : AdmissibleConstant c) : AnalyticAssembly.Input (nativeDatum 0) analyticBase where
  zero_attachment := zero_smul ℤ eγ
  correction := inputCorrection c hc
  cuspHeight := inputHeight c hc
  cusp_smaller := one_le_inputHeight c hc
  extension :=
    { disc := fun ζ => inputHeight_disc c hc ζ.val ζ.property
      periods := inputPeriods c hc
      matrix := inputMatrix c
      formula := inputMatrix_formula c hc
      cusp_kernel := inputPeriods_cusp c hc }
  equivariant := inputPeriods_equivariant c hc
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem analyticInput_values (c : ℂ) (hc : AdmissibleConstant c) :
    (analyticInput c hc).correction.radius < (nativeCuspPeriodData c hc).radius ∧
    (analyticInput c hc).correction.value = (nativeCuspPeriodData c hc).correction ∧
    ∀ z, (analyticInput c hc).extension.periods.plane z =
      Submodule.map complexMarking.toLinearMap ((constructedPeriodInput c hc).periods.plane z) :=
  ⟨inputRadius_lt c hc, rfl, fun _ => rfl⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section GeneralCap

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The native correction underlying the input correction. -/
private abbrev baseCorrection (c : ℂ) (hc : AdmissibleConstant c) : Correction 2 :=
  nativeCorrection c hc ((nativeCuspPeriodData c hc).radius / 2) (inputRadius_pos c hc)
    (inputRadius_lt c hc).le

private theorem input_units_eq (v : ℝ) (hv : v ≤ (inputCorrection c hc).radius) :
    correctionUnits (scaledCorrection (inputCorrection c hc) 1) v hv =
      correctionUnits (scaledCorrection (BlockSignReindex.negCorrection (baseCorrection c hc)) 1) v hv := by
  have hval : (correctionUnits (scaledCorrection (inputCorrection c hc) 1) v hv).value =
      (correctionUnits (scaledCorrection (BlockSignReindex.negCorrection (baseCorrection c hc)) 1) v hv).value := by
    funext ell q j
    simp only [correctionUnits, scaledCorrection, inputCorrection, BlockSignReindex.negCorrection,
      nativeCorrection, nativeToricCorrection, neg_neg]
    rfl
  cases h1 : correctionUnits (scaledCorrection (inputCorrection c hc) 1) v hv
  cases h2 : correctionUnits (scaledCorrection (BlockSignReindex.negCorrection (baseCorrection c hc)) 1) v hv
  rw [h1, h2] at hval
  simp only at hval
  subst hval
  rfl

/-- The corrected action of the input on the tube is the native action of the inverse label. -/
private theorem general_action (v : ℝ) (hv : v ≤ (inputCorrection c hc).radius)
    (m : Fin 2 → ℤ) (x : ToricTube nativeSmoothFan nativeFanHeightOne v) :
    correctedToricAction (BlockSignReindex.negBlock nativePeriodicFan).fan
      (BlockSignReindex.negBlock nativePeriodicFan).heightOne
      (BlockSignReindex.negBlock nativePeriodicFan).block
      (BlockSignReindex.negBlock nativePeriodicFan).shears v
      (correctionUnits (scaledCorrection (inputCorrection c hc) 1) v hv) m x =
    correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears v
      (nativeRestrictedUnits c hc v (hv.trans (inputRadius_lt c hc).le)) (-m) x := by
  rw [input_units_eq]
  exact native_label_inversion c hc _ (inputRadius_pos c hc) (inputRadius_lt c hc).le v hv m x

/-- The corrected action of the input. -/
private abbrev genAct (v : ℝ) (hv : v ≤ (inputCorrection c hc).radius) :
    MulAction (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne v) :=
  correctedAction (BlockSignReindex.negBlock nativePeriodicFan)
    (scaledCorrection (inputCorrection c hc) 1) v hv

private theorem general_smul (v : ℝ) (hv : v ≤ (inputCorrection c hc).radius)
    (m : Multiplicative (Fin 2 → ℤ)) (x : ToricTube nativeSmoothFan nativeFanHeightOne v) :
    @SMul.smul _ _ (genAct v hv).toSMul m x =
      @SMul.smul _ _ (nativeFilledToricAction c hc v (hv.trans (inputRadius_lt c hc).le)).toSMul m⁻¹ x :=
  general_action v hv m.toAdd x

/-- Each corrected action of a filling family is properly discontinuous. -/
private theorem filling_slice_proper' {g : ℕ} {ι : Type*} (P : PeriodicFan g ι) (C : Correction g)
    (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ) (A : FillingData P C ρ hρ ε) (a : ℝ)
    (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne ρ) := by
  let _ := correctedAction P (scaledCorrection C a) ρ hρ
  let _ := jointAction P C ρ hρ ε
  have hJ := A.proper_action
  let e : ToricTube P.fan P.heightOne ρ → ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) :=
    fun x => (x, ⟨a, ha⟩)
  have he : Continuous e := continuous_id.prodMk continuous_const
  have hsmul : ∀ (γ : Multiplicative (Fin g → ℤ)) x, γ • e x = e (γ • x) := fun _ _ => rfl
  refine ⟨fun {K L} hK hL => ?_⟩
  refine (hJ.finite_disjoint_inter_image (hK.image he) (hL.image he)).subset ?_
  intro γ hγ
  have hγ' : ((fun x => γ • x) '' K ∩ L).Nonempty := hγ
  obtain ⟨y, ⟨k, hk, hky⟩, hy⟩ := hγ'
  have hne : ((fun x => γ • x) '' (e '' K) ∩ e '' L).Nonempty :=
    ⟨e (γ • k), ⟨e k, ⟨k, hk, rfl⟩, hsmul γ k⟩, ⟨y, hy, by rw [← hky]⟩⟩
  exact hne

private theorem general_free (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    letI := nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)
    IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne R.value) := by
  have hF : @IsCancelSMul _ _ (genAct R.value R.smaller).toSMul := R.filling.free 1 (by norm_num)
  have hs := general_smul (c := c) (hc := hc) R.value R.smaller
  letI := nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)
  have hl : ∀ (a : Multiplicative (Fin 2 → ℤ)) (b b' : ToricTube nativeSmoothFan nativeFanHeightOne R.value),
      a • b = a • b' → b = b' := by
    intro a b b' h
    have h' : @SMul.smul _ _ (genAct R.value R.smaller).toSMul a⁻¹ b =
        @SMul.smul _ _ (genAct R.value R.smaller).toSMul a⁻¹ b' := by
      rw [hs, hs, inv_inv]
      exact h
    exact @IsLeftCancelSMul.left_cancel' _ _ _ hF.toIsLeftCancelSMul _ _ _ h'
  have hr : ∀ (a b : Multiplicative (Fin 2 → ℤ)) (x : ToricTube nativeSmoothFan nativeFanHeightOne R.value),
      a • x = b • x → a = b := by
    intro a b x h
    have h' : @SMul.smul _ _ (genAct R.value R.smaller).toSMul a⁻¹ x =
        @SMul.smul _ _ (genAct R.value R.smaller).toSMul b⁻¹ x := by
      rw [hs, hs, inv_inv, inv_inv]
      exact h
    exact inv_injective (@IsCancelSMul.right_cancel' _ _ _ hF _ _ _ h')
  exact { left_cancel' := hl, right_cancel' := hr }

private theorem general_proper (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    letI := nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)
    ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ))
      (ToricTube nativeSmoothFan nativeFanHeightOne R.value) := by
  have hP : @ProperlyDiscontinuousSMul _ _ _ (genAct R.value R.smaller).toSMul :=
    filling_slice_proper' _ _ _ R.smaller 1 R.filling 1 (by norm_num)
  have hs := general_smul (c := c) (hc := hc) R.value R.smaller
  letI := nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)
  refine ⟨fun {K L} hK hL => ?_⟩
  have h := @ProperlyDiscontinuousSMul.finite_disjoint_inter_image _ _ _
    (genAct R.value R.smaller).toSMul hP K L hK hL
  refine (h.preimage (inv_injective.injOn)).subset ?_
  intro γ hγ
  change ((fun x => @SMul.smul _ _ (genAct R.value R.smaller).toSMul γ⁻¹ x) '' K ∩ L).Nonempty
  have he : (fun x => @SMul.smul _ _ (genAct R.value R.smaller).toSMul γ⁻¹ x) = fun x => γ • x := by
    funext x
    rw [hs, inv_inv]
    rfl
  rw [he]
  exact hγ

private theorem general_physical (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    -2*Real.pi / Real.log R.value < 1 := by
  have h1 : (1:ℝ) < -Real.log R.value/(2*Real.pi) :=
    lt_of_le_of_lt (one_le_inputHeight c hc) R.cusp_small
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)] at h1
  have hlog : Real.log R.value < 0 := by linarith
  rw [div_lt_one_of_neg hlog]
  linarith

end GeneralCap

def radiusOfGeneral {c : ℂ} {hc : AdmissibleConstant c} (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    CanonicalRadius c hc where
  radius := R.value
  positive := R.positive
  smaller := R.smaller.trans_lt (analyticInput_values c hc).1
  less_one := R.smaller.trans_lt (inputCorrection c hc).less_one
  physical_small := general_physical R
  free := general_free R
  proper := general_proper R
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def generalOpenEvaluation {c : ℂ} {hc : AdmissibleConstant c} :
    AnalyticAssembly.Open (analyticInput c hc) ≃ₜ OpenCenter :=
  nativeOpenEvaluation 0
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem generalOpenEvaluation_mk {c : ℂ} {hc : AdmissibleConstant c} (z : UpperHalfPlane)
    (v : AnalyticAssembly.RealFibre) :
    generalOpenEvaluation (AnalyticAssembly.openMk (analyticInput c hc) z v) =
      openCenterMk (z,Center.Native.Algebra.nativeRealEquiv ((realCoordinates (nativeDatum 0)).symm v)) :=
  nativeOpenEvaluation_mk 0 z _
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization

section OpenEvaluation

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The real coordinate change `ℝ² × ℝ² → ℝ⁴` of the open piece. -/
private def unsplitCLM : AnalyticAssembly.RealFibre →L[ℝ] E 4 :=
  LinearMap.toContinuousLinearMap ((Center.Native.Algebra.nativeRealEquiv.toLinearMap).comp
    (realCoordinates (nativeDatum 0)).symm.toLinearMap)

private def splitCLM : E 4 →L[ℝ] AnalyticAssembly.RealFibre :=
  LinearMap.toContinuousLinearMap
    { toFun := realSplit
      map_add' := fun x y => by ext i <;> fin_cases i <;> rfl
      map_smul' := fun a x => by ext i <;> fin_cases i <;> rfl }

private theorem unsplit_split (y : E 4) : unsplitCLM (realSplit y) = y := by
  change Center.Native.Algebra.nativeRealEquiv ((realCoordinates (nativeDatum 0)).symm (realSplit y)) = y
  rw [realCoordinates_symm_split, LinearEquiv.apply_symm_apply]

private theorem split_unsplit (v : AnalyticAssembly.RealFibre) : realSplit (unsplitCLM v) = v := by
  change realSplit (Center.Native.Algebra.nativeRealEquiv ((realCoordinates (nativeDatum 0)).symm v)) = v
  have h := realCoordinates_native' ((realCoordinates (nativeDatum 0)).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private theorem re_marking (u : Fin 4 → ℂ) :
    (normalizedRealForm 2).re (complexMarking u) = realSplit (realForm.re u) := by
  ext i <;> fin_cases i <;> rfl

private theorem im_marking (u : Fin 4 → ℂ) :
    (normalizedRealForm 2).im (complexMarking u) = realSplit (realForm.im u) := by
  ext i <;> fin_cases i <;> rfl

private theorem complexify_unsplit (w : AnalyticAssembly.ComplexFibre) :
    complexify (normalizedRealForm 2) realForm unsplitCLM w = complexMarking.symm w := by
  obtain ⟨u, rfl⟩ := complexMarking.surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply, complexify_apply, re_marking, im_marking,
    unsplit_split, unsplit_split]
  exact realForm.decompose u

private theorem complexify_split (u : Fin 4 → ℂ) :
    complexify realForm (normalizedRealForm 2) splitCLM u = complexMarking u := by
  rw [complexify_apply]
  change (normalizedRealForm 2).embed (realSplit (realForm.re u)) +
    Complex.I • (normalizedRealForm 2).embed (realSplit (realForm.im u)) = _
  rw [← marking_embed, ← marking_embed, ← map_smul, ← map_add, realForm.decompose]

private theorem unsplit_covariant :
    Covariant (inputPeriods c hc) (constructedPeriodInput c hc).periods id unsplitCLM := by
  intro z
  rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
  change complexify (normalizedRealForm 2) realForm unsplitCLM (complexMarking u) ∈ _
  rw [complexify_unsplit, ContinuousLinearEquiv.symm_apply_apply]
  exact hu

private theorem split_covariant :
    Covariant (constructedPeriodInput c hc).periods (inputPeriods c hc) id splitCLM := by
  intro z
  rintro _ ⟨u, hu, rfl⟩
  change complexify realForm (normalizedRealForm 2) splitCLM u ∈ _
  rw [complexify_split]
  exact ⟨u, hu, rfl⟩

/-- The coordinate change of the covers of the open pieces. -/
private def coverMap (p : UpperHalfPlane × AnalyticAssembly.RealFibre) : Total 4 := (p.1, unsplitCLM p.2)

private def coverInv (p : Total 4) : UpperHalfPlane × AnalyticAssembly.RealFibre := (p.1, realSplit p.2)

private theorem coverMap_hol :
    Hol (vectorAtlas (inputPeriods c hc)).charts
      (vectorAtlas (constructedPeriodInput c hc).periods).charts coverMap := by
  let _ := (vectorAtlas (inputPeriods c hc)).charts
  let _ := (vectorAtlas (constructedPeriodInput c hc).periods).charts
  intro p
  have h := affine_contMDiffAt (inputPeriods c hc) (constructedPeriodInput c hc).periods id
    (by exact contMDiff_id) unsplitCLM unsplit_covariant (fun _ => 0) Set.univ isOpen_univ
    (fun Q' => by
      let _ := Center.Native.Complex.baseAtlas.charts
      refine (contMDiffOn_const (c := (0 : Fin 2 → ℂ))).congr fun b _ => ?_
      simp) p trivial
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp [coverMap]

private theorem coverInv_hol :
    Hol (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (vectorAtlas (inputPeriods c hc)).charts coverInv := by
  let _ := (vectorAtlas (inputPeriods c hc)).charts
  let _ := (vectorAtlas (constructedPeriodInput c hc).periods).charts
  intro p
  have h := affine_contMDiffAt (constructedPeriodInput c hc).periods (inputPeriods c hc) id
    (by exact contMDiff_id) splitCLM split_covariant (fun _ => 0) Set.univ isOpen_univ
    (fun Q' => by
      let _ := Center.Native.Complex.baseAtlas.charts
      refine (contMDiffOn_const (c := (0 : Fin 2 → ℂ))).congr fun b _ => ?_
      simp) p trivial
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  simp [coverInv]
  rfl

/-- The coordinate change of the covers is biholomorphic. -/
private def coverHomeo : (UpperHalfPlane × AnalyticAssembly.RealFibre) ≃ₜ Total 4 where
  toFun := coverMap
  invFun := coverInv
  left_inv p := by
    change (p.1, realSplit (unsplitCLM p.2)) = p
    rw [split_unsplit]
  right_inv p := by
    change (p.1, unsplitCLM (realSplit p.2)) = p
    rw [unsplit_split]
  continuous_toFun := continuous_fst.prodMk (unsplitCLM.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (splitCLM.continuous.comp continuous_snd)

/-- The orbit map of the open center is a holomorphic local diffeomorphism. -/
private theorem openCenterMk_local :
    letI := (periodTotalAtlas (constructedPeriodInput c hc)).charts
    letI := (constructedOpenAtlas c hc).charts
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 openCenterMk := by
  letI := (periodTotalAtlas (constructedPeriodInput c hc)).charts
  haveI := (periodTotalAtlas (constructedPeriodInput c hc)).manifold
  exact (ComplexManifold.quotient_isManifold (E := E₃) isQuotientCoveringMap_openCenterMk (fun g => by
    have h := deck_holomorphic (constructedPeriodInput c hc) g
    have h₁ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).1
    have h₂ := (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv).2
    exact (holComp _ _ _ h₁ (holComp _ _ _ h h₂) : Hol (periodTotalAtlas (constructedPeriodInput c hc)).charts
      (periodTotalAtlas (constructedPeriodInput c hc)).charts (id ∘ ((fun p : Total 4 => g • p) ∘ id))))).2

private theorem openMk_surj :
    Function.Surjective (fun p : UpperHalfPlane × AnalyticAssembly.RealFibre =>
      AnalyticAssembly.openMk (analyticInput c hc) p.1 p.2) := by
  letI := MulAction.compHom UpperHalfPlane analyticBase.action
  letI := MulAction.compHom (LatticeTorus Λ) (affineTorusAction (nativeDatum 0).affine)
  intro y
  obtain ⟨⟨z, t⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ y
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  refine ⟨(z, realCoordinates (nativeDatum 0) x), ?_⟩
  change DiagonalQuotient.quotient _ _ _ (z, torusMk ((realCoordinates (nativeDatum 0)).symm
    (realCoordinates (nativeDatum 0) x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The evaluation of the open piece is biholomorphic. -/
private theorem openEvaluation_bihol :
    Bihol (AnalyticAssembly.openAtlas (analyticInput c hc)).charts (constructedOpenAtlas c hc).charts
      generalOpenEvaluation := by
  letI := (AnalyticAssembly.openAtlas (analyticInput c hc)).charts
  letI := (constructedOpenAtlas c hc).charts
  letI := (vectorAtlas (inputPeriods c hc)).charts
  haveI := (vectorAtlas (inputPeriods c hc)).manifold
  letI := (vectorAtlas (constructedPeriodInput c hc).periods).charts
  haveI := (vectorAtlas (constructedPeriodInput c hc).periods).manifold
  letI := (periodTotalAtlas (constructedPeriodInput c hc)).charts
  have hp : IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,Fin 3 → ℂ) 1
      (fun p : UpperHalfPlane × AnalyticAssembly.RealFibre =>
        AnalyticAssembly.openMk (analyticInput c hc) p.1 p.2) :=
    (AnalyticAssembly.openAtlas_local (analyticInput c hc)).1
  have hcov : IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 1 coverHomeo :=
    isLocalDiffeomorph_of_bihol _ _ coverHomeo ⟨coverMap_hol, coverInv_hol⟩
  have hid : IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,E₃) 1
      (@id (Total 4)) := by
    have := isLocalDiffeomorph_of_bihol (vectorAtlas (constructedPeriodInput c hc).periods).charts
      (periodTotalAtlas (constructedPeriodInput c hc)).charts (Homeomorph.refl _)
      (hol_modelChange (vectorAtlas (constructedPeriodInput c hc).periods) tripleModelEquiv)
    exact this
  have hq0 := openCenterMk_local (c := c) (hc := hc)
  have hq : IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,E₃) 1
      (fun p : UpperHalfPlane × AnalyticAssembly.RealFibre => openCenterMk (coverMap p)) := by
    intro p
    have h1 := (hcov p).comp (K := 𝓘(ℂ,E₃)) (P := Total 4)
      (@hid (coverHomeo p))
    exact h1.comp (K := 𝓘(ℂ,E₃)) (P := OpenCenter) (hq0 _)
  have hsq : ∀ p : UpperHalfPlane × AnalyticAssembly.RealFibre,
      generalOpenEvaluation (AnalyticAssembly.openMk (analyticInput c hc) p.1 p.2) =
        openCenterMk (coverMap p) := fun p => generalOpenEvaluation_mk p.1 p.2
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨p, rfl⟩ := openMk_surj y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (φ := fun p : UpperHalfPlane × AnalyticAssembly.RealFibre =>
        AnalyticAssembly.openMk (analyticInput c hc) p.1 p.2) (x := p) (hp p)
      ((hq p).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => hsq p'))
  · obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := coverHomeo.surjective p
    have hy : ∀ p' : UpperHalfPlane × AnalyticAssembly.RealFibre,
        generalOpenEvaluation.symm (openCenterMk (coverMap p')) =
          AnalyticAssembly.openMk (analyticInput c hc) p'.1 p'.2 := fun p' => by
      rw [Homeomorph.symm_apply_eq, hsq]
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (φ := fun p : UpperHalfPlane × AnalyticAssembly.RealFibre => openCenterMk (coverMap p))
      (x := p) (hq p)
      ((hp p).contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p' => hy p'))

end OpenEvaluation

section GeneralPieces

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem native_peripheral_linear' (y : RealSpace Λ) :
    Center.Native.Algebra.nativeRealEquiv (realEquiv ((Center.Native.Algebra.nativeAffineData.linear 0 *
      Center.Native.Algebra.nativeAffineData.linear 1)⁻¹).toAddEquiv y) =
      M₀ℝ.mulVec (Center.Native.Algebra.nativeRealEquiv y) := by
  have hra : realAction Center.Native.Algebra.nativeAffineData
      ((cyclicGenerator Center.Native.Algebra.nativeAffineData.order 0 *
        cyclicGenerator Center.Native.Algebra.nativeAffineData.order 1)⁻¹) =
      realEquiv ((Center.Native.Algebra.nativeAffineData.linear 0 *
        Center.Native.Algebra.nativeAffineData.linear 1)⁻¹).toAddEquiv := by
    rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]
  rw [← hra, Center.Native.Algebra.nativeRealEquiv_realAction]
  have hg : Center.Native.Algebra.nativeCFPEquiv
      ((cyclicGenerator Center.Native.Algebra.nativeAffineData.order 0 *
        cyclicGenerator Center.Native.Algebra.nativeAffineData.order 1)⁻¹) = a₀ := by
    rw [map_inv, map_mul, Center.Native.Algebra.nativeCFPEquiv_gen_zero,
      Center.Native.Algebra.nativeCFPEquiv_gen_one]
    rfl
  rw [Center.Native.Algebra.nativeMatrix, hg, homologyRep_a₀]
  rfl

private theorem native_generator_linear' (y : RealSpace Λ) :
    Center.Native.Algebra.nativeRealEquiv
      (realEquiv (Center.Native.Algebra.nativeAffineData.linear 0).toAddEquiv y) =
      (realMat A₁).mulVec (Center.Native.Algebra.nativeRealEquiv y) := by
  rw [← realAction_generator, Center.Native.Algebra.nativeRealEquiv_realAction,
    Center.Native.Algebra.nativeMatrix, Center.Native.Algebra.nativeCFPEquiv_gen_zero,
    homologyRep_a₁, A₁gl_val]

private theorem native_peripheralShift' :
    Center.Native.Algebra.nativeRealEquiv (peripheralShift Center.Native.Algebra.nativeAffineData) =
      paperData.cuspShift := by
  obtain ⟨-, -, -, -, -, h₁, h₂⟩ := Center.Native.Algebra.native_deck_comparisons
  rw [peripheralShift, map_neg, native_peripheral_linear', map_add, native_generator_linear', h₁, h₂,
    LatticeData.cuspShift, LatticeData.productShift, paperData_linRepReal_a₀, paperData_A₁,
    add_comm]

/-- The untwisting polynomial of the native datum is the native cusp polynomial. -/
private theorem polynomial_marking (ζ : ℂ) :
    AnalyticAssembly.polynomial (nativeDatum 0) ζ = complexMarking (nativeCuspPolynomial ζ) := by
  have h1 : (normalizedRealForm 2).embed (realCoordinates (nativeDatum 0)
      (peripheralShift (nativeDatum 0).affine)) = complexMarking (realForm.embed paperData.cuspShift) := by
    rw [realCoordinates_native', marking_embed]
    change (normalizedRealForm 2).embed (realSplit (Center.Native.Algebra.nativeRealEquiv
      (peripheralShift Center.Native.Algebra.nativeAffineData))) = _
    rw [native_peripheralShift']
  have h2 : (normalizedRealForm 2).embed (realCoordinates (nativeDatum 0)
      (realEquiv (((nativeDatum 0).affine.linear 0 * (nativeDatum 0).affine.linear 1)⁻¹).toAddEquiv
        (peripheralShift (nativeDatum 0).affine) - peripheralShift (nativeDatum 0).affine)) =
      complexMarking (realForm.embed (M₀ℝ.mulVec paperData.cuspShift - paperData.cuspShift)) := by
    rw [realCoordinates_native', marking_embed]
    change (normalizedRealForm 2).embed (realSplit (Center.Native.Algebra.nativeRealEquiv
      (realEquiv ((Center.Native.Algebra.nativeAffineData.linear 0 *
        Center.Native.Algebra.nativeAffineData.linear 1)⁻¹).toAddEquiv
          (peripheralShift Center.Native.Algebra.nativeAffineData) -
        peripheralShift Center.Native.Algebra.nativeAffineData))) = _
    rw [map_sub, native_peripheral_linear', native_peripheralShift']
  simp only [AnalyticAssembly.polynomial]
  rw [h1, h2, ← complexMarking.map_smul, ← complexMarking.map_smul, ← complexMarking.map_add]
  congr 1
  rw [nativeCuspShift_coordinates, M₀ℝ_mulVec]
  funext i
  fin_cases i <;> simp [nativeCuspPolynomial, realForm, piOfRealCLM] <;> ring

/-- The marked period matrix on the untwisted fibre is the native one. -/
private theorem inputMatrix_untwisted (ζ : ℂ) (v : AnalyticAssembly.RealFibre) :
    inputMatrix c ζ ((normalizedRealForm 2).embed v - AnalyticAssembly.polynomial (nativeDatum 0) ζ) =
      nativeLogPeriodMap c ζ (realForm.embed (unsplitCLM v) - nativeCuspPolynomial ζ) := by
  have hv : (normalizedRealForm 2).embed v = complexMarking (realForm.embed (unsplitCLM v)) := by
    conv_lhs => rw [← split_unsplit v]
    rw [marking_embed]
  rw [hv, polynomial_marking, ← map_sub]
  change nativeLogPeriodMap c ζ (complexMarking.symm (complexMarking _)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

private theorem dense_val_eq' {ρ ρ' : ℝ} (t : ToricOpen 2 ρ) (t' : ToricOpen 2 ρ')
    (h : t.val = t'.val) :
    (denseTorusPoint (BlockSignReindex.negBlock nativePeriodicFan) ρ t).val =
      (denseTorusPoint nativePeriodicFan ρ' t').val := by
  obtain ⟨v, hv⟩ := t
  obtain ⟨v', hv'⟩ := t'
  simp only at h
  subst h
  rfl

/-- The collar radius of a general radius. -/
private theorem general_delta (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    1 / (-2*Real.pi / Real.log (radiusOfGeneral R).radius) =
      cuspHeight (AnalyticAssembly.periods R) := by
  change 1 / (-2*Real.pi / Real.log R.value) = -Real.log R.value/(2*Real.pi)
  have hpi := Real.pi_pos
  rw [one_div_div]
  field_simp

/-- A point of the open piece lies in the end exactly when its evaluation lies in the native
end. -/
private theorem endOpen_iff (R : AnalyticAssembly.Radius (analyticInput c hc))
    (x : AnalyticAssembly.Open (analyticInput c hc)) :
    x ∈ AnalyticAssembly.endOpen R ↔
      generalOpenEvaluation x ∈ nativeEndOpen (-2*Real.pi / Real.log (radiusOfGeneral R).radius) := by
  set r := radiusOfGeneral R
  constructor
  · intro hx
    obtain ⟨⟨ζ, v⟩, hζ⟩ := AnalyticAssembly.endMk_surjective R ⟨x, hx⟩
    have hxv := congrArg Subtype.val hζ
    simp only at hxv
    rw [← hxv, AnalyticAssembly.endMk_val, generalOpenEvaluation_mk]
    refine nativeEndOpen_mk_mem _ (collar_radius r).1 (collar_radius r).2.1 _ _ ?_
    rw [general_delta]
    change cuspHeight (AnalyticAssembly.periods R) < (cuspParameter (cuspPt ζ.val _)).im
    rw [cuspParameter_cuspPt]
    exact ζ.property
  · intro hx
    obtain ⟨z, y, hz, hzy⟩ := nativeEndOpen_exists_rep _ (collar_radius r).1 ⟨_, hx⟩
    have hxe : x = AnalyticAssembly.openMk (analyticInput c hc) z (realSplit y) := by
      apply generalOpenEvaluation.injective
      rw [generalOpenEvaluation_mk]
      change _ = openCenterMk (z, unsplitCLM (realSplit y))
      rw [unsplit_split]
      exact hzy.symm
    rw [hxe, ← SetLike.mem_coe, AnalyticAssembly.endOpen_eq]
    refine ⟨cuspExponential z, ⟨norm_pos_iff.mpr (Complex.exp_ne_zero _),
      (cuspExponential_norm_lt _ z hz).trans_eq (collar_radius r).2.2⟩, ?_⟩
    change cuspDisc (Complex.exp (2*Real.pi*Complex.I*cuspParameter z)) = _
    rw [cuspDisc_exp _ (cuspParameter_positive z)]
    have hz' : cuspPt (cuspParameter z) (cuspParameter_positive z) = z := (cuspPt_eq_iff _ _ z).2 rfl
    rw [hz']
    rfl

/-- The identification of the two ends. -/
private def endEval (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    AnalyticAssembly.endOpen R ≃ nativeEndOpen (-2*Real.pi / Real.log (radiusOfGeneral R).radius) where
  toFun a := ⟨generalOpenEvaluation a.val, (endOpen_iff R a.val).1 a.property⟩
  invFun b := ⟨generalOpenEvaluation.symm b.val, (endOpen_iff R _).2 (by
    rw [Homeomorph.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext (generalOpenEvaluation.symm_apply_apply a.val)
  right_inv b := Subtype.ext (generalOpenEvaluation.apply_symm_apply b.val)

/-- The general cap is the native cap of the same radius, by the identity of representatives. -/
private def capEval (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    AnalyticAssembly.Cap R ≃ₜ IntrinsicCap (radiusOfGeneral R) where
  toFun := @Quotient.map' _ _ (@MulAction.orbitRel _ _ _ (genAct R.value R.smaller))
    (@MulAction.orbitRel _ _ _ (nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)))
    id (fun a b hab => by
      obtain ⟨m, hm⟩ := hab
      refine ⟨m⁻¹, ?_⟩
      have := general_smul (c := c) (hc := hc) R.value R.smaller m b
      exact this.symm.trans hm)
  invFun := @Quotient.map' _ _
    (@MulAction.orbitRel _ _ _ (nativeFilledToricAction c hc R.value (R.smaller.trans (inputRadius_lt c hc).le)))
    (@MulAction.orbitRel _ _ _ (genAct R.value R.smaller))
    id (fun a b hab => by
      obtain ⟨m, hm⟩ := hab
      refine ⟨m⁻¹, ?_⟩
      have := general_smul (c := c) (hc := hc) R.value R.smaller m⁻¹ b
      rw [inv_inv] at this
      exact this.trans hm)
  left_inv x := Quotient.inductionOn' x fun _ => rfl
  right_inv x := Quotient.inductionOn' x fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

private theorem capEval_mk (R : AnalyticAssembly.Radius (analyticInput c hc))
    (t : ToricTube nativeSmoothFan nativeFanHeightOne R.value) :
    capEval R (filledMk (nativeDatum 0).fan (scaledCorrection (analyticInput c hc).correction 1)
      R.value R.smaller t) = capMk (radiusOfGeneral R) t := rfl

/-- The two attachments correspond. -/
private theorem attach_commute (R : AnalyticAssembly.Radius (analyticInput c hc))
    (a : AnalyticAssembly.endOpen R) :
    capEval R (AnalyticAssembly.attachment R a).val =
      (intrinsicAttachment (radiusOfGeneral R) (endEval R a)).val := by
  set r := radiusOfGeneral R
  obtain ⟨⟨ζ, v⟩, rfl⟩ := AnalyticAssembly.endMk_surjective R a
  simp only
  rw [AnalyticAssembly.attachment_exponential]
  have hζ0 : 0 < ζ.val.im := lt_of_le_of_lt (zero_le_one.trans (one_le_inputHeight c hc))
    (lt_trans R.cusp_small ζ.property)
  have hrep : 1 / (-2*Real.pi / Real.log r.radius) < (cuspParameter (cuspPt ζ.val hζ0)).im := by
    rw [general_delta, cuspParameter_cuspPt]
    exact ζ.property
  have hend : endEval R (AnalyticAssembly.endMk R ζ v) =
      ⟨openCenterMk (cuspPt ζ.val hζ0, unsplitCLM v),
        nativeEndOpen_mk_mem _ (collar_radius r).1 (collar_radius r).2.1 _ _ hrep⟩ := by
    apply Subtype.ext
    change generalOpenEvaluation (AnalyticAssembly.endMk R ζ v).val = _
    rw [AnalyticAssembly.endMk_val, generalOpenEvaluation_mk]
    rfl
  rw [hend]
  obtain ⟨t, ht, he⟩ := intrinsicAttachment_exponential r (cuspPt ζ.val hζ0) (unsplitCLM v) hrep
    (nativeEndOpen_mk_mem _ (collar_radius r).1 (collar_radius r).2.1 _ _ hrep)
  rw [he]
  change capMk r _ = capMk r _
  congr 1
  apply Subtype.ext
  apply dense_val_eq'
  rw [ht, cuspParameter_cuspPt]
  change ((fun j => Complex.exp (2*Real.pi*Complex.I*(inputMatrix c ζ.val
    ((normalizedRealForm 2).embed v - AnalyticAssembly.polynomial (nativeDatum 0) ζ.val)) j)),
    Complex.exp (2*Real.pi*Complex.I*ζ.val)) = _
  rw [inputMatrix_untwisted]
  congr 1
  rw [cuspExponential, cuspParameter_cuspPt]

private theorem capEval_bihol (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    Bihol (AnalyticAssembly.capAtlas R).charts (intrinsicCapAtlas (radiusOfGeneral R)).charts
      (capEval R) := by
  letI : ChartedSpace (Fin 3 → ℂ)
      (ToricTube (nativeDatum 0).fan.fan (nativeDatum 0).fan.heightOne R.value) :=
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.value).charts
  letI : ChartedSpace (Fin 3 → ℂ)
      (ToricTube nativeSmoothFan nativeFanHeightOne (radiusOfGeneral R).radius) :=
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.value).charts
  letI := (AnalyticAssembly.capAtlas R).charts
  letI := (intrinsicCapAtlas (radiusOfGeneral R)).charts
  have hp : IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1
      (filledMk (nativeDatum 0).fan (scaledCorrection (analyticInput c hc).correction 1)
        R.value R.smaller) := R.filling.quotient_local 1 (by norm_num)
  have hq := capMk_local (radiusOfGeneral R)
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t, filledMk (nativeDatum 0).fan (scaledCorrection (analyticInput c hc).correction 1)
        R.value R.smaller t = y := by
      letI := genAct R.value R.smaller
      exact Quotient.exists_rep y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hp t) (hq t).contMDiffAt
  · obtain ⟨t, rfl⟩ := capMk_surjective (radiusOfGeneral R) y
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hq t) (hp t).contMDiffAt

end GeneralPieces


end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def generalAssemblyEvaluation {c : ℂ} {hc : AdmissibleConstant c}
    (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    AnalyticAssembly.Space R ≃ₜ IntrinsicAssembly (radiusOfGeneral R) :=
  _root_.Glue.diagramHomeomorph _ _ _ _ (endEval R) generalOpenEvaluation (capEval R)
    (fun _ => rfl) (fun a => attach_commute R a)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem generalAssemblyEvaluation_values {c : ℂ} {hc : AdmissibleConstant c}
    (R : AnalyticAssembly.Radius (analyticInput c hc)) :
    let r := radiusOfGeneral R
    let e := (Subtype.val : nativeEndOpen (-2*Real.pi/Real.log r.radius) → OpenCenter)
    let j := (fun x => (intrinsicAttachment r x).val)
    (∀ x, generalAssemblyEvaluation R (AnalyticAssembly.inOpen R x) =
      _root_.Glue.inl e j (generalOpenEvaluation x)) ∧
    (letI := nativeFilledToricAction c hc r.radius r.smaller.le
      ∀ t : ToricOpen 2 R.value,
        generalAssemblyEvaluation R (AnalyticAssembly.inCap R
          (filledMk (nativeDatum 0).fan (scaledCorrection (analyticInput c hc).correction 1)
            R.value R.smaller (denseTorusPoint (nativeDatum 0).fan R.value t))) =
          _root_.Glue.inr e j (Quotient.mk _ (denseTorusPoint nativePeriodicFan r.radius t))) ∧
    Bihol (AnalyticAssembly.atlas R).charts (intrinsicAtlas r).charts (generalAssemblyEvaluation R) ∧
    intrinsicProjection r ∘ generalAssemblyEvaluation R = AnalyticAssembly.projection R := by
  intro r e j
  have hl : ∀ x, generalAssemblyEvaluation R (AnalyticAssembly.inOpen R x) =
      _root_.Glue.inl e j (generalOpenEvaluation x) := fun _ => rfl
  have hr : ∀ y, generalAssemblyEvaluation R (AnalyticAssembly.inCap R y) =
      _root_.Glue.inr e j (capEval R y) := fun _ => rfl
  refine ⟨hl, fun t => rfl, ?_, ?_⟩
  · apply bihol_of_isLocalDiffeomorph
    letI := (AnalyticAssembly.openAtlas (analyticInput c hc)).charts
    letI := (AnalyticAssembly.capAtlas R).charts
    letI := (AnalyticAssembly.atlas R).charts
    letI := (constructedOpenAtlas c hc).charts
    letI := (intrinsicCapAtlas r).charts
    letI := (intrinsicAtlas r).charts
    have hP := (AnalyticAssembly.assembly_properties R).2.2.2.2.2.2.2.2
    have hQ := intrinsicAtlas_local r
    have hO := isLocalDiffeomorph_of_bihol _ _ _ (openEvaluation_bihol (c := c) (hc := hc))
    have hC := isLocalDiffeomorph_of_bihol _ _ _ (capEval_bihol R)
    refine glue_isLocalDiffeomorph (AnalyticAssembly.atlas R).charts _ hP.1 hP.2 ?_ ?_
    · have heq : generalAssemblyEvaluation R ∘ _root_.Glue.inl _ _ =
          _root_.Glue.inl e j ∘ generalOpenEvaluation := funext hl
      rw [heq]
      intro x
      exact (hO x).comp (K := 𝓘(ℂ, E₃)) (P := IntrinsicAssembly r) (hQ.1 _)
    · have heq : generalAssemblyEvaluation R ∘ _root_.Glue.inr _ _ =
          _root_.Glue.inr e j ∘ capEval R := funext hr
      rw [heq]
      intro x
      exact (hC x).comp (K := 𝓘(ℂ, E₃)) (P := IntrinsicAssembly r) (hQ.2 _)
  · refine glue_ext (fun x => ?_) (fun y => ?_)
    · obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surj (c := c) (hc := hc) x
      change intrinsicProjection r (generalAssemblyEvaluation R (AnalyticAssembly.inOpen R _)) = _
      rw [hl, generalOpenEvaluation_mk]
      rfl
    · obtain ⟨t, rfl⟩ : ∃ t, filledMk (nativeDatum 0).fan (scaledCorrection (analyticInput c hc).correction 1)
          R.value R.smaller t = y := by
        letI := genAct R.value R.smaller
        exact Quotient.exists_rep y
      rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def intrinsicRadiusComparison {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc) :
    IntrinsicAssembly R ≃ₜ IntrinsicAssembly S :=
  if h : S.radius ≤ R.radius then (intrinsicShrinking R S h).symm
  else intrinsicShrinking S R (le_of_not_ge h)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicRadiusComparison_values {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc) :
    let eR := (Subtype.val : nativeEndOpen (-2*Real.pi/Real.log R.radius) → OpenCenter)
    let jR := (fun x => (intrinsicAttachment R x).val)
    let eS := (Subtype.val : nativeEndOpen (-2*Real.pi/Real.log S.radius) → OpenCenter)
    let jS := (fun x => (intrinsicAttachment S x).val)
    Bihol (intrinsicAtlas R).charts (intrinsicAtlas S).charts (intrinsicRadiusComparison R S) ∧
    intrinsicProjection S ∘ intrinsicRadiusComparison R S = intrinsicProjection R ∧
    (∀ x, intrinsicRadiusComparison R S (_root_.Glue.inl eR jR x) = _root_.Glue.inl eS jS x) ∧
    ∃ r : ℝ, ∃ h0 : 0 < r, ∃ hR : r ≤ R.radius, ∃ hS : r ≤ S.radius,
      letI := nativeFilledToricAction c hc R.radius R.smaller.le
      letI := nativeFilledToricAction c hc S.radius S.smaller.le
      ∀ x : ToricTube nativeSmoothFan nativeFanHeightOne r,
        intrinsicRadiusComparison R S (_root_.Glue.inr eR jR
          (Quotient.mk _ (⟨x.val,x.property.trans_le hR⟩ : ToricTube nativeSmoothFan nativeFanHeightOne R.radius))) =
            _root_.Glue.inr eS jS
              (Quotient.mk _ (⟨x.val,x.property.trans_le hS⟩ : ToricTube nativeSmoothFan nativeFanHeightOne S.radius)) := by
  intro eR jR eS jS
  by_cases h : S.radius ≤ R.radius
  · have hd : intrinsicRadiusComparison R S = (intrinsicShrinking R S h).symm := by
      simp only [intrinsicRadiusComparison, dif_pos h]
    rw [hd]
    obtain ⟨hb, hl, hp⟩ := intrinsicShrinking_values R S h
    refine ⟨Bihol.symm _ _ hb, ?_, fun x => ?_, S.radius, S.positive, h, le_rfl, fun x => ?_⟩
    · funext z
      obtain ⟨w, rfl⟩ := (intrinsicShrinking R S h).surjective z
      rw [Function.comp_apply, Homeomorph.symm_apply_apply, ← hp]
      rfl
    · rw [Homeomorph.symm_apply_eq]
      exact (hl x).symm
    · rw [Homeomorph.symm_apply_eq]
      refine Eq.symm ((intrinsicShrinking_cap R S h _).trans ?_)
      exact congrArg (_root_.Glue.inr _ _) ((intrinsicCapInclusion_mk R S h _).trans rfl)
  · have h' : R.radius ≤ S.radius := le_of_not_ge h
    have hd : intrinsicRadiusComparison R S = intrinsicShrinking S R h' := by
      simp only [intrinsicRadiusComparison, dif_neg h]
    rw [hd]
    obtain ⟨hb, hl, hp⟩ := intrinsicShrinking_values S R h'
    refine ⟨hb, hp, hl, R.radius, R.positive, le_rfl, h', fun x => ?_⟩
    exact (intrinsicShrinking_cap S R h' _).trans
      (congrArg (_root_.Glue.inr _ _) ((intrinsicCapInclusion_mk S R h' _).trans rfl))
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier

section CapAnalytic

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The height of the cap is holomorphic. -/
private theorem cap_height_hol (R : CanonicalRadius c hc) :
    Hol (intrinsicCapAtlas R).charts complexCharts (intrinsicHeight R) := by
  letI := (intrinsicCapAtlas R).charts
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  letI := (toricFanAtlas nativeSmoothFan).charts
  intro y
  obtain ⟨t, rfl⟩ := capMk_surjective R y
  have h1 : ContMDiff 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ) 1
      (fun t : ToricTube nativeSmoothFan nativeFanHeightOne R.radius =>
        toricHeight nativeSmoothFan nativeFanHeightOne t.val) :=
    (toricHeight_holomorphic nativeSmoothFan nativeFanHeightOne).comp
      (toricTube_inclusion_localBiholomorphic nativeSmoothFan nativeFanHeightOne R.radius).contMDiff
  exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (capMk_local R t) (h1 t)

/-- The projection of the cap to the compact base is holomorphic. -/
private theorem cap_projection_hol (R : CanonicalRadius c hc) :
    Hol (intrinsicCapAtlas R).charts markedCompactBaseAtlas.charts (intrinsicCapProjection R) := by
  letI := (intrinsicCapAtlas R).charts
  letI := markedCompactBaseAtlas.charts
  have h1 := (cuspDisc_holOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 cuspDisc _)
  have h2 : ContMDiff 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ) 1 (intrinsicHeight R) := cap_height_hol R
  exact h1.comp_contMDiff h2 (fun x => by
    rw [mem_ball_zero_iff]
    exact (height_lt R x).trans (radius_lt_disc R))

end CapAnalytic

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicAssembly_properties {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    CompactSpace (IntrinsicAssembly R) ∧ T2Space (IntrinsicAssembly R) ∧
    SecondCountableTopology (IntrinsicAssembly R) ∧
    Hol (intrinsicAtlas R).charts markedCompactBaseAtlas.charts (intrinsicProjection R) := by
  obtain ⟨R'⟩ := AnalyticAssembly.radius_exists (analyticInput c hc)
  let H := (generalAssemblyEvaluation R').trans (intrinsicRadiusComparison (radiusOfGeneral R') R)
  obtain ⟨hC, hT, hS, -⟩ := AnalyticAssembly.assembly_properties R'
  refine ⟨H.compactSpace, H.symm.isEmbedding.t2Space, H.symm.isEmbedding.secondCountableTopology, ?_⟩
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (capAtlasE R).charts
  haveI := (capAtlasE R).manifold
  have hpX : Hol (constructedOpenAtlas c hc).charts markedCompactBaseAtlas.charts
      (fun x => (baseProjection x : CompactBase)) :=
    hol_comp (f := baseProjection) (g := OnePoint.some) _ _ _
      (constructedOpen_projection c hc).1 compactBase_compatibility.2.1
  have hcap := cap_projection_hol R
  have hid := changeModelAtlas_identity fillingModel (intrinsicCapAtlas R)
  have hpN : Hol (capAtlasE R).charts markedCompactBaseAtlas.charts (intrinsicCapProjection R) :=
    hol_comp (f := (id : IntrinsicCap R → IntrinsicCap R)) (g := intrinsicCapProjection R) _ _ _
      hid.2 hcap
  letI := markedCompactBaseAtlas.charts
  haveI := markedCompactBaseAtlas.manifold
  exact ComplexManifold.holomorphic_glue_lift (end_open R) (attach_open R) (attach_overlap R) _ _
    (fun u => ((intrinsicCapProjection_values R).2 u).symm) hpX hpN
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization

section CanonicalFillingFacts

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem openMk_translate (g : CyclicFreeProduct (nativeDatum 0).affine.order)
    (z : UpperHalfPlane) (x : AnalyticAssembly.RealFibre) :
    ∃ x', AnalyticAssembly.openMk (analyticInput c hc) z x =
      AnalyticAssembly.openMk (analyticInput c hc) (analyticBase.action g z) x' := by
  letI := MulAction.compHom UpperHalfPlane analyticBase.action
  letI := MulAction.compHom (LatticeTorus Λ) (affineTorusAction (nativeDatum 0).affine)
  obtain ⟨c', hc'⟩ := torusMk_surjective (affineCocycle (nativeDatum 0).affine g)
  refine ⟨realCoordinates (nativeDatum 0) (realAction (nativeDatum 0).affine g
    ((realCoordinates (nativeDatum 0)).symm x) + c'), ?_⟩
  have : (analyticBase.action g z, torusMk ((realCoordinates (nativeDatum 0)).symm
      (realCoordinates (nativeDatum 0) (realAction (nativeDatum 0).affine g
        ((realCoordinates (nativeDatum 0)).symm x) + c')))) =
      g • (z, torusMk ((realCoordinates (nativeDatum 0)).symm x)) := by
    refine Prod.ext rfl ?_
    change _ = affineTorusAction (nativeDatum 0).affine g (torusMk ((realCoordinates (nativeDatum 0)).symm x))
    rw [LinearEquiv.symm_apply_apply, MarkedLatticeExtension.affineTorusAction_apply,
      torusLinearAction_mk, map_add, hc']
  change _ = DiagonalQuotient.quotient _ _ _ (analyticBase.action g z,
    torusMk ((realCoordinates (nativeDatum 0)).symm (realCoordinates (nativeDatum 0)
      (realAction (nativeDatum 0).affine g ((realCoordinates (nativeDatum 0)).symm x) + c'))))
  rw [this, DiagonalQuotient.quotient_smul]
  rfl

/-- A point of the open center over the punctured disc of radius `r` lies in the native end. -/
private theorem endOpen_of_projection (R : CanonicalRadius c hc) (o : OpenCenter) (q : ℂ)
    (hq0 : q ≠ 0) (hq : ‖q‖ < R.radius)
    (h : (baseProjection o : CompactBase) = cuspDisc q) :
    o ∈ nativeEndOpen (-2*Real.pi / Real.log R.radius) := by
  obtain ⟨ζ, hζ1, rfl⟩ := exists_log q hq0 (hq.trans (radius_lt_disc R))
  have hζ0 : 0 < ζ.im := zero_lt_one.trans hζ1
  obtain ⟨x, rfl⟩ := (generalOpenEvaluation (c := c) (hc := hc)).surjective o
  obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surj (c := c) (hc := hc) x
  rw [generalOpenEvaluation_mk, cuspDisc_exp ζ hζ0] at h
  obtain ⟨g, hg⟩ := (baseProj_fibres z (cuspPt ζ hζ0)).1 h
  obtain ⟨v', hv'⟩ := openMk_translate (c := c) (hc := hc) g z v
  change AnalyticAssembly.openMk (analyticInput c hc) z v = _ at hv'
  simp only
  rw [hv']
  change generalOpenEvaluation (AnalyticAssembly.openMk (analyticInput c hc)
    (Center.Native.Algebra.nativeBasePerm g z) v') ∈ _
  rw [hg, generalOpenEvaluation_mk]
  refine nativeEndOpen_mk_mem _ (collar_radius R).1 (collar_radius R).2.1 _ _ ?_
  rw [cuspParameter_cuspPt]
  have h1 : Real.exp (-2*Real.pi*ζ.im) < Real.exp (Real.log R.radius) := by
    rw [Real.exp_log R.positive, ← cuspExp_norm]
    exact hq
  have h2 := Real.exp_lt_exp.mp h1
  have hlog : Real.log R.radius < 0 := Real.log_neg R.positive R.less_one
  have hpi := Real.pi_pos
  rw [one_div_div, div_lt_iff_of_neg (by linarith)]
  linarith

/-- The sublevel sets of the height of the cap below its radius are compact. -/
private theorem sublevel_compact (R : CanonicalRadius c hc) (ρ : ℝ) (hρ : ρ < R.radius) :
    IsCompact {x : IntrinsicCap R | ‖intrinsicHeight R x‖ ≤ ρ} := by
  obtain ⟨hC, hT, -, hP⟩ := intrinsicAssembly_properties R
  have hπ : Continuous (intrinsicProjection R) := by
    letI := (intrinsicAtlas R).charts
    letI := markedCompactBaseAtlas.charts
    exact (hP : ContMDiff _ _ 1 (intrinsicProjection R)).continuous
  have hsub : Metric.closedBall (0:ℂ) ρ ⊆ Metric.ball 0 (Real.exp (-2*Real.pi*1)) :=
    Metric.closedBall_subset_ball (hρ.trans (radius_lt_disc R))
  have hdc : ContinuousOn cuspDisc (Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*1))) := by
    letI := markedCompactBaseAtlas.charts
    exact (cuspDisc_holOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 cuspDisc _).continuousOn
  have hK : IsCompact (cuspDisc '' Metric.closedBall (0:ℂ) ρ) :=
    (isCompact_closedBall 0 ρ).image_of_continuousOn (hdc.mono hsub)
  have hTc : IsCompact (intrinsicProjection R ⁻¹' (cuspDisc '' Metric.closedBall (0:ℂ) ρ)) :=
    (hK.isClosed.preimage hπ).isCompact
  have hinr := _root_.Glue.isOpenEmbedding_inr (end_open R) (attach_open R)
  have hmem : ∀ y : IntrinsicCap R, intrinsicProjection R (_root_.Glue.inr _ _ y) ∈
      cuspDisc '' Metric.closedBall (0:ℂ) ρ ↔ ‖intrinsicHeight R y‖ ≤ ρ := by
    intro y
    change cuspDisc (intrinsicHeight R y) ∈ _ ↔ _
    constructor
    · rintro ⟨q, hq, hqy⟩
      have hy : ‖intrinsicHeight R y‖ < Real.exp (-2*Real.pi*1) :=
        (height_lt R y).trans (radius_lt_disc R)
      have := cuspDisc_injOn (hsub hq) (mem_ball_zero_iff.mpr hy) hqy
      rw [← this]
      exact mem_closedBall_zero_iff.mp hq
    · intro hy
      exact ⟨_, mem_closedBall_zero_iff.mpr hy, rfl⟩
  have hrange : intrinsicProjection R ⁻¹' (cuspDisc '' Metric.closedBall (0:ℂ) ρ) ⊆
      Set.range (_root_.Glue.inr (Subtype.val : nativeEndOpen (-2*Real.pi / Real.log R.radius) → OpenCenter)
        (fun u => (intrinsicAttachment R u).val)) := by
    intro z hz
    rcases _root_.Glue.exists_rep z with ⟨o, rfl⟩ | ⟨y, -, rfl⟩
    · obtain ⟨q, hq, hqo⟩ := hz
      change cuspDisc q = (baseProjection o : CompactBase) at hqo
      by_cases hq0 : q = 0
      · rw [hq0, cuspDisc_zero] at hqo
        exact absurd hqo.symm (OnePoint.coe_ne_infty _)
      · have ho := endOpen_of_projection R o q hq0
          ((mem_closedBall_zero_iff.mp hq).trans_lt hρ) hqo.symm
        exact ⟨(intrinsicAttachment R ⟨o, ho⟩).val,
          (_root_.Glue.inl_eq_inr _ _ (⟨o, ho⟩ : nativeEndOpen _)).symm⟩
    · exact ⟨y, rfl⟩
  have hset : _root_.Glue.inr _ _ ⁻¹' (intrinsicProjection R ⁻¹' (cuspDisc '' Metric.closedBall (0:ℂ) ρ)) =
      {x : IntrinsicCap R | ‖intrinsicHeight R x‖ ≤ ρ} := by
    ext y
    exact hmem y
  rw [← hset]
  exact (hinr.isInducing.isCompact_preimage_iff hrange).2 hTc

private theorem cap_t2 (R : CanonicalRadius c hc) : T2Space (IntrinsicCap R) := by
  obtain ⟨-, hT, -, -⟩ := intrinsicAssembly_properties R
  exact (_root_.Glue.isOpenEmbedding_inr (end_open R) (attach_open R)).isEmbedding.t2Space

private theorem cap_secondCountable (R : CanonicalRadius c hc) :
    SecondCountableTopology (IntrinsicCap R) := by
  obtain ⟨-, -, hS, -⟩ := intrinsicAssembly_properties R
  exact (_root_.Glue.isOpenEmbedding_inr (end_open R) (attach_open R)).isEmbedding.secondCountableTopology

private theorem cap_height_proper (R : CanonicalRadius c hc) :
    IsProperMap (fun x : IntrinsicCap R =>
      (⟨intrinsicHeight R x, mem_ball_zero_iff.mpr (height_lt R x)⟩ : Metric.ball (0:ℂ) R.radius)) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨(height_cont R).subtype_mk _, fun K hK => ?_⟩
  by_cases hKe : K = ∅
  · rw [hKe, Set.preimage_empty]; exact isCompact_empty
  obtain ⟨ρ, ⟨k₁, hk₁, hk₁e⟩, hρmax⟩ := (hK.image continuous_subtype_val.norm).exists_isGreatest
    ((Set.nonempty_iff_ne_empty.mpr hKe).image _)
  have hρ : ρ < R.radius := by
    rw [← hk₁e]
    exact mem_ball_zero_iff.mp k₁.property
  have hcl : IsClosed ((fun x : IntrinsicCap R =>
      (⟨intrinsicHeight R x, mem_ball_zero_iff.mpr (height_lt R x)⟩ : Metric.ball (0:ℂ) R.radius)) ⁻¹' K) :=
    hK.isClosed.preimage ((height_cont R).subtype_mk _)
  refine (sublevel_compact R ρ hρ).of_isClosed_subset hcl ?_
  intro x hx
  exact hρmax ⟨_, hx, rfl⟩

/-- Every point of the cap has a holomorphic chart in which the height is the product of all
coordinates. -/
private theorem cap_height_charts (R : CanonicalRadius c hc) (x : IntrinsicCap R) :
    ∃ φ : OpenPartialHomeomorph (IntrinsicCap R) (Fin 3 → ℂ),
      x ∈ φ.source ∧
      HolOn (intrinsicCapAtlas R).charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) φ φ.source ∧
      HolOn (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) (intrinsicCapAtlas R).charts φ.symm φ.target ∧
      ∀ y ∈ φ.source, intrinsicHeight R y = ∏ i, φ y i := by
  let _ := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  letI : ChartedSpace (Fin (2+1) → ℂ)
      (ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne R.radius) :=
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
  let _ := (intrinsicCapAtlas R).charts
  obtain ⟨y₀, rfl⟩ := capMk_surjective R x
  obtain ⟨Φ, hΦs, hΦe⟩ := capMk_local R y₀
  obtain ⟨i, hi, z₀, hz₀⟩ := exists_maximalChartPoint nativePeriodicFan y₀.val
  obtain ⟨hθs, -, hθv, -, -⟩ := toricChartPartialHomeomorph_spec nativeSmoothFan i
  set θ := toricChartPartialHomeomorph nativeSmoothFan i
  have hU : Nonempty (toricTubeOpen nativeSmoothFan nativeFanHeightOne R.radius) := ⟨y₀⟩
  set θT : OpenPartialHomeomorph (ToricTube nativeSmoothFan nativeFanHeightOne R.radius) (Fin 3 → ℂ) :=
    tubeChart nativePeriodicFan R.radius i hU
  have hθTs : θT.source = Subtype.val ⁻¹' θ.source := tubeChart_source nativePeriodicFan R.radius i hU
  obtain ⟨hθTh, hθTh'⟩ := tubeChart_holomorphic nativePeriodicFan R.radius i hU
  have hx : capMk R y₀ = Φ y₀ := hΦe hΦs
  have hinv : ∀ y ∈ Φ.target, capMk R (Φ.symm y) = y := by
    intro y hy
    have h1 := hΦe (Φ.map_target hy)
    exact h1.trans (Φ.right_inv hy)
  refine ⟨Φ.symm.toOpenPartialHomeomorph.trans θT, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change capMk R y₀ ∈ Φ.target
      rw [hx]; exact Φ.map_source hΦs
    · have e1 : Φ.symm.toOpenPartialHomeomorph (capMk R y₀) = y₀ := by
        change Φ.toPartialEquiv.symm _ = _
        rw [hx]; exact Φ.left_inv hΦs
      change Φ.symm.toOpenPartialHomeomorph (capMk R y₀) ∈ θT.source
      rw [e1, hθTs]
      change y₀.val ∈ θ.source
      rw [hθs, ← hz₀]; exact Set.mem_range_self _
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 := (Φ.symm.contMDiffOn_toFun).contMDiffAt (Φ.symm.open_source.mem_nhds hy1)
    have h2 := hθTh.contMDiffAt (θT.open_source.mem_nhds hy2)
    exact (h2.comp y h1).contMDiffWithinAt
  · intro w hw
    simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] at hw
    obtain ⟨hwθ, hwΦ⟩ := hw
    have h2 := hθTh'.contMDiffAt (θT.open_target.mem_nhds hwθ)
    have h1 := (Φ.symm.contMDiffOn_invFun).contMDiffAt (Φ.symm.open_target.mem_nhds hwΦ)
    exact (h1.comp w h2).contMDiffWithinAt
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hmem : (Φ.symm y).val ∈ θ.source := by rw [hθTs] at hy2; exact hy2
    rw [hθs] at hmem
    obtain ⟨p, hp⟩ := hmem
    have hh : intrinsicHeight R y = toricHeight nativeSmoothFan nativeFanHeightOne (Φ.symm y).val := by
      conv_lhs => rw [← hinv y hy1]
      rfl
    have hθT : θT (Φ.symm y) = ((nativeSmoothFan.cone i).coordinateHomeomorph p).val := by
      change θ (Φ.symm y).val = _
      rw [← hp, hθv]
    change _ = ∏ k, θT (Φ.symm y) k
    rw [hh, ← hp, ← maximalChartPoint_coordinates nativePeriodicFan hi p]
    exact (toricHeight_maximalChartPoint nativePeriodicFan hi _).trans (by rw [hθT]; rfl)

/-- The cap has points of height zero. -/
private theorem cap_divisor_nonempty (R : CanonicalRadius c hc) :
    ∃ x : IntrinsicCap R, intrinsicHeight R x = 0 := by
  obtain ⟨j, hj, -, -⟩ := exists_maximalChartPoint nativePeriodicFan
    (toricChartMap nativeSmoothFan ⟨nativeFaceCone 0 0 false Finset.univ, ⟨0, 0, false, Finset.univ, rfl⟩⟩ 1)
  have hp : toricHeight nativeSmoothFan nativeFanHeightOne
      (toricChartMap nativeSmoothFan j (maximalChartPoint nativePeriodicFan hj 0)) = 0 :=
    (toricHeight_maximalChartPoint nativePeriodicFan hj 0).trans
      (Finset.prod_eq_zero (Finset.mem_univ 0) rfl)
  refine ⟨capMk R ⟨toricChartMap nativeSmoothFan j (maximalChartPoint nativePeriodicFan hj 0), by
    rw [hp, norm_zero]; exact R.positive⟩, ?_⟩
  exact hp

/-- The puncture of the cap preserves the height. -/
private theorem puncture_over_disc (R : CanonicalRadius c hc)
    (x : {x : IntrinsicCap R // intrinsicHeight R x ≠ 0}) :
    correctedCuspHeight hc (intrinsicPuncture R x).val = intrinsicHeight R x.val := by
  obtain ⟨y, hy⟩ := x
  obtain ⟨p, rfl⟩ := capMk_surjective R y
  have hp : toricHeight nativeSmoothFan nativeFanHeightOne p.val ≠ 0 := hy
  obtain ⟨t, rfl⟩ := exists_dense nativePeriodicFan p hp
  have h := radiusCapPuncture_mk (c := c) (hc := hc) R.radius R.smaller.le R.positive t hy
  exact ((congrArg (correctedCuspHeight hc) h).trans (correctedCuspHeight_mk hc _)).trans
    (height_dense R t).symm

end CanonicalFillingFacts

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def canonicalFilling {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    C5CorrectedFilling c hc where
  radius := R.radius
  positive := R.positive
  smaller := R.smaller
  free := R.free
  proper_action := R.proper
  Space := IntrinsicCap R
  topology := inferInstance
  hausdorff := by exact cap_t2 R
  secondCountable := by exact cap_secondCountable R
  quotient := Homeomorph.refl _
  atlas := intrinsicCapAtlas R
  quotient_holomorphic := by
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne R.radius).charts
    letI := (intrinsicCapAtlas R).charts
    exact (capMk_local R).contMDiff
  height := fun x => ⟨intrinsicHeight R x,by exact mem_ball_zero_iff.mpr (height_lt R x)⟩
  height_formula := by exact fun _ => rfl
  proper_height := by exact cap_height_proper R
  holomorphic_height := by exact cap_height_hol R
  height_charts := by exact cap_height_charts R
  punctured := intrinsicPuncture R
  punctured_over_disc := by exact puncture_over_disc R
  punctured_biholomorphic := by exact puncture_bihol R
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def canonicalAttachment {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) :
    NativeAttachment c hc where
  filling := canonicalFilling R
  radius := -2*Real.pi/Real.log R.radius
  positive := by exact (collar_radius R).1
  less_one := R.physical_small
  common_radius := by exact (collar_radius R).2.2.symm
  nonempty_divisor := by exact cap_divisor_nonempty R
  map := intrinsicAttachment R
  holomorphic := by exact attachment_bihol R
  projection := intrinsicCapProjection R
  projection_holomorphic := by exact cap_projection_hol R
  projection_zero := by exact (intrinsicCapProjection_values R).1
  over_base := by exact fun x => ((intrinsicCapProjection_values R).2 x).symm
  exponential := by
    intro z x hz
    change ((radiusCapPuncture R.radius R.smaller.le R.positive)
      ((radiusCapPuncture R.radius R.smaller.le R.positive).symm (endIdent R _))).val = _
    rw [Homeomorph.apply_symm_apply]
    exact (Classical.choose_spec (nativeEnd_identification_at c hc
      (-2*Real.pi / Real.log R.radius) (collar_radius R).1 (collar_radius R).2.1 R.radius
      (collar_radius R).2.2 R.smaller)).2 z x hz
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
structure CanonicalRelativeChoice {c : ℂ} {hc : AdmissibleConstant c} (R : CanonicalRadius c hc) where
  annulus : NativeAnnularParameters c
  native_radius : annulus.R = 1/2
  annulus_inside : annulus.outer < (canonicalAttachment R).radius
  comparison : NativeFilledNeighborhood R.radius ≃ₜ IntrinsicCap R
  height : ∀ x, intrinsicHeight R (comparison x) = ToricCap.capHeight x.val
  smooth : Smooth (naturalFilledAtlas R.radius).charts (intrinsicCapAtlas R).charts comparison
  smooth_symm : Smooth (intrinsicCapAtlas R).charts (naturalFilledAtlas R.radius).charts comparison.symm
  strata : ∀ x k, CrossingAt naturalCapAtlas ToricCap.capHeight x.val k ↔
    CrossingAt (intrinsicCapAtlas R) (intrinsicHeight R) (comparison x) k
  annular_formula : ∀ p : NativeBoundaryAnnulus annulus,
    ∃ hp : ‖ToricCap.capHeight (commonHeightAnnularCollar annulus p)‖ < R.radius,
    ∃ hq : ‖correctedCuspHeight hc (nativeAnnularComparison annulus hc (nativeCollarAnnulusHomeomorph annulus p)).val‖ < R.radius,
      comparison ⟨commonHeightAnnularCollar annulus p,hp⟩ =
        ((intrinsicPuncture R).symm ⟨(nativeAnnularComparison annulus hc (nativeCollarAnnulusHomeomorph annulus p)).val,hq⟩).val
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section RelativeChoice

/-- The units of the native correction are the native restricted units. -/
private theorem native_units_eq' (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ) (hρ : ρ ≤ r) :
    nativeRestrictedUnits c hc ρ (hρ.trans hrD) =
      correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ := by
  have hv : (nativeRestrictedUnits c hc ρ (hρ.trans hrD)).value =
      (correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ).value := by
    funext ell q j
    change cuspUnit (nativeCuspPeriodData c hc) ell q j =
      Complex.exp (2*Real.pi*Complex.I*(((1:ℝ):ℂ) • nativeToricCorrection c q).mulVec
        (fun i => (ell i:ℂ)) j)
    rw [cuspUnit, nativeToricCorrection, Complex.ofReal_one, one_smul, Matrix.neg_mulVec]
    congr 1
    change _ = 2*Real.pi*Complex.I*-((nativeCuspPeriodData c hc).correction q).mulVec _ j
    ring
  cases h1 : nativeRestrictedUnits c hc ρ (hρ.trans hrD)
  cases h2 : correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ
  rw [h1, h2] at hv
  simp only at hv
  subst hv
  rfl

private theorem native_action_eq' (c : ℂ) (hc : AdmissibleConstant c) (r : ℝ) (hr : 0 < r)
    (hrD : r ≤ (nativeCuspPeriodData c hc).radius) (ρ : ℝ) (hρ : ρ ≤ r)
    (h : ρ ≤ (nativeCuspPeriodData c hc).radius) :
    nativeFilledToricAction c hc ρ h =
      correctedAction nativePeriodicFan (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ := by
  apply MulAction.ext
  funext g p
  change correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    ρ (nativeRestrictedUnits c hc ρ (hρ.trans hrD)) g.toAdd p =
    correctedToricAction nativeSmoothFan nativeFanHeightOne Center.Native.B₀ nativeFanShears
    ρ (correctionUnits (scaledCorrection (nativeCorrection c hc r hr hrD) 1) ρ hρ) g.toAdd p
  rw [native_units_eq']

/-- Equal actions give homeomorphic orbit spaces, by the identity on representatives. -/
private def actionCongr' {G X : Type*} [Group G] [TopologicalSpace X] {i j : MulAction G X}
    (h : i = j) :
    (letI := i; MulAction.orbitRel.Quotient G X) ≃ₜ (letI := j; MulAction.orbitRel.Quotient G X) where
  toFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ i) (@MulAction.orbitRel G X _ j) id
    (fun a b hab => by subst h; exact hab)
  invFun := @Quotient.map' _ _ (@MulAction.orbitRel G X _ j) (@MulAction.orbitRel G X _ i) id
    (fun a b hab => by subst h; exact hab)
  left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  right_inv := fun x => Quotient.inductionOn' x fun _ => rfl
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

private theorem isCancelSMul_of_eq' {G X : Type*} [Group G] {i j : MulAction G X} (h : i = j)
    (hj : @IsCancelSMul G X j.toSMul) : @IsCancelSMul G X i.toSMul := by
  subst h; exact hj

private theorem properlyDiscontinuous_of_eq' {G X : Type*} [Group G] [TopologicalSpace X]
    {i j : MulAction G X} (h : i = j)
    (hj : @ProperlyDiscontinuousSMul G X _ j.toSMul) : @ProperlyDiscontinuousSMul G X _ i.toSMul := by
  subst h; exact hj

/-- The collar point of the natural cap at any radius, in the coordinates `param`. -/
private theorem collar_period_formula (θ : ℝ) (r : Center.Native.Collar) (x : Center.Native.E 4) :
    Center.Native.ToricCap.collar (nativeBoundaryMk θ x, r) =
      nativeCapPeriodPoint θ r (x - (fun i => (nativeCuspPolynomial θ i).re)) := by
  rw [nativeBoundaryMk, Center.Native.ToricCap.collar_mk_toTorus]
  have he : Center.Native.ToricCap.isotopy θ = -(fun i => (nativeCuspPolynomial θ i).re) := by
    rw [Center.Native.ToricCap.isotopy, nativeCuspShift_coordinates]
    ext i
    fin_cases i <;> simp [Center.Native.ToricCap.nilpotent, nativeCuspPolynomial,
      pow_two, Complex.mul_re, Complex.sub_re] <;> ring
  unfold Center.Native.ToricCap.collarLift nativeCapPeriodPoint
  congr 1
  apply Subtype.ext
  simp only [Center.Native.ToricCap.collarTube_val, Center.Native.ToricCap.affineParam, he,
    sub_eq_add_neg]

/-- The real period coordinates `(n, m) = ((v₂, v₃), -(v₀, v₁))` of a fibre vector `v`. -/
private def periodN (v : Center.Native.E 4) : Fin 2 → ℝ := ![v 2, v 3]
private def periodM (v : Center.Native.E 4) : Fin 2 → ℝ := ![-v 0, -v 1]

private theorem periodMatrix_zero_coords (C : Correction 2) (ζ : ℂ) (v : Center.Native.E 4) :
    (fun j => ((periodN v j : ℝ) : ℂ) + (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀ C 0 ζ).mulVec
        (fun i => ((periodM v i : ℝ) : ℂ)) j) =
      nativeUncorrectedPeriod ζ (realForm.embed v) := by
  ext j
  fin_cases j <;> simp [periodN, periodM, ComplexGeometry.CuspFilling.periodMatrix, nativeUncorrectedPeriod, Center.Native.B₀,
    realForm, piOfRealCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem periodMatrix_one_coords (c : ℂ) (hc : AdmissibleConstant c) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius) (ζ : ℂ) (v : Center.Native.E 4) :
    (fun j => ((periodN v j : ℝ) : ℂ) + (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀
        (nativeCorrection c hc r₀ hr₀ hr₀D) 1 ζ).mulVec (fun i => ((periodM v i : ℝ) : ℂ)) j) =
      nativeLogPeriodMap c ζ (realForm.embed v) := by
  ext j
  rw [nativeLogPeriodMap_apply]
  fin_cases j <;> simp [periodN, periodM, ComplexGeometry.CuspFilling.periodMatrix, nativeLogPeriodMatrix, nativeCorrection,
    nativeToricCorrection, Center.Native.B₀, realForm, piOfRealCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_four] <;> ring


private theorem relative_choice_core (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ R : CanonicalRadius c hc, Nonempty (CanonicalRelativeChoice R) := by
  let r₀ := min (nativeCuspPeriodData c hc).radius (Real.exp (-2*Real.pi)/2)
  have hr₀ : 0 < r₀ := lt_min (nativeCuspPeriodData c hc).positive (by positivity)
  have hr₀D : r₀ ≤ (nativeCuspPeriodData c hc).radius := min_le_left _ _
  obtain ⟨ρ, hρ, hρ0, hρlt, ⟨A⟩⟩ :=
    filling_exists nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) 1 one_pos
  have hρDD : ρ < (nativeCuspPeriodData c hc).radius := hρlt.trans_le hr₀D
  have hρe : ρ < Real.exp (-2*Real.pi) :=
    (hρlt.trans_le (min_le_right _ _)).trans (half_lt_self (Real.exp_pos _))
  have hρone : ρ < 1 := hρDD.trans (nativeCuspPeriodData c hc).less_one
  have hact := native_action_eq' c hc r₀ hr₀ hr₀D ρ hρ hρDD.le
  have ha1 : (1:ℝ) ∈ Set.Icc (-1) (1+1) := by norm_num
  let R : CanonicalRadius c hc :=
    { radius := ρ
      positive := hρ0
      smaller := hρDD
      less_one := hρone
      physical_small := by
        have hlog : Real.log ρ < -2*Real.pi := (Real.log_lt_iff_lt_exp hρ0).mpr hρe
        have hl0 : Real.log ρ < 0 := Real.log_neg hρ0 hρone
        rw [div_lt_one_of_neg hl0]
        linarith
      free := isCancelSMul_of_eq' hact (A.free 1 ha1)
      proper := properlyDiscontinuous_of_eq' hact (filling_slice_proper' _ _ ρ hρ 1 A 1 ha1) }
  obtain ⟨hδ0, hδ1, hδρ⟩ := collar_radius R
  have hFδ : commonHeightRadius (-2*Real.pi / Real.log ρ) = ρ := hδρ
  set δ := -2*Real.pi / Real.log ρ with hδdef
  set r_b := δ/2 with hrbdef
  have hb0 : 0 < r_b := half_pos hδ0
  have hbδ : r_b < δ := half_lt_self hδ0
  have houter : (r_b + δ)/2 < δ := by linarith
  have hinner : r_b/2 < (r_b + δ)/2 := by linarith
  have hρD : ρ < (nativeCuspData c).radius := hρDD
  let P : NativeAnnularParameters c :=
    { R := 1/2, half_le := le_rfl, inner := r_b/2, outer := (r_b + δ)/2,
      inner_positive := half_pos hb0, ordered := hinner,
      outer_less_one := houter.trans hδ1,
      disc := by
        intro t ht
        have ht0 : 0 < t := (half_pos hb0).trans_le ht.1
        have h1 : commonHeightRadius t < commonHeightRadius δ :=
          commonHeightRadius_strictMono ht0 hδ0 (ht.2.trans_lt houter)
        rw [hFδ] at h1
        have he : Real.exp (-4*Real.pi*(1/2)/t) = commonHeightRadius t := by
          rw [commonHeightRadius]; congr 1; ring
        rw [he]
        exact h1.trans hρD }
  have hPi : 0 < P.inner := P.inner_positive
  have hr : 0 < commonHeightRadius P.inner := commonHeightRadius_pos _
  have hrs : commonHeightRadius P.inner < commonHeightRadius P.outer :=
    commonHeightRadius_strictMono hPi (hPi.trans P.ordered) P.ordered
  have hs : commonHeightRadius P.outer < ρ := by
    rw [← hFδ]; exact commonHeightRadius_strictMono (hPi.trans P.ordered) hδ0 houter
  obtain ⟨Dfm, hDs, hDsi, hDh, hDc, hDr⟩ := relative_filled_deformation nativePeriodicFan
    (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 one_pos A _ _ hr hrs hs
  have hρ1 : ρ ≤ 1 := hρone.le
  obtain ⟨Z, hZh, hZb, hZf⟩ := nativeZeroFilled (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ hρ1 1 A
    (by norm_num)
  refine ⟨R, ⟨?_⟩⟩
  -- the canonical cap as the corrected filled quotient
  let Q : Filled nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ ≃ₜ
      IntrinsicCap R := actionCongr' hact.symm
  have hQmk : ∀ t, Q (filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1)
      ρ hρ t) = capMk R t := fun _ => rfl
  have hQh : ∀ y, intrinsicHeight R (Q y) =
      (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ y).val := by
    intro y
    obtain ⟨t, rfl⟩ : ∃ t, filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1)
        ρ hρ t = y := by
      letI := correctedAction nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ
      exact Quotient.exists_rep y
    rfl
  have hQb : Bihol (A.atlas 1 ha1).charts (intrinsicCapAtlas R).charts Q := by
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
    letI : ChartedSpace (Fin (2+1) → ℂ)
        (ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne ρ) :=
      (toricTubeAtlas nativeSmoothFan nativeFanHeightOne ρ).charts
    letI := (A.atlas 1 ha1).charts
    letI := (intrinsicCapAtlas R).charts
    have hp := A.quotient_local 1 ha1
    have hq := capMk_local R
    refine ⟨fun y => ?_, fun y => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t, filledMk nativePeriodicFan
          (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ t = y := by
        letI := correctedAction nativePeriodicFan
          (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ
        exact Quotient.exists_rep y
      exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hp t) (hq t).contMDiffAt
    · obtain ⟨t, rfl⟩ := capMk_surjective R y
      exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hq t) (hp t).contMDiffAt
  refine { annulus := P
           native_radius := rfl
           annulus_inside := houter
           comparison := Z.symm.trans (Dfm.trans Q)
           height := ?_
           smooth := ?_
           smooth_symm := ?_
           strata := ?_
           annular_formula := ?_ }
  · intro x
    change intrinsicHeight R (Q (Dfm (Z.symm x))) = _
    rw [hQh]
    refine (hDh _).trans ((hZh _).symm.trans ?_)
    exact congrArg (fun y : NativeFilledNeighborhood ρ => Center.Native.ToricCap.capHeight y.val)
      (Z.apply_symm_apply x)
  · let _ := (naturalFilledAtlas ρ).charts
    have := (naturalFilledAtlas ρ).manifold
    let _ := (A.atlas 0 (by norm_num)).charts
    have := (A.atlas 0 (by norm_num)).manifold
    have hZs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Z.symm :=
      ComplexManifold.contMDiff_real_of_holomorphic hZb.2
    let _ := (A.atlas 1 (by norm_num)).charts
    have := (A.atlas 1 (by norm_num)).manifold
    have hD : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Dfm := hDs
    let _ := (intrinsicCapAtlas R).charts
    have := (intrinsicCapAtlas R).manifold
    have hQs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Q :=
      ComplexManifold.contMDiff_real_of_holomorphic hQb.1
    change Smooth (naturalFilledAtlas ρ).charts (intrinsicCapAtlas R).charts (Q ∘ Dfm ∘ Z.symm)
    exact hQs.comp (hD.comp hZs)
  · let _ := (naturalFilledAtlas ρ).charts
    have := (naturalFilledAtlas ρ).manifold
    let _ := (A.atlas 0 (by norm_num)).charts
    have := (A.atlas 0 (by norm_num)).manifold
    have hZs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Z :=
      ComplexManifold.contMDiff_real_of_holomorphic hZb.1
    let _ := (A.atlas 1 (by norm_num)).charts
    have := (A.atlas 1 (by norm_num)).manifold
    have hD : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Dfm.symm := hDsi
    let _ := (intrinsicCapAtlas R).charts
    have := (intrinsicCapAtlas R).manifold
    have hQs : ContMDiff 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ Q.symm :=
      ComplexManifold.contMDiff_real_of_holomorphic hQb.2
    change Smooth (intrinsicCapAtlas R).charts (naturalFilledAtlas ρ).charts (Z ∘ Dfm.symm ∘ Q.symm)
    exact hZs.comp (hD.comp hQs)
  · intro x k
    change CrossingAt naturalCapAtlas Center.Native.ToricCap.capHeight x.val k ↔
      CrossingAt (intrinsicCapAtlas R) (intrinsicHeight R) (Q (Dfm (Z.symm x))) k
    have h1 := BlockSignReindex.crossingAt_restricted_iff naturalCapAtlas
      ⟨{x | ‖Center.Native.ToricCap.capHeight x‖ < ρ},
        isOpen_lt Center.Native.ToricCap.continuous_capHeight.norm continuous_const⟩
      Center.Native.ToricCap.capHeight x k
    have hZ' : Bihol (naturalFilledAtlas ρ).charts (A.atlas 0 (by norm_num)).charts Z.symm :=
      Bihol.symm _ _ hZb
    have hh : ∀ y : NativeFilledNeighborhood ρ,
        (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0)
          ρ hρ (Z.symm y)).val = Center.Native.ToricCap.capHeight y.val := fun y => by
      refine (hZh _).symm.trans ?_
      exact congrArg (fun w : NativeFilledNeighborhood ρ => Center.Native.ToricCap.capHeight w.val)
        (Z.apply_symm_apply y)
    have h2 := BlockSignReindex.crossingAt_bihol_iff (naturalFilledAtlas ρ) (A.atlas 0 (by norm_num))
      (fun y => Center.Native.ToricCap.capHeight y.val)
      (fun y => (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0)
        ρ hρ y).val) Z.symm hZ' hh x k
    have h3 := BlockSignReindex.crossingAt_bihol_iff (A.atlas 1 ha1) (intrinsicCapAtlas R)
      (fun y => (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1)
        ρ hρ y).val) (intrinsicHeight R) Q hQb hQh (Dfm (Z.symm x)) k
    exact h1.symm.trans (h2.trans ((hDc (Z.symm x) k).trans h3))
  · intro p
    refine ⟨(commonHeightAnnularCollar_mem P δ houter p).trans_eq hFδ,
      (commonHeightAnnularComparison_mem hc P rfl δ houter p).trans_eq hFδ, ?_⟩
    obtain ⟨b, r⟩ := p
    obtain ⟨⟨u, θ⟩, rfl⟩ := Quotient.exists_rep b
    obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective u
    have hb : (Quotient.mk _ (Center.Native.toTorus x, θ) : Center.Native.MappingTorus) =
        nativeBoundaryMk θ x := rfl
    have hr0 : 0 < r.val := P.inner_positive.trans r.property.1
    set v : Center.Native.E 4 := x - fun i => (nativeCuspPolynomial θ i).re with hv
    set ζ : ℂ := nativeS (1/2) θ r.val with hζ
    have hqn : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ = commonHeightRadius r.val := by
      rw [cuspExp_norm, commonHeightRadius]
      congr 1
      simp only [hζ, nativeS, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add]
      push_cast
      rw [show ((2:ℂ)*(1/2)/r.val).re = 1/r.val by
        rw [show ((2:ℂ)*(1/2)/r.val) = ((1/r.val : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]]
      ring
    have hqρ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ := by
      rw [hqn, ← hFδ]
      exact commonHeightRadius_strictMono hr0 hδ0 (r.property.2.trans houter)
    have hqI : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈
        Icc (commonHeightRadius P.inner) (commonHeightRadius P.outer) := by
      rw [hqn]
      exact ⟨(commonHeightRadius_strictMono hPi hr0 r.property.1).le,
        (commonHeightRadius_strictMono hr0 (hPi.trans P.ordered) r.property.2).le⟩
    -- the zero-correction side
    have hZ0 : (Z (realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 0 ζ hqρ
        (periodN v) (periodM v))).val =
        commonHeightAnnularCollar P (nativeBoundaryMk θ x, r) := by
      have hZd : ∀ (t : ToricOpen 2 ρ)
          (ht : ‖Center.Native.ToricCap.height
            (Center.Native.ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2])‖ < 1),
          (Z (filledMk nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 0) ρ hρ
            (denseTorusPoint nativePeriodicFan ρ t))).val =
            Center.Native.ToricCap.capMk ⟨_, ht⟩ := by
        intro t ht
        have hdense : nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ t).val =
            Center.Native.ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2] :=
          nativeFanHomeomorph_dense nativePeriodicFan rfl ρ t
        have hx : ‖Center.Native.ToricCap.height
            (nativeFanHomeomorph (denseTorusPoint nativePeriodicFan ρ t).val)‖ < 1 := by
          rw [hdense]; exact ht
        rw [hZf _ hx]
        exact congrArg Center.Native.ToricCap.capMk (Subtype.ext hdense)
      have hcoord : ∀ j : Fin 2, Complex.exp (2*Real.pi*Complex.I*
          nativeUncorrectedPeriod (nativeSigma θ (commonHeightRadius r.val)) (realForm.embed v) j) =
          Complex.exp (2*Real.pi*Complex.I*(((periodN v j : ℝ) : ℂ) +
            (ComplexGeometry.CuspFilling.periodMatrix Center.Native.B₀
              (nativeCorrection c hc r₀ hr₀ hr₀D) 0 ζ).mulVec (fun i => ((periodM v i : ℝ) : ℂ)) j)) := by
        intro j
        rw [commonHeightRadius, parameter_identity θ r.val hr0, ← hζ]
        exact congrArg (fun w => Complex.exp (2*Real.pi*Complex.I*w))
          (congrFun (periodMatrix_zero_coords (nativeCorrection c hc r₀ hr₀ hr₀D) ζ v) j).symm
      refine (hZd _ ?_).trans ?_
      · rw [Center.Native.ToricCap.height_torusMk (fun k => by
          fin_cases k <;> exact Complex.exp_ne_zero _)]
        exact hqρ.trans_le hρ1
      · unfold commonHeightAnnularCollar
        rw [collar_period_formula]
        unfold nativeCapPeriodPoint
        congr 1
        apply Subtype.ext
        change Center.Native.ToricCap.torusMk _ = Center.Native.ToricCap.torusMk _
        congr 1
        rw [nativeCollar_original_logarithms]
        ext j
        fin_cases j
        · exact (hcoord 0).symm
        · exact (hcoord 1).symm
        · change Complex.exp (2*Real.pi*Complex.I*ζ) = _
          rw [commonHeightCollarRadius]
          change _ = Complex.exp (2*Real.pi*Complex.I*nativeSigma θ (commonHeightRadius r.val))
          rw [commonHeightRadius, parameter_identity θ r.val hr0]
    -- the deformation
    have hD1 := hDr ζ hqρ hqI (periodN v) (periodM v)
    -- the corrected side
    have hne : (filledHeight nativePeriodicFan (scaledCorrection (nativeCorrection c hc r₀ hr₀ hr₀D) 1) ρ hρ
        (realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 ζ hqρ
          (periodN v) (periodM v))).val ≠ 0 := by
      change toricHeight nativePeriodicFan.fan nativePeriodicFan.heightOne
        (denseTorusPoint nativePeriodicFan ρ _).val ≠ 0
      rw [toricHeight_dense]
      exact Complex.exp_ne_zero _
    have hNR : nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r) = nativeRealPeriodPoint P θ r v :=
      Subtype.ext (by rw [nativeCollarAnnulusHomeomorph_apply, nativeCollar_formula]; rfl)
    -- the canonical side
    have hP1 : (intrinsicPuncture R ⟨Q (realPeriodPoint nativePeriodicFan
        (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 ζ hqρ (periodN v) (periodM v)), by
          rw [hQh]; exact hne⟩).val =
        (nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r))).val := by
      refine (radiusCapPuncture_mk R.radius R.smaller.le R.positive _ _).trans ?_
      rw [hNR, (nativeAnnularComparison_real_period P hc θ r v).1]
      change cuspToricMk _ _ = cuspToricMk _ _
      congr 1
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      funext j
      change Complex.exp _ = Complex.exp (2*Real.pi*Complex.I*nativeLogPeriodMap c ζ (realForm.embed v) j)
      rw [← periodMatrix_one_coords c hc hr₀ hr₀D ζ v]
      rfl
    -- conclusion
    have hZs : Z.symm ⟨commonHeightAnnularCollar P (nativeBoundaryMk θ x, r), by
        rw [← hZ0]; exact (Z _).property⟩ =
        realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 0 ζ hqρ
          (periodN v) (periodM v) :=
      Z.symm_apply_eq.mpr (Subtype.ext hZ0.symm)
    change Q (Dfm (Z.symm ⟨_, _⟩)) = _
    rw [hb, hZs, hD1]
    symm
    have hsym : (intrinsicPuncture R).symm
        ⟨(nativeAnnularComparison P hc (nativeCollarAnnulusHomeomorph P (nativeBoundaryMk θ x, r))).val,
          (commonHeightAnnularComparison_mem hc P rfl δ houter _).trans_eq hFδ⟩ =
        (⟨Q (realPeriodPoint nativePeriodicFan (nativeCorrection c hc r₀ hr₀ hr₀D) ρ hρ 1 ζ hqρ
          (periodN v) (periodM v)), by rw [hQh]; exact hne⟩ :
            {y : IntrinsicCap R // intrinsicHeight R y ≠ 0}) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext hP1.symm
    exact congrArg Subtype.val hsym

end RelativeChoice

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalRelativeChoice_exists (c : ℂ) (hc : AdmissibleConstant c) :
    ∃ R : CanonicalRadius c hc, Nonempty (CanonicalRelativeChoice R) :=
  relative_choice_core c hc
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def canonicalRelativeComparison {c : ℂ} {hc : AdmissibleConstant c}
    {R : CanonicalRadius c hc} (H : CanonicalRelativeChoice R) : NativeFilledComparison c hc where
  attachment := canonicalAttachment R
  annulus := H.annulus
  native_radius := H.native_radius
  annulus_inside := H.annulus_inside
  comparison := H.comparison
  height := H.height
  smooth := H.smooth
  smooth_symm := H.smooth_symm
  strata := H.strata
  annular_formula := by
    intro p
    obtain ⟨hp, hq, h⟩ := H.annular_formula p
    exact h
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalRelativeComparison_fixed {c : ℂ} {hc : AdmissibleConstant c}
    {R : CanonicalRadius c hc} (H : CanonicalRelativeChoice R) :
    (canonicalRelativeComparison H).attachment = canonicalAttachment R ∧
    (canonicalRelativeComparison H).comparison = H.comparison := ⟨rfl,rfl⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev PunctureCompatible {c : ℂ} {hc : AdmissibleConstant c}
    (F : C5CorrectedFilling c hc) : Prop := C5CorrectedFilling.PunctureCompatible F
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem native_filled_comparison_puncture_exists (c : ℂ) (hc : AdmissibleConstant c) :
    Nonempty {D : NativeFilledComparison c hc // PunctureCompatible D.attachment.filling} := by exact Center.Native.Complex.CuspFilling.native_filled_comparison_puncture_exists c hc
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalFilling_punctureCompatible {c : ℂ} {hc : AdmissibleConstant c}
    (R : CanonicalRadius c hc) : PunctureCompatible (canonicalFilling R) := by
  intro t ht
  exact radiusCapPuncture_mk R.radius R.smaller.le R.positive t ht
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev CanonicalCap {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc) := RadiusCap F.radius F.smaller.le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev canonicalCapAtlas {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc) :
    Atlas (Fin 3 → ℂ) (CanonicalCap F) :=
  radiusCapAtlas F.radius F.smaller.le F.free F.proper_action
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalCapAtlas_local {c : ℂ} {hc : AdmissibleConstant c}
    (F : C5CorrectedFilling c hc) :
    letI := nativeFilledToricAction c hc F.radius (le_of_lt F.smaller)
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne F.radius).charts
    letI := (canonicalCapAtlas F).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
      (fun x : ToricTube nativeSmoothFan nativeFanHeightOne F.radius =>
        (Quotient.mk _ x : CanonicalCap F)) := radiusCapAtlas_local F.radius F.smaller.le F.free F.proper_action
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev canonicalHeight {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc) :
    CanonicalCap F → ℂ :=
  radiusCapHeight F.radius F.smaller.le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalHeight_mk {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc) :
    letI := nativeFilledToricAction c hc F.radius F.smaller.le
    ∀ x : ToricTube nativeSmoothFan nativeFanHeightOne F.radius,
      canonicalHeight F (Quotient.mk _ x) = toricHeight nativeSmoothFan nativeFanHeightOne x.val := radiusCapHeight_mk F.radius F.smaller.le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
abbrev canonicalPuncture {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc) :
    {x : CanonicalCap F // canonicalHeight F x ≠ 0} ≃ₜ
      {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < F.radius} :=
  radiusCapPuncture F.radius F.smaller.le F.positive
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalPuncture_mk {c : ℂ} {hc : AdmissibleConstant c} (F : C5CorrectedFilling c hc)
    (t : ToricOpen 2 F.radius) :
    letI := nativeFilledToricAction c hc F.radius F.smaller.le
    ∀ ht : canonicalHeight F (Quotient.mk _ (denseTorusPoint nativePeriodicFan F.radius t)) ≠ 0,
      (canonicalPuncture F ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan F.radius t),ht⟩).val =
        cuspToricMk (nativeCuspPeriodData c hc)
          ⟨t.val,⟨t.property.1,t.property.2.1,t.property.2.2.trans F.smaller⟩⟩ := radiusCapPuncture_mk F.radius F.smaller.le F.positive t
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalPresentation_height {c : ℂ} {hc : AdmissibleConstant c}
    (F : C5CorrectedFilling c hc) (x : CanonicalCap F) :
    (F.height (F.quotient x)).val = canonicalHeight F x := by
  letI := nativeFilledToricAction c hc F.radius (le_of_lt F.smaller)
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact F.height_formula p
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem canonicalPresentation_inverse_puncture {c : ℂ} {hc : AdmissibleConstant c}
    (F : C5CorrectedFilling c hc) (hPC : PunctureCompatible F)
    (y : {y : F.Space // (F.height y).val ≠ 0}) :
    F.quotient.symm y.val = ((canonicalPuncture F).symm (F.punctured y)).val := by
  letI := nativeFilledToricAction c hc F.radius (le_of_lt F.smaller)
  obtain ⟨y₀, hy₀⟩ := y
  obtain ⟨x, rfl⟩ := F.quotient.surjective y₀
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  have hp0 : toricHeight nativeSmoothFan nativeFanHeightOne p.val ≠ 0 := by
    have := canonicalPresentation_height F (Quotient.mk _ p)
    exact fun h => hy₀ (this.trans h)
  obtain ⟨t, rfl⟩ := exists_dense nativePeriodicFan p hp0
  have ht : canonicalHeight F (Quotient.mk _ (denseTorusPoint nativePeriodicFan F.radius t)) ≠ 0 := by
    rw [← canonicalPresentation_height]; exact hy₀
  have key : F.punctured ⟨_, hy₀⟩ =
      canonicalPuncture F ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan F.radius t), ht⟩ :=
    Subtype.ext ((hPC t hy₀).trans (canonicalPuncture_mk F t ht).symm)
  simp only
  rw [Homeomorph.symm_apply_apply, key, Homeomorph.symm_apply_apply]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section PresentationBihol

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem radiusHeight_cont (r : ℝ) (hr : r ≤ (nativeCuspPeriodData c hc).radius) :
    Continuous (radiusCapHeight (c := c) (hc := hc) r hr) := by
  letI := nativeFilledToricAction c hc r hr
  letI := (toricFanAtlas nativeSmoothFan).charts
  exact continuous_quot_lift _ ((toricHeight_holomorphic nativeSmoothFan nativeFanHeightOne).continuous.comp
    continuous_subtype_val)

/-- The punctured cap of a radius is biholomorphic to the part of norm `< r` of the corrected cusp
quotient. -/
private theorem puncture_bihol_at (r : ℝ) (hr : r < (nativeCuspPeriodData c hc).radius) (h0 : 0 < r)
    (hf : letI := nativeFilledToricAction c hc r hr.le
      IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r))
    (hp : letI := nativeFilledToricAction c hc r hr.le
      ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r)) :
    Bihol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (radiusCapAtlas r hr.le hf hp).charts
        ⟨{x | radiusCapHeight (c := c) (hc := hc) r hr.le x ≠ 0},
          isOpen_ne_fun (radiusHeight_cont r hr.le) continuous_const⟩)
      (@TopologicalSpace.Opens.instChartedSpace _ _ _ _
        (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
        ⟨{q | ‖correctedCuspHeight hc q‖ < r}, isOpen_lt cuspHeight_cont.norm continuous_const⟩)
      (radiusCapPuncture r hr.le h0) := by
  letI := nativeFilledToricAction c hc r hr.le
  letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
  letI := (radiusCapAtlas r hr.le hf hp).charts
  letI := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
  have hloc := radiusCapAtlas_local r hr.le hf hp
  letI : ChartedSpace (Fin 3 → ℂ)
      (ToricTube nativePeriodicFan.fan nativePeriodicFan.heightOne r) :=
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
  have hd : IsLocalDiffeomorph 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1
      (denseTorusPoint nativePeriodicFan r) :=
    denseTorusPoint_localBiholomorphic nativePeriodicFan r
  have hm := cuspToricMk_localBiholomorphic (nativeCuspPeriodData c hc)
  let incl : ToricOpen 2 r → ToricOpen 2 (nativeCuspPeriodData c hc).radius := fun t =>
    ⟨t.val, ⟨t.property.1, t.property.2.1, t.property.2.2.trans hr⟩⟩
  have hi : IsLocalDiffeomorph 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 1 incl :=
    ComplexManifold.IsLocalDiffeomorph.restrictOpens
      (Diffeomorph.refl 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) ((Fin 2 → ℂ) × ℂ) 1).isLocalDiffeomorph
      (toricOpenSet 2 r) (toricOpenSet 2 (nativeCuspPeriodData c hc).radius)
      (fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans hr⟩)
  have hne : ∀ t : ToricOpen 2 r, radiusCapHeight (c := c) (hc := hc) r hr.le
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan r t)) ≠ 0 := by
    intro t
    have h1 := radiusCapHeight_mk (c := c) (hc := hc) r hr.le (denseTorusPoint nativePeriodicFan r t)
    have h2 := toricHeight_dense nativePeriodicFan t
    exact fun h => norm_pos_iff.mp t.property.2.1 (h2.symm.trans (h1.symm.trans h))
  refine bihol_of_square (X := ToricOpen 2 r) (radiusCapAtlas r hr.le hf hp).charts
    (cuspToricAtlas (nativeCuspPeriodData c hc)).charts (radiusCapAtlas r hr.le hf hp).manifold
    (cuspToricAtlas (nativeCuspPeriodData c hc)).manifold
    ⟨{x | radiusCapHeight (c := c) (hc := hc) r hr.le x ≠ 0},
      isOpen_ne_fun (radiusHeight_cont r hr.le) continuous_const⟩
    ⟨{q | ‖correctedCuspHeight hc q‖ < r}, isOpen_lt cuspHeight_cont.norm continuous_const⟩
    (radiusCapPuncture r hr.le h0)
    (fun t => (Quotient.mk _ (denseTorusPoint nativePeriodicFan r t) : RadiusCap r hr.le))
    (fun t => cuspToricMk (nativeCuspPeriodData c hc) (incl t))
    (fun t => (hd t).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := RadiusCap (c := c) (hc := hc) r hr.le) (hloc _))
    (fun t => (hi t).comp (K := 𝓘(ℂ, (Fin 2 → ℂ) × ℂ))
      (P := CuspToricQuotient (nativeCuspPeriodData c hc)) (hm _)) hne
    (fun t => t.property.2.2) ?_ ?_ ?_
  · intro y hy
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨t, ht⟩ := exists_dense nativePeriodicFan x (by
      have h1 := radiusCapHeight_mk (c := c) (hc := hc) r hr.le x
      exact fun h => hy (h1.trans h))
    exact ⟨t, by rw [ht]⟩
  · intro y hy
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact ⟨⟨x.val, x.property.1, x.property.2.1, hy⟩, rfl⟩
  · intro t
    exact radiusCapPuncture_mk r hr.le h0 t (hne t)

end PresentationBihol

theorem canonicalPresentation_bihol {c : ℂ} {hc : AdmissibleConstant c}
    (F : C5CorrectedFilling c hc) (hPC : PunctureCompatible F) :
    Bihol (canonicalCapAtlas F).charts F.atlas.charts F.quotient := by
  letI := nativeFilledToricAction c hc F.radius (le_of_lt F.smaller)
  have hhc : Continuous fun y => (F.height y).val := by
    letI := F.atlas.charts
    exact F.holomorphic_height.continuous
  refine ⟨?_, ?_⟩
  · letI := (canonicalCapAtlas F).charts
    letI := F.atlas.charts
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne F.radius).charts
    intro x
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (canonicalCapAtlas_local F p)
      (F.quotient_holomorphic p)
  · refine ComplexManifold.holomorphic_of_continuous_off_normalCrossing F.atlas (canonicalCapAtlas F)
      {y | (F.height y).val = 0} (isClosed_eq hhc continuous_const) ?_ F.quotient.symm
      F.quotient.symm.continuous ?_
    · intro x _
      obtain ⟨φ, hxs, hφ, hφs, hprod⟩ := F.height_charts x
      refine ⟨φ, hxs, 3, by norm_num, le_rfl, hφ, hφs, fun y hy => ?_⟩
      rw [Set.mem_ofPred_eq, hprod y hy, Finset.filter_true_of_mem (fun i _ => i.isLt)]
    · letI := F.atlas.charts
      haveI := F.atlas.manifold
      letI := (canonicalCapAtlas F).charts
      haveI := (canonicalCapAtlas F).manifold
      have h1 := F.punctured_biholomorphic.1
      have h2 := (puncture_bihol_at F.radius F.smaller F.positive F.free F.proper_action).2
      have h3 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ (canonicalCapAtlas F).charts
          ⟨{x | radiusCapHeight (c := c) (hc := hc) F.radius F.smaller.le x ≠ 0},
            isOpen_ne_fun (radiusHeight_cont F.radius F.smaller.le) continuous_const⟩)
          (canonicalCapAtlas F).charts Subtype.val := contMDiff_subtype_val
      have h4 := hol_comp _ _ _ (hol_comp _ _ _ h1 h2) h3
      have h5 : Hol (@TopologicalSpace.Opens.instChartedSpace _ _ _ _ F.atlas.charts
          (⟨{x | (F.height x).val ≠ 0}, isOpen_ne_fun hhc continuous_const⟩ :
            TopologicalSpace.Opens F.Space)) (canonicalCapAtlas F).charts
          (fun y : (⟨{x | (F.height x).val ≠ 0}, isOpen_ne_fun hhc continuous_const⟩ :
            TopologicalSpace.Opens F.Space) => F.quotient.symm y.val) := by
        have hfun : (fun y : (⟨{x | (F.height x).val ≠ 0}, isOpen_ne_fun hhc continuous_const⟩ :
            TopologicalSpace.Opens F.Space) => F.quotient.symm y.val) =
            Subtype.val ∘ (canonicalPuncture F).symm ∘ F.punctured :=
          funext fun y => canonicalPresentation_inverse_puncture F hPC y
        rw [hfun]
        exact h4
      exact (ComplexManifold.holomorphic_on_open_iff _ F.quotient.symm).2 h5
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section RestrictedEmbedding

/-- Normal-crossing charts of a divisor restrict to an open subset. -/
private theorem crossing_restrict {d : ℕ} {M : Type*} [TopologicalSpace M]
    (a : Atlas (Fin d → ℂ) M) (W : TopologicalSpace.Opens M) (Z : Set M)
    (hcross : ∀ x ∈ Z, ∃ φ : OpenPartialHomeomorph M (Fin d → ℂ),
      x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
        HolOn a.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
        HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) a.charts φ.symm φ.target ∧
        ∀ y ∈ φ.source, y ∈ Z ↔ ∏ i : Fin d with i.val < k, φ y i = 0) :
    ∀ x ∈ (Subtype.val ⁻¹' Z : Set W), ∃ φ : OpenPartialHomeomorph W (Fin d → ℂ),
      x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
        HolOn (restrictedAtlas a W).charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ))
          φ φ.source ∧
        HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) (restrictedAtlas a W).charts
          φ.symm φ.target ∧
        ∀ y ∈ φ.source, y ∈ (Subtype.val ⁻¹' Z : Set W) ↔ ∏ i : Fin d with i.val < k, φ y i = 0 := by
  intro x hx
  obtain ⟨φ, hxφ, k, hk0, hkd, hφ, hφs, hZ⟩ := hcross x.val hx
  have hne : Nonempty W := ⟨x⟩
  refine ⟨φ.subtypeRestr hne, by rw [φ.subtypeRestr_source]; exact hxφ, k, hk0, hkd, ?_, ?_,
    fun y hy => hZ y.val (by rw [φ.subtypeRestr_source] at hy; exact hy)⟩
  · letI := a.charts
    have h : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 (φ ∘ (Subtype.val : W → M))
        (Subtype.val ⁻¹' φ.source) :=
      (hφ : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source).comp
        contMDiff_subtype_val.contMDiffOn (fun y hy => hy)
    rw [φ.subtypeRestr_source]
    exact h
  · letI := a.charts
    intro z hz
    have hφs' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφs
    have h1 : ContMDiffWithinAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1
        (Subtype.val ∘ (φ.subtypeRestr hne).symm) (φ.subtypeRestr hne).target z :=
      ((hφs' z (φ.subtypeRestr_target_subset hne hz)).mono
        (φ.subtypeRestr_target_subset hne)).congr
        (fun w hw => (φ.subtypeRestr_symm_eqOn hne hw).symm)
        (φ.subtypeRestr_symm_eqOn hne hz).symm
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1) _ _ z).1 h1

/-- Continuous removability across a normal-crossing divisor, for maps on an open subset. -/
private theorem hol_of_crossing_open {d e : ℕ} {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (a : Atlas (Fin d → ℂ) M) (b : Atlas (Fin e → ℂ) N) (Z : Set M)
    (hZ : IsClosed Z)
    (hcross : ∀ x ∈ Z, ∃ φ : OpenPartialHomeomorph M (Fin d → ℂ),
      x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ d ∧
        HolOn a.charts (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) φ φ.source ∧
        HolOn (inferInstance : ChartedSpace (Fin d → ℂ) (Fin d → ℂ)) a.charts φ.symm φ.target ∧
        ∀ y ∈ φ.source, y ∈ Z ↔ ∏ i : Fin d with i.val < k, φ y i = 0)
    (W : TopologicalSpace.Opens M) (g : W → N) (hg : Continuous g)
    (hhol : HolOn (restrictedAtlas a W).charts b.charts g (Subtype.val ⁻¹' Z)ᶜ) :
    Hol (restrictedAtlas a W).charts b.charts g :=
  ComplexManifold.holomorphic_of_continuous_off_normalCrossing (restrictedAtlas a W) b _
    (hZ.preimage continuous_subtype_val) (crossing_restrict a W Z hcross) g hg hhol

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- For an embedding of the local cap compatible with the native cap and the overlap, the overlap
image is the nonzero-height part, on which the inverse is the overlap map after the inverse
attachment. -/
private theorem restricted_core (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (j : D.Cap → C.attachment.filling.Space)
    (hjH : ∀ n : smallCap D.radius, ∃ hn, j (D.H n) = C.comparison ⟨n.val,hn⟩)
    (hjG : ∀ u : D.U, ∃ hu, j (D.G u).val = (C.attachment.map ⟨u.val,hu⟩).val) :
    (D.V : Set D.Cap) = {x | (C.attachment.filling.height (j x)).val ≠ 0} ∧
    ∀ (x : D.Cap) (y : C.attachment.filling.Space) (hy : (C.attachment.filling.height y).val ≠ 0),
      j x = y → ∃ hu : (C.attachment.map.symm ⟨y,hy⟩).val ∈ D.U,
        x = (D.G ⟨(C.attachment.map.symm ⟨y,hy⟩).val,hu⟩).val := by
  have hV : (D.V : Set D.Cap) = {x | (C.attachment.filling.height (j x)).val ≠ 0} := by
    ext x
    obtain ⟨n, rfl⟩ := D.H.surjective x
    obtain ⟨hn, hjn⟩ := hjH n
    have hh : (C.attachment.filling.height (j (D.H n))).val = ToricCap.capHeight n.val := by
      rw [hjn]; exact C.height _
    have hr := (smallCover D.radius D.positive).2.2.2.2.2.1
    rw [D.V_eq, Set.mem_ofPred_eq, hh]
    constructor
    · rintro ⟨m, hm, hmn⟩
      have hmn' : m = n := D.H.injective hmn
      subst hmn'
      rw [hr] at hm
      exact hm
    · intro h
      exact ⟨n, by rw [hr]; exact h, rfl⟩
  refine ⟨hV, fun x y hy hxy => ?_⟩
  subst hxy
  letI := D.openAtlas.charts
  letI := D.capAtlas.charts
  have hxV : x ∈ (D.V : Set D.Cap) := by rw [hV]; exact hy
  obtain ⟨hu, hju⟩ := hjG (D.G.symm ⟨x, hxV⟩)
  have hGu : (D.G (D.G.symm ⟨x, hxV⟩)).val = x := by rw [D.G.apply_symm_apply]
  have key : (C.attachment.map.symm ⟨j x, hy⟩).val = (D.G.symm ⟨x, hxV⟩).val := by
    have h : C.attachment.map.symm ⟨j x, hy⟩ = ⟨(D.G.symm ⟨x, hxV⟩).val, hu⟩ := by
      rw [Homeomorph.symm_apply_eq]
      apply Subtype.ext
      rw [← hju, hGu]
    rw [h]
  refine ⟨key ▸ (D.G.symm ⟨x, hxV⟩).property, ?_⟩
  have hU : (⟨(C.attachment.map.symm ⟨j x, hy⟩).val, key ▸ (D.G.symm ⟨x, hxV⟩).property⟩ : D.U) =
      D.G.symm ⟨x, hxV⟩ := Subtype.ext key
  rw [hU, hGu]

end RestrictedEmbedding

theorem restrictedComparison_embedding_bihol {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    ∃ j : D.Cap → C.attachment.filling.Space,
      IsOpenEmbedding j ∧
      Hol D.capAtlas.charts C.attachment.filling.atlas.charts j ∧
      Set.range j = {y | ‖(C.attachment.filling.height y).val‖ < D.radius} ∧
      (∀ n : smallCap D.radius, ∃ hn, j (D.H n) = C.comparison ⟨n.val,hn⟩) ∧
      (∀ u : D.U, ∃ hu, j (D.G u).val = (C.attachment.map ⟨u.val,hu⟩).val) ∧
      D.projection = C.attachment.projection ∘ j ∧
      ∀ W : TopologicalSpace.Opens C.attachment.filling.Space,
        (W : Set C.attachment.filling.Space) = {y | ‖(C.attachment.filling.height y).val‖ < D.radius} →
        ∃ e : D.Cap ≃ₜ W,
          (∀ x, (e x).val = j x) ∧
          letI := C.attachment.filling.atlas.charts
          Bihol D.capAtlas.charts (inferInstance : ChartedSpace (Fin 3 → ℂ) W) e := by
  obtain ⟨-, hopen, -, j, hjo, hjhol, hjr, hjH, hjG, hjp, -⟩ := hD
  refine ⟨j, hjo, hjhol, hjr, hjH, hjG, hjp, fun W hW => ?_⟩
  let e : D.Cap ≃ₜ W := hjo.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hjr.trans hW.symm))
  have he : ∀ x, (e x).val = j x := fun x => rfl
  refine ⟨e, he, ?_⟩
  have hje : ∀ w : W, j (e.symm w) = w.val := fun w => by
    rw [← he, e.apply_symm_apply]
  have hcore := restricted_core C D j hjH hjG
  show Bihol D.capAtlas.charts (restrictedAtlas C.attachment.filling.atlas W).charts e
  refine ⟨?_, ?_⟩
  · letI := D.capAtlas.charts
    haveI := D.capAtlas.manifold
    letI := C.attachment.filling.atlas.charts
    haveI := C.attachment.filling.atlas.manifold
    exact (ComplexManifold.holomorphic_into_open_iff W e).2 hjhol
  · let F := C.attachment.filling
    let b := changeModelAtlas fillingModel.symm D.capAtlas
    let Z : Set F.Space := {y | (F.height y).val = 0}
    have hhc : Continuous fun y => (F.height y).val := by
      letI := F.atlas.charts
      exact F.holomorphic_height.continuous
    have hZ : IsClosed Z := isClosed_eq hhc continuous_const
    have hcross : ∀ x ∈ Z, ∃ φ : OpenPartialHomeomorph F.Space (Fin 3 → ℂ),
        x ∈ φ.source ∧ ∃ k : ℕ, 0 < k ∧ k ≤ 3 ∧
          HolOn F.atlas.charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) φ φ.source ∧
          HolOn (inferInstance : ChartedSpace (Fin 3 → ℂ) (Fin 3 → ℂ)) F.atlas.charts φ.symm φ.target ∧
          ∀ y ∈ φ.source, y ∈ Z ↔ ∏ i : Fin 3 with i.val < k, φ y i = 0 := by
      intro x _
      obtain ⟨φ, hxs, hφ, hφs, hprod⟩ := F.height_charts x
      refine ⟨φ, hxs, 3, by norm_num, le_rfl, hφ, hφs, fun y hy => ?_⟩
      show (F.height y).val = 0 ↔ _
      rw [hprod y hy, Finset.filter_true_of_mem (fun i _ => i.isLt)]
    let P : TopologicalSpace.Opens W := ⟨(Subtype.val ⁻¹' Z)ᶜ,
      (hZ.preimage continuous_subtype_val).isOpen_compl⟩
    have hp : ∀ p : P, (F.height p.val.val).val ≠ 0 := fun p => p.property
    have hRI : ∀ p : P, ∃ hu : (C.attachment.map.symm ⟨p.val.val, hp p⟩).val ∈ D.U,
        e.symm p.val = (D.G ⟨(C.attachment.map.symm ⟨p.val.val, hp p⟩).val, hu⟩).val :=
      fun p => hcore.2 (e.symm p.val) p.val.val (hp p) (hje p.val)
    let s : P → D.U := fun p => ⟨(C.attachment.map.symm ⟨p.val.val, hp p⟩).val, (hRI p).1⟩
    have hfun : (fun p : P => e.symm p.val) = fun p => (D.G (s p)).val :=
      funext fun p => (hRI p).2
    let Punct : TopologicalSpace.Opens F.Space :=
      ⟨{x | (F.height x).val ≠ 0}, isOpen_ne.preimage hhc⟩
    let t : P → Punct := fun p => ⟨p.val.val, hp p⟩
    have hPW := restriction_holomorphic (restrictedAtlas F.atlas W) P
    have hWF := restriction_holomorphic F.atlas W
    have ht : Hol (restrictedAtlas (restrictedAtlas F.atlas W) P).charts
        (restrictedAtlas F.atlas Punct).charts t :=
      (hol_restricted_iff F.atlas Punct _ t).2 (by have h := hol_comp _ _ _ hPW hWF; exact h)
    have hA : Hol (restrictedAtlas F.atlas Punct).charts
        (restrictedAtlas (constructedOpenAtlas c hc) (nativeEndOpen C.attachment.radius)).charts
        C.attachment.map.symm := C.attachment.holomorphic.2
    have hEnd := restriction_holomorphic (constructedOpenAtlas c hc) (nativeEndOpen C.attachment.radius)
    have hs : Hol (restrictedAtlas (restrictedAtlas F.atlas W) P).charts
        (restrictedAtlas D.openAtlas D.U).charts s := by
      refine (hol_restricted_iff D.openAtlas D.U _ s).2 ?_
      rw [hopen]
      have h := hol_comp _ _ _ (hol_comp _ _ _ ht hA) hEnd
      exact h
    have hG : Hol (restrictedAtlas D.openAtlas D.U).charts (restrictedAtlas D.capAtlas D.V).charts
        (fun u => (letI := D.openAtlas.charts; letI := D.capAtlas.charts; D.G u)) :=
      (letI := D.openAtlas.charts; letI := D.capAtlas.charts; D.G.contMDiff)
    have hV := restriction_holomorphic D.capAtlas D.V
    have hb := (changeModelAtlas_identity fillingModel.symm D.capAtlas).1
    have hk : Hol (restrictedAtlas (restrictedAtlas F.atlas W) P).charts b.charts
        (fun p => (D.G (s p)).val) :=
      by have h := hol_comp _ _ _ (hol_comp _ _ _ (hol_comp _ _ _ hs hG) hV) hb; exact h
    have hhol : HolOn (restrictedAtlas F.atlas W).charts b.charts e.symm (Subtype.val ⁻¹' Z)ᶜ := by
      letI := (restrictedAtlas F.atlas W).charts
      haveI := (restrictedAtlas F.atlas W).manifold
      letI := b.charts
      haveI := b.manifold
      refine (ComplexManifold.holomorphic_on_open_iff P e.symm).2 ?_
      rw [hfun]
      exact hk
    have hres := hol_of_crossing_open F.atlas b Z hZ hcross W e.symm e.symm.continuous hhol
    have h := hol_comp _ _ _ hres (changeModelAtlas_identity fillingModel.symm D.capAtlas).2
    exact h
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def restrictedEmbedding {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : D.Cap → C.attachment.filling.Space :=
    Classical.choose (restrictedComparison_embedding_bihol C D hD)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def restrictedSublevel {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData) :
    TopologicalSpace.Opens C.attachment.filling.Space :=
    ⟨{y | ‖(C.attachment.filling.height y).val‖ < D.radius},
      by
        letI := C.attachment.filling.atlas.charts
        exact isOpen_lt C.attachment.filling.holomorphic_height.continuous.norm continuous_const⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def restrictedEmbeddingHomeo {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : D.Cap ≃ₜ restrictedSublevel C D :=
  Classical.choose ((Classical.choose_spec (restrictedComparison_embedding_bihol C D hD)).2.2.2.2.2.2
    (restrictedSublevel C D) rfl)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedEmbeddingHomeo_values {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    (∀ x, (restrictedEmbeddingHomeo C D hD x).val = restrictedEmbedding C D hD x) ∧
    (D.V : Set D.Cap) = {x | (C.attachment.filling.height (restrictedEmbedding C D hD x)).val ≠ 0} ∧
    (letI := C.attachment.filling.atlas.charts;
      Bihol D.capAtlas.charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (restrictedSublevel C D))
        (restrictedEmbeddingHomeo C D hD)) := by
  have hspec := Classical.choose_spec (restrictedComparison_embedding_bihol C D hD)
  have he := Classical.choose_spec (hspec.2.2.2.2.2.2 (restrictedSublevel C D) rfl)
  exact ⟨he.1, (restricted_core C D _ hspec.2.2.2.1 hspec.2.2.2.2.1).1, he.2⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedEmbedding_inverse_formula {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (y : restrictedSublevel C D)
    (hy : (C.attachment.filling.height y.val).val ≠ 0) :
    ∃ hu : (C.attachment.map.symm ⟨y.val,hy⟩).val ∈ D.U,
      (restrictedEmbeddingHomeo C D hD).symm y =
        (D.G ⟨(C.attachment.map.symm ⟨y.val,hy⟩).val,hu⟩).val := by
  have hv := restrictedEmbeddingHomeo_values C D hD
  have hspec := Classical.choose_spec (restrictedComparison_embedding_bihol C D hD)
  have hj : restrictedEmbedding C D hD ((restrictedEmbeddingHomeo C D hD).symm y) = y.val := by
    rw [← hv.1, Homeomorph.apply_symm_apply]
  exact (restricted_core C D (restrictedEmbedding C D hD) hspec.2.2.2.1
    hspec.2.2.2.2.1).2 _ y.val hy hj
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section RestrictedRadius

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem spec_lt (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : D.radius < C.attachment.filling.radius := by
  obtain ⟨h, -⟩ := hD
  exact h

private theorem spec_U (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    (D.U : Set OpenCenter) = Set.range (smallEnd (-2*Real.pi/Real.log D.radius)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hU, -⟩ := hD
  exact hU

/-- The logarithmic bounds of the radius of restricted local data. -/
private theorem restricted_log (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    Real.log D.radius < -2*Real.pi / C.attachment.radius ∧ -2*Real.pi / Real.log D.radius < 1 ∧
      -2*Real.pi / Real.log D.radius < C.attachment.radius := by
  obtain ⟨hrad, -, -, -, -, -, -, -, -, -, -, b', d, hb', hδb, hbd, hda, -, -⟩ := hD
  have hpi := Real.pi_pos
  have ha := C.attachment.positive
  have ha1 := C.attachment.less_one
  have hL1 : Real.log D.radius < -2*Real.pi / C.attachment.radius := by
    have h := Real.log_lt_log D.positive hrad
    rwa [C.attachment.common_radius, Real.log_exp] at h
  have hL2 : Real.log D.radius < -2*Real.pi / b' := by
    have h := Real.log_lt_log D.positive hδb
    rwa [commonHeightRadius, Real.log_exp] at h
  have hL : Real.log D.radius < 0 := Real.log_neg D.positive D.less_one
  refine ⟨hL1, ?_, ?_⟩
  · rw [div_lt_iff_of_neg hL]
    have h : -2*Real.pi / b' < -2*Real.pi := by
      rw [div_lt_iff₀ hb']
      nlinarith
    linarith
  · rw [div_lt_iff_of_neg hL]
    have h := (lt_div_iff₀ ha).1 hL1
    linarith

private theorem tube_smul_restrict (r s : ℝ) (hr : r ≤ (nativeCuspPeriodData c hc).radius)
    (hs : s ≤ (nativeCuspPeriodData c hc).radius) (hsr : s ≤ r)
    (m : Multiplicative (Fin 2 → ℤ)) (t : ToricTube nativeSmoothFan nativeFanHeightOne s) :
    tubeIncl hsr (letI := nativeFilledToricAction c hc s hs; m • t) =
      (letI := nativeFilledToricAction c hc r hr; m • tubeIncl hsr t) := by
  apply Subtype.ext
  change toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears s
      (nativeRestrictedUnits c hc s hs) m.toAdd t.val =
    toricUnitShear nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) m.toAdd t.val
  exact native_shear_congr _ _ _ _ m.toAdd t.val (lt_min t.property (t.property.trans_le hsr))

/-- Freeness of the corrected action restricts to tubes of smaller radius. -/
private theorem free_restrict (r s : ℝ) (hr : r ≤ (nativeCuspPeriodData c hc).radius)
    (hs : s ≤ (nativeCuspPeriodData c hc).radius) (hsr : s ≤ r)
    (hf : letI := nativeFilledToricAction c hc r hr
      IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r)) :
    letI := nativeFilledToricAction c hc s hs
    IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne s) := by
  have hinj : Function.Injective (tubeIncl (r := r) hsr) :=
    fun a b h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  have hsm := tube_smul_restrict (c := c) (hc := hc) r s hr hs hsr
  letI := nativeFilledToricAction c hc s hs
  have hl : ∀ (a : Multiplicative (Fin 2 → ℤ)) (b b' : ToricTube nativeSmoothFan nativeFanHeightOne s),
      a • b = a • b' → b = b' := by
    intro a b b' h
    apply hinj
    have h' := congrArg (tubeIncl hsr) h
    rw [hsm, hsm] at h'
    exact @IsLeftCancelSMul.left_cancel' _ _ _ hf.toIsLeftCancelSMul _ _ _ h'
  have hr' : ∀ (a b : Multiplicative (Fin 2 → ℤ)) (x : ToricTube nativeSmoothFan nativeFanHeightOne s),
      a • x = b • x → a = b := by
    intro a b x h
    have h' := congrArg (tubeIncl hsr) h
    rw [hsm, hsm] at h'
    exact @IsCancelSMul.right_cancel' _ _ _ hf _ _ _ h'
  exact { left_cancel' := hl, right_cancel' := hr' }

/-- Proper discontinuity of the corrected action restricts to tubes of smaller radius. -/
private theorem proper_restrict (r s : ℝ) (hr : r ≤ (nativeCuspPeriodData c hc).radius)
    (hs : s ≤ (nativeCuspPeriodData c hc).radius) (hsr : s ≤ r)
    (hp : letI := nativeFilledToricAction c hc r hr
      ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ))
        (ToricTube nativeSmoothFan nativeFanHeightOne r)) :
    letI := nativeFilledToricAction c hc s hs
    ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ))
      (ToricTube nativeSmoothFan nativeFanHeightOne s) := by
  have hsm := tube_smul_restrict (c := c) (hc := hc) r s hr hs hsr
  have hcont : Continuous (tubeIncl (r := r) (s := s) hsr) :=
    continuous_subtype_val.subtype_mk _
  letI := nativeFilledToricAction c hc s hs
  refine ⟨fun {K L} hK hL => ?_⟩
  have h := @ProperlyDiscontinuousSMul.finite_disjoint_inter_image _ _ _
    (nativeFilledToricAction c hc r hr).toSMul hp _ _ (hK.image hcont) (hL.image hcont)
  refine h.subset ?_
  intro γ hγ
  obtain ⟨y, ⟨k, hk, rfl⟩, hy⟩ := hγ
  exact ⟨tubeIncl hsr (γ • k), ⟨tubeIncl hsr k, ⟨k, hk, rfl⟩, (hsm γ k).symm⟩, ⟨_, hy, rfl⟩⟩

/-- The radius of the filling of a comparison, as a canonical radius. -/
private def fillingRadius (C : NativeFilledComparison c hc) : CanonicalRadius c hc where
  radius := C.attachment.filling.radius
  positive := C.attachment.filling.positive
  smaller := C.attachment.filling.smaller
  less_one := by
    rw [C.attachment.common_radius]
    exact (Real.exp_lt_exp.2 (div_neg_of_neg_of_pos (by linarith [Real.pi_pos])
      C.attachment.positive)).trans_eq Real.exp_zero
  physical_small := by
    rw [C.attachment.common_radius, Real.log_exp]
    have h : -2*Real.pi / (-2*Real.pi / C.attachment.radius) = C.attachment.radius := by
      have := C.attachment.positive.ne'
      have := Real.pi_pos.ne'
      field_simp
    rw [h]
    exact C.attachment.less_one
  free := C.attachment.filling.free
  proper := C.attachment.filling.proper_action

end RestrictedRadius

def restrictedRadius {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : CanonicalRadius c hc :=
  { radius := D.radius
    positive := D.positive
    smaller := (spec_lt C D hD).trans C.attachment.filling.smaller
    less_one := D.less_one
    physical_small := (restricted_log C D hD).2.1
    free := free_restrict _ _ C.attachment.filling.smaller.le _ (spec_lt C D hD).le
      C.attachment.filling.free
    proper := proper_restrict _ _ C.attachment.filling.smaller.le _ (spec_lt C D hD).le
      C.attachment.filling.proper_action }
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedRadius_value {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : (restrictedRadius C D hD).radius = D.radius := rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def restrictedCanonicalInclusion {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    IntrinsicCap (restrictedRadius C D hD) → CanonicalCap C.attachment.filling :=
  intrinsicCapInclusion (fillingRadius C) (restrictedRadius C D hD) (spec_lt C D hD).le
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalInclusion_mk {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D)
    (t : ToricTube nativeSmoothFan nativeFanHeightOne (restrictedRadius C D hD).radius) :
    letI := nativeFilledToricAction c hc (restrictedRadius C D hD).radius (restrictedRadius C D hD).smaller.le
    letI := nativeFilledToricAction c hc C.attachment.filling.radius C.attachment.filling.smaller.le
    ∃ ht : ‖toricHeight nativeSmoothFan nativeFanHeightOne t.val‖ < C.attachment.filling.radius,
      restrictedCanonicalInclusion C D hD (Quotient.mk _ t) =
        (Quotient.mk _ (⟨t.val,ht⟩ : ToricTube nativeSmoothFan nativeFanHeightOne C.attachment.filling.radius) : CanonicalCap C.attachment.filling) :=
  ⟨lt_of_lt_of_le t.property (spec_lt C D hD).le,
    intrinsicCapInclusion_mk (fillingRadius C) (restrictedRadius C D hD) (spec_lt C D hD).le t⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section RestrictedCap

variable {c : ℂ} {hc : AdmissibleConstant c}

/-- The restriction of a biholomorphism to corresponding open subsets is biholomorphic. -/
private theorem bihol_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (a : Atlas E X) (b : Atlas E Y)
    (f : X ≃ₜ Y) (hf : Bihol a.charts b.charts f) (U : TopologicalSpace.Opens X)
    (V : TopologicalSpace.Opens Y) (h : ∀ x, x ∈ U ↔ f x ∈ V) :
    Bihol (restrictedAtlas a U).charts (restrictedAtlas b V).charts (f.subtype h) := by
  refine ⟨(hol_restricted_iff b V _ _).2 ?_, (hol_restricted_iff a U _ _).2 ?_⟩
  · have h1 := hol_comp _ _ _ (restriction_holomorphic a U) hf.1
    exact h1
  · have h1 := hol_comp _ _ _ (restriction_holomorphic b V) hf.2
    exact h1

private theorem sublevel_iff (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (x : CanonicalCap C.attachment.filling) :
    x ∈ capU (fillingRadius C) D.radius ↔
      C.attachment.filling.quotient x ∈ restrictedSublevel C D := by
  change ‖canonicalHeight C.attachment.filling x‖ < D.radius ↔
    ‖(C.attachment.filling.height (C.attachment.filling.quotient x)).val‖ < D.radius
  rw [canonicalPresentation_height]

/-- The quotient presentation restricted to the sublevel of the radius of the local data. -/
private def sublevelPresentation (C : NativeFilledComparison c hc) (D : AnalyticCenterData) :
    capU (fillingRadius C) D.radius ≃ₜ restrictedSublevel C D :=
  Homeomorph.subtype (p := fun x : CanonicalCap C.attachment.filling =>
      x ∈ capU (fillingRadius C) D.radius) (q := fun y => y ∈ restrictedSublevel C D)
    C.attachment.filling.quotient (sublevel_iff C D)

private theorem punctured_quotient (F : C5CorrectedFilling c hc) (hPC : PunctureCompatible F)
    (y : CanonicalCap F) (hy : canonicalHeight F y ≠ 0)
    (hy' : (F.height (F.quotient y)).val ≠ 0) :
    F.punctured ⟨F.quotient y, hy'⟩ = canonicalPuncture F ⟨y, hy⟩ := by
  have h : y = ((canonicalPuncture F).symm (F.punctured ⟨F.quotient y, hy'⟩)).val := by
    have h' := canonicalPresentation_inverse_puncture F hPC ⟨F.quotient y, hy'⟩
    simp only [Homeomorph.symm_apply_apply] at h'
    exact h'
  calc F.punctured ⟨F.quotient y, hy'⟩ =
      canonicalPuncture F ((canonicalPuncture F).symm (F.punctured ⟨F.quotient y, hy'⟩)) :=
        (Homeomorph.apply_symm_apply _ _).symm
    _ = canonicalPuncture F ⟨y, hy⟩ := by
        congr 1
        exact Subtype.ext h.symm

private theorem incl_height (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (x : IntrinsicCap (restrictedRadius C D hD)) :
    canonicalHeight C.attachment.filling (restrictedCanonicalInclusion C D hD x) =
      intrinsicHeight (restrictedRadius C D hD) x := by
  letI := nativeFilledToricAction c hc (restrictedRadius C D hD).radius
    (restrictedRadius C D hD).smaller.le
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  obtain ⟨hp, h⟩ := restrictedCanonicalInclusion_mk C D hD p
  rw [h]
  rfl

private theorem incl_dense (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (t : ToricOpen 2 (restrictedRadius C D hD).radius) :
    letI := nativeFilledToricAction c hc (restrictedRadius C D hD).radius
      (restrictedRadius C D hD).smaller.le
    letI := nativeFilledToricAction c hc C.attachment.filling.radius
      C.attachment.filling.smaller.le
    restrictedCanonicalInclusion C D hD
        (Quotient.mk _ (denseTorusPoint nativePeriodicFan (restrictedRadius C D hD).radius t)) =
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan C.attachment.filling.radius
        ⟨t.val, t.property.1, t.property.2.1, t.property.2.2.trans_le (spec_lt C D hD).le⟩) :
          CanonicalCap C.attachment.filling) := by
  obtain ⟨ht, h⟩ := restrictedCanonicalInclusion_mk C D hD
    (denseTorusPoint nativePeriodicFan (restrictedRadius C D hD).radius t)
  rw [h]
  exact congrArg _ (Subtype.ext (dense_val_eq _ _ rfl))

private theorem puncture_incl (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (x : IntrinsicCap (restrictedRadius C D hD))
    (hx : intrinsicHeight (restrictedRadius C D hD) x ≠ 0)
    (hx' : canonicalHeight C.attachment.filling (restrictedCanonicalInclusion C D hD x) ≠ 0) :
    (canonicalPuncture C.attachment.filling ⟨restrictedCanonicalInclusion C D hD x, hx'⟩).val =
      (intrinsicPuncture (restrictedRadius C D hD) ⟨x, hx⟩).val := by
  letI := nativeFilledToricAction c hc (restrictedRadius C D hD).radius
    (restrictedRadius C D hD).smaller.le
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  have hp0 : toricHeight nativeSmoothFan nativeFanHeightOne p.val ≠ 0 := hx
  obtain ⟨t, rfl⟩ := exists_dense nativePeriodicFan p hp0
  let tF : ToricOpen 2 C.attachment.filling.radius :=
    ⟨t.val, t.property.1, t.property.2.1, t.property.2.2.trans_le (spec_lt C D hD).le⟩
  have hincl := incl_dense C D hD t
  letI := nativeFilledToricAction c hc C.attachment.filling.radius C.attachment.filling.smaller.le
  have gen : ∀ (y : CanonicalCap C.attachment.filling)
      (hy : canonicalHeight C.attachment.filling y ≠ 0),
      y = (Quotient.mk _ (denseTorusPoint nativePeriodicFan C.attachment.filling.radius tF) :
        CanonicalCap C.attachment.filling) →
      (canonicalPuncture C.attachment.filling ⟨y, hy⟩).val =
        cuspToricMk (nativeCuspPeriodData c hc)
          ⟨tF.val, ⟨tF.property.1, tF.property.2.1,
            tF.property.2.2.trans C.attachment.filling.smaller⟩⟩ := by
    rintro y hy rfl
    exact canonicalPuncture_mk C.attachment.filling tF hy
  rw [gen _ hx' hincl, intrinsicPuncture_mk (restrictedRadius C D hD) t hx]

private theorem end_mono {δ δ' : ℝ} (h : δ ≤ δ') (o : OpenCenter) (ho : o ∈ nativeEndOpen δ) :
    o ∈ nativeEndOpen δ' := by
  obtain ⟨q, hq, hqo⟩ := ho
  exact ⟨q, lt_of_lt_of_le hq h, hqo⟩

private theorem quotient_attachment (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D)
    (u : nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius))
    (hu : u.val ∈ nativeEndOpen C.attachment.radius) :
    C.attachment.filling.quotient (restrictedCanonicalInclusion C D hD
        (intrinsicAttachment (restrictedRadius C D hD) u).val) =
      (C.attachment.map ⟨u.val, hu⟩).val := by
  have hδa := (restricted_log C D hD).2.2
  have hδ' := (collar_radius (restrictedRadius C D hD)).1
  obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ hδ' u
  have hza : 1 / C.attachment.radius < (cuspParameter z).im :=
    lt_trans (one_div_lt_one_div_of_lt hδ' hδa) hz
  obtain ⟨uv, huv⟩ := u
  simp only at hzx hu ⊢
  subst hzx
  obtain ⟨t, ht, he⟩ := intrinsicAttachment_exponential (restrictedRadius C D hD) z x hz huv
  rw [he, incl_dense C D hD t]
  letI := nativeFilledToricAction c hc C.attachment.filling.radius C.attachment.filling.smaller.le
  let tF : ToricOpen 2 C.attachment.filling.radius :=
    ⟨t.val, t.property.1, t.property.2.1, t.property.2.2.trans_le (spec_lt C D hD).le⟩
  have hne : (C.attachment.filling.height (C.attachment.filling.quotient
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan C.attachment.filling.radius tF)))).val ≠ 0 := by
    have h1' := C.attachment.filling.height_formula
      (denseTorusPoint nativePeriodicFan C.attachment.filling.radius tF)
    have h2' := toricHeight_dense nativePeriodicFan tF
    exact fun h => norm_pos_iff.mp tF.property.2.1 (h2'.symm.trans (h1'.symm.trans h))
  have h1 := hPC tF hne
  have h2 := C.attachment.exponential z x hza
  have h3 : C.attachment.filling.punctured ⟨C.attachment.filling.quotient
      (Quotient.mk _ (denseTorusPoint nativePeriodicFan C.attachment.filling.radius tF)), hne⟩ =
      C.attachment.filling.punctured (C.attachment.map ⟨openCenterMk (z,x),
        nativeEndOpen_mk_mem C.attachment.radius C.attachment.positive C.attachment.less_one z x hza⟩) := by
    apply Subtype.ext
    rw [h1, h2]
    congr 1
    exact Subtype.ext ht
  exact congrArg Subtype.val (C.attachment.filling.punctured.injective h3)

end RestrictedCap

def restrictedCanonicalComparison {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    IntrinsicCap (restrictedRadius C D hD) ≃ₜ D.Cap :=
  ((capRestrictionHom (fillingRadius C) (restrictedRadius C D hD) (spec_lt C D hD).le).trans
    (sublevelPresentation C D)).trans (restrictedEmbeddingHomeo C D hD).symm
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalComparison_definition {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D)
    (x : IntrinsicCap (restrictedRadius C D hD)) :
    restrictedEmbedding C D hD (restrictedCanonicalComparison C hPC D hD x) =
      C.attachment.filling.quotient (restrictedCanonicalInclusion C D hD x) ∧
    ∃ hx : C.attachment.filling.quotient (restrictedCanonicalInclusion C D hD x) ∈ restrictedSublevel C D,
      restrictedCanonicalComparison C hPC D hD x =
        (restrictedEmbeddingHomeo C D hD).symm ⟨C.attachment.filling.quotient (restrictedCanonicalInclusion C D hD x),hx⟩ := by
  have hv := (restrictedEmbeddingHomeo_values C D hD).1
  have hw : ∀ w : restrictedSublevel C D,
      restrictedEmbedding C D hD ((restrictedEmbeddingHomeo C D hD).symm w) = w.val := fun w => by
    rw [← hv, Homeomorph.apply_symm_apply]
  exact ⟨hw _, (sublevelPresentation C D (capRestrictionHom (fillingRadius C)
    (restrictedRadius C D hD) (spec_lt C D hD).le x)).property, rfl⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalComparison_bihol {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    Bihol (intrinsicCapAtlas (restrictedRadius C D hD)).charts D.capAtlas.charts
      (restrictedCanonicalComparison C hPC D hD) := by
  have h1 := capRestrictionHom_bihol (fillingRadius C) (restrictedRadius C D hD) (spec_lt C D hD).le
  have h2 := bihol_subtype (canonicalCapAtlas C.attachment.filling) C.attachment.filling.atlas
    C.attachment.filling.quotient (canonicalPresentation_bihol _ hPC)
    (capU (fillingRadius C) D.radius) (restrictedSublevel C D) (sublevel_iff C D)
  have h3 := Bihol.symm _ _ (restrictedEmbeddingHomeo_values C D hD).2.2
  have h := Bihol.trans _ _ _ (Bihol.trans _ _ _ h1 h2) h3
  exact h
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalComparison_attachment {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D)
    (u : nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius)) :
    ∃ hu : u.val ∈ D.U,
      restrictedCanonicalComparison C hPC D hD (intrinsicAttachment (restrictedRadius C D hD) u).val =
        (D.G ⟨u.val,hu⟩).val := by
  letI := D.openAtlas.charts
  letI := D.capAtlas.charts
  have hu : u.val ∈ D.U := by
    obtain ⟨q, hq, hqu⟩ := u.property
    show u.val ∈ (D.U : Set OpenCenter)
    rw [spec_U C D hD]
    exact ⟨⟨q, hq⟩, hqu⟩
  refine ⟨hu, ?_⟩
  have hspec := Classical.choose_spec (restrictedComparison_embedding_bihol C D hD)
  have hinj : Function.Injective (restrictedEmbedding C D hD) := hspec.1.injective
  obtain ⟨hu', hG⟩ : ∃ hu', restrictedEmbedding C D hD (D.G ⟨u.val, hu⟩).val =
      (C.attachment.map ⟨u.val, hu'⟩).val := hspec.2.2.2.2.1 ⟨u.val, hu⟩
  apply hinj
  rw [(restrictedCanonicalComparison_definition C hPC D hD _).1, hG]
  exact quotient_attachment C hPC D hD u hu'
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalComparison_projection {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    D.projection ∘ restrictedCanonicalComparison C hPC D hD =
      intrinsicCapProjection (restrictedRadius C D hD) := by
  have hspec := Classical.choose_spec (restrictedComparison_embedding_bihol C D hD)
  have hjp : D.projection = C.attachment.projection ∘ restrictedEmbedding C D hD :=
    hspec.2.2.2.2.2.1
  funext x
  rw [Function.comp_apply, hjp, Function.comp_apply,
    (restrictedCanonicalComparison_definition C hPC D hD x).1]
  by_cases h0 : intrinsicHeight (restrictedRadius C D hD) x = 0
  · rw [(intrinsicCapProjection_values _).1 x h0]
    apply C.attachment.projection_zero
    rw [canonicalPresentation_height, incl_height, h0]
  · obtain ⟨u, hu⟩ := (intrinsicAttachment (restrictedRadius C D hD)).surjective ⟨x, h0⟩
    have hx : x = (intrinsicAttachment (restrictedRadius C D hD) u).val :=
      (congrArg Subtype.val hu).symm
    have hu' : u.val ∈ nativeEndOpen C.attachment.radius :=
      end_mono (restricted_log C D hD).2.2.le u.val u.property
    rw [hx, (intrinsicCapProjection_values _).2 u, quotient_attachment C hPC D hD u hu']
    exact (C.attachment.over_base ⟨u.val, hu'⟩).symm
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem restrictedCanonicalComparison_puncture {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D)
    (x : {x : IntrinsicCap (restrictedRadius C D hD) // intrinsicHeight (restrictedRadius C D hD) x ≠ 0}) :
    ∃ hx : (C.attachment.filling.height
      (restrictedEmbedding C D hD (restrictedCanonicalComparison C hPC D hD x.val))).val ≠ 0,
      (C.attachment.filling.punctured ⟨restrictedEmbedding C D hD (restrictedCanonicalComparison C hPC D hD x.val),hx⟩).val =
        (intrinsicPuncture (restrictedRadius C D hD) x).val := by
  have hdef := (restrictedCanonicalComparison_definition C hPC D hD x.val).1
  have hne' : canonicalHeight C.attachment.filling (restrictedCanonicalInclusion C D hD x.val) ≠ 0 := by
    rw [incl_height]
    exact x.property
  have hne : (C.attachment.filling.height (C.attachment.filling.quotient
      (restrictedCanonicalInclusion C D hD x.val))).val ≠ 0 := by
    rw [canonicalPresentation_height]
    exact hne'
  refine ⟨hdef ▸ hne, ?_⟩
  have hsub : (⟨restrictedEmbedding C D hD (restrictedCanonicalComparison C hPC D hD x.val),
      hdef ▸ hne⟩ : {y : C.attachment.filling.Space // (C.attachment.filling.height y).val ≠ 0}) =
      ⟨C.attachment.filling.quotient (restrictedCanonicalInclusion C D hD x.val), hne⟩ :=
    Subtype.ext hdef
  rw [hsub, punctured_quotient _ hPC _ hne' hne, puncture_incl C D hD x.val x.property hne']
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem supported_canonical_square {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    ∃ b d : ℝ, 0 < b ∧ D.radius < commonHeightRadius b ∧ b < d ∧ d < C.attachment.radius ∧
      (∀ m (r : Set.Ioo (0:ℝ) C.attachment.radius), r.val ≤ b →
        D.K (toricCuspCap.cuspEnd (m,commonHeightCollarRadius
          ⟨r.val,r.property.1,r.property.2.trans C.attachment.less_one⟩)) =
          endR C.attachment.less_one (psi C r m,r)) ∧
      (∀ o ∉ toricCuspCap.cuspEnd '' {q | (q.2 : ℝ) < d}, D.K o = o) ∧
      (∀ u : nativeEndOpen (-2*Real.pi/Real.log (restrictedRadius C D hD).radius),
        ∃ hu : u.val ∈ D.U,
          restrictedCanonicalComparison C hPC D hD (intrinsicAttachment (restrictedRadius C D hD) u).val =
            (D.G ⟨u.val,hu⟩).val) := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b, d, hb, hδb, hbd, hda, hK1, hK2⟩ := hD'
  exact ⟨b, d, hb, hδb, hbd, hda, hK1, hK2, restrictedCanonicalComparison_attachment C hPC D hD⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section Evaluation

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem spec_open (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) : D.openAtlas = constructedOpenAtlas c hc := by
  obtain ⟨-, h, -⟩ := hD
  exact h

private theorem U_in_end (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (o : OpenCenter) (ho : o ∈ D.U) :
    o ∈ nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius) := by
  have h : o ∈ (D.U : Set OpenCenter) := ho
  rw [spec_U C D hD] at h
  obtain ⟨q, rfl⟩ := h
  exact ⟨q.val, q.property, rfl⟩

private theorem eval_hgh (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D)
    (a : nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius)) :
    D.alpha a.val = (D.beta ∘ restrictedCanonicalComparison C hPC D hD)
      (intrinsicAttachment (restrictedRadius C D hD) a).val := by
  letI := D.openAtlas.charts
  letI := D.capAtlas.charts
  obtain ⟨hu, heq⟩ := restrictedCanonicalComparison_attachment C hPC D hD a
  rw [Function.comp_apply, heq]
  exact (D.parameterizations.2.2.2 _ _).2 ⟨⟨a.val, hu⟩, rfl, rfl⟩

private theorem eval_alpha (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    letI := (constructedOpenAtlas c hc).charts
    letI := D.atlas
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.alpha := by
  have h := D.localDiffeomorph.1
  rw [spec_open C D hD] at h
  exact h

private theorem eval_beta (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    letI := (capAtlasE (restrictedRadius C D hD)).charts
    letI := D.atlas
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 (D.beta ∘ restrictedCanonicalComparison C hPC D hD) := by
  have hb := D.localDiffeomorph.2
  have hc' := isLocalDiffeomorph_of_bihol _ _ _ (Bihol.trans _ _ _
    (Bihol.symm _ _ (changeModelAtlas_identity fillingModel (intrinsicCapAtlas (restrictedRadius C D hD))))
    (restrictedCanonicalComparison_bihol C hPC D hD))
  letI := (capAtlasE (restrictedRadius C D hD)).charts
  letI := D.capAtlas.charts
  letI := D.atlas
  intro x
  exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ,E₃)) (P := closedCenter.Space 0) (hc' x) (hb _)

private theorem eval_cover (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    Set.range D.alpha ∪ Set.range (D.beta ∘ restrictedCanonicalComparison C hPC D hD) = Set.univ := by
  rw [(restrictedCanonicalComparison C hPC D hD).surjective.range_comp]
  exact D.parameterizations.2.2.1

private theorem eval_meet (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (x : OpenCenter) (y : IntrinsicCap (restrictedRadius C D hD))
    (h : D.alpha x = (D.beta ∘ restrictedCanonicalComparison C hPC D hD) y) :
    ∃ a : nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius),
      x = a.val ∧ y = (intrinsicAttachment (restrictedRadius C D hD) a).val := by
  letI := D.openAtlas.charts
  letI := D.capAtlas.charts
  obtain ⟨u, hux, hGu⟩ := (D.parameterizations.2.2.2 x _).1 h
  let a : nativeEndOpen (-2*Real.pi / Real.log (restrictedRadius C D hD).radius) :=
    ⟨x, U_in_end C D hD x (hux ▸ u.property)⟩
  refine ⟨a, rfl, ?_⟩
  obtain ⟨hu', hatt⟩ := restrictedCanonicalComparison_attachment C hPC D hD a
  apply (restrictedCanonicalComparison C hPC D hD).injective
  rw [hatt, ← hGu, show (⟨a.val, hu'⟩ : D.U) = u from Subtype.ext hux.symm]

/-- The biholomorphism of the intrinsic assembly of the radius of restricted local data with the
fixed carrier, given by the two parameterizations. -/
private def evalDiffeo (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    letI := D.atlas
    letI := (intrinsicAtlas (restrictedRadius C D hD)).charts
    Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) (IntrinsicAssembly (restrictedRadius C D hD))
      (closedCenter.Space 0) 1 :=
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (capAtlasE (restrictedRadius C D hD)).charts
  haveI := (capAtlasE (restrictedRadius C D hD)).manifold
  letI := D.atlas
  haveI := D.manifold
  (ComplexManifold.glueDiffeomorph (E := E₃) (F := E₃) (end_open _) (attach_open _)
    (attach_overlap _) D.alpha (D.beta ∘ restrictedCanonicalComparison C hPC D hD)
    (eval_hgh C hPC D hD) (eval_alpha C D hD) (eval_beta C hPC D hD)
    D.parameterizations.1.injective
    (D.parameterizations.2.1.injective.comp (restrictedCanonicalComparison C hPC D hD).injective)
    (eval_cover C hPC D hD) (eval_meet C hPC D hD)).1

private theorem evalDiffeo_apply (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    letI := D.atlas
    letI := (intrinsicAtlas (restrictedRadius C D hD)).charts
    (evalDiffeo C hPC D hD : IntrinsicAssembly (restrictedRadius C D hD) → closedCenter.Space 0) =
      _root_.Glue.lift D.alpha (D.beta ∘ restrictedCanonicalComparison C hPC D hD)
        (eval_hgh C hPC D hD) :=
  letI := (constructedOpenAtlas c hc).charts
  haveI := (constructedOpenAtlas c hc).manifold
  letI := (capAtlasE (restrictedRadius C D hD)).charts
  haveI := (capAtlasE (restrictedRadius C D hD)).manifold
  letI := D.atlas
  haveI := D.manifold
  (ComplexManifold.glueDiffeomorph (E := E₃) (F := E₃) (end_open _) (attach_open _)
    (attach_overlap _) D.alpha (D.beta ∘ restrictedCanonicalComparison C hPC D hD)
    (eval_hgh C hPC D hD) (eval_alpha C D hD) (eval_beta C hPC D hD)
    D.parameterizations.1.injective
    (D.parameterizations.2.1.injective.comp (restrictedCanonicalComparison C hPC D hD).injective)
    (eval_cover C hPC D hD) (eval_meet C hPC D hD)).2

end Evaluation

def intrinsicEvaluation {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    IntrinsicAssembly (restrictedRadius C D hD) ≃ₜ closedCenter.Space 0 :=
  letI := D.atlas
  letI := (intrinsicAtlas (restrictedRadius C D hD)).charts
  (evalDiffeo C hPC D hD).toHomeomorph
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicEvaluation_bihol {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    Bihol (intrinsicAtlas (restrictedRadius C D hD)).charts D.atlas
      (intrinsicEvaluation C hPC D hD) := by
  letI := D.atlas
  letI := (intrinsicAtlas (restrictedRadius C D hD)).charts
  exact ⟨(evalDiffeo C hPC D hD).contMDiff, (evalDiffeo C hPC D hD).symm.contMDiff⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem intrinsicEvaluation_values {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) :
    (∀ o, intrinsicEvaluation C hPC D hD (_root_.Glue.inl _ _ o) = D.alpha o) ∧
    (∀ n, intrinsicEvaluation C hPC D hD (_root_.Glue.inr _ _ n) =
      D.beta (restrictedCanonicalComparison C hPC D hD n)) ∧
    D.centerProjection ∘ intrinsicEvaluation C hPC D hD =
      intrinsicProjection (restrictedRadius C D hD) := by
  have happ := evalDiffeo_apply C hPC D hD
  have hl : ∀ o, intrinsicEvaluation C hPC D hD (_root_.Glue.inl _ _ o) = D.alpha o := fun o =>
    (congrFun happ _).trans (_root_.Glue.lift_inl _ _ _ _)
  have hr : ∀ n, intrinsicEvaluation C hPC D hD (_root_.Glue.inr _ _ n) =
      D.beta (restrictedCanonicalComparison C hPC D hD n) := fun n =>
    (congrFun happ _).trans (_root_.Glue.lift_inr _ _ _ _)
  refine ⟨hl, hr, glue_ext (fun o => ?_) (fun n => ?_)⟩
  · rw [Function.comp_apply, hl]
    exact congrFun D.projection_equations.1 o
  · rw [Function.comp_apply, hr]
    exact (congrFun D.projection_equations.2 _).trans
      (congrFun (restrictedCanonicalComparison_projection C hPC D hD) n)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem selectedPunctureCompatible (c : ℂ) (hc : AdmissibleConstant c) :
    PunctureCompatible (initialComparison c hc).attachment.filling := by exact Center.Native.Complex.FixedCarrier.initialComparison_punctureCompatible c hc
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def selectedEvaluation :
    IntrinsicAssembly (restrictedRadius
      (initialComparison selectedParameter selectedParameter_admissible)
      selectedAnalyticCenterData
      (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible))) ≃ₜ
      closedCenter.Space 0 :=
    intrinsicEvaluation (initialComparison selectedParameter selectedParameter_admissible)
      (selectedPunctureCompatible selectedParameter selectedParameter_admissible)
      selectedAnalyticCenterData
      (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible))
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem selectedEvaluation_native :
    Bihol (intrinsicAtlas (restrictedRadius
      (initialComparison selectedParameter selectedParameter_admissible)
      selectedAnalyticCenterData
      (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible)))).charts
      nativeAnalyticRealization.chartedSpace selectedEvaluation ∧
    selectedAnalyticCenterData.centerProjection ∘ selectedEvaluation =
      intrinsicProjection (restrictedRadius
        (initialComparison selectedParameter selectedParameter_admissible)
        selectedAnalyticCenterData
        (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible))) :=
  ⟨intrinsicEvaluation_bihol _ _ _ _, (intrinsicEvaluation_values _ _ _ _).2.2⟩
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def generalSelectedEvaluation (R : AnalyticAssembly.Radius (analyticInput selectedParameter selectedParameter_admissible)) :
    AnalyticAssembly.Space R ≃ₜ closedCenter.Space 0 :=
  (generalAssemblyEvaluation R).trans ((intrinsicRadiusComparison (radiusOfGeneral R)
    (restrictedRadius (initialComparison selectedParameter selectedParameter_admissible)
      selectedAnalyticCenterData
      (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible)))).trans
        selectedEvaluation)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem generalSelectedEvaluation_native
    (R : AnalyticAssembly.Radius (analyticInput selectedParameter selectedParameter_admissible)) :
    Bihol (AnalyticAssembly.atlas R).charts nativeAnalyticRealization.chartedSpace (generalSelectedEvaluation R) ∧
    selectedAnalyticCenterData.centerProjection ∘ generalSelectedEvaluation R = AnalyticAssembly.projection R := by
  have hg := generalAssemblyEvaluation_values R
  obtain ⟨-, -, hgb, hgp⟩ := hg
  have hi := intrinsicRadiusComparison_values (radiusOfGeneral R)
    (restrictedRadius (initialComparison selectedParameter selectedParameter_admissible)
      selectedAnalyticCenterData
      (comparisonAnalyticCenterData_spec (initialComparison selectedParameter selectedParameter_admissible)))
  obtain ⟨hib, hip, -⟩ := hi
  obtain ⟨hsb, hsp⟩ := selectedEvaluation_native
  refine ⟨Bihol.trans _ _ _ hgb (Bihol.trans _ _ _ hib hsb), funext fun x => ?_⟩
  change selectedAnalyticCenterData.centerProjection (selectedEvaluation
    (intrinsicRadiusComparison _ _ (generalAssemblyEvaluation R x))) = _
  rw [← Function.comp_apply (f := selectedAnalyticCenterData.centerProjection), hsp,
    ← Function.comp_apply (f := intrinsicProjection _), hip, ← Function.comp_apply (f := intrinsicProjection _), hgp]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section LiteralProjection

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem cuspDisc_rep (z : UpperHalfPlane) (x : E 4) :
    cuspDisc (cuspExponential z) = (baseProjection (openCenterMk (z,x)) : CompactBase) := by
  rw [cuspExponential, cuspDisc_exp _ (cuspParameter_positive z)]
  have hz : cuspPt (cuspParameter z) (cuspParameter_positive z) = z := (cuspPt_eq_iff _ _ z).2 rfl
  rw [hz]
  rfl

/-- A point of the cusp end at radius `r` is the class of a point with cusp parameter of
imaginary part `1/r`. -/
private theorem cuspEnd_rep (q : Center.Native.MappingTorus × Center.Native.Collar) :
    ∃ (z : UpperHalfPlane) (x : E 4), openCenterMk (z,x) = toricCuspCap.cuspEnd q ∧
      (cuspParameter z).im = 1 / (q.2 : ℝ) := by
  obtain ⟨p, hp⟩ := Center.Native.cuspEndMk_surjective (1/2)
    ((Center.Native.cuspEndHomeo (1/2) halfPos).symm q)
  have hqeq : q = Center.Native.cuspEndHomeo (1/2) halfPos (Center.Native.cuspEndMk (1/2) p) := by
    rw [hp]; simp
  refine ⟨p.val.1, p.val.2, ?_, ?_⟩
  · rw [hqeq]
    exact (Center.Native.cuspEnd_cuspEndHomeo (1/2) halfPos p).symm
  · have h2 : (q.2 : ℝ) = (1/2:ℝ) / (Center.Native.cuspCoord p.val.1).im := by
      rw [hqeq]; rfl
    have he : (cuspParameter p.val.1).im = 2*(Center.Native.cuspCoord p.val.1).im := by
      simp [cuspParameter]
    rw [h2, he, one_div_div]
    ring

/-- `r ≠ exp (-2π/r)` for `0 < r`. -/
private theorem ne_exp_radius (r : ℝ) (hr : 0 < r) : r ≠ Real.exp (-2*Real.pi*(1/r)) := by
  intro heq
  have hprod : Real.exp (-2*Real.pi*(1/r)) * Real.exp (2*Real.pi*(1/r)) = 1 := by
    rw [← Real.exp_add, show -2*Real.pi*(1/r) + 2*Real.pi*(1/r) = 0 by ring, Real.exp_zero]
  rw [← heq] at hprod
  have hb := Real.add_one_le_exp (2*Real.pi*(1/r))
  have h1 : r * (2*Real.pi*(1/r) + 1) ≤ 1 := by
    calc r * (2*Real.pi*(1/r) + 1) ≤ r * Real.exp (2*Real.pi*(1/r)) :=
          mul_le_mul_of_nonneg_left hb hr.le
      _ = 1 := hprod
  have h2 : r * (2*Real.pi*(1/r) + 1) = 2*Real.pi + r := by field_simp
  rw [h2] at h1
  nlinarith [Real.pi_gt_three]

end LiteralProjection

theorem actualProjection_ne_literal {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) :
    D.centerProjection ≠ toricProjection 0 ∧
    ∀ n : smallCap D.radius, ToricCap.capHeight n.val ≠ 0 →
      D.centerProjection (smallInclusion D.radius n) ≠ toricProjection 0 (smallInclusion D.radius n) := by
  have hδe : D.radius < Real.exp (-2*Real.pi*1) := by
    have h := (restricted_log C D hD).2.1
    have hL : Real.log D.radius < 0 := Real.log_neg D.positive D.less_one
    rw [div_lt_iff_of_neg hL] at h
    exact (Real.log_lt_iff_lt_exp D.positive).1 (by linarith)
  have hnew : ∀ n : smallCap D.radius, ToricCap.capHeight n.val ≠ 0 →
      D.centerProjection (smallInclusion D.radius n) = cuspDisc (ToricCap.capHeight n.val) := by
    intro n hn
    have hD' := hD
    obtain ⟨-, -, -, j, -, -, -, hjH, -, hjp, -⟩ := hD'
    have hb : smallInclusion D.radius n = D.beta (D.H n) := by
      change _ = smallInclusion D.radius (D.H.symm (D.H n))
      rw [Homeomorph.symm_apply_apply]
    rw [hb, ← Function.comp_apply (f := D.centerProjection), D.projection_equations.2, hjp,
      Function.comp_apply]
    obtain ⟨hn', hjn⟩ := hjH n
    rw [hjn]
    obtain ⟨y, hy⟩ : ∃ y, C.comparison ⟨n.val, hn'⟩ = y := ⟨_, rfl⟩
    have hyh : (C.attachment.filling.height y).val = ToricCap.capHeight n.val := hy ▸ C.height _
    have hy0 : (C.attachment.filling.height y).val ≠ 0 := hyh ▸ hn
    rw [hy, ← hyh]
    obtain ⟨u, hu⟩ : ∃ u, C.attachment.map.symm ⟨y, hy0⟩ = u := ⟨_, rfl⟩
    have hyu : (C.attachment.map u).val = y := by rw [← hu, Homeomorph.apply_symm_apply]
    obtain ⟨z, x, hz, hzx⟩ := nativeEndOpen_exists_rep _ C.attachment.positive u
    obtain ⟨uv, huv⟩ := u
    simp only at hzx
    subst hzx
    have hheight : (C.attachment.filling.height y).val = cuspExponential z := by
      rw [← hyu, ← C.attachment.filling.punctured_over_disc, C.attachment.exponential z x hz,
        correctedCuspHeight_mk]
    rw [hheight, cuspDisc_rep z x, ← hyu]
    exact (C.attachment.over_base _).symm
  have hlit : ∀ n : smallCap D.radius, ToricCap.capHeight n.val ≠ 0 →
      ∃ z : UpperHalfPlane, toricProjection 0 (smallInclusion D.radius n) = cuspDisc (cuspExponential z) ∧
        (cuspParameter z).im = 1 / ‖ToricCap.capHeight n.val‖ := by
    intro n hn
    obtain ⟨-, -, -, -, -, -, -, -, -, hpo, -, -, hnorm⟩ := native_topology_projection
    have hr := (smallCover D.radius D.positive).2.2.2.2.2.1
    obtain ⟨q, rfl⟩ : n ∈ Set.range (smallCollar D.radius) := by rw [hr]; exact hn
    obtain ⟨z, x, hzx, hz⟩ := cuspEnd_rep q.val
    refine ⟨z, ?_, ?_⟩
    · have hinc : toricCuspCap.inclusion 0 (toricCuspCap.cuspEnd q.val) =
          smallInclusion D.radius (smallCollar D.radius q) :=
        ((smallCover D.radius D.positive).2.2.2.2.1 _ _).2 ⟨q, rfl, rfl⟩
      rw [← hinc, hpo, ← hzx, cuspDisc_rep z x]
    · rw [hz]
      exact congrArg (fun t : ℝ => 1 / t) (hnorm q.val).symm
  have key : ∀ n : smallCap D.radius, ToricCap.capHeight n.val ≠ 0 →
      D.centerProjection (smallInclusion D.radius n) ≠ toricProjection 0 (smallInclusion D.radius n) := by
    intro n hn h
    obtain ⟨z, hzl, hz⟩ := hlit n hn
    rw [hnew n hn, hzl] at h
    have hn1 : ‖ToricCap.capHeight n.val‖ < D.radius := n.property
    have hpos : 0 < ‖ToricCap.capHeight n.val‖ := norm_pos_iff.mpr hn
    have hnz : ‖cuspExponential z‖ = Real.exp (-2*Real.pi*(1/‖ToricCap.capHeight n.val‖)) := by
      rw [cuspExponential, cuspExp_norm, hz]
    have hm1 : ‖cuspExponential z‖ < Real.exp (-2*Real.pi*1) := by
      rw [hnz]
      apply Real.exp_lt_exp.mpr
      have h1 : 1 < 1 / ‖ToricCap.capHeight n.val‖ := by
        rw [lt_one_div one_pos hpos]
        simpa using hn1.trans D.less_one
      nlinarith [Real.pi_pos]
    have heq := cuspDisc_injOn (by rw [Metric.mem_ball, dist_zero_right]; exact hn1.trans hδe)
      (by rw [Metric.mem_ball, dist_zero_right]; exact hm1) h
    exact ne_exp_radius _ hpos (by rw [← hnz, heq])
  refine ⟨fun h => ?_, key⟩
  let m : Center.Native.MappingTorus := Quotient.mk'' (0, 0)
  have hhalf : D.radius / 2 < D.radius := by linarith [D.positive]
  let q : smallOverlap D.radius :=
    ⟨(m, ⟨D.radius / 2, by linarith [D.positive], by linarith [D.less_one]⟩), hhalf⟩
  have hq : ToricCap.capHeight (smallCollar D.radius q).val ≠ 0 := by
    have hr := (smallCover D.radius D.positive).2.2.2.2.2.1
    have : smallCollar D.radius q ∈ Set.range (smallCollar D.radius) := ⟨q, rfl⟩
    rw [hr] at this
    exact this
  exact key _ hq (by rw [h])
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def evaluationFromCommonRadius {c : ℂ} {hc : AdmissibleConstant c}
    (C : NativeFilledComparison c hc) (hPC : PunctureCompatible C.attachment.filling)
    (D : AnalyticCenterData) (hD : RestrictedComparisonSpec C D)
    (R : CanonicalRadius c hc) (hR : R.radius ≤ (restrictedRadius C D hD).radius) :
    IntrinsicAssembly R ≃ₜ closedCenter.Space 0 :=
    (intrinsicShrinking (restrictedRadius C D hD) R hR).trans (intrinsicEvaluation C hPC D hD)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def compatibleComparison {c : ℂ} {hc : AdmissibleConstant c}
    (C C' : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (hPC' : PunctureCompatible C'.attachment.filling)
    (D D' : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) (hD' : RestrictedComparisonSpec C' D')
    (R : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius)
    (hR' : R.radius ≤ (restrictedRadius C' D' hD').radius) :
    closedCenter.Space 0 ≃ₜ closedCenter.Space 0 :=
    (evaluationFromCommonRadius C hPC D hD R hR).symm.trans
      (evaluationFromCommonRadius C' hPC' D' hD' R hR')
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology

section Compatible

variable {c : ℂ} {hc : AdmissibleConstant c}

private theorem evalFrom_bihol (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (R : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius) :
    Bihol (intrinsicAtlas R).charts D.atlas (evaluationFromCommonRadius C hPC D hD R hR) :=
  Bihol.trans _ _ _ (intrinsicShrinking_values _ R hR).1 (intrinsicEvaluation_bihol C hPC D hD)

private theorem evalFrom_projection (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (R : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius) :
    D.centerProjection ∘ evaluationFromCommonRadius C hPC D hD R hR = intrinsicProjection R := by
  funext x
  change D.centerProjection (intrinsicEvaluation C hPC D hD (intrinsicShrinking _ R hR x)) = _
  rw [← Function.comp_apply (f := D.centerProjection), (intrinsicEvaluation_values C hPC D hD).2.2,
    ← Function.comp_apply (f := intrinsicProjection _), (intrinsicShrinking_values _ R hR).2.2]

private theorem evalFrom_shrink (C : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (D : AnalyticCenterData)
    (hD : RestrictedComparisonSpec C D) (R T : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius) (hTR : T.radius ≤ R.radius)
    (hT : T.radius ≤ (restrictedRadius C D hD).radius) :
    evaluationFromCommonRadius C hPC D hD T hT =
      (intrinsicShrinking R T hTR).trans (evaluationFromCommonRadius C hPC D hD R hR) := by
  apply Homeomorph.ext
  intro x
  have h := congrArg (fun e : IntrinsicAssembly T ≃ₜ IntrinsicAssembly (restrictedRadius C D hD) => e x)
    (intrinsicShrinking_coherence (restrictedRadius C D hD) R T hR hTR).1
  simp only [Homeomorph.trans_apply] at h
  simp only [evaluationFromCommonRadius, Homeomorph.trans_apply]
  rw [h]

private theorem compatible_shrink (C C' : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (hPC' : PunctureCompatible C'.attachment.filling)
    (D D' : AnalyticCenterData) (hD : RestrictedComparisonSpec C D)
    (hD' : RestrictedComparisonSpec C' D') (R T : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius)
    (hR' : R.radius ≤ (restrictedRadius C' D' hD').radius) (hTR : T.radius ≤ R.radius)
    (hT : T.radius ≤ (restrictedRadius C D hD).radius)
    (hT' : T.radius ≤ (restrictedRadius C' D' hD').radius) :
    compatibleComparison C C' hPC hPC' D D' hD hD' T hT hT' =
      compatibleComparison C C' hPC hPC' D D' hD hD' R hR hR' := by
  apply Homeomorph.ext
  intro x
  simp only [compatibleComparison, Homeomorph.trans_apply,
    evalFrom_shrink C hPC D hD R T hR hTR hT, evalFrom_shrink C' hPC' D' hD' R T hR' hTR hT',
    Homeomorph.symm_trans_apply, Homeomorph.apply_symm_apply]

end Compatible

theorem compatibleComparison_properties {c : ℂ} {hc : AdmissibleConstant c}
    (C C' : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (hPC' : PunctureCompatible C'.attachment.filling)
    (D D' : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) (hD' : RestrictedComparisonSpec C' D')
    (R : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius)
    (hR' : R.radius ≤ (restrictedRadius C' D' hD').radius) :
    Bihol D.atlas D'.atlas (compatibleComparison C C' hPC hPC' D D' hD hD' R hR hR') ∧
    D'.centerProjection ∘ compatibleComparison C C' hPC hPC' D D' hD hD' R hR hR' = D.centerProjection := by
  refine ⟨Bihol.trans _ _ _ (Bihol.symm _ _ (evalFrom_bihol C hPC D hD R hR))
    (evalFrom_bihol C' hPC' D' hD' R hR'), funext fun x => ?_⟩
  change D'.centerProjection (evaluationFromCommonRadius C' hPC' D' hD' R hR'
    ((evaluationFromCommonRadius C hPC D hD R hR).symm x)) = D.centerProjection x
  rw [← Function.comp_apply (f := D'.centerProjection), evalFrom_projection C' hPC' D' hD' R hR',
    ← evalFrom_projection C hPC D hD R hR, Function.comp_apply, Homeomorph.apply_symm_apply]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem compatibleComparison_composition {c : ℂ} {hc : AdmissibleConstant c}
    (C₁ C₂ C₃ : NativeFilledComparison c hc)
    (p₁ : PunctureCompatible C₁.attachment.filling)
    (p₂ : PunctureCompatible C₂.attachment.filling)
    (p₃ : PunctureCompatible C₃.attachment.filling)
    (D₁ D₂ D₃ : AnalyticCenterData)
    (d₁ : RestrictedComparisonSpec C₁ D₁) (d₂ : RestrictedComparisonSpec C₂ D₂)
    (d₃ : RestrictedComparisonSpec C₃ D₃) (R : CanonicalRadius c hc)
    (h₁ : R.radius ≤ (restrictedRadius C₁ D₁ d₁).radius)
    (h₂ : R.radius ≤ (restrictedRadius C₂ D₂ d₂).radius)
    (h₃ : R.radius ≤ (restrictedRadius C₃ D₃ d₃).radius) :
    (compatibleComparison C₁ C₂ p₁ p₂ D₁ D₂ d₁ d₂ R h₁ h₂).trans
      (compatibleComparison C₂ C₃ p₂ p₃ D₂ D₃ d₂ d₃ R h₂ h₃) =
      compatibleComparison C₁ C₃ p₁ p₃ D₁ D₃ d₁ d₃ R h₁ h₃ ∧
    compatibleComparison C₁ C₁ p₁ p₁ D₁ D₁ d₁ d₁ R h₁ h₁ = Homeomorph.refl _ := by
  refine ⟨Homeomorph.ext fun x => ?_, Homeomorph.ext fun x => ?_⟩
  · simp only [compatibleComparison, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  · simp only [compatibleComparison, Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
      Homeomorph.refl_apply, id]
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
def commonRadius {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc) :
    CanonicalRadius c hc :=
  have hpos : 0 < min R.radius S.radius / 2 := by
    have := R.positive; have := S.positive; positivity
  have hle : min R.radius S.radius / 2 ≤ R.radius :=
    (half_le_self (lt_min R.positive S.positive).le).trans (min_le_left _ _)
  { radius := min R.radius S.radius / 2
    positive := hpos
    smaller := hle.trans_lt R.smaller
    less_one := hle.trans_lt R.less_one
    physical_small := by
      have hR := R.physical_small
      have hLR : Real.log R.radius < 0 := Real.log_neg R.positive R.less_one
      rw [div_lt_iff_of_neg hLR] at hR
      have hlog : Real.log (min R.radius S.radius / 2) ≤ Real.log R.radius := Real.log_le_log hpos hle
      have hL : Real.log (min R.radius S.radius / 2) < 0 := by linarith
      rw [div_lt_iff_of_neg hL]
      linarith
    free := free_restrict R.radius _ R.smaller.le _ hle R.free
    proper := proper_restrict R.radius _ R.smaller.le _ hle R.proper }
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem commonRadius_value {c : ℂ} {hc : AdmissibleConstant c} (R S : CanonicalRadius c hc) :
    (commonRadius R S).radius = min R.radius S.radius / 2 := rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open Center.Native.Complex.FixedCarrier
open MarkedLatticeExtension MarkedRealization
attribute [local instance] C5CorrectedFilling.topology
theorem compatibleComparison_radius_independent {c : ℂ} {hc : AdmissibleConstant c}
    (C C' : NativeFilledComparison c hc)
    (hPC : PunctureCompatible C.attachment.filling) (hPC' : PunctureCompatible C'.attachment.filling)
    (D D' : AnalyticCenterData) (hD : RestrictedComparisonSpec C D) (hD' : RestrictedComparisonSpec C' D')
    (R S : CanonicalRadius c hc)
    (hR : R.radius ≤ (restrictedRadius C D hD).radius)
    (hR' : R.radius ≤ (restrictedRadius C' D' hD').radius)
    (hS : S.radius ≤ (restrictedRadius C D hD).radius)
    (hS' : S.radius ≤ (restrictedRadius C' D' hD').radius) :
    compatibleComparison C C' hPC hPC' D D' hD hD' R hR hR' =
      compatibleComparison C C' hPC hPC' D D' hD hD' S hS hS' := by
  have hTR : (commonRadius R S).radius ≤ R.radius := by
    rw [commonRadius_value]
    exact (half_le_self (lt_min R.positive S.positive).le).trans (min_le_left _ _)
  have hTS : (commonRadius R S).radius ≤ S.radius := by
    rw [commonRadius_value]
    exact (half_le_self (lt_min R.positive S.positive).le).trans (min_le_right _ _)
  rw [← compatible_shrink C C' hPC hPC' D D' hD hD' R (commonRadius R S) hR hR' hTR
      (hTR.trans hR) (hTR.trans hR'),
    ← compatible_shrink C C' hPC hPC' D D' hD hD' S (commonRadius R S) hS hS' hTS
      (hTR.trans hR) (hTR.trans hR')]
end Native
end RealizationFunctor
