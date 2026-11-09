/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspAttachment
import Lib.Geometry.Complex.Toric.Quotient

/-!
# The native cap at a radius

For a radius `r` below the radius of the native cusp period data, the native cap
(`RealizationFunctor.Native.RadiusCap`) is the orbit space of the toric tube of height radius
`r` under the native corrected action. The height descends to it, and when the action is free and
properly discontinuous it carries the quotient complex structure, for which the orbit map is a
holomorphic local diffeomorphism. The nonvanishing-height part of the cap is the part of norm
`< r` of the corrected cusp quotient (`radiusCapPuncture`): positive-height points of the tube are
dense-torus points, on which the native action is the cusp toric action.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor


namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
abbrev RadiusCap {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) :=
  letI := nativeFilledToricAction c hc r hr
  QuotientGeometry.Space (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
theorem radiusHeight_invariant {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) :
  letI := nativeFilledToricAction c hc r hr
  ∀ (g : Multiplicative (Fin 2 → ℤ)) (x : ToricTube nativeSmoothFan nativeFanHeightOne r),
    toricHeight nativeSmoothFan nativeFanHeightOne (g • x).val =
      toricHeight nativeSmoothFan nativeFanHeightOne x.val := by
  intro g x
  exact (correctedToricAction_laws nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
    (nativeRestrictedUnits c hc r hr) g.toAdd 0 x).2.2.2
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
def radiusCapHeight {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) : RadiusCap r hr → ℂ :=
  letI := nativeFilledToricAction c hc r hr
  QuotientGeometry.height (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
    toricHeight nativeSmoothFan nativeFanHeightOne x.val) (radiusHeight_invariant r hr)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
def radiusCapAtlas {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) (hf : letI := nativeFilledToricAction c hc r hr
      IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r))
    (hp : letI := nativeFilledToricAction c hc r hr
      ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r)) : Atlas (Fin 3 → ℂ) (RadiusCap r hr) :=
  letI := nativeFilledToricAction c hc r hr
  letI := hf
  letI := hp
  letI : T2Space (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    have := (toricFan_hausdorff_secondCountable nativeSmoothFan).1
    exact inferInstanceAs (T2Space {x : ToricFanSpace nativeSmoothFan // _})
  letI : SecondCountableTopology (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    have := (toricFan_hausdorff_secondCountable nativeSmoothFan).2
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : LocallyCompactSpace (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
    exact ChartedSpace.locallyCompactSpace (Fin 3 → ℂ) _
  letI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
    (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    exact ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) g.toAdd).continuous⟩
  QuotientGeometry.atlas (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r) (by
    intro g
    exact (correctedToricAction_biholomorphic nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) g.toAdd).1)
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
theorem radiusCapAtlas_local {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) (hf : letI := nativeFilledToricAction c hc r hr
      IsCancelSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r))
    (hp : letI := nativeFilledToricAction c hc r hr
      ProperlyDiscontinuousSMul (Multiplicative (Fin 2 → ℤ)) (ToricTube nativeSmoothFan nativeFanHeightOne r)) :
    letI := nativeFilledToricAction c hc r hr
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
    letI := (radiusCapAtlas r hr hf hp).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1
      (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r => (Quotient.mk _ x : RadiusCap r hr)) := by
  letI := nativeFilledToricAction c hc r hr
  letI : T2Space (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    have := (toricFan_hausdorff_secondCountable nativeSmoothFan).1
    exact inferInstanceAs (T2Space {x : ToricFanSpace nativeSmoothFan // _})
  letI : SecondCountableTopology (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    have := (toricFan_hausdorff_secondCountable nativeSmoothFan).2
    exact Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : LocallyCompactSpace (ToricTube nativeSmoothFan nativeFanHeightOne r) := by
    letI := (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r).charts
    exact ChartedSpace.locallyCompactSpace (Fin 3 → ℂ) _
  letI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
    (ToricTube nativeSmoothFan nativeFanHeightOne r) :=
    ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) g.toAdd).continuous⟩
  letI := hf
  letI := hp
  exact QuotientGeometry.atlas_local
    (toricTubeAtlas nativeSmoothFan nativeFanHeightOne r) _
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology

section Puncture

variable {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
  (hr : r ≤ (nativeCuspPeriodData c hc).radius) (h0 : 0 < r)

private theorem tubeHeight_continuous :
    Continuous (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
      toricHeight nativeSmoothFan nativeFanHeightOne x.val) := by
  letI := (toricFanAtlas nativeSmoothFan).charts
  exact (toricHeight_holomorphic nativeSmoothFan nativeFanHeightOne).continuous.comp
    continuous_subtype_val

/-- The inclusion of the smaller punctured toric domain. -/
private def toricInclusion (t : ToricOpen 2 r) : ToricOpen 2 (nativeCuspPeriodData c hc).radius :=
  ⟨t.val, ⟨t.property.1, t.property.2.1, t.property.2.2.trans_le hr⟩⟩

private theorem toricInclusion_injective :
    Function.Injective (toricInclusion (c := c) (hc := hc) r hr) :=
  fun _ _ h => Subtype.ext (by have h' := congrArg Subtype.val h; exact h')

/-- The native restricted action is the corrected action of the native correction. -/
private theorem native_action_eq :
    nativeFilledToricAction c hc r hr =
      correctedAction nativePeriodicFan (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r
        (show r ≤ r from le_rfl) := by
  apply MulAction.ext
  funext g p
  change correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears
    r (nativeRestrictedUnits c hc r hr) g.toAdd p =
    correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears
    r (correctionUnits (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r le_rfl) g.toAdd p
  have hv : (nativeRestrictedUnits c hc r hr).value =
      (correctionUnits (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r le_rfl).value := by
    funext ell q j
    change cuspUnit (nativeCuspPeriodData c hc) ell q j =
      Complex.exp (2*Real.pi*Complex.I*(((1:ℝ):ℂ) • nativeToricCorrection c q).mulVec
        (fun i => (ell i:ℂ)) j)
    rw [cuspUnit, nativeToricCorrection, Complex.ofReal_one, one_smul, Matrix.neg_mulVec]
    congr 1
    change _ = 2*Real.pi*Complex.I*-((nativeCuspPeriodData c hc).correction q).mulVec _ j
    ring
  have hU : nativeRestrictedUnits c hc r hr =
      correctionUnits (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r le_rfl := by
    cases h1 : nativeRestrictedUnits c hc r hr
    cases h2 : correctionUnits (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r le_rfl
    rw [h1, h2] at hv
    simp only at hv
    subst hv
    rfl
  rw [hU]

include h0 in
/-- On dense-torus points the native action is the cusp toric action. -/
private theorem dense_smul (g : Multiplicative (Fin 2 → ℤ)) (t : ToricOpen 2 r) :
    ∃ t' : ToricOpen 2 r,
      (letI := nativeFilledToricAction c hc r hr;
        g • @id (ToricTube nativeSmoothFan nativeFanHeightOne r) (denseTorusPoint nativePeriodicFan r t)) =
        denseTorusPoint nativePeriodicFan r t' ∧
      toricInclusion r hr t' =
        (letI := cuspToricAction (nativeCuspPeriodData c hc); g • toricInclusion r hr t) := by
  have he := native_action_eq r hr h0
  have hf := correctedAction_dense_formula nativePeriodicFan
    (scaledCorrection (nativeCorrection c hc r h0 hr) 1) r le_rfl g.toAdd t
  rw [← he] at hf
  refine ⟨_, hf, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · funext j
      change t.val.1 j * t.val.2 ^ (B₀.mulVec g.toAdd j) *
          Complex.exp (2*Real.pi*Complex.I*(((1:ℝ):ℂ) • nativeToricCorrection c t.val.2).mulVec
            (fun i => (g.toAdd i:ℂ)) j) =
        t.val.1 j * t.val.2 ^ ((nativeCuspPeriodData c hc).monodromy.mulVec g.toAdd j) *
          cuspUnit (nativeCuspPeriodData c hc) g.toAdd t.val.2 j
      rw [cuspUnit, nativeToricCorrection, Complex.ofReal_one, one_smul, Matrix.neg_mulVec]
      congr 2
      change 2*Real.pi*Complex.I*-((nativeCuspPeriodData c hc).correction t.val.2).mulVec _ j = _
      ring
    · rfl

/-- The dense-torus parametrization of the positive-height part of the tube. -/
private def denseHomeomorph :
    ToricOpen 2 r ≃ₜ {x : ToricTube nativeSmoothFan nativeFanHeightOne r //
      toricHeight nativeSmoothFan nativeFanHeightOne x.val ≠ 0} := by
  let f : ToricOpen 2 r → {x : ToricTube nativeSmoothFan nativeFanHeightOne r //
      toricHeight nativeSmoothFan nativeFanHeightOne x.val ≠ 0} := fun t =>
    ⟨denseTorusPoint nativePeriodicFan r t, by
      have := toricHeight_dense nativePeriodicFan t
      change toricHeight nativePeriodicFan.fan nativePeriodicFan.heightOne _ ≠ 0
      rw [this]
      exact norm_pos_iff.mp t.property.2.1⟩
  letI := (toricTubeAtlas nativePeriodicFan.fan nativePeriodicFan.heightOne r).charts
  have hloc : IsLocalDiffeomorph 𝓘(ℂ,(Fin 2 → ℂ) × ℂ) 𝓘(ℂ,Fin (2+1) → ℂ) 1
      (denseTorusPoint nativePeriodicFan r) :=
    denseTorusPoint_localBiholomorphic nativePeriodicFan r
  have hcont : Continuous f := (IsLocalDiffeomorph.contMDiff hloc).continuous.subtype_mk _
  have hopen : IsOpenMap f := by
    intro U hU
    have himg : f '' U = Subtype.val ⁻¹' (denseTorusPoint nativePeriodicFan r '' U) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, hx⟩
        exact ⟨t, ht, Subtype.ext hx⟩
    rw [himg]
    exact (IsLocalDiffeomorph.isOpenMap hloc U hU).preimage continuous_subtype_val
  have hbij : Function.Bijective f := by
    refine ⟨fun t t' h => dense_injective nativePeriodicFan r (congrArg Subtype.val h), ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := exists_dense nativePeriodicFan x hx
    exact ⟨t, Subtype.ext ht⟩
  exact (Equiv.ofBijective f hbij).toHomeomorphOfContinuousOpen hcont hopen

private theorem denseHomeomorph_val (t : ToricOpen 2 r) :
    (denseHomeomorph r t).val = denseTorusPoint nativePeriodicFan r t := rfl

/-- The class in the corrected cusp quotient of a positive-height point of the tube. -/
private def punctureClass (x : {x : ToricTube nativeSmoothFan nativeFanHeightOne r //
      toricHeight nativeSmoothFan nativeFanHeightOne x.val ≠ 0}) :
    {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < r} :=
  ⟨cuspToricMk (nativeCuspPeriodData c hc) (toricInclusion r hr ((denseHomeomorph r).symm x)),
    ((denseHomeomorph r).symm x).property.2.2⟩

private theorem punctureClass_continuous : Continuous (punctureClass (c := c) (hc := hc) r hr) := by
  have hmk : Continuous (cuspToricMk (nativeCuspPeriodData c hc)) := by
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    exact continuous_quot_mk
  have hincl : Continuous (toricInclusion (c := c) (hc := hc) r hr) :=
    continuous_subtype_val.subtype_mk _
  exact (hmk.comp (hincl.comp (denseHomeomorph r).symm.continuous)).subtype_mk _

private theorem punctureClass_open : IsOpenMap (punctureClass (c := c) (hc := hc) r hr) := by
  have hmk : IsOpenMap (cuspToricMk (nativeCuspPeriodData c hc)) := by
    let _ := (cuspToricAtlas (nativeCuspPeriodData c hc)).charts
    exact (cuspToricMk_localBiholomorphic (nativeCuspPeriodData c hc)).isOpenMap
  have hincl : IsOpenMap (toricInclusion (c := c) (hc := hc) r hr) := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := hU
    have hW : IsOpen ((toricOpenSet 2 r : Set ((Fin 2 → ℂ) × ℂ)) ∩ V) :=
      (toricOpenSet 2 r).isOpen.inter hV
    refine ⟨_, hW, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨hy, hyV⟩
      exact ⟨⟨y.val, hy⟩, hyV, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.property, ht⟩
  intro U hU
  have h := hmk _ (hincl _ ((denseHomeomorph r).symm.isOpenMap U hU))
  refine ⟨_, h, ?_⟩
  ext q
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨t, ⟨s, ⟨x, hx, rfl⟩, rfl⟩, hq⟩
    exact ⟨x, hx, Subtype.ext hq⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

private theorem punctureClass_surjective :
    Function.Surjective (punctureClass (c := c) (hc := hc) r hr) := by
  rintro ⟨q, hq⟩
  letI := cuspToricAction (nativeCuspPeriodData c hc)
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
  let t : ToricOpen 2 r := ⟨p.val, ⟨p.property.1, p.property.2.1, hq⟩⟩
  refine ⟨denseHomeomorph r t, Subtype.ext ?_⟩
  change cuspToricMk _ (toricInclusion r hr ((denseHomeomorph r).symm (denseHomeomorph r t))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

include h0 in
private theorem punctureClass_fibres
    (x y : {x : ToricTube nativeSmoothFan nativeFanHeightOne r //
      toricHeight nativeSmoothFan nativeFanHeightOne x.val ≠ 0}) :
    punctureClass (c := c) (hc := hc) r hr x = punctureClass r hr y ↔
      ∃ g : Multiplicative (Fin 2 → ℤ),
        y = (letI := nativeFilledToricAction c hc r hr
          letI := QuotientGeometry.puncturedAction (G := Multiplicative (Fin 2 → ℤ))
            (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
              toricHeight nativeSmoothFan nativeFanHeightOne x.val) (radiusHeight_invariant r hr)
          g • x) := by
  obtain ⟨a, rfl⟩ := (denseHomeomorph r).surjective x
  obtain ⟨b, rfl⟩ := (denseHomeomorph r).surjective y
  have hx : punctureClass (c := c) (hc := hc) r hr (denseHomeomorph r a) =
      ⟨cuspToricMk _ (toricInclusion r hr a), a.property.2.2⟩ := by
    unfold punctureClass
    simp only [Homeomorph.symm_apply_apply]
  have hy : punctureClass (c := c) (hc := hc) r hr (denseHomeomorph r b) =
      ⟨cuspToricMk _ (toricInclusion r hr b), b.property.2.2⟩ := by
    unfold punctureClass
    simp only [Homeomorph.symm_apply_apply]
  rw [hx, hy]
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    change Quotient.mk _ _ = Quotient.mk _ _ at h'
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h'.symm))
    obtain ⟨t', ht', hti⟩ := dense_smul r hr h0 g a
    refine ⟨g, Subtype.ext ?_⟩
    change denseTorusPoint nativePeriodicFan r b =
      (letI := nativeFilledToricAction c hc r hr;
        g • @id (ToricTube nativeSmoothFan nativeFanHeightOne r) (denseTorusPoint nativePeriodicFan r a))
    rw [ht']
    congr 1
    exact toricInclusion_injective r hr (hti.trans hg).symm
  · rintro ⟨g, hg⟩
    obtain ⟨t', ht', hti⟩ := dense_smul r hr h0 g a
    have hb : b = t' := by
      apply dense_injective nativePeriodicFan r
      have := congrArg Subtype.val hg
      rw [denseHomeomorph_val] at this
      rw [this]
      exact ht'
    subst hb
    apply Subtype.ext
    letI := cuspToricAction (nativeCuspPeriodData c hc)
    change Quotient.mk _ _ = Quotient.mk _ _
    rw [hti]
    exact (Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g, rfl⟩))).symm

end Puncture

end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
def radiusCapPuncture {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) (h0 : 0 < r) :
    {x : RadiusCap r hr // radiusCapHeight r hr x ≠ 0} ≃ₜ
      {q : CuspToricQuotient (nativeCuspPeriodData c hc) // ‖correctedCuspHeight hc q‖ < r} :=
  letI := nativeFilledToricAction c hc r hr
  letI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
    (ToricTube nativeSmoothFan nativeFanHeightOne r) :=
    ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) g.toAdd).continuous⟩
  letI := QuotientGeometry.puncturedAction (G := Multiplicative (Fin 2 → ℤ))
    (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
      toricHeight nativeSmoothFan nativeFanHeightOne x.val) (radiusHeight_invariant r hr)
  letI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
      {x : ToricTube nativeSmoothFan nativeFanHeightOne r //
        toricHeight nativeSmoothFan nativeFanHeightOne x.val ≠ 0} :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  (QuotientGeometry.punctureQuotient _ (tubeHeight_continuous r) (radiusHeight_invariant r hr)).symm.trans
    (ComplexManifold.orbitHomeomorph (G := Multiplicative (Fin 2 → ℤ)) (punctureClass r hr)
      (punctureClass_continuous r hr) (punctureClass_open r hr) (punctureClass_surjective r hr)
      (punctureClass_fibres r hr h0))
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
theorem radiusCapHeight_mk {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) :
    letI := nativeFilledToricAction c hc r hr
    ∀ x : ToricTube nativeSmoothFan nativeFanHeightOne r,
      radiusCapHeight r hr (Quotient.mk _ x) = toricHeight nativeSmoothFan nativeFanHeightOne x.val := by
  intro x
  rfl
end Native

namespace Native
open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
attribute [local instance] C5CorrectedFilling.topology
theorem radiusCapPuncture_mk {c : ℂ} {hc : AdmissibleConstant c} (r : ℝ)
    (hr : r ≤ (nativeCuspPeriodData c hc).radius) (h0 : 0 < r) (t : ToricOpen 2 r) :
    letI := nativeFilledToricAction c hc r hr
    ∀ ht : radiusCapHeight r hr (Quotient.mk _ (denseTorusPoint nativePeriodicFan r t)) ≠ 0,
      (radiusCapPuncture r hr h0 ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan r t),ht⟩).val =
        cuspToricMk (nativeCuspPeriodData c hc)
          ⟨t.val,⟨t.property.1,t.property.2.1,t.property.2.2.trans_le hr⟩⟩ := by
  intro ht
  letI := nativeFilledToricAction c hc r hr
  letI : ContinuousConstSMul (Multiplicative (Fin 2 → ℤ))
    (ToricTube nativeSmoothFan nativeFanHeightOne r) :=
    ⟨fun g => (correctedToricAction nativeSmoothFan nativeFanHeightOne B₀ nativeFanShears r
      (nativeRestrictedUnits c hc r hr) g.toAdd).continuous⟩
  letI := QuotientGeometry.puncturedAction (G := Multiplicative (Fin 2 → ℤ))
    (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
      toricHeight nativeSmoothFan nativeFanHeightOne x.val) (radiusHeight_invariant r hr)
  have hq : (QuotientGeometry.punctureQuotient (G := Multiplicative (Fin 2 → ℤ))
      (fun x : ToricTube nativeSmoothFan nativeFanHeightOne r =>
        toricHeight nativeSmoothFan nativeFanHeightOne x.val) (tubeHeight_continuous r)
        (radiusHeight_invariant r hr)).symm
        ⟨Quotient.mk _ (denseTorusPoint nativePeriodicFan r t), ht⟩ =
      Quotient.mk _ (denseHomeomorph r t) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext rfl
  have key := congrArg (fun y => (ComplexManifold.orbitHomeomorph (G := Multiplicative (Fin 2 → ℤ))
    (punctureClass r hr) (punctureClass_continuous r hr) (punctureClass_open r hr)
    (punctureClass_surjective r hr) (punctureClass_fibres r hr h0) y).val) hq
  refine key.trans ?_
  change cuspToricMk (nativeCuspPeriodData c hc)
    (toricInclusion r hr ((denseHomeomorph r).symm (denseHomeomorph r t))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl
end Native
end RealizationFunctor
