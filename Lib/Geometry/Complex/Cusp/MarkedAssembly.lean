/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.Assembly
import Lib.Geometry.Complex.Cusp.MarkedAttachment
import Lib.Geometry.Complex.Cusp.MarkedCap
import Lib.Geometry.Complex.Cusp.MarkedGerm
import Lib.Geometry.Complex.Cusp.MarkedInput
import Lib.Geometry.Complex.Cusp.MarkedOpen
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.GroupTheory.AffineLatticeExtension.Classification
import Lib.Topology.Covering.AffineRealization
import Lib.Topology.Gluing.CompactCompletion
import Lib.Geometry.Complex.Toric.Quotient
import Lib.Geometry.Complex.Cusp.BlockSignReindex

/-!
# The analytic assembly of a marked cusp datum

The open piece of an analytic input and the cap of a filling radius are glued along the
attachment of the end to the punctured cap (`RealizationFunctor.AnalyticAssembly.completion`):
both project to the compact base, the cap through its height and the disc of the cusp chart, and
these projections agree on the end. The inner cap sublevels are compact since the height is
proper, the truncations of the open piece are compact since the projection of the open piece is
proper away from the cusp point, and the graph of the attachment is closed. The glued space
(`Space`) is a compact complex threefold with a holomorphic projection to the base
(`assembly_properties`).

Isomorphisms of analytic inputs (`Iso`) act on the open piece, the caps and the ends, compatibly
with the attachment, hence on the assemblies (`map`), functorially. Shrinking the radius gives
biholomorphic assemblies (`shrink`), compatibly with the maps. Two inputs with the same period
germ have biholomorphic assemblies over the base, fixing the open piece and the small caps
(`germComparison`), and such a comparison is unique (`germComparison_unique`).
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Generic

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

private theorem glue_isLocalDiffeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {A X Y Z : Type*} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace F Z] {e : A → X} {j : A → Y}
    (cG : ChartedSpace F (_root_.Glue e j)) (Φ : _root_.Glue e j → Z)
    (hl : letI := cG; IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (_root_.Glue.inl e j))
    (hr : letI := cG; IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (_root_.Glue.inr e j))
    (h1 : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (Φ ∘ _root_.Glue.inl e j))
    (h2 : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (Φ ∘ _root_.Glue.inr e j)) :
    letI := cG; IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,F) 1 Φ := by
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

section Basics

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B}

private theorem openProjection_continuous'' (P : Input D base) : Continuous (openProjection P) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  letI := base.coverAtlas.charts
  letI := base.compactAtlas.charts
  exact continuous_quot_lift _ ((base.projection_holomorphic.continuous).comp continuous_fst)

private theorem openProjection_ne (P : Input D base) (x : Open P) :
    openProjection P x ≠ base.cuspPoint := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  induction x using Quotient.inductionOn with
  | h p =>
    have : base.projection p.1 ∈ Set.range base.projection := ⟨p.1, rfl⟩
    rw [base.range_projection] at this
    exact this

/-- The radius of a filling is below the radius of the cusp chart. -/
private theorem radius_lt_disc' {P : Input D base} (R : Radius P) :
    R.value < Real.exp (-2*Real.pi*base.height) := by
  have h1 := lt_of_le_of_lt P.cusp_smaller R.cusp_small
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [← Real.exp_log R.positive]
  exact Real.exp_lt_exp.mpr (by nlinarith)

private theorem disc_injOn : Set.InjOn base.disc (Metric.ball 0 (Real.exp (-2*Real.pi*base.height))) := by
  intro p hp q hq h
  have := base.disc_open.injective (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h
  exact congrArg Subtype.val this

private theorem disc_image_open {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ Metric.ball 0 (Real.exp (-2*Real.pi*base.height))) : IsOpen (base.disc '' U) := by
  have himg : base.disc '' U =
      (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*base.height)) => base.disc q.val) ''
        (Subtype.val ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hsub hq⟩, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, hq, rfl⟩
  rw [himg]
  exact base.disc_open.isOpenMap _ (hU.preimage continuous_subtype_val)

private theorem disc_continuousOn :
    ContinuousOn base.disc (Metric.ball 0 (Real.exp (-2*Real.pi*base.height))) := by
  rw [continuousOn_iff_continuous_restrict]
  exact base.disc_open.continuous

end Basics

end AnalyticAssembly


namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def capProjection {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : Cap R → B := base.disc ∘ capHeight R
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem projections_overlap {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (a : endOpen R) :
    openProjection P a.val = capProjection R (attachment R a).val := by
  obtain ⟨⟨ζ, v⟩, rfl⟩ := endMk_surjective R a
  change openProjection P (endMk R ζ v).val = base.disc (capHeight R (attachment R (endMk R ζ v)).val)
  rw [endMk_val, openProjection_mk, base.cusp_projection, attachment_exponential]
  congr 1
  change Complex.exp _ = toricHeight D.fan.fan D.fan.heightOne (denseTorusPoint D.fan R.value _).val
  exact (toricHeight_dense D.fan (cuspExpPoint (periods R)
    (ζ, P.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D ζ.val)))).symm
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Completion

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base}

omit [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] in
private theorem capHeight_lt (R : Radius P) (x : Cap R) : ‖capHeight R x‖ < R.value :=
  mem_ball_zero_iff.mp (filledHeight D.fan (scaledCorrection P.correction 1) R.value R.smaller x).property

omit [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] in
private theorem capHeight_continuous (R : Radius P) : Continuous (capHeight R) := by
  letI := (capAtlas R).charts
  exact (R.filling.height_holomorphic 1 (by norm_num)).continuous

private theorem capProjection_continuous (R : Radius P) : Continuous (capProjection R) := by
  have h := disc_continuousOn (base := base)
  refine h.comp_continuous (capHeight_continuous R) fun x => ?_
  rw [mem_ball_zero_iff]
  exact (capHeight_lt R x).trans (radius_lt_disc' R)

private theorem attachment_height_ne (R : Radius P) (a : endOpen R) :
    capHeight R (attachment R a).val ≠ 0 :=
  (attachment R a).property

/-- A point of the open piece lies in the end at height below `r` exactly when it projects into
the punctured disc of radius `r`. -/
private theorem deep_end_iff (R : Radius P) (r : ℝ) (hr : r ≤ R.value) (x : Open P) :
    x ∈ (Subtype.val : endOpen R → Open P) '' {a | ‖capHeight R (attachment R a).val‖ < r} ↔
      openProjection P x ∈ base.disc '' {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < r} := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨capHeight R (attachment R a).val, ⟨norm_pos_iff.mpr (attachment_height_ne R a), ha⟩, ?_⟩
    exact (projections_overlap R a).symm
  · rintro ⟨q, hq, hqx⟩
    have hxe : x ∈ endOpen R := by
      rw [← SetLike.mem_coe, endOpen_eq]
      exact ⟨q, ⟨hq.1, lt_of_lt_of_le hq.2 hr⟩, hqx⟩
    refine ⟨⟨x, hxe⟩, ?_, rfl⟩
    have h1 := projections_overlap R ⟨x, hxe⟩
    rw [← hqx] at h1
    have h2 : q = capHeight R (attachment R ⟨x, hxe⟩).val := by
      refine disc_injOn (base := base) ?_ ?_ h1
      · rw [mem_ball_zero_iff]; exact (lt_of_lt_of_le hq.2 hr).trans (radius_lt_disc' R)
      · rw [mem_ball_zero_iff]; exact (capHeight_lt R _).trans (radius_lt_disc' R)
    change ‖capHeight R (attachment R ⟨x, hxe⟩).val‖ < r
    rw [← h2]
    exact hq.2

private theorem exp_mem_annulus' (R : Radius P) (ζ : LogStrip (cuspHeight (periods R))) :
    0 < ‖Complex.exp (2*Real.pi*Complex.I*ζ.val)‖ ∧
      ‖Complex.exp (2*Real.pi*Complex.I*ζ.val)‖ < R.value := by
  refine ⟨norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
  rw [cuspExp_norm, ← Real.exp_log R.positive]
  apply Real.exp_lt_exp.mpr
  have hs : -Real.log R.value/(2*Real.pi) < ζ.val.im := ζ.property
  have hpi := Real.pi_pos
  rw [div_lt_iff₀ (by positivity)] at hs
  nlinarith

private theorem endOpen_isOpen (R : Radius P) : IsOpen (endOpen R : Set (Open P)) := (endOpen R).isOpen

private theorem e_isOpenEmbedding (R : Radius P) :
    IsOpenEmbedding (Subtype.val : endOpen R → Open P) :=
  (endOpen R).isOpen.isOpenEmbedding_subtypeVal

private theorem j_isOpenEmbedding (R : Radius P) :
    IsOpenEmbedding (fun a : endOpen R => (attachment R a).val) :=
  (puncturedOpen D.fan (scaledCorrection P.correction 1) R.value R.smaller).isOpen.isOpenEmbedding_subtypeVal.comp
    (attachment R).isOpenEmbedding

private theorem range_attachment (R : Radius P) :
    Set.range (fun a : endOpen R => (attachment R a).val) = {x | capHeight R x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact attachment_height_ne R a
  · intro hx
    obtain ⟨a, ha⟩ := (attachment R).surjective ⟨x, hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩

end Completion

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem completion_obligations {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] :
    (∀ r : ℝ, 0 < r → r < R.value → IsCompact {x : Cap R | ‖capHeight R x‖ ≤ r}) ∧
    (∀ r : ℝ, 0 < r → r < R.value →
      IsCompact (Set.univ \ ((Subtype.val : endOpen R → Open P) ''
        {a | ‖capHeight R (attachment R a).val‖ < r}))) ∧
    IsClosed {p : Open P × Cap R | ∃ a : endOpen R, p = (a.val,(attachment R a).val)} := by
  refine ⟨fun r hr0 hr => ?_, fun r hr0 hr => ?_, ?_⟩
  · have hp := R.filling.proper_height 1 (by norm_num)
    have hK : IsCompact {z : Metric.ball (0:ℂ) R.value | ‖z.val‖ ≤ r} := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      have : Subtype.val '' {z : Metric.ball (0:ℂ) R.value | ‖z.val‖ ≤ r} = Metric.closedBall 0 r := by
        ext q
        simp only [Set.mem_image, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hq
          exact ⟨⟨q, mem_ball_zero_iff.mpr (lt_of_le_of_lt hq hr)⟩, hq, rfl⟩
      rw [this]
      exact isCompact_closedBall 0 r
    exact hp.isCompact_preimage hK
  · let A : Set B := (base.disc '' Metric.ball 0 r)ᶜ
    have hAo : IsOpen (base.disc '' Metric.ball 0 r) :=
      disc_image_open Metric.isOpen_ball fun q hq => by
        rw [mem_ball_zero_iff] at hq ⊢
        exact (hq.trans hr).trans (radius_lt_disc' R)
    have hA : IsCompact A := hAo.isClosed_compl.isCompact
    have hcusp : base.cuspPoint ∉ A := by
      intro h
      exact h ⟨0, Metric.mem_ball_self hr0, base.disc_zero⟩
    have hpre := openProjection_truncation P A hA hcusp
    convert hpre using 1
    ext x
    simp only [Set.mem_diff, Set.mem_univ, true_and, Set.mem_preimage, Set.mem_compl_iff, A]
    rw [deep_end_iff R r hr.le x]
    constructor
    · intro h hx
      obtain ⟨q, hq, hqx⟩ := hx
      by_cases hq0 : q = 0
      · rw [hq0, base.disc_zero] at hqx
        exact openProjection_ne P x hqx.symm
      · exact h ⟨q, ⟨norm_pos_iff.mpr hq0, mem_ball_zero_iff.mp hq⟩, hqx⟩
    · intro h hx
      obtain ⟨q, hq, hqx⟩ := hx
      exact h ⟨q, mem_ball_zero_iff.mpr hq.2, hqx⟩
  · haveI : T2Space (Open P) := (openAtlas_local P).2.2.1
    haveI : T2Space (Cap R) := R.filling.hausdorff 1 (by norm_num)
    have hsep : _root_.Glue.Separated (Subtype.val : endOpen R → Open P)
        (fun a : endOpen R => (attachment R a).val) := by
      intro x _ y hy
      have hy0 : capHeight R y = 0 := by
        by_contra h
        exact hy ((range_attachment R).symm ▸ (show y ∈ {x | capHeight R x ≠ 0} from h))
      obtain ⟨U, V, hU, hV, hxU, hcV, hUV⟩ := t2_separation (openProjection_ne P x)
      refine ⟨openProjection P ⁻¹' U, hU.preimage (openProjection_continuous'' P), hxU,
        capProjection R ⁻¹' V, hV.preimage (capProjection_continuous R), ?_, fun q hqU hqV => ?_⟩
      · change base.disc (capHeight R y) ∈ V
        rw [hy0, base.disc_zero]
        exact hcV
      · have : openProjection P q.val ∈ V := by
          rw [projections_overlap R q]
          exact hqV
        exact Set.disjoint_left.mp hUV hqU this
    have h := ComplexManifold.glue_graph_closed_of_separated (e_isOpenEmbedding R)
      (j_isOpenEmbedding R) hsep
    convert h using 1
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def completion {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] :
    Completion.Datum (endOpen R) (Open P) (Cap R) B where
  e := Subtype.val
  j := fun a => (attachment R a).val
  e_open := e_isOpenEmbedding R
  j_open := j_isOpenEmbedding R
  height := fun x => ‖capHeight R x‖ / R.value
  height_continuous := (capHeight_continuous R).norm.div_const _
  height_nonnegative := fun x => div_nonneg (norm_nonneg _) R.positive.le
  height_lt_one := fun x => (div_lt_one R.positive).mpr (capHeight_lt R x)
  range_j := by
    rw [range_attachment]
    ext x
    simp only [Set.mem_setOf_eq, ne_eq, div_eq_zero_iff, norm_eq_zero, R.positive.ne', or_false]
  cusp := base.cuspPoint
  openProjection := openProjection P
  capProjection := capProjection R
  open_continuous := openProjection_continuous'' P
  cap_continuous := capProjection_continuous R
  overlap := projections_overlap R
  open_avoids := openProjection_ne P
  cap_zero := by
    intro x hx
    have h0 : capHeight R x = 0 := by
      have := (div_eq_zero_iff.mp hx).resolve_right R.positive.ne'
      exact norm_eq_zero.mp this
    change base.disc (capHeight R x) = base.cuspPoint
    rw [h0, base.disc_zero]
  cap_compact := by
    intro r hr0 hr1
    have h := (completion_obligations R).1 (r * R.value) (mul_pos hr0 R.positive)
      (by nlinarith [R.positive])
    convert h using 1
    ext x
    simp only [Set.mem_setOf_eq]
    rw [div_le_iff₀ R.positive]
  truncation_compact := by
    intro r hr0 hr1
    have h := (completion_obligations R).2.1 (r * R.value) (mul_pos hr0 R.positive)
      (by nlinarith [R.positive])
    convert h using 3
    ext a
    simp only [Set.mem_setOf_eq]
    rw [div_lt_iff₀ R.positive]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
abbrev Space {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] := Completion.Space (completion R)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def projection {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] : Space R → B := Completion.projection (completion R)
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Overlap

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base}

/-- The overlap of the completion is biholomorphic: it is the attachment of the end. -/
private theorem completion_overlap (R : Radius P) [T2Space B] [CompactSpace B] :
    letI := (openAtlas P).charts
    letI := (capAtlas R).charts
    ComplexManifold.overlapHolomorphic (E := Fin 3 → ℂ) (completion R).e_open (completion R).j_open := by
  letI := (openAtlas P).charts
  letI := (capAtlas R).charts
  haveI := (openAtlas P).manifold
  haveI := (capAtlas R).manifold
  let U : TopologicalSpace.Opens (Open P) := ⟨Set.range (completion R).e, (completion R).e_open.isOpen_range⟩
  let V : TopologicalSpace.Opens (Cap R) := ⟨Set.range (completion R).j, (completion R).j_open.isOpen_range⟩
  let W := puncturedOpen D.fan (scaledCorrection P.correction 1) R.value R.smaller
  have hUE : U ≤ endOpen R := by
    rintro _ ⟨a, rfl⟩
    exact a.property
  have hEU : endOpen R ≤ U := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  have hWV : W ≤ V := by
    intro x hx
    obtain ⟨a, ha⟩ := (attachment R).surjective ⟨x, hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  have hVW : V ≤ W := by
    rintro _ ⟨a, rfl⟩
    exact (attachment R a).property
  have hatt := attachment_bihol R
  have hsymm : ∀ x : U, (completion R).e_open.toIsEmbedding.toHomeomorph.symm x =
      TopologicalSpace.Opens.inclusion hUE x := by
    intro x
    apply (completion R).e_open.toIsEmbedding.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hsymm' : ∀ x : V, (completion R).j_open.toIsEmbedding.toHomeomorph.symm x =
      (attachment R).symm (TopologicalSpace.Opens.inclusion hVW x) := by
    intro x
    apply (completion R).j_open.toIsEmbedding.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    change x.val = ((attachment R) ((attachment R).symm (TopologicalSpace.Opens.inclusion hVW x))).val
    rw [Homeomorph.apply_symm_apply]
  unfold ComplexManifold.overlapHolomorphic
  constructor
  · have heq : ((completion R).e_open.toIsEmbedding.toHomeomorph.symm.trans
        (completion R).j_open.toIsEmbedding.toHomeomorph : U → V) =
        TopologicalSpace.Opens.inclusion hWV ∘ attachment R ∘ TopologicalSpace.Opens.inclusion hUE := by
      funext x
      simp only [Homeomorph.trans_apply, Function.comp_apply]
      rw [hsymm]
      rfl
    exact ((contMDiff_inclusion hWV).comp (hatt.1.comp (contMDiff_inclusion hUE))).congr
      fun x => congrFun heq x
  · have heq : (((completion R).e_open.toIsEmbedding.toHomeomorph.symm.trans
        (completion R).j_open.toIsEmbedding.toHomeomorph).symm : V → U) =
        TopologicalSpace.Opens.inclusion hEU ∘ (attachment R).symm ∘ TopologicalSpace.Opens.inclusion hVW := by
      funext x
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Function.comp_apply]
      rw [hsymm']
      rfl
    exact ((contMDiff_inclusion hEU).comp (hatt.2.comp (contMDiff_inclusion hVW))).congr
      fun x => congrFun heq x

end Overlap

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def atlas {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] : Atlas (Fin 3 → ℂ) (Space R) :=
  Completion.analyticAtlas (completion R) (openAtlas P) (capAtlas R) (by exact completion_overlap R)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def inOpen {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] : Open P → Space R :=
  _root_.Glue.inl (completion R).e (completion R).j
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def inCap {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] : Cap R → Space R :=
  _root_.Glue.inr (completion R).e (completion R).j
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem assembly_properties {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) [T2Space B] [CompactSpace B] :
    CompactSpace (Space R) ∧ T2Space (Space R) ∧ SecondCountableTopology (Space R) ∧
    Hol (atlas R).charts base.compactAtlas.charts (projection R) ∧
    IsOpenEmbedding (inOpen R) ∧ IsOpenEmbedding (inCap R) ∧
    (∀ x, projection R (inOpen R x) = openProjection P x) ∧
    (∀ x, projection R (inCap R x) = capProjection R x) ∧
    letI := (openAtlas P).charts; letI := (capAtlas R).charts; letI := (atlas R).charts
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (inOpen R) ∧
    IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (inCap R) := by
  haveI : T2Space (Open P) := (openAtlas_local P).2.2.1
  haveI : SecondCountableTopology (Open P) := (openAtlas_local P).2.2.2
  haveI : T2Space (Cap R) := R.filling.hausdorff 1 (by norm_num)
  haveI : SecondCountableTopology (Cap R) := R.filling.countable 1 (by norm_num)
  obtain ⟨hT2, hSC, hC, -, -, -⟩ := Completion.compact_completion (completion R)
  have hcap : Hol (capAtlas R).charts base.compactAtlas.charts (capProjection R) := by
    letI := (capAtlas R).charts
    letI := base.compactAtlas.charts
    have hh : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1 (capHeight R) :=
      R.filling.height_holomorphic 1 (by norm_num)
    have hd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 base.disc
        (Metric.ball 0 (Real.exp (-2*Real.pi*base.height))) := base.disc_holomorphic
    exact hd.comp_contMDiff hh fun x => by
      rw [mem_ball_zero_iff]
      exact (capHeight_lt R x).trans (radius_lt_disc' R)
  refine ⟨hC, hT2, hSC, Completion.analyticProjection (completion R) (openAtlas P) (capAtlas R)
    base.compactAtlas (completion_overlap R) (openAtlas_local P).2.1 hcap,
    _root_.Glue.isOpenEmbedding_inl (completion R).e_open (completion R).j_open,
    _root_.Glue.isOpenEmbedding_inr (completion R).e_open (completion R).j_open,
    fun _ => rfl, fun _ => rfl, ?_⟩
  letI := (openAtlas P).charts
  letI := (capAtlas R).charts
  haveI := (openAtlas P).manifold
  haveI := (capAtlas R).manifold
  obtain ⟨-, hL, hR⟩ := ComplexManifold.holomorphic_gluing (completion R).e_open
    (completion R).j_open (completion_overlap R)
  exact ⟨hL, hR⟩
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

private theorem cast_cast {a b c : Fin 2 → ℕ} (h : a = b) (h' : b = c) (g : CyclicFreeProduct a) :
    MulEquiv.cast (M := CyclicFreeProduct) h' (MulEquiv.cast (M := CyclicFreeProduct) h g) =
      MulEquiv.cast (M := CyclicFreeProduct) (h.trans h') g := by
  subst h h'
  rfl

private theorem cast_symm_cast {a b : Fin 2 → ℕ} (h : a = b) (g : CyclicFreeProduct b) :
    MulEquiv.cast (M := CyclicFreeProduct) h (MulEquiv.cast (M := CyclicFreeProduct) h.symm g) = g := by
  subst h
  rfl

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
structure Iso {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} (P : Input D base) (Q : Input D' base') where
  marked : MarkedFunctor.Iso D D'
  base_action : ∀ g z, base.action g z = base'.action (MulEquiv.cast (M := CyclicFreeProduct) marked.affine.order_eq g) z
  cover_atlas : base.coverAtlas = base'.coverAtlas
  compact_atlas : base.compactAtlas = base'.compactAtlas
  base_projection : base.projection = base'.projection
  cusp_height : base.height = base'.height
  cusp_map : HEq base.cusp base'.cusp
  disc : base.disc = base'.disc
  periods : ∀ z, P.extension.periods.plane z = Q.extension.periods.plane z
  correction : PeriodGerm.SameGerm P.correction Q.correction
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def identity {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) : Iso P P where
  marked := MarkedFunctor.identity D
  base_action := fun _ _ => rfl
  cover_atlas := rfl
  compact_atlas := rfl
  base_projection := rfl
  cusp_height := rfl
  cusp_map := HEq.rfl
  disc := rfl
  periods := fun _ => rfl
  correction := (PeriodGerm.sameGerm_equivalence).refl _
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def inverse {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q) : Iso Q P where
  marked := MarkedFunctor.inverse f.marked
  base_action := by
    intro g z
    have h := f.base_action (MulEquiv.cast (M := CyclicFreeProduct) f.marked.affine.order_eq.symm g) z
    rw [cast_symm_cast] at h
    exact h.symm
  cover_atlas := f.cover_atlas.symm
  compact_atlas := f.compact_atlas.symm
  base_projection := f.base_projection.symm
  cusp_height := f.cusp_height.symm
  cusp_map := f.cusp_map.symm
  disc := f.disc.symm
  periods := fun z => (f.periods z).symm
  correction := (PeriodGerm.sameGerm_equivalence).symm f.correction
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def comp {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {D'' : CuspDatum M ι} {base'' : Base D''.affine.order S B}
    {P : Input D base} {Q : Input D' base'} {U : Input D'' base''} (f : Iso P Q) (g : Iso Q U) : Iso P U where
  marked := MarkedFunctor.comp f.marked g.marked
  base_action := by
    intro k z
    rw [f.base_action, g.base_action, cast_cast]
  cover_atlas := f.cover_atlas.trans g.cover_atlas
  compact_atlas := f.compact_atlas.trans g.compact_atlas
  base_projection := f.base_projection.trans g.base_projection
  cusp_height := f.cusp_height.trans g.cusp_height
  cusp_map := f.cusp_map.trans g.cusp_map
  disc := f.disc.trans g.disc
  periods := fun z => (f.periods z).trans (g.periods z)
  correction := (PeriodGerm.sameGerm_equivalence).trans f.correction g.correction
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section IsoBasics

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {ι : Type u}

private theorem realCoordinates_tmul'' (D : CuspDatum K ι) (r : ℝ) (k : K) :
    realCoordinates D (r ⊗ₜ[ℤ] k) = r • realCoordinates D (latticeInclusion k) := by
  rw [← map_smul, latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- An isomorphism of marked cusp data preserves the real cusp coordinates. -/
private theorem realCoordinates_iso {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : MarkedFunctor.Iso D D') (y : RealSpace K) :
    realCoordinates D' (realEquiv f.affine.lattice y) = realCoordinates D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realCoordinates_tmul'', realCoordinates_tmul'',
      realCoordinates_lattice, realCoordinates_lattice, f.coordinates]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem realEquiv_symm_iso {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : MarkedFunctor.Iso D D') (x : RealFibre) :
    realEquiv f.affine.lattice ((realCoordinates D).symm x) = (realCoordinates D').symm x := by
  apply (realCoordinates D').injective
  rw [realCoordinates_iso, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem realEquiv_comm_linear' {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (A : Aut K) (A' : Aut L) (h : ∀ k, f.lattice (A k) = A' (f.lattice k))
    (x : RealSpace K) :
    realEquiv f.lattice (realEquiv A.toAddEquiv x) = realEquiv A'.toAddEquiv (realEquiv f.lattice x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    rw [realEquiv_apply_tmul, realEquiv_apply_tmul, realEquiv_apply_tmul, realEquiv_apply_tmul]
    exact congrArg (r ⊗ₜ[ℤ] ·) (h k)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem iso_peripheral_linear' {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (k : K) :
    f.lattice ((D.linear 0 * D.linear 1)⁻¹ k) = (D'.linear 0 * D'.linear 1)⁻¹ (f.lattice k) := by
  apply ((D'.linear 0 * D'.linear 1)).injective
  rw [← LinearEquiv.mul_apply, mul_inv_cancel, LinearEquiv.mul_apply, ← f.linear_comm,
    ← f.linear_comm, ← LinearEquiv.mul_apply (D.linear 0), ← LinearEquiv.mul_apply,
    mul_inv_cancel]
  rfl

private theorem iso_affineShift' {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (i : Fin 2) :
    realEquiv f.lattice (affineShift D i) = affineShift D' i := by
  rw [affineShift, map_smul, realEquiv_latticeInclusion, f.vector_comm, congrFun f.order_eq i]
  rfl

private theorem iso_peripheralShift' {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') :
    realEquiv f.lattice (peripheralShift D) = peripheralShift D' := by
  rw [peripheralShift, peripheralShift, map_neg,
    realEquiv_comm_linear' f _ _ (iso_peripheral_linear' f), map_add, iso_affineShift',
    realEquiv_comm_linear' f _ _ (f.linear_comm 0), iso_affineShift']

/-- An isomorphism of marked cusp data preserves the cusp polynomial. -/
private theorem polynomial_iso {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : MarkedFunctor.Iso D D') (ζ : ℂ) : polynomial D ζ = polynomial D' ζ := by
  have h1 : realCoordinates D' (peripheralShift D'.affine) =
      realCoordinates D (peripheralShift D.affine) := by
    rw [← iso_peripheralShift' f.affine, realCoordinates_iso]
  have h2 : realCoordinates D' (realEquiv ((D'.affine.linear 0 * D'.affine.linear 1)⁻¹).toAddEquiv
      (peripheralShift D'.affine) - peripheralShift D'.affine) =
      realCoordinates D (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
        (peripheralShift D.affine) - peripheralShift D.affine) := by
    rw [← iso_peripheralShift' f.affine, ← realEquiv_comm_linear' f.affine _ _
      (iso_peripheral_linear' f.affine), ← map_sub, realCoordinates_iso]
  unfold polynomial
  rw [h1, h2]

end IsoBasics

/-- Period families with the same planes over equal atlases have biholomorphic vector
structures. -/
private theorem vector_id_hol {S : Type u} [TopologicalSpace S] {a a' : Atlas ℂ S} (h : a = a')
    (Φ : HolomorphicPeriodFamily (Fin 2 → ℂ) a (normalizedRealForm 2))
    (Φ' : HolomorphicPeriodFamily (Fin 2 → ℂ) a' (normalizedRealForm 2))
    (hp : ∀ z, Φ.plane z = Φ'.plane z) :
    Hol (vectorAtlas Φ).charts (vectorAtlas Φ').charts id := by
  subst h
  exact (period_choice_independent a (normalizedRealForm 2) Φ Φ' hp).1

private theorem openMk_surjective'' {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) :
    Function.Surjective (fun p : S × RealFibre => openMk P p.1 p.2) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  intro y
  obtain ⟨⟨z, t⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ y
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  refine ⟨(z, realCoordinates D x), ?_⟩
  change DiagonalQuotient.quotient _ _ _ (z, torusMk ((realCoordinates D).symm
    (realCoordinates D x))) = _
  rw [LinearEquiv.symm_apply_apply]

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def openMap {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q) : Open P ≃ₜ Open Q :=
  AffineQuotient.orbitMap f.marked.affine base.action base'.action (Homeomorph.refl S) f.base_action
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem openMap_mk {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q) (z : S) (x : RealFibre) :
    openMap f (openMk P z x) = openMk Q z x := by
  change AffineQuotient.orbitMk D'.affine base'.action z
      (realEquiv f.marked.affine.lattice ((realCoordinates D).symm x)) =
    AffineQuotient.orbitMk D'.affine base'.action z ((realCoordinates D').symm x)
  rw [realEquiv_symm_iso]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem openMap_bihol {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q) :
    Bihol (openAtlas P).charts (openAtlas Q).charts (openMap f) := by
  have hPl : Hol (vectorAtlas P.extension.periods).charts (openAtlas P).charts
      (fun p : S × RealFibre => openMk P p.1 p.2) := by
    letI := (vectorAtlas P.extension.periods).charts
    letI := (openAtlas P).charts
    exact IsLocalDiffeomorph.contMDiff (openAtlas_local P).1
  have hQl : Hol (vectorAtlas Q.extension.periods).charts (openAtlas Q).charts
      (fun p : S × RealFibre => openMk Q p.1 p.2) := by
    letI := (vectorAtlas Q.extension.periods).charts
    letI := (openAtlas Q).charts
    exact IsLocalDiffeomorph.contMDiff (openAtlas_local Q).1
  have hid := vector_id_hol f.cover_atlas P.extension.periods Q.extension.periods f.periods
  have hid' := vector_id_hol f.cover_atlas.symm Q.extension.periods P.extension.periods
    (fun z => (f.periods z).symm)
  have h1 := hol_comp _ _ _ hid hQl
  have h2 := hol_comp _ _ _ hid' hPl
  have hc : ∀ p : S × RealFibre, openMap f (openMk P p.1 p.2) = openMk Q p.1 p.2 :=
    fun p => openMap_mk f p.1 p.2
  have hc' : ∀ p : S × RealFibre, (openMap f).symm (openMk Q p.1 p.2) = openMk P p.1 p.2 := by
    intro p
    rw [Homeomorph.symm_apply_eq, hc]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨p, rfl⟩ := openMk_surjective'' P y
    letI := (vectorAtlas P.extension.periods).charts
    letI := (openAtlas P).charts
    letI := (openAtlas Q).charts
    have h := (h1 p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hc q)
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (φ := fun q : S × RealFibre => openMk P q.1 q.2) (x := p) ((openAtlas_local P).1 p) h
  · obtain ⟨p, rfl⟩ := openMk_surjective'' Q y
    letI := (vectorAtlas Q.extension.periods).charts
    letI := (openAtlas P).charts
    letI := (openAtlas Q).charts
    have h := (h2 p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => hc' q)
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
      (φ := fun q : S × RealFibre => openMk Q q.1 q.2) (x := p) ((openAtlas_local Q).1 p) h
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def tubeTransport {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) :
    ToricTube D.fan.fan D.fan.heightOne R.value ≃ ToricTube D'.fan.fan D'.fan.heightOne R'.value :=
  Equiv.cast (by rw [f.marked.fan,hr])
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section FanCap

variable {g : ℕ} {ι : Type u}

/-- Filled quotients of equal fans at equal radii with corrections agreeing on the disc. -/
private def fanCapMap {F F' : PeriodicFan g ι} (hF : F = F') (C C' : Correction g) {ρ ρ' : ℝ}
    (hρ : ρ = ρ') (hC : ρ ≤ C.radius) (hC' : ρ' ≤ C'.radius)
    (h : ∀ q : ℂ, ‖q‖ < ρ → C.value q = C'.value q) : Filled F C ρ hC ≃ₜ Filled F' C' ρ' hC' := by
  subst hF
  subst hρ
  exact PeriodRealization.correctedCapMap F C C' ρ hC hC' h

private theorem fanCapMap_mk {F F' : PeriodicFan g ι} (hF : F = F') (C C' : Correction g) {ρ ρ' : ℝ}
    (hρ : ρ = ρ') (hC : ρ ≤ C.radius) (hC' : ρ' ≤ C'.radius)
    (h : ∀ q : ℂ, ‖q‖ < ρ → C.value q = C'.value q)
    (hT : ToricTube F.fan F.heightOne ρ = ToricTube F'.fan F'.heightOne ρ')
    (x : ToricTube F.fan F.heightOne ρ) :
    fanCapMap hF C C' hρ hC hC' h (filledMk F C ρ hC x) = filledMk F' C' ρ' hC' (Equiv.cast hT x) := by
  subst hF
  subst hρ
  rfl

private theorem fanCapMap_bihol {F F' : PeriodicFan g ι} (hF : F = F') (C C' : Correction g)
    {ρ ρ' : ℝ} (hρ : ρ = ρ') (hC : ρ ≤ C.radius) (hC' : ρ' ≤ C'.radius)
    (h : ∀ q : ℂ, ‖q‖ < ρ → C.value q = C'.value q)
    (a : Atlas (Fin (g+1) → ℂ) (Filled F C ρ hC)) (a' : Atlas (Fin (g+1) → ℂ) (Filled F' C' ρ' hC'))
    (q : letI := (toricTubeAtlas F.fan F.heightOne ρ).charts; letI := a.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (filledMk F C ρ hC))
    (q' : letI := (toricTubeAtlas F'.fan F'.heightOne ρ').charts; letI := a'.charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin (g+1) → ℂ) 𝓘(ℂ,Fin (g+1) → ℂ) 1 (filledMk F' C' ρ' hC')) :
    Bihol a.charts a'.charts (fanCapMap hF C C' hρ hC hC' h) := by
  subst hF
  subst hρ
  exact PeriodRealization.correctedCapMap_bihol F C C' ρ hC hC' h a a' q q'

private theorem fanCapMap_height {F F' : PeriodicFan g ι} (hF : F = F') (C C' : Correction g)
    {ρ ρ' : ℝ} (hρ : ρ = ρ') (hC : ρ ≤ C.radius) (hC' : ρ' ≤ C'.radius)
    (h : ∀ q : ℂ, ‖q‖ < ρ → C.value q = C'.value q) (y : Filled F C ρ hC) :
    (filledHeight F' C' ρ' hC' (fanCapMap hF C C' hρ hC hC' h y)).val = (filledHeight F C ρ hC y).val := by
  subst hF
  subst hρ
  obtain ⟨x, rfl⟩ : ∃ x, filledMk F C ρ hC x = y := by
    letI := correctedAction F C ρ hC
    exact Quotient.exists_rep y
  change (filledHeight F C' ρ hC' (PeriodRealization.correctedCapMap F C C' ρ hC hC' h
    (filledMk F C ρ hC x))).val = _
  rw [PeriodRealization.correctedCapMap_mk, filledHeight_mk, filledHeight_mk]

private theorem tube_cast_val {F F' : PeriodicFan g ι} (hF : F = F') {ρ ρ' σ σ' : ℝ}
    (hρ : ρ = ρ') (hσ : σ = σ') (h1 : ToricTube F.fan F.heightOne ρ = ToricTube F'.fan F'.heightOne ρ')
    (h2 : ToricTube F.fan F.heightOne σ = ToricTube F'.fan F'.heightOne σ')
    (t : ToricTube F.fan F.heightOne ρ) (p : ‖toricHeight F.fan F.heightOne t.val‖ < σ)
    (p' : ‖toricHeight F'.fan F'.heightOne (Equiv.cast h1 t).val‖ < σ') :
    Equiv.cast h2 ⟨t.val, p⟩ = ⟨(Equiv.cast h1 t).val, p'⟩ := by
  subst hF
  subst hρ
  subst hσ
  rfl

private theorem tube_cast_same {F : PeriodicFan g ι} {ρ ρ' : ℝ} (hρ : ρ = ρ')
    (hT : ToricTube F.fan F.heightOne ρ = ToricTube F.fan F.heightOne ρ')
    (t : ToricTube F.fan F.heightOne ρ) : (Equiv.cast hT t).val = t.val := by
  subst hρ
  rfl

end FanCap

section IsoMaps

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B}
    {P : Input D base} {Q : Input D' base'}

private theorem correction_agree (f : Iso P Q) (R : Radius P) (R' : Radius Q)
    (hr : R.value = R'.value) (q : ℂ) (hq : ‖q‖ < R.value) :
    (scaledCorrection P.correction 1).value q = (scaledCorrection Q.correction 1).value q := by
  change ((1:ℝ):ℂ) • P.correction.value q = ((1:ℝ):ℂ) • Q.correction.value q
  rw [PeriodGerm.sameGerm_values P.correction Q.correction f.correction q
    (lt_of_lt_of_le hq R.smaller) (lt_of_lt_of_le (hr ▸ hq) R'.smaller)]

private theorem openProjection_openMap (f : Iso P Q) (x : Open P) :
    openProjection Q (openMap f x) = openProjection P x := by
  obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surjective'' P x
  change openProjection Q (openMap f (openMk P z v)) = _
  rw [openMap_mk, openProjection_mk, openProjection_mk, f.base_projection]

private theorem cusp_heq_apply {S : Type u} {Y Y' : ℝ} (h : Y = Y') (c : LogStrip Y → S)
    (c' : LogStrip Y' → S) (hc : HEq c c') (ζ : ℂ) (h1 : Y < ζ.im) (h2 : Y' < ζ.im) :
    c ⟨ζ, h1⟩ = c' ⟨ζ, h2⟩ := by
  subst h
  cases eq_of_heq hc
  rfl

private theorem dense_transport {g : ℕ} {F F' : PeriodicFan g ι} (hF : F = F') {ρ ρ' : ℝ}
    (hρ : ρ = ρ') (hT : ToricTube F.fan F.heightOne ρ = ToricTube F'.fan F'.heightOne ρ')
    (t : ToricOpen g ρ) (t' : ToricOpen g ρ') (ht : t.val = t'.val) :
    Equiv.cast hT (denseTorusPoint F ρ t) = denseTorusPoint F' ρ' t' := by
  subst hF
  subst hρ
  have : t = t' := Subtype.ext ht
  subst this
  rfl

private theorem matrix_iso (f : Iso P Q) (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value)
    (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < R.value) :
    P.extension.matrix ζ = Q.extension.matrix ζ := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [P.extension.formula, Q.extension.formula, f.marked.block,
    PeriodGerm.sameGerm_values P.correction Q.correction f.correction _
      (lt_of_lt_of_le hζ R.smaller) (lt_of_lt_of_le (hr ▸ hζ) R'.smaller)]

end IsoMaps

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def capMap {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) : Cap R ≃ₜ Cap R' :=
  fanCapMap f.marked.fan (scaledCorrection P.correction 1) (scaledCorrection Q.correction 1) hr
    R.smaller R'.smaller (correction_agree f R R' hr)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem capMap_mk {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) (x : ToricTube D.fan.fan D.fan.heightOne R.value) :
    capMap f R R' hr (filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller x) =
      filledMk D'.fan (scaledCorrection Q.correction 1) R'.value R'.smaller (tubeTransport f R R' hr x) :=
  fanCapMap_mk f.marked.fan _ _ hr _ _ _ _ x
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem capMap_bihol {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) : Bihol (capAtlas R).charts (capAtlas R').charts (capMap f R R' hr) :=
  fanCapMap_bihol f.marked.fan _ _ hr _ _ _ (capAtlas R) (capAtlas R')
    (R.filling.quotient_local 1 (by norm_num)) (R'.filling.quotient_local 1 (by norm_num))
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def endMap {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) : endOpen R ≃ₜ endOpen R' :=
  (openMap f).subtype fun x => by
    change x ∈ (endOpen R : Set (Open P)) ↔ openMap f x ∈ (endOpen R' : Set (Open Q))
    rw [endOpen_eq, endOpen_eq, Set.mem_preimage, Set.mem_preimage, openProjection_openMap,
      ← f.disc, ← hr]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem endMap_val {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) (a : endOpen R) :
    (endMap f R R' hr a).val = openMap f a.val := rfl
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem attachment_natural {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) (a : endOpen R) :
    capMap f R R' hr (attachment R a).val = (attachment R' (endMap f R R' hr a)).val := by
  obtain ⟨⟨ζ, v⟩, rfl⟩ := endMk_surjective R a
  have hY : cuspHeight (periods R) = cuspHeight (periods R') := by
    change -Real.log R.value/(2*Real.pi) = -Real.log R'.value/(2*Real.pi)
    rw [hr]
  let ζ' : LogStrip (cuspHeight (periods R')) := ⟨ζ.val, hY ▸ ζ.property⟩
  have hend : endMap f R R' hr (endMk R ζ v) = endMk R' ζ' v := by
    apply Subtype.ext
    rw [endMap_val, endMk_val, endMk_val, openMap_mk]
    congr 1
    exact cusp_heq_apply f.cusp_height base.cusp base'.cusp f.cusp_map ζ.val _ _
  rw [hend]
  change capMap f R R' hr (attachment R (endMk R ζ v)).val = (attachment R' (endMk R' ζ' v)).val
  rw [attachment_exponential, attachment_exponential, capMap_mk]
  congr 1
  apply dense_transport f.marked.fan hr
  have hexp := (exp_mem_annulus' R ζ).2
  change (fun j => Complex.exp (2*Real.pi*Complex.I*
      (P.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D ζ.val)) j),
      Complex.exp (2*Real.pi*Complex.I*ζ.val)) =
    (fun j => Complex.exp (2*Real.pi*Complex.I*
      (Q.extension.matrix ζ.val ((normalizedRealForm 2).embed v - polynomial D' ζ.val)) j),
      Complex.exp (2*Real.pi*Complex.I*ζ.val))
  rw [matrix_iso f R R' hr ζ.val hexp, polynomial_iso f.marked]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def map {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) : Space R ≃ₜ Space R' :=
  _root_.Glue.diagramHomeomorph (completion R).e (completion R).j (completion R').e (completion R').j
    (endMap f R R' hr).toEquiv (openMap f) (capMap f R R' hr) (fun _ => rfl)
    (fun a => attachment_natural f R R' hr a)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem map_values {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value) :
    (∀ x, map f R R' hr (inOpen R x) = inOpen R' (openMap f x)) ∧
    (∀ x, map f R R' hr (inCap R x) = inCap R' (capMap f R R' hr x)) ∧
    (∀ x, projection R' (map f R R' hr x) = projection R x) ∧
    Bihol (atlas R).charts (atlas R').charts (map f R R' hr) := by
  have hinl : ∀ x, map f R R' hr (inOpen R x) = inOpen R' (openMap f x) := fun _ => rfl
  have hinr : ∀ x, map f R R' hr (inCap R x) = inCap R' (capMap f R R' hr x) := fun _ => rfl
  refine ⟨hinl, hinr, ?_, ?_⟩
  · intro z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · change openProjection Q (openMap f x) = openProjection P x
      exact openProjection_openMap f x
    · change base'.disc (capHeight R' (capMap f R R' hr y)) = base.disc (capHeight R y)
      rw [← f.disc]
      congr 1
      exact fanCapMap_height _ _ _ _ _ _ _ y
  · apply bihol_of_isLocalDiffeomorph
    letI := (openAtlas P).charts
    letI := (capAtlas R).charts
    letI := (openAtlas Q).charts
    letI := (capAtlas R').charts
    letI := (atlas R').charts
    have hP := (assembly_properties R).2.2.2.2.2.2.2.2
    have hQ := (assembly_properties R').2.2.2.2.2.2.2.2
    have hO := isLocalDiffeomorph_of_bihol _ _ _ (openMap_bihol f)
    have hC := isLocalDiffeomorph_of_bihol _ _ _ (capMap_bihol f R R' hr)
    refine glue_isLocalDiffeomorph (atlas R).charts _ hP.1 hP.2 ?_ ?_
    · intro x
      exact (hO x).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := Space R') (hQ.1 _)
    · intro x
      exact (hC x).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := Space R') (hQ.2 _)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem map_identity {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} (R : Radius P) :
    map (identity P) R R rfl = Homeomorph.refl (Space R) := by
  ext z
  revert z
  rw [← funext_iff]
  refine glue_ext (fun x => ?_) (fun y => ?_)
  · change inOpen R (openMap (identity P) x) = inOpen R x
    obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surjective'' P x
    change inOpen R (openMap (identity P) (openMk P z v)) = _
    rw [openMap_mk]
  · change inCap R (capMap (identity P) R R rfl y) = inCap R y
    obtain ⟨t, rfl⟩ : ∃ t, filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller t = y := by
      letI := correctedAction D.fan (scaledCorrection P.correction 1) R.value R.smaller
      exact Quotient.exists_rep y
    rw [capMap_mk]
    rfl
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem map_composition {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B}
    {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {D'' : CuspDatum M ι} {base'' : Base D''.affine.order S B}
    {P : Input D base} {Q : Input D' base'} {U : Input D'' base''} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] (f : Iso P Q) (g : Iso Q U)
    (R : Radius P) (R' : Radius Q) (R'' : Radius U)
    (h : R.value = R'.value) (h' : R'.value = R''.value) :
    (map f R R' h).trans (map g R' R'' h') = map (comp f g) R R'' (h.trans h') := by
  ext z
  revert z
  rw [← funext_iff]
  refine glue_ext (fun x => ?_) (fun y => ?_)
  · change inOpen R'' (openMap g (openMap f x)) = inOpen R'' (openMap (comp f g) x)
    obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surjective'' P x
    rw [openMap_mk, openMap_mk, openMap_mk]
  · change inCap R'' (capMap g R' R'' h' (capMap f R R' h y)) = inCap R'' (capMap (comp f g) R R'' _ y)
    obtain ⟨t, rfl⟩ : ∃ t, filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller t = y := by
      letI := correctedAction D.fan (scaledCorrection P.correction 1) R.value R.smaller
      exact Quotient.exists_rep y
    rw [capMap_mk, capMap_mk, capMap_mk]
    congr 2
    simp only [tubeTransport, Equiv.cast_apply]
    exact _root_.cast_cast _ _ _
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section ShrinkHelpers

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base}

/-- The part of the cap of height below `ρ`. -/
private def capU (R : Radius P) (ρ : ℝ) : TopologicalSpace.Opens (Cap R) :=
  ⟨{x | ‖(filledHeight D.fan (scaledCorrection P.correction 1) R.value R.smaller x).val‖ < ρ},
    isOpen_lt (capHeight_continuous R).norm continuous_const⟩

private theorem capRestriction_exists (r R : Radius P) (h : r.value ≤ R.value) :
    letI := (capAtlas R).charts
    ∃ e : Cap r ≃ₜ capU R r.value,
      Bihol (capAtlas r).charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (capU R r.value)) e ∧
      ∀ t : ToricTube D.fan.fan D.fan.heightOne r.value,
        (e (filledMk D.fan (scaledCorrection P.correction 1) r.value r.smaller t)).val =
          filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller
            ⟨t.val, t.property.trans_le h⟩ :=
  PeriodRealization.correctedCapRestriction D.fan (scaledCorrection P.correction 1) R.value r.value
    R.smaller r.smaller h (capAtlas R) (capAtlas r) (R.filling.quotient_local 1 (by norm_num))
    (r.filling.quotient_local 1 (by norm_num)) (capHeight_continuous R)

/-- The identification of the cap of a smaller radius with the low part of the cap. -/
private def capRestrictionHom (r R : Radius P) (h : r.value ≤ R.value) : Cap r ≃ₜ capU R r.value :=
  Classical.choose (capRestriction_exists r R h)

private theorem capRestrictionHom_mk (r R : Radius P) (h : r.value ≤ R.value)
    (t : ToricTube D.fan.fan D.fan.heightOne r.value) :
    (capRestrictionHom r R h (filledMk D.fan (scaledCorrection P.correction 1) r.value r.smaller t)).val =
      filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller ⟨t.val, t.property.trans_le h⟩ :=
  (Classical.choose_spec (capRestriction_exists r R h)).2 t

private theorem capRestrictionHom_bihol (r R : Radius P) (h : r.value ≤ R.value) :
    letI := (capAtlas R).charts
    Bihol (capAtlas r).charts (inferInstance : ChartedSpace (Fin 3 → ℂ) (capU R r.value))
      (capRestrictionHom r R h) :=
  (Classical.choose_spec (capRestriction_exists r R h)).1

private theorem filled_rep (R : Radius P) (y : Cap R) :
    ∃ t, filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller t = y := by
  letI := correctedAction D.fan (scaledCorrection P.correction 1) R.value R.smaller
  exact Quotient.exists_rep y

end ShrinkHelpers

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def capInclusion {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (r R : Radius P) (h : r.value ≤ R.value) : Cap r → Cap R :=
  fun x => (capRestrictionHom r R h x).val
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem capInclusion_mk {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (r R : Radius P) (h : r.value ≤ R.value)
    (x : ToricTube D.fan.fan D.fan.heightOne r.value) :
    capInclusion r R h (filledMk D.fan (scaledCorrection P.correction 1) r.value r.smaller x) =
      filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller ⟨x.val,x.property.trans_le h⟩ :=
  capRestrictionHom_mk r R h x
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

private theorem capInclusion_mk' {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (r R : Radius P) (h : r.value ≤ R.value)
    (v : ToricFanSpace D.fan.fan) (hv : ‖toricHeight D.fan.fan D.fan.heightOne v‖ < r.value) :
    capInclusion r R h (filledMk D.fan (scaledCorrection P.correction 1) r.value r.smaller ⟨v, hv⟩) =
      filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller ⟨v, hv.trans_le h⟩ :=
  capInclusion_mk r R h ⟨v, hv⟩

private theorem capMap_mk' {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} {P : Input D base}
    {Q : Input D' base'} (f : Iso P Q) (R : Radius P) (R' : Radius Q) (hr : R.value = R'.value)
    (v : ToricFanSpace D.fan.fan) (hv : ‖toricHeight D.fan.fan D.fan.heightOne v‖ < R.value) :
    capMap f R R' hr (filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller ⟨v, hv⟩) =
      filledMk D'.fan (scaledCorrection Q.correction 1) R'.value R'.smaller
        (tubeTransport f R R' hr ⟨v, hv⟩) :=
  capMap_mk f R R' hr ⟨v, hv⟩

end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section ShrinkMap

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B]
    {base : Base D.affine.order S B} {P : Input D base}

private theorem endOpen_mono (r R : Radius P) (h : r.value ≤ R.value) (x : Open P)
    (hx : x ∈ endOpen r) : x ∈ endOpen R := by
  rw [← SetLike.mem_coe, endOpen_eq] at hx ⊢
  obtain ⟨q, hq, hqx⟩ := hx
  exact ⟨q, ⟨hq.1, lt_of_lt_of_le hq.2 h⟩, hqx⟩

/-- The end of a smaller radius is the part of the end of the larger radius attached at height
below the smaller radius. -/
private def shrinkEnd (r R : Radius P) (h : r.value ≤ R.value) :
    endOpen r ≃ {a : endOpen R // (completion R).j a ∈ capU R r.value} where
  toFun a := ⟨⟨a.val, endOpen_mono r R h a.val a.property⟩, by
    have hx : a.val ∈ (Subtype.val : endOpen R → Open P) ''
        {b | ‖capHeight R (attachment R b).val‖ < r.value} := by
      rw [deep_end_iff R r.value h]
      have := a.property
      rw [← SetLike.mem_coe, endOpen_eq] at this
      exact this
    obtain ⟨b, hb, hbx⟩ := hx
    have : b = ⟨a.val, endOpen_mono r R h a.val a.property⟩ := Subtype.ext hbx
    subst this
    exact hb⟩
  invFun b := ⟨b.val.val, by
    have hx : b.val.val ∈ (Subtype.val : endOpen R → Open P) ''
        {c | ‖capHeight R (attachment R c).val‖ < r.value} := ⟨b.val, b.property, rfl⟩
    rw [deep_end_iff R r.value h] at hx
    rw [← SetLike.mem_coe, endOpen_eq]
    exact hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem shrink_cover (r R : Radius P) :
    (capU R r.value : Set (Cap R)) ∪ Set.range (completion R).j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : capHeight R x = 0
  · left
    change ‖capHeight R x‖ < r.value
    rw [hx, norm_zero]
    exact r.positive
  · right
    have : x ∈ Set.range (fun a : endOpen R => (attachment R a).val) := by
      rw [range_attachment]; exact hx
    exact this

private theorem shrink_attachment (r R : Radius P) (h : r.value ≤ R.value) (a : endOpen r) :
    capRestrictionHom r R h ((completion r).j a) =
      ⟨(completion R).j (shrinkEnd r R h a).val, (shrinkEnd r R h a).property⟩ := by
  apply Subtype.ext
  obtain ⟨⟨ζ, v⟩, rfl⟩ := endMk_surjective r a
  have hY : cuspHeight (periods R) ≤ cuspHeight (periods r) := by
    change -Real.log R.value/(2*Real.pi) ≤ -Real.log r.value/(2*Real.pi)
    have := Real.log_le_log r.positive h
    have hpi := Real.pi_pos
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  let ζ' : LogStrip (cuspHeight (periods R)) := ⟨ζ.val, lt_of_le_of_lt hY ζ.property⟩
  have hend : (shrinkEnd r R h (endMk r ζ v)).val = endMk R ζ' v := Subtype.ext rfl
  change (capRestrictionHom r R h (attachment r (endMk r ζ v)).val).val =
    (attachment R (shrinkEnd r R h (endMk r ζ v)).val).val
  rw [hend, attachment_exponential, attachment_exponential, capRestrictionHom_mk]
  rfl

/-- The comparison of the assembly of a smaller radius with the restricted gluing. -/
private def shrinkDiagram (r R : Radius P) (h : r.value ≤ R.value) :
    Space r ≃ₜ Completion.RestrictedSpace (completion R).e (completion R).j (capU R r.value) :=
  _root_.Glue.diagramHomeomorph (completion r).e (completion r).j _ _ (shrinkEnd r R h)
    (Homeomorph.refl (Open P)) (capRestrictionHom r R h) (fun _ => rfl)
    (fun a => shrink_attachment r R h a)

end ShrinkMap

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def shrink {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} (r R : Radius P) (h : r.value ≤ R.value) : Space r ≃ₜ Space R :=
  (shrinkDiagram r R h).trans (Completion.shrinkHomeomorph (completion R).e (completion R).j
    (completion R).e_open (completion R).j_open (capU R r.value) (shrink_cover r R))
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem shrink_values {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} (r R : Radius P) (h : r.value ≤ R.value) :
    Bihol (atlas r).charts (atlas R).charts (shrink r R h) ∧
    (∀ x, shrink r R h (inOpen r x) = inOpen R x) ∧
    (∀ x, shrink r R h (inCap r x) = inCap R (capInclusion r R h x)) ∧
    (∀ x, projection R (shrink r R h x) = projection r x) := by
  have hl : ∀ x, shrink r R h (inOpen r x) = inOpen R x := fun x =>
    (Completion.shrinkHomeomorph_values (completion R).e (completion R).j (completion R).e_open
      (completion R).j_open (capU R r.value) (shrink_cover r R)).1 x
  have hr : ∀ x, shrink r R h (inCap r x) = inCap R (capInclusion r R h x) := fun x =>
    (Completion.shrinkHomeomorph_values (completion R).e (completion R).j (completion R).e_open
      (completion R).j_open (capU R r.value) (shrink_cover r R)).2 _
  have hheight : ∀ x, capHeight R (capInclusion r R h x) = capHeight r x := by
    intro x
    obtain ⟨t, rfl⟩ := filled_rep r x
    change capHeight R (capRestrictionHom r R h _).val = _
    rw [capRestrictionHom_mk]
    rfl
  refine ⟨?_, hl, hr, ?_⟩
  · apply bihol_of_isLocalDiffeomorph
    letI := (openAtlas P).charts
    letI := (capAtlas r).charts
    letI := (capAtlas R).charts
    letI := (atlas R).charts
    haveI := (capAtlas R).manifold
    have hP := (assembly_properties r).2.2.2.2.2.2.2.2
    have hQ := (assembly_properties R).2.2.2.2.2.2.2.2
    have hC := isLocalDiffeomorph_of_bihol _ _ _ (capRestrictionHom_bihol r R h)
    have hV := ComplexManifold.open_inclusion (E := Fin 3 → ℂ) (M := Cap R) (capU R r.value)
    refine glue_isLocalDiffeomorph (atlas r).charts _ hP.1 hP.2 ?_ ?_
    · have heq : shrink r R h ∘ _root_.Glue.inl (completion r).e (completion r).j = inOpen R :=
        funext hl
      rw [heq]
      exact hQ.1
    · have heq : shrink r R h ∘ _root_.Glue.inr (completion r).e (completion r).j =
          inCap R ∘ Subtype.val ∘ capRestrictionHom r R h := funext hr
      rw [heq]
      intro x
      exact ((hC x).comp (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := Cap R) (hV _)).comp
        (K := 𝓘(ℂ, Fin 3 → ℂ)) (P := Space R) (hQ.2 _)
  · intro z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · change projection R (shrink r R h (inOpen r x)) = _
      rw [hl]
      rfl
    · change projection R (shrink r R h (inCap r y)) = _
      rw [hr]
      change base.disc (capHeight R (capInclusion r R h y)) = base.disc (capHeight r y)
      rw [hheight]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem shrink_composition {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} (r R T : Radius P)
    (h : r.value ≤ R.value) (h' : R.value ≤ T.value) :
    (shrink r R h).trans (shrink R T h') = shrink r T (h.trans h') := by
  ext z
  revert z
  rw [← funext_iff]
  refine glue_ext (fun x => ?_) (fun y => ?_)
  · change shrink R T h' (shrink r R h (inOpen r x)) = shrink r T _ (inOpen r x)
    rw [(shrink_values r R h).2.1, (shrink_values R T h').2.1, (shrink_values r T _).2.1]
  · change shrink R T h' (shrink r R h (inCap r y)) = shrink r T _ (inCap r y)
    rw [(shrink_values r R h).2.2.1, (shrink_values R T h').2.2.1, (shrink_values r T _).2.2.1]
    obtain ⟨t, rfl⟩ := filled_rep r y
    rw [capInclusion_mk, capInclusion_mk, capInclusion_mk' R T h' t.val]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem map_shrink {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type u} {D : CuspDatum K ι} {D' : CuspDatum L ι}
    {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {base' : Base D'.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P : Input D base} {Q : Input D' base'} (f : Iso P Q)
    (r R : Radius P) (r' R' : Radius Q) (h : r.value ≤ R.value) (h' : r'.value ≤ R'.value)
    (hs : r.value = r'.value) (hl : R.value = R'.value) :
    (map f r r' hs).trans (shrink r' R' h') = (shrink r R h).trans (map f R R' hl) := by
  ext z
  revert z
  rw [← funext_iff]
  refine glue_ext (fun x => ?_) (fun y => ?_)
  · change shrink r' R' h' (map f r r' hs (inOpen r x)) = map f R R' hl (shrink r R h (inOpen r x))
    rw [(shrink_values r R h).2.1, (map_values f r r' hs).1, (map_values f R R' hl).1,
      (shrink_values r' R' h').2.1]
  · change shrink r' R' h' (map f r r' hs (inCap r y)) = map f R R' hl (shrink r R h (inCap r y))
    rw [(shrink_values r R h).2.2.1, (map_values f r r' hs).2.1, (map_values f R R' hl).2.1,
      (shrink_values r' R' h').2.2.1]
    obtain ⟨t, rfl⟩ := filled_rep r y
    rw [capMap_mk f r r' hs t, capInclusion_mk r' R' h' (tubeTransport f r r' hs t),
      capInclusion_mk r R h t, capMap_mk' f R R' hl t.val]
    congr 2
    exact (tube_cast_val f.marked.fan hs hl _ _ t _ _).symm
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section JointContinuityR
variable {g : ℕ} {ι : Type u}

/-- The units `exp(2πi a C(q) m)`, defined for every `q`. -/
private def unitsAtR (C : Correction g) (a : ℝ) (m : Fin g → ℤ) (q : ℂ) : Fin g → ℂˣ :=
  fun j => Units.mk0 (Complex.exp (2*Real.pi*Complex.I*(((a:ℂ) • C.value q).mulVec
    (fun i => (m i:ℂ))) j)) (Complex.exp_ne_zero _)

/-- The corrected action in a character chart. -/
private theorem action_chartR (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (a : ℝ) (m : Fin g → ℤ) (x : ToricTube P.fan P.heightOne ρ) (i : ι)
    (p : (P.fan.cone i).characterPoint) (hx : x.val = toricChartMap P.fan i p) :
    (correctedToricAction P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (scaledCorrection C a) ρ hρ) m x).val =
      toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)
        (unitShearChart P.fan P.block P.shears m i
          (unitsAtR C a m (toricHeight P.fan P.heightOne (toricChartMap P.fan i p))) p) := by
  obtain ⟨x, hxρ⟩ := x
  change x = _ at hx
  subst hx
  change toricUnitShear P.fan P.heightOne P.block P.shears ρ _ m (toricChartMap P.fan i p) = _
  rw [toricUnitShear_chart]
  congr 2
  funext j
  simp only [toricUnitValue, dif_pos hxρ]
  rfl

private theorem continuousAt_correctionValueR (C : Correction g) {q₀ : ℂ} (hq : ‖q₀‖ < C.radius)
    (i j : Fin g) : ContinuousAt (fun q => C.value q i j) q₀ :=
  ((C.holomorphic i j).continuousOn).continuousAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hq))

/-- The unit-scaled shear depends continuously on the chart point and the parameter. -/
private theorem continuousAt_unitShearR (P : PeriodicFan g ι) (C : Correction g) (m : Fin g → ℤ)
    (i : ι) (p₀ : (P.fan.cone i).characterPoint) (a₀ : ℝ)
    (h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius) :
    ContinuousAt (fun z : (P.fan.cone i).characterPoint × ℝ =>
      unitShearChart P.fan P.block P.shears m i
        (unitsAtR C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1))) z.1) (p₀, a₀) := by
  have hq : Continuous (fun z : (P.fan.cone i).characterPoint × ℝ =>
      toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1)) := by
    let _ := (toricFanAtlas P.fan).charts
    exact ((toricHeight_holomorphic P.fan P.heightOne).continuous.comp
      (toricChartMap_continuous P.fan i)).comp continuous_fst
  apply (Topology.IsInducing.induced (fun p : (P.fan.cone (P.shears.permutation
    (Multiplicative.ofAdd m) i)).characterPoint => fun n => p n)).continuousAt_iff.mpr
  refine continuousAt_pi.mpr fun n => ?_
  change ContinuousAt (fun z : (P.fan.cone i).characterPoint × ℝ =>
    (∏ j : Fin g, ((unitsAtR C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1)) j : ℂˣ) : ℂ)
      ^ (Multiplicative.toAdd n).val j.castSucc) *
      z.1 (Multiplicative.ofAdd ⟨shearCharacter P.block m (Multiplicative.toAdd n).val,
        shearCharacter_mem P.fan P.block P.shears m i (Multiplicative.toAdd n)⟩)) (p₀, a₀)
  refine ContinuousAt.mul ?_ ?_
  · refine tendsto_finsetProd _ fun j _ => ?_
    refine ContinuousAt.zpow₀ ?_ _ (Or.inl (Units.ne_zero _))
    simp only [unitsAtR, Units.val_mk0]
    refine Complex.continuous_exp.continuousAt.comp ?_
    refine continuousAt_const.mul ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun k _ => ?_
    refine ContinuousAt.mul ?_ continuousAt_const
    refine (Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul ?_
    exact ContinuousAt.comp_of_eq (continuousAt_correctionValueR C h₀ j k) hq.continuousAt rfl
  · exact ((continuous_apply _).comp continuous_induced_dom).continuousAt.comp
      continuous_fst.continuousAt

/-- The corrected action is jointly continuous in the point and the parameter. -/
private theorem joint_continuousR (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) (m : Fin g → ℤ) :
    Continuous (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) =>
      correctedToricAction P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (scaledCorrection C x.2.val) ρ hρ) m x.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, a₀⟩
  obtain ⟨i, p₀, hp₀⟩ := toricChartMap_surjective P.fan x₀.val
  have h₀ : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i p₀)‖ < C.radius := by
    have hx : ‖toricHeight P.fan P.heightOne x₀.val‖ < ρ := x₀.property
    rw [hp₀]; exact lt_of_lt_of_le hx hρ
  let e := (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph (toricChartMap P.fan i)
  have htarget : e.target = Set.range (toricChartMap P.fan i) :=
    (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph_target
  have hmem : x₀.val ∈ e.target := by rw [htarget, ← hp₀]; exact Set.mem_range_self _
  have hep : e.symm x₀.val = p₀ := by
    rw [← hp₀]
    exact (toricChartMap_isOpenEmbedding P.fan i).toOpenPartialHomeomorph_left_inv
  refine (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr ?_
  have hev : ∀ᶠ x in 𝓝 (x₀, a₀), (x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)).1.val ∈ e.target :=
    (continuous_subtype_val.comp continuous_fst).continuousAt (e.open_target.mem_nhds hmem)
  have hH : ContinuousAt (fun x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) =>
      toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i)
        (unitShearChart P.fan P.block P.shears m i
          (unitsAtR C x.2.val m (toricHeight P.fan P.heightOne (toricChartMap P.fan i (e.symm x.1.val))))
          (e.symm x.1.val))) (x₀, a₀) := by
    let F : (P.fan.cone i).characterPoint × ℝ → _ := fun z =>
      unitShearChart P.fan P.block P.shears m i
        (unitsAtR C z.2 m (toricHeight P.fan P.heightOne (toricChartMap P.fan i z.1))) z.1
    let G : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε) → (P.fan.cone i).characterPoint × ℝ :=
      fun x => (e.symm x.1.val, x.2.val)
    have hc : ContinuousAt G (x₀, a₀) :=
      ((e.continuousAt_symm hmem).comp (x := (x₀, a₀))
        (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk
        (continuous_subtype_val.comp continuous_snd).continuousAt
    have h₀' : ‖toricHeight P.fan P.heightOne (toricChartMap P.fan i (e.symm x₀.val))‖ < C.radius := by
      rw [hep]; exact h₀
    have hF : ContinuousAt F (G (x₀, a₀)) := continuousAt_unitShearR P C m i (e.symm x₀.val) a₀.val h₀'
    have hFG : ContinuousAt (toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd m) i) ∘ F ∘ G)
        (x₀, a₀) :=
      (toricChartMap_continuous P.fan _).continuousAt.comp (hF.comp hc)
    exact hFG
  refine hH.congr ?_
  filter_upwards [hev] with x hx
  symm
  apply action_chartR
  have := e.right_inv hx
  exact this.symm

end JointContinuityR

end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section FillingRestrict

variable {g : ℕ} {ι : Type u} (P : PeriodicFan g ι)

/-- The inclusion of the tube of a smaller radius. -/
private def tubeInclR {r ρ : ℝ} (h : r ≤ ρ) (t : ToricTube P.fan P.heightOne r) :
    ToricTube P.fan P.heightOne ρ := ⟨t.val, t.property.trans_le h⟩

private theorem tubeInclR_injective {r ρ : ℝ} (h : r ≤ ρ) : Function.Injective (tubeInclR P h) :=
  fun a b hab => Subtype.ext (by have h' := congrArg Subtype.val hab; exact h')

private theorem tubeInclR_continuous {r ρ : ℝ} (h : r ≤ ρ) : Continuous (tubeInclR P h) :=
  continuous_induced_rng.2 continuous_subtype_val

/-- The corrected shears at two radii agree on the smaller tube. -/
private theorem shear_restrict {r ρ : ℝ} (hrρ : r ≤ ρ) (C' : Correction g) (hr : r ≤ C'.radius)
    (hρ : ρ ≤ C'.radius) (m : Fin g → ℤ) (t : ToricTube P.fan P.heightOne r) :
    tubeInclR P hrρ (correctedToricAction P.fan P.heightOne P.block P.shears r
        (correctionUnits C' r hr) m t) =
      correctedToricAction P.fan P.heightOne P.block P.shears ρ (correctionUnits C' ρ hρ) m
        (tubeInclR P hrρ t) := by
  apply Subtype.ext
  change toricUnitShear P.fan P.heightOne P.block P.shears r (correctionUnits C' r hr) m t.val =
    toricUnitShear P.fan P.heightOne P.block P.shears ρ (correctionUnits C' ρ hρ) m t.val
  have key : ∀ x : ToricFanSpace P.fan, ‖toricHeight P.fan P.heightOne x‖ < r →
      toricUnitShear P.fan P.heightOne P.block P.shears r (correctionUnits C' r hr) m x =
        toricUnitShear P.fan P.heightOne P.block P.shears ρ (correctionUnits C' ρ hρ) m x := by
    intro x hx
    obtain ⟨i, p, rfl⟩ := toricChartMap_covered P.fan x
    rw [toricUnitShear_chart, toricUnitShear_chart]
    congr 2
    funext j
    unfold toricUnitValue
    rw [dif_pos hx, dif_pos (hx.trans_le hrρ)]
    rfl
  exact key t.val t.property

/-- A continuous injective equivariant map into a properly discontinuous action. -/
private theorem properlyDiscontinuous_of_embedding {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ProperlyDiscontinuousSMul G Y]
    (φ : X → Y) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (heq : ∀ (γ : G) x, φ (γ • x) = γ • φ x) : ProperlyDiscontinuousSMul G X := by
  refine ⟨fun {K L} hK hL => ?_⟩
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (hK.image hφ) (hL.image hφ)).subset ?_
  rintro γ ⟨_, ⟨x, hx, rfl⟩, hxL⟩
  exact ⟨φ (γ • x), ⟨φ x, ⟨x, hx, rfl⟩, (heq γ x).symm⟩, ⟨γ • x, hxL, rfl⟩⟩

variable (C : Correction g) {ρ : ℝ} (hρ : ρ ≤ C.radius) {ε : ℝ}
  (F : FillingData P C ρ hρ ε) {r : ℝ} (hrρ : r ≤ ρ)

include F in
private theorem free_restrict (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
    IsCancelSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne r) := by
  letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun γ t ht => ?_
  have hF := F.free a ha
  letI := correctedAction P (scaledCorrection C a) ρ hρ
  have h1 : γ • tubeInclR P hrρ t = tubeInclR P hrρ t :=
    (shear_restrict P hrρ (scaledCorrection C a) (hrρ.trans hρ) hρ γ.toAdd t).symm.trans
      (congrArg (tubeInclR P hrρ) ht)
  exact IsCancelSMul.eq_one_of_smul h1

include F in
private theorem proper_restrict :
    letI := jointAction P C r (hrρ.trans hρ) ε
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne r × Set.Icc (-ε) (1+ε)) := by
  letI := jointAction P C r (hrρ.trans hρ) ε
  letI := jointAction P C ρ hρ ε
  haveI := F.proper_action
  refine properlyDiscontinuous_of_embedding (Prod.map (tubeInclR P hrρ) id)
    ((tubeInclR_continuous P hrρ).prodMap continuous_id)
    ((tubeInclR_injective P hrρ).prodMap Function.injective_id) fun γ x => ?_
  exact Prod.ext (shear_restrict P hrρ (scaledCorrection C x.2.val) _ _ γ.toAdd x.1) rfl

include F in
private theorem slice_proper_restrict (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne r) := by
  letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
  letI := jointAction P C r (hrρ.trans hρ) ε
  haveI := proper_restrict P C hρ F hrρ
  refine properlyDiscontinuous_of_embedding (fun t => (t, (⟨a, ha⟩ : Set.Icc (-ε) (1+ε))))
    (continuous_id.prodMk continuous_const) (fun s t h => congrArg Prod.fst h) fun γ t => rfl

private theorem tube_instances [Countable ι] (ρ' : ℝ) :
    T2Space (ToricTube P.fan P.heightOne ρ') ∧ SecondCountableTopology (ToricTube P.fan P.heightOne ρ') ∧
      LocallyCompactSpace (ToricTube P.fan P.heightOne ρ') := by
  obtain ⟨h1, h2⟩ := toricFan_hausdorff_secondCountable P.fan
  refine ⟨inferInstanceAs (T2Space {x : ToricFanSpace P.fan // _}),
    Topology.IsInducing.subtypeVal.secondCountableTopology, ?_⟩
  letI := (toricTubeAtlas P.fan P.heightOne ρ').charts
  exact ChartedSpace.locallyCompactSpace (Fin (g+1) → ℂ) _

include F in
/-- The quotient covering of the filled quotient at the smaller radius. -/
private theorem coveringR [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
    IsQuotientCoveringMap (filledMk P (scaledCorrection C a) r (hrρ.trans hρ))
      (Multiplicative (Fin g → ℤ)) := by
  letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
  haveI := free_restrict P C hρ F hrρ a ha
  haveI := slice_proper_restrict P C hρ F hrρ a ha
  haveI := (tube_instances P r).1
  haveI := (tube_instances P r).2.2
  haveI : ContinuousConstSMul (Multiplicative (Fin g → ℤ)) (ToricTube P.fan P.heightOne r) :=
    ⟨fun γ => (correctedToricAction P.fan P.heightOne P.block P.shears r
      (correctionUnits (scaledCorrection C a) r (hrρ.trans hρ)) γ.toAdd).continuous⟩
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private theorem actionR_hol (a : ℝ) (γ : Multiplicative (Fin g → ℤ)) :
    letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
    letI := (toricTubeAtlas P.fan P.heightOne r).charts
    ContMDiff 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (fun x : ToricTube P.fan P.heightOne r => γ • x) :=
  (correctedToricAction_biholomorphic P.fan P.heightOne P.block P.shears r
    (correctionUnits (scaledCorrection C a) r (hrρ.trans hρ)) γ.toAdd).1

include F in
/-- The quotient atlas of the filled quotient at the smaller radius. -/
private def atlasR [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Atlas (Fin (g+1) → ℂ) (Filled P (scaledCorrection C a) r (hrρ.trans hρ)) :=
  letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
  letI := (toricTubeAtlas P.fan P.heightOne r).charts
  haveI := (toricTubeAtlas P.fan P.heightOne r).manifold
  ⟨CoveringQuotient.chartedSpace (E := Fin (g+1) → ℂ) (coveringR P C hρ F hrρ a ha),
    (ComplexManifold.quotient_isManifold (coveringR P C hρ F hrρ a ha)
      (actionR_hol P C hρ hrρ a)).1⟩

include F in
private theorem atlasR_local [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := (toricTubeAtlas P.fan P.heightOne r).charts
    letI := (atlasR (F := F) (hrρ := hrρ) P C hρ a ha).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (filledMk P (scaledCorrection C a) r (hrρ.trans hρ)) := by
  letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
  letI := (toricTubeAtlas P.fan P.heightOne r).charts
  haveI := (toricTubeAtlas P.fan P.heightOne r).manifold
  exact (ComplexManifold.quotient_isManifold (coveringR P C hρ F hrρ a ha)
    (actionR_hol P C hρ hrρ a)).2

include F in
private theorem heightρ_continuous (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Continuous (fun x => (filledHeight P (scaledCorrection C a) ρ hρ x).val) := by
  letI := (F.atlas a ha).charts
  exact (F.height_holomorphic a ha).continuous

include F in
/-- The low part of the filled quotient at the larger radius. -/
private def lowPart (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    TopologicalSpace.Opens (Filled P (scaledCorrection C a) ρ hρ) :=
  ⟨{x | ‖(filledHeight P (scaledCorrection C a) ρ hρ x).val‖ < r},
    isOpen_lt (heightρ_continuous P C hρ F a ha).norm continuous_const⟩

include F in
private theorem sliceRestriction_exists [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    ∃ e : Filled P (scaledCorrection C a) r (hrρ.trans hρ) ≃ₜ lowPart P C hρ F (r := r) a ha,
      Bihol (atlasR (F := F) (hrρ := hrρ) P C hρ a ha).charts
        (restrictedAtlas (F.atlas a ha) (lowPart P C hρ F (r := r) a ha)).charts e ∧
      ∀ t : ToricTube P.fan P.heightOne r,
        (e (filledMk P (scaledCorrection C a) r (hrρ.trans hρ) t)).val =
          filledMk P (scaledCorrection C a) ρ hρ ⟨t.val, t.property.trans_le hrρ⟩ :=
  PeriodRealization.correctedCapRestriction P (scaledCorrection C a) ρ r hρ (hrρ.trans hρ) hrρ
    (F.atlas a ha) (atlasR (F := F) (hrρ := hrρ) P C hρ a ha) (F.quotient_local a ha)
    (atlasR_local (F := F) (hrρ := hrρ) P C hρ a ha) (heightρ_continuous P C hρ F a ha)

/-- The chosen slice restriction. -/
private def sliceE [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Filled P (scaledCorrection C a) r (hrρ.trans hρ) ≃ₜ lowPart P C hρ F (r := r) a ha :=
  Classical.choose (sliceRestriction_exists P C hρ F hrρ a ha)

private theorem sliceE_spec [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Bihol (atlasR (F := F) (hrρ := hrρ) P C hρ a ha).charts
        (restrictedAtlas (F.atlas a ha) (lowPart P C hρ F (r := r) a ha)).charts
        (sliceE P C hρ F hrρ a ha) ∧
      ∀ t : ToricTube P.fan P.heightOne r,
        (sliceE P C hρ F hrρ a ha (filledMk P (scaledCorrection C a) r (hrρ.trans hρ) t)).val =
          filledMk P (scaledCorrection C a) ρ hρ ⟨t.val, t.property.trans_le hrρ⟩ :=
  Classical.choose_spec (sliceRestriction_exists P C hρ F hrρ a ha)

private theorem sliceE_height [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε))
    (x : Filled P (scaledCorrection C a) r (hrρ.trans hρ)) :
    (filledHeight P (scaledCorrection C a) ρ hρ (sliceE P C hρ F hrρ a ha x).val).val =
      (filledHeight P (scaledCorrection C a) r (hrρ.trans hρ) x).val := by
  obtain ⟨t, rfl⟩ : ∃ t, filledMk P (scaledCorrection C a) r (hrρ.trans hρ) t = x := by
    letI := correctedAction P (scaledCorrection C a) r (hrρ.trans hρ)
    exact Quotient.exists_rep x
  rw [(sliceE_spec P C hρ F hrρ a ha).2 t]
  rfl

include F in
private theorem slice_t2 [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    T2Space (Filled P (scaledCorrection C a) r (hrρ.trans hρ)) := by
  haveI := F.hausdorff a ha
  exact (Topology.IsEmbedding.subtypeVal.comp (sliceE P C hρ F hrρ a ha).isEmbedding).t2Space

include F in
private theorem slice_countable [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    SecondCountableTopology (Filled P (scaledCorrection C a) r (hrρ.trans hρ)) := by
  haveI := F.countable a ha
  exact (Topology.IsEmbedding.subtypeVal.comp
    (sliceE P C hρ F hrρ a ha).isEmbedding).secondCountableTopology

private theorem slice_height_hol [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Hol (atlasR (F := F) (hrρ := hrρ) P C hρ a ha).charts complexCharts
      (fun x => (filledHeight P (scaledCorrection C a) r (hrρ.trans hρ) x).val) := by
  have h1 : Hol (restrictedAtlas (F.atlas a ha) (lowPart P C hρ F (r := r) a ha)).charts
      (F.atlas a ha).charts (Subtype.val : lowPart P C hρ F (r := r) a ha → _) := by
    letI := (F.atlas a ha).charts
    exact contMDiff_subtype_val
  have h2 := hol_comp _ _ _ (hol_comp _ _ _ (sliceE_spec P C hρ F hrρ a ha).1.1 h1)
    (F.height_holomorphic a ha)
  have heq : ((fun y => (filledHeight P (scaledCorrection C a) ρ hρ y).val) ∘ Subtype.val ∘
      (sliceE P C hρ F hrρ a ha)) =
      fun x => (filledHeight P (scaledCorrection C a) r (hrρ.trans hρ) x).val :=
    funext fun x => sliceE_height P C hρ F hrρ a ha x
  rw [← heq]
  exact h2

private theorem slice_normal_crossings [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    NormalCrossings (atlasR (F := F) (hrρ := hrρ) P C hρ a ha)
      (fun x => (filledHeight P (scaledCorrection C a) r (hrρ.trans hρ) x).val) := by
  intro x hx
  set e := sliceE P C hρ F hrρ a ha
  have hx' : (filledHeight P (scaledCorrection C a) ρ hρ (e x).val).val = 0 := by
    rw [sliceE_height]; exact hx
  obtain ⟨φ, hxφ, k, hk, hkd, hφ, hφi, hz, hp⟩ := F.normal_crossings a ha (e x).val hx'
  have hc : CrossingAt (F.atlas a ha) (fun y => (filledHeight P (scaledCorrection C a) ρ hρ y).val)
      (e x).val k := ⟨hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩
  rw [← BlockSignReindex.crossingAt_restricted_iff (F.atlas a ha) (lowPart P C hρ F (r := r) a ha)] at hc
  rw [← BlockSignReindex.crossingAt_bihol_iff (atlasR (F := F) (hrρ := hrρ) P C hρ a ha)
    (restrictedAtlas (F.atlas a ha) (lowPart P C hρ F (r := r) a ha)) _ _ e
    (sliceE_spec P C hρ F hrρ a ha).1 (fun y => sliceE_height P C hρ F hrρ a ha y)] at hc
  obtain ⟨hk, hkd, ψ, hxψ, hψ, hψi, hz, hp⟩ := hc
  exact ⟨ψ, hxψ, k, hk, hkd, hψ, hψi, hz, hp⟩

include F in
private theorem slice_proper [Countable ι] (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    IsProperMap (filledHeight P (scaledCorrection C a) r (hrρ.trans hρ)) := by
  let Sr : Set (Metric.ball (0:ℂ) ρ) := {z | ‖z.val‖ < r}
  have hres := (F.proper_height a ha).restrictPreimage Sr
  let Φ : Sr ≃ₜ Metric.ball (0:ℂ) r :=
    { toFun := fun z => ⟨z.val.val, mem_ball_zero_iff.mpr z.property⟩
      invFun := fun z => ⟨⟨z.val, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.property).trans_le hrρ)⟩,
        mem_ball_zero_iff.mp z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hk : IsProperMap (Φ ∘ Sr.restrictPreimage (filledHeight P (scaledCorrection C a) ρ hρ)) :=
    Φ.isProperMap.comp hres
  have hk' : IsProperMap ((Φ ∘ Sr.restrictPreimage (filledHeight P (scaledCorrection C a) ρ hρ)) ∘
      (sliceE P C hρ F hrρ a ha)) := hk.comp (sliceE P C hρ F hrρ a ha).isProperMap
  convert hk' using 1
  funext x
  apply Subtype.ext
  exact (sliceE_height P C hρ F hrρ a ha x).symm

private theorem joint_ccs (ρ' : ℝ) (hρ' : ρ' ≤ C.radius) :
    letI := jointAction P C ρ' hρ' ε
    ContinuousConstSMul (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ' × Set.Icc (-ε) (1+ε)) := by
  letI := jointAction P C ρ' hρ' ε
  exact ⟨fun γ => (joint_continuousR P C ρ' hρ' ε (Multiplicative.toAdd γ)).prodMk continuous_snd⟩

include F in
private theorem jhp_continuous : Continuous (jointHeightParameter P C ρ hρ ε) :=
  F.joint_proper.continuous

include F in
/-- The low part of the joint quotient at the larger radius. -/
private def lowJoint : TopologicalSpace.Opens (JointFilled P C ρ hρ ε) :=
  ⟨{y | ‖(jointHeightParameter P C ρ hρ ε y).1.val‖ < r},
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp (jhp_continuous P C hρ F)))) continuous_const⟩

private theorem tubeInclR_isOpenEmbedding {r' ρ' : ℝ} (h : r' ≤ ρ') :
    IsOpenEmbedding (tubeInclR P h) := by
  letI := (toricFanAtlas P.fan).charts
  have hopen : ∀ σ : ℝ, IsOpen {x : ToricFanSpace P.fan | ‖toricHeight P.fan P.heightOne x‖ < σ} :=
    fun σ => isOpen_lt (toricHeight_holomorphic P.fan P.heightOne).continuous.norm continuous_const
  have hρ' : IsOpenEmbedding (Subtype.val : ToricTube P.fan P.heightOne ρ' → ToricFanSpace P.fan) :=
    (hopen ρ').isOpenEmbedding_subtypeVal
  have hr' : IsOpenEmbedding (Subtype.val : ToricTube P.fan P.heightOne r' → ToricFanSpace P.fan) :=
    (hopen r').isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.of_comp_iff _ hρ').1 hr'

include F in
/-- The joint quotient at the smaller radius is the low part of the joint quotient. -/
private def jointE : JointFilled P C r (hrρ.trans hρ) ε ≃ₜ lowJoint P C hρ F (r := r) := by
  letI := jointAction P C r (hrρ.trans hρ) ε
  letI := jointAction P C ρ hρ ε
  haveI := joint_ccs P C (ε := ε) r (hrρ.trans hρ)
  haveI := joint_ccs P C (ε := ε) ρ hρ
  have hincl : IsOpenEmbedding (Prod.map (tubeInclR P hrρ) (id : Set.Icc (-ε) (1+ε) → _)) :=
    (tubeInclR_isOpenEmbedding P hrρ).prodMap IsOpenEmbedding.id
  have hequi : ∀ (γ : Multiplicative (Fin g → ℤ)) (x : ToricTube P.fan P.heightOne r × Set.Icc (-ε) (1+ε)),
      Prod.map (tubeInclR P hrρ) id (γ • x) = γ • Prod.map (tubeInclR P hrρ) id x := fun γ x =>
    Prod.ext (shear_restrict P hrρ (scaledCorrection C x.2.val) _ _ γ.toAdd x.1) rfl
  let p : ToricTube P.fan P.heightOne r × Set.Icc (-ε) (1+ε) → lowJoint P C hρ F (r := r) :=
    fun x => ⟨Quotient.mk _ (Prod.map (tubeInclR P hrρ) id x), x.1.property⟩
  have hmk : IsOpenMap (Quotient.mk (MulAction.orbitRel (Multiplicative (Fin g → ℤ))
      (ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)))) := isOpenMap_quotient_mk'_mul
  exact ComplexManifold.orbitHomeomorph (G := Multiplicative (Fin g → ℤ)) p
    ((continuous_quot_mk.comp hincl.continuous).subtype_mk _)
    (by
      intro W hW
      have himg : p '' W = Subtype.val ⁻¹' (Quotient.mk _ '' (Prod.map (tubeInclR P hrρ) id '' W)) := by
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨x, hx, hxy⟩
          rw [← hxy]
          exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, hxy⟩
          exact ⟨x, hx, Subtype.ext hxy⟩
      rw [himg]
      exact (hmk _ (hincl.isOpenMap _ hW)).preimage continuous_subtype_val)
    (by
      rintro ⟨y, hy⟩
      obtain ⟨⟨t, a⟩, rfl⟩ := Quotient.mk_surjective y
      exact ⟨(⟨t.val, hy⟩, a), rfl⟩)
    (by
      intro x y
      constructor
      · intro hxy
        have h1 := congrArg Subtype.val hxy
        obtain ⟨γ, hγ⟩ := Quotient.exact h1.symm
        refine ⟨γ, ((tubeInclR_injective P hrρ).prodMap Function.injective_id) ?_⟩
        rw [hequi]
        exact hγ.symm
      · rintro ⟨γ, rfl⟩
        apply Subtype.ext
        change Quotient.mk _ (Prod.map (tubeInclR P hrρ) id x) =
          Quotient.mk _ (Prod.map (tubeInclR P hrρ) id (γ • x))
        rw [hequi]
        exact Quotient.sound ⟨γ⁻¹, by
          show γ⁻¹ • γ • Prod.map (tubeInclR P hrρ) id x = _
          rw [inv_smul_smul]⟩)

private theorem jointE_mk (x : ToricTube P.fan P.heightOne r × Set.Icc (-ε) (1+ε)) :
    ((jointE P C hρ F hrρ) (letI := jointAction P C r (hrρ.trans hρ) ε; Quotient.mk _ x)).val =
      (letI := jointAction P C ρ hρ ε; Quotient.mk _ (Prod.map (tubeInclR P hrρ) id x)) := rfl

private theorem jointE_hp (y : JointFilled P C r (hrρ.trans hρ) ε) :
    (jointHeightParameter P C ρ hρ ε (jointE P C hρ F hrρ y).val).1.val =
        (jointHeightParameter P C r (hrρ.trans hρ) ε y).1.val ∧
      (jointHeightParameter P C ρ hρ ε (jointE P C hρ F hrρ y).val).2 =
        (jointHeightParameter P C r (hrρ.trans hρ) ε y).2 := by
  obtain ⟨x, rfl⟩ : ∃ x, (letI := jointAction P C r (hrρ.trans hρ) ε; Quotient.mk _ x) = y := by
    letI := jointAction P C r (hrρ.trans hρ) ε
    exact Quotient.exists_rep y
  rw [jointE_mk]
  exact ⟨rfl, rfl⟩

include F in
private theorem joint_proper_restrict : IsProperMap (jointHeightParameter P C r (hrρ.trans hρ) ε) := by
  let SJ : Set (Metric.ball (0:ℂ) ρ × Set.Icc (-ε) (1+ε)) := {z | ‖z.1.val‖ < r}
  have hres := F.joint_proper.restrictPreimage SJ
  let Φ : SJ ≃ₜ Metric.ball (0:ℂ) r × Set.Icc (-ε) (1+ε) :=
    { toFun := fun z => (⟨z.val.1.val, mem_ball_zero_iff.mpr z.property⟩, z.val.2)
      invFun := fun z => ⟨(⟨z.1.val, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp z.1.property).trans_le hrρ)⟩,
        z.2), mem_ball_zero_iff.mp z.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _ }
  have hk : IsProperMap ((Φ ∘ SJ.restrictPreimage (jointHeightParameter P C ρ hρ ε)) ∘
      (jointE P C hρ F hrρ)) := (Φ.isProperMap.comp hres).comp (jointE P C hρ F hrρ).isProperMap
  convert hk using 1
  funext y
  exact Prod.ext (Subtype.ext (jointE_hp P C hρ F hrρ y).1.symm) (jointE_hp P C hρ F hrρ y).2.symm

include F in
/-- The low part of the open joint quotient at the larger radius. -/
private def lowJointOpen : TopologicalSpace.Opens (JointOpen P C ρ hρ ε) :=
  ⟨{y | ‖(jointHeightParameter P C ρ hρ ε y.val).1.val‖ < r},
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp
      ((jhp_continuous P C hρ F).comp continuous_subtype_val)))) continuous_const⟩

private theorem jointOpenE_mem (x : JointOpen P C r (hrρ.trans hρ) ε) :
    (jointHeightParameter P C ρ hρ ε (jointE P C hρ F hrρ x.val).val).2.val ∈ Set.Ioo (-ε) (1+ε) := by
  rw [(jointE_hp P C hρ F hrρ x.val).2]
  exact x.property

private theorem jointOpenE_mem' (v : lowJointOpen P C hρ F (r := r)) :
    (jointHeightParameter P C r (hrρ.trans hρ) ε
      ((jointE P C hρ F hrρ).symm ⟨v.val.val, v.property⟩)).2.val ∈ Set.Ioo (-ε) (1+ε) := by
  rw [← (jointE_hp P C hρ F hrρ _).2, Homeomorph.apply_symm_apply]
  exact v.val.property

private theorem jointOpenE_inv_cont :
    Continuous (fun v : lowJointOpen P C hρ F (r := r) =>
      (⟨(jointE P C hρ F hrρ).symm ⟨v.val.val, v.property⟩, jointOpenE_mem' P C hρ F hrρ v⟩ :
        JointOpen P C r (hrρ.trans hρ) ε)) := by
  have h1 : Continuous (fun v : lowJointOpen P C hρ F (r := r) => v.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((jointE P C hρ F hrρ).symm.continuous.comp (h1.subtype_mk _)).subtype_mk _

/-- The open joint quotient at the smaller radius is the low part of the open joint quotient. -/
private def jointOpenE : JointOpen P C r (hrρ.trans hρ) ε ≃ₜ lowJointOpen P C hρ F (r := r) where
  toFun x := ⟨⟨(jointE P C hρ F hrρ x.val).val, jointOpenE_mem P C hρ F hrρ x⟩,
    (jointE P C hρ F hrρ x.val).property⟩
  invFun v := ⟨(jointE P C hρ F hrρ).symm ⟨v.val.val, v.property⟩, jointOpenE_mem' P C hρ F hrρ v⟩
  left_inv x := by
    apply Subtype.ext
    change (jointE P C hρ F hrρ).symm (jointE P C hρ F hrρ x.val) = x.val
    exact Homeomorph.symm_apply_apply _ _
  right_inv v := by
    apply Subtype.ext
    apply Subtype.ext
    change ((jointE P C hρ F hrρ) ((jointE P C hρ F hrρ).symm ⟨v.val.val, v.property⟩)).val = v.val.val
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp ((jointE P C hρ F hrρ).continuous.comp continuous_subtype_val)
  continuous_invFun := jointOpenE_inv_cont P C hρ F hrρ

private theorem jointOpenE_hp (x : JointOpen P C r (hrρ.trans hρ) ε) :
    (jointHeightParameter P C ρ hρ ε (jointOpenE P C hρ F hrρ x).val.val).1.val =
        (jointHeightParameter P C r (hrρ.trans hρ) ε x.val).1.val ∧
      (jointHeightParameter P C ρ hρ ε (jointOpenE P C hρ F hrρ x).val.val).2.val =
        (jointHeightParameter P C r (hrρ.trans hρ) ε x.val).2.val :=
  ⟨(jointE_hp P C hρ F hrρ x.val).1, congrArg Subtype.val (jointE_hp P C hρ F hrρ x.val).2⟩

include F in
private theorem joint_t2_restrict : T2Space (JointOpen P C r (hrρ.trans hρ) ε) := by
  haveI := F.joint_hausdorff
  exact (Topology.IsEmbedding.subtypeVal.comp (jointOpenE P C hρ F hrρ).isEmbedding).t2Space

include F in
private theorem joint_sc_restrict : SecondCountableTopology (JointOpen P C r (hrρ.trans hρ) ε) := by
  haveI := F.joint_countable
  exact (Topology.IsEmbedding.subtypeVal.comp
    (jointOpenE P C hρ F hrρ).isEmbedding).secondCountableTopology

include F in
/-- The transported joint charts at the smaller radius. -/
@[instance_reducible]
private def jointChartsR : ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen P C r (hrρ.trans hρ) ε) :=
  letI := F.joint_charts
  ManifoldAtlasTransport.chartedSpace (H := (Fin (g+1) → ℂ) × ℝ) (jointOpenE P C hρ F hrρ).symm

private theorem jointSmoothR : letI := jointChartsR P C hρ F hrρ
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen P C r (hrρ.trans hρ) ε) := by
  letI := F.joint_charts
  haveI := F.joint_smooth
  exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (jointOpenE P C hρ F hrρ).symm

private theorem jointProductR : letI := jointChartsR P C hρ F hrρ
    ∀ x : JointOpen P C r (hrρ.trans hρ) ε,
      ∃ e : OpenPartialHomeomorph (JointOpen P C r (hrρ.trans hρ) ε) ((Fin (g+1) → ℂ) × ℝ),
        x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source,
          (jointHeightParameter P C r (hrρ.trans hρ) ε y.val).1.val = ∏ i, (e y).1 i ∧
          (jointHeightParameter P C r (hrρ.trans hρ) ε y.val).2.val = (e y).2 := by
  let J := jointOpenE P C hρ F hrρ
  letI := F.joint_charts
  haveI := F.joint_smooth
  letI := jointChartsR P C hρ F hrρ
  obtain ⟨d, hd⟩ := ComplexManifold.real_transport_diffeomorph
    (E := (Fin (g+1) → ℂ) × ℝ) (n := ∞) J.symm
  intro x
  obtain ⟨e, hx, he, hes, hprod⟩ := F.joint_product (J x).val
  have hne : Nonempty (lowJointOpen P C hρ F (r := r)) := ⟨J x⟩
  let eV := e.subtypeRestr hne
  have hsV : eV.source = Subtype.val ⁻¹' e.source := e.subtypeRestr_source hne
  have heV : ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ eV eV.source := by
    refine he.comp contMDiff_subtype_val.contMDiffOn ?_
    intro y hy; rw [hsV] at hy; exact hy
  have heVs : ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ eV.symm eV.target := by
    intro w hw
    rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine ((hes.mono (e.subtypeRestr_target_subset hne)) w hw).congr (fun y hy => ?_) ?_
    · exact e.subtypeRestr_symm_apply hne hy
    · exact e.subtypeRestr_symm_apply hne hw
  have hJ : ∀ y, (J y : lowJointOpen P C hρ F (r := r)) = d.symm y := by
    intro y
    rw [← Diffeomorph.coe_toHomeomorph_symm, hd, Homeomorph.symm_symm]
  have hJs : ∀ y, (J.symm y : JointOpen P C r (hrρ.trans hρ) ε) = d y := by
    intro y
    rw [← Diffeomorph.coe_toHomeomorph, hd]
  have hsrc : (J.toOpenPartialHomeomorph.trans eV).source = J ⁻¹' eV.source := by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, Set.univ_inter]
  have htgt : (J.toOpenPartialHomeomorph.trans eV).target = eV.target := by
    rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Set.preimage_univ, Set.inter_univ]
  have happ : ⇑(J.toOpenPartialHomeomorph.trans eV) = eV ∘ J := by
    rw [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply]
  have hsymm : ⇑(J.toOpenPartialHomeomorph.trans eV).symm = J.symm ∘ eV.symm := by
    rw [OpenPartialHomeomorph.coe_trans_symm, Homeomorph.toOpenPartialHomeomorph_symm_apply]
  refine ⟨J.toOpenPartialHomeomorph.trans eV, ?_, ?_, ?_, ?_⟩
  · rw [hsrc, Set.mem_preimage, hsV]
    exact hx
  · have h1 : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (J : JointOpen P C r (hrρ.trans hρ) ε → lowJointOpen P C hρ F (r := r)) :=
      d.symm.contMDiff.congr hJ
    rw [hsrc, happ]
    exact heV.comp h1.contMDiffOn subset_rfl
  · have h1 : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (J.symm : lowJointOpen P C hρ F (r := r) → JointOpen P C r (hrρ.trans hρ) ε) :=
      d.contMDiff.congr hJs
    rw [htgt, hsymm]
    exact h1.comp_contMDiffOn heVs
  · intro y hy
    rw [hsrc] at hy
    have h := hprod (J y).val (by rw [hsV] at hy; exact hy)
    obtain ⟨h1, h2⟩ := jointOpenE_hp P C hρ F hrρ y
    rw [h1, h2] at h
    rw [happ]
    exact h

/-- Filling data restrict to every smaller positive radius. -/
private def fillingRestrict [Countable ι] (hr0 : 0 < r) :
    FillingData P C r (hrρ.trans hρ) ε where
  positive := hr0
  nondegenerate := fun a ha ζ hζ => F.nondegenerate a ha ζ (by
    refine lt_of_le_of_lt ?_ hζ
    have := Real.log_le_log hr0 hrρ
    have hpi := Real.pi_pos
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))
  free := free_restrict (F := F) (hrρ := hrρ) P C hρ
  proper_action := proper_restrict (F := F) (hrρ := hrρ) P C hρ
  atlas := fun a ha => atlasR (F := F) (hrρ := hrρ) P C hρ a ha
  hausdorff := fun a ha => slice_t2 (F := F) (hrρ := hrρ) P C hρ a ha
  countable := fun a ha => slice_countable (F := F) (hrρ := hrρ) P C hρ a ha
  quotient_holomorphic := fun a ha => by
    letI := (toricTubeAtlas P.fan P.heightOne r).charts
    letI := (atlasR (F := F) (hrρ := hrρ) P C hρ a ha).charts
    exact IsLocalDiffeomorph.contMDiff (atlasR_local (F := F) (hrρ := hrρ) P C hρ a ha)
  quotient_local := fun a ha => atlasR_local (F := F) (hrρ := hrρ) P C hρ a ha
  height_holomorphic := fun a ha => slice_height_hol (F := F) (hrρ := hrρ) P C hρ a ha
  normal_crossings := fun a ha => slice_normal_crossings (F := F) (hrρ := hrρ) P C hρ a ha
  proper_height := fun a ha => slice_proper (F := F) (hrρ := hrρ) P C hρ a ha
  joint_proper := joint_proper_restrict (F := F) (hrρ := hrρ) P C hρ
  joint_hausdorff := joint_t2_restrict (F := F) (hrρ := hrρ) P C hρ
  joint_countable := joint_sc_restrict (F := F) (hrρ := hrρ) P C hρ
  joint_charts := jointChartsR (F := F) (hrρ := hrρ) P C hρ
  joint_smooth := jointSmoothR (F := F) (hrρ := hrρ) P C hρ
  joint_product := jointProductR (F := F) (hrρ := hrρ) P C hρ

/-- The cones of a periodic fan are countable. -/
private theorem fan_countable' (Q : PeriodicFan g ι) : Countable ι := by
  obtain ⟨J, hJ⟩ := Q.finite_mod_translation
  have hs : Function.Surjective (fun p : J × (Fin g → ℤ) =>
      Q.shears.permutation (Multiplicative.ofAdd p.2) p.1.val) := by
    intro i
    obtain ⟨j, hj, m, hm⟩ := hJ i
    exact ⟨(⟨j, hj⟩, m), hm⟩
  exact hs.countable

end FillingRestrict

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem smaller_radius {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) (r : ℝ) (hr : 0 < r) (h : r ≤ R.value) :
    ∃ r' : Radius P, r'.value = r := by
  haveI := fan_countable' D.fan
  refine ⟨⟨r, hr, h.trans R.smaller, ?_,
    fillingRestrict (F := R.filling) (hrρ := h) D.fan P.correction R.smaller hr⟩, rfl⟩
  refine lt_of_lt_of_le R.cusp_small ?_
  have := Real.log_le_log hr h
  have hpi := Real.pi_pos
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)
end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

section Density

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base}

private theorem dense_nonzero : Dense {w : Fin 3 → ℂ | ∀ i, w i ≠ 0} := by
  have : {w : Fin 3 → ℂ | ∀ i, w i ≠ 0} = Set.pi Set.univ (fun _ => ({0}ᶜ : Set ℂ)) := by
    ext w
    simp
  rw [this]
  exact dense_pi Set.univ fun _ _ => dense_compl_singleton 0

/-- The points of nonzero height are dense in the cap. -/
private theorem height_ne_dense (R : Radius P) : Dense {x : Cap R | capHeight R x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨y, hy⟩
  by_cases hy0 : capHeight R y = 0
  · obtain ⟨φ, hyφ, k, -, -, -, -, -, hprod⟩ := R.filling.normal_crossings 1 (by norm_num) y hy0
    have hopen : IsOpen (φ '' (W ∩ φ.source)) := by
      rw [Set.inter_comm]
      exact φ.isOpen_image_source_inter hW
    have hne : (φ '' (W ∩ φ.source)).Nonempty := ⟨φ y, y, ⟨hy, hyφ⟩, rfl⟩
    obtain ⟨w, hwU, hw⟩ := dense_nonzero.inter_open_nonempty _ hopen hne
    obtain ⟨x, ⟨hxW, hxs⟩, rfl⟩ := hwU
    refine ⟨x, hxW, ?_⟩
    have h1 : (filledHeight D.fan (scaledCorrection P.correction 1) R.value R.smaller x).val =
        ∏ i : Fin (2+1) with i.val < k, φ x i := hprod x hxs
    change (filledHeight D.fan (scaledCorrection P.correction 1) R.value R.smaller x).val ≠ 0
    refine fun h0 => ?_
    rw [h0] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => hw i) h1.symm
  · exact ⟨y, hy, hy0⟩

end Density

end AnalyticAssembly

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

/-- A period extension restricts to a higher part of the cusp. -/
private def extensionRestrict {g : ℕ} {hg : 0 < g}
    {S : Type u} [TopologicalSpace S] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V W : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {a : Atlas E S} {R : RealForm V W}
    {coord : W ≃L[ℂ] ((Fin g → ℂ) × (Fin g → ℂ))}
    {block : Matrix (Fin g) (Fin g) ℤ} {C : Correction g}
    {Y Y' : ℝ} (hYY : Y ≤ Y') {cusp : LogStrip Y → S}
    (ext : PeriodGerm.Extension hg a R coord block C Y cusp) :
    PeriodGerm.Extension hg a R coord block C Y'
      (fun ζ => cusp ⟨ζ.val, lt_of_le_of_lt hYY ζ.property⟩) where
  disc ζ := ext.disc ⟨ζ.val, lt_of_le_of_lt hYY ζ.property⟩
  periods := ext.periods
  matrix := ext.matrix
  formula := ext.formula
  cusp_kernel ζ := ext.cusp_kernel ⟨ζ.val, lt_of_le_of_lt hYY ζ.property⟩

section Germ

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B}

/-- Inputs with the same period germ have the same period planes. -/
private theorem planes_of_germ [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    (P Q : Input D base) (h : PeriodGerm.SameGerm P.correction Q.correction) :
    P.extension.periods.plane = Q.extension.periods.plane := by
  set Y := max P.cuspHeight Q.cuspHeight
  have hle : logStripOpen Y ≤ logStripOpen base.height := fun ζ hζ =>
    lt_of_le_of_lt P.cusp_smaller (lt_of_le_of_lt (le_max_left _ _) hζ)
  have hcusp : IsOpenEmbedding (fun ζ : LogStrip Y =>
      base.cusp ⟨ζ.val, lt_of_le_of_lt P.cusp_smaller (lt_of_le_of_lt (le_max_left _ _) ζ.property)⟩) :=
    base.cusp_open.comp (TopologicalSpace.Opens.isOpenEmbedding_of_le hle)
  exact PeriodGerm.extension_unique (by decide) base.coverAtlas (normalizedRealForm 2)
    (ContinuousLinearEquiv.refl ℂ ComplexFibre) D.block P.correction Q.correction Y _ hcusp
    (extensionRestrict (le_max_left _ _) P.extension) (extensionRestrict (le_max_right _ _) Q.extension) h

/-- The identity isomorphism of two inputs with the same period germ. -/
private def germIso [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    (P Q : Input D base) (h : PeriodGerm.SameGerm P.correction Q.correction) : Iso P Q where
  marked := MarkedFunctor.identity D
  base_action := fun _ _ => rfl
  cover_atlas := rfl
  compact_atlas := rfl
  base_projection := rfl
  cusp_height := rfl
  cusp_map := HEq.rfl
  disc := rfl
  periods := fun z => congrFun (planes_of_germ P Q h) z
  correction := h

private theorem germIso_open [T2Space S] [SecondCountableTopology S] [ConnectedSpace S]
    (P Q : Input D base) (h : PeriodGerm.SameGerm P.correction Q.correction) (x : Open P) :
    openMap (germIso P Q h) x = x := by
  obtain ⟨⟨z, v⟩, rfl⟩ := openMk_surjective'' P x
  change openMap (germIso P Q h) (openMk P z v) = openMk P z v
  rw [openMap_mk]
  rfl

end Germ

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem germComparison {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] [ConnectedSpace S]
    (P Q : Input D base) (h : PeriodGerm.SameGerm P.correction Q.correction)
    (R : Radius P) (R' : Radius Q) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hR : r ≤ R.value, ∃ hR' : r ≤ R'.value,
      (∀ q : ℂ, ‖q‖ < r → P.correction.value q = Q.correction.value q) ∧
      ∃ e : Space R ≃ₜ Space R', Bihol (atlas R).charts (atlas R').charts e ∧
        (∀ x, projection R' (e x) = projection R x) ∧
        (∀ x : Open P, e (inOpen R x) = inOpen R' x) ∧
        ∀ x : ToricTube D.fan.fan D.fan.heightOne r,
          e (inCap R (filledMk D.fan (scaledCorrection P.correction 1) R.value R.smaller
              ⟨x.val,x.property.trans_le hR⟩)) =
            inCap R' (filledMk D.fan (scaledCorrection Q.correction 1) R'.value R'.smaller
              ⟨x.val,x.property.trans_le hR'⟩) := by
  let f := germIso P Q h
  have hagree : ∀ q : ℂ, ‖q‖ < min R.value R'.value → P.correction.value q = Q.correction.value q :=
    fun q hq => PeriodGerm.sameGerm_values P.correction Q.correction h q
      (lt_of_lt_of_le (lt_of_lt_of_le hq (min_le_left _ _)) R.smaller)
      (lt_of_lt_of_le (lt_of_lt_of_le hq (min_le_right _ _)) R'.smaller)
  refine ⟨min R.value R'.value, lt_min R.positive R'.positive, min_le_left _ _, min_le_right _ _,
    hagree, ?_⟩
  rcases le_total R.value R'.value with hRR | hRR
  · obtain ⟨R'', hR''⟩ := smaller_radius R' R.value R.positive hRR
    have hv : R.value = R''.value := hR''.symm
    have hv' : R''.value ≤ R'.value := hR'' ▸ hRR
    refine ⟨(map f R R'' hv).trans (shrink R'' R' hv'), ?_, ?_, ?_, ?_⟩
    · exact Bihol.trans _ _ _ (map_values f R R'' hv).2.2.2 (shrink_values R'' R' hv').1
    · intro x
      change projection R' (shrink R'' R' hv' (map f R R'' hv x)) = _
      rw [(shrink_values R'' R' hv').2.2.2, (map_values f R R'' hv).2.2.1]
    · intro x
      change shrink R'' R' hv' (map f R R'' hv (inOpen R x)) = _
      rw [(map_values f R R'' hv).1, (shrink_values R'' R' hv').2.1, germIso_open]
    · intro x
      change shrink R'' R' hv' (map f R R'' hv (inCap R _)) = _
      rw [(map_values f R R'' hv).2.1, (shrink_values R'' R' hv').2.2.1, capMap_mk' f R R'' hv x.val,
        capInclusion_mk]
      congr 2
      exact Subtype.ext (tube_cast_same hv _ _)
  · obtain ⟨R'', hR''⟩ := smaller_radius R R'.value R'.positive hRR
    have hv : R''.value = R'.value := hR''
    have hv' : R''.value ≤ R.value := hR'' ▸ hRR
    refine ⟨(shrink R'' R hv').symm.trans (map f R'' R' hv), ?_, ?_, ?_, ?_⟩
    · exact Bihol.trans _ _ _ (Bihol.symm _ _ (shrink_values R'' R hv').1)
        (map_values f R'' R' hv).2.2.2
    · intro x
      change projection R' (map f R'' R' hv ((shrink R'' R hv').symm x)) = _
      rw [(map_values f R'' R' hv).2.2.1]
      conv_rhs => rw [← (shrink R'' R hv').apply_symm_apply x]
      rw [(shrink_values R'' R hv').2.2.2]
    · intro x
      have h1 : (shrink R'' R hv').symm (inOpen R x) = inOpen R'' x := by
        rw [Homeomorph.symm_apply_eq, (shrink_values R'' R hv').2.1]
      change map f R'' R' hv ((shrink R'' R hv').symm (inOpen R x)) = _
      rw [h1, (map_values f R'' R' hv).1, germIso_open]
    · intro x
      have hx : ‖toricHeight D.fan.fan D.fan.heightOne x.val‖ < R''.value := by
        rw [hR'']; exact lt_of_lt_of_le x.property (min_le_right _ _)
      have h1 : (shrink R'' R hv').symm (inCap R (filledMk D.fan (scaledCorrection P.correction 1)
          R.value R.smaller ⟨x.val, x.property.trans_le (min_le_left _ _)⟩)) =
          inCap R'' (filledMk D.fan (scaledCorrection P.correction 1) R''.value R''.smaller
            ⟨x.val, hx⟩) := by
        rw [Homeomorph.symm_apply_eq, (shrink_values R'' R hv').2.2.1, capInclusion_mk' R'' R hv' x.val hx]
      change map f R'' R' hv ((shrink R'' R hv').symm (inCap R _)) = _
      rw [h1, (map_values f R'' R' hv).2.1, capMap_mk' f R'' R' hv x.val hx]
      congr 2
      exact Subtype.ext (tube_cast_same hv _ _)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem germComparison_unique {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type u} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B] [CompactSpace B] {P Q : Input D base}
    (R : Radius P) (R' : Radius Q) (e f : Space R ≃ₜ Space R')
    (he : ∀ x : Open P, e (inOpen R x) = inOpen R' x)
    (hf : ∀ x : Open P, f (inOpen R x) = inOpen R' x) : e = f := by
  haveI : T2Space (Space R') := (assembly_properties R').2.1
  have hcl : ∀ z : Space R, z ∈ closure (Set.range (inOpen R)) := by
    intro z
    rcases _root_.Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
    · exact subset_closure ⟨x, rfl⟩
    · have hsub : inCap R '' {x : Cap R | capHeight R x ≠ 0} ⊆ Set.range (inOpen R) := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ Set.range (fun a : endOpen R => (attachment R a).val) := by
          rw [range_attachment]; exact hx
        obtain ⟨a, rfl⟩ := hx'
        exact ⟨a.val, _root_.Glue.inl_eq_inr _ _ a⟩
      have hcont : Continuous (inCap R) := _root_.Glue.continuous_inr _ _
      have h1 : inCap R y ∈ inCap R '' closure {x : Cap R | capHeight R x ≠ 0} := by
        rw [(height_ne_dense R).closure_eq]
        exact ⟨y, trivial, rfl⟩
      exact closure_mono hsub (image_closure_subset_closure_image hcont h1)
  have hdense : Dense (Set.range (inOpen R)) := fun z => hcl z
  have heq : (e : Space R → Space R') = f :=
    Continuous.ext_on hdense e.continuous f.continuous (by
      rintro _ ⟨x, rfl⟩
      rw [he, hf])
  exact Homeomorph.ext (congrFun heq)
end AnalyticAssembly
end RealizationFunctor
