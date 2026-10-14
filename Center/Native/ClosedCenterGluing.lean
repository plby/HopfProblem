/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic
import Center.Native.ClosedCenter
import Center.Native.CuspEndProper
import Center.Native.CuspStabilizer
import Center.Native.CompactCore
import Center.Native.BaseCuspEnd
import Lib.Topology.Gluing.OpenEmbedding
import Center.Native.CuspEndFundamentalGroup

/-!
# The closed center as a gluing: `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`

The paper's Construction 2.7 glues the cusp cap `N₀` to the open center `X°` along the mapping
torus `MT(g₀)` of the affine cusp map `g₀ : x ↦ M₀ x + c₀`, through the standard overlap `φ₀`
precomposed with the framing shear `s_ℓ`.  This module makes the gluing a definition and proves
its topology:

* `CuspCapData`: the cusp end of `X°` as an open embedding `cuspEnd : MT(g₀) × (0,1) → X°`
  (the paper's `φ₀`) whose inner half `t ≤ 1/2` is closed (the end is proper) and whose inner
  half `t < 1/2` has compact complement (the compact core); the **open** cap `N₀` as a Hausdorff
  second-countable space with an open collar `collar : MT(g₀) × (0,1) → N₀` whose outer half
  `t ≥ 1/2` is closed and whose outer half `t > 1/2` has compact complement (the inner cap).
  It is **built** (`CuspData.toCuspCapData`) from the placeholder `CuspData` (P3): a horoball
  radius `R` with precise invariance of `B_R` under `⟨a₀⟩ ≤ Γ` (P3a), the cap with its collar
  (P3b), and the compact core as the complement of the image of `B_{2R}` (P3c) — the cusp end
  itself is the horoball quotient of `Center/Native/CuspEnd.lean`, whose identification with
  `MT(g₀) × (0,1)` is proved, and the closedness of its inner half follows from P3a
  (`Center/Native/CuspEndProper.lean`).
* `Glued D ℓ = Glue cuspEnd (collar ∘ s_ℓ⁻¹)`: the gluing of `Lib/Topology/Gluing/OpenEmbedding.lean`
  along `cuspEnd (s_ℓ q) ~ collar q`, i.e. the transition from the collar of the cap to the open
  center is the paper's `φ_ℓ = φ₀ ∘ s_ℓ` (eq. (2.16)) with `φ₀ = cuspEnd` — **the shear `s_ℓ` of
  `Center/Native/CuspShear.lean` enters here**, so the family is a genuine function of the
  framing `ℓ`.  (Until round 9 the shear stood on the other side, `cuspEnd q ~ collar (s_ℓ q)`,
  which is the paper's `X_{-ℓ}`; the fundamental-group computation of
  `Center/Native/ClosedCenterFundamentalGroup.lean`, `π₁(X_ℓ) ↠ ℤ/|12ℓ - 1|`, fixed the side.)
* The topology of `X_ℓ` is **proved** (the former placeholder P3′): Hausdorff (from the
  Hausdorffness of `X°`, i.e. P2′, and the gluing lemma with the two closed halves), second
  countable, compact, with `X° → X_ℓ` an open embedding whose complement (the inner cap) is
  compact.
* `CuspCapData.toClosedCenter`: a `ClosedCenter` from these data together with the smooth
  structure of the zero member (P4).
* The compactified base `CompactBase = ℍ/Γ ∪ {cusp}` is the one-point compactification
  `OnePoint BaseOrbifold`; the cap projects to it with the core at the cusp point
  (`capProjection`, part of P3b), compatibly with the cusp end of the base over which the cusp
  end of `X°` lies (`baseEnd`, proved for the horoball quotient in `BaseCuspEnd.lean`); the
  projections of `X°` and of the cap glue to the continuous `projection ℓ : X_ℓ → CompactBase`,
  the paper's `f : X_ℓ → S²` (its target identified with `S²` only through the fundamental
  domain, part of P9).

The cap must be the open cap: with a compact cap containing its boundary, a sequence going out
the collar (`t → 1`) would converge both in `X°` (to the boundary horocycle) and in the cap, and
the gluing would not be Hausdorff.
-/

open Topology Set
open scoped ContDiff

noncomputable section

namespace Center.Native

/-- The compactified base `ℍ/Γ ∪ {cusp}`, the one-point compactification of the base orbifold. -/
abbrev CompactBase := OnePoint BaseOrbifold

/-- The cusp point of the compactified base. -/
def cuspPoint : CompactBase := OnePoint.infty

/-- The cusp-cap data of the paper's Constructions 2.5–2.7; built from `CuspData` below. -/
structure CuspCapData where
  /-- The cusp end of the open center, parametrised by the mapping torus of the affine cusp map
  `g₀` and a collar coordinate (`Center.Native.cuspEnd`, the horoball quotient). -/
  cuspEnd : MappingTorus × Collar → OpenCenter
  cuspEnd_isOpenEmbedding : IsOpenEmbedding cuspEnd
  /-- The inner half `t ≤ 1/2` of the cusp end is closed in `X°`: the end is proper. -/
  isClosed_inner : IsClosed (cuspEnd '' {q | (q.2 : ℝ) ≤ 1 / 2})
  /-- The compact core: the complement of the inner half `t < 1/2` of the cusp end is compact. -/
  isCompact_core : IsCompact (cuspEnd '' {q | (q.2 : ℝ) < 1 / 2})ᶜ
  /-- The open toric cusp cap `N₀`. -/
  Cap : Type
  [topologicalSpace : TopologicalSpace Cap]
  [t2Space : T2Space Cap]
  [secondCountableTopology : SecondCountableTopology Cap]
  /-- The collar of the end of the open cap. -/
  collar : MappingTorus × Collar → Cap
  collar_isOpenEmbedding : IsOpenEmbedding collar
  /-- The outer half `t ≥ 1/2` of the collar is closed in the open cap. -/
  isClosed_outer : IsClosed (collar '' {q | 1 / 2 ≤ (q.2 : ℝ)})
  /-- The inner cap, the complement of the outer half `t > 1/2` of the collar, is compact. -/
  isCompact_innerCap : IsCompact (collar '' {q | 1 / 2 < (q.2 : ℝ)})ᶜ
  /-- The cusp end of the base over which the cusp end of `X°` lies. -/
  baseEnd : MappingTorus × Collar → BaseOrbifold
  baseProjection_cuspEnd : ∀ q, baseProjection (cuspEnd q) = baseEnd q
  /-- The framing shear covers the identity of the base. -/
  baseEnd_shear : ∀ (ℓ : ℤ) q, baseEnd (cuspShear ℓ q.1, q.2) = baseEnd q
  /-- The projection of the cap to the compactified base (the core to the cusp point). -/
  capProjection : Cap → CompactBase
  continuous_capProjection : Continuous capProjection
  capProjection_collar : ∀ q, capProjection (collar q) = (baseEnd q : CompactBase)

attribute [instance] CuspCapData.topologicalSpace CuspCapData.t2Space
  CuspCapData.secondCountableTopology

/-- The open center is second countable (an open quotient of `ℍ × ℝ⁴`). -/
instance : SecondCountableTopology OpenCenter :=
  ContinuousConstSMul.secondCountableTopology

namespace CuspCapData

variable (D : CuspCapData)

/-- The sheared collar `q ↦ collar (s_ℓ⁻¹ q)`: the framing enters here.  Gluing `cuspEnd q` to
`collar (s_ℓ⁻¹ q)` identifies `collar q'` with `cuspEnd (s_ℓ q')`, the paper's `φ₀ ∘ s_ℓ`. -/
def shearedCollar (ℓ : ℤ) : MappingTorus × Collar → D.Cap :=
  fun q => D.collar ((cuspShearHomeo ℓ).symm q.1, q.2)

theorem shearedCollar_isOpenEmbedding (ℓ : ℤ) : IsOpenEmbedding (D.shearedCollar ℓ) :=
  D.collar_isOpenEmbedding.comp
    ((cuspShearHomeo ℓ).symm.prodCongr (Homeomorph.refl Collar)).isOpenEmbedding

/-- The shear does not change the collar coordinate. -/
theorem shearedCollar_image_setOf (ℓ : ℤ) (P : ℝ → Prop) :
    D.shearedCollar ℓ '' {q | P q.2} = D.collar '' {q | P q.2} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨((cuspShearHomeo ℓ).symm q.1, q.2), hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(cuspShearHomeo ℓ q.1, q.2), hq, ?_⟩
    simp [shearedCollar, cuspShear_neg_cuspShear]

/-- The closed center `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`. -/
abbrev Glued (ℓ : ℤ) : Type := Glue D.cuspEnd (D.shearedCollar ℓ)

/-- The inclusion of the open center in `X_ℓ`. -/
def inclusion (ℓ : ℤ) : OpenCenter → D.Glued ℓ := Glue.inl _ _

/-- The inclusion of the cap in `X_ℓ`. -/
def capInclusion (ℓ : ℤ) : D.Cap → D.Glued ℓ := Glue.inr _ _

theorem continuous_inclusion (ℓ : ℤ) : Continuous (D.inclusion ℓ) := Glue.continuous_inl _ _

theorem continuous_capInclusion (ℓ : ℤ) : Continuous (D.capInclusion ℓ) :=
  Glue.continuous_inr _ _

/-- The gluing identity: on the cusp end, the inclusion of `X°` agrees with the inclusion of the
cap through the sheared collar. -/
theorem inclusion_cuspEnd (ℓ : ℤ) (q : MappingTorus × Collar) :
    D.inclusion ℓ (D.cuspEnd q) = D.capInclusion ℓ (D.collar (cuspShear (-ℓ) q.1, q.2)) :=
  Glue.inl_eq_inr _ _ q

/-- The gluing identity read from the cap: `collar q` is `cuspEnd (s_ℓ q)`, the paper's
`φ_ℓ = φ₀ ∘ s_ℓ`. -/
theorem capInclusion_collar (ℓ : ℤ) (q : MappingTorus × Collar) :
    D.capInclusion ℓ (D.collar q) = D.inclusion ℓ (D.cuspEnd (cuspShear ℓ q.1, q.2)) := by
  rw [inclusion_cuspEnd]
  simp only [cuspShear_neg_cuspShear]

/-- `X_ℓ` is compact: the compact core of `X°` and the inner cap cover it. -/
instance Glued.compactSpace (ℓ : ℤ) : CompactSpace (D.Glued ℓ) :=
  Glue.compactSpace D.cuspEnd_isOpenEmbedding (D.shearedCollar_isOpenEmbedding ℓ)
    (S := {q | (q.2 : ℝ) < 1 / 2}) (T := {q | 1 / 2 < (q.2 : ℝ)})
    (Set.disjoint_left.mpr fun q (h1 : (q.2 : ℝ) < 1 / 2) (h2 : 1 / 2 < (q.2 : ℝ)) => by
      linarith)
    D.isCompact_core (by rw [shearedCollar_image_setOf]; exact D.isCompact_innerCap)

/-- The separation condition of the gluing lemma, from the two closed halves. -/
theorem separated (ℓ : ℤ) : Glue.Separated D.cuspEnd (D.shearedCollar ℓ) := by
  intro x hx y hy
  refine ⟨(D.cuspEnd '' {q | (q.2 : ℝ) ≤ 1 / 2})ᶜ, D.isClosed_inner.isOpen_compl, ?_,
    (D.shearedCollar ℓ '' {q | 1 / 2 ≤ (q.2 : ℝ)})ᶜ, ?_, ?_, ?_⟩
  · exact fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
  · rw [shearedCollar_image_setOf]; exact D.isClosed_outer.isOpen_compl
  · exact fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩
  · intro q hq hq'
    refine hq' ⟨q, ?_, rfl⟩
    show 1 / 2 ≤ (q.2 : ℝ)
    by_contra h
    exact hq ⟨q, le_of_lt (not_le.mp h), rfl⟩

/-- `X_ℓ` is Hausdorff, given that `X°` is (P2′). -/
theorem glued_t2Space (H : OpenCenterHypotheses) (ℓ : ℤ) : T2Space (D.Glued ℓ) :=
  have := H.t2Space
  Glue.t2Space D.cuspEnd_isOpenEmbedding (D.shearedCollar_isOpenEmbedding ℓ) (D.separated ℓ)

/-- `X_ℓ` is second countable. -/
instance Glued.secondCountableTopology (ℓ : ℤ) : SecondCountableTopology (D.Glued ℓ) :=
  Glue.secondCountableTopology D.cuspEnd_isOpenEmbedding (D.shearedCollar_isOpenEmbedding ℓ)

/-- The inclusion of the open center is an open embedding. -/
theorem inclusion_isOpenEmbedding (ℓ : ℤ) : IsOpenEmbedding (D.inclusion ℓ) :=
  Glue.isOpenEmbedding_inl D.cuspEnd_isOpenEmbedding (D.shearedCollar_isOpenEmbedding ℓ)

/-- The complement of the open center in `X_ℓ` (the central part of the cap) is compact. -/
theorem isCompact_compl_range_inclusion (ℓ : ℤ) : IsCompact (Set.range (D.inclusion ℓ))ᶜ :=
  Glue.isCompact_compl_range_inl D.cuspEnd_isOpenEmbedding (D.shearedCollar_isOpenEmbedding ℓ)
    (T := {q | 1 / 2 < (q.2 : ℝ)})
    (by rw [shearedCollar_image_setOf]; exact D.isCompact_innerCap)

/-! ### The projection to the compactified base -/

/-- The projection `f : X_ℓ → ℍ/Γ ∪ {cusp}`: the base projection on `X°`, the cap projection on
the cap; they agree on the overlap because the shear covers the identity of the base. -/
def projection (ℓ : ℤ) : D.Glued ℓ → CompactBase :=
  Quot.lift (Sum.elim (fun x => (baseProjection x : CompactBase)) D.capProjection) (by
    rintro a b ⟨q, rfl, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr, shearedCollar, D.capProjection_collar,
      D.baseProjection_cuspEnd, cuspShearHomeo_symm_apply, D.baseEnd_shear])

theorem projection_inclusion (ℓ : ℤ) (x : OpenCenter) :
    D.projection ℓ (D.inclusion ℓ x) = (baseProjection x : CompactBase) := rfl

theorem projection_capInclusion (ℓ : ℤ) (y : D.Cap) :
    D.projection ℓ (D.capInclusion ℓ y) = D.capProjection y := rfl

theorem continuous_projection (ℓ : ℤ) : Continuous (D.projection ℓ) :=
  continuous_quot_lift _
    ((OnePoint.continuous_coe.comp continuous_baseProjection).sumElim D.continuous_capProjection)

/-- The projection is onto: `X°` covers `ℍ/Γ`, and the cusp point is hit by the cap (the collar
cannot cover it, so the inner cap does — through surjectivity of the cap projection, which is
part of the cap data below). -/
theorem projection_coe_surjective (ℓ : ℤ) (b : BaseOrbifold) :
    ∃ z, D.projection ℓ z = (b : CompactBase) := by
  obtain ⟨x, rfl⟩ := baseProjection_surjective b
  exact ⟨D.inclusion ℓ x, rfl⟩

/-- The smooth structure on the zero member (placeholder P4), stated on the glued space. -/
structure SmoothZero where
  Model : Type
  [normedAddCommGroup : NormedAddCommGroup Model]
  [normedSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  finrank_model : Module.finrank ℝ Model = 6
  [chartedSpace : ChartedSpace Model (D.Glued 0)]
  [isManifold : IsManifold (modelWithCornersSelf ℝ Model) ∞ (D.Glued 0)]

attribute [instance] SmoothZero.normedAddCommGroup SmoothZero.normedSpace
  SmoothZero.finiteDimensional SmoothZero.chartedSpace SmoothZero.isManifold

/-- The closed center family from the cusp-cap data, the open-center hypotheses (for
Hausdorffness) and the smooth structure of the zero member. -/
def toClosedCenter (H : OpenCenterHypotheses) (S : D.SmoothZero) : ClosedCenter where
  Space := D.Glued
  t2Space := D.glued_t2Space H
  secondCountableTopology := fun _ => inferInstance
  inclusion := D.inclusion
  inclusion_isOpenEmbedding := D.inclusion_isOpenEmbedding
  isCompact_compl_range := D.isCompact_compl_range_inclusion
  Model := S.Model
  finrank_model := S.finrank_model

end CuspCapData

/-! ## The cusp data: the horoball and the cap -/

/-- The cusp data of the native center (placeholder P3, now only P3b): a horoball radius
`R ≥ 1/2` (so that `B_R` is precisely invariant under `⟨a₀⟩` in `Γ` and the complement of the
image of `B_{2R}` in `X°` is compact — both proved, `Center/Native/CuspStabilizer.lean` and
`CompactCore.lean` — and the cusp end `MT(g₀) × (0,1) → X°` is the open embedding `cuspEnd R` with
closed inner half), and the open toric cusp cap `N₀` with its collar, closed outer half, compact
inner cap and projection to the compactified base (P3b), together with the receipt of the paper's
Lemma 2.6 on its fundamental group (`collar_surjective`, `collar_ker`: the collar generates
`π₁(N₀)` and dies exactly on the normal closure of `Λ_tor` and the meridian). -/
structure CuspData where
  /-- The horoball radius. -/
  R : ℝ
  half_le_R : 1 / 2 ≤ R
  /-- The open toric cusp cap `N₀` (P3b). -/
  Cap : Type
  [topologicalSpace : TopologicalSpace Cap]
  [t2Space : T2Space Cap]
  [secondCountableTopology : SecondCountableTopology Cap]
  /-- The collar of the end of the cap. -/
  collar : MappingTorus × Collar → Cap
  collar_isOpenEmbedding : IsOpenEmbedding collar
  /-- The outer half of the collar is closed in the cap. -/
  isClosed_outer : IsClosed (collar '' {q | 1 / 2 ≤ (q.2 : ℝ)})
  /-- The inner cap is compact. -/
  isCompact_innerCap : IsCompact (collar '' {q | 1 / 2 < (q.2 : ℝ)})ᶜ
  /-- The projection of the cap to the compactified base, the core to the cusp point, lying over
  the cusp end of the base on the collar. -/
  capProjection : Cap → CompactBase
  continuous_capProjection : Continuous capProjection
  capProjection_collar : ∀ q, capProjection (collar q) =
    (baseCuspEnd R (lt_of_lt_of_le one_half_pos half_le_R) (mtProj q.1, q.2) : CompactBase)
  /-- Lemma 2.6 presupposes it: the cap is path connected. -/
  [pathConnectedSpace : PathConnectedSpace Cap]
  /-- **Lemma 2.6, first half** — `π₁(N₀) = Λ̄` is generated by the boundary: the collar inclusion
  is onto the fundamental group of the cap (at the base point `([0,0], 1/2)` of the collar). -/
  collar_surjective : Function.Surjective
    (FundamentalGroup.map ⟨collar, collar_isOpenEmbedding.continuous⟩ cuspBase)
  /-- **Lemma 2.6, second half** — "the inclusion of the boundary kills precisely the normal
  closure of `Λ_tor` and of the base meridian": a loop of the collar `MT(g₀) × (0,1)` dies in the
  cap iff, read in `π₁(MT(g₀) × (0,1)) ≅ ⟨ã₀, Λ⟩` (`collarGroupEquiv`), it lies in the normal
  closure of `t_{w̃}`, `t_{δ̃}` and `ã₀` (`torusMeridianClosure`). -/
  collar_ker : ∀ γ : FundamentalGroup (MappingTorus × Collar) cuspBase,
    FundamentalGroup.map ⟨collar, collar_isOpenEmbedding.continuous⟩ cuspBase γ = 1 ↔
      (collarGroupEquiv R (lt_of_lt_of_le one_half_pos half_le_R) γ).unop ∈ torusMeridianClosure

attribute [instance] CuspData.topologicalSpace CuspData.t2Space CuspData.secondCountableTopology
  CuspData.pathConnectedSpace

theorem CuspData.R_pos (C : CuspData) : 0 < C.R := lt_of_lt_of_le one_half_pos C.half_le_R

/-- Precise invariance of the horoball of the cusp data (P3a, proved). -/
theorem CuspData.preciselyInvariant (C : CuspData) : HoroballPreciselyInvariant C.R :=
  horoballPreciselyInvariant C.half_le_R

/-- The cusp-cap data of the horoball quotient: the cusp end is `cuspEnd R`, an open embedding by
precise invariance, and its inner halves are the images of the horoballs of radius `2R`. -/
def CuspData.toCuspCapData (C : CuspData) : CuspCapData where
  cuspEnd := cuspEnd C.R C.R_pos
  cuspEnd_isOpenEmbedding := cuspEnd_isOpenEmbedding C.R_pos C.preciselyInvariant
  isClosed_inner := by
    rw [cuspEnd_image_inner_le]; exact isClosed_image_closedHoroball C.R_pos C.preciselyInvariant
  isCompact_core := by rw [cuspEnd_image_inner]; exact isCompact_core C.half_le_R
  Cap := C.Cap
  collar := C.collar
  collar_isOpenEmbedding := C.collar_isOpenEmbedding
  isClosed_outer := C.isClosed_outer
  isCompact_innerCap := C.isCompact_innerCap
  baseEnd q := baseCuspEnd C.R C.R_pos (mtProj q.1, q.2)
  baseProjection_cuspEnd := baseProjection_cuspEnd C.R C.R_pos
  baseEnd_shear ℓ q := by simp only [mtProj_cuspShear]
  capProjection := C.capProjection
  continuous_capProjection := C.continuous_capProjection
  capProjection_collar := C.capProjection_collar

end Center.Native
