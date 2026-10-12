/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Center.Native.ClosedCenter
import Center.Native.CuspEnd

/-!
# The closed center as a gluing: `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`

The paper's Construction 2.7 glues the cusp cap `N₀` to the open center `X°` along the mapping
torus `MT(g₀)` of the affine cusp map `g₀ : x ↦ M₀ x + c₀`, through the standard overlap `φ₀` precomposed with the
framing shear `s_ℓ`.  This module makes the gluing a definition and isolates what is assumed:

* `CuspCapData`: the cusp end of `X°` as an open embedding `cuspEnd : MT(g₀) × (0,1) → X°`
  (the paper's `φ₀`), the cap `N₀` as a compact Hausdorff second-countable space with an open
  collar `collar : MT(g₀) × (0,1) → N₀`, and compactness of the complement of the inner half of
  the cusp end in `X°` (the compact core).  It is **built** (`CuspData.toCuspCapData`) from the
  placeholder `CuspData` (P3): a horoball radius `R` with precise invariance of `B_R` under
  `⟨a₀⟩ ≤ Γ` (P3a), the cap with its collar (P3b), and the compact core as the complement of
  the image of the deeper horoball `B_{2R}` (P3c) — the cusp end itself is the horoball quotient
  of `Center/Native/CuspEnd.lean`, whose identification with `MT(g₀) × (0,1)` is proved.
* `Glued D ℓ`: the quotient of `X° ⊕ N₀` identifying `cuspEnd (m, t)` with
  `collar (cuspShear ℓ m, t)` — **the shear `s_ℓ` of `Center/Native/CuspShear.lean` enters here**,
  so the family is a genuine function of the framing `ℓ`.
* `GluingHypotheses` (placeholder P3′): the glued space is Hausdorff (the gluing lemma for open
  embeddings along a common open subset) and second countable; compactness of the glued space is
  **proved** from the compact core and the compact cap (`Glued.compactSpace`).
* `ClosedCenter.ofCuspCap`: a `ClosedCenter` from these data together with the smooth structure
  of the zero member (P4).

Compared with the earlier placeholder, `X_ℓ` is now defined and `ℓ` acts through the shear; what
remains assumed is the horoball identification, the cap, Hausdorffness of the gluing and the
smooth structure.
-/

open Topology Set
open scoped ContDiff

noncomputable section

namespace Center.Native

/-- The cusp-cap data of the paper's Constructions 2.5–2.7; built from `CuspData` below. -/
structure CuspCapData where
  /-- The cusp end of the open center, parametrised by the mapping torus of the affine cusp map
  `g₀` and a collar coordinate (`Center.Native.cuspEnd`, the horoball quotient). -/
  cuspEnd : MappingTorus × Collar → OpenCenter
  cuspEnd_isOpenEmbedding : IsOpenEmbedding cuspEnd
  /-- The toric cusp cap `N₀`. -/
  Cap : Type
  [topologicalSpace : TopologicalSpace Cap]
  [compactSpace : CompactSpace Cap]
  [t2Space : T2Space Cap]
  [secondCountableTopology : SecondCountableTopology Cap]
  /-- The collar of the boundary of the cap. -/
  collar : MappingTorus × Collar → Cap
  collar_isOpenEmbedding : IsOpenEmbedding collar
  /-- The compact core: the complement of the inner half `t < 1/2` of the cusp end is compact. -/
  isCompact_core : IsCompact (cuspEnd '' {q | (q.2 : ℝ) < 1 / 2})ᶜ

attribute [instance] CuspCapData.topologicalSpace CuspCapData.compactSpace CuspCapData.t2Space
  CuspCapData.secondCountableTopology

namespace CuspCapData

variable (D : CuspCapData)

/-- The gluing relation on `X° ⊕ N₀` for the framing `ℓ`: a point of the cusp end is identified
with the corresponding point of the collar after the shear `s_ℓ`. -/
def glueRel (ℓ : ℤ) : OpenCenter ⊕ D.Cap → OpenCenter ⊕ D.Cap → Prop :=
  fun a b => ∃ q : MappingTorus × Collar,
    a = Sum.inl (D.cuspEnd q) ∧ b = Sum.inr (D.collar (cuspShear ℓ q.1, q.2))

/-- The closed center `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀`. -/
def Glued (ℓ : ℤ) : Type := Quot (D.glueRel ℓ)

instance (ℓ : ℤ) : TopologicalSpace (D.Glued ℓ) := inferInstanceAs (TopologicalSpace (Quot (D.glueRel ℓ)))

/-- The inclusion of the open center in `X_ℓ`. -/
def inclusion (ℓ : ℤ) : OpenCenter → D.Glued ℓ := fun x => Quot.mk _ (Sum.inl x)

/-- The inclusion of the cap in `X_ℓ`. -/
def capInclusion (ℓ : ℤ) : D.Cap → D.Glued ℓ := fun y => Quot.mk _ (Sum.inr y)

theorem continuous_inclusion (ℓ : ℤ) : Continuous (D.inclusion ℓ) :=
  (continuous_quot_mk (r := D.glueRel ℓ)).comp continuous_inl

theorem continuous_capInclusion (ℓ : ℤ) : Continuous (D.capInclusion ℓ) :=
  (continuous_quot_mk (r := D.glueRel ℓ)).comp continuous_inr

/-- The gluing identity: on the cusp end, the inclusion of `X°` agrees with the inclusion of the
cap through the sheared collar. -/
theorem inclusion_cuspEnd (ℓ : ℤ) (q : MappingTorus × Collar) :
    D.inclusion ℓ (D.cuspEnd q) = D.capInclusion ℓ (D.collar (cuspShear ℓ q.1, q.2)) :=
  Quot.sound ⟨q, rfl, rfl⟩

/-- Every point of `X_ℓ` comes from the core of `X°` or from the cap. -/
theorem exists_core_or_cap (ℓ : ℤ) (z : D.Glued ℓ) :
    (∃ x ∈ (D.cuspEnd '' {q | (q.2 : ℝ) < 1 / 2})ᶜ, D.inclusion ℓ x = z) ∨
      ∃ y : D.Cap, D.capInclusion ℓ y = z := by
  induction z using Quot.ind with
  | mk a =>
    rcases a with x | y
    · by_cases hx : x ∈ D.cuspEnd '' {q | (q.2 : ℝ) < 1 / 2}
      · obtain ⟨q, _, rfl⟩ := hx
        exact Or.inr ⟨_, (D.inclusion_cuspEnd ℓ q).symm⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- `X_ℓ` is compact: it is the union of the images of the compact core and the compact cap. -/
instance Glued.compactSpace (ℓ : ℤ) : CompactSpace (D.Glued ℓ) := by
  refine ⟨?_⟩
  have h1 : IsCompact (D.inclusion ℓ '' (D.cuspEnd '' {q | (q.2 : ℝ) < 1 / 2})ᶜ) :=
    D.isCompact_core.image (D.continuous_inclusion ℓ)
  have h2 : IsCompact (Set.range (D.capInclusion ℓ)) :=
    isCompact_range (D.continuous_capInclusion ℓ)
  have : (Set.univ : Set (D.Glued ℓ)) =
      D.inclusion ℓ '' (D.cuspEnd '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ∪ Set.range (D.capInclusion ℓ) := by
    ext z
    simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_image, Set.mem_range]
    exact D.exists_core_or_cap ℓ z
  rw [this]
  exact h1.union h2

/-- The topological hypotheses on the gluing not proved here (placeholder P3′). -/
structure GluingHypotheses : Prop where
  /-- The glued space is Hausdorff (the gluing of two Hausdorff spaces along a common open
  subset through a homeomorphism `cuspEnd q ↔ collar (cuspShear ℓ q.1, q.2)` is Hausdorff
  because the overlap is "the same open set on both sides"). -/
  t2Space : ∀ ℓ, T2Space (D.Glued ℓ)
  /-- The glued space is second countable. -/
  secondCountableTopology : ∀ ℓ, SecondCountableTopology (D.Glued ℓ)
  /-- The inclusion of the open center is an open embedding. -/
  inclusion_isOpenEmbedding : ∀ ℓ, IsOpenEmbedding (D.inclusion ℓ)
  /-- The complement of the open center is the central fibre of the cap, compact. -/
  isCompact_compl_range : ∀ ℓ, IsCompact (Set.range (D.inclusion ℓ))ᶜ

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

/-- The closed center family from the cusp-cap data, the gluing hypotheses and the smooth
structure of the zero member. -/
def toClosedCenter (H : D.GluingHypotheses) (S : D.SmoothZero) : ClosedCenter where
  Space := D.Glued
  t2Space := H.t2Space
  secondCountableTopology := H.secondCountableTopology
  inclusion := D.inclusion
  inclusion_isOpenEmbedding := H.inclusion_isOpenEmbedding
  isCompact_compl_range := H.isCompact_compl_range
  Model := S.Model
  finrank_model := S.finrank_model

end CuspCapData

/-! ## The cusp data: the horoball and the cap -/

/-- The cusp data of the native center (placeholder P3): a horoball radius `R` such that `B_R`
is precisely invariant under `⟨a₀⟩` in `Γ` (P3a; the cusp end `MT(g₀) × (0,1) → X°` is then the
open embedding `cuspEnd R`), the toric cusp cap `N₀` with an open collar (P3b), and the compact
core: the complement in `X°` of the image of the deeper horoball `B_{2R}` is compact (P3c). -/
structure CuspData where
  /-- The horoball radius. -/
  R : ℝ
  R_pos : 0 < R
  /-- Precise invariance of `B_R` under the cusp stabiliser (P3a). -/
  preciselyInvariant : HoroballPreciselyInvariant R
  /-- The toric cusp cap `N₀` (P3b). -/
  Cap : Type
  [topologicalSpace : TopologicalSpace Cap]
  [compactSpace : CompactSpace Cap]
  [t2Space : T2Space Cap]
  [secondCountableTopology : SecondCountableTopology Cap]
  /-- The collar of the boundary of the cap. -/
  collar : MappingTorus × Collar → Cap
  collar_isOpenEmbedding : IsOpenEmbedding collar
  /-- The compact core (P3c). -/
  isCompact_core : IsCompact (openCenterMk '' {p : Total 4 | p.1 ∈ horoball (2 * R)})ᶜ

attribute [instance] CuspData.topologicalSpace CuspData.compactSpace CuspData.t2Space
  CuspData.secondCountableTopology

/-- The cusp-cap data of the horoball quotient: the cusp end is `cuspEnd R`, an open embedding by
precise invariance, and its inner half is the image of `B_{2R}`. -/
def CuspData.toCuspCapData (C : CuspData) : CuspCapData where
  cuspEnd := cuspEnd C.R C.R_pos
  cuspEnd_isOpenEmbedding := cuspEnd_isOpenEmbedding C.R_pos C.preciselyInvariant
  Cap := C.Cap
  collar := C.collar
  collar_isOpenEmbedding := C.collar_isOpenEmbedding
  isCompact_core := by rw [cuspEnd_image_inner]; exact C.isCompact_core

end Center.Native
