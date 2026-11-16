/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import W4W1.CenterProjectionFibres
import W4W1.UnitVanKampenConsumer
import Lib.AlgebraicTopology.SingularHomology.LocalContributions
import Hopf.Proof.LCP.IntegralHomology

open Set Function Topology
open scoped BigOperators ContinuousMap

noncomputable section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace W4W1.CenterChargedAssembly



abbrev D (ell : ℤ) := (W4W1.CenterFamily.twistedStar ell).toData
abbrev Space (ell : ℤ) := (D ell).Space
abbrev Puncture := SpecialPeriods.Threefold.Puncture
abbrev Index := SpecialPeriods.Threefold.Index

abbrev liftedPatch (ell : ℤ) (i : Index) : TopologicalSpace.Opens (Space ell) :=
  (D ell).liftedPatch i

theorem liftedPatch_isPathConnected (ell : ℤ) (i : Index) :
    IsPathConnected (liftedPatch ell i : Set (Space ell)) := by
  let _ : ChartedSpace (ℂ × ComplexPlane₂) (Space ell) :=
    W4W1.CenterFamily.twistedChartedSpace ell
  let _ : LocallyPathConnectedSpace (Space ell) :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ComplexPlane₂) (Space ell)
  exact
    FibreTopology.isPathConnected_preimage_of_proper_of_connected_fibres
      (W4W1.CenterFamily.twistedProjection_proper ell)
      ((D ell).projection_fibre_isConnected
        (W4W1.CenterFamily.twistedLocalProjection_fibre_isConnected ell))
      (SpecialPeriods.Threefold.specialBaseCover.patch i).isOpen
      (SpecialPeriods.Threefold.specialBaseCover.patch_isPathConnected i).isConnected

theorem liftedPatch_regular_inter_isPathConnected (ell : ℤ) (i : Puncture) :
    IsPathConnected
      ((liftedPatch ell Option.none : Set (Space ell)) ∩
        liftedPatch ell (Option.some i)) := by
  let _ : ChartedSpace (ℂ × ComplexPlane₂) (Space ell) :=
    W4W1.CenterFamily.twistedChartedSpace ell
  let _ : LocallyPathConnectedSpace (Space ell) :=
    ChartedSpace.locallyPathConnectedSpace (ℂ × ComplexPlane₂) (Space ell)
  change IsPathConnected
    ((D ell).projection ⁻¹'
      ((SpecialPeriods.Threefold.regularPatch :
          Set SpecialPeriods.TriangleCompactifiedOrbitSpace) ∩
        SpecialPeriods.Threefold.specialBaseCover.fillingPatch i))
  exact
    FibreTopology.isPathConnected_preimage_of_proper_of_connected_fibres
      (W4W1.CenterFamily.twistedProjection_proper ell)
      ((D ell).projection_fibre_isConnected
        (W4W1.CenterFamily.twistedLocalProjection_fibre_isConnected ell))
      (SpecialPeriods.Threefold.regularPatch.isOpen.inter
        (SpecialPeriods.Threefold.specialBaseCover.fillingPatch i).isOpen)
      (SpecialPeriods.Threefold.specialBaseCover.regular_inter_fillingPatch_isPathConnected i).isConnected

theorem liftedPatch_regular_inter_nonempty (ell : ℤ) (i : Puncture) :
    ((liftedPatch ell Option.none : Set (Space ell)) ∩
      liftedPatch ell (Option.some i)).Nonempty :=
  (liftedPatch_regular_inter_isPathConnected ell i).nonempty

theorem liftedFilling_disjoint (ell : ℤ) {i j : Puncture} (hij : i ≠ j) :
    Disjoint (liftedPatch ell (Option.some i) : Set (Space ell))
      (liftedPatch ell (Option.some j)) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact Set.disjoint_left.mp
    (SpecialPeriods.Threefold.specialBaseCover.fillingPatch_disjoint hij) hi hj

def partialPatch (ell : ℤ) (s : Finset Puncture) : TopologicalSpace.Opens (Space ell) :=
  liftedPatch ell Option.none ⊔ ⨆ i ∈ s, liftedPatch ell (Option.some i)

@[simp] theorem mem_partialPatch (ell : ℤ) (s : Finset Puncture) (x : Space ell) :
    x ∈ partialPatch ell s ↔
      x ∈ liftedPatch ell Option.none ∨
        ∃ i ∈ s, x ∈ liftedPatch ell (Option.some i) := by
  simp only [partialPatch, TopologicalSpace.Opens.mem_sup,
    TopologicalSpace.Opens.mem_iSup, exists_prop]

@[simp] theorem partialPatch_empty (ell : ℤ) :
    partialPatch ell ∅ = liftedPatch ell Option.none := by
  apply TopologicalSpace.Opens.ext
  ext x
  simp

theorem regular_le_partialPatch (ell : ℤ) (s : Finset Puncture) :
    liftedPatch ell Option.none ≤ partialPatch ell s := fun x hx =>
  (mem_partialPatch ell s x).mpr (Or.inl hx)

theorem filling_le_partialPatch (ell : ℤ) {s : Finset Puncture} {i : Puncture}
    (hi : i ∈ s) : liftedPatch ell (Option.some i) ≤ partialPatch ell s := fun x hx =>
  (mem_partialPatch ell s x).mpr (Or.inr ⟨i, hi, hx⟩)

theorem partialPatch_mono (ell : ℤ) {s t : Finset Puncture} (hst : s ⊆ t) :
    partialPatch ell s ≤ partialPatch ell t := by
  intro x hx
  rcases (mem_partialPatch ell s x).mp hx with hx | ⟨i, hi, hx⟩
  · exact regular_le_partialPatch ell t hx
  · exact filling_le_partialPatch ell (hst hi) hx

@[simp] theorem partialPatch_insert (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    partialPatch ell (Insert.insert i s) =
      partialPatch ell s ⊔ liftedPatch ell (Option.some i) := by
  apply TopologicalSpace.Opens.ext
  ext x
  change
    x ∈ partialPatch ell (Insert.insert i s) ↔
      x ∈ partialPatch ell s ⊔ liftedPatch ell (Option.some i)
  simp only [mem_partialPatch, Finset.mem_insert, TopologicalSpace.Opens.mem_sup]
  constructor
  · rintro (hr | ⟨j, hj | hj, hx⟩)
    · exact Or.inl (Or.inl hr)
    · subst j
      exact Or.inr hx
    · exact Or.inl (Or.inr ⟨j, hj, hx⟩)
  · rintro ((hr | ⟨j, hj, hx⟩) | hx)
    · exact Or.inl hr
    · exact Or.inr ⟨j, Or.inr hj, hx⟩
    · exact Or.inr ⟨i, Or.inl rfl, hx⟩

theorem partialPatch_le_insert (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    partialPatch ell s ≤ partialPatch ell (Insert.insert i s) :=
  partialPatch_mono ell (Finset.subset_insert i s)

theorem filling_le_partialPatch_insert (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) :
    liftedPatch ell (Option.some i) ≤ partialPatch ell (Insert.insert i s) :=
  filling_le_partialPatch ell (Finset.mem_insert_self i s)

@[simp] theorem partialPatch_univ (ell : ℤ) : partialPatch ell Finset.univ = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨j, z, rfl⟩ := (D ell).inclusion_jointly_surjective x
  have hj : (D ell).inclusion j z ∈ liftedPatch ell j := by
    change (D ell).projection ((D ell).inclusion j z) ∈ (D ell).patch j
    rw [(D ell).projection_inclusion]
    exact (D ell).toBase_mem j z
  cases j with
  | none => exact regular_le_partialPatch ell _ hj
  | some i => exact filling_le_partialPatch ell (Finset.mem_univ i) hj

theorem partialPatch_inter_filling_eq (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    (partialPatch ell s : Set (Space ell)) ∩ liftedPatch ell (Option.some i) =
      (liftedPatch ell Option.none : Set (Space ell)) ∩
        liftedPatch ell (Option.some i) := by
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    rcases (mem_partialPatch ell s x).mp hx with hr | ⟨j, hj, hxj⟩
    · exact ⟨hr, hxi⟩
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact (Set.disjoint_left.mp (liftedFilling_disjoint ell hji) hxj hxi).elim
  · rintro ⟨hr, hxi⟩
    exact ⟨regular_le_partialPatch ell s hr, hxi⟩

theorem partialPatch_isPathConnected (ell : ℤ) (s : Finset Puncture) :
    IsPathConnected (partialPatch ell s : Set (Space ell)) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [partialPatch_empty]
      exact liftedPatch_isPathConnected ell Option.none
  | @insert i s hi ih =>
      rw [partialPatch_insert, TopologicalSpace.Opens.coe_sup]
      apply ih.union (liftedPatch_isPathConnected ell (Option.some i))
      obtain ⟨x, hr, hfill⟩ := liftedPatch_regular_inter_nonempty ell i
      exact ⟨x, regular_le_partialPatch ell s hr, hfill⟩

theorem partialPatch_pathConnectedSpace (ell : ℤ) (s : Finset Puncture) :
    PathConnectedSpace (partialPatch ell s) :=
  isPathConnected_iff_pathConnectedSpace.mp (partialPatch_isPathConnected ell s)

def attachmentPoint (ell : ℤ) (i : Puncture) : Space ell :=
  (liftedPatch_regular_inter_nonempty ell i).choose

theorem attachmentPoint_mem_regular (ell : ℤ) (i : Puncture) :
    attachmentPoint ell i ∈ liftedPatch ell Option.none :=
  (liftedPatch_regular_inter_nonempty ell i).choose_spec.1

theorem attachmentPoint_mem_filling (ell : ℤ) (i : Puncture) :
    attachmentPoint ell i ∈ liftedPatch ell (Option.some i) :=
  (liftedPatch_regular_inter_nonempty ell i).choose_spec.2

theorem attachmentPoint_mem_partialPatch (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) : attachmentPoint ell i ∈ partialPatch ell s :=
  regular_le_partialPatch ell s (attachmentPoint_mem_regular ell i)

def subspacePreimageHomeomorph {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hBA : B ⊆ A) : ((Subtype.val : A → X) ⁻¹' B) ≃ₜ B where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, hBA x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def subspacePreimageInterHomeomorph {X : Type*} [TopologicalSpace X]
    {A B C : Set X} (hBC : B ∩ C ⊆ A) :
    ↥(((Subtype.val : A → X) ⁻¹' B) ∩ ((Subtype.val : A → X) ⁻¹' C)) ≃ₜ ↥(B ∩ C) :=
  subspacePreimageHomeomorph hBC

def attachmentLeft (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    TopologicalSpace.Opens (partialPatch ell (Insert.insert i s)) :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩ (partialPatch ell s)

def attachmentRight (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    TopologicalSpace.Opens (partialPatch ell (Insert.insert i s)) :=
  TopologicalSpace.Opens.comap ⟨Subtype.val, continuous_subtype_val⟩
    (liftedPatch ell (Option.some i))

def attachmentBase (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    partialPatch ell (Insert.insert i s) :=
  ⟨attachmentPoint ell i, attachmentPoint_mem_partialPatch ell _ i⟩

theorem attachmentLeft_union_right (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    (attachmentLeft ell s i : Set (partialPatch ell (Insert.insert i s))) ∪
      attachmentRight ell s i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change (x : Space ell) ∈ partialPatch ell s ∨
    (x : Space ell) ∈ liftedPatch ell (Option.some i)
  exact (le_of_eq (partialPatch_insert ell s i)) x.property

theorem attachmentLeft_isPathConnected (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    IsPathConnected
      (attachmentLeft ell s i : Set (partialPatch ell (Insert.insert i s))) :=
  (partialPatch_isPathConnected ell s).preimage_coe (partialPatch_le_insert ell s i)

theorem attachmentRight_isPathConnected (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    IsPathConnected
      (attachmentRight ell s i : Set (partialPatch ell (Insert.insert i s))) :=
  (liftedPatch_isPathConnected ell (Option.some i)).preimage_coe
    (filling_le_partialPatch_insert ell s i)

theorem attachment_intersection_eq (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) :
    (attachmentLeft ell s i : Set (partialPatch ell (Insert.insert i s))) ∩
        attachmentRight ell s i =
      (Subtype.val : partialPatch ell (Insert.insert i s) → Space ell) ⁻¹'
        ((liftedPatch ell Option.none : Set (Space ell)) ∩
          liftedPatch ell (Option.some i)) := by
  change
    (Subtype.val : partialPatch ell (Insert.insert i s) → Space ell) ⁻¹'
          (partialPatch ell s : Set (Space ell)) ∩
        (Subtype.val : partialPatch ell (Insert.insert i s) → Space ell) ⁻¹'
          (liftedPatch ell (Option.some i) : Set (Space ell)) = _
  rw [← Set.preimage_inter, partialPatch_inter_filling_eq ell s i hi]

theorem attachmentIntersection_isPathConnected (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    IsPathConnected
      ((attachmentLeft ell s i : Set (partialPatch ell (Insert.insert i s))) ∩
        attachmentRight ell s i) := by
  rw [attachment_intersection_eq ell s i hi]
  exact
    (liftedPatch_regular_inter_isPathConnected ell i).preimage_coe
      (fun _ hx => regular_le_partialPatch ell (Insert.insert i s) hx.1)

def attachmentCover (ell : ℤ) (s : Finset Puncture) (i : Puncture) (hi : i ∉ s) :
    FundamentalGroup.VanKampen.Cocone.TwoOpenCover
      (partialPatch ell (Insert.insert i s)) where
  U := attachmentLeft ell s i
  V := attachmentRight ell s i
  cover := attachmentLeft_union_right ell s i
  pathConnectedU := attachmentLeft_isPathConnected ell s i
  pathConnectedV := attachmentRight_isPathConnected ell s i
  pathConnectedIntersection := attachmentIntersection_isPathConnected ell s i hi
  base := attachmentBase ell s i
  baseU := attachmentPoint_mem_partialPatch ell s i
  baseV := attachmentPoint_mem_filling ell i

def attachmentLeftHomeomorph (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) : (attachmentCover ell s i hi).U ≃ₜ partialPatch ell s :=
  subspacePreimageHomeomorph (partialPatch_le_insert ell s i)

def attachmentRightHomeomorph (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) : (attachmentCover ell s i hi).V ≃ₜ liftedPatch ell (Option.some i) :=
  subspacePreimageHomeomorph (filling_le_partialPatch_insert ell s i)

def attachmentOverlapHomeomorph (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) :
    (attachmentCover ell s i hi).overlap ≃ₜ
      ((liftedPatch ell Option.none : Set (Space ell)) ∩
        liftedPatch ell (Option.some i) : Set (Space ell)) :=
  (subspacePreimageInterHomeomorph
      (fun _ hx => partialPatch_le_insert ell s i hx.1)).trans
    (Homeomorph.setCongr (partialPatch_inter_filling_eq ell s i hi))

def fullStageHomeomorph (ell : ℤ) : partialPatch ell Finset.univ ≃ₜ Space ell where
  toFun := Subtype.val
  invFun x := ⟨x, by rw [partialPatch_univ]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk (fun x => by rw [partialPatch_univ]; trivial)

/-! ## Fundamental groups of the charged attachment charts -/

abbrev AttachmentGroup (ell : ℤ) (s : Finset Puncture) (i : Puncture) :=
  FundamentalGroup (partialPatch ell (Insert.insert i s)) (attachmentBase ell s i)

abbrev PreviousStageGroup (ell : ℤ) (s : Finset Puncture) (i : Puncture) :=
  FundamentalGroup (partialPatch ell s)
    ⟨attachmentPoint ell i, attachmentPoint_mem_partialPatch ell s i⟩

abbrev FillingLiftedGroup (ell : ℤ) (i : Puncture) :=
  FundamentalGroup (liftedPatch ell (Option.some i))
    ⟨attachmentPoint ell i, attachmentPoint_mem_filling ell i⟩

abbrev RegularOverlapLifted (ell : ℤ) (i : Puncture) :=
  ((liftedPatch ell Option.none : Set (Space ell)) ∩
    liftedPatch ell (Option.some i) : Set (Space ell))

abbrev regularOverlapLiftedPoint (ell : ℤ) (i : Puncture) :
    RegularOverlapLifted ell i :=
  ⟨attachmentPoint ell i, attachmentPoint_mem_regular ell i,
    attachmentPoint_mem_filling ell i⟩

abbrev RegularOverlapLiftedGroup (ell : ℤ) (i : Puncture) :=
  FundamentalGroup (RegularOverlapLifted ell i) (regularOverlapLiftedPoint ell i)

def previousStageInclusion (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    C(partialPatch ell s, partialPatch ell (Insert.insert i s)) :=
  ⟨fun x => ⟨x.val, partialPatch_le_insert ell s i x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def overlapFillingLiftedInclusion (ell : ℤ) (i : Puncture) :
    C(RegularOverlapLifted ell i, liftedPatch ell (Option.some i)) :=
  ⟨fun x => ⟨x.val, x.property.2⟩, continuous_subtype_val.subtype_mk _⟩

def previousStageHom (ell : ℤ) (s : Finset Puncture) (i : Puncture) :
    PreviousStageGroup ell s i →* AttachmentGroup ell s i :=
  FundamentalGroup.map (previousStageInclusion ell s i)
    ⟨attachmentPoint ell i, attachmentPoint_mem_partialPatch ell s i⟩

def overlapFillingLiftedHom (ell : ℤ) (i : Puncture) :
    RegularOverlapLiftedGroup ell i →* FillingLiftedGroup ell i :=
  FundamentalGroup.map (overlapFillingLiftedInclusion ell i)
    (regularOverlapLiftedPoint ell i)

def attachmentLeftGroupEquiv (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) :
    (attachmentCover ell s i hi).UGroup ≃* PreviousStageGroup ell s i :=
  homeomorphFundamentalGroupEquiv (attachmentLeftHomeomorph ell s i hi)
    (attachmentCover ell s i hi).baseUPoint

def attachmentRightGroupEquiv (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) :
    (attachmentCover ell s i hi).VGroup ≃* FillingLiftedGroup ell i :=
  homeomorphFundamentalGroupEquiv (attachmentRightHomeomorph ell s i hi)
    (attachmentCover ell s i hi).baseVPoint

def attachmentOverlapGroupEquiv (ell : ℤ) (s : Finset Puncture) (i : Puncture)
    (hi : i ∉ s) :
    (attachmentCover ell s i hi).OverlapGroup ≃* RegularOverlapLiftedGroup ell i :=
  homeomorphFundamentalGroupEquiv (attachmentOverlapHomeomorph ell s i hi)
    (attachmentCover ell s i hi).baseOverlapPoint

theorem attachmentLeftGroupEquiv_inclusion (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    (previousStageHom ell s i).comp
        (attachmentLeftGroupEquiv ell s i hi).toMonoidHom =
      (attachmentCover ell s i hi).inclusionHomU := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

theorem attachmentRightGroupEquiv_overlap (ell : ℤ) (s : Finset Puncture)
    (i : Puncture) (hi : i ∉ s) :
    (attachmentRightGroupEquiv ell s i hi).toMonoidHom.comp
        (attachmentCover ell s i hi).overlapHomV =
      (overlapFillingLiftedHom ell i).comp
        (attachmentOverlapGroupEquiv ell s i hi).toMonoidHom := by
  ext gamma
  obtain ⟨p⟩ := gamma
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  rfl

/-! ## The actual lifted overlap is the charged local transition source -/

abbrev LocalOverlap (ell : ℤ) (i : Puncture) :=
  (W4W1.CenterFamily.localOverlap ell i).source

theorem localOverlap_source_iff_patchHomeomorph_mem_regular (ell : ℤ)
    (i : Puncture)
    (x : (D ell).piece (Option.some i)) :
    x ∈ (W4W1.CenterFamily.localOverlap ell i).source ↔
      (((D ell).patchHomeomorph (Option.some i) x).val : Space ell) ∈
        liftedPatch ell Option.none := by
  rw [W4W1.CenterFamily.localOverlap_source]
  change
    SpecialPeriods.Threefold.localBaseMap (Option.some i) x ∈
        SpecialPeriods.Threefold.specialBaseCover.patch Option.none ↔
      (D ell).projection ((D ell).patchHomeomorph (Option.some i) x).val ∈
        SpecialPeriods.Threefold.specialBaseCover.patch Option.none
  have h := congrArg Subtype.val
    ((D ell).patchHomeomorph_projection (Option.some i) x)
  exact Iff.of_eq
    (congrArg
      (fun b : SpecialPeriods.TriangleCompactifiedOrbitSpace =>
        b ∈ SpecialPeriods.Threefold.specialBaseCover.patch Option.none)
      h.symm)

def overlapAsFillingSubsetHomeomorph (ell : ℤ) (i : Puncture) :
    {x : liftedPatch ell (Option.some i) |
      (x : Space ell) ∈ liftedPatch ell Option.none} ≃ₜ
      RegularOverlapLifted ell i where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def localOverlapToLiftedHomeomorph (ell : ℤ) (i : Puncture) :
    LocalOverlap ell i ≃ₜ RegularOverlapLifted ell i :=
  (((D ell).patchHomeomorph (Option.some i)).subtype
      (localOverlap_source_iff_patchHomeomorph_mem_regular ell i)).trans
    (overlapAsFillingSubsetHomeomorph ell i)

@[simp] theorem localOverlapToLiftedHomeomorph_val (ell : ℤ) (i : Puncture)
    (o : LocalOverlap ell i) :
    (localOverlapToLiftedHomeomorph ell i o).val =
      (D ell).patchHomeomorph (Option.some i) o.val :=
  rfl

def localOverlapToFillingPiece (ell : ℤ) (i : Puncture) :
    C(LocalOverlap ell i, SpecialPeriods.Threefold.localPiece (Option.some i)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem localOverlap_filling_chart_square (ell : ℤ) (i : Puncture)
    (o : LocalOverlap ell i) :
    (D ell).patchHomeomorph (Option.some i) (localOverlapToFillingPiece ell i o) =
      overlapFillingLiftedInclusion ell i (localOverlapToLiftedHomeomorph ell i o) :=
  rfl

/-- Restrict the actual native transition to its open source. Continuity is
the source restriction of the given partial homeomorphism; no global comparison
or smoothness hypothesis is involved. -/
def localOverlapToRegularPiece (ell : ℤ) (i : Puncture) :
    C(LocalOverlap ell i, SpecialPeriods.Threefold.localPiece Option.none) :=
  ⟨fun o => W4W1.CenterFamily.localOverlap ell i o.val,
    (W4W1.CenterFamily.localOverlap ell i).continuousOn.domRestrict⟩

/-- The regular chart square is the defining native quotient relation:
a filling representative on the transition source is identified with its
regular transition image. Equality of their ambient values gives equality
inside the regular lifted patch. -/
theorem localOverlap_regular_chart_square (ell : ℤ) (i : Puncture)
    (o : LocalOverlap ell i) :
    (D ell).patchHomeomorph Option.none (localOverlapToRegularPiece ell i o) =
      (ContinuousMap.inclusion
        (Set.inter_subset_left :
          (liftedPatch ell Option.none : Set (Space ell)) ∩
            liftedPatch ell (Option.some i) ⊆ liftedPatch ell Option.none))
        (localOverlapToLiftedHomeomorph ell i o) := by
  apply Subtype.ext
  change (D ell).inclusion Option.none (localOverlapToRegularPiece ell i o) =
    (D ell).inclusion (Option.some i) o.val
  exact ((D ell).inclusion_eq_iff (Option.some i) Option.none o.val
    (localOverlapToRegularPiece ell i o)).mpr ⟨o.property, rfl⟩ |>.symm

/-- In native patch and transition-source coordinates, the Mayer–Vietoris
left map is the sum of regular attachments and the negative componentwise
filling maps. The native cover and the two inclusion squares instantiate the
general disjoint-open-cover comparison. This is topological for every framing
and every homology degree, with no homology-vanishing or smoothness assumption. -/
theorem native_leftHomologyMap_in_coordinates (ell : ℤ) (n : ℕ)
    (c : SingularMayerVietoris.SingularHomology
      (↥((liftedPatch ell Option.none : Set (Space ell)) ∩
        ⋃ i : Puncture, (liftedPatch ell (Option.some i) : Set (Space ell)))) n) :
    let U : Set (Space ell) := liftedPatch ell Option.none
    let V : Puncture → Set (Space ell) := fun i => liftedPatch ell (Option.some i)
    let hU : IsOpen U := (liftedPatch ell Option.none).isOpen
    let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch ell (Option.some i)).isOpen
    let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint ell hij
    let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) n ≃ₗ[ℤ]
        (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap ell i) n) :=
      (CoverOverlapHomology.homologyEquiv U V hU hV hd n).trans
        (AddEquiv.piCongrRight fun i =>
          (SingularHomology.homeomorphHomologyEquiv
            (localOverlapToLiftedHomeomorph ell i) n).symm.toAddEquiv).toIntLinearEquiv
    let Q : (SingularMayerVietoris.SingularHomology U n ×
        SingularMayerVietoris.SingularHomology (↥(⋃ i, V i)) n) ≃ₗ[ℤ]
        (SingularMayerVietoris.SingularHomology
          (SpecialPeriods.Threefold.localPiece Option.none) n ×
          (∀ i, SingularMayerVietoris.SingularHomology
            (SpecialPeriods.Threefold.localPiece (Option.some i)) n)) :=
      ((SingularHomology.homeomorphHomologyEquiv
        ((D ell).patchHomeomorph Option.none) n).symm.toAddEquiv.prodCongr
        ((DisjointOpenHomology.homologyEquiv V hV hd n).toAddEquiv.trans
          (AddEquiv.piCongrRight fun i =>
            (SingularHomology.homeomorphHomologyEquiv
              ((D ell).patchHomeomorph (Option.some i)) n).symm.toAddEquiv))).toIntLinearEquiv
    Q (SingularMayerVietoris.leftHomologyMap U (⋃ i, V i) n c) =
      (∑ i, SingularMayerVietoris.singularHomologyMap
        (localOverlapToRegularPiece ell i) n (E c i),
        fun i => -SingularMayerVietoris.singularHomologyMap
          (localOverlapToFillingPiece ell i) n (E c i)) := by
  have hc :
      (liftedPatch ell Option.none : Set (Space ell)) ∪
        (⋃ i : Puncture, (liftedPatch ell (Option.some i) : Set (Space ell))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch ell Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch ell Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hr (i : Puncture) :
      ((D ell).patchHomeomorph Option.none :
          C((D ell).piece Option.none,
            ↥((D ell).projection ⁻¹' ((D ell).patch Option.none : Set _)))).comp
        (localOverlapToRegularPiece ell i) =
      (ContinuousMap.inclusion
        (Set.inter_subset_left :
          (liftedPatch ell Option.none : Set (Space ell)) ∩
            liftedPatch ell (Option.some i) ⊆ liftedPatch ell Option.none)).comp
        (localOverlapToLiftedHomeomorph ell i : C(_, _)) := by
    apply ContinuousMap.ext
    intro o
    exact localOverlap_regular_chart_square ell i o

  have hp (i : Puncture) :
      ((D ell).patchHomeomorph (Option.some i) :
          C((D ell).piece (Option.some i),
            ↥((D ell).projection ⁻¹' ((D ell).patch (Option.some i) : Set _)))).comp
        (localOverlapToFillingPiece ell i) =
      (ContinuousMap.inclusion
        (Set.inter_subset_right :
          (liftedPatch ell Option.none : Set (Space ell)) ∩
            liftedPatch ell (Option.some i) ⊆ liftedPatch ell (Option.some i))).comp
        (localOverlapToLiftedHomeomorph ell i : C(_, _)) := by
    apply ContinuousMap.ext
    intro o
    exact localOverlap_filling_chart_square ell i o
  dsimp only
  exact CoverLocalContributions.leftHomologyMap_in_coordinates
    (liftedPatch ell Option.none : Set (Space ell))
    (fun i : Puncture => (liftedPatch ell (Option.some i) : Set (Space ell)))
    (liftedPatch ell Option.none).isOpen
    (fun i => (liftedPatch ell (Option.some i)).isOpen)
    (fun _ _ hij => liftedFilling_disjoint ell hij) hc
    ((D ell).patchHomeomorph Option.none)
    (fun i => (D ell).patchHomeomorph (Option.some i))
    (localOverlapToLiftedHomeomorph ell)
    (localOverlapToRegularPiece ell) (localOverlapToFillingPiece ell)
    hr hp n c

/-- Identify the native zero transition source with the old ambient overlap
through their common filling coordinates. The source-predicate equality first
gives an identity-coordinate subtype homeomorphism; the inverse old filling
chart then lands in the old overlap. No global comparison is used. -/
def zeroLocalOverlapHomeomorph (i : Puncture) :
    LocalOverlap 0 i ≃ₜ SpecialPeriods.Threefold.RegularOverlap i :=
  (Homeomorph.setCongr (show (W4W1.CenterFamily.localOverlap 0 i).source =
      {x : SpecialPeriods.Threefold.localPiece (Option.some i) |
        SpecialPeriods.Threefold.localProjectionToBase (Option.some i) x ∈
          SpecialPeriods.Threefold.regularPatch} from
      W4W1.CenterFamily.localOverlap_source 0 i)).trans
    (ThreefoldOverlapMappingTorus.overlapPieceHomeomorph i).symm

/-- The filling square is the old filling chart's inverse identity: the
bridge followed by its filling coordinate returns the original source point. -/
theorem zeroLocalOverlap_filling_square (i : Puncture) :
    (ThreefoldHomology.overlapToFilling i).comp
      (zeroLocalOverlapHomeomorph i : C(LocalOverlap 0 i,
        SpecialPeriods.Threefold.RegularOverlap i)) = localOverlapToFillingPiece 0 i := by
  apply ContinuousMap.ext
  intro o
  apply (SpecialPeriods.Threefold.inclusion_openEmbedding (Option.some i)).injective
  change SpecialPeriods.Threefold.inclusion (Option.some i)
      (ThreefoldHomology.overlapToFilling i (zeroLocalOverlapHomeomorph i o)) =
    SpecialPeriods.Threefold.inclusion (Option.some i) o.val
  rw [ThreefoldHomology.inclusion_overlapToFilling]
  rfl

attribute [local instance] SpecialPeriods.Threefold.localPieceChartedSpace in
/-- On the native zero source, the original and native transitions agree.
The old quotient relation therefore identifies the old regular coordinate
of the bridge with the actual native regular map; injectivity of the regular
inclusion gives equality in the shared regular piece, not just in the quotient. -/
theorem zeroLocalOverlap_regular_square (i : Puncture) :
    (ThreefoldHomology.overlapToRegularFamily i).comp
      (zeroLocalOverlapHomeomorph i : C(LocalOverlap 0 i,
        SpecialPeriods.Threefold.RegularOverlap i)) = localOverlapToRegularPiece 0 i := by
  apply ContinuousMap.ext
  intro o
  apply (SpecialPeriods.Threefold.inclusion_openEmbedding Option.none).injective
  change SpecialPeriods.Threefold.inclusion Option.none
      (ThreefoldHomology.overlapToRegularFamily i (zeroLocalOverlapHomeomorph i o)) =
    SpecialPeriods.Threefold.inclusion Option.none (localOverlapToRegularPiece 0 i o)
  rw [ThreefoldHomology.inclusion_overlapToRegularFamily]
  change SpecialPeriods.Threefold.inclusion (Option.some i) o.val =
    SpecialPeriods.Threefold.inclusion Option.none (W4W1.CenterFamily.localOverlap 0 i o.val)
  rw [(W4W1.CenterFamily.localOverlap_zero_eqOnSource i).2 o.property]
  apply (SpecialPeriods.Threefold.gluingData.inclusion_eq_iff
    (Option.some i) Option.none o.val _).mpr
  refine ⟨?_, rfl⟩
  change o.val ∈ (SpecialPeriods.Threefold.localOverlap i).toOpenPartialHomeomorph.source
  rw [← (W4W1.CenterFamily.localOverlap_zero_eqOnSource i).1]
  exact o.property

/-- Both attachment maps intertwine through the homology equivalence of the
same local bridge. This is functoriality applied to the two continuous-map
squares, in every degree; no homology calculation or generator choice enters. -/
theorem zeroLocalOverlap_homology_squares (i : Puncture) (n : ℕ) :
    let E := SingularHomology.homeomorphHomologyEquiv (zeroLocalOverlapHomeomorph i) n
    (SingularMayerVietoris.singularHomologyMap (ThreefoldHomology.overlapToRegularFamily i) n).comp
        E.toLinearMap =
      SingularMayerVietoris.singularHomologyMap (localOverlapToRegularPiece 0 i) n ∧
    (SingularMayerVietoris.singularHomologyMap (ThreefoldHomology.overlapToFilling i) n).comp
        E.toLinearMap =
      SingularMayerVietoris.singularHomologyMap (localOverlapToFillingPiece 0 i) n := by
  dsimp only
  constructor
  · rw [SingularHomology.homeomorphHomologyEquiv_toLinearMap,
      ← SingularHomology.singularHomologyMap_comp, zeroLocalOverlap_regular_square]
    rfl
  · rw [SingularHomology.homeomorphHomologyEquiv_toLinearMap,
      ← SingularHomology.singularHomologyMap_comp, zeroLocalOverlap_filling_square]

/-- The actual native zero-cover connecting map from degree five to degree four
is injective. Transport the local regular-sum preimage through the same local
overlap bridges and use shared filling-H5 vanishing in the FREE cover criterion.
Textbook: `CENTER_NATIVE_H5_INJECTIVITY_TEXTBOOK.md`, HI10–HI13.
No regular-H5 or filling-H4 vanishing, ambient comparison or H5 detection is used. -/
theorem nativeZeroConnectingHomomorphism_four_injective :
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  Function.Injective
    (SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i)
      hU (isOpen_iUnion hV) hc 4) := by
  classical
  intro U V hU hV hc
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let bridge (i : Puncture) :
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5 ≃ₗ[ℤ]
        SingularMayerVietoris.SingularHomology
          (SpecialPeriods.Threefold.RegularOverlap i) 5 :=
    SingularHomology.homeomorphHomologyEquiv (zeroLocalOverlapHomeomorph i) 5
  let inverseTuple (t : ThreefoldHomology.StarOverlapHomology 5) :
      ∀ i : Puncture, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5 :=
    fun i => (bridge i).symm (t i)
  have regularComponent (t : ThreefoldHomology.StarOverlapHomology 5) (i : Puncture) :
      SingularMayerVietoris.singularHomologyMap (localOverlapToRegularPiece 0 i) 5
          (inverseTuple t i) =
        SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToRegularFamily i) 5 (t i) := by
    have h := LinearMap.congr_fun (zeroLocalOverlap_homology_squares i 5).1
      (inverseTuple t i)
    change SingularMayerVietoris.singularHomologyMap
        (ThreefoldHomology.overlapToRegularFamily i) 5
        (bridge i (inverseTuple t i)) =
      SingularMayerVietoris.singularHomologyMap (localOverlapToRegularPiece 0 i) 5
        (inverseTuple t i) at h
    rw [show bridge i (inverseTuple t i) = t i from
      (bridge i).apply_symm_apply (t i)] at h
    exact h.symm
  have sumEquation (t : ThreefoldHomology.StarOverlapHomology 5) :
      (∑ i, SingularMayerVietoris.singularHomologyMap
        (localOverlapToRegularPiece 0 i) 5 (inverseTuple t i)) =
      ThreefoldHomology.starOverlapToRegularHomologyMap 5 t := by
    rw [ThreefoldHomology.starOverlapToRegularHomologyMap_apply]
    exact Finset.sum_congr rfl (fun i _ => regularComponent t i)
  have hregular : Function.Surjective
      (fun z : ∀ i : Puncture,
          SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5 =>
        ∑ i, SingularMayerVietoris.singularHomologyMap
          (localOverlapToRegularPiece 0 i) 5 (z i)) := by
    intro d
    obtain ⟨t, ht⟩ := ThreefoldHomology.FifthDegree.regularAttachment_five_surjective d
    exact ⟨inverseTuple t, (sumEquation t).trans ht⟩
  exact
    CoverLocalContributions.connectingHomomorphism_injective_of_regular_surjective
      U V hU hV hd hc
      ((D 0).patchHomeomorph Option.none)
      (fun i => (D 0).patchHomeomorph (Option.some i))
      (localOverlapToLiftedHomeomorph 0)
      (localOverlapToRegularPiece 0) (localOverlapToFillingPiece 0)
      (fun i => ContinuousMap.ext (localOverlap_regular_chart_square 0 i))
      (fun i => ContinuousMap.ext (localOverlap_filling_chart_square 0 i))
      4 hregular
      (fun i => ThreefoldHomology.Finiteness.fillingHomology_subsingleton i
        (by decide : 4 < 5))


/-- The actual native degree-five boundary in the shared local degree-four overlap
coordinates: native connecting map, inverse overlap charts, then the same local
bridges. Textbook: `CENTER_NATIVE_H5_DETECTION_TEXTBOOK.md`, equations (1)–(7).
No old ambient homology class or global comparison is used. -/
def nativeZeroFifthBoundary :
    SingularMayerVietoris.SingularHomology (Space 0) 5 →ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 4 := by
  classical
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let delta :=
    SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i) hU (isOpen_iUnion hV) hc 4
  let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 4 ≃ₗ[ℤ]
      (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd 4).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) 4).symm.toAddEquiv).toIntLinearEquiv
  let J : (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) ≃ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 4 :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 4).toAddEquiv).toIntLinearEquiv
  exact J.toLinearMap.comp (E.toLinearMap.comp delta)

/-- The fixed cusp Wang scalar of the actual native boundary, using the fourth
torus coordinate (index three). Textbook: native H5 detection, equation (8).
The additive adapter retains the actual integer-module structures. -/
def nativeZeroFifthWangCoordinate :
    SingularMayerVietoris.SingularHomology (Space 0) 5 →ₗ[ℤ] ℤ :=
  SingularHomology.intLinearMapOfAddHom
    { toFun := fun a =>
        PeriodFamily.FlatTorus.singularH3Coordinates
          (ThreefoldHomology.FourthWang.overlapWangHomologyMap Option.none 3
            (nativeZeroFifthBoundary a Option.none)) 3
      map_zero' := by simp only [map_zero, Pi.zero_apply]
      map_add' := by intro a b; simp only [map_add, Pi.add_apply] }

/-- Every native boundary has zero regular sum and zero filling attachments.
Consecutive maps vanish in the signed native sequence; both equations pass
through the same local bridges. Textbook: native H5 detection, equations
(13)–(16). This paired receipt is unconditional, with no scalar-zero premise. -/
theorem nativeZeroFifthBoundary_attachment_zero
    (a : SingularMayerVietoris.SingularHomology (Space 0) 5) :
    ThreefoldHomology.starOverlapToRegularHomologyMap 4
        (nativeZeroFifthBoundary a) = 0 ∧
      ∀ i : Puncture,
        SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToFilling i) 4
          (nativeZeroFifthBoundary a i) = 0 := by
  classical
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let delta :=
    SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i) hU (isOpen_iUnion hV) hc 4
  let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 4 ≃ₗ[ℤ]
      (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd 4).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) 4).symm.toAddEquiv).toIntLinearEquiv
  let J : (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) ≃ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 4 :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 4).toAddEquiv).toIntLinearEquiv
  let Q : (SingularMayerVietoris.SingularHomology U 4 ×
      SingularMayerVietoris.SingularHomology (↥(⋃ i, V i)) 4) ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 4 ×
        (∀ i, SingularMayerVietoris.SingularHomology
          (SpecialPeriods.Threefold.localPiece (Option.some i)) 4)) :=
    ((SingularHomology.homeomorphHomologyEquiv
      ((D 0).patchHomeomorph Option.none) 4).symm.toAddEquiv.prodCongr
      ((DisjointOpenHomology.homologyEquiv V hV hd 4).toAddEquiv.trans
        (AddEquiv.piCongrRight fun i =>
          (SingularHomology.homeomorphHomologyEquiv
            ((D 0).patchHomeomorph (Option.some i)) 4).symm.toAddEquiv))).toIntLinearEquiv
  have hz : SingularMayerVietoris.leftHomologyMap U (⋃ i, V i) 4 (delta a) = 0 :=
    LinearMap.congr_fun
      (SingularMayerVietoris.connectingHomomorphism_comp_left U (⋃ i, V i)
        hU (isOpen_iUnion hV) hc 4) a
  have hcoord : Q (SingularMayerVietoris.leftHomologyMap U (⋃ i, V i) 4 (delta a)) =
      (∑ i, SingularMayerVietoris.singularHomologyMap
        (localOverlapToRegularPiece 0 i) 4 (E (delta a) i),
        fun i => -SingularMayerVietoris.singularHomologyMap
          (localOverlapToFillingPiece 0 i) 4 (E (delta a) i)) :=
    native_leftHomologyMap_in_coordinates 0 4 (delta a)
  rw [hz, map_zero] at hcoord
  constructor
  · rw [ThreefoldHomology.starOverlapToRegularHomologyMap_apply]
    change (∑ i, SingularMayerVietoris.singularHomologyMap
      (ThreefoldHomology.overlapToRegularFamily i) 4 (J (E (delta a)) i)) = 0
    calc
      _ = ∑ i, SingularMayerVietoris.singularHomologyMap
          (localOverlapToRegularPiece 0 i) 4 (E (delta a) i) :=
        Finset.sum_congr rfl (fun i _ =>
          LinearMap.congr_fun (zeroLocalOverlap_homology_squares i 4).1 (E (delta a) i))
      _ = 0 := (congrArg Prod.fst hcoord).symm
  · intro i
    have hneg := congrFun (congrArg Prod.snd hcoord.symm) i
    have hfill : SingularMayerVietoris.singularHomologyMap
        (localOverlapToFillingPiece 0 i) 4 (E (delta a) i) = 0 :=
      neg_eq_zero.mp hneg
    change SingularMayerVietoris.singularHomologyMap
      (ThreefoldHomology.overlapToFilling i) 4 (J (E (delta a)) i) = 0
    exact (LinearMap.congr_fun
      (zeroLocalOverlap_homology_squares i 4).2 (E (delta a) i)).trans hfill

/-- The fixed Wang scalar detects native degree-five classes. The local
common-Wang formula and distinct cusp/elliptic cap detectors kill the bridged
tuple; the same bridges, overlap coordinates and native connecting injection
then reflect zero. Textbook: native H5 detection, equations (17)–(19) and the
final backward argument. This does not assert that the scalar always vanishes. -/
theorem nativeZeroFifthWangCoordinate_eq_zero
    (a : SingularMayerVietoris.SingularHomology (Space 0) 5)
    (ha : nativeZeroFifthWangCoordinate a = 0) : a = 0 := by
  classical
  have hz := nativeZeroFifthBoundary_attachment_zero a
  have hw (i : Puncture) :
      ThreefoldHomology.FourthWang.overlapWangHomologyMap i 3
        (nativeZeroFifthBoundary a i) = 0 := by
    apply PeriodFamily.FlatTorus.singularH3Coordinates.injective
    rw [map_zero]
    have h := ThreefoldHomology.FourthWang.overlap_wang_coordinates
      (nativeZeroFifthBoundary a) hz.1 i
    change PeriodFamily.FlatTorus.singularH3Coordinates
      (ThreefoldHomology.FourthWang.overlapWangHomologyMap i 3
        (nativeZeroFifthBoundary a i)) =
      Pi.single 3 (nativeZeroFifthWangCoordinate a) at h
    rw [ha, Pi.single_zero] at h
    exact h
  have ht : nativeZeroFifthBoundary a = 0 := by
    funext i
    cases i with
    | none =>
      apply (ThreefoldOverlapMappingTorus.overlapHomologyEquiv Option.none 4).injective
      simp only [Pi.zero_apply, map_zero]
      apply ThreefoldHomologyCuspFibre.cuspCap_wang_four_eq_zero
      · exact (LinearMap.congr_fun
          (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap_retraction Option.none 4)
          (nativeZeroFifthBoundary a Option.none)).trans (hz.2 Option.none)
      · exact hw Option.none
    | some j =>
      exact ThreefoldHomology.EllipticFibre.overlapFilling_wang_eq_zero j 3
        (nativeZeroFifthBoundary a (Option.some j)) (hz.2 (Option.some j)) (hw (Option.some j))
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let delta :=
    SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i) hU (isOpen_iUnion hV) hc 4
  let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 4 ≃ₗ[ℤ]
      (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd 4).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) 4).symm.toAddEquiv).toIntLinearEquiv
  let J : (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 4) ≃ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 4 :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 4).toAddEquiv).toIntLinearEquiv
  have hinj : Function.Injective delta := nativeZeroConnectingHomomorphism_four_injective
  apply hinj
  apply E.injective
  apply J.injective
  change J (E (delta a)) = 0 at ht
  simpa only [map_zero] using ht

/-- The fixed native fifth Wang scalar vanishes. Subtract the signed local
reference, lift the zero-Wang differences to fiber classes, and apply the cusp,
elliptic and common regular-fiber equations to the SAME corrections.
Textbook: `CENTER_NATIVE_H5_VANISHING_TEXTBOOK.md`, HV1–HV11, equations (1)–(29).
Only retained local geometry and FREE signed-residual arithmetic are used. -/
theorem nativeZeroFifthWangCoordinate_vanishes
    (a : SingularMayerVietoris.SingularHomology (Space 0) 5) :
    nativeZeroFifthWangCoordinate a = 0 := by
  classical
  let Y (i : Puncture) :=
    ThreefoldOverlapMappingTorus.overlapHomologyEquiv i 4 (nativeZeroFifthBoundary a i)
  let k := nativeZeroFifthWangCoordinate a
  let rho := ThreefoldHomology.FifthDegree.fifthReferenceBoundary
  let tau := PeriodTorusHigherHomology.realTorusH4Equiv
  let d := ThreefoldHomology.FifthDegree.cuspResidualCoefficient
  have hzero := nativeZeroFifthBoundary_attachment_zero a
  have hregular :
      (∑ i : Puncture, ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4 (Y i)) = 0 := by
    calc
      _ = ∑ i : Puncture, SingularMayerVietoris.singularHomologyMap
          (ThreefoldHomology.overlapToRegularFamily i) 4 (nativeZeroFifthBoundary a i) :=
        Finset.sum_congr rfl (fun i _ => LinearMap.congr_fun
          (ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap_retraction i 4) _)
      _ = 0 := by
        rw [← ThreefoldHomology.starOverlapToRegularHomologyMap_apply]
        exact hzero.1
  have hcap (i : Puncture) :
      ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap i 4 (Y i) = 0 :=
    (LinearMap.congr_fun
      (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap_retraction i 4)
      (nativeZeroFifthBoundary a i)).trans (hzero.2 i)
  have hwang (i : Puncture) :
      PeriodFamily.FlatTorus.singularH3Coordinates
        (MappingTorusHomology.wangBoundary (ThreefoldOverlapMappingTorus.monodromy i) 3
          (Y i)) = Pi.single (3 : Fin 4) k :=
    ThreefoldHomology.FourthWang.overlap_wang_coordinates
      (nativeZeroFifthBoundary a) hzero.1 i
  have hrefwang (i : Puncture) :
      PeriodFamily.FlatTorus.singularH3Coordinates
        (MappingTorusHomology.wangBoundary (ThreefoldOverlapMappingTorus.monodromy i) 3
          (rho i)) = Pi.single (3 : Fin 4) 1 :=
    ThreefoldHomology.FifthDegree.fifthReferenceBoundary_wang_coordinates i
  have hrefregular : (∑ i : Puncture,
      ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4 (rho i)) = 0 :=
    ThreefoldHomology.FifthDegree.fifthReferenceBoundary_regular_sum_zero
  have hsingle : (Pi.single (3 : Fin 4) k : Fin 4 → ℤ) -
      k • (Pi.single (3 : Fin 4) 1 : Fin 4 → ℤ) = 0 := by
    ext j
    by_cases hj : j = 3
    · subst j; simp
    · simp [Pi.single_eq_of_ne hj]
  have hcorrection (i : Puncture) :
      MappingTorusHomology.wangBoundary (ThreefoldOverlapMappingTorus.monodromy i) 3
        (Y i - k • rho i) = 0 := by
    apply PeriodFamily.FlatTorus.singularH3Coordinates.injective
    rw [map_zero, map_sub, map_zsmul, map_sub, map_zsmul, hwang, hrefwang]
    exact hsingle
  have hex (i : Puncture) :
      ∃ b : SingularMayerVietoris.SingularHomology RealTorus₄ 4,
        MappingTorusHomology.fibreHomologyMap (ThreefoldOverlapMappingTorus.monodromy i) 4 b =
          Y i - k • rho i := by
    have hm : Y i - k • rho i ∈ LinearMap.range
        (MappingTorusHomology.fibreHomologyMap (ThreefoldOverlapMappingTorus.monodromy i) 4) := by
      rw [MappingTorusHomology.wang_exact_at_mappingTorus
        (ThreefoldOverlapMappingTorus.monodromy i) 3]
      exact hcorrection i
    exact hm
  choose b hb using hex
  have hcusp : tau (b Option.none) = -(k * d) := by
    have h := congrArg (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap Option.none 4)
      (hb Option.none)
    rw [ThreefoldHomologyCuspFibre.cuspCap_four_fibre, map_sub, map_zsmul,
      hcap, zero_sub] at h
    have hc := congrArg (fun x =>
      tau (ThreefoldHomologyCuspFibre.cuspFibreFourEquiv.symm x)) h
    simpa only [LinearEquiv.symm_apply_apply, map_neg, map_zsmul, smul_eq_mul,
      d, ThreefoldHomology.FifthDegree.cuspResidualCoefficient, rho,
      ThreefoldHomology.FifthDegree.fifthReferenceBoundary_cusp, tau] using hc
  have helliptic (j : Elliptic.Kind) :
      (j.order : ℤ) * γ j.twist * tau (b (Option.some j)) = k := by
    let capCoord :
        SingularMayerVietoris.SingularHomology
          (ThreefoldOverlapMappingTorus.Boundary (Option.some j)) 4 →ₗ[ℤ] ℤ :=
      (Elliptic.HigherHomology.surfaceH4Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod).toLinearMap.comp
        ((ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 4).toLinearMap.comp
          (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 4))
    have hunit : capCoord (PeriodFamily.Boundary.EllipticCapProduct.unitCapSectionClass j) = 1 :=
      PeriodFamily.Boundary.EllipticCapProduct.unitCapSectionClass_filling j
    have href : capCoord (rho (Option.some j)) = -1 :=
      (map_neg capCoord (PeriodFamily.Boundary.EllipticCapProduct.unitCapSectionClass j)).trans
        (congrArg Neg.neg hunit)
    have hy : capCoord (Y (Option.some j)) = 0 := by
      change Elliptic.HigherHomology.surfaceH4Equiv j
        (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
        (ThreefoldHomology.Finiteness.ellipticPieceRetractionHomologyEquiv j 4
          (ThreefoldOverlapMappingTorus.boundaryFillingHomologyMap (Option.some j) 4
            (Y (Option.some j)))) = 0
      rw [hcap, map_zero, map_zero]
    have hfibre : capCoord
        (MappingTorusHomology.fibreHomologyMap
          (ThreefoldOverlapMappingTorus.monodromy (Option.some j)) 4 (b (Option.some j))) =
        (j.order : ℤ) * γ j.twist * tau (b (Option.some j)) :=
      PeriodFamily.Boundary.EllipticTopFibre.boundaryFilling_fibre_h4_coordinates j _
    have h := congrArg capCoord (hb (Option.some j))
    rw [hfibre, map_sub, map_zsmul, hy, href] at h
    simpa using h
  have hthree : 3 * tau (b (Option.some .three)) = k := by
    simpa [Elliptic.Kind.order, Elliptic.Kind.twist, γ, ε] using helliptic .three
  have hfour : -4 * tau (b (Option.some .four)) = k := by
    simpa [Elliptic.Kind.order, Elliptic.Kind.twist, γ, ε'] using helliptic .four
  let I := SingularMayerVietoris.singularHomologyMap
    (PeriodFamily.Homology.familyFibreInclusion
      (PeriodFamily.regularData SpecialPeriods.specialPeriodMap
        SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂)
      PeriodFamily.Homology.normalizedSlitBaseLift) 4
  have hinj : Function.Injective I :=
    PeriodFamily.Boundary.normalizedFamilyFibreHomologyFour_injective
      (PeriodFamily.regularData SpecialPeriods.specialPeriodMap
        SpecialPeriods.specialPeriodMap_generator₁ SpecialPeriods.specialPeriodMap_generator₂)
  have hsum : (∑ i : Puncture, b i) = 0 := by
    apply hinj
    rw [map_zero, map_sum]
    calc
      _ = ∑ i : Puncture, ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
          (MappingTorusHomology.fibreHomologyMap (ThreefoldOverlapMappingTorus.monodromy i) 4
            (b i)) :=
        Finset.sum_congr rfl (fun i _ =>
          (PeriodFamily.Boundary.boundaryRegularHomologyMap_common_fibre_apply i 4 (b i)).symm)
      _ = ∑ i : Puncture, ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
          (Y i - k • rho i) := Finset.sum_congr rfl (fun i _ => congrArg _ (hb i))
      _ = (∑ i : Puncture, ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4 (Y i)) -
          ∑ i : Puncture, k • ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
            (rho i) := by simp only [map_sub, map_zsmul, Finset.sum_sub_distrib]
      _ = 0 := by
        rw [hregular]
        have hscale :
            (∑ i : Puncture, k • ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
              (rho i)) =
            k • ∑ i : Puncture, ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
              (rho i) :=
          (map_sum (zsmulAddGroupHom (α := SingularMayerVietoris.SingularHomology
            SpecialPeriods.Threefold.SpecialRegularFamily 4) k)
            (fun i : Puncture => ThreefoldOverlapMappingTorus.boundaryRegularHomologyMap i 4
              (rho i)) Finset.univ).symm
        rw [hscale, hrefregular, zsmul_zero, sub_zero]
  have hcoordinates :
      tau (b Option.none) + (tau (b (Option.some .three)) + tau (b (Option.some .four))) = 0 := by
    have h := congrArg tau hsum
    rw [map_sum, Fintype.sum_option, map_zero] at h
    have hu : (Finset.univ : Finset Elliptic.Kind) = {.three, .four} := by
      ext j
      cases j <;> simp
    rw [hu, Finset.sum_pair (by decide : Elliptic.Kind.three ≠ .four)] at h
    exact h
  have hresidual : tau (b (Option.some .three)) + tau (b (Option.some .four)) = d * k := by
    rw [hcusp] at hcoordinates
    linear_combination hcoordinates
  exact ThreefoldHomology.signed_residual_coordinate_zero k
    (tau (b (Option.some .three))) (tau (b (Option.some .four))) d hthree hfour hresidual

/-- Native fifth homology is trivial: first prove the fixed scalar vanishes,
then apply its already-established native detector. Textbook: native H5
vanishing, HV12. No old ambient vanishing or global comparison is used. -/
theorem nativeZeroHomologyFive_subsingleton :
    Subsingleton (SingularMayerVietoris.SingularHomology (Space 0) 5) := by
  have hz (a : SingularMayerVietoris.SingularHomology (Space 0) 5) : a = 0 :=
    nativeZeroFifthWangCoordinate_eq_zero a (nativeZeroFifthWangCoordinate_vanishes a)
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-- Native fourth homology is the actual signed LOCAL degree-three attachment
kernel. Local cap/source/fiber surjectivity gives the native degree-four left
map onto; native exactness and the SAME chart/bridge coordinates identify its
connecting image with this kernel. Textbook: native H4 kernel, H4K1–H4K12.
No ambient H4 equivalence, residual normalization or vanishing is used. -/
def nativeZeroHomologyFourKernelEquiv :
    SingularMayerVietoris.SingularHomology (Space 0) 4 ≃ₗ[ℤ]
      LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3) := by
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  have hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  have hV (i : Puncture) : IsOpen (V i) := (liftedPatch 0 (Option.some i)).isOpen
  have hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  have hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let Z (n : ℕ) := ∀ i : Puncture,
    SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) n
  let E (n : ℕ) :
      SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) n ≃ₗ[ℤ] Z n :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd n).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) n).symm.toAddEquiv).toIntLinearEquiv
  let J (n : ℕ) : Z n ≃ₗ[ℤ] ThreefoldHomology.StarOverlapHomology n :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) n).toAddEquiv).toIntLinearEquiv
  let Q (n : ℕ) :
      (SingularMayerVietoris.SingularHomology U n ×
        SingularMayerVietoris.SingularHomology (↥(⋃ i, V i)) n) ≃ₗ[ℤ]
      (SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) n ×
        (∀ i : Puncture, SingularMayerVietoris.SingularHomology
          (SpecialPeriods.Threefold.localPiece (Option.some i)) n)) :=
    ((SingularHomology.homeomorphHomologyEquiv
        ((D 0).patchHomeomorph Option.none) n).symm.toAddEquiv.prodCongr
      ((DisjointOpenHomology.homologyEquiv V hV hd n).toAddEquiv.trans
        (AddEquiv.piCongrRight fun i =>
          (SingularHomology.homeomorphHomologyEquiv
            ((D 0).patchHomeomorph (Option.some i)) n).symm.toAddEquiv))).toIntLinearEquiv
  let f (n : ℕ) : Z n →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) n :=
    SingularHomology.intLinearMapOfAddHom
      { toFun := fun z => ∑ i, SingularMayerVietoris.singularHomologyMap
          (localOverlapToRegularPiece 0 i) n (z i)
        map_zero' := by
          change (∑ i, SingularMayerVietoris.singularHomologyMap
            (localOverlapToRegularPiece 0 i) n (0 : SingularMayerVietoris.SingularHomology
              (LocalOverlap 0 i) n)) = 0
          simp only [map_zero, Finset.sum_const_zero]
        map_add' := by
          intro a b
          change (∑ i, SingularMayerVietoris.singularHomologyMap
            (localOverlapToRegularPiece 0 i) n (a i + b i)) = _
          simp only [map_add, Finset.sum_add_distrib] }
  let g (n : ℕ) : Z n →ₗ[ℤ]
      (∀ i : Puncture, SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece (Option.some i)) n) :=
    SingularHomology.intLinearMapOfAddHom
      { toFun := fun z i => SingularMayerVietoris.singularHomologyMap
          (localOverlapToFillingPiece 0 i) n (z i)
        map_zero' := by
          ext i
          exact map_zero (SingularMayerVietoris.singularHomologyMap
            (localOverlapToFillingPiece 0 i) n)
        map_add' := by
          intro a b
          ext i
          exact map_add (SingularMayerVietoris.singularHomologyMap
            (localOverlapToFillingPiece 0 i) n) (a i) (b i) }
  let ell (n : ℕ) := SingularMayerVietoris.leftHomologyMap U (⋃ i, V i) n
  let delta := SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i)
    hU (isOpen_iUnion hV) hc 3
  let K (n : ℕ) := (E n).trans (J n)

  -- The same local bridge intertwines both attachment components.
  have hcoord (n : ℕ) (x : SingularMayerVietoris.SingularHomology
      (↥(U ∩ ⋃ i, V i)) n) :
      Q n (ell n x) = (f n (E n x), -g n (E n x)) :=
    native_leftHomologyMap_in_coordinates 0 n x
  have hreg (n : ℕ) (z : Z n) :
      ThreefoldHomology.starOverlapToRegularHomologyMap n (J n z) = f n z := by
    change (∑ i, SingularMayerVietoris.singularHomologyMap
      (ThreefoldHomology.overlapToRegularFamily i) n (J n z i)) = _
    exact Finset.sum_congr rfl (fun i _ =>
      LinearMap.congr_fun (zeroLocalOverlap_homology_squares i n).1 (z i))
  have hfill (n : ℕ) (z : Z n) :
      ThreefoldHomology.starOverlapToFillingsHomologyMap n (J n z) = g n z := by
    ext i
    exact LinearMap.congr_fun (zeroLocalOverlap_homology_squares i n).2 (z i)
  have hsigned (n : ℕ) (x : SingularMayerVietoris.SingularHomology
      (↥(U ∩ ⋃ i, V i)) n) :
      ThreefoldHomology.starLeftHomologyMap n (K n x) = Q n (ell n x) := by
    rw [hcoord, ThreefoldHomology.CapElimination.starLeft_regular_fillings]
    exact Prod.ext (hreg n (E n x)) (congrArg Neg.neg (hfill n (E n x)))
  -- Local cap/source/fiber geometry supplies the restricted regular surjection.
  have hlocal : Function.Surjective
      ((ThreefoldHomology.starOverlapToRegularHomologyMap 4).toAddMonoidHom.domRestrict
        (ThreefoldHomology.starOverlapToFillingsHomologyMap 4).toAddMonoidHom.ker) := by
    intro a
    have ha : a ∈ LinearMap.range
        (ThreefoldHomology.CapElimination.nativeCapKernelRegularMap 4) :=
      ThreefoldHomology.FourthDegree.nativeCapKernelRegularMap_four_surjective a
    rw [ThreefoldHomology.CapElimination.nativeCapKernelRegularMap_range] at ha
    obtain ⟨c, hc⟩ := ha
    exact ⟨⟨c.val, c.property⟩, hc⟩
  have hbridge : LinearMap.ker (g 4) =
      (LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4)).comap
        (J 4).toLinearMap := by
    ext z
    change g 4 z = 0 ↔ ThreefoldHomology.starOverlapToFillingsHomologyMap 4 (J 4 z) = 0
    rw [hfill]
  let bridge :
      LinearMap.ker (g 4) ≃ₗ[ℤ]
        LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4) :=
    let e : LinearMap.ker (g 4) ≃+
        LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4) := by
      letI := (LinearMap.ker (g 4)).module
      letI := (LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4)).module
      letI := ((LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4)).comap
        (J 4).toLinearMap).module
      exact (LinearEquiv.ofEq _ _ hbridge).toAddEquiv.trans
        ((J 4).ofSubmodule' (LinearMap.ker
          (ThreefoldHomology.starOverlapToFillingsHomologyMap 4))).toAddEquiv
    e.toIntLinearEquiv
  have hg : Function.Surjective (g 4) := by
    intro b
    obtain ⟨t, ht⟩ :=
      ThreefoldHomology.CapElimination.starOverlapToFillingsHomologyMap_surjective 4 b
    refine ⟨(J 4).symm t, ?_⟩
    rw [← hfill, LinearEquiv.apply_symm_apply]
    exact ht
  have hf : Function.Surjective
      ((f 4).toAddMonoidHom.domRestrict (g 4).toAddMonoidHom.ker) := by
    intro a
    obtain ⟨c, hc⟩ := hlocal a
    let c' : LinearMap.ker (ThreefoldHomology.starOverlapToFillingsHomologyMap 4) :=
      ⟨c.val, c.property⟩
    let b := bridge.symm c'
    refine ⟨⟨b.val, b.property⟩, ?_⟩
    change f 4 b.val = a
    have hb : J 4 b.val = c'.val :=
      congrArg Subtype.val (bridge.apply_symm_apply c')
    rw [← hreg, hb]
    exact hc
  -- The FREE signed-pair criterion gives the actual native left map onto.
  have hpair : Function.Surjective (fun z : Z 4 => (f 4 z, -g 4 z)) :=
    AddMonoidHom.surjective_signed_prod_of_surjective_ker
      (f 4).toAddMonoidHom (g 4).toAddMonoidHom hg hf
  have hleft : Function.Surjective (ell 4) := by
    intro q
    obtain ⟨z, hz⟩ := hpair (Q 4 q)
    refine ⟨(E 4).symm z, ?_⟩
    apply (Q 4).injective
    rw [hcoord, LinearEquiv.apply_symm_apply]
    exact hz
  -- Exactness kills the preceding map, then injects native H4 into overlap H3.
  have hexPair : Function.Exact (ell 4)
      (SingularMayerVietoris.rightHomologyMap U (⋃ i, V i) 4) :=
    LinearMap.exact_iff.mpr (SingularMayerVietoris.exact_at_pair U (⋃ i, V i)
      hU (isOpen_iUnion hV) hc 4).symm
  have hright : SingularMayerVietoris.rightHomologyMap U (⋃ i, V i) 4 = 0 :=
    (LinearMap.surjective_iff_eq_zero_of_exact hexPair).mp hleft
  have hexAmbient : Function.Exact
      (SingularMayerVietoris.rightHomologyMap U (⋃ i, V i) 4) delta :=
    LinearMap.exact_iff.mpr (SingularMayerVietoris.exact_at_ambient U (⋃ i, V i)
      hU (isOpen_iUnion hV) hc 3).symm
  have hinj : Function.Injective delta :=
    (LinearMap.injective_iff_eq_zero_of_exact hexAmbient).mpr hright
  let Phi : SingularMayerVietoris.SingularHomology (Space 0) 4 ≃ₗ[ℤ]
      LinearMap.ker (ell 3) :=
    let e : SingularMayerVietoris.SingularHomology (Space 0) 4 ≃+
        LinearMap.ker (ell 3) := by
      letI := (LinearMap.range delta).module
      letI := (LinearMap.ker (ell 3)).module
      exact (LinearEquiv.ofInjective delta hinj).toAddEquiv.trans
        (LinearEquiv.ofEq _ _ (SingularMayerVietoris.exact_at_intersection U (⋃ i, V i)
          hU (isOpen_iUnion hV) hc 3)).toAddEquiv
    e.toIntLinearEquiv
  -- Restrict the SAME coordinate equivalence to the actual signed local kernel.
  have hker : LinearMap.ker (ell 3) =
      (LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3)).comap (K 3).toLinearMap := by
    ext x
    change ell 3 x = 0 ↔ ThreefoldHomology.starLeftHomologyMap 3 (K 3 x) = 0
    rw [hsigned]
    exact ⟨fun h => by rw [h, map_zero]; rfl,
      fun h => (Q 3).injective (h.trans (map_zero (Q 3)).symm)⟩
  let Psi : LinearMap.ker (ell 3) ≃ₗ[ℤ]
      LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3) :=
    let e : LinearMap.ker (ell 3) ≃+
        LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3) := by
      letI := (LinearMap.ker (ell 3)).module
      letI := (LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3)).module
      letI := ((LinearMap.ker (ThreefoldHomology.starLeftHomologyMap 3)).comap
        (K 3).toLinearMap).module
      exact (LinearEquiv.ofEq _ _ hker).toAddEquiv.trans
        ((K 3).ofSubmodule' (LinearMap.ker
          (ThreefoldHomology.starLeftHomologyMap 3))).toAddEquiv
    e.toIntLinearEquiv
  exact Phi.trans Psi

/-- The native H4 kernel equivalence retains the actual connecting map,
forward overlap coordinates and native-to-LOCAL bridges. -/
theorem nativeZeroHomologyFourKernelEquiv_apply
    (a : SingularMayerVietoris.SingularHomology (Space 0) 4) :
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 3 ≃ₗ[ℤ]
      (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 3) := (CoverOverlapHomology.homologyEquiv U V hU hV hd 3).trans
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (localOverlapToLiftedHomeomorph 0 i) 3).symm.toAddEquiv).toIntLinearEquiv
  let J : (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 3) ≃ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 3 := (AddEquiv.piCongrRight fun i =>
    (SingularHomology.homeomorphHomologyEquiv
      (zeroLocalOverlapHomeomorph i) 3).toAddEquiv).toIntLinearEquiv
  let delta := SingularMayerVietoris.connectingHomomorphism U (⋃ i, V i)
    hU (isOpen_iUnion hV) hc 3
  (nativeZeroHomologyFourKernelEquiv a).val = J (E (delta a)) := by
  rfl

/-- Native fourth homology vanishes through its actual signed local kernel.
The local cap-kernel parametrization identifies the residual coordinate k with
k * r = 0. The retained local geometric normalization is r = 1, so k = 0;
injectivity of the same native-to-residual equivalence finishes the argument.
Textbook: CENTER_NATIVE_H4_RESIDUAL_TEXTBOOK.md, HR0–HR7.
No ambient H4 vanishing or comparison is used. -/
theorem nativeZeroHomologyFour_subsingleton :
    Subsingleton (SingularMayerVietoris.SingularHomology (Space 0) 4) := by
  let C : SingularMayerVietoris.SingularHomology (Space 0) 4 ≃ₗ[ℤ]
      LinearMap.ker ThreefoldHomology.ThirdDegree.residualMultiplication :=
    (nativeZeroHomologyFourKernelEquiv.toAddEquiv.trans
      ((ThreefoldHomology.ThirdDegree.starKernelNativeEquiv 3).toAddEquiv.trans
        ThreefoldHomology.ThirdDegree.residualNativeKernelEquiv.symm.toAddEquiv)).toIntLinearEquiv
  have hz (k : LinearMap.ker ThreefoldHomology.ThirdDegree.residualMultiplication) :
      k = 0 := by
    apply Subtype.ext
    have hk : k.val * ThreefoldHomology.ThirdDegree.referenceFibreCoefficient = 0 :=
      k.property
    rw [ThreefoldHomology.ThirdDegree.referenceFibreCoefficient_eq_one, mul_one] at hk
    exact hk
  exact ⟨fun a b => C.injective ((hz (C a)).trans (hz (C b)).symm)⟩

/-- The native zero-framing degree-six homology is the kernel of the actual sum of
regular attachment maps on its transition-source degree-five homology. This is the
native application in `CENTER_NATIVE_CONNECTING_KERNEL_TEXTBOOK.md` (CK5): apply
the general connecting/kernel theorem to the native patches, their actual charts
and squares, and the shared-piece degree-six and filling degree-five vanishings.
The target remains the native attachment kernel; no integer generator is selected. -/
def nativeZeroConnectingRegularKernelEquiv :
  let f : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →+
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    ∑ i, (SingularMayerVietoris.singularHomologyMap
      (localOverlapToRegularPiece 0 i) 5).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom
          (fun i => SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) i)
  let F : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro c x
        convert! f.map_zsmul c x using 1
        exact int_smul_eq_zsmul .. }
  SingularMayerVietoris.SingularHomology (Space 0) 6 ≃ₗ[ℤ] LinearMap.ker F := by
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  exact CoverLocalContributions.connectingRegularKernelEquiv
    U V hU hV hd hc
    ((D 0).patchHomeomorph Option.none)
    (fun i => (D 0).patchHomeomorph (Option.some i))
    (localOverlapToLiftedHomeomorph 0)
    (localOverlapToRegularPiece 0) (localOverlapToFillingPiece 0)
    (fun i => ContinuousMap.ext (localOverlap_regular_chart_square 0 i))
    (fun i => ContinuousMap.ext (localOverlap_filling_chart_square 0 i))
    5
    (ThreefoldHomology.Finiteness.regularHomology_subsingleton (by decide : 5 < 6))
    (fun i => ThreefoldHomology.Finiteness.fillingHomology_subsingleton i
      (by decide : 4 < 6))
    (fun i => ThreefoldHomology.Finiteness.fillingHomology_subsingleton i
      (by decide : 4 < 5))

/-- The native kernel equivalence sends a class to its chosen native connecting class
in the fixed transition-source overlap coordinates, as in the reviewed CK5 formula. -/
theorem nativeZeroConnectingRegularKernelEquiv_apply
    (x : SingularMayerVietoris.SingularHomology (Space 0) 6) :
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV : ∀ i, IsOpen (V i) := fun i => (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let hc : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  let E : SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 5 ≃ₗ[ℤ]
      (∀ i, SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd 5).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) 5).symm.toAddEquiv).toIntLinearEquiv
  (nativeZeroConnectingRegularKernelEquiv x).val =
    E (SingularMayerVietoris.connectingHomomorphism
      U (⋃ i, V i) hU (isOpen_iUnion hV) hc 5 x) := by
  rfl

/-- The actual local homology bridges identify the native regular attachment
kernel with the kernel of the old local regular sum. This is the restriction
in `CENTER_NATIVE_KERNEL_COORDINATES_TEXTBOOK.md`, equations (7)–(10).
The old overlaps remain old ambient intersections; no ambient homology
comparison or generator choice enters this local coordinate equivalence. -/
def nativeZeroRegularKernelOldCoordinatesEquiv :
  let f : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →+
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    ∑ i, (SingularMayerVietoris.singularHomologyMap
      (localOverlapToRegularPiece 0 i) 5).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom
          (fun i => SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) i)
  let F : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro c x
        convert! f.map_zsmul c x using 1
        exact int_smul_eq_zsmul .. }
  LinearMap.ker F ≃ₗ[ℤ]
    LinearMap.ker (ThreefoldHomology.starOverlapToRegularHomologyMap 5) := by
  intro f F
  let C : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) ≃ₗ[ℤ]
      ThreefoldHomology.StarOverlapHomology 5 :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 5).toAddEquiv).toIntLinearEquiv
  have h : (ThreefoldHomology.starOverlapToRegularHomologyMap 5).comp C.toLinearMap = F := by
    apply LinearMap.ext
    intro x
    change (∑ i, SingularMayerVietoris.singularHomologyMap
      (ThreefoldHomology.overlapToRegularFamily i) 5
        (SingularHomology.homeomorphHomologyEquiv
          (zeroLocalOverlapHomeomorph i) 5 (x i))) =
      (∑ i, (SingularMayerVietoris.singularHomologyMap
        (localOverlapToRegularPiece 0 i) 5).toAddMonoidHom.comp
          (Pi.evalAddMonoidHom
            (fun i => SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) i)) x
    rw [AddMonoidHom.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact LinearMap.congr_fun (zeroLocalOverlap_homology_squares i 5).1 (x i)
  have hker : LinearMap.ker F =
      (LinearMap.ker (ThreefoldHomology.starOverlapToRegularHomologyMap 5)).comap
        C.toLinearMap := by
    rw [← h]
    rfl
  exact (LinearEquiv.ofEq _ _ hker).trans
    (C.ofSubmodule' (LinearMap.ker (ThreefoldHomology.starOverlapToRegularHomologyMap 5)))

/-- Each forward coordinate is induced by the actual local zero-framing bridge. -/
theorem nativeZeroRegularKernelOldCoordinatesEquiv_apply :
  let f : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →+
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    ∑ i, (SingularMayerVietoris.singularHomologyMap
      (localOverlapToRegularPiece 0 i) 5).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom
          (fun i => SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) i)
  let F : (∀ i : Puncture,
      SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 5) →ₗ[ℤ]
      SingularMayerVietoris.SingularHomology
        (SpecialPeriods.Threefold.localPiece Option.none) 5 :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := by
        intro c x
        convert! f.map_zsmul c x using 1
        exact int_smul_eq_zsmul .. }
  ∀ (x : LinearMap.ker F) (i : Puncture),
    (nativeZeroRegularKernelOldCoordinatesEquiv x).val i =
      SingularHomology.homeomorphHomologyEquiv (zeroLocalOverlapHomeomorph i) 5 (x.val i) := by
  intros
  rfl

/-- Each inverse coordinate is the inverse homology equivalence of that same bridge. -/
theorem nativeZeroRegularKernelOldCoordinatesEquiv_symm_apply
    (y : LinearMap.ker (ThreefoldHomology.starOverlapToRegularHomologyMap 5))
    (i : Puncture) :
    (nativeZeroRegularKernelOldCoordinatesEquiv.symm y).val i =
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 5).symm (y.val i) := by
  rfl

/-! ## Minimal character-valued sequential van Kampen adapter -/

def rebaseCharacter {X G : Type*} [TopologicalSpace X] [Group G]
    {x y : X} (p : Path x y) (chi : FundamentalGroup X y →* G) :
    FundamentalGroup X x →* G :=
  chi.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom

def attachmentLift {G : Type*} [Group G]
    (ell : ℤ) (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (fU : (attachmentCover ell s i hi).UGroup →* G)
    (fV : (attachmentCover ell s i hi).VGroup →* G)
    (hcompat : (attachmentCover ell s i hi).Compatible fU fV) :
    FundamentalGroup (partialPatch ell (Insert.insert i s))
      (attachmentBase ell s i) →* G :=
  (attachmentCover ell s i hi).lift fU fV hcompat

theorem attachmentLift_comp_left {G : Type*} [Group G]
    (ell : ℤ) (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (fU : (attachmentCover ell s i hi).UGroup →* G)
    (fV : (attachmentCover ell s i hi).VGroup →* G)
    (hcompat : (attachmentCover ell s i hi).Compatible fU fV) :
    (attachmentLift ell s i hi fU fV hcompat).comp
        (attachmentCover ell s i hi).inclusionHomU = fU :=
  (attachmentCover ell s i hi).lift_comp_inclusionU fU fV hcompat

theorem attachmentLift_comp_right {G : Type*} [Group G]
    (ell : ℤ) (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (fU : (attachmentCover ell s i hi).UGroup →* G)
    (fV : (attachmentCover ell s i hi).VGroup →* G)
    (hcompat : (attachmentCover ell s i hi).Compatible fU fV) :
    (attachmentLift ell s i hi fU fV hcompat).comp
        (attachmentCover ell s i hi).inclusionHomV = fV :=
  (attachmentCover ell s i hi).lift_comp_inclusionV fU fV hcompat

theorem attachmentLift_surjective_of_left {G : Type*} [Group G]
    (ell : ℤ) (s : Finset Puncture) (i : Puncture) (hi : i ∉ s)
    (fU : (attachmentCover ell s i hi).UGroup →* G)
    (fV : (attachmentCover ell s i hi).VGroup →* G)
    (hcompat : (attachmentCover ell s i hi).Compatible fU fV)
    (hsurj : Function.Surjective fU) :
    Function.Surjective (attachmentLift ell s i hi fU fV hcompat) := by
  intro g
  obtain ⟨u, hu⟩ := hsurj g
  exact ⟨(attachmentCover ell s i hi).inclusionHomU u,
    (DFunLike.congr_fun
      (attachmentLift_comp_left ell s i hi fU fV hcompat) u).trans hu⟩

/-- The actual native regular inclusion has the retained LOCAL degree-two kernel range,
by the native cover and boundary coordinates of HC6, HC7, HC9 and the kernel branch of HC10. -/
theorem nativeZeroRegularInclusion_two_kernel :
    LinearMap.ker
      (SingularMayerVietoris.singularHomologyMap
        (⟨(D 0).inclusion Option.none,
          ((D 0).inclusion_openEmbedding Option.none).continuous⟩ :
          C(SpecialPeriods.Threefold.SpecialRegularFamily, Space 0)) 2) =
      LinearMap.range
        (ThreefoldHomology.CapElimination.nativeCapKernelRegularMap 2) := by
  let U : Set (Space 0) := liftedPatch 0 Option.none
  let V : Puncture → Set (Space 0) := fun i => liftedPatch 0 (Option.some i)
  let hU : IsOpen U := (liftedPatch 0 Option.none).isOpen
  let hV (i : Puncture) : IsOpen (V i) := (liftedPatch 0 (Option.some i)).isOpen
  let hd : Pairwise (Disjoint on V) := fun _ _ hij => liftedFilling_disjoint 0 hij
  let O := SingularMayerVietoris.SingularHomology (↥(U ∩ ⋃ i, V i)) 2
  let P := SingularMayerVietoris.SingularHomology U 2 ×
    SingularMayerVietoris.SingularHomology (↥(⋃ i, V i)) 2
  let Z := ∀ i : Puncture,
    SingularMayerVietoris.SingularHomology (LocalOverlap 0 i) 2
  let R := SingularMayerVietoris.SingularHomology
    SpecialPeriods.Threefold.SpecialRegularFamily 2
  let H := SingularMayerVietoris.SingularHomology (Space 0) 2
  let E : O ≃ₗ[ℤ] Z :=
    (CoverOverlapHomology.homologyEquiv U V hU hV hd 2).trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          (localOverlapToLiftedHomeomorph 0 i) 2).symm.toAddEquiv).toIntLinearEquiv
  let J : Z ≃ₗ[ℤ] ThreefoldHomology.StarOverlapHomology 2 :=
    (AddEquiv.piCongrRight fun i =>
      (SingularHomology.homeomorphHomologyEquiv
        (zeroLocalOverlapHomeomorph i) 2).toAddEquiv).toIntLinearEquiv
  let K : O ≃ₗ[ℤ] ThreefoldHomology.StarOverlapHomology 2 := E.trans J
  let Q : P ≃ₗ[ℤ] ThreefoldHomology.StarPairHomology 2 :=
    ((SingularHomology.homeomorphHomologyEquiv
      ((D 0).patchHomeomorph Option.none) 2).symm.toAddEquiv.prodCongr
      ((DisjointOpenHomology.homologyEquiv V hV hd 2).toAddEquiv.trans
        (AddEquiv.piCongrRight fun i =>
          (SingularHomology.homeomorphHomologyEquiv
            ((D 0).patchHomeomorph (Option.some i)) 2).symm.toAddEquiv))).toIntLinearEquiv
  let L : O →+ P :=
    (SingularMayerVietoris.leftHomologyMap U (⋃ i, V i) 2).toAddMonoidHom
  let T : P →+ H :=
    (SingularMayerVietoris.rightHomologyMap U (⋃ i, V i) 2).toAddMonoidHom
  let S : ThreefoldHomology.StarOverlapHomology 2 →+
      ThreefoldHomology.StarPairHomology 2 :=
    (ThreefoldHomology.starLeftHomologyMap 2).toAddMonoidHom
  let f : ThreefoldHomology.StarOverlapHomology 2 →+ R :=
    (ThreefoldHomology.starOverlapToRegularHomologyMap 2).toAddMonoidHom
  let g : ThreefoldHomology.StarOverlapHomology 2 →+
      ThreefoldHomology.StarFillingHomology 2 :=
    (ThreefoldHomology.starOverlapToFillingsHomologyMap 2).toAddMonoidHom
  let q : ThreefoldHomology.StarPairHomology 2 →+ H :=
    T.comp Q.toAddEquiv.symm.toAddMonoidHom
  let inclusion : C(SpecialPeriods.Threefold.SpecialRegularFamily, Space 0) :=
    ⟨(D 0).inclusion Option.none,
      ((D 0).inclusion_openEmbedding Option.none).continuous⟩
  let regular : R →ₗ[ℤ] H :=
    SingularMayerVietoris.singularHomologyMap inclusion 2
  have cover : U ∪ (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ partialPatch 0 Finset.univ := by rw [partialPatch_univ]; trivial
    rcases (mem_partialPatch 0 Finset.univ x).mp hx with h | ⟨i, _, hi⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have chart_inclusion : (SingularMayerVietoris.subtypeInclusion U).comp
      (⟨(D 0).patchHomeomorph Option.none,
        ((D 0).patchHomeomorph Option.none).continuous⟩ :
        C(SpecialPeriods.Threefold.SpecialRegularFamily, U)) = inclusion := by
    ext x
    rfl
  have q_symm (a : R) : Q.symm (a, 0) =
      (SingularHomology.homeomorphHomologyEquiv
        ((D 0).patchHomeomorph Option.none) 2 a, 0) := by
    apply Q.injective
    rw [Q.apply_symm_apply]
    change (a, 0) = ((SingularHomology.homeomorphHomologyEquiv
      ((D 0).patchHomeomorph Option.none) 2).symm
      (SingularHomology.homeomorphHomologyEquiv
        ((D 0).patchHomeomorph Option.none) 2 a), _)
    erw [LinearEquiv.symm_apply_apply]
    congr 1
    exact (map_zero ((DisjointOpenHomology.homologyEquiv V hV hd 2).toAddEquiv.trans
      (AddEquiv.piCongrRight fun i =>
        (SingularHomology.homeomorphHomologyEquiv
          ((D 0).patchHomeomorph (Option.some i)) 2).symm.toAddEquiv))).symm
  have regular_right (a : R) : q (a, 0) = regular a := by
    change SingularMayerVietoris.rightHomologyMap U (⋃ i, V i) 2 (Q.symm (a, 0)) = _
    rw [q_symm]
    have hr := SingularMayerVietoris.rightHomologyMap_apply U (⋃ i, V i) 2
      (SingularHomology.homeomorphHomologyEquiv ((D 0).patchHomeomorph Option.none) 2 a, 0)
    dsimp only [Prod.fst, Prod.snd] at hr
    erw [hr, map_zero, add_zero]
    have he := LinearMap.congr_fun
      (SingularHomology.homeomorphHomologyEquiv_toLinearMap
        ((D 0).patchHomeomorph Option.none) 2) a
    erw [he]
    change (SingularMayerVietoris.singularHomologyMap
      (SingularMayerVietoris.subtypeInclusion U) 2 ∘ₗ
      SingularMayerVietoris.singularHomologyMap
        (⟨(D 0).patchHomeomorph Option.none,
          ((D 0).patchHomeomorph Option.none).continuous⟩ :
          C(SpecialPeriods.Threefold.SpecialRegularFamily, U)) 2) a = _
    rw [← SingularHomology.singularHomologyMap_comp]
    rfl
  have signed_coordinates (x : O) : S (K x) = Q (L x) := by
    have hc : Q (L x) =
        (∑ i, SingularMayerVietoris.singularHomologyMap
          (localOverlapToRegularPiece 0 i) 2 (E x i),
          fun i => -SingularMayerVietoris.singularHomologyMap
            (localOverlapToFillingPiece 0 i) 2 (E x i)) :=
      native_leftHomologyMap_in_coordinates 0 2 x
    rw [hc]
    change ThreefoldHomology.starLeftHomologyMap 2 (K x) = _
    rw [ThreefoldHomology.CapElimination.starLeft_regular_fillings]
    apply Prod.ext
    · dsimp only [Prod.fst]
      rw [ThreefoldHomology.starOverlapToRegularHomologyMap_apply]
      apply Finset.sum_congr rfl
      intro i hi
      exact LinearMap.congr_fun (zeroLocalOverlap_homology_squares i 2).1 (E x i)
    · funext i
      exact congrArg Neg.neg
        (LinearMap.congr_fun (zeroLocalOverlap_homology_squares i 2).2 (E x i))
  have left_square : S.comp K.toAddEquiv.toAddMonoidHom =
      Q.toAddEquiv.toAddMonoidHom.comp L := by
    apply AddMonoidHom.ext
    intro x
    exact signed_coordinates x
  have right_square : q.comp Q.toAddEquiv.toAddMonoidHom =
      (AddEquiv.refl H).toAddMonoidHom.comp T := by
    ext x
    exact congrArg T (Q.symm_apply_apply x)
  have native_exact : Function.Exact L T :=
    LinearMap.exact_iff.mpr
      (SingularMayerVietoris.exact_at_pair U (⋃ i, V i)
        hU (isOpen_iUnion hV) cover 2).symm
  have coordinate_exact : Function.Exact S q :=
    (Function.Exact.iff_of_ladder_addEquiv K.toAddEquiv Q.toAddEquiv
      (AddEquiv.refl H) left_square right_square).mpr native_exact
  have signed_exact : Function.Exact
      (fun t : ThreefoldHomology.StarOverlapHomology 2 => (f t, -g t)) q := by
    simpa only [show (fun t : ThreefoldHomology.StarOverlapHomology 2 => (f t, -g t)) = S from
      funext (fun t => (ThreefoldHomology.CapElimination.starLeft_regular_fillings 2 t).symm)]
      using coordinate_exact
  have local_kernel_range : LinearMap.range
      (ThreefoldHomology.CapElimination.nativeCapKernelRegularMap 2) =
        ThreefoldHomology.CapElimination.capKernelRegularImage 2 :=
    ThreefoldHomology.CapElimination.nativeCapKernelRegularMap_range 2
  have local_kernel_mem (a : R) :
      a ∈ ThreefoldHomology.CapElimination.capKernelRegularImage 2 ↔
        ∃ t : ThreefoldHomology.StarOverlapHomology 2, g t = 0 ∧ f t = a := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.val, t.property, ht⟩
    · rintro ⟨t, hg, hf⟩
      exact ⟨⟨t, hg⟩, hf⟩
  rw [local_kernel_range]
  apply Submodule.ext
  intro a
  change regular a = 0 ↔ a ∈ ThreefoldHomology.CapElimination.capKernelRegularImage 2
  rw [← regular_right a, local_kernel_mem a]
  exact AddMonoidHom.restrict_left_eq_zero_iff_of_signed_exact f g q signed_exact a

end W4W1.CenterChargedAssembly
