/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lib.Topology.Sheaves.Cohomology.ThreePunctureCut
public import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.TwoSimplyConnectedCover
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic.Group

/-!
# Caps, the theta graph and cover trivialisations of a three-puncture cut

For a three-puncture cut of `X` with open complement `U` of the three deleted points, each closed
cap with its three vertices removed is the barycentric triangle minus its vertices; it contracts
linearly to its centre, avoiding the vertices.

On the closed sector of the triangle where `λₖ` is maximal put `b = λₖ₊₁ + λₖ₊₂` and
`c = max (λₖ₊₁, λₖ₊₂)`; the tripod retraction is `rₖ = c/(b+c)`, `rⱼ = λⱼ/(b+c)` for `j ≠ k`.
Its maximal coordinate is attained twice, so its image is the tripod joining the centre to the
three edge midpoints, and on a tie between maximal coordinates `b + c = 1` and `r` is the
identity.  The segment homotopy from the identity to `r` avoids the vertices, fixes the tripod
and contracts every boundary edge linearly to its midpoint, so the two cap homotopies glue to a
deformation retraction of `U` onto the theta graph formed by the two face centres and the three
crossings.

The loops `crossing e · (crossing 0)⁻¹` generate the fundamental group of `U`: the two open sets
obtained by deleting from `U` the closed tripod of the other cap joining its centre to its
vertices are contractible (push the three remaining kites of the other cap onto the seam, then
contract the cap), they cover `U`, and each path component of their overlap contains the
midpoint of an arc.

For a principal covering `p : E → U` with group `G`, lifting the cap contraction through the lift
of the centre selected by a face path gives a section of the cover over each cap.  The label of
arc `e` is defined by the inverse lift-endpoint convention: the lift from `e₀` of the loop through
the two face paths and the crossing of `e` ends at `(label e)⁻¹ • e₀`.  The two cap sections
differ along the arc by the inverse label.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-! ## Ordered barycentric coordinates -/

/-- The largest of three real coordinates. -/
def cutMax (x : Fin 3 → ℝ) : ℝ :=
  max (max (x 0) (x 1)) (x 2)

/-- The middle one of three real coordinates. -/
def cutMid (x : Fin 3 → ℝ) : ℝ :=
  x 0 + x 1 + x 2 - cutMax x - cutMin x

theorem continuous_cutMax : Continuous cutMax := by
  unfold cutMax; fun_prop

theorem continuous_cutMid : Continuous cutMid := by
  unfold cutMid
  have := continuous_cutMax
  have := continuous_cutMin
  fun_prop

/-- The three coordinates around a smallest one. -/
theorem cut_sorted_min (x : Fin 3 → ℝ) (m : Fin 3) (hm : ∀ j, x m ≤ x j) :
    cutMin x = x m ∧ cutMax x = max (x (m + 1)) (x (m + 2)) ∧
      cutMid x = min (x (m + 1)) (x (m + 2)) := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  unfold cutMid cutMax cutMin
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h0 h1 h2
  · show _ = x 0 ∧ _ = max (x 1) (x 2) ∧ _ = min (x 1) (x 2)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · show _ = x 1 ∧ _ = max (x 2) (x 0) ∧ _ = min (x 2) (x 0)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · show _ = x 2 ∧ _ = max (x 0) (x 1) ∧ _ = min (x 0) (x 1)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

/-- The three coordinates around a largest one. -/
theorem cut_sorted_max (x : Fin 3 → ℝ) (k : Fin 3) (hk : ∀ j, x j ≤ x k) :
    cutMax x = x k ∧ cutMin x = min (x (k + 1)) (x (k + 2)) ∧
      cutMid x = max (x (k + 1)) (x (k + 2)) := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  unfold cutMid cutMax cutMin
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h0 h1 h2
  · show _ = x 0 ∧ _ = min (x 1) (x 2) ∧ _ = max (x 1) (x 2)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · show _ = x 1 ∧ _ = min (x 2) (x 0) ∧ _ = max (x 2) (x 0)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
  · show _ = x 2 ∧ _ = min (x 0) (x 1) ∧ _ = max (x 0) (x 1)
    refine ⟨?_, ?_, ?_⟩ <;> simp only [min_def, max_def] <;> split_ifs <;> linarith

theorem exists_min_index (x : Fin 3 → ℝ) : ∃ m, ∀ j, x m ≤ x j := by
  obtain ⟨m, hm⟩ := exists_cutMin_eq x
  exact ⟨m, fun j => hm ▸ cutMin_le x j⟩

theorem exists_max_index (x : Fin 3 → ℝ) : ∃ k, ∀ j, x j ≤ x k := by
  obtain ⟨m, hm⟩ := exists_min_index (fun j => -x j)
  exact ⟨m, fun j => neg_le_neg_iff.mp (hm j)⟩

theorem cut_sum_rot (x : Fin 3 → ℝ) (m : Fin 3) :
    x 0 + x 1 + x 2 = x m + x (m + 1) + x (m + 2) := by
  fin_cases m <;> simp <;> ring

theorem cut_index_cases (m j : Fin 3) : j = m ∨ j = m + 1 ∨ j = m + 2 := by
  fin_cases m <;> fin_cases j <;> simp

theorem cut_index_ne (m : Fin 3) : m + 1 ≠ m ∧ m + 2 ≠ m ∧ m + 2 ≠ m + 1 := by
  fin_cases m <;> decide

theorem cutMax_comp_neg (x : Fin 3 → ℝ) : cutMax (fun i => x (-i)) = cutMax x := by
  unfold cutMax
  have h1 : (-1 : Fin 3) = 2 := by decide
  have h2 : (-2 : Fin 3) = 1 := by decide
  simp only [neg_zero, h1, h2]
  simp only [max_def]
  split_ifs <;> linarith

theorem cutMid_comp_neg (x : Fin 3 → ℝ) : cutMid (fun i => x (-i)) = cutMid x := by
  unfold cutMid
  rw [cutMax_comp_neg, cutMin_comp_neg]
  have h1 : (-1 : Fin 3) = 2 := by decide
  have h2 : (-2 : Fin 3) = 1 := by decide
  simp only [neg_zero, h1, h2]
  ring

/-! ## Segments in the triangle -/

/-- The point `(1 - t) x + t y` of the triangle. -/
def cutDiscLine (t : unitInterval) (x y : CutDisc) : CutDisc :=
  ⟨fun k => (1 - (t : ℝ)) * x.val k + (t : ℝ) * y.val k, fun k => by
      have := x.property.1 k
      have := y.property.1 k
      have : 0 ≤ (t : ℝ) := t.2.1
      have : (t : ℝ) ≤ 1 := t.2.2
      positivity, by
      have hx := cutDisc_sum x
      have hy := cutDisc_sum y
      rw [Fin.sum_univ_three]
      linear_combination (1 - (t : ℝ)) * hx + (t : ℝ) * hy⟩

theorem cutDiscLine_value (t : unitInterval) (x y : CutDisc) (k : Fin 3) :
    (cutDiscLine t x y).val k = (1 - (t : ℝ)) * x.val k + (t : ℝ) * y.val k :=
  rfl

theorem continuous_cutDiscLine {Z : Type*} [TopologicalSpace Z] {t : Z → unitInterval}
    {x y : Z → CutDisc} (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun z => cutDiscLine (t z) (x z) (y z) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have h1 : Continuous fun z => (t z : ℝ) := continuous_subtype_val.comp ht
  have h2 : Continuous fun z => (x z).val k :=
    (continuous_apply k).comp (continuous_subtype_val.comp hx)
  have h3 : Continuous fun z => (y z).val k :=
    (continuous_apply k).comp (continuous_subtype_val.comp hy)
  exact ((continuous_const.sub h1).mul h2).add (h1.mul h3)

/-- A segment between two points with a coordinate below one stays below one there. -/
theorem cutDiscLine_lt_one {x y : CutDisc} {k : Fin 3} (hx : x.val k < 1) (hy : y.val k < 1)
    (t : unitInterval) : (cutDiscLine t x y).val k < 1 := by
  rw [cutDiscLine_value]
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases ht : (t : ℝ) < 1
  · have e1 : (1 - (t : ℝ)) * x.val k < 1 - (t : ℝ) := by
      have := mul_lt_mul_of_pos_left hx (by linarith : (0 : ℝ) < 1 - t)
      linarith
    have e2 : (t : ℝ) * y.val k ≤ t := by nlinarith
    linarith
  · have : (t : ℝ) = 1 := le_antisymm h1 (not_lt.mp ht)
    rw [this]
    linarith

theorem cutDiscLine_zero (x y : CutDisc) : cutDiscLine 0 x y = x := by
  apply Subtype.ext; funext k; simp [cutDiscLine]

theorem cutDiscLine_one (x y : CutDisc) : cutDiscLine 1 x y = y := by
  apply Subtype.ext; funext k; simp [cutDiscLine]

theorem cutDiscLine_self (t : unitInterval) (x : CutDisc) : cutDiscLine t x x = x := by
  apply Subtype.ext; funext k; simp only [cutDiscLine]; ring

/-! ## The caps -/

/-- Cap `i` of the cut with the three vertices removed, in barycentric coordinates. -/
abbrev CutCap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) : Type :=
  {z : CutDisc // D.face i z ∈ U}

/-- The inclusion of a cap into `U`. -/
def cutCapInclusion {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    C(CutCap U D i, U) :=
  ⟨fun z => ⟨D.face i z.val, z.property⟩, by fun_prop⟩

/-- The centre of a cap. -/
def cutCapCentre {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    CutCap U D i :=
  ⟨cutDiscCentre, (D.face_mem_iff i _).mpr fun k => by norm_num [cutDiscCentre]⟩

section Caps

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

theorem cutCap_lt_one {i : Fin 2} (z : CutCap U D i) (k : Fin 3) : z.val.val k < 1 :=
  (D.face_mem_iff i z.val).mp z.property k

/-- A point of the triangle with all coordinates below one, as a point of a cap. -/
def cutCapMk (i : Fin 2) (x : CutDisc) (hx : ∀ k, x.val k < 1) : CutCap U D i :=
  ⟨x, (D.face_mem_iff i x).mpr hx⟩

theorem cutCapInclusion_apply (i : Fin 2) (z : CutCap U D i) :
    (cutCapInclusion U D i z : X) = D.face i z.val :=
  rfl

theorem cutCapInclusion_isClosedEmbedding (i : Fin 2) :
    Topology.IsClosedEmbedding (cutCapInclusion U D i) :=
  (D.face_closedEmbedding i).restrictPreimage (U : Set X)

theorem cutCapInclusion_injective (i : Fin 2) : Function.Injective (cutCapInclusion U D i) :=
  (cutCapInclusion_isClosedEmbedding D i).injective

/-- The two caps cover `U`. -/
theorem cutCapInclusion_cover (i j : Fin 2) (hij : i ≠ j) (u : U) :
    u ∈ Set.range (cutCapInclusion U D i) ∨ u ∈ Set.range (cutCapInclusion U D j) := by
  obtain ⟨k, z, hz⟩ := D.face_cover u.val
  have hzU : D.face k z ∈ U := hz ▸ u.property
  have hk : k = i ∨ k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hk with rfl | rfl
  · exact Or.inl ⟨⟨z, hzU⟩, Subtype.ext hz⟩
  · exact Or.inr ⟨⟨z, hzU⟩, Subtype.ext hz⟩

/-- Two perimeter points of different faces have the same image exactly when their coordinates
correspond through the reflection. -/
theorem face_eq_face_iff (i j : Fin 2) (hij : i ≠ j) (x y : CutDisc) :
    D.face i x = D.face j y ↔ (x.val = fun k => y.val (-k)) ∧ ∃ k, y.val k = 0 := by
  have key : ∀ (x y : CutDisc), D.face 0 x = D.face 1 y ↔
      (x.val = fun k => y.val (-k)) ∧ ∃ k, y.val k = 0 := by
    intro x y
    constructor
    · intro h
      obtain ⟨w, hw⟩ : D.face 1 y ∈ Set.range D.seam := by
        rw [← D.face_intersection]; exact ⟨⟨x, h⟩, ⟨y, rfl⟩⟩
      have hy : y = cutBoundaryInclusion w := D.face_injective 1 (by
        rw [← hw, D.face_boundary]; rfl)
      have hx : x = cutBoundaryInclusion (cutReflection w) := D.face_injective 0 (by
        rw [h, ← hw, D.face_boundary, if_pos rfl, cutReflection_cutReflection])
      refine ⟨?_, ?_⟩
      · rw [hx, hy]; rfl
      · obtain ⟨k, hk⟩ := w.property
        exact ⟨k, by rw [hy]; exact hk⟩
    · rintro ⟨hxy, k, hk⟩
      let w : CutCircle := ⟨y, k, hk⟩
      have hx : x = cutBoundaryInclusion (cutReflection w) := Subtype.ext hxy
      rw [hx, D.face_boundary, if_pos rfl, cutReflection_cutReflection]
      exact (D.face_boundary 1 w).symm.trans (by simp; rfl)
  have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    fin_cases i <;> fin_cases j <;> simp_all
  rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key x y
  · rw [eq_comm, key y x]
    constructor
    · rintro ⟨hxy, k, hk⟩
      refine ⟨by rw [hxy]; funext k; simp, -k, ?_⟩
      rw [hxy]; simpa using hk
    · rintro ⟨hxy, k, hk⟩
      refine ⟨by rw [hxy]; funext k; simp, -k, ?_⟩
      rw [hxy]; simpa using hk

/-- Points of different caps with the same image in `U`. -/
theorem cutCapInclusion_eq_iff (i j : Fin 2) (hij : i ≠ j) (z : CutCap U D i) (z' : CutCap U D j) :
    cutCapInclusion U D i z = cutCapInclusion U D j z' ↔
      (z.val.val = fun k => z'.val.val (-k)) ∧ ∃ k, z'.val.val k = 0 := by
  rw [← face_eq_face_iff D i j hij]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- A cap point on the perimeter has exactly one vanishing coordinate. -/
theorem cutCap_perimeter {i : Fin 2} (z : CutCap U D i) {k : Fin 3} (hk : z.val.val k = 0) :
    0 < z.val.val (k + 1) ∧ 0 < z.val.val (k + 2) := by
  have hs := cut_sum_rot z.val.val k
  rw [cutDisc_sum] at hs
  have h1 := cutCap_lt_one D z (k + 1)
  have h2 := cutCap_lt_one D z (k + 2)
  have := z.val.property.1 (k + 1)
  have := z.val.property.1 (k + 2)
  constructor <;> by_contra h <;> push Not at h <;> linarith

end Caps

/-- The linear contraction of a cap to its centre. -/
def cutCapContraction {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    (ContinuousMap.id (CutCap U D i)).Homotopy
      (ContinuousMap.const (CutCap U D i) (cutCapCentre U D i)) where
  toFun p := cutCapMk D i (cutDiscLine p.1 p.2.val cutDiscCentre) fun k =>
    cutDiscLine_lt_one (cutCap_lt_one D p.2 k) (by norm_num [cutDiscCentre]) p.1
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_cutDiscLine continuous_fst
      (continuous_subtype_val.comp continuous_snd) continuous_const
  map_zero_left z := by
    apply Subtype.ext
    exact cutDiscLine_zero _ _
  map_one_left z := by
    apply Subtype.ext
    exact cutDiscLine_one _ _

/-- The coordinates of the cap contraction. -/
theorem cutCapContraction_value {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (t : unitInterval) (z : CutCap U D i) (k : Fin 3) :
    ((cutCapContraction U D i) (t, z)).val.val k =
      (1 - (t : ℝ)) * z.val.val k + (t : ℝ) / 3 := by
  change (1 - (t : ℝ)) * z.val.val k + (t : ℝ) * cutDiscCentre.val k = _
  simp only [cutDiscCentre]
  ring

/-! ## Gluing along two closed embeddings -/

theorem continuousOn_closedEmbedding_piece {T Z Y C : Type*} [TopologicalSpace T]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace C] {ι : C → Z}
    (hι : Topology.IsClosedEmbedding ι) (S : Set Z) {f : T × S → Y}
    (hf : Continuous fun p : {p : T × C // ι p.2 ∈ S} => f (p.val.1, ⟨ι p.val.2, p.property⟩)) :
    IsClosed {q : T × S | q.2.val ∈ Set.range ι} ∧
      ContinuousOn f {q : T × S | q.2.val ∈ Set.range ι} := by
  refine ⟨hι.isClosed_range.preimage (continuous_subtype_val.comp continuous_snd), ?_⟩
  let j : {p : T × C // ι p.2 ∈ S} → T × S := fun p => (p.val.1, ⟨ι p.val.2, p.property⟩)
  have hc : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
    ((hι.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have hj : Topology.IsInducing j := by
    refine Topology.IsInducing.of_comp hc (continuous_id.prodMap continuous_subtype_val) ?_
    exact (Topology.IsInducing.id.prodMap hι.isInducing).comp Topology.IsInducing.subtypeVal
  have hrange : {q : T × S | q.2.val ∈ Set.range ι} = j '' Set.univ := by
    ext ⟨t, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.image_univ]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨⟨(t, c), by rw [hc]; exact z.property⟩, ?_⟩
      simp only [j, Prod.mk.injEq, true_and]
      exact Subtype.ext hc
    · rintro ⟨p, hp⟩
      refine ⟨p.val.2, ?_⟩
      have := congrArg (fun q : T × S => q.2.val) hp
      simpa [j] using this
  rw [hrange, hj.continuousOn_image_iff]
  exact hf.continuousOn

/-- A function on `T × S`, for `S` a subset of a space covered by the images of two closed
embeddings, is continuous when it is continuous on each piece. -/
theorem continuous_of_closedEmbedding_cover {T Z Y A B : Type*} [TopologicalSpace T]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]
    {ιA : A → Z} {ιB : B → Z} (hA : Topology.IsClosedEmbedding ιA)
    (hB : Topology.IsClosedEmbedding ιB) (hcov : ∀ z, z ∈ Set.range ιA ∨ z ∈ Set.range ιB)
    (S : Set Z) {f : T × S → Y}
    (hfA : Continuous fun p : {p : T × A // ιA p.2 ∈ S} =>
      f (p.val.1, ⟨ιA p.val.2, p.property⟩))
    (hfB : Continuous fun p : {p : T × B // ιB p.2 ∈ S} =>
      f (p.val.1, ⟨ιB p.val.2, p.property⟩)) :
    Continuous f := by
  obtain ⟨hAc, hAf⟩ := continuousOn_closedEmbedding_piece hA S hfA
  obtain ⟨hBc, hBf⟩ := continuousOn_closedEmbedding_piece hB S hfB
  rw [← continuousOn_univ]
  have : (Set.univ : Set (T × S)) =
      {q | q.2.val ∈ Set.range ιA} ∪ {q | q.2.val ∈ Set.range ιB} := by
    ext q
    simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    exact hcov _
  rw [this]
  exact hAf.union_of_isClosed hBf hAc hBc

/-- A function on `T × Z`, for a space covered by the images of two closed embeddings, is
continuous when it is continuous on each piece. -/
theorem continuous_of_closedEmbedding_cover' {T Z Y A B : Type*} [TopologicalSpace T]
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]
    {ιA : A → Z} {ιB : B → Z} (hA : Topology.IsClosedEmbedding ιA)
    (hB : Topology.IsClosedEmbedding ιB) (hcov : ∀ z, z ∈ Set.range ιA ∨ z ∈ Set.range ιB)
    {f : T × Z → Y} (hfA : Continuous fun p : T × A => f (p.1, ιA p.2))
    (hfB : Continuous fun p : T × B => f (p.1, ιB p.2)) : Continuous f := by
  have h := continuous_of_closedEmbedding_cover hA hB hcov Set.univ
    (f := fun q => f (q.1, q.2.val))
    (hfA.comp (continuous_subtype_val)) (hfB.comp (continuous_subtype_val))
  exact h.comp (continuous_fst.prodMk (continuous_snd.subtype_mk fun _ => Set.mem_univ _))

section Glue

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

/-- The function on `T × U` given on the two caps by `F` and `G`. -/
def cutGlue {T Y : Type*} (i j : Fin 2) (hij : i ≠ j) (F : T × CutCap U D i → Y)
    (G : T × CutCap U D j → Y) : T × U → Y := by
  classical
  exact fun p => if h : p.2 ∈ Set.range (cutCapInclusion U D i) then F (p.1, h.choose)
    else G (p.1, ((cutCapInclusion_cover D i j hij p.2).resolve_left h).choose)

variable {T Y : Type*} {i j : Fin 2} {hij : i ≠ j} {F : T × CutCap U D i → Y}
  {G : T × CutCap U D j → Y}

theorem cutGlue_left (t : T) (z : CutCap U D i) :
    cutGlue D i j hij F G (t, cutCapInclusion U D i z) = F (t, z) := by
  classical
  have h : cutCapInclusion U D i z ∈ Set.range (cutCapInclusion U D i) := ⟨z, rfl⟩
  simp only [cutGlue, dif_pos h]
  congr
  exact cutCapInclusion_injective D i h.choose_spec

theorem cutGlue_right
    (hc : ∀ t z z', cutCapInclusion U D i z = cutCapInclusion U D j z' → F (t, z) = G (t, z'))
    (t : T) (z : CutCap U D j) :
    cutGlue D i j hij F G (t, cutCapInclusion U D j z) = G (t, z) := by
  classical
  by_cases h : cutCapInclusion U D j z ∈ Set.range (cutCapInclusion U D i)
  · simp only [cutGlue, dif_pos h]
    exact hc t _ z h.choose_spec
  · simp only [cutGlue, dif_neg h]
    congr
    exact cutCapInclusion_injective D j
      ((cutCapInclusion_cover D i j hij _).resolve_left h).choose_spec

variable [TopologicalSpace T] [TopologicalSpace Y]

theorem continuous_cutGlue
    (hc : ∀ t z z', cutCapInclusion U D i z = cutCapInclusion U D j z' → F (t, z) = G (t, z'))
    (hF : Continuous F) (hG : Continuous G) : Continuous (cutGlue D i j hij F G) := by
  refine continuous_of_closedEmbedding_cover' (cutCapInclusion_isClosedEmbedding D i)
    (cutCapInclusion_isClosedEmbedding D j) (cutCapInclusion_cover D i j hij) ?_ ?_
  · have : (fun p : T × CutCap U D i => cutGlue D i j hij F G (p.1, cutCapInclusion U D i p.2)) =
        F := funext fun p => cutGlue_left D p.1 p.2
    rw [this]; exact hF
  · have : (fun p : T × CutCap U D j => cutGlue D i j hij F G (p.1, cutCapInclusion U D j p.2)) =
        G := funext fun p => cutGlue_right D hc p.1 p.2
    rw [this]; exact hG

/-- The glued function restricted to a subset of `U` is continuous when its pieces are. -/
theorem continuous_cutGlue_restrict (S : Set U)
    (hc : ∀ t z z', cutCapInclusion U D i z = cutCapInclusion U D j z' → F (t, z) = G (t, z'))
    (hF : Continuous fun p : {p : T × CutCap U D i // cutCapInclusion U D i p.2 ∈ S} => F p.val)
    (hG : Continuous fun p : {p : T × CutCap U D j // cutCapInclusion U D j p.2 ∈ S} => G p.val) :
    Continuous fun q : T × S => cutGlue D i j hij F G (q.1, q.2.val) := by
  refine continuous_of_closedEmbedding_cover (cutCapInclusion_isClosedEmbedding D i)
    (cutCapInclusion_isClosedEmbedding D j) (cutCapInclusion_cover D i j hij) S ?_ ?_
  · have : (fun p : {p : T × CutCap U D i // cutCapInclusion U D i p.2 ∈ S} =>
        cutGlue D i j hij F G (p.val.1, cutCapInclusion U D i p.val.2)) = fun p => F p.val :=
      funext fun p => cutGlue_left D p.val.1 p.val.2
    exact this ▸ hF
  · have : (fun p : {p : T × CutCap U D j // cutCapInclusion U D j p.2 ∈ S} =>
        cutGlue D i j hij F G (p.val.1, cutCapInclusion U D j p.val.2)) = fun p => G p.val :=
      funext fun p => cutGlue_right D hc p.val.1 p.val.2
    exact this ▸ hG

end Glue

/-! ## The tripod retraction -/

/-- The tripod retraction `rⱼ = min (λⱼ, λ_mid) / (λ_min + 2 λ_mid)` in barycentric coordinates,
written with the denominator `∑ λ - λ_max + λ_mid`. -/
def cutTripodVector (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => min (x j) (cutMid x) / (x 0 + x 1 + x 2 - cutMax x + cutMid x)

theorem continuous_cutTripodVector {Z : Type*} [TopologicalSpace Z] {x : Z → Fin 3 → ℝ}
    (hx : Continuous x) (hd : ∀ z, x z 0 + x z 1 + x z 2 - cutMax (x z) + cutMid (x z) ≠ 0) :
    Continuous fun z => cutTripodVector (x z) := by
  refine continuous_pi fun j => ?_
  have hm := continuous_cutMid.comp hx
  have hM := continuous_cutMax.comp hx
  refine Continuous.div (((continuous_apply j).comp hx).min hm) ?_ hd
  exact ((((continuous_apply 0).comp hx).add ((continuous_apply 1).comp hx)).add
    ((continuous_apply 2).comp hx)).sub hM |>.add hm

/-- The tripod retraction around a smallest coordinate `λₘ`: with `μ` the next one, it is
`(λₘ, μ, μ) / (λₘ + 2 μ)`. -/
theorem cutTripod_spec (x : CutDisc) (hx : ∀ k, x.val k < 1) (m : Fin 3)
    (hm : ∀ j, x.val m ≤ x.val j) :
    0 < min (x.val (m + 1)) (x.val (m + 2)) ∧
    x.val 0 + x.val 1 + x.val 2 - cutMax x.val + cutMid x.val =
      x.val m + 2 * min (x.val (m + 1)) (x.val (m + 2)) ∧
    cutTripodVector x.val m =
      x.val m / (x.val m + 2 * min (x.val (m + 1)) (x.val (m + 2))) ∧
    cutTripodVector x.val (m + 1) = min (x.val (m + 1)) (x.val (m + 2)) /
      (x.val m + 2 * min (x.val (m + 1)) (x.val (m + 2))) ∧
    cutTripodVector x.val (m + 2) = min (x.val (m + 1)) (x.val (m + 2)) /
      (x.val m + 2 * min (x.val (m + 1)) (x.val (m + 2))) := by
  obtain ⟨-, hM, hmid⟩ := cut_sorted_min x.val m hm
  have hrot := cut_sum_rot x.val m
  have hs := cutDisc_sum x
  set a := x.val (m + 1)
  set b := x.val (m + 2)
  have hden : x.val 0 + x.val 1 + x.val 2 - cutMax x.val + cutMid x.val =
      x.val m + 2 * min a b := by
    rw [hM, hmid, hrot]
    have := min_add_max a b
    linarith
  have hμ : 0 < min a b := by
    have h0 := x.property.1 m
    have ha := x.property.1 (m + 1)
    have hb := x.property.1 (m + 2)
    have hma := hm (m + 1)
    have hmb := hm (m + 2)
    by_contra hle
    have hz : min a b = 0 := le_antisymm (not_lt.mp hle) (le_min ha hb)
    rcases min_choice a b with h | h <;> rw [h] at hz
    · have : x.val m = 0 := le_antisymm (hma.trans_eq hz) h0
      have := hx (m + 2)
      linarith
    · have : x.val m = 0 := le_antisymm (hmb.trans_eq hz) h0
      have := hx (m + 1)
      linarith
  refine ⟨hμ, hden, ?_, ?_, ?_⟩
  · simp only [cutTripodVector]
    rw [hden, hmid, min_eq_left (le_min (hm _) (hm _))]
  · simp only [cutTripodVector]
    rw [hden, hmid, min_eq_right (min_le_left _ _)]
  · simp only [cutTripodVector]
    rw [hden, hmid, min_eq_right (min_le_right _ _)]

/-- The tripod retraction of a point of the triangle other than a vertex is a point of the
triangle other than a vertex. -/
theorem cutTripod_mem (x : CutDisc) (hx : ∀ k, x.val k < 1) :
    (∀ j, 0 ≤ cutTripodVector x.val j) ∧ ∑ j, cutTripodVector x.val j = 1 ∧
      ∀ j, cutTripodVector x.val j < 1 := by
  obtain ⟨m, hm⟩ := exists_min_index x.val
  obtain ⟨hμ, -, h0, h1, h2⟩ := cutTripod_spec x hx m hm
  have hxm := x.property.1 m
  set μ := min (x.val (m + 1)) (x.val (m + 2))
  have hd : 0 < x.val m + 2 * μ := by linarith
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · rcases cut_index_cases m j with rfl | rfl | rfl
    · rw [h0]; positivity
    · rw [h1]; positivity
    · rw [h2]; positivity
  · rw [Fin.sum_univ_three, cut_sum_rot _ m, h0, h1, h2]
    field_simp
    ring
  · rcases cut_index_cases m j with rfl | rfl | rfl
    · rw [h0, div_lt_one hd]; linarith
    · rw [h1, div_lt_one hd]; linarith
    · rw [h2, div_lt_one hd]; linarith

theorem cutTripod_den_ne (x : CutDisc) (hx : ∀ k, x.val k < 1) :
    x.val 0 + x.val 1 + x.val 2 - cutMax x.val + cutMid x.val ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_min_index x.val
  obtain ⟨hμ, hden, -⟩ := cutTripod_spec x hx m hm
  rw [hden]
  have := x.property.1 m
  linarith

/-- The tripod retraction as a point of the triangle. -/
def cutTripodPoint (x : CutDisc) (hx : ∀ k, x.val k < 1) : CutDisc :=
  ⟨cutTripodVector x.val, (cutTripod_mem x hx).1, (cutTripod_mem x hx).2.1⟩

/-- The tripod retraction commutes with the reflection of the triangle. -/
theorem cutTripodVector_comp_neg (x : Fin 3 → ℝ) :
    cutTripodVector (fun k => x (-k)) = fun k => cutTripodVector x (-k) := by
  funext j
  simp only [cutTripodVector, cutMid_comp_neg, cutMax_comp_neg]
  congr 1
  have h1 : (-1 : Fin 3) = 2 := by decide
  have h2 : (-2 : Fin 3) = 1 := by decide
  simp only [neg_zero, h1, h2]
  ring

theorem le_cutMid_of_mem (x : CutDisc) : 0 ≤ cutMid x.val := by
  obtain ⟨m, hm⟩ := exists_min_index x.val
  obtain ⟨-, -, hmid⟩ := cut_sorted_min x.val m hm
  rw [hmid]
  exact le_min (x.property.1 _) (x.property.1 _)

/-- The tripod retraction keeps vanishing coordinates. -/
theorem cutTripodVector_zero (x : CutDisc) {k : Fin 3} (hk : x.val k = 0) :
    cutTripodVector x.val k = 0 := by
  simp only [cutTripodVector, hk, min_eq_left (le_cutMid_of_mem x), zero_div]

theorem le_cutMax (x : Fin 3 → ℝ) (j : Fin 3) : x j ≤ cutMax x := by
  fin_cases j
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

/-- The tripod retraction fixes the tripod: the points whose two largest coordinates agree. -/
theorem cutTripodVector_of_tripod (x : CutDisc) (h : cutMid x.val = cutMax x.val) :
    cutTripodVector x.val = x.val := by
  funext j
  have hs := cutDisc_sum x
  simp only [cutTripodVector, h, min_eq_left (le_cutMax _ j)]
  rw [show x.val 0 + x.val 1 + x.val 2 - cutMax x.val + cutMax x.val = 1 by linarith, div_one]

/-- The image of the tripod retraction lies on the tripod. -/
theorem cutTripod_tripod (x : CutDisc) (hx : ∀ k, x.val k < 1) :
    cutMid (cutTripodVector x.val) = cutMax (cutTripodVector x.val) := by
  obtain ⟨m, hm⟩ := exists_min_index x.val
  obtain ⟨hμ, -, h0, h1, h2⟩ := cutTripod_spec x hx m hm
  have hxm := x.property.1 m
  have hd : 0 < x.val m + 2 * min (x.val (m + 1)) (x.val (m + 2)) := by linarith
  have hle : x.val m ≤ min (x.val (m + 1)) (x.val (m + 2)) := le_min (hm _) (hm _)
  have hm' : ∀ j, cutTripodVector x.val m ≤ cutTripodVector x.val j := by
    intro j
    rcases cut_index_cases m j with rfl | rfl | rfl
    · exact le_rfl
    · rw [h0, h1]; exact div_le_div_of_nonneg_right hle hd.le
    · rw [h0, h2]; exact div_le_div_of_nonneg_right hle hd.le
  obtain ⟨-, hM, hmid⟩ := cut_sorted_min _ m hm'
  rw [hM, hmid, h1, h2, min_self, max_self]

/-- The tripod retraction of a cap. -/
def cutCapTripodRetraction {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    C(CutCap U D i, CutCap U D i) :=
  ⟨fun z => cutCapMk D i (cutTripodPoint z.val (cutCap_lt_one D z))
      (cutTripod_mem z.val (cutCap_lt_one D z)).2.2, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_cutTripodVector (continuous_subtype_val.comp continuous_subtype_val)
      fun z => cutTripod_den_ne z.val (cutCap_lt_one D z)⟩

theorem cutCapTripodRetraction_val {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (z : CutCap U D i) :
    (cutCapTripodRetraction U D i z).val.val = cutTripodVector z.val.val :=
  rfl

/-- The tripod retraction on the sector where `λₖ` is maximal. -/
theorem cutCapTripodRetraction_coordinate {X : TopCat.{0}} (U : Opens X)
    (D : ThreePunctureCut X U) (i : Fin 2)
    (z : CutCap U D i) (k : Fin 3) (hk : ∀ j, z.val.val j ≤ z.val.val k) (j : Fin 3) :
    (cutCapTripodRetraction U D i z).val.val j =
      (if j = k then max (z.val.val (k + 1)) (z.val.val (k + 2)) else z.val.val j) /
        (z.val.val (k + 1) + z.val.val (k + 2) +
          max (z.val.val (k + 1)) (z.val.val (k + 2))) := by
  change cutTripodVector z.val.val j = _
  obtain ⟨hM, -, hmid⟩ := cut_sorted_max z.val.val k hk
  have hrot := cut_sum_rot z.val.val k
  simp only [cutTripodVector, hM, hmid]
  rw [show z.val.val 0 + z.val.val 1 + z.val.val 2 - z.val.val k +
      max (z.val.val (k + 1)) (z.val.val (k + 2)) = z.val.val (k + 1) + z.val.val (k + 2) +
      max (z.val.val (k + 1)) (z.val.val (k + 2)) by linarith]
  congr 1
  split_ifs with hj
  · subst hj; exact min_eq_right (max_le (hk _) (hk _))
  · rcases cut_index_cases k j with rfl | rfl | rfl
    · exact absurd rfl hj
    · exact min_eq_left (le_max_left _ _)
    · exact min_eq_left (le_max_right _ _)

/-- The segment homotopy from the identity of a cap to its tripod retraction. -/
def cutCapTripodHomotopy {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    (ContinuousMap.id (CutCap U D i)).Homotopy (cutCapTripodRetraction U D i) where
  toFun p := cutCapMk D i (cutDiscLine p.1 p.2.val (cutCapTripodRetraction U D i p.2).val)
    fun k => cutDiscLine_lt_one (cutCap_lt_one D p.2 k) (cutCap_lt_one D _ k) p.1
  continuous_toFun := Continuous.subtype_mk (continuous_cutDiscLine continuous_fst
    (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp ((cutCapTripodRetraction U D i).continuous.comp continuous_snd))) _
  map_zero_left _ := Subtype.ext (cutDiscLine_zero _ _)
  map_one_left _ := Subtype.ext (cutDiscLine_one _ _)

/-- The coordinates of the segment homotopy to the tripod. -/
theorem cutCapTripodHomotopy_coordinate {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (t : unitInterval) (z : CutCap U D i) (j : Fin 3) :
    (cutCapTripodHomotopy U D i (t, z)).val.val j =
      (1 - (t : ℝ)) * z.val.val j + (t : ℝ) * (cutCapTripodRetraction U D i z).val.val j :=
  rfl

/-! ## The theta graph -/

/-- The theta graph: the union of the three crossings. -/
def cutTheta {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) : Set U :=
  ⋃ e : Fin 3, Set.range (cutCrossing U D e)

/-- Each edge midpoint is the midpoint of the arc opposite one vertex. -/
theorem cutArc_half_opposite (e : Fin 3) :
    ∃ m : Fin 3, ∀ j, (cutArc e ⟨1 / 2, by norm_num⟩).val.val j = if j = m then 0 else 1 / 2 := by
  refine ⟨e + 2, fun j => ?_⟩
  rw [cutArc_half_value]
  fin_cases e <;> fin_cases j <;> simp

theorem cutReflection_arc_half_opposite (e : Fin 3) :
    ∃ m : Fin 3, ∀ j, (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)).val.val j =
      if j = m then 0 else 1 / 2 := by
  refine ⟨-(e + 2), fun j => ?_⟩
  rw [cutReflection_value, cutArc_half_value]
  fin_cases e <;> fin_cases j <;> simp (config := { decide := true })

theorem cutArc_half_of_opposite (m : Fin 3) :
    ∀ j, (cutArc (m + 1) ⟨1 / 2, by norm_num⟩).val.val j = if j = m then 0 else 1 / 2 := by
  intro j
  rw [cutArc_half_value]
  fin_cases m <;> fin_cases j <;> simp

theorem cutReflection_arc_half_of_opposite (m : Fin 3) :
    ∀ j, (cutReflection (cutArc (-(m + 2)) ⟨1 / 2, by norm_num⟩)).val.val j =
      if j = m then 0 else 1 / 2 := by
  intro j
  rw [cutReflection_value, cutArc_half_value]
  fin_cases m <;> fin_cases j <;> simp (config := { decide := true })

theorem cutRadial_mid_value {z : CutCircle} {m : Fin 3}
    (hz : ∀ j, z.val.val j = if j = m then 0 else 1 / 2) (t : unitInterval) (j : Fin 3) :
    (cutRadial z t).val j = if j = m then (1 - (t : ℝ)) / 3 else (1 - (t : ℝ)) / 3 + (t : ℝ) / 2 := by
  rw [cutRadial_value, hz]
  split_ifs <;> ring

/-- The radial segments towards edge midpoints lie on the tripod. -/
theorem cutRadial_mid_tripod {z : CutCircle} {m : Fin 3}
    (hz : ∀ j, z.val.val j = if j = m then 0 else 1 / 2) (t : unitInterval) :
    cutMid (cutRadial z t).val = cutMax (cutRadial z t).val := by
  have hv := cutRadial_mid_value hz t
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have hm : ∀ j, (cutRadial z t).val m ≤ (cutRadial z t).val j := by
    intro j
    rw [hv m, if_pos rfl, hv j]
    split_ifs <;> linarith
  obtain ⟨-, hM, hmid⟩ := cut_sorted_min _ m hm
  have n1 := (cut_index_ne m).1
  have n2 := (cut_index_ne m).2.1
  rw [hM, hmid, hv, hv, if_neg n1, if_neg n2, min_self, max_self]

section Theta

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

/-- Every point of a crossing is the image of a point of the tripod of a cap. -/
theorem cutCrossing_cap (e : Fin 3) (s : unitInterval) :
    ∃ (i : Fin 2) (y : CutCap U D i), cutMid y.val.val = cutMax y.val.val ∧
      cutCapInclusion U D i y = cutCrossing U D e s := by
  rw [cutCrossing, Path.trans_apply]
  split_ifs with h
  · obtain ⟨m, hm⟩ := cutReflection_arc_half_opposite e
    exact ⟨0, ⟨cutRadial (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)) _,
      (D.face_mem_iff 0 _).mpr (cutRadial_lt_one (cutReflection_lt_one (cutArc_half_lt_one e)) _)⟩,
      cutRadial_mid_tripod hm _, rfl⟩
  · obtain ⟨m, hm⟩ := cutArc_half_opposite e
    exact ⟨1, ⟨cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) _,
      (D.face_mem_iff 1 _).mpr (cutRadial_lt_one (cutArc_half_lt_one e) _)⟩,
      cutRadial_mid_tripod hm _, rfl⟩

/-- A point of the triangle on the tripod is a radial point towards the midpoint of an edge. -/
theorem cutTripod_eq_radial (y : CutDisc) (hy : cutMid y.val = cutMax y.val) {m : Fin 3}
    (hm : ∀ j, y.val m ≤ y.val j) {z : CutCircle}
    (hz : ∀ j, z.val.val j = if j = m then 0 else 1 / 2) :
    ∃ s : unitInterval, (s : ℝ) = 1 - 3 * y.val m ∧ y = cutRadial z s := by
  obtain ⟨-, hM, hmid⟩ := cut_sorted_min y.val m hm
  have hab : y.val (m + 1) = y.val (m + 2) := by
    rw [hmid, hM] at hy
    have h1 := min_le_left (y.val (m + 1)) (y.val (m + 2))
    have h2 := min_le_right (y.val (m + 1)) (y.val (m + 2))
    have h3 := le_max_left (y.val (m + 1)) (y.val (m + 2))
    have h4 := le_max_right (y.val (m + 1)) (y.val (m + 2))
    linarith
  have hs := cut_sum_rot y.val m
  rw [cutDisc_sum] at hs
  have hy0 := y.property.1 m
  have hle := hm (m + 1)
  refine ⟨⟨1 - 3 * y.val m, by constructor <;> linarith⟩, rfl, ?_⟩
  apply Subtype.ext
  funext j
  rw [cutRadial_mid_value hz]
  simp only
  split_ifs with hj
  · subst hj; ring
  · rcases cut_index_cases m j with rfl | rfl | rfl
    · exact absurd rfl hj
    · linarith
    · linarith

/-- The tripods of the caps lie in the theta graph. -/
theorem cutCap_tripod_mem_theta (i : Fin 2) (y : CutCap U D i)
    (hy : cutMid y.val.val = cutMax y.val.val) :
    cutCapInclusion U D i y ∈ cutTheta U D := by
  obtain ⟨m, hm⟩ := exists_min_index y.val.val
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · obtain ⟨s, -, hys⟩ := cutTripod_eq_radial y.val hy hm (cutReflection_arc_half_of_opposite m)
    refine Set.mem_iUnion.mpr ⟨-(m + 2), ⟨(s : ℝ) / 2, by
      constructor <;> linarith [s.2.1, s.2.2]⟩, ?_⟩
    apply Subtype.ext
    rw [(cutCrossing_halves U D _ s).1, cutCapInclusion_apply, hys]
  · obtain ⟨s, -, hys⟩ := cutTripod_eq_radial y.val hy hm (cutArc_half_of_opposite m)
    let t : unitInterval := ⟨1 - (s : ℝ), by constructor <;> linarith [s.2.1, s.2.2]⟩
    refine Set.mem_iUnion.mpr ⟨m + 1, ⟨((t : ℝ) + 1) / 2, by
      constructor <;> linarith [t.2.1, t.2.2]⟩, ?_⟩
    apply Subtype.ext
    rw [(cutCrossing_halves U D _ t).2, cutCapInclusion_apply, hys]
    congr 2
    apply Subtype.ext
    show 1 - (1 - (s : ℝ)) = s
    ring

/-- Compatibility along the seam of two cap maps given by a coordinatewise construction that
commutes with the reflection and keeps vanishing coordinates. -/
theorem cutCap_compat {y₀ z₀ : CutCap U D 0} {y₁ z₁ : CutCap U D 1}
    (h : cutCapInclusion U D 0 z₀ = cutCapInclusion U D 1 z₁)
    (hneg : (z₀.val.val = fun k => z₁.val.val (-k)) → (y₀.val.val = fun k => y₁.val.val (-k)))
    (hzero : ∀ k, z₁.val.val k = 0 → y₁.val.val k = 0) :
    cutCapInclusion U D 0 y₀ = cutCapInclusion U D 1 y₁ := by
  rw [cutCapInclusion_eq_iff D 0 1 (by decide)] at h ⊢
  obtain ⟨h1, k, hk⟩ := h
  exact ⟨hneg h1, k, hzero k hk⟩

theorem cutTripod_compat (t : Unit) (z₀ : CutCap U D 0) (z₁ : CutCap U D 1)
    (h : cutCapInclusion U D 0 z₀ = cutCapInclusion U D 1 z₁) :
    (fun p : Unit × CutCap U D 0 => cutCapInclusion U D 0 (cutCapTripodRetraction U D 0 p.2))
        (t, z₀) =
      (fun p : Unit × CutCap U D 1 => cutCapInclusion U D 1 (cutCapTripodRetraction U D 1 p.2))
        (t, z₁) := by
  refine cutCap_compat D h (fun h1 => ?_) (fun k hk => ?_)
  · simp only [cutCapTripodRetraction_val, h1, cutTripodVector_comp_neg]
  · rw [cutCapTripodRetraction_val]; exact cutTripodVector_zero z₁.val hk

/-- The glued tripod retraction as a map of `U`. -/
def cutThetaGlue : Unit × U → U :=
  cutGlue D 0 1 (by decide)
    (fun p => cutCapInclusion U D 0 (cutCapTripodRetraction U D 0 p.2))
    (fun p => cutCapInclusion U D 1 (cutCapTripodRetraction U D 1 p.2))

theorem cutThetaGlue_cap (i : Fin 2) (z : CutCap U D i) :
    cutThetaGlue D ((), cutCapInclusion U D i z) =
      cutCapInclusion U D i (cutCapTripodRetraction U D i z) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · exact cutGlue_left D () z
  · exact cutGlue_right D (cutTripod_compat D) () z

theorem continuous_cutThetaGlue : Continuous (cutThetaGlue D) :=
  continuous_cutGlue D (cutTripod_compat D)
    ((cutCapInclusion U D 0).continuous.comp
      ((cutCapTripodRetraction U D 0).continuous.comp continuous_snd))
    ((cutCapInclusion U D 1).continuous.comp
      ((cutCapTripodRetraction U D 1).continuous.comp continuous_snd))

theorem cutThetaGlue_mem (u : U) : cutThetaGlue D ((), u) ∈ cutTheta U D := by
  rcases cutCapInclusion_cover D 0 1 (by decide) u with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rw [cutThetaGlue_cap]
    exact cutCap_tripod_mem_theta D 0 _ (cutTripod_tripod z.val (cutCap_lt_one D z))
  · rw [cutThetaGlue_cap]
    exact cutCap_tripod_mem_theta D 1 _ (cutTripod_tripod z.val (cutCap_lt_one D z))

end Theta

/-- The retraction of `U` onto the theta graph, glued from the tripod retractions of the caps. -/
def cutThetaRetraction {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) :
    C(U, cutTheta U D) :=
  ⟨fun u => ⟨cutThetaGlue D ((), u), cutThetaGlue_mem D u⟩,
    ((continuous_cutThetaGlue D).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- On a cap the theta retraction is the tripod retraction. -/
theorem cutThetaRetraction_cap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (z : CutCap U D i) :
    (cutThetaRetraction U D (cutCapInclusion U D i z)).val =
      cutCapInclusion U D i (cutCapTripodRetraction U D i z) :=
  cutThetaGlue_cap D i z

/-- The theta retraction fixes the theta graph. -/
theorem cutThetaRetraction_fixed {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (x : cutTheta U D) :
    cutThetaRetraction U D x.val = x := by
  obtain ⟨e, s, hs⟩ := Set.mem_iUnion.mp x.property
  obtain ⟨i, y, hy, hyx⟩ := cutCrossing_cap D e s
  apply Subtype.ext
  rw [← hs, ← hyx, cutThetaRetraction_cap]
  congr 1
  apply Subtype.ext; apply Subtype.ext
  exact cutTripodVector_of_tripod y.val hy

theorem cutTripodHomotopy_compat {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)
    (t : unitInterval) (z₀ : CutCap U D 0) (z₁ : CutCap U D 1)
    (h : cutCapInclusion U D 0 z₀ = cutCapInclusion U D 1 z₁) :
    (fun p : unitInterval × CutCap U D 0 => cutCapInclusion U D 0 (cutCapTripodHomotopy U D 0 p))
        (t, z₀) =
      (fun p : unitInterval × CutCap U D 1 =>
        cutCapInclusion U D 1 (cutCapTripodHomotopy U D 1 p)) (t, z₁) := by
  refine cutCap_compat D h (fun h1 => ?_) (fun k hk => ?_)
  · funext k
    change (1 - (t : ℝ)) * z₀.val.val k + (t : ℝ) * cutTripodVector z₀.val.val k =
      (1 - (t : ℝ)) * z₁.val.val (-k) + (t : ℝ) * cutTripodVector z₁.val.val (-k)
    rw [h1, cutTripodVector_comp_neg]
  · change (1 - (t : ℝ)) * z₁.val.val k + (t : ℝ) * cutTripodVector z₁.val.val k = 0
    rw [hk, cutTripodVector_zero z₁.val hk]
    ring

/-- The deformation retraction of `U` onto the theta graph, glued from the segment homotopies
of the caps. -/
def cutThetaHomotopy {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) :
    (ContinuousMap.id U).Homotopy
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(cutTheta U D, U)).comp (cutThetaRetraction U D)) where
  toFun := cutGlue D 0 1 (by decide)
    (fun p => cutCapInclusion U D 0 (cutCapTripodHomotopy U D 0 p))
    (fun p => cutCapInclusion U D 1 (cutCapTripodHomotopy U D 1 p))
  continuous_toFun := continuous_cutGlue D (cutTripodHomotopy_compat D)
    ((cutCapInclusion U D 0).continuous.comp (cutCapTripodHomotopy U D 0).continuous)
    ((cutCapInclusion U D 1).continuous.comp (cutCapTripodHomotopy U D 1).continuous)
  map_zero_left u := by
    rcases cutCapInclusion_cover D 0 1 (by decide) u with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [cutGlue_left D, (cutCapTripodHomotopy U D 0).apply_zero]; rfl
    · rw [cutGlue_right D (cutTripodHomotopy_compat D), (cutCapTripodHomotopy U D 1).apply_zero]
      rfl
  map_one_left u := by
    rcases cutCapInclusion_cover D 0 1 (by decide) u with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [cutGlue_left D, (cutCapTripodHomotopy U D 0).apply_one]
      exact (cutThetaRetraction_cap U D 0 z).symm
    · rw [cutGlue_right D (cutTripodHomotopy_compat D), (cutCapTripodHomotopy U D 1).apply_one]
      exact (cutThetaRetraction_cap U D 1 z).symm

/-- On a cap the deformation onto the theta graph is the segment homotopy to the tripod. -/
theorem cutThetaHomotopy_cap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (t : unitInterval) (z : CutCap U D i) :
    cutThetaHomotopy U D (t, cutCapInclusion U D i z) =
      cutCapInclusion U D i (cutCapTripodHomotopy U D i (t, z)) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · change cutGlue D 0 1 (by decide)
      (fun p => cutCapInclusion U D 0 (cutCapTripodHomotopy U D 0 p))
      (fun p => cutCapInclusion U D 1 (cutCapTripodHomotopy U D 1 p)) (t, _) = _
    exact cutGlue_left D t z
  · change cutGlue D 0 1 (by decide)
      (fun p => cutCapInclusion U D 0 (cutCapTripodHomotopy U D 0 p))
      (fun p => cutCapInclusion U D 1 (cutCapTripodHomotopy U D 1 p)) (t, _) = _
    exact cutGlue_right D (cutTripodHomotopy_compat D) t z

/-- The deformation onto the theta graph fixes the theta graph. -/
theorem cutThetaHomotopy_fixed {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (t : unitInterval) (x : cutTheta U D) :
    cutThetaHomotopy U D (t, x.val) = x.val := by
  obtain ⟨e, s, hs⟩ := Set.mem_iUnion.mp x.property
  obtain ⟨i, y, hy, hyx⟩ := cutCrossing_cap D e s
  rw [← hs, ← hyx, cutThetaHomotopy_cap]
  congr 1
  apply Subtype.ext
  change cutDiscLine t y.val (cutCapTripodRetraction U D i y).val = y.val
  have : (cutCapTripodRetraction U D i y).val = y.val :=
    Subtype.ext (cutTripodVector_of_tripod y.val hy)
  rw [this, cutDiscLine_self]

/-! ## Path lifting -/

section Lifting

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] {q : E → Y}

private theorem liftPath_point_congr' (cov : IsCoveringMap q) (γ : C(unitInterval, Y)) {e e' : E}
    (he : e = e') (h : γ 0 = q e) (h' : γ 0 = q e') :
    cov.liftPath γ e h = cov.liftPath γ e' h' := by
  subst he; rfl

omit [TopologicalSpace E] in
private theorem path_zero_eq' {y z : Y} (γ : Path y z) {a : E} (h : y = q a) :
    (γ : C(unitInterval, Y)) 0 = q a :=
  γ.source.trans h

private theorem liftPath_apply_one' (cov : IsCoveringMap q) {x y : Y} (γ : Path x y) (e : E)
    (h : (γ : C(unitInterval, Y)) 0 = q e) : q (cov.liftPath γ e h 1) = y :=
  (congrFun (cov.liftPath_lifts γ e h) 1).trans γ.target

private theorem liftPath_trans_one' (cov : IsCoveringMap q) {x y z : Y} (γ : Path x y)
    (γ' : Path y z) (e : E) (h₀ : ((γ.trans γ' : Path x z) : C(unitInterval, Y)) 0 = q e)
    (h₁ : (γ : C(unitInterval, Y)) 0 = q e)
    (h₂ : (γ' : C(unitInterval, Y)) 0 = q (cov.liftPath γ e h₁ 1)) :
    cov.liftPath (γ.trans γ') e h₀ 1 = cov.liftPath γ' (cov.liftPath γ e h₁ 1) h₂ 1 := by
  have h := congrArg (fun F : C(unitInterval, E) => F 1)
    (cov.liftPath_trans (x := x) (e := e) (by simpa using h₁) γ γ')
  simpa using h

private theorem liftPath_symm_one' (cov : IsCoveringMap q) {x y : Y} (γ : Path x y) (e : E)
    (h₁ : (γ : C(unitInterval, Y)) 0 = q e)
    (h₂ : (γ.symm : C(unitInterval, Y)) 0 = q (cov.liftPath γ e h₁ 1)) :
    cov.liftPath γ.symm (cov.liftPath γ e h₁ 1) h₂ 1 = e := by
  let Γ : Path e (cov.liftPath γ e h₁ 1) := ⟨cov.liftPath γ e h₁, cov.liftPath_zero .., rfl⟩
  have hΓ : (Γ.symm : C(unitInterval, E)) = cov.liftPath γ.symm (cov.liftPath γ e h₁ 1) h₂ := by
    refine (cov.eq_liftPath_iff' _).2 ⟨?_, by simp⟩
    funext t
    change q (cov.liftPath γ e h₁ (unitInterval.symm t)) = γ (unitInterval.symm t)
    exact congrFun (cov.liftPath_lifts γ e h₁) _
  rw [← hΓ]
  simp

private theorem liftPath_smul_one' {G : Type} [Group G] [MulAction G E]
    (hp : IsQuotientCoveringMap q G) (γ : C(unitInterval, Y)) (e : E) (g : G)
    (h₁ : γ 0 = q e) (h₂ : γ 0 = q (g • e)) :
    hp.isCoveringMap.liftPath γ (g • e) h₂ 1 = g • hp.isCoveringMap.liftPath γ e h₁ 1 := by
  have hΓ : (fun t => g • hp.isCoveringMap.liftPath γ e h₁ t) =
      hp.isCoveringMap.liftPath γ (g • e) h₂ := by
    refine (hp.isCoveringMap.eq_liftPath_iff _).2 ⟨?_, ?_, ?_⟩
    · exact (hp.continuous_const_smul g).comp (ContinuousMap.continuous _)
    · funext t
      simp only [Function.comp_apply, hp.map_smul]
      exact congrFun (hp.isCoveringMap.liftPath_lifts γ e h₁) t
    · exact congrArg (g • ·) (hp.isCoveringMap.liftPath_zero γ e h₁)
  rw [← hΓ]

/-- Two lifts of the same path with the same end point have the same starting point. -/
private theorem liftPath_start_eq (cov : IsCoveringMap q) {x y : Y} (γ : Path x y) {a b : E}
    (ha : (γ : C(unitInterval, Y)) 0 = q a) (hb : (γ : C(unitInterval, Y)) 0 = q b)
    (h : cov.liftPath γ a ha 1 = cov.liftPath γ b hb 1) : a = b := by
  have hA := liftPath_symm_one' cov γ a ha
    (path_zero_eq' _ (liftPath_apply_one' cov γ a ha).symm)
  have hB := liftPath_symm_one' cov γ b hb
    (path_zero_eq' _ (liftPath_apply_one' cov γ b hb).symm)
  rw [← hA, ← hB]
  exact congrArg (· 1) (liftPath_point_congr' cov _ h _ _)

/-- A continuous lift of a path is its lift from its starting point. -/
private theorem liftPath_eq_of_lift (cov : IsCoveringMap q) {x y : Y} (γ : Path x y)
    (Γ : C(unitInterval, E)) (hΓ : ∀ t, q (Γ t) = γ t) {e : E} (he : Γ 0 = e)
    (h : (γ : C(unitInterval, Y)) 0 = q e) : cov.liftPath γ e h 1 = Γ 1 := by
  have := (cov.eq_liftPath_iff' h).2 ⟨funext hΓ, he⟩
  rw [← this]

end Lifting

/-! ## Sections of a principal cover over the caps -/

/-- The cap contraction read backwards, from the centre to the identity, as a homotopy in `U`. -/
def cutCapExpansion {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) :
    C(unitInterval × CutCap U D i, U) :=
  (cutCapInclusion U D i).comp ((cutCapContraction U D i).toContinuousMap.comp
    ⟨fun q => (unitInterval.symm q.1, q.2), by fun_prop⟩)

theorem cutCapExpansion_apply {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (t : unitInterval) (z : CutCap U D i) :
    cutCapExpansion U D i (t, z) =
      cutCapInclusion U D i (cutCapContraction U D i (unitInterval.symm t, z)) :=
  rfl

theorem cutCapExpansion_zero {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (z : CutCap U D i) : cutCapExpansion U D i (0, z) = D.faceCentre U i := by
  rw [cutCapExpansion_apply, unitInterval.symm_zero, (cutCapContraction U D i).apply_one]
  rfl

theorem cutCapExpansion_one {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (z : CutCap U D i) : cutCapExpansion U D i (1, z) = cutCapInclusion U D i z := by
  rw [cutCapExpansion_apply, unitInterval.symm_one, (cutCapContraction U D i).apply_zero]
  rfl

theorem cutCapExpansion_centre {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (i : Fin 2) (t : unitInterval) :
    cutCapExpansion U D i (t, cutCapCentre U D i) = D.faceCentre U i := by
  rw [cutCapExpansion_apply]
  have : cutCapContraction U D i (unitInterval.symm t, cutCapCentre U D i) = cutCapCentre U D i := by
    apply Subtype.ext
    exact cutDiscLine_self _ _
  rw [this]
  rfl

/-- The lift of the cap expansion through the end of the lifted face path. -/
def cutCapLift {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    C(unitInterval × CutCap U D i, E) :=
  hp.isCoveringMap.liftHomotopy (cutCapExpansion U D i)
    (ContinuousMap.const _ (hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1))
    (fun z => by
      rw [cutCapExpansion_zero, ContinuousMap.const_apply, liftPath_apply_one' hp.isCoveringMap])

theorem cutCapLift_lifts {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2)
    (q : unitInterval × CutCap U D i) :
    p (cutCapLift U D p hp e₀ paths i q) = cutCapExpansion U D i q :=
  congrFun (hp.isCoveringMap.liftHomotopy_lifts _ _ _) q

/-- A section of the principal cover over cap `i`: the lift of the cap contraction, read
backwards from the centre, through the end of the lift of the face path `paths i`. -/
def cutCapSection {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) : C(CutCap U D i, E) :=
  (cutCapLift U D p hp e₀ paths i).comp ⟨fun z => (1, z), by fun_prop⟩

/-- The cap section is a section. -/
theorem cutCapSection_lifts {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) (z : CutCap U D i) :
    p (cutCapSection U D p hp e₀ paths i z) = cutCapInclusion U D i z := by
  change p (cutCapLift U D p hp e₀ paths i (1, z)) = _
  rw [cutCapLift_lifts U D p hp e₀ paths i, cutCapExpansion_one]

/-- The cap section takes the centre to the end of the lifted face path. -/
theorem cutCapSection_centre {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (i : Fin 2) :
    cutCapSection U D p hp e₀ paths i (cutCapCentre U D i) =
      hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1 := by
  set L := cutCapLift U D p hp e₀ paths i
  have key : (fun t : unitInterval => L (t, cutCapCentre U D i)) =
      fun _ => hp.isCoveringMap.liftPath (paths i) e₀ (by simp) 1 := by
    refine hp.isCoveringMap.eq_of_comp_eq (L.continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 ?_
    · funext t
      simp only [Function.comp_apply]
      rw [cutCapLift_lifts U D p hp e₀ paths i, cutCapExpansion_centre,
        liftPath_apply_one' hp.isCoveringMap]
    · exact hp.isCoveringMap.liftHomotopy_zero _ _ _ _
  exact congrFun key 1

set_option linter.unusedVariables false in
/-- The loop at the base point through the face path to the first face, the crossing of arc `e`,
and the face path back from the second face. -/
def cutLoop {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) : Path (p e₀) (p e₀) :=
  ((paths 0).trans (cutCrossing U D e)).trans (paths 1).symm

/-- The label of arc `e`: the lift of its loop from `e₀` ends at the inverse of the label applied
to `e₀`. -/
def cutLabel {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) : Fin 3 → G := fun e =>
  (hp.fiberEquivGroup (x := p e₀) ⟨e₀, rfl⟩
    ⟨hp.isCoveringMap.liftPath (cutLoop U D p hp e₀ paths e) e₀ (by simp) 1,
      (congrFun (hp.isCoveringMap.liftPath_lifts (cutLoop U D p hp e₀ paths e) e₀ (by simp)) 1).trans
        (Path.target _)⟩)⁻¹

/-- The inverse lift-endpoint convention for the labels. -/
theorem cutLabel_lift_endpoint {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) :
    hp.isCoveringMap.liftPath (cutLoop U D p hp e₀ paths e) e₀ (by simp) 1 =
      (cutLabel U D p hp e₀ paths e)⁻¹ • e₀ := by
  rw [cutLabel, inv_inv]
  exact (hp.fiberEquivGroup_smul_self (x := p e₀) ⟨e₀, rfl⟩ (e' := ⟨_, _⟩)).symm

/-- Lifting the face path to the first face followed by the crossing of arc `e` ends at the
inverse label applied to the end of the lifted face path to the second face. -/
theorem cutCrossing_lift_endpoint {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) :
    hp.isCoveringMap.liftPath ((paths 0).trans (cutCrossing U D e)) e₀ (by simp) 1 =
      (cutLabel U D p hp e₀ paths e)⁻¹ • hp.isCoveringMap.liftPath (paths 1) e₀ (by simp) 1 := by
  have h₃ : (paths 1 : C(unitInterval, U)) 0 = p e₀ := path_zero_eq' _ rfl
  set A := hp.isCoveringMap.liftPath ((paths 0).trans (cutCrossing U D e)) e₀ (by simp) 1 with hA
  set F := hp.isCoveringMap.liftPath (paths 1) e₀ h₃ 1 with hF
  have hAF : p A = p F := by
    rw [hA, hF, liftPath_apply_one' hp.isCoveringMap, liftPath_apply_one' hp.isCoveringMap]
  obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 hAF
  change k • F = A at hk
  have hF1 : p F = D.faceCentre U 1 := liftPath_apply_one' hp.isCoveringMap _ _ _
  have hloop : hp.isCoveringMap.liftPath (cutLoop U D p hp e₀ paths e) e₀ (by simp) 1 =
      k • e₀ := calc
    _ = hp.isCoveringMap.liftPath (paths 1).symm A
          (path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm) 1 :=
        liftPath_trans_one' hp.isCoveringMap _ _ _ _ _ _
    _ = hp.isCoveringMap.liftPath (paths 1).symm (k • F)
          (path_zero_eq' _ (by rw [hp.map_smul, hF1])) 1 := by
        rw [liftPath_point_congr' hp.isCoveringMap _ hk.symm]
    _ = k • hp.isCoveringMap.liftPath (paths 1).symm F
          (path_zero_eq' _ hF1.symm) 1 :=
        liftPath_smul_one' hp _ _ _ _ _
    _ = k • e₀ := congrArg (k • ·) (liftPath_symm_one' hp.isCoveringMap _ e₀ h₃ _)
  have hend := cutLabel_lift_endpoint U D p hp e₀ paths e
  have hcancel : (cutLabel U D p hp e₀ paths e)⁻¹ = k := by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ e₀ (hend.symm.trans hloop)
  rw [hcancel, hk]

theorem cutArc_lt_one (e : Fin 3) (t : cutIntervalInterior) (k : Fin 3) :
    (cutArc e t.val).val.val k < 1 := by
  obtain ⟨h0, h1⟩ := t.property
  change (1 - (t.val : ℝ)) * (if k = e then 1 else 0) + (t.val : ℝ) * (if k = e + 1 then 1 else 0) < 1
  have : k = e → k ≠ e + 1 := by rintro rfl; fin_cases k <;> decide
  split_ifs <;> simp_all

/-- The open arc `e` inside cap `i`. -/
def cutArcInCap {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) (e : Fin 3) :
    C(cutIntervalInterior, CutCap U D i) :=
  ⟨fun t => ⟨(if i = 0 then cutReflection (cutArc e t.val) else cutArc e t.val).val, by
      apply (D.face_mem_iff i _).mpr
      intro k
      split_ifs
      · exact cutReflection_lt_one (cutArc_lt_one e t) k
      · exact cutArc_lt_one e t k⟩, by
    refine Continuous.subtype_mk ?_ _
    split_ifs
    · exact continuous_subtype_val.comp (cutReflection.continuous.comp
        ((cutArc e).continuous.comp continuous_subtype_val))
    · exact continuous_subtype_val.comp ((cutArc e).continuous.comp continuous_subtype_val)⟩

/-- The open arc inside a cap is the arc of the cut. -/
theorem cutArcInCap_value {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2)
    (e : Fin 3) (t : cutIntervalInterior) :
    (cutCapInclusion U D i (cutArcInCap U D i e t) : X) = D.arc U e t.val := by
  rw [cutCapInclusion_apply]
  change D.face i (cutBoundaryInclusion
    (if i = 0 then cutReflection (cutArc e t.val) else cutArc e t.val)) = D.seam (cutArc e t.val)
  rw [D.face_boundary]
  split_ifs <;> simp [cutReflection_cutReflection]

/-- The section of the principal cover along the open arc `e`, read in the first cap. -/
def cutArcSection {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) :
    C(cutIntervalInterior, E) :=
  (cutCapSection U D p hp e₀ paths 0).comp (cutArcInCap U D 0 e)

theorem cutIntervalInterior_isPreconnected :
    _root_.IsPreconnected (cutIntervalInterior : Set CutInterval) := by
  have : (cutIntervalInterior : Set CutInterval) =
      Set.projIcc (0 : ℝ) 1 zero_le_one '' Set.Ioo 0 1 := by
    ext t
    constructor
    · intro ht
      refine ⟨t.val, ht, ?_⟩
      exact Set.projIcc_of_mem _ t.property
    · rintro ⟨x, hx, rfl⟩
      change 0 < (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ∧ (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) < 1
      rw [Set.projIcc_of_mem _ ⟨hx.1.le, hx.2.le⟩]
      exact hx
  rw [this]
  exact isPreconnected_Ioo.image _ continuous_projIcc.continuousOn

instance cutIntervalInterior_preconnectedSpace : PreconnectedSpace cutIntervalInterior :=
  Subtype.preconnectedSpace cutIntervalInterior_isPreconnected

/-- The midpoint of the open arc. -/
def cutIntervalHalf : cutIntervalInterior :=
  ⟨⟨1 / 2, by norm_num⟩, by norm_num, by norm_num⟩

section Transition

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
  (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3)

/-- The lift of the first half of the crossing from the end of the lifted face path ends at the
first cap section over the midpoint of the arc. -/
private theorem halfCrossing₀_lift
    (h : (D.halfCrossing₀ U e : C(unitInterval, U)) 0 =
      p (hp.isCoveringMap.liftPath (paths 0) e₀ (by simp) 1)) :
    hp.isCoveringMap.liftPath (D.halfCrossing₀ U e)
        (hp.isCoveringMap.liftPath (paths 0) e₀ (by simp) 1) h 1 =
      cutCapSection U D p hp e₀ paths 0 (cutArcInCap U D 0 e cutIntervalHalf) := by
  let Γ : C(unitInterval, E) := (cutCapSection U D p hp e₀ paths 0).comp
    ⟨fun t => ⟨cutRadial (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)) t,
      (D.face_mem_iff 0 _).mpr
        (cutRadial_lt_one (cutReflection_lt_one (cutArc_half_lt_one e)) t)⟩, by fun_prop⟩
  have hΓ : ∀ t, p (Γ t) = D.halfCrossing₀ U e t := fun t => by
    change p (cutCapSection U D p hp e₀ paths 0 _) = _
    rw [cutCapSection_lifts U D p hp e₀ paths 0]
    rfl
  have hΓ0 : Γ 0 = hp.isCoveringMap.liftPath (paths 0) e₀ (by simp) 1 := by
    rw [← cutCapSection_centre U D p hp e₀ paths 0]
    change cutCapSection U D p hp e₀ paths 0 _ = _
    congr 1
    apply Subtype.ext
    exact cutRadial_zero _
  rw [liftPath_eq_of_lift hp.isCoveringMap (D.halfCrossing₀ U e) Γ hΓ hΓ0 h]
  change cutCapSection U D p hp e₀ paths 0 _ = _
  congr 1
  apply Subtype.ext
  show cutRadial (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)) 1 = _
  rw [cutRadial_one]
  rfl

/-- The lift of the second half of the crossing from the second cap section over the midpoint
ends at the end of the lifted face path to the second face. -/
private theorem halfCrossing₁_lift
    (h : (D.halfCrossing₁ U e : C(unitInterval, U)) 0 =
      p (cutCapSection U D p hp e₀ paths 1 (cutArcInCap U D 1 e cutIntervalHalf))) :
    hp.isCoveringMap.liftPath (D.halfCrossing₁ U e)
        (cutCapSection U D p hp e₀ paths 1 (cutArcInCap U D 1 e cutIntervalHalf)) h 1 =
      hp.isCoveringMap.liftPath (paths 1) e₀ (by simp) 1 := by
  let Γ : C(unitInterval, E) := (cutCapSection U D p hp e₀ paths 1).comp
    ⟨fun t => ⟨cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) (unitInterval.symm t),
      (D.face_mem_iff 1 _).mpr (cutRadial_lt_one (cutArc_half_lt_one e) _)⟩, by fun_prop⟩
  have hΓ : ∀ t, p (Γ t) = D.halfCrossing₁ U e t := fun t => by
    change p (cutCapSection U D p hp e₀ paths 1 _) = _
    rw [cutCapSection_lifts U D p hp e₀ paths 1]
    rfl
  have hΓ0 : Γ 0 = cutCapSection U D p hp e₀ paths 1 (cutArcInCap U D 1 e cutIntervalHalf) := by
    change cutCapSection U D p hp e₀ paths 1 _ = _
    congr 1
    apply Subtype.ext
    show cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero, cutRadial_one]
    rfl
  rw [liftPath_eq_of_lift hp.isCoveringMap (D.halfCrossing₁ U e) Γ hΓ hΓ0 h,
    ← cutCapSection_centre U D p hp e₀ paths 1]
  change cutCapSection U D p hp e₀ paths 1 _ = _
  congr 1
  apply Subtype.ext
  show cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) (unitInterval.symm 1) = _
  rw [unitInterval.symm_one, cutRadial_zero]
  rfl

theorem cutArcInCap_eq (t : cutIntervalInterior) :
    cutCapInclusion U D 0 (cutArcInCap U D 0 e t) = cutCapInclusion U D 1 (cutArcInCap U D 1 e t) :=
  Subtype.ext ((cutArcInCap_value U D 0 e t).trans (cutArcInCap_value U D 1 e t).symm)

end Transition

/-- Along an open arc the two cap sections differ by the inverse label of the arc. -/
theorem cutArcSection_transition {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin 2, Path (p e₀) (D.faceCentre U i)) (e : Fin 3) (t : cutIntervalInterior) :
    cutArcSection U D p hp e₀ paths e t = (cutLabel U D p hp e₀ paths e)⁻¹ •
      cutCapSection U D p hp e₀ paths 1 (cutArcInCap U D 1 e t) := by
  set s₀ := cutCapSection U D p hp e₀ paths 0
  set s₁ := cutCapSection U D p hp e₀ paths 1
  set g := (cutLabel U D p hp e₀ paths e)⁻¹
  set a := s₀ (cutArcInCap U D 0 e cutIntervalHalf)
  set b := s₁ (cutArcInCap U D 1 e cutIntervalHalf)
  have hpa : p a = p b := by
    simp only [a, b, s₀, s₁, cutCapSection_lifts U D p hp e₀ paths]
    exact cutArcInCap_eq D e cutIntervalHalf
  have hb : (D.halfCrossing₁ U e : C(unitInterval, U)) 0 = p b :=
    path_zero_eq' _ (by
      rw [cutCapSection_lifts U D p hp e₀ paths 1]
      exact Subtype.ext (cutArcInCap_value U D 1 e cutIntervalHalf).symm)
  have hga : (D.halfCrossing₁ U e : C(unitInterval, U)) 0 = p (g • b) := by
    rw [hp.map_smul]; exact hb
  have haa : (D.halfCrossing₁ U e : C(unitInterval, U)) 0 = p a := hb.trans hpa.symm
  have hA0 : (D.halfCrossing₀ U e : C(unitInterval, U)) 0 =
      p (hp.isCoveringMap.liftPath (paths 0) e₀ (by simp) 1) :=
    path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm
  -- the lift of the whole crossing
  have hcross := cutCrossing_lift_endpoint U D p hp e₀ paths e
  rw [liftPath_trans_one' hp.isCoveringMap (paths 0) (cutCrossing U D e) e₀ _
      (path_zero_eq' _ rfl) (path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm),
    show cutCrossing U D e = (D.halfCrossing₀ U e).trans (D.halfCrossing₁ U e) from rfl,
    liftPath_trans_one' hp.isCoveringMap _ _ _ _ hA0
      (path_zero_eq' _ (liftPath_apply_one' hp.isCoveringMap _ _ _).symm),
    liftPath_point_congr' hp.isCoveringMap _ (halfCrossing₀_lift D p hp e₀ paths e hA0) _ haa]
    at hcross
  have hmid : a = g • b := by
    refine liftPath_start_eq hp.isCoveringMap (D.halfCrossing₁ U e) haa hga ?_
    rw [hcross, liftPath_smul_one' hp _ b g hb hga, halfCrossing₁_lift D p hp e₀ paths e hb]
  have hfun : (fun t => s₀ (cutArcInCap U D 0 e t)) = fun t => g • s₁ (cutArcInCap U D 1 e t) := by
    refine hp.isCoveringMap.eq_of_comp_eq (s₀.continuous.comp (cutArcInCap U D 0 e).continuous)
      ((hp.continuous_const_smul g).comp (s₁.continuous.comp (cutArcInCap U D 1 e).continuous))
      ?_ cutIntervalHalf hmid
    funext t
    simp only [Function.comp_apply, hp.map_smul, s₀, s₁, cutCapSection_lifts U D p hp e₀ paths]
    exact cutArcInCap_eq D e t
  exact congrFun hfun t

/-! ## Two contractible open sets covering the complement of the punctures -/

/-- A point of the triangle lies in a kite when its smallest coordinate is unique. -/
def cutKite (x : Fin 3 → ℝ) : Prop :=
  cutMin x < cutMid x

instance cutKite_decidable : DecidablePred cutKite :=
  fun x => inferInstanceAs (Decidable (cutMin x < cutMid x))

theorem cutKite_iff (x : Fin 3 → ℝ) (m : Fin 3) (hm : ∀ j, x m ≤ x j) :
    cutKite x ↔ x m < x (m + 1) ∧ x m < x (m + 2) := by
  obtain ⟨h1, -, h3⟩ := cut_sorted_min x m hm
  rw [cutKite, h1, h3, lt_min_iff]

/-- The push of a kite onto the edge opposite its smallest coordinate `λₘ`: at time `t` the
coordinate `λₘ` becomes `(1 - t) λₘ` and the other two gain `t λₘ / 2`. -/
def cutPushVector (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun j => x j + t / 2 * cutMin x * (1 - 3 * (max 0 (cutMid x - x j) / (cutMid x - cutMin x)))

theorem cutPush_spec (t : ℝ) (x : Fin 3 → ℝ) (m : Fin 3) (hm : ∀ j, x m ≤ x j)
    (hk : cutKite x) :
    cutPushVector t x m = (1 - t) * x m ∧ cutPushVector t x (m + 1) = x (m + 1) + t / 2 * x m ∧
      cutPushVector t x (m + 2) = x (m + 2) + t / 2 * x m := by
  obtain ⟨h1, -, h3⟩ := cut_sorted_min x m hm
  have hk' := hk
  rw [cutKite, h1] at hk'
  have hpos : 0 < cutMid x - x m := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [cutPushVector, h1]
    rw [max_eq_right hpos.le, div_self hpos.ne']
    ring
  · simp only [cutPushVector, h1]
    rw [max_eq_left (by rw [h3]; linarith [min_le_left (x (m + 1)) (x (m + 2))]), zero_div]
    ring
  · simp only [cutPushVector, h1]
    rw [max_eq_left (by rw [h3]; linarith [min_le_right (x (m + 1)) (x (m + 2))]), zero_div]
    ring

theorem cutPushVector_of_min_zero (t : ℝ) {x : Fin 3 → ℝ} (h : cutMin x = 0) :
    cutPushVector t x = x := by
  funext j
  simp [cutPushVector, h]

theorem cutPushVector_zero (x : Fin 3 → ℝ) : cutPushVector 0 x = x := by
  funext j
  simp [cutPushVector]

/-- The push keeps a kite in the triangle, away from the vertices, and in the kite. -/
theorem cutPush_mem (t : unitInterval) (x : CutDisc) (hk : cutKite x.val) :
    (∀ j, 0 ≤ cutPushVector t x.val j) ∧ ∑ j, cutPushVector t x.val j = 1 ∧
      (∀ j, cutPushVector t x.val j < 1) ∧ cutKite (cutPushVector t x.val) := by
  obtain ⟨m, hm⟩ := exists_min_index x.val
  obtain ⟨h0, h1, h2⟩ := cutPush_spec t x.val m hm hk
  obtain ⟨k1, k2⟩ := (cutKite_iff x.val m hm).mp hk
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hxm := x.property.1 m
  have hs := cut_sum_rot x.val m
  rw [cutDisc_sum] at hs
  have e1 : (1 - (t : ℝ)) * x.val m ≤ x.val m := by nlinarith
  refine ⟨fun j => ?_, ?_, fun j => ?_, ?_⟩
  · rcases cut_index_cases m j with rfl | rfl | rfl
    · rw [h0]; nlinarith
    · rw [h1]; have := x.property.1 (m + 1); nlinarith
    · rw [h2]; have := x.property.1 (m + 2); nlinarith
  · rw [Fin.sum_univ_three, cut_sum_rot _ m, h0, h1, h2]
    linear_combination -1 * hs
  · rcases cut_index_cases m j with rfl | rfl | rfl
    · rw [h0]; linarith
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
  · have hm' : ∀ j, cutPushVector t x.val m ≤ cutPushVector t x.val j := by
      intro j
      rcases cut_index_cases m j with rfl | rfl | rfl
      · exact le_rfl
      · rw [h0, h1]; nlinarith
      · rw [h0, h2]; nlinarith
    rw [cutKite_iff _ m hm', h0, h1, h2]
    constructor <;> nlinarith

theorem cutPush_one_zero (x : Fin 3 → ℝ) {m : Fin 3} (hm : ∀ j, x m ≤ x j) (hk : cutKite x) :
    cutPushVector 1 x m = 0 := by
  rw [(cutPush_spec 1 x m hm hk).1]
  ring

section Sheets

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

/-- A cap point on the perimeter lies in a kite. -/
theorem cutCap_kite_of_zero {i : Fin 2} (z : CutCap U D i) {k : Fin 3} (hk : z.val.val k = 0) :
    cutKite z.val.val := by
  have hm : ∀ j, z.val.val k ≤ z.val.val j := fun j => by rw [hk]; exact z.val.property.1 j
  rw [cutKite_iff _ k hm, hk]
  exact cutCap_perimeter D z hk

/-- A cap point pushed along its kite. -/
def cutPushCap {i : Fin 2} (t : unitInterval) (z : CutCap U D i) (h : cutKite z.val.val) :
    CutCap U D i :=
  cutCapMk D i ⟨cutPushVector t z.val.val, (cutPush_mem t z.val h).1,
    (cutPush_mem t z.val h).2.1⟩
    (cutPush_mem t z.val h).2.2.1

theorem cutPushCap_val {i : Fin 2} (t : unitInterval) (z : CutCap U D i) (h : cutKite z.val.val) :
    (cutPushCap D t z h).val.val = cutPushVector t z.val.val :=
  rfl

/-- The point of cap `k` with the reflected coordinates of a point of cap `j`. -/
def cutCapReflect {j : Fin 2} (k : Fin 2) (y : CutCap U D j) : CutCap U D k :=
  cutCapMk D k (cutDiscReflect y.val) fun i => cutCap_lt_one D y (-i)

/-- A perimeter point of one cap and its reflection in the other cap are the same point of `U`. -/
theorem cutCapReflect_eq {j k : Fin 2} (hkj : k ≠ j) (y : CutCap U D j) {m : Fin 3}
    (hm : y.val.val m = 0) :
    cutCapInclusion U D k (cutCapReflect D k y) = cutCapInclusion U D j y :=
  (cutCapInclusion_eq_iff D k j hkj _ _).mpr ⟨rfl, m, hm⟩

/-- The complement in `U` of the closed tripod of cap `j` joining its centre to its vertices:
the points whose coordinates in cap `j`, if any, have a unique smallest coordinate. -/
def cutSheet (j : Fin 2) : Set U :=
  {u | ∀ z : CutCap U D j, cutCapInclusion U D j z = u → cutKite z.val.val}

theorem isOpen_cutSheet (j : Fin 2) : IsOpen (cutSheet D j) := by
  have : (cutSheet D j)ᶜ = cutCapInclusion U D j '' {z | ¬ cutKite z.val.val} := by
    ext u
    simp only [cutSheet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_image,
      exists_prop]
    constructor
    · rintro ⟨z, hz, hk⟩; exact ⟨z, hk, hz⟩
    · rintro ⟨z, hk, hz⟩; exact ⟨z, hz, hk⟩
  rw [← isClosed_compl_iff, this]
  refine (cutCapInclusion_isClosedEmbedding D j).isClosedMap _ ?_
  have : {z : CutCap U D j | ¬ cutKite z.val.val} =
      {z | cutMid z.val.val ≤ cutMin z.val.val} := by
    ext z; simp [cutKite]
  rw [this]
  exact isClosed_le (continuous_cutMid.comp (continuous_subtype_val.comp continuous_subtype_val))
    (continuous_cutMin.comp (continuous_subtype_val.comp continuous_subtype_val))

/-- The other cap lies in the sheet. -/
theorem cutCap_mem_cutSheet {j k : Fin 2} (hkj : k ≠ j) (z : CutCap U D k) :
    cutCapInclusion U D k z ∈ cutSheet D j := by
  intro z' hz'
  obtain ⟨-, m, hm⟩ := (cutCapInclusion_eq_iff D k j hkj z z').mp hz'.symm
  exact cutCap_kite_of_zero D z' hm

theorem cutCap_mem_cutSheet_iff (j : Fin 2) (z : CutCap U D j) :
    cutCapInclusion U D j z ∈ cutSheet D j ↔ cutKite z.val.val := by
  constructor
  · intro h; exact h z rfl
  · intro h z' hz'
    rw [cutCapInclusion_injective D j hz']
    exact h

/-- The two sheets cover `U`. -/
theorem cutSheet_cover (j k : Fin 2) (hkj : k ≠ j) (u : U) :
    u ∈ cutSheet D j ∨ u ∈ cutSheet D k := by
  by_cases h : u ∈ cutSheet D j
  · exact Or.inl h
  · right
    intro z hz
    exfalso
    apply h
    rw [← hz]
    exact cutCap_mem_cutSheet D hkj z

end Sheets

theorem continuous_cutPushVector {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ}
    {x : Z → Fin 3 → ℝ} (ht : Continuous t) (hx : Continuous x) (hk : ∀ z, cutKite (x z)) :
    Continuous fun z => cutPushVector (t z) (x z) := by
  refine continuous_pi fun j => ?_
  have hm := continuous_cutMin.comp hx
  have hM := continuous_cutMid.comp hx
  have hj := (continuous_apply j).comp hx
  have hd : ∀ z, cutMid (x z) - cutMin (x z) ≠ 0 := fun z => (sub_pos.mpr (hk z)).ne'
  exact hj.add (((ht.div_const 2).mul hm).mul (continuous_const.sub (continuous_const.mul
    ((continuous_const.max (hM.sub hj)).div (hM.sub hm) hd))))

section SheetContraction

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U) {j k : Fin 2} (hkj : k ≠ j)

theorem cutCap_min_zero {i : Fin 2} (z : CutCap U D i) {m : Fin 3} (hm : z.val.val m = 0) :
    cutMin z.val.val = 0 :=
  le_antisymm ((cutMin_le _ m).trans_eq hm) (cutMin_nonneg _)

/-- The push of the kites of cap `j` onto the seam, the identity on cap `k`. -/
def cutSheetPushFun : unitInterval × U → U :=
  cutGlue D k j hkj (fun p => cutCapInclusion U D k p.2)
    (fun p => if h : cutKite p.2.val.val then cutCapInclusion U D j (cutPushCap D p.1 p.2 h)
      else cutCapInclusion U D j p.2)

include hkj in
theorem cutSheetPush_compat (t : unitInterval) (z : CutCap U D k) (z' : CutCap U D j)
    (h : cutCapInclusion U D k z = cutCapInclusion U D j z') :
    (fun p : unitInterval × CutCap U D k => cutCapInclusion U D k p.2) (t, z) =
      (fun p : unitInterval × CutCap U D j => if h : cutKite p.2.val.val then
        cutCapInclusion U D j (cutPushCap D p.1 p.2 h) else cutCapInclusion U D j p.2) (t, z') := by
  obtain ⟨-, m, hm⟩ := (cutCapInclusion_eq_iff D k j hkj z z').mp h
  have hk := cutCap_kite_of_zero D z' hm
  simp only [dif_pos hk]
  rw [h]
  congr 1
  apply Subtype.ext; apply Subtype.ext
  exact (cutPushVector_of_min_zero _ (cutCap_min_zero D z' hm)).symm

theorem cutSheetPushFun_left (t : unitInterval) (z : CutCap U D k) :
    cutSheetPushFun D hkj (t, cutCapInclusion U D k z) = cutCapInclusion U D k z :=
  cutGlue_left D t z

theorem cutSheetPushFun_right (t : unitInterval) (z : CutCap U D j) (h : cutKite z.val.val) :
    cutSheetPushFun D hkj (t, cutCapInclusion U D j z) =
      cutCapInclusion U D j (cutPushCap D t z h) := by
  rw [cutSheetPushFun, cutGlue_right D (cutSheetPush_compat D hkj)]
  simp only [dif_pos h]

theorem cutSheetPushFun_mem (t : unitInterval) (w : cutSheet D j) :
    cutSheetPushFun D hkj (t, w.val) ∈ cutSheet D j := by
  obtain ⟨w, hw⟩ := w
  rcases cutCapInclusion_cover D k j hkj w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rw [cutSheetPushFun_left]
    exact cutCap_mem_cutSheet D hkj z
  · have hk := (cutCap_mem_cutSheet_iff D j z).mp hw
    rw [cutSheetPushFun_right D hkj t z hk, cutCap_mem_cutSheet_iff]
    exact (cutPush_mem t z.val hk).2.2.2

theorem continuous_cutSheetPushFun :
    Continuous fun q : unitInterval × cutSheet D j => cutSheetPushFun D hkj (q.1, q.2.val) := by
  refine continuous_cutGlue_restrict D (cutSheet D j) (cutSheetPush_compat D hkj) ?_ ?_
  · exact (cutCapInclusion U D k).continuous.comp (continuous_snd.comp continuous_subtype_val)
  · have : (fun p : {p : unitInterval × CutCap U D j // cutCapInclusion U D j p.2 ∈ cutSheet D j} =>
        (fun p : unitInterval × CutCap U D j => if h : cutKite p.2.val.val then
          cutCapInclusion U D j (cutPushCap D p.1 p.2 h) else cutCapInclusion U D j p.2) p.val) =
        fun p => cutCapInclusion U D j (cutPushCap D p.val.1 p.val.2
          ((cutCap_mem_cutSheet_iff D j _).mp p.property)) := by
      funext p
      simp only [dif_pos ((cutCap_mem_cutSheet_iff D j _).mp p.property)]
    rw [this]
    refine (cutCapInclusion U D j).continuous.comp ?_
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_cutPushVector
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
      fun p => (cutCap_mem_cutSheet_iff D j _).mp p.property

/-- The retraction of the sheet onto cap `k`, the end of the push. -/
def cutSheetRetract : C(cutSheet D j, cutSheet D j) :=
  ⟨fun w => ⟨cutSheetPushFun D hkj (1, w.val), cutSheetPushFun_mem D hkj 1 w⟩,
    ((continuous_cutSheetPushFun D hkj).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The push of the sheet onto cap `k`. -/
def cutSheetPush : (ContinuousMap.id (cutSheet D j)).Homotopy (cutSheetRetract D hkj) where
  toFun q := ⟨cutSheetPushFun D hkj (q.1, q.2.val), cutSheetPushFun_mem D hkj q.1 q.2⟩
  continuous_toFun := (continuous_cutSheetPushFun D hkj).subtype_mk _
  map_zero_left w := by
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    change cutSheetPushFun D hkj (0, w) = w
    rcases cutCapInclusion_cover D k j hkj w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · exact cutSheetPushFun_left D hkj 0 z
    · rw [cutSheetPushFun_right D hkj 0 z ((cutCap_mem_cutSheet_iff D j z).mp hw)]
      congr 1
      apply Subtype.ext; apply Subtype.ext
      exact cutPushVector_zero _
  map_one_left w := rfl

/-- The contraction of cap `k`, preceded on the kites of cap `j` by their pushed and reflected
end points. -/
def cutSheetContractFun : unitInterval × U → U :=
  cutGlue D k j hkj (fun p => cutCapInclusion U D k (cutCapContraction U D k p))
    (fun p => if h : cutKite p.2.val.val then cutCapInclusion U D k
        (cutCapContraction U D k (p.1, cutCapReflect D k (cutPushCap D 1 p.2 h)))
      else cutCapInclusion U D j p.2)

include hkj in
theorem cutSheetContract_compat (t : unitInterval) (z : CutCap U D k) (z' : CutCap U D j)
    (h : cutCapInclusion U D k z = cutCapInclusion U D j z') :
    (fun p : unitInterval × CutCap U D k => cutCapInclusion U D k (cutCapContraction U D k p))
        (t, z) =
      (fun p : unitInterval × CutCap U D j => if h : cutKite p.2.val.val then cutCapInclusion U D k
          (cutCapContraction U D k (p.1, cutCapReflect D k (cutPushCap D 1 p.2 h)))
        else cutCapInclusion U D j p.2) (t, z') := by
  obtain ⟨hzz, m, hm⟩ := (cutCapInclusion_eq_iff D k j hkj z z').mp h
  have hk := cutCap_kite_of_zero D z' hm
  simp only [dif_pos hk]
  congr 3
  apply Subtype.ext; apply Subtype.ext
  change z.val.val = fun i => cutPushVector 1 z'.val.val (-i)
  rw [cutPushVector_of_min_zero _ (cutCap_min_zero D z' hm)]
  exact hzz

theorem cutSheetContractFun_left (t : unitInterval) (z : CutCap U D k) :
    cutSheetContractFun D hkj (t, cutCapInclusion U D k z) =
      cutCapInclusion U D k (cutCapContraction U D k (t, z)) :=
  cutGlue_left D t z

theorem cutSheetContractFun_right (t : unitInterval) (z : CutCap U D j) (h : cutKite z.val.val) :
    cutSheetContractFun D hkj (t, cutCapInclusion U D j z) = cutCapInclusion U D k
      (cutCapContraction U D k (t, cutCapReflect D k (cutPushCap D 1 z h))) := by
  rw [cutSheetContractFun, cutGlue_right D (cutSheetContract_compat D hkj)]
  simp only [dif_pos h]

theorem cutSheetContractFun_mem (t : unitInterval) (w : cutSheet D j) :
    cutSheetContractFun D hkj (t, w.val) ∈ cutSheet D j := by
  obtain ⟨w, hw⟩ := w
  rcases cutCapInclusion_cover D k j hkj w with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rw [cutSheetContractFun_left]
    exact cutCap_mem_cutSheet D hkj _
  · rw [cutSheetContractFun_right D hkj t z ((cutCap_mem_cutSheet_iff D j z).mp hw)]
    exact cutCap_mem_cutSheet D hkj _

theorem continuous_cutSheetContractFun :
    Continuous fun q : unitInterval × cutSheet D j =>
      cutSheetContractFun D hkj (q.1, q.2.val) := by
  refine continuous_cutGlue_restrict D (cutSheet D j) (cutSheetContract_compat D hkj) ?_ ?_
  · exact (cutCapInclusion U D k).continuous.comp
      ((cutCapContraction U D k).continuous.comp continuous_subtype_val)
  · have : (fun p : {p : unitInterval × CutCap U D j // cutCapInclusion U D j p.2 ∈ cutSheet D j} =>
        (fun p : unitInterval × CutCap U D j => if h : cutKite p.2.val.val then
          cutCapInclusion U D k (cutCapContraction U D k (p.1, cutCapReflect D k
            (cutPushCap D 1 p.2 h))) else cutCapInclusion U D j p.2) p.val) =
        fun p => cutCapInclusion U D k (cutCapContraction U D k (p.val.1, cutCapReflect D k
          (cutPushCap D 1 p.val.2 ((cutCap_mem_cutSheet_iff D j _).mp p.property)))) := by
      funext p
      simp only [dif_pos ((cutCap_mem_cutSheet_iff D j _).mp p.property)]
    rw [this]
    refine (cutCapInclusion U D k).continuous.comp ((cutCapContraction U D k).continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk ?_))
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_pi fun i => (continuous_apply (-i)).comp ?_
    exact continuous_cutPushVector continuous_const
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
      fun p => (cutCap_mem_cutSheet_iff D j _).mp p.property

/-- The contraction of the sheet, after the push, to the centre of cap `k`. -/
def cutSheetContract : (cutSheetRetract D hkj).Homotopy
    (ContinuousMap.const _ ⟨D.faceCentre U k, cutCap_mem_cutSheet D hkj (cutCapCentre U D k)⟩) where
  toFun q := ⟨cutSheetContractFun D hkj (q.1, q.2.val), cutSheetContractFun_mem D hkj q.1 q.2⟩
  continuous_toFun := (continuous_cutSheetContractFun D hkj).subtype_mk _
  map_zero_left w := by
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    change cutSheetContractFun D hkj (0, w) = cutSheetPushFun D hkj (1, w)
    rcases cutCapInclusion_cover D k j hkj w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [cutSheetContractFun_left, cutSheetPushFun_left, (cutCapContraction U D k).apply_zero]
      rfl
    · have hk := (cutCap_mem_cutSheet_iff D j z).mp hw
      rw [cutSheetContractFun_right D hkj 0 z hk, cutSheetPushFun_right D hkj 1 z hk,
        (cutCapContraction U D k).apply_zero]
      obtain ⟨m, hm⟩ := exists_min_index z.val.val
      exact cutCapReflect_eq D hkj _ (cutPush_one_zero z.val.val hm hk)
  map_one_left w := by
    obtain ⟨w, hw⟩ := w
    apply Subtype.ext
    change cutSheetContractFun D hkj (1, w) = D.faceCentre U k
    rcases cutCapInclusion_cover D k j hkj w with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [cutSheetContractFun_left, (cutCapContraction U D k).apply_one]
      rfl
    · rw [cutSheetContractFun_right D hkj 1 z ((cutCap_mem_cutSheet_iff D j z).mp hw),
        (cutCapContraction U D k).apply_one]
      rfl

include hkj in
/-- The sheet is contractible. -/
theorem cutSheet_contractible : ContractibleSpace (cutSheet D j) := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨_, ⟨(cutSheetPush D hkj).trans (cutSheetContract D hkj)⟩⟩

include hkj in
theorem cutSheet_isSimplyConnected : IsSimplyConnected (cutSheet D j) := by
  have := cutSheet_contractible D hkj
  show SimplyConnectedSpace (cutSheet D j)
  infer_instance

end SheetContraction

/-! ## Generation of the fundamental group -/

section Generation

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

/-- A segment from a kite point to the midpoint of the edge opposite its smallest coordinate
stays in the kite. -/
theorem cutKite_line {x w : CutDisc} {m : Fin 3} (hm : ∀ j, x.val m ≤ x.val j)
    (hk : cutKite x.val) (hw : ∀ j, w.val j = if j = m then 0 else 1 / 2) (s : unitInterval) :
    cutKite (cutDiscLine s x w).val := by
  obtain ⟨k1, k2⟩ := (cutKite_iff x.val m hm).mp hk
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have n1 := (cut_index_ne m).1
  have n2 := (cut_index_ne m).2.1
  have hv : ∀ j, (cutDiscLine s x w).val j = (1 - (s : ℝ)) * x.val j +
      (s : ℝ) * (if j = m then 0 else 1 / 2) := fun j => by rw [cutDiscLine_value, hw]
  have hm' : ∀ j, (cutDiscLine s x w).val m ≤ (cutDiscLine s x w).val j := by
    intro j
    rw [hv, hv, if_pos rfl]
    have := hm j
    split_ifs <;> nlinarith
  rw [cutKite_iff _ m hm', hv, hv, hv, if_pos rfl, if_neg n1, if_neg n2]
  by_cases hs : (s : ℝ) = 0
  · rw [hs]; constructor <;> linarith
  · have hs' : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr k1).le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_pos.mpr k2).le]

theorem cut_mid_lt_one {w : CutCircle} {m : Fin 3}
    (hw : ∀ j, w.val.val j = if j = m then 0 else 1 / 2) (k : Fin 3) : w.val.val k < 1 := by
  rw [hw]; split_ifs <;> norm_num

/-- A kite point of a cap is joined, inside both sheets, to the midpoint of the edge opposite its
smallest coordinate. -/
theorem cutCap_joined {i i' : Fin 2} (hii : i ≠ i') (z : CutCap U D i) (hk : cutKite z.val.val)
    {m : Fin 3} (hm : ∀ j, z.val.val m ≤ z.val.val j) (w : CutCircle)
    (hw : ∀ j, w.val.val j = if j = m then 0 else 1 / 2) :
    ∃ γ : Path (cutCapInclusion U D i z)
        (cutCapInclusion U D i (cutCapMk D i w.val (cut_mid_lt_one hw))),
      ∀ s, γ s ∈ cutSheet D i ∧ γ s ∈ cutSheet D i' := by
  refine ⟨{
    toFun := fun s => cutCapInclusion U D i (cutCapMk D i (cutDiscLine s z.val w.val)
      fun k => cutDiscLine_lt_one (cutCap_lt_one D z k) (cut_mid_lt_one hw k) s)
    continuous_toFun := (cutCapInclusion U D i).continuous.comp
      ((continuous_cutDiscLine continuous_id continuous_const continuous_const).subtype_mk _)
    source' := by
      congr 1
      exact Subtype.ext (cutDiscLine_zero _ _)
    target' := by
      congr 1
      exact Subtype.ext (cutDiscLine_one _ _) }, fun s => ⟨?_, ?_⟩⟩
  · change cutCapInclusion U D i _ ∈ _
    rw [cutCap_mem_cutSheet_iff]
    exact cutKite_line hm hk hw s
  · exact cutCap_mem_cutSheet D hii _

/-- Every point of the overlap of the two sheets is joined inside the overlap to the midpoint of
an arc. -/
theorem cutSheet_overlap_joined (y : U) (h₁ : y ∈ cutSheet D 1) (h₀ : y ∈ cutSheet D 0) :
    ∃ e : Fin 3, JoinedIn (cutSheet D 1 ∩ cutSheet D 0) y (D.arcMid U e) := by
  rcases cutCapInclusion_cover D 0 1 (by decide) y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have hk := (cutCap_mem_cutSheet_iff D 0 z).mp h₀
    obtain ⟨m, hm⟩ := exists_min_index z.val.val
    have hw := cutReflection_arc_half_of_opposite m
    obtain ⟨γ, hγ⟩ := cutCap_joined D (i := 0) (i' := 1) (by decide) z hk hm _ hw
    refine ⟨-(m + 2), ?_⟩
    have hend : cutCapInclusion U D 0 (cutCapMk D 0 _ (cut_mid_lt_one hw)) =
        D.arcMid U (-(m + 2)) := by
      apply Subtype.ext
      have := D.face_boundary 0 (cutReflection (cutArc (-(m + 2)) ⟨1 / 2, by norm_num⟩))
      rw [cutBoundaryInclusion_value, if_pos rfl, cutReflection_cutReflection] at this
      exact this
    exact ⟨γ.cast rfl hend.symm, fun s => ⟨(hγ s).2, (hγ s).1⟩⟩
  · have hk := (cutCap_mem_cutSheet_iff D 1 z).mp h₁
    obtain ⟨m, hm⟩ := exists_min_index z.val.val
    have hw := cutArc_half_of_opposite m
    obtain ⟨γ, hγ⟩ := cutCap_joined D (i := 1) (i' := 0) (by decide) z hk hm _ hw
    refine ⟨m + 1, ?_⟩
    have hend : cutCapInclusion U D 1 (cutCapMk D 1 _ (cut_mid_lt_one hw)) =
        D.arcMid U (m + 1) := by
      apply Subtype.ext
      have := D.face_boundary 1 (cutArc (m + 1) ⟨1 / 2, by norm_num⟩)
      rw [cutBoundaryInclusion_value, if_neg (by decide)] at this
      exact this
    exact ⟨γ.cast rfl hend.symm, fun s => hγ s⟩

theorem arcMid_mem_cutSheet {j k : Fin 2} (hkj : k ≠ j) (e : Fin 3) :
    D.arcMid U e ∈ cutSheet D j := by
  have : D.arcMid U e = cutCapInclusion U D k (cutArcInCap U D k e cutIntervalHalf) :=
    Subtype.ext (cutArcInCap_value U D k e cutIntervalHalf).symm
  rw [this]
  exact cutCap_mem_cutSheet D hkj _

theorem halfCrossing₀_mem (e : Fin 3) (t : unitInterval) :
    D.halfCrossing₀ U e t ∈ cutSheet D 1 :=
  cutCap_mem_cutSheet D (k := 0) (by decide)
    ⟨cutRadial (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)) t, (D.face_mem_iff 0 _).mpr
      (cutRadial_lt_one (cutReflection_lt_one (cutArc_half_lt_one e)) t)⟩

theorem halfCrossing₁_mem (e : Fin 3) (t : unitInterval) :
    D.halfCrossing₁ U e t ∈ cutSheet D 0 :=
  cutCap_mem_cutSheet D (k := 1) (by decide)
    ⟨cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) (unitInterval.symm t), (D.face_mem_iff 1 _).mpr
      (cutRadial_lt_one (cutArc_half_lt_one e) _)⟩

/-- The two sheets: two simply connected open sets covering `U`, with the midpoint of arc `0` in
both. -/
abbrev cutTwoCover : FundamentalGroup.VanKampen.Cocone.TwoSimplyConnectedCover U where
  U := ⟨cutSheet D 1, isOpen_cutSheet D 1⟩
  V := ⟨cutSheet D 0, isOpen_cutSheet D 0⟩
  cover := by
    ext u
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact cutSheet_cover D 1 0 (by decide) u
  simplyU := cutSheet_isSimplyConnected D (j := 1) (k := 0) (by decide)
  simplyV := cutSheet_isSimplyConnected D (j := 0) (k := 1) (by decide)
  base := D.arcMid U 0
  baseU := arcMid_mem_cutSheet D (j := 1) (k := 0) (by decide) 0
  baseV := arcMid_mem_cutSheet D (j := 0) (k := 1) (by decide) 0

theorem quot_symm_symm {Z : Type*} [TopologicalSpace Z] {a b : Z}
    (γ : Path.Homotopic.Quotient a b) : γ.symm.symm = γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

theorem quot_symm_trans {Z : Type*} [TopologicalSpace Z] {a b c : Z}
    (γ : Path.Homotopic.Quotient a b) (δ : Path.Homotopic.Quotient b c) :
    (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, Path.trans_symm]

theorem quot_trans_symm_cancel {Z : Type*} [TopologicalSpace Z] {a b c : Z}
    (γ : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c) :
    γ.trans (γ.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end Generation

/-- The based loop of arc `e`: the path to the centre of the first face, the crossing of `e`,
the reversed crossing of arc `0`, and back. -/
def cutBasedLoop {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (x : U)
    (path₀ : Path x (D.faceCentre U 0)) (e : Fin 3) : FundamentalGroup U x :=
  Path.Homotopic.Quotient.mk
    (((path₀.trans (cutCrossing U D e)).trans (cutCrossing U D 0).symm).trans path₀.symm)

/-- The switch class of the midpoint of arc `e`, moved to the base point `x`, is the based loop
of `e`. -/
theorem cutBasedLoop_eq_conj {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U) (x : U)
    (path₀ : Path x (D.faceCentre U 0)) (e : Fin 3) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (path₀.trans (D.halfCrossing₀ U 0)).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((D.halfCrossing₀ U 0).symm.trans (D.halfCrossing₀ U e)).trans
          ((D.halfCrossing₁ U 0).trans (D.halfCrossing₁ U e).symm).symm))) =
      cutBasedLoop U D x path₀ e := by
  change (Path.Homotopic.Quotient.mk _).symm.trans
    ((Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _)) =
      Path.Homotopic.Quotient.mk _
  simp only [cutCrossing, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, quot_symm_symm, quot_symm_trans,
    Path.Homotopic.Quotient.trans_assoc, quot_trans_symm_cancel]

/-- The based loops of the arcs generate the fundamental group of `U`. -/
theorem cutBasedLoop_generates {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (x : U)
    (path₀ : Path x (D.faceCentre U 0)) :
    Subgroup.closure (Set.range (cutBasedLoop U D x path₀)) = ⊤ := by
  set φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (path₀.trans (D.halfCrossing₀ U 0)).symm
  set S := Subgroup.closure (Set.range (cutBasedLoop U D x path₀))
  have hH : S.comap φ.toMonoidHom = ⊤ := by
    apply (cutTwoCover D).subgroup_eq_top_of_switchClass_mem
    intro y hyU hyV
    obtain ⟨e, hj⟩ := cutSheet_overlap_joined D y hyU hyV
    rw [(cutTwoCover D).switchClass_eq_of_joinedIn hyU hyV
      (arcMid_mem_cutSheet D (j := 1) (k := 0) (by decide) e)
      (arcMid_mem_cutSheet D (j := 0) (k := 1) (by decide) e) hj,
      (cutTwoCover D).switchClass_eq_of_paths _ _
        ((D.halfCrossing₀ U 0).symm.trans (D.halfCrossing₀ U e))
        ((D.halfCrossing₁ U 0).trans (D.halfCrossing₁ U e).symm)
        (Path.trans_mem _ _ (fun t => halfCrossing₀_mem D 0 _) (halfCrossing₀_mem D e))
        (Path.trans_mem _ _ (halfCrossing₁_mem D 0) (fun t => halfCrossing₁_mem D e _))]
    change φ _ ∈ S
    rw [cutBasedLoop_eq_conj]
    exact Subgroup.subset_closure ⟨e, rfl⟩
  rw [eq_top_iff]
  intro g _
  have : φ.symm g ∈ S.comap φ.toMonoidHom := hH ▸ Subgroup.mem_top _
  simpa using this

end TopCat.Sheaf.OrientedSurface
