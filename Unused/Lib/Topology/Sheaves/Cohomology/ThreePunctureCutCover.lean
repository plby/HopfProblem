/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.Cohomology.ThreePunctureCutCover

/-!
# The tripod retraction and the theta graph of a three-puncture cut

The tripod retraction of a cap, the theta graph of the complement `U` of the three punctures and
the deformation retraction of `U` onto it, with the coordinate lemmas they alone use, moved here
verbatim from `Lib.Topology.Sheaves.Cohomology.ThreePunctureCutCover`: the generation of the
fundamental group of `U` is proved there by the two contractible sheets, and nothing uses the
retraction.

On the closed sector of the triangle where `λₖ` is maximal put `b = λₖ₊₁ + λₖ₊₂` and
`c = max (λₖ₊₁, λₖ₊₂)`; the tripod retraction is `rₖ = c/(b+c)`, `rⱼ = λⱼ/(b+c)` for `j ≠ k`.
Its maximal coordinate is attained twice, so its image is the tripod joining the centre to the
three edge midpoints, and on a tie between maximal coordinates `b + c = 1` and `r` is the
identity.  The segment homotopy from the identity to `r` avoids the vertices, fixes the tripod
and contracts every boundary edge linearly to its midpoint, so the two cap homotopies glue to a
deformation retraction of `U` onto the theta graph formed by the two face centres and the three
crossings.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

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

variable {T Y : Type*} {i j : Fin 2} {hij : i ≠ j} {F : T × CutCap U D i → Y}
  {G : T × CutCap U D j → Y}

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

#print axioms cut_sorted_max
#print axioms cutMax_comp_neg
#print axioms cutMid_comp_neg
#print axioms continuous_of_closedEmbedding_cover'
#print axioms continuous_cutGlue
#print axioms cutTripodVector
#print axioms continuous_cutTripodVector
#print axioms cutTripod_spec
#print axioms cutTripod_mem
#print axioms cutTripod_den_ne
#print axioms cutTripodPoint
#print axioms cutTripodVector_comp_neg
#print axioms le_cutMid_of_mem
#print axioms cutTripodVector_zero
#print axioms le_cutMax
#print axioms cutTripodVector_of_tripod
#print axioms cutTripod_tripod
#print axioms cutCapTripodRetraction
#print axioms cutCapTripodRetraction_val
#print axioms cutCapTripodRetraction_coordinate
#print axioms cutCapTripodHomotopy
#print axioms cutCapTripodHomotopy_coordinate
#print axioms cutTheta
#print axioms cutArc_half_opposite
#print axioms cutReflection_arc_half_opposite
#print axioms cutRadial_mid_value
#print axioms cutRadial_mid_tripod
#print axioms cutCrossing_cap
#print axioms cutTripod_eq_radial
#print axioms cutCap_tripod_mem_theta
#print axioms cutCap_compat
#print axioms cutTripod_compat
#print axioms cutThetaGlue
#print axioms cutThetaGlue_cap
#print axioms continuous_cutThetaGlue
#print axioms cutThetaGlue_mem
#print axioms cutThetaRetraction
#print axioms cutThetaRetraction_cap
#print axioms cutThetaRetraction_fixed
#print axioms cutTripodHomotopy_compat
#print axioms cutThetaHomotopy
#print axioms cutThetaHomotopy_cap
#print axioms cutThetaHomotopy_fixed

end TopCat.Sheaf.OrientedSurface
