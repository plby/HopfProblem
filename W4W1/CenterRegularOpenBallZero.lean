/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.CenterRegularCompactBallZero

/-!
# Open zero-centre base balls

This CHARGED module extracts an open ball from the compact zero-centre construction and identifies
it homeomorphically with an open neighborhood of the chosen regular base point. It supplies the
open-neighborhood geometry used by later pointwise degree-one comparison adapters.

It does not itself construct a cohomology map, a sheaf-level local-system comparison, or any
global transfer or six-sphere conclusion.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Metric

namespace W4W1.CenterRegularOpenBallZero


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero

abbrev OpenBall (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) : Type :=
  Metric.ball (regularCenter b : ℂ) (compactBallRadius b U hb)

def openBallToPlane (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : OpenBall b U hb) : Plane :=
  ⟨x.1, by
    obtain ⟨z, -, hzx⟩ := compactBall_subset_target b U hb
      (Metric.ball_subset_closedBall x.2)
    rw [← hzx]
    exact z.2⟩

@[simp]
theorem openBallToPlane_val (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : OpenBall b U hb) : (openBallToPlane b U hb x : ℂ) = x.1 := rfl

theorem openBallToPlane_isOpenEmbedding (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsOpenEmbedding (openBallToPlane b U hb) := by
  let j : Plane → ℂ := Subtype.val
  have hj : IsOpenEmbedding j :=
    SpecialPeriods.Triangle.twicePuncturedPlaneDomain.isOpen.isOpenEmbedding_subtypeVal
  apply IsOpenEmbedding.of_comp (openBallToPlane b U hb) hj
  change IsOpenEmbedding (Subtype.val : OpenBall b U hb → ℂ)
  exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal

def openBallToRegular (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb → Regular :=
  fun x ↦ regularPlaneHomeomorph.symm (openBallToPlane b U hb x)

def openBallToBase (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb → Base :=
  fun x ↦ (openBallToRegular b U hb x).1

theorem openBallToBase_isOpenEmbedding (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsOpenEmbedding (openBallToBase b U hb) := by
  exact SpecialPeriods.Threefold.regularPatch.isOpen.isOpenEmbedding_subtypeVal.comp
    (regularPlaneHomeomorph.symm.isOpenEmbedding.comp
      (openBallToPlane_isOpenEmbedding b U hb))

def openBallBase (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) : Opens Base :=
  ⟨Set.range (openBallToBase b U hb),
    (openBallToBase_isOpenEmbedding b U hb).isOpen_range⟩

def openBallCenter (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb :=
  ⟨(regularCenter b : ℂ), Metric.mem_ball_self (compactBallRadius_pos b U hb)⟩

theorem openBallToBase_center (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    openBallToBase b U hb (openBallCenter b U hb) = b.1 := by
  change (regularPlaneHomeomorph.symm
    (openBallToPlane b U hb (openBallCenter b U hb))).1 = b.1
  have hp : openBallToPlane b U hb (openBallCenter b U hb) = regularCenter b :=
    Subtype.ext rfl
  rw [hp]
  exact congrArg Subtype.val (regularPlaneHomeomorph.symm_apply_apply b)

theorem center_mem_openBallBase (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    b.1 ∈ openBallBase b U hb :=
  ⟨openBallCenter b U hb, openBallToBase_center b U hb⟩

def openBallToCompactBall (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb → CompactBall b U hb :=
  fun x ↦ ⟨x.1, Metric.ball_subset_closedBall x.2⟩

@[simp]
theorem openBallToCompactBall_val (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : OpenBall b U hb) : (openBallToCompactBall b U hb x).1 = x.1 := rfl

theorem openBallToCompactBall_isOpenEmbedding (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsOpenEmbedding (openBallToCompactBall b U hb) := by
  have hemb : IsEmbedding (openBallToCompactBall b U hb) := by
    apply (IsEmbedding.of_comp_iff
      (Topology.IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val : CompactBall b U hb → ℂ))).mp
    have heq :
        (Subtype.val : CompactBall b U hb → ℂ) ∘
            openBallToCompactBall b U hb =
          (Subtype.val : OpenBall b U hb → ℂ) := rfl
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (openBallToCompactBall b U hb) =
      (Subtype.val : CompactBall b U hb → ℂ) ⁻¹'
        Metric.ball (regularCenter b : ℂ) (compactBallRadius b U hb) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  rw [hrange]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

theorem openBallToBase_eq_compactBallToBase (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : OpenBall b U hb) :
    openBallToBase b U hb x =
      compactBallToBase b U hb (openBallToCompactBall b U hb x) := by
  rfl

theorem openBallBase_le_target (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    openBallBase b U hb ≤ U ⊓ ambientPatchAt b := by
  rintro x ⟨z, rfl⟩
  rw [openBallToBase_eq_compactBallToBase]
  exact compactBallToBase_mem b U hb (openBallToCompactBall b U hb z)

theorem openBallBase_le_U (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    openBallBase b U hb ≤ U :=
  fun _ hx ↦ (openBallBase_le_target b U hb hx).1

theorem openBallBase_le_patch (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    openBallBase b U hb ≤ ambientPatchAt b :=
  fun _ hx ↦ (openBallBase_le_target b U hb hx).2

def openBallBaseHomeomorph (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb ≃ₜ openBallBase b U hb :=
  (openBallToBase_isOpenEmbedding b U hb).isEmbedding.toHomeomorph

@[simp]
theorem openBallBaseHomeomorph_apply_val (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : OpenBall b U hb) :
    (openBallBaseHomeomorph b U hb x).1 = openBallToBase b U hb x := rfl

end W4W1.CenterRegularOpenBallZero
