/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Analysis.Normed.LocallyContractible
import W4W1.CenterRegularOpenBallZero
import W4W1.CenterZeroCompactProductH1

/-!
# Open zero-centre product charts

This CHARGED module identifies the zero-centre preimage of the chosen open base ball with the
product of that ball and the flat four-torus, and embeds it openly in the compact product chart.

It contains only point-set topology and makes no cohomology or higher-direct-image claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Metric

namespace W4W1.CenterZeroOpenProductChart

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero
open CenterRegularOpenBallZero

abbrev ZeroOpenBallPreimage (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) : Type :=
  CenterFamily.projection 0 ⁻¹' (openBallBase b U hb : Set Base)

def zeroOpenBallToPatch (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb → zeroPatchPreimage b :=
  fun x ↦ ⟨x.1, openBallBase_le_patch b U hb x.2⟩

theorem zeroOpenBallToPatch_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (zeroOpenBallToPatch b U hb) :=
  continuous_subtype_val.subtype_mk _

def openBallBaseToPatch (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    openBallBase b U hb → ambientPatchAt b :=
  fun x ↦ ⟨x.1, openBallBase_le_patch b U hb x.2⟩

theorem openBallBaseToPatch_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (openBallBaseToPatch b U hb) :=
  continuous_subtype_val.subtype_mk _

def zeroOpenBallBaseProductHomeomorph (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb ≃ₜ (openBallBase b U hb × RealTorus₄) where
  toFun x :=
    (⟨CenterFamily.projection 0 x.1, x.2⟩,
      (zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)).2)
  invFun p :=
    let y := (zeroPatchHomeomorph b).symm
      (openBallBaseToPatch b U hb p.1, p.2)
    ⟨y.1, by
      change CenterFamily.projection 0 y.1 ∈ openBallBase b U hb
      have he : zeroPatchHomeomorph b y =
          (openBallBaseToPatch b U hb p.1, p.2) :=
        (zeroPatchHomeomorph b).apply_symm_apply _
      have hp : CenterFamily.projection 0 y.1 = p.1.1 :=
        (zeroPatchHomeomorph_projection b y).symm.trans
          (congrArg (fun q : ambientPatchAt b × RealTorus₄ ↦ q.1.1) he)
      rw [hp]
      exact p.1.2⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change ((zeroPatchHomeomorph b).symm
      (openBallBaseToPatch b U hb
        ⟨CenterFamily.projection 0 x.1, x.2⟩,
        (zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)).2)).1 = x.1
    have hfirst : openBallBaseToPatch b U hb
        ⟨CenterFamily.projection 0 x.1, x.2⟩ =
        (zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)).1 := by
      apply Subtype.ext
      exact (zeroPatchHomeomorph_projection b
        (zeroOpenBallToPatch b U hb x)).symm
    rw [hfirst]
    exact congrArg Subtype.val ((zeroPatchHomeomorph b).symm_apply_apply
      (zeroOpenBallToPatch b U hb x))
  right_inv := by
    intro p
    apply Prod.ext
    · apply Subtype.ext
      change CenterFamily.projection 0
        (((zeroPatchHomeomorph b).symm
          (openBallBaseToPatch b U hb p.1, p.2)).1) = p.1.1
      rw [← zeroPatchHomeomorph_projection]
      simp
      rfl
    · change (zeroPatchHomeomorph b
        ((zeroPatchHomeomorph b).symm
          (openBallBaseToPatch b U hb p.1, p.2))).2 = p.2
      simp
  continuous_toFun := by
    have hbase : Continuous (fun x : ZeroOpenBallPreimage b U hb ↦
        (⟨CenterFamily.projection 0 x.1, x.2⟩ : openBallBase b U hb)) :=
      (CenterFamily.projection_continuous 0).comp continuous_subtype_val |>.subtype_mk _
    have hchart : Continuous (fun x : ZeroOpenBallPreimage b U hb ↦
        zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)) :=
      (zeroPatchHomeomorph b).continuous.comp
        (zeroOpenBallToPatch_continuous b U hb)
    exact hbase.prodMk (continuous_snd.comp hchart)
  continuous_invFun := by
    have hp : Continuous (fun p : openBallBase b U hb × RealTorus₄ ↦
        (openBallBaseToPatch b U hb p.1, p.2)) :=
      ((openBallBaseToPatch_continuous b U hb).comp continuous_fst).prodMk continuous_snd
    have hy : Continuous (fun p : openBallBase b U hb × RealTorus₄ ↦
        ((zeroPatchHomeomorph b).symm
          (openBallBaseToPatch b U hb p.1, p.2)).1) :=
      continuous_subtype_val.comp ((zeroPatchHomeomorph b).symm.continuous.comp hp)
    exact hy.subtype_mk _

def zeroOpenBallProductHomeomorph (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb ≃ₜ (OpenBall b U hb × RealTorus₄) :=
  (zeroOpenBallBaseProductHomeomorph b U hb).trans
    ((openBallBaseHomeomorph b U hb).symm.prodCongr (Homeomorph.refl RealTorus₄))

noncomputable instance zeroOpenBallStronglyLocallyContractible
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    StronglyLocallyContractibleSpace (ZeroOpenBallPreimage b U hb) := by
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace (OpenBall b U hb) :=
    Metric.isOpen_ball.stronglyLocallyContractibleSpace
  exact (zeroOpenBallProductHomeomorph b U hb).isOpenEmbedding
    |>.stronglyLocallyContractibleSpace

def openProductToCompactProduct (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    OpenBall b U hb × RealTorus₄ → CompactBall b U hb × RealTorus₄ :=
  fun p ↦ (openBallToCompactBall b U hb p.1, p.2)

theorem openProductToCompactProduct_isOpenEmbedding
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsOpenEmbedding (openProductToCompactProduct b U hb) :=
  (openBallToCompactBall_isOpenEmbedding b U hb).prodMap IsOpenEmbedding.id

def zeroOpenBallToCompactProduct (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb → CompactBall b U hb × RealTorus₄ :=
  fun x ↦ openProductToCompactProduct b U hb
    (zeroOpenBallProductHomeomorph b U hb x)

theorem zeroOpenBallToCompactProduct_isOpenEmbedding
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsOpenEmbedding (zeroOpenBallToCompactProduct b U hb) :=
  (openProductToCompactProduct_isOpenEmbedding b U hb).comp
    (zeroOpenBallProductHomeomorph b U hb).isOpenEmbedding

def zeroOpenBallToCompactProductMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    TopCat.of (ZeroOpenBallPreimage b U hb) ⟶
      TopCat.of (CompactBall b U hb × RealTorus₄) :=
  TopCat.ofHom ⟨zeroOpenBallToCompactProduct b U hb,
    (zeroOpenBallToCompactProduct_isOpenEmbedding b U hb).continuous⟩

end W4W1.CenterZeroOpenProductChart
