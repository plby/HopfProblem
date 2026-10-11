/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Topology.Sheaves.FiniteClosedOpenRestriction
import W4W1.CenterZeroOpenProductChart

/-!
# Compact/open sandwich maps for the zero-centre family

This CHARGED module constructs the literal compact, open, and fibre maps inside the inverse image
of an arbitrary base neighborhood.  It proves their point-set composition identities and
specializes the generic finite-closed/open cohomology square.

It makes no higher-direct-image, base-change, local-system, or page claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory Metric

namespace W4W1.CenterZeroCompactSandwichMaps

set_option warningAsError true
set_option autoImplicit false


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero
open CenterRegularOpenBallZero
open CenterZeroOpenProductChart
open CenterZeroCompactProductH1

abbrev ZeroPreimageOpen (U : Opens Base) : Opens (CenterFamily.CenterSpace 0) :=
  (Opens.map (CenterPageEntrance.centerProjection 0)).obj U

abbrev ZeroPreimage (U : Opens Base) : Type := ZeroPreimageOpen U

def compactProductToZeroPreimage (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    CompactBall b U hb × RealTorus₄ → ZeroPreimage U :=
  fun p ↦ ⟨compactProductToZero b U hb p, by
    change CenterFamily.projection 0 (compactProductToZero b U hb p) ∈ U
    rw [compactProductToZero_projection]
    exact (compactBallToBase_mem b U hb p.1).1⟩

theorem compactProductToZeroPreimage_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (compactProductToZeroPreimage b U hb) :=
  (compactProductToZero_continuous b U hb).subtype_mk _

theorem compactProductToZeroPreimage_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (compactProductToZeroPreimage b U hb) := by
  intro x y hxy
  apply compactProductToZero_injective b U hb
  exact congrArg (fun z : ZeroPreimage U ↦ z.1) hxy

def compactProductPreimageMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (CompactBall b U hb × RealTorus₄) ⟶ TopCat.of (ZeroPreimage U) :=
  TopCat.ofHom ⟨compactProductToZeroPreimage b U hb,
    compactProductToZeroPreimage_continuous b U hb⟩

theorem compactProductPreimageMap_isClosedMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsClosedMap (compactProductPreimageMap b U hb) :=
  (compactProductPreimageMap b U hb).hom.continuous.isClosedMap

theorem compactProductPreimageMap_finite_fibres (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : ZeroPreimage U) :
    ((compactProductPreimageMap b U hb) ⁻¹' ({x} : Set (ZeroPreimage U))).Finite :=
  Set.Finite.preimage (compactProductToZeroPreimage_injective b U hb).injOn
    (Set.finite_singleton x)

def zeroOpenBallToZeroPreimage (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    ZeroOpenBallPreimage b U hb → ZeroPreimage U :=
  fun x ↦ ⟨x.1, openBallBase_le_U b U hb x.2⟩

theorem zeroOpenBallToZeroPreimage_isOpenEmbedding
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsOpenEmbedding (zeroOpenBallToZeroPreimage b U hb) := by
  have hemb : IsEmbedding (zeroOpenBallToZeroPreimage b U hb) := by
    apply (IsEmbedding.of_comp_iff
      (Topology.IsEmbedding.subtypeVal :
        IsEmbedding (Subtype.val : ZeroPreimage U → CenterFamily.CenterSpace 0))).mp
    have heq :
        (Subtype.val : ZeroPreimage U → CenterFamily.CenterSpace 0) ∘
            zeroOpenBallToZeroPreimage b U hb =
          (Subtype.val : ZeroOpenBallPreimage b U hb → CenterFamily.CenterSpace 0) := rfl
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (zeroOpenBallToZeroPreimage b U hb) =
      (fun x : ZeroPreimage U ↦ CenterFamily.projection 0 x.1) ⁻¹'
        (openBallBase b U hb : Set Base) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  rw [hrange]
  exact (openBallBase b U hb).isOpen.preimage
    ((CenterFamily.projection_continuous 0).comp continuous_subtype_val)

def zeroOpenBallPreimageMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (ZeroOpenBallPreimage b U hb) ⟶ TopCat.of (ZeroPreimage U) :=
  TopCat.ofHom ⟨zeroOpenBallToZeroPreimage b U hb,
    (zeroOpenBallToZeroPreimage_isOpenEmbedding b U hb).continuous⟩

theorem zeroOpenBallProductHomeomorph_fst_base
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : ZeroOpenBallPreimage b U hb) :
    openBallToBase b U hb (zeroOpenBallProductHomeomorph b U hb x).1 =
      CenterFamily.projection 0 x.1 := by
  have h := (openBallBaseHomeomorph b U hb).apply_symm_apply
    (⟨CenterFamily.projection 0 x.1, x.2⟩ : openBallBase b U hb)
  exact congrArg Subtype.val h

theorem zeroOpenBallProductHomeomorph_snd
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : ZeroOpenBallPreimage b U hb) :
    (zeroOpenBallProductHomeomorph b U hb x).2 =
      (zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)).2 := rfl

theorem compactProductToZeroPreimage_openProduct
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U)
    (x : ZeroOpenBallPreimage b U hb) :
    compactProductToZeroPreimage b U hb
        (zeroOpenBallToCompactProduct b U hb x) =
      zeroOpenBallToZeroPreimage b U hb x := by
  apply Subtype.ext
  change ((zeroPatchHomeomorph b).symm
    (compactBallPatchPoint b U hb
      (openBallToCompactBall b U hb
        (zeroOpenBallProductHomeomorph b U hb x).1),
      (zeroOpenBallProductHomeomorph b U hb x).2)).1 = x.1
  have hfirst : compactBallPatchPoint b U hb
      (openBallToCompactBall b U hb
        (zeroOpenBallProductHomeomorph b U hb x).1) =
      (zeroPatchHomeomorph b (zeroOpenBallToPatch b U hb x)).1 := by
    apply Subtype.ext
    exact (openBallToBase_eq_compactBallToBase b U hb
      (zeroOpenBallProductHomeomorph b U hb x).1).symm.trans
        ((zeroOpenBallProductHomeomorph_fst_base b U hb x).trans
          (zeroPatchHomeomorph_projection b
            (zeroOpenBallToPatch b U hb x)).symm)
  rw [hfirst, zeroOpenBallProductHomeomorph_snd]
  exact congrArg Subtype.val ((zeroPatchHomeomorph b).symm_apply_apply
    (zeroOpenBallToPatch b U hb x))

theorem zeroOpenBallToCompactProductMap_comp_compactProductPreimageMap
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    zeroOpenBallToCompactProductMap b U hb ≫ compactProductPreimageMap b U hb =
      zeroOpenBallPreimageMap b U hb := by
  apply ConcreteCategory.hom_ext
  intro x
  exact compactProductToZeroPreimage_openProduct b U hb x

def fibreToZeroPreimage (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    FibreAt b → ZeroPreimage U :=
  fun x ↦ ⟨x.1, by
    change CenterFamily.projection 0 x.1 ∈ U
    rw [x.2]
    exact hb⟩

theorem fibreInclusion_mem_zeroPreimage (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : FibreAt b) :
    CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
        (CenterPageEntrance.centerProjection 0) b.1 x ∈ ZeroPreimageOpen U := by
  change CenterFamily.projection 0 x.1 ∈ U
  rw [x.2]
  exact hb

theorem fibreToZeroPreimage_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (fibreToZeroPreimage b U hb) :=
  continuous_subtype_val.subtype_mk _

def fibreToZeroPreimageMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (FibreAt b) ⟶ TopCat.of (ZeroPreimage U) :=
  TopCat.ofHom ⟨fibreToZeroPreimage b U hb, fibreToZeroPreimage_continuous b U hb⟩

theorem fibreToZeroPreimage_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (fibreToZeroPreimage b U hb) := by
  intro x y hxy
  apply Subtype.ext
  exact congrArg (fun z : ZeroPreimage U ↦ z.1) hxy

theorem fibreToZeroPreimageMap_isClosedMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsClosedMap (fibreToZeroPreimageMap b U hb) :=
  (fibreToZeroPreimageMap b U hb).hom.continuous.isClosedMap

theorem fibreToZeroPreimageMap_finite_fibres (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (x : ZeroPreimage U) :
    ((fibreToZeroPreimageMap b U hb) ⁻¹' ({x} : Set (ZeroPreimage U))).Finite :=
  Set.Finite.preimage (fibreToZeroPreimage_injective b U hb).injOn
    (Set.finite_singleton x)

theorem fibreToCompactProductMap_comp_compactProductPreimageMap
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    fibreToCompactProductMap b U hb ≫ compactProductPreimageMap b U hb =
      fibreToZeroPreimageMap b U hb := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact compactProductToZero_fibreToCompactProduct b U hb x

/-- The normalized native constant-coefficient restriction from the neighborhood preimage to the
open product chart factors through the compact product chart. -/
theorem openPullback_compactSandwich (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
        (zeroOpenBallPreimageMap b U hb)
        (zeroOpenBallToZeroPreimage_isOpenEmbedding b U hb) A 1 =
      TopCat.ConstantSheafCohomology.pullback
          (compactProductPreimageMap b U hb)
          (compactProductPreimageMap_isClosedMap b U hb)
          (compactProductPreimageMap_finite_fibres b U hb) A 1 ≫
        TopCat.Sheaf.OpenEmbeddingCohomology.constantPullback
          (zeroOpenBallToCompactProductMap b U hb)
          (zeroOpenBallToCompactProduct_isOpenEmbedding b U hb) A 1 := by
  exact TopCat.Sheaf.FiniteClosedOpenRestriction.constantPullback_sandwich
    (compactProductPreimageMap b U hb)
    (compactProductToZeroPreimage_injective b U hb)
    (zeroOpenBallPreimageMap b U hb)
    (zeroOpenBallToZeroPreimage_isOpenEmbedding b U hb)
    (zeroOpenBallToCompactProductMap b U hb)
    (zeroOpenBallToCompactProduct_isOpenEmbedding b U hb)
    (zeroOpenBallToCompactProductMap_comp_compactProductPreimageMap b U hb)
    (compactProductPreimageMap_isClosedMap b U hb)
    (compactProductPreimageMap_finite_fibres b U hb) A 1

end W4W1.CenterZeroCompactSandwichMaps
