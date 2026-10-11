/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.Analysis.Normed.LocallyContractible
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.Topology.Homotopy.LocallyContractible
import Lib.Topology.Sheaves.ConstantProductH1Comparison
import W4W1.CenterRegularCompactBallZero
import W4W1.CenterPageEntrance

/-!
# Degree-one constant cohomology of compact zero-centre product charts

This CHARGED module identifies the literal regular fibre with the based torus fibre of each
compact product chart and proves that its native constant-sheaf `H¹` pullback is an isomorphism.

It makes no higher-direct-image, base-change, local-system, or page claim.
-/

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory ContinuousMap

namespace W4W1.CenterZeroCompactProductH1


open CenterRegularLocalProductZero
open CenterRegularCompactBallZero

set_option warningAsError true
set_option autoImplicit false
set_option linter.style.haveILetI false

abbrev FibreAt (b : Regular) : Type :=
  CenterFamily.projection 0 ⁻¹' {b.1}

noncomputable instance fibreAtCompact (b : Regular) : CompactSpace (FibreAt b) :=
  (zeroFibreHomeomorph b).symm.compactSpace

noncomputable instance realTorusStronglyLocallyContractible :
    StronglyLocallyContractibleSpace RealTorus₄ := by
  letI : StronglyLocallyContractibleSpace RealPlane₄ :=
    normedSpaceStronglyLocallyContractible RealPlane₄
  haveI : DiscreteTopology standardLattice.toAddSubgroup :=
    inferInstanceAs (DiscreteTopology standardLattice)
  have hlocal : IsLocalHomeomorph standardLattice.mkQ :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm standardLattice.toAddSubgroup
      DiscreteTopology.isDiscrete).isCoveringMap.isLocalHomeomorph
  exact hlocal.stronglyLocallyContractibleSpace_of_surjective
    standardLattice.mkQ_surjective

noncomputable instance fibreAtStronglyLocallyContractible (b : Regular) :
    StronglyLocallyContractibleSpace (FibreAt b) :=
  (zeroFibreHomeomorph b).isOpenEmbedding.stronglyLocallyContractibleSpace

abbrev A : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The canonical torus inclusion into the compact product, based at the chosen ball centre. -/
abbrev torusToCompactProductMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of RealTorus₄ ⟶ TopCat.of (CompactBall b U hb × RealTorus₄) :=
  TopCat.ConstantProductH1.basedFibreInclusion
    (CompactBall b U hb) RealTorus₄ (compactBallCenter b U hb)

/-- The generic compact-product theorem applied to the charged zero-centre chart. -/
theorem torusToCompactProduct_H1_isIso
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsIso (TopCat.ConstantSheafCohomology.pullback
      (torusToCompactProductMap b U hb)
      (TopCat.ConstantProductH1.basedFibreInclusion_isClosedMap
        (CompactBall b U hb) RealTorus₄ (compactBallCenter b U hb))
      (TopCat.ConstantProductH1.basedFibreInclusion_finite_fibres
        (CompactBall b U hb) RealTorus₄ (compactBallCenter b U hb)) A 1) := by
  exact TopCat.ConstantProductH1.nativePullback_basedFibreInclusion_isIso
    (CompactBall b U hb) RealTorus₄ A (compactBallCenter b U hb)
      (by exact StronglyLocallyContractibleSpace.locallyContractible)
      (by exact StronglyLocallyContractibleSpace.locallyContractible)

def fibreToCompactProduct (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    FibreAt b → CompactBall b U hb × RealTorus₄ :=
  fun x ↦ (compactBallCenter b U hb, zeroFibreHomeomorph b x)

theorem fibreToCompactProduct_continuous (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Continuous (fibreToCompactProduct b U hb) :=
  continuous_const.prodMk (zeroFibreHomeomorph b).continuous

theorem fibreToCompactProduct_injective (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : Function.Injective (fibreToCompactProduct b U hb) := by
  intro x y hxy
  apply (zeroFibreHomeomorph b).injective
  exact congrArg (fun p : CompactBall b U hb × RealTorus₄ ↦ p.2) hxy

def fibreToCompactProductMap (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    TopCat.of (FibreAt b) ⟶ TopCat.of (CompactBall b U hb × RealTorus₄) :=
  TopCat.ofHom ⟨fibreToCompactProduct b U hb,
    fibreToCompactProduct_continuous b U hb⟩

theorem fibreToCompactProductMap_isClosedMap (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) : IsClosedMap (fibreToCompactProductMap b U hb) :=
  (fibreToCompactProductMap b U hb).hom.continuous.isClosedMap

theorem fibreToCompactProductMap_finite_fibres (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) (p : CompactBall b U hb × RealTorus₄) :
    ((fibreToCompactProductMap b U hb) ⁻¹'
      ({p} : Set (CompactBall b U hb × RealTorus₄))).Finite :=
  Set.Finite.preimage (fibreToCompactProduct_injective b U hb).injOn
    (Set.finite_singleton p)

def compactProductFibreHomotopyEquiv (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    (CompactBall b U hb × RealTorus₄) ≃ₕ FibreAt b :=
  (TopCat.ConstantProductH1.basedProductHomotopyEquiv
      (CompactBall b U hb) RealTorus₄ (compactBallCenter b U hb)).trans
    (zeroFibreHomeomorph b).symm.toHomotopyEquiv

theorem compactProductFibreHomotopyEquiv_symm_toFun (b : Regular)
    (U : Opens Base) (hb : b.1 ∈ U) :
    (compactProductFibreHomotopyEquiv b U hb).symm.toFun =
      (fibreToCompactProductMap b U hb).hom := rfl

/-- The literal fibre inclusion into the compact product is an isomorphism on native
constant-sheaf `H¹`. -/
theorem fibreToCompactProduct_H1_isIso
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    IsIso (TopCat.ConstantSheafCohomology.pullback
      (fibreToCompactProductMap b U hb)
      (fibreToCompactProductMap_isClosedMap b U hb)
      (fibreToCompactProductMap_finite_fibres b U hb) A 1) := by
  let hFibre : LocallyContractibleSpace (FibreAt b) := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  let hProduct : LocallyContractibleSpace (CompactBall b U hb × RealTorus₄) := by
    exact StronglyLocallyContractibleSpace.locallyContractible
  obtain ⟨cFibre, cProduct, hcomm⟩ :=
    TopCat.SingularCochainSheaf.exists_h1Comparison_natural
      (fibreToCompactProductMap b U hb)
      (fibreToCompactProductMap_isClosedMap b U hb)
      (fibreToCompactProductMap_finite_fibres b U hb) A hFibre hProduct
  letI : IsIso (HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback A
        (fibreToCompactProductMap b U hb).hom) 1) := by
    change IsIso (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso A
      (compactProductFibreHomotopyEquiv b U hb) 1).inv
    infer_instance
  exact TopCat.ConstantProductH1.nativePullback_isIso_of_comparison
    (fibreToCompactProductMap b U hb)
    (fibreToCompactProductMap_isClosedMap b U hb)
    (fibreToCompactProductMap_finite_fibres b U hb) A cProduct cFibre hcomm

def fibrePointInZeroPatch (b : Regular) (x : FibreAt b) : zeroPatchPreimage b :=
  ⟨x.1, by
    change CenterFamily.projection 0 x.1 ∈ ambientPatchAt b
    rw [x.2]
    exact mem_ambientPatchAt b⟩

@[simp]
theorem fibrePointInZeroPatch_val (b : Regular) (x : FibreAt b) :
    (fibrePointInZeroPatch b x).1 = x.1 := rfl

theorem zeroPatchHomeomorph_fibrePoint (b : Regular) (x : FibreAt b) :
    zeroPatchHomeomorph b (fibrePointInZeroPatch b x) =
      (⟨b.1, mem_ambientPatchAt b⟩, zeroFibreHomeomorph b x) := by
  apply Prod.ext
  · apply Subtype.ext
    exact (zeroPatchHomeomorph_projection b (fibrePointInZeroPatch b x)).trans x.2
  · rfl

theorem compactBallPatchPoint_center (b : Regular) (U : Opens Base)
    (hb : b.1 ∈ U) :
    compactBallPatchPoint b U hb (compactBallCenter b U hb) =
      ⟨b.1, mem_ambientPatchAt b⟩ := by
  apply Subtype.ext
  exact compactBallToBase_center b U hb

theorem compactProductToZero_fibreToCompactProduct
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) (x : FibreAt b) :
    compactProductToZero b U hb (fibreToCompactProduct b U hb x) = x.1 := by
  change ((zeroPatchHomeomorph b).symm
    (compactBallPatchPoint b U hb (compactBallCenter b U hb),
      zeroFibreHomeomorph b x)).1 = x.1
  rw [compactBallPatchPoint_center, ← zeroPatchHomeomorph_fibrePoint]
  exact congrArg Subtype.val ((zeroPatchHomeomorph b).symm_apply_apply
    (fibrePointInZeroPatch b x))

theorem fibreToCompactProductMap_comp_compactProductMap
    (b : Regular) (U : Opens Base) (hb : b.1 ∈ U) :
    fibreToCompactProductMap b U hb ≫ compactProductMap b U hb =
      CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre.fibreInclusion
        (CenterPageEntrance.centerProjection 0) b.1 := by
  apply ConcreteCategory.hom_ext
  intro x
  exact compactProductToZero_fibreToCompactProduct b U hb x

end W4W1.CenterZeroCompactProductH1
