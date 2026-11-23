/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.SingularCupUnit

/-!
# An unused lemma from the degree-zero unit of the cup product

The value of a constant integral `0`-cochain on a singular `0`-simplex
(`constantCochain_simplexChain'`), moved verbatim from
`Lib.CategoryTheory.Sites.Leray.SingularCupUnit`: it is the specialisation `A := ℤ` of
`TopCat.SingularCochainSheaf.constantCochain_simplexChain`, which the source file now uses.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Abelian.Ext
  CategoryTheory.InjectiveResolution Opposite TopologicalSpace CategoryTheory.Sheaf.Leray
  CategoryTheory.Sheaf.Leray.SingularComparison

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- A constant `0`-cochain takes its value on every singular `0`-simplex. -/
private theorem constantCochain_simplexChain' (Z : Type) [TopologicalSpace Z] (a : ℤ)
    (σ : TopCat.SingularSmallChains.SingularSimplex Z 0) :
    (show AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) 0 from
      TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) a)
      (TopCat.SingularSmallChains.simplexChain Z 0 σ) = a := by
  change TopCat.SingularCochainSheaf.integerMultiple (AddCommGrpCat.of ℤ) a
      ((TopCat.SingularCochainSheaf.chainAugmentation Z).hom
        (((TopCat.SingularCochainSheaf.singularSet Z).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (TopCat.SingularSmallChains.simplexIndex Z 0 σ)).hom 1)) = a
  have h := ConcreteCategory.congr_hom
    (TopCat.SingularCochainSheaf.simplex_chainAugmentation Z
      (TopCat.SingularSmallChains.simplexIndex Z 0 σ)) 1
  change (TopCat.SingularCochainSheaf.chainAugmentation Z).hom
    (((TopCat.SingularCochainSheaf.singularSet Z).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (TopCat.SingularSmallChains.simplexIndex Z 0 σ)).hom 1) = 1 at h
  rw [h]
  exact one_zsmul _

#check @constantCochain_simplexChain'
#print axioms constantCochain_simplexChain'

/-- The unit `ℤ_Y → R⁰f_*ℤ_X` acts on `R²f_*ℤ_X` through the cup product pairing of higher
direct images as multiplication by the coefficient: `μ(k, x) = k • x`. -/
theorem sheafCup_constantBaseUnit_two {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (V : Opens Y) (k : ℤ)
    (x : (higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 2).obj.obj (op V)) :
    (sheafCup f hLC I 0 2).val V
      ((CategoryTheory.CochainComplex.MappingFibre.constantBaseUnit f).hom.app (op V)
        ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℤ)))).app (op V) (ULift.up k))) x = k • x :=
  sheafCup_constantBaseUnit f hLC I 2 V k x

#check @sheafCup_constantBaseUnit_two
#print axioms sheafCup_constantBaseUnit_two

end CategoryTheory.Sheaf.Leray.SingularComparison

end
