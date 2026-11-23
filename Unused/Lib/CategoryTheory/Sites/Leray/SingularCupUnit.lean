/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.CategoryTheory.Sites.Leray.SingularCupUnit

/-!
# Unused lemmas from the degree-zero unit of the cup product

Declarations moved verbatim from `Lib.CategoryTheory.Sites.Leray.SingularCupUnit`:

* the value of a constant integral `0`-cochain on a singular `0`-simplex
  (`constantCochain_simplexChain'`), the specialisation `A := ℤ` of
  `TopCat.SingularCochainSheaf.constantCochain_simplexChain`, which the source file now uses;
* the evaluation of a degree-transported cochain on a simplex (`transport_cochain_simplex`) and
  the cochain-level left unit law of the constant `0`-cochain `1` (`constantCochain_one_cup`),
  superseded in the source file by `SingularIntegralCohomology.unitClass_cup`;
* the presheaf unit `preUnit` and its defining equation `preUnit_eq`, now written out there;
* the degree-two case `sheafCup_constantBaseUnit_two` of `sheafCup_constantBaseUnit`.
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

/-- A cochain transported along an equality of degrees `a = b`, evaluated on a `b`-simplex, is the
original cochain evaluated on the same simplex read as an `a`-simplex. -/
private theorem transport_cochain_simplex (Z : Type) [TopologicalSpace Z] {a b : ℕ} (h : a = b)
    (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) a)
    (σ : TopCat.SingularSmallChains.SingularSimplex Z b) :
    (h ▸ v) (TopCat.SingularSmallChains.simplexChain Z b σ) =
      v (TopCat.SingularSmallChains.simplexChain Z a (σ.comp (SingularCapProduct.simplexMap
        (fun i : Fin (a + 1) => (⟨i.val, h ▸ i.isLt⟩ : Fin (b + 1)))))) := by
  subst h
  rw [show (fun i : Fin (a + 1) => (⟨i.val, i.isLt⟩ : Fin (a + 1))) = id from rfl,
    SingularCapProduct.simplexMap_id]
  rfl

#check @transport_cochain_simplex
#print axioms transport_cochain_simplex

/-- The constant `0`-cochain `1` is a left unit for the cup product with `n`-cochains. -/
private theorem constantCochain_one_cup (Z : Type) [TopologicalSpace Z]
    (n : ℕ) (v : AlgebraicTopology.SingularCochains.Cochains Z (AddCommGrpCat.of ℤ) n) :
    AlgebraicTopology.SingularCochains.cup 0 n
      (TopCat.SingularCochainSheaf.constantCochain Z (AddCommGrpCat.of ℤ) 1) v = (Nat.zero_add n).symm ▸ v := by
  refine AlgebraicTopology.SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) (0 + n) fun σ => ?_
  refine (AlgebraicTopology.SingularCochains.cup_simplex 0 n _ v σ).trans ?_
  rw [TopCat.SingularCochainSheaf.constantCochain_simplexChain, one_mul, transport_cochain_simplex]
  have h : (fun i : Fin (n + 1) => (⟨0 + i.val, by omega⟩ : Fin (0 + n + 1))) =
      fun i => ⟨i.val, (Nat.zero_add n).symm ▸ i.isLt⟩ :=
    funext fun i => Fin.ext (Nat.zero_add _)
  change v (TopCat.SingularSmallChains.simplexChain Z n (σ.comp (SingularCapProduct.simplexMap
    (fun i : Fin (n + 1) => (⟨0 + i.val, by omega⟩ : Fin (0 + n + 1)))))) = _
  rw [h]

#check @constantCochain_one_cup
#print axioms constantCochain_one_cup

/-- The unit class of `H⁰(f⁻¹W; ℤ)` as a section of the singular cohomology presheaf. -/
private def preUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    (preCohomology f 0).obj (op W) :=
  (singularEvaluation f W 0).symm (singularUnit _)

#check @preUnit
#print axioms preUnit

/-- The presheaf unit is the inverse evaluation of the unit class. -/
private theorem preUnit_eq {X Y : TopCat.{0}} (f : X ⟶ Y) (W : Opens Y) :
    preUnit f W = (singularEvaluation f W 0).symm (singularUnit ((Opens.map f).obj W)) :=
  rfl

#check @preUnit_eq
#print axioms preUnit_eq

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
