/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.ConstantCohomologyNaturality
public import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
public import Lib.CategoryTheory.Abelian.Injective.ExtZeroHom
public import Lib.Topology.Sheaves.ConstantSheaf.GlobalSections

/-!
# The degree-zero sheaf/singular comparison is the value-cocycle map

On a metrizable locally contractible space `X`, the degree-zero comparison
`H⁰(X; A_X) ≅ H⁰_sing(X; A)` obtained from the sheafified singular-cochain resolution
(`constantSheafCohomologyIsoSingularZero`) sends a class to the value cocycle of its locally
constant function (`constantSheafCohomologyIsoSingularZero_eq`): on a global section `s` of `A_X`
the augmentation `A_X ⟶ 𝒮⁰` is the sheafified value cochain of `s`.  The two degree-zero
normalizations `Ext⁰(ℤ_X, F) ≅ Γ(X, F)` of the library agree
(`extFunctorObjZeroIsoGlobalSections_hom_app_eq`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicTopology

namespace TopCat.SingularCochainSheaf

variable (X : TopCat.{0}) (A : AddCommGrpCat.{0})

/-- A constant `0`-cochain takes its value on every singular `0`-simplex. -/
theorem constantCochain_simplexChain (Z : Type) [TopologicalSpace Z] (a : A)
    (σ : TopCat.SingularSmallChains.SingularSimplex Z 0) :
    (show SingularCochains.Cochains Z A 0 from constantCochain Z A a)
      (TopCat.SingularSmallChains.simplexChain Z 0 σ) = a := by
  change integerMultiple A a
      ((chainAugmentation Z).hom
        (((singularSet Z).ιChainComplex (R := ModuleCat.of ℤ ℤ)
          (TopCat.SingularSmallChains.simplexIndex Z 0 σ)).hom 1)) = a
  have h := ConcreteCategory.congr_hom
    (simplex_chainAugmentation Z (TopCat.SingularSmallChains.simplexIndex Z 0 σ)) 1
  change (chainAugmentation Z).hom
    (((singularSet Z).ιChainComplex (R := ModuleCat.of ℤ ℤ)
      (TopCat.SingularSmallChains.simplexIndex Z 0 σ)).hom 1) = 1 at h
  rw [h]
  exact one_zsmul _

/-- On a global section of `A_X`, the augmentation `A_X ⟶ 𝒮⁰(·; A)` is the sheafified value
cochain of its locally constant function. -/
theorem sheafAugmentation_app_top (s : (TopCat.ConstantSheaf.sheaf X A).obj.obj (op ⊤)) :
    (sheafAugmentation X A).hom.app (op ⊤) s =
      globalCochainUnit X A 0 (ConstantCohomologyNaturality.valueCochain X A
        (ConstantCohomologyNaturality.globalValue X A s)) := by
  apply TopCat.Presheaf.section_ext (sheaf X A 0) ⊤
  intro x hx
  obtain ⟨V, hVU, a, hxV, ha⟩ :=
    ConstantCohomologyNaturality.exists_unit_restriction X A s x hx
  rw [globalCochainUnit_germ X A 0 _ V x hxV]
  rw [← TopCat.Presheaf.germ_res_apply (sheaf X A 0).presheaf (homOfLE hVU) x hxV]
  congr 1
  have h1 := ConcreteCategory.congr_hom ((sheafAugmentation X A).hom.naturality (homOfLE hVU).op) s
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.toSheafify_naturality
    (Opens.grothendieckTopology X) (presheafAugmentation X A)) (op V)) a
  refine h1.symm.trans ?_
  change (sheafAugmentation X A).hom.app (op V)
    ((TopCat.ConstantSheaf.sheaf X A).obj.map (homOfLE hVU).op s) = _
  rw [← ha]
  refine h2.symm.trans ?_
  change (unit X A 0).app (op V) (constantCochain V A a) = _
  congr 1
  apply SingularCochains.cochain_ext A 0
  intro σ
  rw [constantCochain_simplexChain, restrictGlobalCochain_simplex,
    ConstantCohomologyNaturality.zeroSimplex_eq_const σ]
  set y := σ (stdSimplex.vertex 0)
  change a = ConstantCohomologyNaturality.valueCochain X A _
    (TopCat.SingularSmallChains.simplexChain X 0 (ContinuousMap.const _ y.1))
  rw [ConstantCohomologyNaturality.valueCochain_const,
    ConstantCohomologyNaturality.globalValue_apply]
  have h3 := TopCat.ConstantSheaf.sectionValue_restrict (homOfLE hVU) s y
  rw [← ha, TopCat.ConstantSheaf.sectionValue_unit] at h3
  exact h3


/-- The degree-zero comparison of an indexed resolution sends `a` to the cocycle
`a ∘ (Z⁰ ⟶ X⁰)`. -/
theorem _root_.CategoryTheory.Abelian.Ext.AcyclicResolution.iCycles_extIsoHomologyZero
    {C : Type*} [Category C] [Abelian C] [HasExt C]
    (R : CategoryTheory.Abelian.Ext.AcyclicResolution (C := C)) (P : C)
    (a : CategoryTheory.Abelian.Ext P (R.Z 0) 0) :
    (R.evaluatedComplex P).iCycles 0 ((R.evaluatedComplex P).isoHomologyπ₀.inv
      ((R.extIsoHomologyZero P).hom a)) =
        a.comp (CategoryTheory.Abelian.Ext.mk₀ (R.i 0)) (add_zero 0) := by
  change (R.evaluatedComplex P).iCycles 0 ((R.evaluatedComplex P).isoHomologyπ₀.inv
      ((R.evaluatedComplex P).isoHomologyπ₀.hom _)) = _
  erw [← ConcreteCategory.comp_apply (R.evaluatedComplex P).isoHomologyπ₀.hom, Iso.hom_inv_id,
    ConcreteCategory.id_apply]
  exact ShortComplex.abCyclesIso_inv_apply_iCycles _ _

/-- The degree-zero comparison through the singular-cochain resolution is the value-cocycle
comparison. -/
theorem constantSheafCohomologyIsoSingularZero_eq (hLC : LocallyContractibleSpace X)
    [MetrizableSpace X] :
    constantSheafCohomologyIsoSingularZero X A hLC =
      ConstantCohomologyNaturality.zeroComparison X A hLC := by
  let _ : IsIso (HomologicalComplex.homologyMap (globalCochainComparison X A) 0) :=
    globalCochainComparison_homology_isIso_zero_of_metrizable X A
  apply Iso.ext
  rw [← cancel_mono (HomologicalComplex.homologyMap (globalCochainComparison X A) 0)]
  change (constantSheafGlobalIsoZero X A hLC).hom ≫ inv _ ≫ _ = _
  rw [IsIso.inv_hom_id, Category.comp_id]
  ext a
  change _ = HomologicalComplex.homologyMap (globalCochainComparison X A) 0
    ((SingularCochains.complex X A).homologyπ 0
      (ConstantCohomologyNaturality.locallyConstantCocycle X A
        (ConstantCohomologyNaturality.zeroSections X A a)))
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality]
  apply (ConcreteCategory.bijective_of_isIso (globalCochainComplex X A).isoHomologyπ₀.inv).1
  rw [ConcreteCategory.comp_apply]
  change _ = ((globalCochainComplex X A).homologyπ 0 ≫
    (globalCochainComplex X A).isoHomologyπ₀.inv) _
  rw [show (globalCochainComplex X A).homologyπ 0 ≫
      (globalCochainComplex X A).isoHomologyπ₀.inv = 𝟙 _ from
    (globalCochainComplex X A).isoHomologyπ₀.hom_inv_id]
  rw [← ConcreteCategory.comp_apply]
  change ((CategoryTheory.Abelian.Ext.AcyclicResolution.extIsoHomologyZero (resolution X A hLC)
      (TopCat.ConstantSheaf.integralSheaf X)).hom ≫
    HomologicalComplex.homologyMap (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
      (resolution X A hLC)).hom 0 ≫
    HomologicalComplex.homologyMap (resolutionGlobalComplexIso X A hLC).hom 0 ≫
      (globalCochainComplex X A).isoHomologyπ₀.inv) a = _
  erw [CochainComplex.isoHomologyπ₀_inv_naturality (resolutionGlobalComplexIso X A hLC).hom]
  erw [CochainComplex.isoHomologyπ₀_inv_naturality_assoc]
  rw [ConcreteCategory.id_apply]
  apply (AddCommGrpCat.mono_iff_injective ((globalCochainComplex X A).iCycles 0)).mp inferInstance
  rw [← ConcreteCategory.comp_apply]
  erw [← ConcreteCategory.comp_apply]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  erw [CategoryTheory.Abelian.Ext.AcyclicResolution.iCycles_extIsoHomologyZero]
  have hR : (resolutionGlobalComplexIso X A hLC).hom.f 0 = 𝟙 _ := by
    exact (TopCat.Sheaf.globalSectionsFunctor X).map_id _
  rw [hR]
  erw [ConcreteCategory.id_apply]
  have hN := ConcreteCategory.congr_hom
    (TopCat.SheafH1.h0GlobalIso_naturality ((resolution X A hLC).i 0)) a
  change (TopCat.SheafH1.h0GlobalIso _).hom (a.comp _ _) = _
  refine hN.trans ?_
  have hV := ConcreteCategory.congr_hom
    ((SingularCochains.complex X A).liftCycles_i (ConstantCohomologyNaturality.valueHom X A) 1
      (by simp) (by
        ext c
        exact ConstantCohomologyNaturality.valueCochain_cocycle X A c))
    (ConstantCohomologyNaturality.zeroSections X A a)
  change _ = globalCochainUnit X A 0 ((SingularCochains.complex X A).iCycles 0
    (ConstantCohomologyNaturality.locallyConstantCocycle X A
      (ConstantCohomologyNaturality.zeroSections X A a)))
  erw [hV]
  exact sheafAugmentation_app_top X A _


/-- The two degree-zero normalizations `Ext⁰(ℤ_X, F) ≅ Γ(X, F)` agree: evaluation of the
representing morphism on the generator. -/
theorem extFunctorObjZeroIsoGlobalSections_hom_app_eq (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (a : CategoryTheory.Sheaf.H F 0) :
    ((TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections X).hom.app F).hom a =
      CategoryTheory.Sheaf.H.equiv₀ F (show Limits.IsTerminal (⊤ : Opens X) from
        Limits.isTerminalTop) a := by
  obtain ⟨ψ, rfl⟩ := (Abelian.Ext.mk₀_bijective (C := TopCat.Sheaf AddCommGrpCat.{0} X) _ _).2 a
  refine (TopCat.ConstantSheaf.extFunctorObjZeroIsoGlobalSections_hom_app X F _).trans ?_
  erw [CategoryTheory.Abelian.extFunctorObjZeroIsoCoyoneda_hom_app_mk₀]
  erw [ConstantCohomologyNaturality.equiv₀_mk₀ X ψ]
  refine (TopCat.ConstantSheaf.homGlobalSectionsAddEquiv_apply X F ψ).trans ?_
  rw [ConstantCohomologyNaturality.constantAdjunction_unit_app]
  rfl

end TopCat.SingularCochainSheaf
