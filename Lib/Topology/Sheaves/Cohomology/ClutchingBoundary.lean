/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.MappingFibreSections
public import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
public import Mathlib.Topology.Sheaves.MayerVietoris
public import Lib.Topology.Connected.Preimage
public import Lib.Topology.Sheaves.OpenEmbeddingCohomology
public import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# The Mayer–Vietoris transgression of a two-open cover

For an abelian sheaf `F` on a space `X` and two opens `U`, `V` with `U ∪ V = X`, the
Mayer–Vietoris connecting map `H¹(U ∩ V, F) → H²(U ∪ V, F)` of the square
`U ∩ V ⊆ U, V ⊆ U ∪ V`, followed by the identification `U ∪ V = X`, is a map
`H¹(U ∩ V, F) → H²(X, F)` into the cohomology presheaf at the top open. We take it with the
sign `-1`, the transgression.

For an injective resolution `I` of `F`, the positive-degree cohomology of the complex of sections
`Γ(U, I)` is the cohomology presheaf of `F` at `U`.

## Main definitions

* `CategoryTheory.CochainComplex.MappingFibre.sheafTransgressionBoundary`: the negative of the
  Mayer–Vietoris connecting map, landing at the top open.
* `CategoryTheory.CochainComplex.MappingFibre.sectionsCohomologyEquiv`:
  `Hⁿ⁺¹(Γ(U, I)) ≃ Hⁿ⁺¹(U, F)`.
* `CategoryTheory.CochainComplex.MappingFibre.sphereOrientationCoordinate`: for a sphere covered
  by two contractible opens, `H²(X, ℤ) ≃ ℤ` normalised by a generator of `H¹(U ∩ V, ℤ)`.

## Main results

* `CategoryTheory.InjectiveResolution.extClass_comp_extMk`: the Yoneda product of an extension
  class with the class of a cocycle in an injective resolution is computed by lifting the cocycle
  and differentiating, with the sign `(-1)^{m+1}`.
* `CategoryTheory.CochainComplex.MappingFibre.sheafTransgressionBoundary_sections`: the
  sheaf-cohomology transgression agrees with the transgression on sections.
* `CategoryTheory.CochainComplex.MappingFibre.sphereBoundary_bijective`: on a sphere covered by
  two contractible opens the transgression `H¹(U ∩ V, ℤ) → H²(X, ℤ)` is bijective.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace CategoryTheory.CochainComplex.MappingFibre

/-- The negative of the Mayer–Vietoris connecting map `H¹(U ∩ V, F) → H²(U ∪ V, F)` of two opens
covering `X`, followed by the identification of `U ∪ V` with the top open. -/
def sheafTransgressionBoundary {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X) (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    CategoryTheory.Sheaf.H'.{0} F 1 (U ⊓ V) →+ CategoryTheory.Sheaf.H'.{0} F 2 ⊤ :=
  ((F.cohomologyPresheaf 2).map (eqToHom (congrArg op hUV))).hom.comp
    (-((Opens.mayerVietorisSquare U V).δ F 1 2 rfl).hom)

/-- For an injective resolution `I` of `F`, the cohomology of the sections `Γ(U, I)` in positive
degree is the sheaf cohomology `Hⁿ⁺¹(U, F)`. -/
def sectionsCohomologyEquiv {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (I : InjectiveResolution F) (U : Opens X) (n : ℕ) :
    (sections I.cocomplex U).homology (n + 1) ≃+ CategoryTheory.Sheaf.H'.{0} F (n + 1) U := by
  letI := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive U
  letI := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits U
  letI := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits U
  exact ((CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
      (_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex I.cocomplex)
      (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation U) (n + 1)) ≪≫
    (_root_.CategoryTheory.Sheaf.Leray.resolutionCohomologyPresheafIsoPositive I n).app
      (op U)).addCommGroupIsoToAddEquiv

end CategoryTheory.CochainComplex.MappingFibre

/-! ## The connecting map of `Ext` computed in an injective resolution -/

section ConnectingRepresentative

open CategoryTheory.Category Pretriangulated CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex.mappingCone

/-- For `φ : F ⟶ G` and `x : F ⟶ M⟦m⟧`, the cocycle of the composite of the third morphism
`cone(φ) ⟶ F⟦1⟧` of the mapping-cone triangle with `x` is `-fst(φ)` followed by the cocycle of
`x`. -/
private theorem equivHomShift_comp_triangle_mor₃ {F G M : CochainComplex C ℤ} (φ : F ⟶ G) {m c : ℤ}
    (x : ShiftedHom F M m) (h : m + 1 = c) :
    (Cocycle.equivHomShift (ShiftedHom.comp (a := 1) (b := m)
      (Cocycle.homOf ((-fst φ).rightShift 1 0 (zero_add 1))) x h)).1 =
      (-(fst φ)).1.comp (Cocycle.equivHomShift x).1 (by omega) := by
  ext p q hpq
  rw [Cocycle.equivHomShift_apply, Cocycle.equivHomShift_apply]
  simp only [Cocycle.rightUnshift_coe, Cocycle.ofHom_coe]
  rw [Cochain.rightUnshift_v _ c (zero_add c) p q hpq p (add_zero p)]
  simp only [Cochain.comp_v _ _ (show 1 + m = c by omega) p (p + 1) q rfl (by omega),
    Cochain.rightUnshift_v _ m (zero_add m) (p + 1) q (by omega) (p + 1) (add_zero _)]
  simp only [Cochain.ofHom_v, ShiftedHom.comp, HomologicalComplex.comp_f,
    Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl,
    shiftFunctorAdd'_inv_app_f', shiftFunctor_map_f']
  simp only [Category.assoc]
  congr 1
  simp only [CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv]
  erw [Category.id_comp]
  erw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]
  rfl


/-- Let `S` be a short complex, `c : S.X₁ ⟶ Lᵐ` a cocycle, `c₂ : S.X₂ ⟶ Lᵐ` an extension of it
along `S.f`, and `c₃ : S.X₃ ⟶ Lᵐ⁺¹` the map with `S.g ≫ c₃ = c₂ ≫ d`. In the homotopy category the
composite of the third morphism of the mapping-cone triangle of `S.f` (as complexes in degree `0`)
with the class of `c` is `cone(S.f) ⟶ S.X₃` followed by `(-1)^{m+1}` times the class of `c₃`: the
difference is the coboundary of the cochain built from `c₂` on the cone. -/
private theorem quotient_map_comp_triangle_mor₃_fromSingle (S : ShortComplex C) {L : CochainComplex C ℤ}
    (m m₁ m₂ : ℤ) (h₁ : m + 1 = m₁) (h₂ : m₁ + 1 = m₂)
    (c : S.X₁ ⟶ L.X m) (hc : c ≫ L.d m m₁ = 0)
    (c₂ : S.X₂ ⟶ L.X m) (hc₂ : S.f ≫ c₂ = c)
    (c₃ : S.X₃ ⟶ L.X m₁) (hc₃ : S.g ≫ c₃ = c₂ ≫ L.d m m₁)
    (hc₃' : c₃ ≫ L.d m₁ m₂ = 0) (ε : ℤˣ) (hε : m₁.negOnePow = ε) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (ShiftedHom.comp (a := 1) (b := m)
          (Cocycle.homOf ((-fst ((CochainComplex.singleFunctor C 0).map S.f)).rightShift
            1 0 (zero_add 1)))
          (Cocycle.equivHomShift.symm (Cocycle.fromSingleMk c (zero_add m) m₁ h₁ hc)) h₁) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (desc ((CochainComplex.singleFunctor C 0).map S.f) 0 ((CochainComplex.singleFunctor C 0).map S.g)
            (by rw [δ_zero, ← Functor.map_comp, S.zero, Functor.map_zero, Cochain.ofHom_zero]) ≫
          Cocycle.equivHomShift.symm (Cocycle.fromSingleMk ((ε : ℤ) • c₃)
            (zero_add m₁) m₂ h₂ (by rw [Preadditive.zsmul_comp, hc₃', smul_zero]))) := by
  subst h₁ h₂
  rw [← Cocycle.equivHomShift_symm_precomp]
  nth_rw 1 [← Cocycle.equivHomShift.symm_apply_apply (ShiftedHom.comp _ _ _)]
  rw [← CohomologyClass.toHom_mk, ← CohomologyClass.toHom_mk]
  congr 1
  rw [← sub_eq_zero, ← CohomologyClass.mk_sub, CohomologyClass.mk_eq_zero_iff,
    mem_coboundaries_iff _ m (by omega)]
  refine ⟨-((ε : ℤ) • descCochain ((CochainComplex.singleFunctor C 0).map S.f)
    (0 : Cochain _ L (m - 1)) (Cochain.fromSingleMk c₂ (zero_add m)) (by omega)), ?_⟩
  rw [Cocycle.coe_sub, equivHomShift_comp_triangle_mor₃]
  simp only [AddEquiv.apply_symm_apply, Cocycle.precomp_coe, Cocycle.fromSingleMk_coe, ofHom_desc]
  rw [δ_neg, δ_smul, δ_descCochain _ _ _ _ (m + 1) rfl, hε, δ_zero, zero_add,
    ← Cochain.fromSingleMk_precomp, hc₂, Cochain.δ_fromSingleMk _ _ _ (m + 1) (zero_add _), ← hc₃,
    Cochain.fromSingleMk_precomp, ← Cochain.comp_assoc_of_second_is_zero_cochain]
  simp only [descCochain, Cochain.comp_zero, zero_add, Cochain.comp_units_smul, Cocycle.coe_neg,
    Cochain.neg_comp]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, one_smul]
    abel
  · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, Units.neg_smul,
      Cochain.fromSingleMk_neg, Cochain.comp_neg, smul_add]
    abel

end CochainComplex.mappingCone

namespace CategoryTheory.InjectiveResolution

open Abelian

variable [HasExt.{w} C]

/-- **The contravariant connecting map in an injective resolution.** Let `S` be a short exact
sequence and `R` an injective resolution of `F`. For a cocycle `c : S.X₁ ⟶ Rᵐ`, an extension
`c₂ : S.X₂ ⟶ Rᵐ` of `c` along `S.f`, and `c₃ : S.X₃ ⟶ Rᵐ⁺¹` with `S.g ≫ c₃ = c₂ ≫ d`, the Yoneda
product of the extension class of `S` with the class of `c` is `(-1)^{m+1}` times the class of
`c₃` (Weibel, *An introduction to homological algebra*, 2.7 and 3.4: the connecting map of
`Ext(-, F)` computed on `Hom(-, R•)` versus the Yoneda product; the sign is that of the mapping cone
of `S.f`). -/
theorem extClass_comp_extMk {S : ShortComplex C} (hS : S.ShortExact) {F : C}
    (R : InjectiveResolution F)
    (m : ℕ) (c : S.X₁ ⟶ R.cocomplex.X m) (hc : c ≫ R.cocomplex.d m (m + 1) = 0)
    (c₂ : S.X₂ ⟶ R.cocomplex.X m) (hc₂ : S.f ≫ c₂ = c)
    (c₃ : S.X₃ ⟶ R.cocomplex.X (m + 1)) (hc₃ : S.g ≫ c₃ = c₂ ≫ R.cocomplex.d m (m + 1))
    (hc₃' : c₃ ≫ R.cocomplex.d (m + 1) (m + 2) = 0) (ε : ℤˣ) (hε : ((m : ℤ) + 1).negOnePow = ε) :
    hS.extClass.comp (R.extMk c (m + 1) rfl hc) (add_comm 1 m) =
      R.extMk ((ε : ℤ) • c₃) (m + 2) rfl (by rw [Preadditive.zsmul_comp, hc₃', smul_zero]) := by
  have := HasDerivedCategory.standard C
  let φ := (CochainComplex.singleFunctor C 0).map S.f
  let D := mappingCone.desc φ 0 ((CochainComplex.singleFunctor C 0).map S.g)
    (by rw [δ_zero, ← Functor.map_comp, S.zero, Functor.map_zero, Cochain.ofHom_zero])
  let μ : ShiftedHom (mappingCone φ) ((CochainComplex.singleFunctor C 0).obj S.X₁) (1 : ℤ) :=
    Cocycle.homOf ((-mappingCone.fst φ).rightShift 1 0 (zero_add 1))
  have hD : IsIso (DerivedCategory.Q.map D) := by
    have := mappingCone.quasiIso_descShortComplex
      (hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0))
    exact (inferInstance : IsIso (DerivedCategory.Q.map (mappingCone.descShortComplex
      (S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0)))))
  have hsingle : hS.singleδ = (ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map D))).comp
      (μ.map DerivedCategory.Q) (add_zero 1) := by
    simp only [ShortComplex.ShortExact.singleδ, Functor.mapIso_hom, Functor.mapIso_inv,
      SingleFunctors.evaluation_map, DerivedCategory.singleFunctorsPostcompQIso_hom_hom,
      DerivedCategory.singleFunctorsPostcompQIso_inv_hom]
    erw [Category.id_comp, Functor.map_id, Category.comp_id]
    rw [DerivedCategory.triangleOfSESδ]
    erw [ShiftedHom.mk₀_comp]
    rfl
  ext
  rw [Ext.comp_hom, extMk_hom, extMk_hom, ShortComplex.ShortExact.extClass_hom, hsingle]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Preadditive.zsmul_comp]
  erw [ShiftedHom.mk₀_id_comp, ShiftedHom.mk₀_id_comp]
  have hq := mappingCone.quotient_map_comp_triangle_mor₃_fromSingle S (m : ℤ) ((m + 1 : ℕ) : ℤ)
    ((m + 2 : ℕ) : ℤ) (by push_cast; ring) (by push_cast; ring)
    (c ≫ (R.cochainComplexXIso m m rfl).inv)
    (by rw [Category.assoc, R.cochainComplex_d _ _ _ _ rfl rfl]; simp [reassoc_of% hc])
    (c₂ ≫ (R.cochainComplexXIso m m rfl).inv) (by rw [reassoc_of% hc₂])
    (c₃ ≫ (R.cochainComplexXIso (m + 1 : ℕ) (m + 1) rfl).inv)
    (by rw [reassoc_of% hc₃, R.cochainComplex_d _ _ _ _ rfl rfl]; simp)
    (by rw [Category.assoc, R.cochainComplex_d _ _ _ _ rfl rfl]; simp [reassoc_of% hc₃'])
    ε (by rw [← hε]; push_cast; rfl)
  have hQ := DerivedCategory.Q_map_eq_of_homotopy _ (HomotopyCategory.homotopyOfEq _ _ hq)
  set x₁ := Cocycle.equivHomShift.symm
    (Cocycle.fromSingleMk (c ≫ (R.cochainComplexXIso (↑m) m rfl).inv) (zero_add _) ((m + 1 : ℕ) : ℤ)
      (by push_cast; ring) (by rw [Category.assoc, R.cochainComplex_d _ _ _ _ rfl rfl]; simp [reassoc_of% hc]))
  set x₃ := Cocycle.equivHomShift.symm
    (Cocycle.fromSingleMk ((ε : ℤ) • c₃ ≫ (R.cochainComplexXIso ((m + 1 : ℕ) : ℤ) (m + 1) rfl).inv)
      (zero_add _) ((m + 2 : ℕ) : ℤ) (by push_cast; ring) (by
        rw [Preadditive.zsmul_comp, Category.assoc, R.cochainComplex_d _ _ _ _ rfl rfl]; simp [reassoc_of% hc₃']))
  have key : ((ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map D))).comp
      (μ.map DerivedCategory.Q) (add_zero 1)).comp (ShiftedHom.map x₁ DerivedCategory.Q)
        (show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring) = ShiftedHom.map x₃ DerivedCategory.Q := by
    rw [ShiftedHom.comp_assoc _ _ _ (add_zero 1) (show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring)
      (show (m : ℤ) + 1 + 0 = ((m + 1 : ℕ) : ℤ) by push_cast; ring), ← ShiftedHom.map_comp]
    have h' : ShiftedHom.map (ShiftedHom.comp μ x₁
        (show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring)) DerivedCategory.Q =
        ShiftedHom.map ((ShiftedHom.mk₀ (0 : ℤ) rfl D).comp x₃ (add_zero _)) DerivedCategory.Q := by
      rw [ShiftedHom.mk₀_comp]
      unfold ShiftedHom.map
      rw [hQ]
    rw [h', ShiftedHom.map_comp, ShiftedHom.map_mk₀,
      ← ShiftedHom.comp_assoc _ _ _ (add_zero 0) (add_zero _) (by push_cast; ring),
      ShiftedHom.mk₀_comp_mk₀, IsIso.inv_hom_id, ShiftedHom.mk₀_id_comp]
  rw [← key, ShiftedHom.comp_assoc _ _ _ _ (zero_add _) (by push_cast; ring)]
  rfl

end CategoryTheory.InjectiveResolution

end ConnectingRepresentative

/-! ## The transgression on sections and the sphere -/

namespace CategoryTheory.CochainComplex.MappingFibre

/-- In the evaluated resolution `Hom(A, R•)`, the class of a positive-degree cocycle is its
`positiveCycleClass`. -/
private theorem cocycleClass_evaluatedResolution {C : Type*} [Category C] [Abelian C] [HasExt C] {F : C}
    (R : InjectiveResolution F) (A : C) (n : ℕ)
    (z : CochainCocycle.Cocycle (InjectiveResolution.evaluatedResolution R A) (n + 1)) :
    CochainCocycle.cocycleClass _ (n + 1) z =
      InjectiveResolution.positiveCycleClass R A n ⟨z.1, z.2⟩ := by
  rw [CochainCocycle.cocycleClass_apply]
  unfold InjectiveResolution.positiveCycleClass ShortComplex.shortCycleClass
  conv_rhs => rw [← ConcreteCategory.comp_apply, HomologicalComplex.π_homologyIsoSc'_inv,
    ConcreteCategory.comp_apply]
  show (ConcreteCategory.hom ((InjectiveResolution.evaluatedResolution R A).homologyπ (n + 1))) _ =
    (ConcreteCategory.hom ((InjectiveResolution.evaluatedResolution R A).homologyπ (n + 1))) _
  congr 1
  apply (AddCommGrpCat.mono_iff_injective
    ((InjectiveResolution.evaluatedResolution R A).iCycles (n + 1))).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  exact (ShortComplex.abCyclesIso_inv_apply_iCycles _ _).trans
    (ShortComplex.abCyclesIso_inv_apply_iCycles (InjectiveResolution.positiveShortComplex R A n)
      ⟨z.1, z.2⟩).symm

/-- The identification `Hⁿ⁺¹(Γ(W, I)) ≃ Hⁿ⁺¹(W, F)` sends the class of a cocycle `z` to the
`Ext` class of the map `ℤ_W ⟶ Iⁿ⁺¹` representing `z`. -/
theorem sectionsCohomologyEquiv_cocycleClass {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (I : InjectiveResolution F) (W : Opens X) (n : ℕ)
    (z : CochainCocycle.Cocycle (sections I.cocomplex W) (n + 1)) :
    sectionsCohomologyEquiv I W n (CochainCocycle.cocycleClass _ (n + 1) z) =
      I.extMk ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W (I.cocomplex.X (n + 1))).symm z.1)
        (n + 1 + 1) rfl (by
          apply (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W (I.cocomplex.X (n + 1 + 1))).injective
          rw [map_zero]
          exact (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality W _ _).trans
            ((congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W _).apply_symm_apply
              z.1)).trans z.2)) := by
  have := CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (X := X) W
  have := CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (X := X) W
  have := CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (X := X) W
  change (InjectiveResolution.positiveHomologyExtIso I (TopCat.Sheaf.OpenRestriction.freeOpen W) n).hom
        (HomologicalComplex.homologyMap (CategoryTheory.Sheaf.Leray.homSectionsComplexIso I.cocomplex W).inv
          (n + 1)
          ((CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
            (CategoryTheory.Sheaf.Leray.underlyingPresheafComplex I.cocomplex)
            (CategoryTheory.Sheaf.Leray.presheafEvaluation W) (n + 1)).inv
          ((CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
            (CategoryTheory.Sheaf.Leray.underlyingPresheafComplex I.cocomplex)
            (CategoryTheory.Sheaf.Leray.presheafEvaluation W) (n + 1)).hom
              (CochainCocycle.cocycleClass _ (n + 1) z)))) = _
  rw [Iso.hom_inv_id_apply]
  let φ : sections I.cocomplex W ⟶
      InjectiveResolution.evaluatedResolution I (TopCat.Sheaf.OpenRestriction.freeOpen W) :=
    (CategoryTheory.Sheaf.Leray.homSectionsComplexIso I.cocomplex W).inv
  change (InjectiveResolution.positiveHomologyExtIso I (TopCat.Sheaf.OpenRestriction.freeOpen W) n).hom
    (CohomologyLongExact.cohomologyHom φ (n + 1) (CochainCocycle.cocycleClass _ (n + 1) z)) = _
  have hm := CochainCocycle.cohomologyHom_cocycleClass (n + 1) φ z
  refine (congrArg (InjectiveResolution.positiveHomologyExtIso I
    (TopCat.Sheaf.OpenRestriction.freeOpen W) n).hom hm).trans ?_
  refine (congrArg (InjectiveResolution.positiveHomologyExtIso I
    (TopCat.Sheaf.OpenRestriction.freeOpen W) n).hom (cocycleClass_evaluatedResolution I _ n _)).trans ?_
  refine (InjectiveResolution.positiveHomologyExtIso_hom_cycleClass I _ n _).trans ?_
  rfl

/-- The transgression of a two-open cover as a Yoneda product: minus the extension class of the
Mayer–Vietoris sequence `0 → ℤ_{U∩V} → ℤ_U ⊕ ℤ_V → ℤ_{U∪V} → 0`, followed by `ℤ_⊤ → ℤ_{U∪V}`. -/
private theorem sheafTransgressionBoundary_apply {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (U V : Opens X) (hUV : U ⊔ V = ⊤) (x : CategoryTheory.Sheaf.H'.{0} F 1 (U ⊓ V)) :
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
      (Opens.mayerVietorisSquare U V).shortComplex
    ∀ (hS : S.ShortExact),
    (sheafTransgressionBoundary F U V hUV x : Abelian.Ext (TopCat.Sheaf.OpenRestriction.freeOpen
      (⊤ : Opens X)) F 2) =
      -((Abelian.Ext.mk₀ (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V))).comp
        (hS.extClass.comp x (by omega)) (zero_add 2)) := by
  intro S hS
  have h1 : ((F.cohomologyPresheaf 2).map (eqToHom (congrArg op hUV))).hom
      (((Opens.mayerVietorisSquare U V).δ F 1 2 rfl).hom x) =
      ((Abelian.Ext.mk₀ (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V))).comp
        (hS.extClass.comp x (by omega)) (zero_add 2) : Abelian.Ext
          (TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X)) F 2) := rfl
  exact (map_neg _ _).trans (congrArg Neg.neg h1)

/-- The transgression of the class of a cocycle `zh : ℤ_{U∩V} ⟶ I¹` is minus the class of `c₃`,
where `c₂` extends `zh` along `ℤ_{U∩V} → ℤ_U ⊕ ℤ_V` and `c₃` descends `c₂ ≫ d`. -/
private theorem sheafTransgressionBoundary_extMk {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (U V : Opens X) (hUV : U ⊔ V = ⊤) (I : InjectiveResolution F) :
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
      (Opens.mayerVietorisSquare U V).shortComplex
    ∀ (_ : S.ShortExact) (zh : S.X₁ ⟶ I.cocomplex.X 1) (hzh : zh ≫ I.cocomplex.d 1 2 = 0)
      (c₂ : S.X₂ ⟶ I.cocomplex.X 1) (_ : S.f ≫ c₂ = zh)
      (c₃ : S.X₃ ⟶ I.cocomplex.X 2) (_ : S.g ≫ c₃ = c₂ ≫ I.cocomplex.d 1 2)
      (_ : c₃ ≫ I.cocomplex.d 2 3 = 0)
      (h3 : (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V) ≫ c₃) ≫ I.cocomplex.d 2 3 = 0),
    (sheafTransgressionBoundary F U V hUV (I.extMk zh 2 rfl hzh) :
        Abelian.Ext (TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X)) F 2) =
      -I.extMk (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V) ≫ c₃) 3 rfl h3 := by
  intro S hS zh hzh c₂ hc₂ c₃ hc₃ hc₃' h3
  have hA := InjectiveResolution.extClass_comp_extMk hS I 1 zh hzh c₂ hc₂ c₃ hc₃ hc₃' 1 rfl
  simp only [Units.val_one, one_smul] at hA
  refine (sheafTransgressionBoundary_apply F U V hUV _ hS).trans (congrArg Neg.neg ?_)
  erw [hA]
  exact InjectiveResolution.mk₀_comp_extMk _ _ _ _ _ _

/-- A global cocycle `-a`, with `a` represented by `ℤ_⊤ ⟶ I²`, has class `-[a]` in `H²`. -/
private theorem sectionsCohomologyEquiv_top_neg {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (I : InjectiveResolution F)
    (a : TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X) ⟶ I.cocomplex.X 2)
    (h3 : a ≫ I.cocomplex.d 2 3 = 0)
    (w : CochainCocycle.Cocycle (sections I.cocomplex ⊤) 2)
    (hw : w.1 = -(TopCat.Sheaf.OpenRestriction.freeHomAddEquiv ⊤ (I.cocomplex.X 2) a)) :
    (sectionsCohomologyEquiv I ⊤ 1 (CochainCocycle.cocycleClass _ 2 w) :
      Abelian.Ext (TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X)) F 2) =
      -I.extMk a 3 rfl h3 := by
  refine (sectionsCohomologyEquiv_cocycleClass I ⊤ 1 w).trans ?_
  rw [InjectiveResolution.neg_extMk]
  congr 1
  rw [hw, map_neg, AddEquiv.symm_apply_apply]

/-- On sections, the transgression of `[z]` is computed by the same lift: the restrictions of `c₂`
to `U` and `V` lift `z`, and their coboundaries glue to the section represented by `c₃`. -/
private theorem transgressionBoundary_freeRepresentative {X : TopCat.{0}}
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (U V : Opens X) (hUV : U ⊔ V = ⊤) (I : InjectiveResolution F)
    (hI : ∀ n : ℕ, Injective (I.cocomplex.X n))
    (z : CochainCocycle.Cocycle (sections I.cocomplex (U ⊓ V)) 1) :
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) :=
      (Opens.mayerVietorisSquare U V).shortComplex
    ∀ (zh : S.X₁ ⟶ I.cocomplex.X 1)
      (_ : TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 1) zh = z.1)
      (c₂ : S.X₂ ⟶ I.cocomplex.X 1) (_ : S.f ≫ c₂ = zh)
      (c₃ : S.X₃ ⟶ I.cocomplex.X 2) (_ : S.g ≫ c₃ = c₂ ≫ I.cocomplex.d 1 2)
      (h3 : (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V) ≫ c₃) ≫ I.cocomplex.d 2 3 = 0),
    (sectionsCohomologyEquiv I ⊤ 1 (transgressionBoundary I.cocomplex U V hUV hI
        (CochainCocycle.cocycleClass _ 1 z)) :
        Abelian.Ext (TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X)) F 2) =
      -I.extMk (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V) ≫ c₃) 3 rfl h3 := by
  intro S zh hzh_def c₂ hc₂ c₃ hc₃ h3
  let freeMap : Opens X ⥤ TopCat.Sheaf AddCommGrpCat.{0} X := (yoneda ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
  have hthin : ∀ {W₁ W₂ W₃ : Opens X} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃) (c : W₁ ⟶ W₃),
      freeMap.map a ≫ freeMap.map b = freeMap.map c := fun a b c => by
    rw [← Functor.map_comp]; congr 1
  have hnat : ∀ {W W' : Opens X} (i : W ⟶ W') {G : TopCat.Sheaf AddCommGrpCat.{0} X}
      (h : TopCat.Sheaf.OpenRestriction.freeOpen W' ⟶ G),
      TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W G (freeMap.map i ≫ h) =
        G.obj.map i.op (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W' G h) :=
    fun i _ h => TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality_open i _ h
  obtain ⟨inl, hinl⟩ : ∃ inl : TopCat.Sheaf.OpenRestriction.freeOpen U ⟶ S.X₂,
      inl = biprod.inl (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := ⟨_, rfl⟩
  obtain ⟨inr, hinr⟩ : ∃ inr : TopCat.Sheaf.OpenRestriction.freeOpen V ⟶ S.X₂,
      inr = biprod.inr (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := ⟨_, rfl⟩
  have hgU : inl ≫ S.g = freeMap.map (homOfLE le_sup_left : U ⟶ U ⊔ V) := by
    subst hinl; exact biprod.inl_desc (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) _ _
  have hgV : inr ≫ S.g = freeMap.map (homOfLE le_sup_right : V ⟶ U ⊔ V) := by
    subst hinr; exact biprod.inr_desc (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) _ _
  have hf : ∀ {G : TopCat.Sheaf AddCommGrpCat.{0} X} (c : S.X₂ ⟶ G), S.f ≫ c =
      freeMap.map (homOfLE inf_le_left : U ⊓ V ⟶ U) ≫ inl ≫ c -
      freeMap.map (homOfLE inf_le_right : U ⊓ V ⟶ V) ≫ inr ≫ c := by
    intro G c
    subst hinl hinr
    have key : ∀ {C : Type 1} [Category.{0} C] [Preadditive C] {P Q R T : C}
        [HasBinaryBiproduct Q R] (a : P ⟶ Q) (b : P ⟶ R) (h : Q ⊞ R ⟶ T),
        biprod.lift a (-b) ≫ h = a ≫ biprod.inl ≫ h - b ≫ biprod.inr ≫ h := by
      intros; simp [biprod.lift_eq, sub_eq_add_neg]
    exact key (C := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) _ _ c
  let e : TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens X) ⟶ S.X₃ :=
    freeMap.map (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V)
  let y : (sections I.cocomplex ⊤).X 2 :=
    TopCat.Sheaf.OpenRestriction.freeHomAddEquiv ⊤ (I.cocomplex.X 2) (e ≫ c₃)
  have hy : (sections I.cocomplex ⊤).d 2 (2 + 1) y = 0 := by
    change TopCat.Sheaf.OpenRestriction.freeHomEquiv ⊤ (I.cocomplex.X 3) ((e ≫ c₃) ≫ I.cocomplex.d 2 3) = 0
    exact (congrArg (TopCat.Sheaf.OpenRestriction.freeHomEquiv ⊤ (I.cocomplex.X 3)) h3).trans
      (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv ⊤ (I.cocomplex.X 3)).map_zero
  let jU : (sections I.cocomplex U).X 1 :=
    TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (I.cocomplex.X 1) (inl ≫ c₂)
  let jV : (sections I.cocomplex V).X 1 :=
    TopCat.Sheaf.OpenRestriction.freeHomAddEquiv V (I.cocomplex.X 1) (inr ≫ c₂)
  let w : CochainCocycle.Cocycle (sections I.cocomplex ⊤) 2 :=
    CochainCocycle.mkCocycle _ 2 (-y) (by rw [map_neg, hy, neg_zero])
  have hU : (sections I.cocomplex U).d 1 2 jU =
      -((restriction I.cocomplex (U := U) le_top).f 2 w.val) := by
    change TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (I.cocomplex.X 2)
        ((inl ≫ c₂) ≫ I.cocomplex.d 1 2) =
      -((I.cocomplex.X 2).obj.map (homOfLE le_top).op (-y))
    have e1 : (inl ≫ c₂) ≫ I.cocomplex.d 1 2 =
        freeMap.map (homOfLE le_top : U ⟶ ⊤) ≫ e ≫ c₃ := by
      rw [Category.assoc, ← hc₃, ← Category.assoc, hgU, ← Category.assoc]
      exact (congrArg (fun t => t ≫ c₃) (hthin _ _ _)).symm
    exact (congrArg _ e1).trans ((hnat _ _).trans
      ((neg_neg _).symm.trans (congrArg Neg.neg (map_neg _ _).symm)))
  have hV : (sections I.cocomplex V).d 1 2 jV =
      -((restriction I.cocomplex (U := V) le_top).f 2 w.val) := by
    change TopCat.Sheaf.OpenRestriction.freeHomAddEquiv V (I.cocomplex.X 2)
        ((inr ≫ c₂) ≫ I.cocomplex.d 1 2) =
      -((I.cocomplex.X 2).obj.map (homOfLE le_top).op (-y))
    have e1 : (inr ≫ c₂) ≫ I.cocomplex.d 1 2 =
        freeMap.map (homOfLE le_top : V ⟶ ⊤) ≫ e ≫ c₃ := by
      rw [Category.assoc, ← hc₃, ← Category.assoc, hgV, ← Category.assoc]
      exact (congrArg (fun t => t ≫ c₃) (hthin _ _ _)).symm
    exact (congrArg _ e1).trans ((hnat _ _).trans
      ((neg_neg _).symm.trans (congrArg Neg.neg (map_neg _ _).symm)))
  have hz' : (restriction I.cocomplex inf_le_left).f 1 jU -
      (restriction I.cocomplex inf_le_right).f 1 jV = z.1 := by
    change (I.cocomplex.X 1).obj.map (homOfLE inf_le_left).op jU -
      (I.cocomplex.X 1).obj.map (homOfLE inf_le_right).op jV = z.1
    rw [← hnat, ← hnat]
    exact (map_sub _ _ _).symm.trans ((congrArg _ (hf c₂).symm).trans ((congrArg _ hc₂).trans hzh_def))
  obtain ⟨hclosed, hMV⟩ := mayerVietorisBoundary_liftDifference I.cocomplex U V hUV hI w jU jV hU hV
  have hzc : CochainCocycle.mkCocycle (sections I.cocomplex (U ⊓ V)) 1
      ((restriction I.cocomplex inf_le_left).f 1 jU - (restriction I.cocomplex inf_le_right).f 1 jV)
      hclosed = z := Subtype.ext hz'
  have hR : transgressionBoundary I.cocomplex U V hUV hI (CochainCocycle.cocycleClass _ 1 z) =
      CochainCocycle.cocycleClass _ 2 w :=
    (congrArg Neg.neg ((congrArg (fun t => mayerVietorisBoundary I.cocomplex U V hUV hI
      (CochainCocycle.cocycleClass _ 1 t)) hzc).symm.trans hMV)).trans (neg_neg _)
  rw [hR]
  exact sectionsCohomologyEquiv_top_neg I _ h3 w rfl

/-- The sheaf-cohomology transgression of a two-open cover agrees with the section-level
transgression under `Hⁿ⁺¹(Γ(W, I)) ≃ Hⁿ⁺¹(W, F)`: both are computed from one lift of a cocycle on
`U ∩ V` to `U` and `V`, the first through the Yoneda product with the Mayer–Vietoris extension
class (`extClass_comp_extMk`, sign `+1` in this degree), the second through the connecting map of
sections. -/
theorem sheafTransgressionBoundary_sections {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X) (U V : Opens X) (hUV : U ⊔ V = ⊤) (I : InjectiveResolution F)
    (hI : ∀ n : ℕ, Injective (I.cocomplex.X n))
    (x : (sections I.cocomplex (U ⊓ V)).homology 1) :
    sheafTransgressionBoundary F U V hUV (sectionsCohomologyEquiv I (U ⊓ V) 0 x) =
    sectionsCohomologyEquiv I ⊤ 1 (transgressionBoundary I.cocomplex U V hUV hI x) := by
  obtain ⟨z, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 1 x
  let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X) := (Opens.mayerVietorisSquare U V).shortComplex
  have hS : S.ShortExact := (Opens.mayerVietorisSquare U V).shortComplex_shortExact
  have hI1 := hI 1
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  obtain ⟨zh, hzh_def⟩ : ∃ zh : S.X₁ ⟶ I.cocomplex.X 1,
      TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 1) zh = z.1 :=
    ⟨_, (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 1)).apply_symm_apply z.1⟩
  have hzh : zh ≫ I.cocomplex.d 1 2 = 0 := by
    apply (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 2)).injective
    exact (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality (U ⊓ V) _ _).trans
      (((congrArg _ hzh_def).trans z.2).trans
        (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 2)).map_zero.symm)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : S.X₂ ⟶ I.cocomplex.X 1, S.f ≫ c₂ = zh :=
    ⟨Injective.factorThru zh S.f, Injective.comp_factorThru _ _⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : S.X₃ ⟶ I.cocomplex.X 2, S.g ≫ c₃ = c₂ ≫ I.cocomplex.d 1 2 :=
    ⟨hS.exact.desc (c₂ ≫ I.cocomplex.d 1 2) (by rw [← Category.assoc, hc₂, hzh]),
      hS.exact.g_desc _ _⟩
  have hc₃' : c₃ ≫ I.cocomplex.d 2 3 = 0 := by
    rw [← cancel_epi S.g, ← Category.assoc, hc₃, Category.assoc, I.cocomplex.d_comp_d, comp_zero,
      comp_zero]
  have h3 : (((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
          presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} : Opens X ⥤
            TopCat.Sheaf AddCommGrpCat.{0} X)).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens X) ⟶ U ⊔ V) ≫ c₃) ≫ I.cocomplex.d 2 3 = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t) hc₃').trans comp_zero)
  have hx : (sectionsCohomologyEquiv I (U ⊓ V) 0 (CochainCocycle.cocycleClass _ 1 z) :
      Abelian.Ext S.X₁ F 1) = I.extMk zh 2 rfl hzh := by
    have hzh' : zh = (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (I.cocomplex.X 1)).symm z.1 :=
      ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) _).symm_apply_apply zh).symm.trans
        (congrArg _ hzh_def)
    subst hzh'
    exact sectionsCohomologyEquiv_cocycleClass I (U ⊓ V) 0 z
  exact ((congrArg (sheafTransgressionBoundary F U V hUV) hx).trans
    (sheafTransgressionBoundary_extMk F U V hUV I hS zh hzh c₂ hc₂ c₃ hc₃ hc₃' h3)).trans
    (transgressionBoundary_freeRepresentative F U V hUV I hI z zh hzh_def c₂ hc₂ c₃ hc₃ h3).symm

/-- An open subspace of a locally contractible space is locally contractible. -/
private theorem locallyContractibleSpace_opens {X : TopCat.{0}} (hLC : LocallyContractibleSpace X)
    (W : Opens X) : LocallyContractibleSpace W := by
  intro x N hN
  have hN' : Subtype.val '' N ∈ nhds (x : X) := W.isOpen.isOpenMap_subtype_val.image_mem_nhds hN
  obtain ⟨V', hV'N', hV', H⟩ := hLC x _ hN'
  refine ⟨(Subtype.val : W → X) ⁻¹' V', fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzy⟩ := hV'N' hy
    rwa [← Subtype.ext hzy]
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds hV'
  · have hmem : ∀ y : X, y ∈ Subtype.val '' N → y ∈ W := fun y hy => by
      obtain ⟨z, _, rfl⟩ := hy
      exact z.2
    let φ : C((Subtype.val : W → X) ⁻¹' V', V') :=
      ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have hψmem : ∀ y : (Subtype.val : W → X) '' N, (⟨y.1, hmem y.1 y.2⟩ : W) ∈ N := fun y => by
      obtain ⟨z, hz, hzy⟩ := y.2
      have : z = ⟨y.1, hmem y.1 y.2⟩ := Subtype.ext hzy
      rwa [← this]
    let ψ : C((Subtype.val : W → X) '' N, N) :=
      ⟨fun y => ⟨⟨y.1, hmem y.1 y.2⟩, hψmem y⟩,
        (continuous_subtype_val.subtype_mk (fun y => hmem y.1 y.2)).subtype_mk hψmem⟩
    have := (H.comp_right ψ).comp_left φ
    convert this using 1
    ext y
    rfl

/-- Positive-degree cohomology of the constant integral sheaf vanishes on a contractible open of a
locally contractible metrizable space. -/
private theorem integralSheaf_H'_subsingleton {X : TopCat.{0}} [MetrizableSpace X]
    (hLC : LocallyContractibleSpace X) (W : Opens X) [ContractibleSpace W] (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) (n + 1) W) := by
  have hLCW : LocallyContractibleSpace (TopCat.of W) := locallyContractibleSpace_opens hLC W
  have : LocallyPathConnectedSpace (TopCat.of W) :=
    Topology.locallyPathConnectedSpace_of_locallyContractible hLCW
  have : ContractibleSpace (TopCat.of W) := inferInstanceAs (ContractibleSpace W)
  have : MetrizableSpace (TopCat.of W) := Topology.IsEmbedding.subtypeVal.metrizableSpace
  have hC := TopCat.SingularCochainSheaf.constantSheafCohomology_succ_subsingleton_of_contractible
    (TopCat.of W) (AddCommGrpCat.of (ULift.{0} ℤ)) hLCW n
  have := TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom_isIso
    (TopCat.Sheaf.OpenRestriction.inclusion W) (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding W)
    (AddCommGrpCat.of (ULift.{0} ℤ))
  let e : TopCat.ConstantSheaf.sheaf (TopCat.of W) (AddCommGrpCat.of (ULift.{0} ℤ)) ≅
      (TopCat.Sheaf.OpenRestriction.restriction W).obj (TopCat.ConstantSheaf.integralSheaf X) :=
    asIso (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom
      (TopCat.Sheaf.OpenRestriction.inclusion W) (TopCat.Sheaf.OpenRestriction.inclusion_isOpenEmbedding W)
      (AddCommGrpCat.of (ULift.{0} ℤ)))
  have hR : Subsingleton (TopCat.Sheaf.OpenRestriction.restrictedCohomologyGroup W
      (TopCat.ConstantSheaf.integralSheaf X) (n + 1)) :=
    ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of W)) (n + 1)).mapIso
      e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp hC
  exact (TopCat.Sheaf.OpenRestriction.cohomologyEquiv W _ (n + 1)).toEquiv.subsingleton_congr.mpr hR

/-- The Mayer–Vietoris connecting map `H¹(U ∩ V, F) → H²(U ∪ V, F)` is bijective when `H¹` and
`H²` of `F` vanish on `U` and on `V`. -/
private theorem mayerVietoris_δ_bijective {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (U V : Opens X) (h1U : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 1 U))
    (h1V : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 1 V))
    (h2U : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 2 U))
    (h2V : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 2 V)) :
    Function.Bijective ((Opens.mayerVietorisSquare U V).δ F 1 2 rfl).hom := by
  let S := Opens.mayerVietorisSquare U V
  have : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 1 S.X₂) := h1U
  have : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 1 S.X₃) := h1V
  have : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 2 S.X₂) := h2U
  have : Subsingleton (CategoryTheory.Sheaf.H'.{0} F 2 S.X₃) := h2V
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hexact := (S.sequence_exact F 1 2 rfl).exact 1 (by decide)
    rw [ShortComplex.ab_exact_iff] at hexact
    obtain ⟨y, hy⟩ := hexact x hx
    let e := (AddCommGrpCat.biprodIsoProd (F.H' 1 S.X₂) (F.H' 1 S.X₃)).addCommGroupIsoToAddEquiv
    have hsub : Subsingleton _ := e.toEquiv.subsingleton_congr.mpr inferInstance
    exact hy.symm.trans ((congrArg _ (hsub.elim y 0)).trans (map_zero _))
  · intro x
    have hexact := (S.sequence_exact F 1 2 rfl).exact 2 (by decide)
    rw [ShortComplex.ab_exact_iff] at hexact
    let e := (AddCommGrpCat.biprodIsoProd (F.H' 2 S.X₂) (F.H' 2 S.X₃)).addCommGroupIsoToAddEquiv
    have hsub : Subsingleton _ := e.toEquiv.subsingleton_congr.mpr inferInstance
    exact hexact x (hsub.elim _ _)

/-- **The sphere boundary.** If a locally contractible space `X ≅ S²` is covered by two contractible
opens `U`, `V`, then the transgression `H¹(U ∩ V, ℤ) → H²(X, ℤ)` is bijective: by Mayer–Vietoris,
since `H¹` and `H²` vanish on `U` and `V`. -/
theorem sphereBoundary_bijective {X : TopCat.{0}} [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (hLC : LocallyContractibleSpace X)
    (hS : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    [ContractibleSpace U] [ContractibleSpace V] :
    Function.Bijective (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf X) U V hUV) := by
  have : MetrizableSpace X := hS.isEmbedding.metrizableSpace
  have hδ := mayerVietoris_δ_bijective (TopCat.ConstantSheaf.integralSheaf X) U V
    (integralSheaf_H'_subsingleton hLC U 0) (integralSheaf_H'_subsingleton hLC V 0)
    (integralSheaf_H'_subsingleton hLC U 1) (integralSheaf_H'_subsingleton hLC V 1)
  have hmap : Function.Bijective
      (((TopCat.ConstantSheaf.integralSheaf X).cohomologyPresheaf 2).map
        (eqToHom (congrArg op hUV))).hom :=
    ConcreteCategory.bijective_of_isIso _
  exact hmap.comp ((neg_bijective).comp hδ)


/-- The orientation coordinate `H²(X, ℤ) ≃ ℤ` of a sphere covered by two contractible opens,
normalised by a generator `θ` of `H¹(U ∩ V, ℤ)`: the inverse of the transgression followed by the
coordinate of `θ`. -/
def sphereOrientationCoordinate {X : TopCat.{0}} [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (hLC : LocallyContractibleSpace X)
    (hS : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    [ContractibleSpace U] [ContractibleSpace V]
    (θ : ℤ ≃+ CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) 1 (U ⊓ V)) :
    CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) 2 ⊤ ≃+ ℤ :=
  (AddEquiv.ofBijective (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf X) U V hUV)
    (sphereBoundary_bijective hLC hS U V hUV)).symm.trans θ.symm

/-- The transgression of the chosen generator has orientation coordinate `1`. -/
theorem sphereOrientationCoordinate_primitive {X : TopCat.{0}} [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (hLC : LocallyContractibleSpace X)
    (hS : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    [ContractibleSpace U] [ContractibleSpace V]
    (θ : ℤ ≃+ CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) 1 (U ⊓ V)) :
    sphereOrientationCoordinate hLC hS U V hUV θ
      (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf X) U V hUV (θ 1)) = 1 := by
  change θ.symm ((AddEquiv.ofBijective _ (sphereBoundary_bijective hLC hS U V hUV)).symm
    (AddEquiv.ofBijective _ (sphereBoundary_bijective hLC hS U V hUV) (θ 1))) = 1
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end CategoryTheory.CochainComplex.MappingFibre
