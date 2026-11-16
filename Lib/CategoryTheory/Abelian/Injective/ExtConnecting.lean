/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Abelian.Injective.Ext
public import Lib.CategoryTheory.Abelian.Injective.CompatibleResolution
public import Lib.Algebra.Homology.DerivedCategory.Ext.CochainTransgressionHomology
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Lib.CategoryTheory.Abelian.Injective.ExtZeroHom

/-!
# The Ext boundary is the Yoneda product with the extension class

The boundary of the Ext long exact sequence obtained from the right-derived functors of
`Hom(P, -)` is the Yoneda product with the extension class of the short exact sequence, without
sign. This is proved on a compatible triple of injective resolutions `I_A → I_B → I_C` with
degreewise split rows, with sections `s` and retractions `r`. An Ext class represented by a
cocycle `f : P → I_C^n` lifts to the mapping cone of `I_A → I_B` by the cochain with components
`-r d s f` and `s f`; the third morphism of the mapping-cone triangle carries this lift to the
cocycle `r d s f`. The boundary of the Hom complexes sends the class of `f` to the class of the
same cocycle `r d s f`.

## Main results

* `CategoryTheory.Abelian.extConnecting_apply`: the native Ext boundary is the Yoneda product
  with the extension class.
* `CategoryTheory.InjectiveResolution.extClass_comp_extMk`: the Yoneda product of an extension
  class with the class of a cocycle in an injective resolution is computed by lifting the cocycle
  and differentiating, with the sign `(-1)^{m+1}`.
* `CategoryTheory.InjectiveResolution.mk₀_comp_augmentation_extClass`: the Yoneda product of
  `y : P ⟶ Z¹J` with the extension class of the augmentation `0 → A → J⁰ → Z¹J → 0` is minus the
  class of the cocycle `P ⟶ Z¹J ⟶ J¹`.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §1.3, §2.4 and §3.4
  (connecting maps and Yoneda extension classes).
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

section Helpers
open Category Pretriangulated CochainComplex HomComplex Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace CochainComplex.mappingCone

/-- For a morphism `φ : F ⟶ G` and a cocycle `K ⟶ cone(φ)[n]` lifted from a cocycle `α` of
degree `m = n + 1` with values in `F` and a cochain `β` with values in `G`, composing with the
third morphism `cone(φ) ⟶ F[1]` of the mapping-cone triangle gives the cocycle `-α`. -/
theorem shiftedHom_comp_triangle_mor₃ {F G K : CochainComplex C ℤ} (φ : F ⟶ G) {n m : ℤ}
    (hnm : 1 + n = m) (α : Cocycle K F m) (β : Cochain K G n) (h : n + 1 = m)
    (eq : δ n m β + α.1.comp (Cochain.ofHom φ) (add_zero m) = 0) :
    ShiftedHom.comp (a := n) (b := 1)
        (Cocycle.equivHomShift.symm (liftCocycle φ α β h eq))
        (triangle φ).mor₃ hnm =
      Cocycle.equivHomShift.symm (-α) := by
  ext p
  simp only [ShiftedHom.comp, Cocycle.equivHomShift_symm_apply, HomologicalComplex.comp_f,
    Cocycle.homOf_f, shiftFunctorAdd'_inv_app_f', triangle, Triangle.mk_mor₃,
    Cocycle.rightShift_coe]
  rw [Cochain.rightShift_v _ n 0 (zero_add n) p p (add_zero p) (p + n) rfl,
    Cochain.rightShift_v _ m 0 (zero_add m) p p (add_zero p) (p + m) rfl]
  erw [shiftFunctor_map_f']
  rw [Cocycle.homOf_f, Cocycle.rightShift_coe,
    Cochain.rightShift_v _ 1 0 (zero_add 1) (p + n) (p + n) (add_zero _) (p + m) (by omega)]
  simp [HomologicalComplex.XIsoOfEq, CochainComplex.shiftFunctorObjXIso]
  have key := liftCochain_v_fst_v φ α.1 β h p (p + n) (p + m) rfl (by omega)
  erw [Category.comp_id, Category.comp_id, Preadditive.neg_comp, Preadditive.neg_comp,
    Preadditive.comp_neg, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, key]
  rfl

/-- For a short complex `S` of cochain complexes, a cocycle `K ⟶ cone(S.f)[n]` lifted from a
cochain `β` with values in `S.X₂` maps under `cone(S.f) ⟶ S.X₃` to the cocycle `β ∘ S.g`. -/
theorem equivHomShift_symm_liftCocycle_comp_descShortComplex (S : ShortComplex (CochainComplex C ℤ))
    {K : CochainComplex C ℤ} {n m : ℤ} (α : Cocycle K S.X₁ m) (β : Cochain K S.X₂ n)
    (h : n + 1 = m) (eq : δ n m β + α.1.comp (Cochain.ofHom S.f) (add_zero m) = 0)
    (cf : Cocycle K S.X₃ n) (hβ : β.comp (Cochain.ofHom S.g) (add_zero n) = cf.1) :
    Cocycle.equivHomShift.symm (liftCocycle S.f α β h eq) ≫ (descShortComplex S)⟦n⟧' =
      Cocycle.equivHomShift.symm cf := by
  rw [← Cocycle.equivHomShift_symm_postcomp]
  congr 1
  ext1
  simp [Cocycle.postcomp, descShortComplex, hβ]

end CochainComplex.mappingCone

namespace DerivedCategory

variable [HasDerivedCategory.{w} C]

/-- Let `S` be a short exact sequence of cochain complexes. If a cochain `β : K ⟶ S.X₂` of
degree `n` maps to the cocycle `cf` in `S.X₃` and its differential is the image of the cocycle
`ca : K ⟶ S.X₁` of degree `n + 1`, then in the derived category the connecting morphism of the
triangle of `S` sends the class of `cf` to the class of `ca`, without sign. -/
theorem shiftedHom_map_comp_triangleOfSESδ {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) {K : CochainComplex C ℤ} {n m : ℤ} (hnm : 1 + n = m)
    (cf : Cocycle K S.X₃ n) (ca : Cocycle K S.X₁ m) (β : Cochain K S.X₂ n)
    (h₁ : β.comp (Cochain.ofHom S.g) (add_zero n) = cf.1)
    (h₂ : δ n m β = ca.1.comp (Cochain.ofHom S.f) (add_zero m)) :
    (ShiftedHom.map (Cocycle.equivHomShift.symm cf) Q).comp (triangleOfSESδ hS) hnm =
      ShiftedHom.map (Cocycle.equivHomShift.symm ca) Q := by
  have := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have h : n + 1 = m := by omega
  have eq : δ n m β + (-ca).1.comp (Cochain.ofHom S.f) (add_zero m) = 0 := by
    rw [h₂]; simp
  let L := CochainComplex.mappingCone.liftCocycle S.f (-ca) β h eq
  have hc : (Cocycle.equivHomShift.symm cf : ShiftedHom K S.X₃ n) =
      ShiftedHom.comp (a := n) (b := 0) (Cocycle.equivHomShift.symm L)
        (ShiftedHom.mk₀ 0 rfl (CochainComplex.mappingCone.descShortComplex S)) (zero_add n) := by
    rw [ShiftedHom.comp_mk₀]
    exact (CochainComplex.mappingCone.equivHomShift_symm_liftCocycle_comp_descShortComplex
      S (-ca) β h eq cf h₁).symm
  let μ : ShiftedHom (CochainComplex.mappingCone S.f) S.X₁ (1 : ℤ) :=
    (CochainComplex.mappingCone.triangle S.f).mor₃
  have ht : triangleOfSESδ hS = (ShiftedHom.mk₀ (0 : ℤ) rfl
      (inv (Q.map (CochainComplex.mappingCone.descShortComplex S)))).comp
      (μ.map Q) (add_zero 1) := by
    rw [triangleOfSESδ]
    erw [ShiftedHom.mk₀_comp]
    rfl
  have hL : ShiftedHom.comp (a := n) (Cocycle.equivHomShift.symm L) μ hnm =
      Cocycle.equivHomShift.symm ca := by
    have := CochainComplex.mappingCone.shiftedHom_comp_triangle_mor₃ S.f hnm (-ca) β h eq
    rw [neg_neg] at this
    exact this
  rw [hc, ht, ShiftedHom.map_comp, ShiftedHom.map_mk₀,
    ShiftedHom.comp_assoc _ _ _ (zero_add n) (add_zero 1) (by omega),
    ShiftedHom.mk₀_comp_mk₀_assoc, IsIso.hom_inv_id, ShiftedHom.mk₀_id_comp,
    ← ShiftedHom.map_comp, hL]

end DerivedCategory

namespace CategoryTheory.InjectiveResolution

/-- The integer-indexed extensions of a degreewise short exact sequence of injective
resolutions form a short exact sequence of cochain complexes. -/
theorem shortExact_hom' {A B D : C} {f₁ : A ⟶ B} {g₁ : B ⟶ D}
    {IA : InjectiveResolution A} {IB : InjectiveResolution B} {IC : InjectiveResolution D}
    (φj : IA.Hom IB f₁) (φq : IB.Hom IC g₁) (z : φj.hom ≫ φq.hom = 0)
    (he : ∀ i, ((ShortComplex.mk φj.hom φq.hom z).map
      (HomologicalComplex.eval C (.up ℕ) i)).ShortExact) :
    (ShortComplex.mk φj.hom' φq.hom' (by
      change HomologicalComplex.extendMap _ _ ≫ HomologicalComplex.extendMap _ _ = 0
      rw [← HomologicalComplex.extendMap_comp, z,
        HomologicalComplex.extendMap_zero]; rfl)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ (fun p => ?_)
  by_cases hp : 0 ≤ p
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    refine ShortComplex.shortExact_of_iso ?_ (he k)
    refine ShortComplex.isoMk (IA.cochainComplexXIso _ k rfl).symm
      (IB.cochainComplexXIso _ k rfl).symm (IC.cochainComplexXIso _ k rfl).symm ?_ ?_
    · simp only [ShortComplex.map_f, HomologicalComplex.eval_map, Iso.symm_hom,
        Hom.hom'_f φj (k : ℤ) k rfl]
      exact Iso.inv_hom_id_assoc _ _
    · simp only [ShortComplex.map_g, HomologicalComplex.eval_map, Iso.symm_hom,
        Hom.hom'_f φq (k : ℤ) k rfl]
      exact Iso.inv_hom_id_assoc _ _
  · have h1 := CochainComplex.isZero_of_isStrictlyGE IA.cochainComplex 0 p (by omega)
    have h2 := CochainComplex.isZero_of_isStrictlyGE IB.cochainComplex 0 p (by omega)
    have h3 := CochainComplex.isZero_of_isStrictlyGE IC.cochainComplex 0 p (by omega)
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ h2
        mono_f := h1.mono _
        epi_g := h3.epi _ }

variable [HasExt.{w} C]

/-- Let `I_A → I_B → I_C` be a degreewise short exact sequence of injective resolutions of a
short exact sequence `S`, and let `s` be a section of `I_B^n → I_C^n`. For a cocycle
`f : P → I_C^n` and `a : P → I_A^{n+1}` with `j a = d s f`, the Yoneda product of the class of `f`
with the extension class of `S` is the class of `a`. -/
theorem extMk_comp_extClass {S : ShortComplex C} (hS : S.ShortExact)
    {IA : InjectiveResolution S.X₁} {IB : InjectiveResolution S.X₂}
    {IC : InjectiveResolution S.X₃}
    (φj : IA.Hom IB S.f) (φq : IB.Hom IC S.g) (z : φj.hom ≫ φq.hom = 0)
    (he : ∀ i, ((ShortComplex.mk φj.hom φq.hom z).map
      (HomologicalComplex.eval C (.up ℕ) i)).ShortExact)
    {P : C} {n : ℕ} (s : IC.cocomplex.X n ⟶ IB.cocomplex.X n) (hs : s ≫ φq.hom.f n = 𝟙 _)
    (f : P ⟶ IC.cocomplex.X n) (hf : f ≫ IC.cocomplex.d n (n + 1) = 0)
    (a : P ⟶ IA.cocomplex.X (n + 1)) (ha : a ≫ φj.hom.f (n + 1) = f ≫ s ≫ IB.cocomplex.d n (n + 1))
    (ha' : a ≫ IA.cocomplex.d (n + 1) (n + 2) = 0) :
    (IC.extMk f (n + 1) rfl hf).comp hS.extClass (rfl : n + 1 = n + 1) =
      IA.extMk a (n + 2) rfl ha' := by
  have := HasDerivedCategory.standard C
  let I : ShortComplex (CochainComplex C ℤ) := ShortComplex.mk φj.hom' φq.hom' (by
      change HomologicalComplex.extendMap _ _ ≫ HomologicalComplex.extendMap _ _ = 0
      rw [← HomologicalComplex.extendMap_comp, z,
        HomologicalComplex.extendMap_zero]; rfl)
  have hI : I.ShortExact := shortExact_hom' φj φq z he
  have hS₀ := hS.map_of_exact (HomologicalComplex.single C (ComplexShape.up ℤ) 0)
  let ψ : S.map (HomologicalComplex.single C (ComplexShape.up ℤ) 0) ⟶ I :=
    { τ₁ := IA.ι'
      τ₂ := IB.ι'
      τ₃ := IC.ι'
      comm₁₂ := Hom.ι'_comp_hom' φj
      comm₂₃ := Hom.ι'_comp_hom' φq }
  have hnat := DerivedCategory.triangleOfSESδ_naturality hS₀ hI ψ
  have key : (ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map IC.ι') ≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app S.X₃)).comp hS.singleδ (add_zero 1) =
      ShiftedHom.comp (a := (1 : ℤ)) (DerivedCategory.triangleOfSESδ hI) (ShiftedHom.mk₀ (0 : ℤ) rfl
        (inv (DerivedCategory.Q.map IA.ι') ≫
          (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app S.X₁)) (zero_add 1) := by
    rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀]
    simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_inv, NatTrans.id_app,
      ShortComplex.ShortExact.singleδ, Functor.mapIso_hom, Functor.mapIso_inv,
      SingleFunctors.evaluation_map, DerivedCategory.singleFunctorsPostcompQIso_hom_hom,
      DerivedCategory.singleFunctorsPostcompQIso_inv_hom]
    erw [comp_id, id_comp, Functor.map_id, comp_id, comp_id]
    change inv (DerivedCategory.Q.map IC.ι') ≫ DerivedCategory.triangleOfSESδ hS₀ =
      DerivedCategory.triangleOfSESδ hI ≫ (inv (DerivedCategory.Q.map IA.ι'))⟦(1 : ℤ)⟧'
    have : IsIso (DerivedCategory.Q.map ψ.τ₁) :=
      inferInstanceAs (IsIso (DerivedCategory.Q.map IA.ι'))
    have h' : DerivedCategory.triangleOfSESδ hS₀ = DerivedCategory.Q.map ψ.τ₃ ≫
        DerivedCategory.triangleOfSESδ hI ≫ (inv (DerivedCategory.Q.map ψ.τ₁))⟦(1 : ℤ)⟧' := by
      rw [← reassoc_of% hnat, ← Functor.map_comp, IsIso.hom_inv_id, Functor.map_id, comp_id]
    exact (IsIso.inv_comp_eq _).2 h'
  have hfC : (f ≫ (IC.cochainComplexXIso n n rfl).inv) ≫
      IC.cochainComplex.d (n : ℤ) ((n + 1 : ℕ) : ℤ) = 0 := by
    rw [cochainComplex_d _ _ _ n (n + 1) rfl rfl]
    simp [reassoc_of% hf]
  have haA : (a ≫ (IA.cochainComplexXIso (n + 1 : ℕ) (n + 1) rfl).inv) ≫
      IA.cochainComplex.d ((n + 1 : ℕ) : ℤ) ((n + 2 : ℕ) : ℤ) = 0 := by
    rw [cochainComplex_d _ _ _ (n + 1) (n + 2) rfl rfl]
    simp [reassoc_of% ha']
  let β : Cochain ((singleFunctor C 0).obj P) IB.cochainComplex (n : ℤ) :=
    Cochain.fromSingleMk (f ≫ s ≫ (IB.cochainComplexXIso n n rfl).inv) (zero_add _)
  have h₁ : β.comp (Cochain.ofHom I.g) (add_zero _) =
      (Cocycle.fromSingleMk (f ≫ (IC.cochainComplexXIso n n rfl).inv) (zero_add _)
        ((n + 1 : ℕ) : ℤ) (by omega) hfC).1 := by
    rw [Cocycle.fromSingleMk_coe, ← Cochain.fromSingleMk_postcomp]
    congr 1
    change (f ≫ s ≫ (IB.cochainComplexXIso n n rfl).inv) ≫ φq.hom'.f n = _
    rw [Hom.hom'_f φq n n rfl]
    simp only [assoc]
    erw [Iso.inv_hom_id_assoc, reassoc_of% hs]
  have h₂ : δ (n : ℤ) ((n + 1 : ℕ) : ℤ) β =
      (Cocycle.fromSingleMk (a ≫ (IA.cochainComplexXIso (n + 1 : ℕ) (n + 1) rfl).inv) (zero_add _)
        ((n + 2 : ℕ) : ℤ) (by omega) haA).1.comp
        (Cochain.ofHom I.f) (add_zero _) := by
    rw [Cochain.δ_fromSingleMk _ _ _ ((n + 1 : ℕ) : ℤ) (by omega), Cocycle.fromSingleMk_coe,
      ← Cochain.fromSingleMk_postcomp]
    congr 1
    change _ = (a ≫ (IA.cochainComplexXIso (n + 1 : ℕ) (n + 1) rfl).inv) ≫ φj.hom'.f _
    rw [Hom.hom'_f φj _ (n + 1) rfl, cochainComplex_d _ _ _ n (n + 1) rfl rfl]
    simp only [assoc]
    erw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, reassoc_of% ha]
  have hcone := DerivedCategory.shiftedHom_map_comp_triangleOfSESδ hI (by omega) _ _ β h₁ h₂
  have hM : ((ShiftedHom.map (Cocycle.equivHomShift.symm
      (Cocycle.fromSingleMk (f ≫ (IC.cochainComplexXIso n n rfl).inv) (zero_add _)
        ((n + 1 : ℕ) : ℤ) (by omega) hfC)) DerivedCategory.Q).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map IC.ι') ≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app S.X₃)) (zero_add _)).comp
        hS.singleδ (show (1 : ℤ) + n = ((n + 1 : ℕ) : ℤ) by omega) =
      (ShiftedHom.map (Cocycle.equivHomShift.symm
      (Cocycle.fromSingleMk (a ≫ (IA.cochainComplexXIso (n + 1 : ℕ) (n + 1) rfl).inv) (zero_add _)
        ((n + 2 : ℕ) : ℤ) (by omega) haA)) DerivedCategory.Q).comp
      (ShiftedHom.mk₀ (0 : ℤ) rfl (inv (DerivedCategory.Q.map IA.ι') ≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).inv.app S.X₁)) (zero_add _) := by
    rw [ShiftedHom.comp_assoc _ _ _ (zero_add (n : ℤ)) (add_zero 1) (by omega), key,
      ← ShiftedHom.comp_assoc _ _ _ (show (1 : ℤ) + n = ((n + 1 : ℕ) : ℤ) by omega) (zero_add 1)
        (show (0 : ℤ) + 1 + n = ((n + 1 : ℕ) : ℤ) by omega), hcone]
  ext
  rw [Ext.comp_hom, extMk_hom, extMk_hom, ShortComplex.ShortExact.extClass_hom,
    ShiftedHom.comp_assoc _ _ _ _ _ (by omega), hM]
  all_goals omega

end CategoryTheory.InjectiveResolution

end Helpers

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

/-! ## The augmentation of an injective resolution -/

section Augmentation

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The augmentation `A ⟶ J⁰ ⟶ Z¹J` of an injective resolution, as a short complex. -/
abbrev augmentationComplex {A : C} (J : InjectiveResolution A) : ShortComplex C :=
  ShortComplex.mk ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 A).inv ≫ J.ι.f 0)
    (J.cocomplex.toCycles 0 1)
    (by rw [← cancel_mono (J.cocomplex.iCycles 1), Category.assoc, Category.assoc,
      HomologicalComplex.toCycles_i, J.ι_f_zero_comp_complex_d, Limits.comp_zero, Limits.zero_comp])

omit [HasExt C] in
theorem augmentationComplex_shortExact {A : C} (J : InjectiveResolution A) :
    J.augmentationComplex.ShortExact where
  exact := by
    let T := ShortComplex.mk (J.ι.f 0) (J.cocomplex.d 0 1) (J.ι_f_zero_comp_complex_d)
    let φ : J.augmentationComplex ⟶ T :=
      { τ₁ := (HomologicalComplex.singleObjXSelf (.up ℕ) 0 A).inv
        τ₂ := 𝟙 _
        τ₃ := J.cocomplex.iCycles 1
        comm₁₂ := by simp [T]
        comm₂₃ := by simp [T] }
    have : Epi φ.τ₁ := inferInstanceAs (Epi (HomologicalComplex.singleObjXSelf (.up ℕ) 0 A).inv)
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (J.cocomplex.iCycles 1))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr J.exact₀
  mono_f := inferInstance
  epi_g := by
    have h : (J.cocomplex.sc' 0 1 2).Exact := J.exact_succ 0
    have e := J.cocomplex.toCycles_cyclesIsoSc'_hom 0 1 2 (by simp) (by simp)
    have h' : Epi (J.cocomplex.toCycles 0 1 ≫ (J.cocomplex.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom) := by
      rw [e]; exact h.epi_toCycles
    exact (epi_comp_iff_of_isIso _ _).mp h'

/-- The Yoneda product of `y : P ⟶ Z¹J` with the extension class of `0 → A → J⁰ → Z¹J → 0` is
minus the class of the cocycle `P ⟶ Z¹J ⟶ J¹`. -/
theorem mk₀_comp_augmentation_extClass {A P : C} (J : InjectiveResolution A)
    (y : P ⟶ J.cocomplex.cycles 1) :
    (Abelian.Ext.mk₀ y).comp J.augmentationComplex_shortExact.extClass (zero_add 1) =
      -J.extMk (y ≫ J.cocomplex.iCycles 1) 2 rfl (by simp) := by
  have hA := extClass_comp_extMk J.augmentationComplex_shortExact J 0
    ((HomologicalComplex.singleObjXSelf (.up ℕ) 0 A).inv ≫ J.ι.f 0)
    (by rw [Category.assoc, J.ι_f_zero_comp_complex_d, Limits.comp_zero]) (𝟙 _) (Category.comp_id _)
    (J.cocomplex.iCycles 1) (by simp) (by simp) (-1) rfl
  rw [extMk_augmentation_eq_mk₀_id, Abelian.Ext.comp_mk₀_id] at hA
  rw [hA, mk₀_comp_extMk, neg_extMk]
  congr 1
  simp

/-- Cocycles differing by a coboundary have the same class. -/
theorem extMk_eq_of_eq_add_d {P A : C} (R : InjectiveResolution A) {n : ℕ}
    (f f' : P ⟶ R.cocomplex.X (n + 1)) (g : P ⟶ R.cocomplex.X n)
    (hfg : f' = f + g ≫ R.cocomplex.d n (n + 1)) (m : ℕ) (hm : n + 1 + 1 = m)
    (hf : f ≫ R.cocomplex.d (n + 1) m = 0) (hf' : f' ≫ R.cocomplex.d (n + 1) m = 0) :
    R.extMk f' m hm hf' = R.extMk f m hm hf := by
  subst hfg
  rw [← sub_eq_zero, sub_extMk, extMk_eq_zero_iff _ _ _ _ _ n rfl]
  exact ⟨g, by rw [add_sub_cancel_left]⟩

end CategoryTheory.InjectiveResolution

end Augmentation

namespace CategoryTheory.Abelian

open Category

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

local instance instHasExtTwoBoundary : HasExt.{v} C := hasExt_of_enoughInjectives.{v, v, u} C

/-- The identity functor, regarded as the forgetful functor of abelian groups. -/
@[reducible] private def selfForget : HasForget₂ AddCommGrpCat.{v} AddCommGrpCat.{v} where
  forget₂ := 𝟭 _
  forget_comp := rfl

attribute [local instance] selfForget

private theorem selfForget_additive : (forget₂ AddCommGrpCat.{v} AddCommGrpCat.{v}).Additive :=
  inferInstanceAs (𝟭 AddCommGrpCat.{v}).Additive

attribute [local instance] selfForget_additive

private theorem selfForget_preservesHomology :
    (forget₂ AddCommGrpCat.{v} AddCommGrpCat.{v}).PreservesHomology :=
  inferInstanceAs (𝟭 AddCommGrpCat.{v}).PreservesHomology

attribute [local instance] selfForget_preservesHomology

/-- The boundary of the native Ext long exact sequence of a short exact sequence `S`, from
`Extⁿ(P, S.X₃)` to `Extⁿ⁺¹(P, S.X₁)`, is the Yoneda product with the extension class of `S`. -/
theorem extConnecting_apply (P : C) {S : ShortComplex C} (hS : S.ShortExact) (n : ℕ)
    (x : Ext.{v} P S.X₃ n) :
    extConnecting P hS n x = x.comp hS.extClass rfl := by
  obtain ⟨T,h0,L,R,eA,eB,eC,rA,rB,rC,hT,hL,hR,hB,hel,her,hrl,hrr,hA,hB',hC,
    sqA,sqB,sqC,IA,IB,IC,hIA,hIB,hIC,ha,hb,hc⟩ :=
      InjectiveResolution.exists_recursive_injective_presentations S hS
  obtain ⟨j,q,z,haj,haq,hj,hq,hse,hs⟩ :=
    InjectiveResolution.strict_sequence_of_recursive_presentations S hS
      T h0 L R eA eB eC rA rB rC hel her hrl hrr sqA sqB sqC
      IA IB IC hIA hIB hIC ha hb hc
  have he := fun n => (hs n).1
  let sp := fun n =>
    letI : Injective (((ShortComplex.mk j q z).map
      (HomologicalComplex.eval C (.up ℕ) n)).X₁) :=
      inferInstanceAs (Injective (IA.cocomplex.X n))
    (he n).splittingOfInjective
  have hM := HomologicalComplex.shortExact_of_degreewise_shortExact
    ((ShortComplex.mk j q z).map
      ((preadditiveCoyoneda.obj (op P)).mapHomologicalComplex (.up ℕ)))
    (fun n => ((sp n).map (preadditiveCoyoneda.obj (op P))).shortExact)
  obtain ⟨f, hf, rfl⟩ := IC.extMk_surjective x (n + 1) rfl
  let φj : IA.Hom IB S.f := ⟨j, by simpa using HomologicalComplex.congr_hom haj 0⟩
  let φq : IB.Hom IC S.g := ⟨q, by simpa using HomologicalComplex.congr_hom haq 0⟩
  let s : IC.cocomplex.X n ⟶ IB.cocomplex.X n := (sp n).s
  have hsq : s ≫ q.f n = 𝟙 _ := (sp n).s_g
  let r : IB.cocomplex.X (n + 1) ⟶ IA.cocomplex.X (n + 1) := (sp (n + 1)).r
  let t : IC.cocomplex.X (n + 1) ⟶ IB.cocomplex.X (n + 1) := (sp (n + 1)).s
  have hrj : r ≫ j.f (n + 1) = 𝟙 _ - q.f (n + 1) ≫ t := by
    exact eq_sub_of_add_eq (sp (n + 1)).id
  let a : P ⟶ IA.cocomplex.X (n + 1) := f ≫ s ≫ IB.cocomplex.d n (n + 1) ≫ r
  have ha1 : a ≫ j.f (n + 1) = f ≫ s ≫ IB.cocomplex.d n (n + 1) := by
    have hq0 : f ≫ s ≫ IB.cocomplex.d n (n + 1) ≫ q.f (n + 1) = 0 := by
      rw [← q.comm, reassoc_of% hsq, hf]
    simp only [a, assoc, hrj, Preadditive.comp_sub, comp_id, reassoc_of% hq0, zero_comp,
      sub_zero]
  have ha2 : a ≫ IA.cocomplex.d (n + 1) (n + 2) = 0 := by
    have : Mono (j.f (n + 2)) := (he (n + 2)).mono_f
    rw [← cancel_mono (j.f (n + 2)), assoc, ← j.comm, reassoc_of% ha1]
    simp
  rw [InjectiveResolution.extMk_comp_extClass hS φj φq z he s hsq f hf a ha1 ha2,
    extConnecting_eq P hS n IA IB IC j q z haj haq he hM]
  let F := preadditiveCoyoneda.obj (op P)
  let KC := (F.mapHomologicalComplex (.up ℕ)).obj IC.cocomplex
  let KA := (F.mapHomologicalComplex (.up ℕ)).obj IA.cocomplex
  have h1 := InjectiveResolution.extHomologyIso_hom_extMk P IC n f hf
  have h2 := InjectiveResolution.extHomologyIso_hom_extMk P IA (n + 1) a ha2
  have hδ := hM.δ_apply n (n + 1) rfl (f : P ⟶ IC.cocomplex.X n) (by exact hf)
    (f ≫ s : P ⟶ IB.cocomplex.X n) (by
      change (f ≫ s) ≫ q.f n = f
      rw [assoc, hsq, comp_id])
    (a : P ⟶ IA.cocomplex.X (n + 1)) (by
      change a ≫ j.f (n + 1) = (f ≫ s) ≫ IB.cocomplex.d n (n + 1)
      rw [ha1, assoc]) (n + 2) (by simp)
  have e3 : KC.cyclesMk (C := AddCommGrpCat.{v}) (f : P ⟶ IC.cocomplex.X n) (n + 1) (by simp)
      (by exact hf) = (KC.sc n).abCyclesIso.inv ⟨f, by
        change f ≫ IC.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0
        rw [CochainComplex.next]
        exact hf⟩ := by
    apply (AddCommGrpCat.mono_iff_injective (KC.iCycles n)).mp inferInstance
    refine (HomologicalComplex.i_cyclesMk KC (C := AddCommGrpCat.{v}) _ _ _ _).trans ?_
    erw [ShortComplex.abCyclesIso_inv_apply_iCycles]
  have e1 : KA.cyclesMk (C := AddCommGrpCat.{v}) (a : P ⟶ IA.cocomplex.X (n + 1)) (n + 2)
      (by simp) (by exact ha2) = (KA.sc (n + 1)).abCyclesIso.inv ⟨a, by
        change a ≫ IA.cocomplex.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) = 0
        rw [CochainComplex.next]
        exact ha2⟩ := by
    apply (AddCommGrpCat.mono_iff_injective (KA.iCycles (n + 1))).mp inferInstance
    refine (HomologicalComplex.i_cyclesMk KA (C := AddCommGrpCat.{v}) _ _ _ _).trans ?_
    erw [ShortComplex.abCyclesIso_inv_apply_iCycles]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h1,
    ← (InjectiveResolution.extHomologyIso P IA (n + 1)).hom_inv_id_apply
      (IA.extMk a (n + 2) rfl ha2),
    h2]
  congr 1
  exact (congrArg (fun y => hM.δ n (n + 1) rfl (KC.homologyπ n y)) e3.symm).trans
    (hδ.trans (congrArg (fun y => KA.homologyπ (n + 1) y) e1))

end CategoryTheory.Abelian
