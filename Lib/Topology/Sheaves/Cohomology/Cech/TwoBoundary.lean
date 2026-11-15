/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.DerivedCategory.Ext.CochainTransgressionHomology
public import Lib.Topology.Sheaves.Cohomology.Cech.Ext
public import Lib.Topology.Sheaves.Cohomology.Cech.FullNormalization
public import Lib.Topology.Sheaves.Cohomology.Cech.TotalBoundary
public import Lib.Topology.Sheaves.ConstantPushforward.GlobalSections
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The Čech two-boundary and the Ext transgression

For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact Hausdorff
space, the composite of the two Čech connecting maps `Ȟ⁰(H) → Ȟ¹(ker) → Ȟ²(F)` is carried by the
Čech-to-Ext comparison to the composite of the two Ext connecting maps applied to the degree-zero
comparison.

The comparison morphism commutes with connecting maps by its delta-functor structure; the
remaining point is that the boundary of the Ext long exact sequence obtained from the
right-derived functors of `Hom(P, -)` is the Yoneda product with the extension class of the short
exact sequence, without sign. This is proved on a compatible triple of injective resolutions
`I_A → I_B → I_C` with degreewise split rows, with sections `s` and retractions `r`. An Ext class
represented by a cocycle `f : P → I_C^n` lifts to the mapping cone of `I_A → I_B` by the cochain
with components `-r d s f` and `s f`; the third morphism of the mapping-cone triangle carries this
lift to the cocycle `r d s f`. The boundary of the Hom complexes sends the class of `f` to the
class of the same cocycle `r d s f`.

## Main results

* `CategoryTheory.Abelian.extConnecting_apply`: the native Ext boundary is the Yoneda product
  with the extension class.
* `TopologicalSpace.OpenCover.SetOpenCover.twoBoundary_compare`: the Čech two-boundary maps to the
  Ext transgression.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §1.3, §2.4 and §3.4
  (connecting maps and Yoneda extension classes).
* [A. Grothendieck, *Sur quelques points d'algèbre homologique*][grothendieck57], §2
  (universal delta-functors).
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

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

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact
Hausdorff space, the Čech-to-Ext comparison in degree two of the composite of the two Čech
connecting maps of the resolution is the two-step Ext transgression of the degree-zero
comparison. -/
theorem twoBoundary_compare {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X))
    (x : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{u}) R.complex.X₃.presheaf 0) :
    (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 2).app R.F) (TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1 (TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 x)) =
      CategoryTheory.Abelian.ExtTransgression.TwoStepResolution.connectingTwo.{u,u,u+1} R
        (TopCat.ConstantSheaf.integralSheaf X)
        (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 0).app R.complex.X₃ x) := by
  have e1 := ConcreteCategory.congr_hom ((cechCohomologyToExt X).comm R.first_shortExact 1)
    (connectingHom R.second_shortExact 0 x)
  have e0 := ConcreteCategory.congr_hom ((cechCohomologyToExt X).comm R.second_shortExact 0) x
  refine e1.trans
    ((congrArg (CategoryTheory.Abelian.extConnecting _ R.first_shortExact 1) e0).trans ?_)
  refine (CategoryTheory.Abelian.extConnecting_apply _ R.first_shortExact 1 _).trans ?_
  refine (congrArg (fun y => CategoryTheory.Abelian.Ext.comp y R.first_shortExact.extClass rfl)
    (CategoryTheory.Abelian.extConnecting_apply _ R.second_shortExact 0 _)).trans ?_
  rfl

end TopologicalSpace.OpenCover.SetOpenCover

/-! ## The two-lift obstruction map -/

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- For a two-step resolution `0 → F → X₁ → X₂ → H → 0` of abelian sheaves on a paracompact
Hausdorff space, the two-lift obstruction map `Ȟ⁰(H) → Ȟ²(F)`: the composite of the Čech
connecting maps of `0 → B → X₂ → H → 0` and of `0 → F → X₁ → B → 0`, where `B` is the kernel of
`X₂ → H`. -/
def refinedLift {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X)) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology R.complex.X₃.presheaf 0 ⟶
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomology R.F.presheaf 2 :=
  TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 ≫
    TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1

/-- The two-lift obstruction map is the composite of the two Čech connecting maps. -/
theorem refinedLift_eq_two_boundaries {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X)) :
    refinedLift R = TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.second_shortExact 0 ≫
      TopologicalSpace.OpenCover.SetOpenCover.connectingHom R.first_shortExact 1 :=
  rfl

/-- The Čech-to-Ext comparison in degree two of the two-lift obstruction map is the two-step Ext
transgression of the degree-zero comparison. -/
theorem refinedLift_compare {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{u} X))
    (x : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{u}) R.complex.X₃.presheaf 0) :
    (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 2).app R.F) (refinedLift R x) =
      CategoryTheory.Abelian.ExtTransgression.TwoStepResolution.connectingTwo.{u,u,u+1} R
        (TopCat.ConstantSheaf.integralSheaf X)
        (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt X).app 0).app R.complex.X₃ x) :=
  twoBoundary_compare R x

/-- For a complex `K` of abelian sheaves, the two-lift obstruction map
`Ȟ⁰(H^{q+1}K) → Ȟ²(H^qK)` of the canonical four-term sequence
`0 → H^qK → K^q/B^qK → Z^{q+1}K → H^{q+1}K → 0`. -/
def homologyRefinedLift {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{u} X) ℤ) (q : ℤ) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (K.homology (q + 1)).presheaf 0 ⟶
      TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (K.homology q).presheaf 2 :=
  refinedLift (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolutionInt K q)

end TopologicalSpace.OpenCover.SetOpenCover

namespace TopologicalSpace.OpenCover.FullCech

section ClassToRefined

variable {X : TopCat.{0}}

/-- The projection of full cochains to normalized cochains commutes with the differentials. -/
theorem toOrdered_differential_apply (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.differential P U.family a ((toOrdered P U).f a z) =
      (toOrdered P U).f (a + 1) (differential U.family P a z) :=
  ConcreteCategory.congr_hom (evaluate_differential P U a) z

/-- The projection of full cochains to normalized cochains commutes with change of
coefficients. -/
theorem toOrdered_coefficientMap_apply {P Q : TopCat.Presheaf AddCommGrpCat.{0} X} (η : P ⟶ Q)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a) :
    OrderedCech.coefficientMapDegree η U.family a ((toOrdered P U).f a z) =
      (toOrdered Q U).f a (coefficientMap U.family η a z) := by
  apply (Limits.Concrete.productEquiv
    (fun σ : OrderedSimplex U.Index a => Q.obj (op (σ.intersection U.family)))).injective
  funext σ
  simp only [Limits.Concrete.productEquiv_apply_apply]
  change OrderedCech.π Q U.family a σ _ = OrderedCech.π Q U.family a σ _
  rw [toOrdered_component]
  refine (ConcreteCategory.congr_hom (OrderedCech.coefficientMapDegree_π η U.family a σ)
    ((toOrdered P U).f a z)).trans ?_
  change η.app _ (OrderedCech.π P U.family a σ ((toOrdered P U).f a z)) = _
  rw [toOrdered_component]
  rfl

/-- The projection of a full cocycle is a normalized cocycle. -/
theorem toOrdered_isCocycle (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    (toOrdered P U).f a z ∈ AddMonoidHom.ker (OrderedCech.differential P U.family a).hom := by
  rw [AddMonoidHom.mem_ker]
  refine (toOrdered_differential_apply P U a z).trans ?_
  rw [hz]
  exact map_zero _

/-- The class in the refinement limit of a full cocycle is the class of its projection to the
normalized complex. -/
theorem classToRefined_eq (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) (z : cochains U.family P a)
    (hz : differential U.family P a z = 0) :
    classToRefined P U a z hz =
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
        (TopologicalSpace.OpenCover.SetOpenCover.cocycleClass P U a
          ⟨(toOrdered P U).f a z, toOrdered_isCocycle P U a z hz⟩) := by
  unfold classToRefined
  congr 1
  change CohomologyLongExact.cohomologyHom (toOrdered P U) a _ = _
  rw [CochainCocycle.cohomologyHom_cocycleClass]
  rfl

/-- The class in the refinement limit of a full cocycle depends only on the cochain. -/
theorem classToRefined_congr (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (a : ℕ) {z z' : cochains U.family P a}
    (h : z = z') (hz : differential U.family P a z = 0) (hz' : differential U.family P a z' = 0) :
    classToRefined P U a z hz = classToRefined P U a z' hz' := by
  subst h
  rfl

/-- Pulling a full cocycle back along a refinement does not change its class in the refinement
limit. -/
theorem classToRefined_refine (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    {U V : TopologicalSpace.OpenCover.SetOpenCover X}
    (ρ : TopologicalSpace.OpenCover.Refinement V.family U.family) (a : ℕ)
    (z : cochains U.family P a) (hz : differential U.family P a z = 0)
    (hz' : differential V.family P a (refine ρ P a z) = 0) :
    classToRefined P V a (refine ρ P a z) hz' = classToRefined P U a z hz := by
  unfold classToRefined
  have e1 : CochainCocycle.cocycleClass (complex P V) a
      (CochainCocycle.mkCocycle (complex P V) a (refine ρ P a z) (by rw [complex_d]; exact hz')) =
      HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a
        (CochainCocycle.cocycleClass (complex P U) a
          (CochainCocycle.mkCocycle (complex P U) a z (by rw [complex_d]; exact hz))) := by
    change _ = CohomologyLongExact.cohomologyHom (coefficientRefinementMap P ρ) a _
    rw [CochainCocycle.cohomologyHom_cocycleClass]
    rfl
  have key : ∀ y : (complex P U).homology a,
      TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V
          (HomologicalComplex.homologyMap (toOrdered P V) a
            (HomologicalComplex.homologyMap (coefficientRefinementMap P ρ) a y)) =
        TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a U
          (HomologicalComplex.homologyMap (toOrdered P U) a y) := by
    intro y
    have e2 := ConcreteCategory.congr_hom (toOrdered_refinement_homology P ρ a) y
    have e3 := ConcreteCategory.congr_hom
      (TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_comp_toCechCohomology
        P a (show U ≤ V from ⟨ρ⟩)) (HomologicalComplex.homologyMap (toOrdered P U) a y)
    rw [TopologicalSpace.OpenCover.SetOpenCover.normalizedCechCohomologyMap_eq P _ ρ a] at e3
    exact (congrArg (TopologicalSpace.OpenCover.SetOpenCover.toCechCohomology P a V) e2).trans e3
  rw [e1]
  exact key _

end ClassToRefined

end TopologicalSpace.OpenCover.FullCech

namespace TopologicalSpace.OpenCover.SetOpenCover

/-- A refined two-lift representative for a two-step resolution `0 → F → X₁ → X₂ → H → 0`: a
set-valued cover `U` with a full Čech `0`-cochain `z` in `X₂`, a `1`-cochain `h` in `X₁` and a
`2`-cochain `w` in `F` such that `f h = δ z`, `ι w = δ h`, the image of `z` in `H` is a cocycle and
`w` is a cocycle. -/
def TwoLiftRepresentative {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) : Type :=
  Σ U : TopologicalSpace.OpenCover.SetOpenCover X,
    { zhw : TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₂.presheaf 0 ×
        TopologicalSpace.OpenCover.FullCech.cochains U.family R.complex.X₁.presheaf 1 ×
        TopologicalSpace.OpenCover.FullCech.cochains U.family R.F.presheaf 2 //
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.f.hom 1 zhw.2.1 =
        TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₂.presheaf 0 zhw.1 ∧
      TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.ι.hom 2 zhw.2.2 =
        TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₁.presheaf 1 zhw.2.1 ∧
      TopologicalSpace.OpenCover.FullCech.differential U.family R.complex.X₃.presheaf 0
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U.family R.complex.g.hom 0 zhw.1) = 0 ∧
      TopologicalSpace.OpenCover.FullCech.differential U.family R.F.presheaf 2 zhw.2.2 = 0 }

/-- The class in `Ȟ⁰(H)` of the image of the first lift of a two-lift representative. -/
def twoLiftSource {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (r : TwoLiftRepresentative R) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) R.complex.X₃.presheaf 0 :=
  TopologicalSpace.OpenCover.FullCech.classToRefined R.complex.X₃.presheaf r.1 0
    (TopologicalSpace.OpenCover.FullCech.coefficientMap r.1.family R.complex.g.hom 0 r.2.val.1)
    r.2.property.2.2.1

/-- The class in `Ȟ²(F)` of the final cocycle of a two-lift representative. -/
def twoLiftObstruction {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (r : TwoLiftRepresentative R) :
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) R.F.presheaf 2 :=
  TopologicalSpace.OpenCover.FullCech.classToRefined R.F.presheaf r.1 2 r.2.val.2.2
    r.2.property.2.2.2

section TwoLift

open TopologicalSpace.OpenCover.FullCech

variable {X : TopCat.{0}}
  (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
    (C := TopCat.Sheaf AddCommGrpCat.{0} X))

/-- The first middle arrow factors through the boundary object, on underlying presheaves. -/
private theorem toBoundary_hom_comp_kernelι_hom :
    R.toBoundary.hom ≫ (kernel.ι R.complex.g).hom = R.complex.f.hom :=
  congrArg (fun φ => φ.hom) R.toBoundary_ι

/-- Change of coefficients along `X₁ → B → X₂` is change of coefficients along `X₁ → X₂`. -/
private theorem coefficientMap_kernelι_toBoundary {U : TopologicalSpace.OpenCover.SetOpenCover X}
    {a : ℕ} (h : cochains U.family R.complex.X₁.presheaf a) :
    coefficientMap U.family (kernel.ι R.complex.g).hom a
        (coefficientMap U.family R.toBoundary.hom a h) =
      coefficientMap U.family R.complex.f.hom a h := by
  rw [← coefficientMap_comp, toBoundary_hom_comp_kernelι_hom]

/-- Pullback along the identity refinement is the identity on normalized cochains. -/
private theorem refinementMapDegree_refl_apply (P : TopCat.Presheaf AddCommGrpCat.{0} X)
    (U : TopologicalSpace.OpenCover.SetOpenCover X) (q : ℕ)
    (x : OrderedCech.object (A := AddCommGrpCat.{0}) P U.family q) :
    OrderedCech.refinementMapDegree P (Refinement.refl U.family) q x = x := by
  have h := congrArg (fun k => k.f q) (OrderedCech.refinementMap_refl P U.family)
  exact ConcreteCategory.congr_hom h x

/-- Every full Čech `0`-cocycle with values in `H` is, after refinement, the source of a refined
two-lift representative. -/
private theorem exists_twoLiftRepresentative [ParacompactSpace X] [T2Space X]
    (U : TopologicalSpace.OpenCover.SetOpenCover X)
    (c : cochains U.family R.complex.X₃.presheaf 0)
    (hc : differential U.family R.complex.X₃.presheaf 0 c = 0) :
    ∃ r : TwoLiftRepresentative R,
      twoLiftSource R r = classToRefined R.complex.X₃.presheaf U 0 c hc := by
  obtain ⟨V, ρ, z, hz⟩ := exists_refinement_coefficientMap_eq R.complex.g U 0 c
  change coefficientMap V.family R.complex.g.hom 0 z = refine ρ R.complex.X₃.presheaf 0 c at hz
  have hc₁ : differential V.family R.complex.X₃.presheaf 0
      (refine ρ R.complex.X₃.presheaf 0 c) = 0 :=
    (DFunLike.congr_fun (refine_differential ρ R.complex.X₃.presheaf 0) c).symm.trans
      ((congrArg (refine ρ R.complex.X₃.presheaf 1) hc).trans (map_zero _))
  have hgdz : coefficientMap V.family R.complex.g.hom 1
      (differential V.family R.complex.X₂.presheaf 0 z) = 0 :=
    (coefficientMap_differential V.family R.complex.g.hom 0 z).trans
      ((congrArg (differential V.family R.complex.X₃.presheaf 0) hz).trans hc₁)
  choose k hk using fun j => exists_sections_eq_of_shortExact R.second_shortExact _
    (differential V.family R.complex.X₂.presheaf 0 z j) (congrFun hgdz j)
  have : Epi R.toBoundary := R.first_shortExact.epi_g
  obtain ⟨V', ρ', h, hh⟩ := exists_refinement_coefficientMap_eq R.toBoundary V 1 k
  change coefficientMap V'.family R.toBoundary.hom 1 h = refine ρ' (kernel R.complex.g).presheaf 1 k
    at hh
  have hk' : coefficientMap V.family (kernel.ι R.complex.g).hom 1 k =
      differential V.family R.complex.X₂.presheaf 0 z := funext hk
  let z' := refine ρ' R.complex.X₂.presheaf 0 z
  have hfh : coefficientMap V'.family R.complex.f.hom 1 h =
      differential V'.family R.complex.X₂.presheaf 0 z' :=
    (coefficientMap_kernelι_toBoundary R h).symm.trans
      ((congrArg (coefficientMap V'.family (kernel.ι R.complex.g).hom 1) hh).trans
        ((DFunLike.congr_fun (refine_coefficientMap ρ' (kernel R.complex.g).presheaf 1
          R.complex.X₂.presheaf (kernel.ι R.complex.g).hom) k).symm.trans
          ((congrArg (refine ρ' R.complex.X₂.presheaf 1) hk').trans
            (DFunLike.congr_fun (refine_differential ρ' R.complex.X₂.presheaf 0) z))))
  have htb₀ : coefficientMap V'.family (kernel.ι R.complex.g).hom 2
      (coefficientMap V'.family R.toBoundary.hom 2
        (differential V'.family R.complex.X₁.presheaf 1 h)) = 0 :=
    (coefficientMap_kernelι_toBoundary R _).trans
      ((coefficientMap_differential V'.family R.complex.f.hom 1 h).trans
        ((congrArg (differential V'.family R.complex.X₂.presheaf 1) hfh).trans
          (differential_differential _ _ 0 z')))
  have htb : coefficientMap V'.family R.toBoundary.hom 2
      (differential V'.family R.complex.X₁.presheaf 1 h) = 0 := by
    funext j
    apply sections_injective_of_shortExact R.second_shortExact
    exact (congrFun htb₀ j).trans (map_zero _).symm
  choose w hw using fun j => exists_sections_eq_of_shortExact R.first_shortExact _
    (differential V'.family R.complex.X₁.presheaf 1 h j) (congrFun htb j)
  have hιw : coefficientMap V'.family R.ι.hom 2 w =
      differential V'.family R.complex.X₁.presheaf 1 h := funext hw
  have hdw₀ : coefficientMap V'.family R.ι.hom 3 (differential V'.family R.F.presheaf 2 w) = 0 :=
    (coefficientMap_differential V'.family R.ι.hom 2 w).trans
      ((congrArg (differential V'.family R.complex.X₁.presheaf 2) hιw).trans
        (differential_differential _ _ 1 h))
  have hdw : differential V'.family R.F.presheaf 2 w = 0 := by
    funext j
    apply sections_injective_of_shortExact R.first_shortExact
    exact (congrFun hdw₀ j).trans (map_zero _).symm
  have hgz' : coefficientMap V'.family R.complex.g.hom 0 z' =
      refine ρ' R.complex.X₃.presheaf 0 (refine ρ R.complex.X₃.presheaf 0 c) :=
    (DFunLike.congr_fun (refine_coefficientMap ρ' R.complex.X₂.presheaf 0
      R.complex.X₃.presheaf R.complex.g.hom) z).symm.trans
      (congrArg (refine ρ' R.complex.X₃.presheaf 0) hz)
  have hc₂ : differential V'.family R.complex.X₃.presheaf 0
      (refine ρ' R.complex.X₃.presheaf 0 (refine ρ R.complex.X₃.presheaf 0 c)) = 0 :=
    (DFunLike.congr_fun (refine_differential ρ' R.complex.X₃.presheaf 0)
      (refine ρ R.complex.X₃.presheaf 0 c)).symm.trans
      ((congrArg (refine ρ' R.complex.X₃.presheaf 1) hc₁).trans (map_zero _))
  have hgz'c : differential V'.family R.complex.X₃.presheaf 0
      (coefficientMap V'.family R.complex.g.hom 0 z') = 0 :=
    (congrArg (differential V'.family R.complex.X₃.presheaf 0) hgz').trans hc₂
  refine ⟨⟨V', ⟨(z', h, w), hfh, hιw, hgz'c, hdw⟩⟩, ?_⟩
  exact (classToRefined_congr R.complex.X₃.presheaf V' 0 hgz' hgz'c hc₂).trans
    ((classToRefined_refine R.complex.X₃.presheaf ρ' 0 _ hc₁ hc₂).trans
      (classToRefined_refine R.complex.X₃.presheaf ρ 0 c hc hc₁))

/-- On a paracompact Hausdorff space every class of `Ȟ⁰(H)` is the source of a refined two-lift
representative. -/
theorem twoLiftSource_surjective {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) [ParacompactSpace X] [T2Space X] :
    Function.Surjective (twoLiftSource R) := by
  intro x
  obtain ⟨U, c, rfl⟩ := cechCohomology_exists_cocycle_rep R.complex.X₃.presheaf 0 x
  let c' : cochains U.family R.complex.X₃.presheaf 0 :=
    (fromOrdered R.complex.X₃.presheaf U).f 0 c.1
  have hc' : differential U.family R.complex.X₃.presheaf 0 c' = 0 :=
    (ConcreteCategory.congr_hom (fromOrderedDegree_differential R.complex.X₃.presheaf U 0) c.1).trans
      ((congrArg (fun y => fromOrderedDegree R.complex.X₃.presheaf U 1 y)
        (AddMonoidHom.mem_ker.1 c.2)).trans (map_zero _))
  obtain ⟨r, hr⟩ := exists_twoLiftRepresentative R U c' hc'
  refine ⟨r, hr.trans ((classToRefined_eq _ U 0 c' hc').trans ?_)⟩
  congr 2
  apply Subtype.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f 0) (fromOrdered_toOrdered R.complex.X₃.presheaf U)) c.1

/-- The class of the final cocycle of a refined two-lift representative is the two-lift
obstruction of the class of its first lift: the two lifts are lift--differentiate--descend
presentations of the two Čech connecting maps. -/
theorem twoLiftObstruction_eq_refinedLift {X : TopCat.{0}} (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution
      (C := TopCat.Sheaf AddCommGrpCat.{0} X)) [ParacompactSpace X] [T2Space X]
    (r : TwoLiftRepresentative R) : twoLiftObstruction R r = refinedLift R (twoLiftSource R r) := by
  obtain ⟨U, ⟨⟨z, h, w⟩, hfh, hιw, hgz, hdw⟩⟩ := r
  change classToRefined R.F.presheaf U 2 w hdw =
    (connectingHom R.second_shortExact 0 ≫ connectingHom R.first_shortExact 1)
      (classToRefined R.complex.X₃.presheaf U 0 (coefficientMap U.family R.complex.g.hom 0 z) hgz)
  let kh := coefficientMap U.family R.toBoundary.hom 1 h
  have hkh₀ : coefficientMap U.family (kernel.ι R.complex.g).hom 2
      (differential U.family (kernel R.complex.g).presheaf 1 kh) = 0 :=
    (coefficientMap_differential U.family (kernel.ι R.complex.g).hom 1 kh).trans
      ((congrArg (differential U.family R.complex.X₂.presheaf 1)
        ((coefficientMap_kernelι_toBoundary R h).trans hfh)).trans
        (differential_differential _ _ 0 z))
  have hkh : differential U.family (kernel R.complex.g).presheaf 1 kh = 0 := by
    funext j
    apply sections_injective_of_shortExact R.second_shortExact
    exact (congrFun hkh₀ j).trans (map_zero _).symm
  let P₂ : BoundaryPresentation R.second U 0
      ⟨(toOrdered R.complex.X₃.presheaf U).f 0 (coefficientMap U.family R.complex.g.hom 0 z),
        toOrdered_isCocycle _ U 0 _ hgz⟩ :=
    { cover := U
      refinement := Refinement.refl U.family
      lift := (toOrdered R.complex.X₂.presheaf U).f 0 z
      descended := (toOrdered (kernel R.complex.g).presheaf U).f 1 kh
      lift_eq := (toOrdered_coefficientMap_apply R.complex.g.hom U 0 z).trans
        (refinementMapDegree_refl_apply _ U 0 _).symm
      descended_eq := (toOrdered_coefficientMap_apply (kernel.ι R.complex.g).hom U 1 kh).trans
        ((congrArg (fun y => (toOrdered R.complex.X₂.presheaf U).f 1 y)
          ((coefficientMap_kernelι_toBoundary R h).trans hfh)).trans
          (toOrdered_differential_apply _ U 0 z).symm) }
  let P₁ : BoundaryPresentation R.first U 1
      ⟨(toOrdered (kernel R.complex.g).presheaf U).f 1 kh,
        toOrdered_isCocycle _ U 1 _ hkh⟩ :=
    { cover := U
      refinement := Refinement.refl U.family
      lift := (toOrdered R.complex.X₁.presheaf U).f 1 h
      descended := (toOrdered R.F.presheaf U).f 2 w
      lift_eq := (toOrdered_coefficientMap_apply R.toBoundary.hom U 1 h).trans
        (refinementMapDegree_refl_apply _ U 1 _).symm
      descended_eq := (toOrdered_coefficientMap_apply R.ι.hom U 2 w).trans
        ((congrArg (fun y => (toOrdered R.complex.X₁.presheaf U).f 2 y) hιw).trans
          (toOrdered_differential_apply _ U 1 h).symm) }
  have e₂ := connectingHom_cocycleClass_eq_cechClass R.second_shortExact U 0 _ P₂
  have e₁ := connectingHom_cocycleClass_eq_cechClass R.first_shortExact U 1 _ P₁
  refine (classToRefined_eq _ U 2 w hdw).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun y => (connectingHom R.second_shortExact 0 ≫ connectingHom R.first_shortExact 1) y)
    (classToRefined_eq _ U 0 _ hgz)).symm
  exact ((congrArg (connectingHom R.first_shortExact 1) e₂).trans e₁).symm

end TwoLift

end TopologicalSpace.OpenCover.SetOpenCover
