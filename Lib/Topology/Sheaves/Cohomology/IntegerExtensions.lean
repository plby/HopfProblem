/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.TwoOpenParabolicData
public import Lib.Topology.Sheaves.OpenRestriction.StalkUnit
public import Lib.Topology.Sheaves.OpenRestrictionStalk
public import Lib.Topology.Sheaves.OpenEmbeddingCohomology
public import Lib.Algebra.Homology.DerivedCategory.Ext.AcyclicResolutionH1
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Extensions of the integral constant sheaf

A degree-one cohomology class `ξ ∈ H¹(X, F) = Ext¹(ℤ_X, F)` is represented by an extension
`0 → F → A → ℤ_X → 0`: embed `F` into an injective sheaf `I`, write `ξ` as the connecting image
of a map `ℤ_X → I / F`, and pull the extension back along it (Hilton–Stammbach, *A Course in
Homological Algebra*, III.2; Hartshorne, *Algebraic Geometry*, III.6).  Over an open `V` the
class of the restricted extension vanishes exactly when `1 ∈ ℤ(V)` lifts to a section of `A`
over `V`, by the exact sequence `Hom(ℤ, A) → Hom(ℤ, ℤ) → Ext¹(ℤ, F)`; a global lift splits the
extension.  Since the projection is an epimorphism of sheaves, `1` lifts near every point.

For an open `U` and a sheaf `L` on `U`, restriction to `U` is exact, carries the direct image
`j_*L` back to `L` by the counit, and carries `ℤ_X` to `ℤ_U`; an extension of `j_*L` therefore
restricts to an extension of `L`, whose class is the restricted class.

## Main definitions

* `TopCat.Sheaf.Parabolic.IntegerExtension`: an extension `0 → F → A → ℤ_X → 0` and its class.
* `TopCat.Sheaf.Parabolic.IntegerExtension.Lift`: a lift of `1` over an open.
* `TopCat.Sheaf.Parabolic.RestrictedIntegerExtension`: the restriction of an extension of `j_*L`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-- An extension `0 → F → A → ℤ_X → 0` of the integral constant sheaf by `F`. -/
structure IntegerExtension {X : TopCat.{0}}
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) where
  middle : TopCat.Sheaf AddCommGrpCat.{0} X
  injection : F ⟶ middle
  projection : middle ⟶ TopCat.ConstantSheaf.integralSheaf X
  zero : injection ≫ projection = 0
  exact : (ShortComplex.mk injection projection zero).ShortExact

/-- The class in `H¹(X, F) = Ext¹(ℤ_X, F)` of an extension. -/
def IntegerExtension.class {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) : CategoryTheory.Sheaf.H.{0} F 1 := E.exact.extClass

/-- The constant section `1` of the integral constant sheaf over an open. -/
def integerOne {X : TopCat.{0}} (V : Opens X) :
    Sections (TopCat.ConstantSheaf.integralSheaf X) V :=
  (TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).app (op V) (ULift.up 1)

/-- A lift of `1` over `V` to the middle term of an extension. -/
structure IntegerExtension.Lift {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (V : Opens X) where
  value : Sections E.middle V
  projection_eq : E.projection.hom.app (op V) value = integerOne V

/-- The direct image `j_*L` of a sheaf on an open `U` under the inclusion `j : U → X`. -/
abbrev directImage {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U)).obj L

/-- The counit `(j_*L)|_U ⟶ L` of restriction and direct image. -/
def restrictionCounit {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :
    (restriction U).obj (directImage U L) ⟶ L :=
  (pullbackRestrictionIso U).inv.app (directImage U L) ≫
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (inclusion U)).counit.app L

/-- The restriction to `U` of an extension of `j_*L`: an extension of `L` with identifications
of its three terms with the restricted terms, compatible with both maps and with `1`. -/
structure RestrictedIntegerExtension {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (E : IntegerExtension (directImage U L)) where
  extension : IntegerExtension L
  middleIso : extension.middle ≅ (restriction U).obj E.middle
  kernelIso : (restriction U).obj (directImage U L) ≅ L
  kernelIso_hom : kernelIso.hom = restrictionCounit U L
  injection_eq : extension.injection ≫ middleIso.hom =
    kernelIso.inv ≫ (restriction U).map E.injection
  quotientIso : (restriction U).obj (TopCat.ConstantSheaf.integralSheaf X) ≅
    TopCat.ConstantSheaf.integralSheaf (TopCat.of U)
  quotient_one : ∀ W : Opens U, quotientIso.hom.hom.app (op W)
    (integerOne (X := X) ((openImage U).obj W)) = integerOne (X := TopCat.of U) W
  projection_eq : extension.projection =
    middleIso.hom ≫ (restriction U).map E.projection ≫ quotientIso.hom

/-! ### Representatives, lifts and splittings -/

/-- The pullback `0 → S.X₁ → S.X₂ ×_{S.X₃} Z → Z` of a short complex along `φ : Z ⟶ S.X₃`. -/
private abbrev pullbackComplex {C : Type*} [Category C] [Abelian C]
    (S : ShortComplex C) {Z : C} (φ : Z ⟶ S.X₃) : ShortComplex C :=
  ShortComplex.mk (pullback.lift S.f (0 : S.X₁ ⟶ Z) (by rw [S.zero, zero_comp]))
    (pullback.snd S.g φ) (by rw [pullback.lift_snd])

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a short exact sequence along a map into its quotient is short exact. -/
private theorem pullback_shortExact {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) {Z : C} (φ : Z ⟶ S.X₃) :
    (pullbackComplex S φ).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hmono : Mono (pullbackComplex S φ).f := by
    have : Mono ((pullbackComplex S φ).f ≫ pullback.fst S.g φ) := by
      change Mono (pullback.lift S.f (0 : S.X₁ ⟶ Z) _ ≫ pullback.fst S.g φ)
      rw [pullback.lift_fst]; infer_instance
    exact mono_of_mono _ (pullback.fst S.g φ)
  have hepi : Epi (pullbackComplex S φ).g := by
    change Epi (pullback.snd S.g φ); infer_instance
  refine { exact := ?_, mono_f := hmono, epi_g := hepi }
  apply ShortComplex.exact_of_f_is_kernel
  refine KernelFork.IsLimit.ofι _ _
    (fun {W} h hh => hS.exact.lift (h ≫ pullback.fst S.g φ) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change h ≫ pullback.snd S.g φ = 0 at hh
      rw [hh, zero_comp]))
    (fun {W} h hh => ?_) (fun {W} h hh m hm => ?_)
  · apply pullback.hom_ext
    · change (hS.exact.lift _ _ ≫ pullback.lift S.f 0 _) ≫ pullback.fst S.g φ = _
      rw [Category.assoc, pullback.lift_fst, ShortComplex.Exact.lift_f]
    · change (hS.exact.lift _ _ ≫ pullback.lift S.f 0 _) ≫ pullback.snd S.g φ = _
      rw [Category.assoc, pullback.lift_snd, comp_zero]
      exact hh.symm
  · apply (cancel_mono S.f).1
    rw [ShortComplex.Exact.lift_f, ← hm]
    simp [pullbackComplex]

set_option backward.isDefEq.respectTransparency false in
/-- Every degree-one class is the class of an extension of the integral constant sheaf. -/
theorem IntegerExtension.exists_class {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (ξ : CategoryTheory.Sheaf.H.{0} F 1) : ∃ E : IntegerExtension F, E.class = ξ := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have : Subsingleton (Abelian.Ext (TopCat.ConstantSheaf.integralSheaf X) S.X₂ (0 + 1)) :=
    Abelian.Ext.subsingleton_of_injective _ _ 0
  obtain ⟨φ', hφ'⟩ := Abelian.Ext.connecting_surjective
    (TopCat.ConstantSheaf.integralSheaf X) hS 0 ξ
  let φ := Abelian.Ext.homEquiv₀ φ'
  have hP := pullback_shortExact hS φ
  refine ⟨⟨_, _, _, _, hP⟩, ?_⟩
  change hP.extClass = ξ
  let ψ : pullbackComplex S φ ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := pullback.fst S.g φ
      τ₃ := φ
      comm₁₂ := by simp [pullbackComplex]
      comm₂₃ := pullback.condition }
  have hnat := ShortComplex.ShortExact.extClass_naturality hP hS ψ
  rw [show ψ.τ₁ = 𝟙 _ from rfl, Abelian.Ext.comp_mk₀_id] at hnat
  rw [hnat, ← hφ']
  exact congrArg (fun y => Abelian.Ext.comp y hS.extClass (zero_add 1))
    (Abelian.Ext.mk₀_homEquiv₀_apply φ')

/-- A retraction of the injection makes the class of an extension vanish. -/
theorem IntegerExtension.class_eq_zero_of_retraction {X : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (r : E.middle ⟶ F) (hr : E.injection ≫ r = 𝟙 F) : E.class = 0 := by
  change E.exact.extClass = 0
  have h1 := E.exact.extClass_comp
  calc E.exact.extClass = E.exact.extClass.comp (Abelian.Ext.mk₀ (𝟙 F)) (add_zero 1) :=
        (Abelian.Ext.comp_mk₀_id _).symm
    _ = (E.exact.extClass.comp (Abelian.Ext.mk₀ E.injection) (add_zero 1)).comp
          (Abelian.Ext.mk₀ r) (add_zero 1) := by
        rw [← hr, ← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.comp_assoc_of_third_deg_zero]
    _ = 0 := by
        change (E.exact.extClass.comp (Abelian.Ext.mk₀
          (ShortComplex.mk E.injection E.projection E.zero).f) (add_zero 1)).comp _ _ = 0
        rw [h1, Abelian.Ext.zero_comp]

/-- An extension with vanishing class has a global lift of `1`. -/
theorem IntegerExtension.lift_of_class_eq_zero {X : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (h : E.class = 0) : Nonempty (E.Lift ⊤) := by
  obtain ⟨x₂, hx₂⟩ := Abelian.Ext.covariant_sequence_exact₃
    (TopCat.ConstantSheaf.integralSheaf X) E.exact (Abelian.Ext.mk₀ (𝟙 _)) (zero_add 1)
    (by rw [Abelian.Ext.mk₀_id_comp]; exact h)
  obtain ⟨φ, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x₂
  change (Abelian.Ext.mk₀ φ).comp (Abelian.Ext.mk₀ E.projection) (zero_add 0) = _ at hx₂
  rw [Abelian.Ext.mk₀_comp_mk₀] at hx₂
  have hφ : φ ≫ E.projection = 𝟙 _ := (Abelian.Ext.mk₀_bijective _ _).1 hx₂
  refine ⟨⟨TopCat.ConstantSheaf.integralHomGlobalEquiv X E.middle φ, ?_⟩⟩
  rw [← TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality, hφ,
    TopCat.ConstantSheaf.integralHomGlobalEquiv_id]
  rfl

/-- A global lift of `1` splits an extension: the injection has a retraction. -/
theorem integerExtension_retraction_of_lift {X : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (t : E.Lift ⊤) : ∃ r : E.middle ⟶ F, E.injection ≫ r = 𝟙 F := by
  let φ := (TopCat.ConstantSheaf.integralHomGlobalEquiv X E.middle).symm t.value
  have hφ : φ ≫ E.projection = 𝟙 _ := by
    apply (TopCat.ConstantSheaf.integralHomGlobalEquiv X _).injective
    rw [TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality, AddEquiv.apply_symm_apply,
      t.projection_eq, TopCat.ConstantSheaf.integralHomGlobalEquiv_id]
    rfl
  let sp := ShortComplex.Splitting.ofExactOfSection _ E.exact.exact φ hφ E.exact.mono_f
  exact ⟨sp.r, sp.f_r⟩

/-- The constant section `1` restricts to `1`. -/
private theorem integerOne_restrict {X : TopCat.{0}} {V W : Opens X} (h : W ≤ V) :
    (TopCat.ConstantSheaf.integralSheaf X).obj.map (homOfLE h).op (integerOne V) =
      integerOne W :=
  (ConcreteCategory.congr_hom
    ((TopCat.ConstantSheaf.unit X (AddCommGrpCat.of (ULift.{0} ℤ))).naturality
      (homOfLE h).op) (ULift.up 1)).symm

/-- Near every point the section `1` lifts to the middle term. -/
theorem integerExtension_localLift {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (x : X) : ∃ V : Opens X, x ∈ V ∧ Nonempty (E.Lift V) := by
  have := E.exact.epi_g
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi E.projection).2 (by
    change Epi (ShortComplex.mk E.injection E.projection E.zero).g
    infer_instance)
  obtain ⟨V, hV, ⟨s, hs⟩, hx⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff _).1 hloc ⊤ (integerOne ⊤) x (Set.mem_univ x)
  refine ⟨V, hx, ⟨⟨s, ?_⟩⟩⟩
  rw [hs]
  exact integerOne_restrict hV

/-! ### Restriction to an open -/

set_option backward.isDefEq.respectTransparency false in
/-- On stalks, the canonical morphism `A_U ⟶ (A_X)|_U` of constant sheaves is an
isomorphism. -/
private theorem constantRestriction_stalk {X : TopCat.{0}} (U : Opens X) (A : AddCommGrpCat.{0})
    (x : U) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
          (inclusion_isOpenEmbedding U) A).hom ≫
      (stalkIso U (TopCat.ConstantSheaf.sheaf X A) x).inv ≫
        (TopCat.ConstantSheaf.stalkIso X A ((inclusion U) x)).hom =
      (TopCat.ConstantSheaf.stalkIso (TopCat.of U) A x).hom := by
  apply (cancel_epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
    (TopCat.ConstantSheaf.unit (TopCat.of U) A))).1
  apply TopCat.Presheaf.stalk_hom_ext
  intro V hxV
  rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  conv_rhs => rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  ext a
  change (TopCat.ConstantSheaf.stalkIso X A ((inclusion U) x)).hom
      ((stalkIso U (TopCat.ConstantSheaf.sheaf X A) x).inv
        (((restriction U).obj (TopCat.ConstantSheaf.sheaf X A)).presheaf.germ V x hxV
          ((TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
            (inclusion_isOpenEmbedding U) A).hom.app (op V)
            ((TopCat.ConstantSheaf.unit (TopCat.of U) A).app (op V) a)))) =
    (TopCat.ConstantSheaf.stalkIso (TopCat.of U) A x).hom
      (TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf (TopCat.of U) A).obj V x hxV
        ((TopCat.ConstantSheaf.unit (TopCat.of U) A).app (op V) a))
  rw [TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom_app_unit, stalkIso_inv_germ]
  exact (TopCat.ConstantSheaf.stalkEquiv_germ_unit X A _ _ _ a).trans
    (TopCat.ConstantSheaf.stalkEquiv_germ_unit (TopCat.of U) A _ _ _ a).symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical morphism `A_U ⟶ (A_X)|_U` of constant sheaves is an isomorphism. -/
private theorem constantRestriction_isIso {X : TopCat.{0}} (U : Opens X)
    (A : AddCommGrpCat.{0}) :
    IsIso (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
      (inclusion_isOpenEmbedding U) A) := by
  have (x : U) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
        (inclusion_isOpenEmbedding U) A).hom) := by
    have h := constantRestriction_stalk U A x
    have : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
          (inclusion_isOpenEmbedding U) A).hom ≫
        (stalkIso U (TopCat.ConstantSheaf.sheaf X A) x).inv ≫
          (TopCat.ConstantSheaf.stalkIso X A ((inclusion U) x)).hom) :=
      h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _
      ((stalkIso U (TopCat.ConstantSheaf.sheaf X A) x).inv ≫
        (TopCat.ConstantSheaf.stalkIso X A ((inclusion U) x)).hom)
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

/-- The identification `(ℤ_X)|_U ≅ ℤ_U`. -/
private def quotientIsoOf {X : TopCat.{0}} (U : Opens X) :
    (restriction U).obj (TopCat.ConstantSheaf.integralSheaf X) ≅
      TopCat.ConstantSheaf.integralSheaf (TopCat.of U) :=
  letI := constantRestriction_isIso U (AddCommGrpCat.of (ULift.{0} ℤ))
  (asIso (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
    (inclusion_isOpenEmbedding U) (AddCommGrpCat.of (ULift.{0} ℤ)))).symm

/-- The identification `(ℤ_X)|_U ≅ ℤ_U` preserves the section `1`. -/
private theorem quotientIsoOf_one {X : TopCat.{0}} (U : Opens X) (W : Opens U) :
    (quotientIsoOf U).hom.hom.app (op W) (integerOne (X := X) ((openImage U).obj W)) =
      integerOne (X := TopCat.of U) W := by
  have := constantRestriction_isIso U (AddCommGrpCat.of (ULift.{0} ℤ))
  have h := (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom_app_unit (inclusion U)
    (inclusion_isOpenEmbedding U) (AddCommGrpCat.of (ULift.{0} ℤ)) W (ULift.up 1)).symm
  have hid := congrArg (fun φ => φ.hom.app (op W)
      ((TopCat.ConstantSheaf.unit (TopCat.of U) (AddCommGrpCat.of (ULift.{0} ℤ))).app (op W)
        (ULift.up 1)))
    (IsIso.hom_inv_id (TopCat.Sheaf.OpenEmbeddingCohomology.restrictionHom (inclusion U)
      (inclusion_isOpenEmbedding U) (AddCommGrpCat.of (ULift.{0} ℤ))))
  exact (congrArg ((quotientIsoOf U).hom.hom.app (op W)) h).trans hid

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of an extension of `F` to an open `V`, an extension of `F|_V`. -/
private def restrictExtension {X : TopCat.{0}} {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (V : Opens X) : IntegerExtension ((restriction V).obj F) where
  middle := (restriction V).obj E.middle
  injection := (restriction V).map E.injection
  projection := (restriction V).map E.projection ≫ (quotientIsoOf V).hom
  zero := by rw [← Category.assoc, ← Functor.map_comp, E.zero, Functor.map_zero, zero_comp]
  exact := by
    have := restriction_preservesFiniteLimits V
    have := restriction_preservesFiniteColimits V
    refine ShortComplex.shortExact_of_iso ?_ (E.exact.map_of_exact (restriction V))
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (quotientIsoOf V) (by simp) (by simp)

/-- On an open where `H¹` of the restricted kernel vanishes, the section `1` lifts. -/
theorem integerExtension_lift_of_hOne_subsingleton {X : TopCat.{0}}
    {F : TopCat.Sheaf AddCommGrpCat.{0} X}
    (E : IntegerExtension F) (V : Opens X)
    (h : Subsingleton (CategoryTheory.Sheaf.H.{0} ((restriction V).obj F) 1)) :
    Nonempty (E.Lift V) := by
  obtain ⟨t⟩ := IntegerExtension.lift_of_class_eq_zero (restrictExtension E V)
    (Subsingleton.elim _ _)
  refine ⟨⟨restrictionGlobalEquiv V E.middle t.value, ?_⟩⟩
  refine (restrictionGlobalEquiv_naturality V E.projection t.value).symm.trans ?_
  have ht : (quotientIsoOf V).hom.hom.app (op ⊤)
      (((restriction V).map E.projection).hom.app (op ⊤) t.value) = integerOne ⊤ :=
    t.projection_eq
  have hval : ((restriction V).map E.projection).hom.app (op ⊤) t.value =
      integerOne (X := X) ((openImage V).obj ⊤) := by
    rw [← quotientIsoOf_one V ⊤] at ht
    have hinj := congrArg ((quotientIsoOf V).inv.hom.app (op ⊤)) ht
    change ((quotientIsoOf V).hom ≫ (quotientIsoOf V).inv).hom.app (op ⊤) _ =
      ((quotientIsoOf V).hom ≫ (quotientIsoOf V).inv).hom.app (op ⊤) _ at hinj
    rw [Iso.hom_inv_id] at hinj
    exact hinj
  rw [hval]
  change (TopCat.ConstantSheaf.integralSheaf X).obj.map (eqToHom (congrArg op (openImage_top V)))
    (integerOne ((openImage V).obj ⊤)) = integerOne V
  rw [show (eqToHom (congrArg op (openImage_top V)) : op ((openImage V).obj ⊤) ⟶ op V) =
    (homOfLE (openImage_top V).ge).op from Subsingleton.elim _ _]
  exact integerOne_restrict (openImage_top V).ge

/-- The adjunction `j^* ⊣ j_*` with `j^*` written as literal restriction. -/
private def restrictionAdjunction {X : TopCat.{0}} (U : Opens X) :
    restriction U ⊣ TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} (inclusion U)).ofNatIsoLeft
    (pullbackRestrictionIso U)

/-- The counit of the literal restriction adjunction is `restrictionCounit`. -/
private theorem restrictionAdjunction_counit {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) :
    (restrictionAdjunction U).counit.app L = restrictionCounit U L := by
  simp [restrictionAdjunction, restrictionCounit, Adjunction.ofNatIsoLeft]

/-- Restricting a direct image recovers the original sheaf. -/
private def pushforwardRestrictionIso {X : TopCat.{0}} (U : Opens X) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{0} (inclusion U) ⋙ restriction U ≅ 𝟭 _ :=
  letI : (Opens.map (inclusion U)).IsContinuous (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology (TopCat.of U)) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map (inclusion U)
    · exact coverPreserving_opens_map (inclusion U)
  Functor.sheafPushforwardContinuousComp' (F := openImage U) (G := Opens.map (inclusion U))
    (FG := 𝟭 _)
    (NatIso.ofComponents (fun W => eqToIso (Opens.ext (Set.preimage_image_eq (W : Set U)
      (inclusion_isOpenEmbedding U).injective))) (fun _ => Subsingleton.elim _ _))
    AddCommGrpCat.{0} _ _ _ ≪≫ Functor.sheafPushforwardContinuousId _ _

/-- The counit `(j_*L)|_U ⟶ L` is an isomorphism. -/
theorem restrictionCounit_isIso {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) : IsIso (restrictionCounit U L) := by
  have := (restrictionAdjunction U).isIso_counit_of_iso (pushforwardRestrictionIso U)
  rw [← restrictionAdjunction_counit]
  infer_instance

/-- Every extension of `j_*L` restricts to an extension of `L`. -/
theorem integerExtension_restrict {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (E : IntegerExtension (directImage U L)) : Nonempty (RestrictedIntegerExtension U L E) := by
  have := restrictionCounit_isIso U L
  let k := asIso (restrictionCounit U L)
  let R := restrictExtension E U
  refine ⟨{ extension :=
              { middle := R.middle
                injection := k.inv ≫ R.injection
                projection := R.projection
                zero := by rw [Category.assoc, R.zero, comp_zero]
                exact := by
                  refine ShortComplex.shortExact_of_iso ?_ R.exact
                  exact ShortComplex.isoMk k (Iso.refl _) (Iso.refl _) (by simp) (by simp) }
            middleIso := Iso.refl _
            kernelIso := k
            kernelIso_hom := rfl
            injection_eq := by simp [R, restrictExtension]
            quotientIso := quotientIsoOf U
            quotient_one := quotientIsoOf_one U
            projection_eq := by simp [R, restrictExtension] }⟩

set_option backward.isDefEq.respectTransparency false in
/-- The class of the restriction of an extension of `j_*L` is the restricted class, read through
the counit and `(ℤ_X)|_U ≅ ℤ_U`. -/
theorem integerExtension_restrict_class {X : TopCat.{0}} (U : Opens X)
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (E : IntegerExtension (directImage U L)) (R : RestrictedIntegerExtension U L E) :
    letI := restriction_additive U
    letI := restriction_preservesFiniteLimits U
    letI := restriction_preservesFiniteColimits U
    R.extension.class =
      ((CategoryTheory.Abelian.Ext.mk₀ R.quotientIso.inv).comp
        (CategoryTheory.Abelian.Ext.mapExactFunctor (restriction U) E.exact.extClass) (zero_add 1)).comp
          (CategoryTheory.Abelian.Ext.mk₀ R.kernelIso.hom) (add_zero 1) := by
  have := restriction_preservesFiniteLimits U
  have := restriction_preservesFiniteColimits U
  rw [Abelian.Ext.mapExactFunctor_extClass]
  let ψ : ShortComplex.mk R.extension.injection R.extension.projection R.extension.zero ⟶
      (ShortComplex.mk E.injection E.projection E.zero).map (restriction U) :=
    { τ₁ := R.kernelIso.inv
      τ₂ := R.middleIso.hom
      τ₃ := R.quotientIso.inv
      comm₁₂ := R.injection_eq.symm
      comm₂₃ := by
        change R.middleIso.hom ≫ (restriction U).map E.projection =
          R.extension.projection ≫ R.quotientIso.inv
        rw [R.projection_eq]
        simp }
  have hnat := ShortComplex.ShortExact.extClass_naturality R.extension.exact
    (E.exact.map_of_exact (restriction U)) ψ
  change R.extension.exact.extClass = _
  rw [← hnat, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  change _ = R.extension.exact.extClass.comp
    (Abelian.Ext.mk₀ (R.kernelIso.inv ≫ R.kernelIso.hom)) _
  rw [Iso.inv_hom_id, Abelian.Ext.comp_mk₀_id]

end TopCat.Sheaf.Parabolic
