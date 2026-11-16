/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.CocycleClass
public import Lib.Algebra.Homology.MappingFibreSections
public import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
public import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
public import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikov
public import Lib.Topology.Sheaves.Cohomology.TwoOpenClutching
public import Lib.Algebra.Homology.DerivedCategory.Ext.CochainTransgressionHomology
public import Lib.CategoryTheory.Abelian.Injective.ExtZeroHom
public import Lib.CategoryTheory.Sites.Leray.RefinedRepresentatives
public import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikovD2Transgression
public import Lib.CategoryTheory.Sites.Leray.SheafificationStalkCompatibility

/-!
# Resolution data for the two-open clutching computation

For a continuous map `f : X ⟶ Y`, an injective resolution `I` of `ℤ_X` and an injective
resolution `J` of `ℤ_Y`, this file records the cochain-level data used to compare the literal
transgression `d₂ : H⁰(Y, R¹f_*ℤ) → H²(Y, f_*ℤ)` with a two-open clutching class:

* `sectionsMap φ U`: a cochain map of complexes of sheaves, taken on sections over `U`;
* `constantBaseUnit f`: the unit `ℤ_Y → f_*ℤ_X = R⁰f_*ℤ_X`;
* `localResolutionEdge f I U b`: the edge map `Hᵇ(Γ(U, f_*I)) → Γ(U, Rᵇf_*ℤ_X)`, the homology
  of sections followed by the germ map into the sheafification of the homology presheaf;
* `baseResolutionComparison f I J : J → f_*I`: a cochain map over the unit, obtained from the
  comparison theorem for a resolution mapping into a complex of injectives
  (Weibel, *An introduction to homological algebra*, 2.3.7), since `f_*` preserves injectives.
* `localResolutionBaseClass`, `canonicalClutchingCocycle`: the base class
  `H¹(U, ℤ_Y) → H¹(Γ(U, f_*I))` along `γ : J → f_*I`, and a global `2`-cocycle of `Γ(Y, J)`
  representing the transgression of a section of `R¹f_*ℤ_X`;
* `literalD2_clutching`: if local classes on `U` and `V` lift a global section `s` of
  `R¹f_*ℤ_X` and differ on `U ∩ V` by the image of `h ∈ H¹(U ∩ V, ℤ)`, the transgression of `s`
  is the image under the unit of the two-open transgression of `h`. The proof compares the
  Mayer–Vietoris sequence with `0 → B¹ → Z¹ → H¹ → 0` of `f_*I`, and
  `0 → R⁰ → (f_*I)⁰/B⁰ → B¹ → 0` with the augmentation `0 → ℤ_Y → J⁰ → Z¹J → 0`;
  `literalD2_clutching_representatives` is the same statement for the Leray `d₂`, on cocycles;
* `globalSphereOrientationCoordinate`: for a sphere covered by two contractible opens, the
  coordinate `H²(X, ℤ) ≃ ℤ` normalised by a generator of `H¹(U ∩ V, ℤ)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace CategoryTheory.CochainComplex.MappingFibre

/-- A morphism of cochain complexes of abelian sheaves, taken on sections over an open set. -/
def sectionsMap {Y : TopCat.{0}}
    {J K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (φ : J ⟶ K) (U : Opens Y) : sections J U ⟶ sections K U :=
  { f := fun n => (φ.f n).hom.app (op U)
    comm' := by
      intro i j hij
      exact congrArg (fun ψ => ψ.hom.app (op U)) (φ.comm i j) }

/-- The unit `ℤ_Y → f_*ℤ_X ≅ R⁰f_*ℤ_X` of the constant sheaf along a continuous map. -/
def constantBaseUnit {X Y : TopCat.{0}} (f : X ⟶ Y) :
    TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0 :=
  TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
    (CategoryTheory.Sheaf.Leray.pushforward f).toRightDerivedZero.app
      (TopCat.ConstantSheaf.integralSheaf X)

/-- The local edge map `Hᵇ(Γ(U, f_*I)) → Γ(U, Rᵇf_*ℤ_X)`: homology of sections is the homology
presheaf on `U`, followed by its map to the sheafification, which computes `Rᵇf_*ℤ_X`. -/
def localResolutionEdge {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (U : Opens Y) (b : ℕ) :
    (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) U).homology b →+
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.integralSheaf X) b).obj.obj (op U) :=
  by
  letI := CategoryTheory.Sheaf.Leray.presheafEvaluation_additive U
  letI := CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits U
  letI := CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits U
  exact ((CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
    (CategoryTheory.Sheaf.Leray.underlyingPresheafComplex
      (CategoryTheory.Sheaf.Leray.pushedResolution f I))
    (CategoryTheory.Sheaf.Leray.presheafEvaluation U) b).hom ≫
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      (CategoryTheory.Sheaf.Leray.homologyPresheaf
        (CategoryTheory.Sheaf.Leray.pushedResolution f I) b)).app (op U) ≫
    (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
      (TopCat.ConstantSheaf.integralSheaf X) I b).inv.hom.app (op U)).hom

/-- The pushed-forward augmentation `ℤ_Y → f_*ℤ_X → f_*I⁰` is killed by the differential. -/
private theorem pushedAugmentation_comp_d {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0)) ≫
      (CategoryTheory.Sheaf.Leray.pushedResolution f I).d 0 1 = 0 := by
  change _ ≫ (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0) ≫
    (CategoryTheory.Sheaf.Leray.pushforward f).map (I.cocomplex.d 0 1) = 0
  rw [← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero]
  exact comp_zero

set_option backward.isDefEq.respectTransparency false in
/-- A cochain map from an injective resolution of `ℤ_Y` to the pushed-forward resolution
`f_*I` of `ℤ_X`, lying over the unit `ℤ_Y → f_*ℤ_X`. It is the comparison theorem for a
resolution mapping into a complex of injectives (Weibel 2.3.7): `f_*` preserves injectives, the
augmentation `ℤ_Y → f_*ℤ_X → f_*I⁰` extends over `ℤ_Y → J⁰`, and each further component extends
over the image of the previous differential by exactness of `J`. -/
def baseResolutionComparison {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y)) :
    J.cocomplex ⟶ CategoryTheory.Sheaf.Leray.pushedResolution f I :=
  haveI := CategoryTheory.Sheaf.Leray.pushforwardPreservesInjectiveObjects f
  haveI (n : ℕ) : Injective ((CategoryTheory.Sheaf.Leray.pushedResolution f I).X n) :=
    inferInstanceAs (Injective ((CategoryTheory.Sheaf.Leray.pushforward f).obj (I.cocomplex.X n)))
  CochainComplex.mkHom _ _
    (Injective.factorThru
      (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0)) (J.ι.f 0))
    (J.exact₀.descToInjective
      (Injective.factorThru
        (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
          (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0)) (J.ι.f 0) ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).d 0 1)
      (by dsimp; rw [Injective.comp_factorThru_assoc, pushedAugmentation_comp_d]))
    (J.exact₀.comp_descToInjective _ _).symm
    fun n p =>
      ⟨(J.exact_succ n).descToInjective
          (p.2.1 ≫ (CategoryTheory.Sheaf.Leray.pushedResolution f I).d (n + 1) (n + 2))
          (by
            dsimp
            rw [← Category.assoc, ← p.2.2, Category.assoc, HomologicalComplex.d_comp_d,
              comp_zero]),
        ((J.exact_succ n).comp_descToInjective _ _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `J → f_*I` lies over the unit: on the augmentation it is
`ℤ_Y → f_*ℤ_X → f_*I⁰`. -/
theorem baseResolutionComparison_augmentation {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y)) :
    J.ι.f 0 ≫ (baseResolutionComparison f I J).f 0 =
      TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0) := by
  have := CategoryTheory.Sheaf.Leray.pushforwardPreservesInjectiveObjects f
  have : Injective ((CategoryTheory.Sheaf.Leray.pushedResolution f I).X 0) :=
    inferInstanceAs (Injective ((CategoryTheory.Sheaf.Leray.pushforward f).obj (I.cocomplex.X 0)))
  simp only [baseResolutionComparison, CochainComplex.mkHom_f_0]
  exact Injective.comp_factorThru _ _

end CategoryTheory.CochainComplex.MappingFibre

/-! ## The literal `d₂` of a two-open clutching -/

section TwoStepClutching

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

/-- **Two-step transgression of a clutched class.** Let `R` be a two-step resolution
`0 → F → X₁ → X₂ → H → 0`, `S` a short exact sequence, `φ : S ⟶ (0 → B → X₂ → H → 0)` and
`ψ : (0 → F → X₁ → B → 0) ⟶ (0 → A → J⁰ → Z¹J → 0)` morphisms of short exact sequences. If a map
`t : P ⟶ H` factors as `u ≫ e ≫ φ.τ₃` with `e : P' ⟶ S.X₃`, the two-step transgression of `t`,
pushed along `ψ.τ₁`, is minus the Yoneda product of the extension class of `S` with the class of
the cocycle `φ.τ₁ ≫ ψ.τ₃ : S.X₁ ⟶ Z¹J`. -/
theorem connectingTwo_comp_eq_neg {A P P' : C} (J : InjectiveResolution A)
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution (C := C))
    {S : ShortComplex C} (hS : S.ShortExact)
    (φ : S ⟶ R.second) (ψ : R.first ⟶ J.augmentationComplex)
    (u : P ⟶ P') (e : P' ⟶ S.X₃) (t : P ⟶ R.complex.X₃) (ht : u ≫ e ≫ φ.τ₃ = t)
    (hExt : Abelian.Ext S.X₁ A 1)
    (hcls : J.extMk ((φ.τ₁ ≫ ψ.τ₃) ≫ J.cocomplex.iCycles 1) 2 rfl (by simp) = hExt) :
    (R.connectingTwo P (Abelian.Ext.mk₀ t)).comp (Abelian.Ext.mk₀ ψ.τ₁) (add_zero 2) =
      -(Abelian.Ext.mk₀ u).comp ((Abelian.Ext.mk₀ e).comp (hS.extClass.comp hExt rfl)
        (zero_add 2)) (zero_add 2) := by
  have hφ := hS.extClass_naturality R.second_shortExact φ
  have hψ := R.first_shortExact.extClass_naturality J.augmentationComplex_shortExact ψ
  have hD := mk₀_comp_augmentation_extClass J (φ.τ₁ ≫ ψ.τ₃)
  rw [hcls] at hD
  change (((Abelian.Ext.mk₀ t).comp R.second_shortExact.extClass (zero_add 1)).comp
    R.first_shortExact.extClass rfl).comp (Abelian.Ext.mk₀ ψ.τ₁) (add_zero 2) = _
  rw [← ht, ← Abelian.Ext.mk₀_comp_mk₀_assoc, ← Abelian.Ext.mk₀_comp_mk₀_assoc]
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, hψ, ← hφ,
    Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ u) _ _ (zero_add 1) (show 1 + 1 = 2 from rfl) rfl,
    Abelian.Ext.comp_assoc (Abelian.Ext.mk₀ e) _ _ (zero_add 1) (show 1 + 1 = 2 from rfl) rfl,
    Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀_assoc φ.τ₁ ψ.τ₃, hD,
    Abelian.Ext.comp_neg, Abelian.Ext.comp_neg, Abelian.Ext.comp_neg]

omit [HasExt C] in
/-- **Comparison of a first extension with the augmentation of `J`.** Let `R` be a two-step
resolution `0 → F → X₁ → X₂ → H → 0` and `J` an injective resolution of `A`. Let `ρ : A ⟶ F` have
a left inverse `τ₁`, and let `q : J⁰ ⟶ X₁`, `Z : Z¹J ⟶ X₂` with `A ⟶ J⁰ ⟶ X₁` equal to
`A ⟶ F ⟶ X₁`, `Z¹J ⟶ X₂ ⟶ H` zero, and `J⁰ ⟶ Z¹J ⟶ X₂` equal to `J⁰ ⟶ X₁ ⟶ X₂`. Then there is a
morphism from `0 → F → X₁ → B → 0` to `0 → A → J⁰ → Z¹J → 0` over `τ₁`, under which every map to
`B` of the form `c ≫ Z + k ≫ (X₁ → X₂)` becomes `c` up to a coboundary of `J`. -/
theorem exists_first_comparison {A : C} (J : InjectiveResolution A)
    (R : CategoryTheory.Abelian.ExtTransgression.TwoStepResolution (C := C))
    (ρ : A ⟶ R.F) (τ₁ : R.F ⟶ A) (hρ : ρ ≫ τ₁ = 𝟙 A)
    (q : J.cocomplex.X 0 ⟶ R.complex.X₁) (Z : J.cocomplex.cycles 1 ⟶ R.complex.X₂)
    (hq : J.augmentationComplex.f ≫ q = ρ ≫ R.ι) (hZ : Z ≫ R.complex.g = 0)
    (hqZ : J.cocomplex.toCycles 0 1 ≫ Z = q ≫ R.complex.f) :
    ∃ ψ : R.first ⟶ J.augmentationComplex, ψ.τ₁ = τ₁ ∧
      ∀ {P : C} (c : P ⟶ J.cocomplex.cycles 1) (k : P ⟶ R.complex.X₁) (b : P ⟶ R.boundary),
        b ≫ kernel.ι R.complex.g = c ≫ Z + k ≫ R.complex.f →
        ∃ g : P ⟶ J.cocomplex.X 0, (b ≫ ψ.τ₃) ≫ J.cocomplex.iCycles 1 =
          c ≫ J.cocomplex.iCycles 1 + g ≫ J.cocomplex.d 0 1 := by
  let τ₂ : R.complex.X₁ ⟶ J.cocomplex.X 0 := Injective.factorThru (τ₁ ≫ J.augmentationComplex.f) R.ι
  have h₂ : R.ι ≫ τ₂ = τ₁ ≫ J.augmentationComplex.f := Injective.comp_factorThru _ _
  have hR := R.first_shortExact
  have : Epi R.first.g := hR.epi_g
  let τ₃ : R.boundary ⟶ J.cocomplex.cycles 1 := hR.exact.desc (τ₂ ≫ J.augmentationComplex.g) (by
    change R.ι ≫ τ₂ ≫ J.augmentationComplex.g = 0
    rw [← Category.assoc, h₂, Category.assoc, J.augmentationComplex.zero, Limits.comp_zero])
  have h₃ : R.toBoundary ≫ τ₃ = τ₂ ≫ J.augmentationComplex.g := hR.exact.g_desc _ _
  refine ⟨{ τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃, comm₁₂ := h₂.symm, comm₂₃ := h₃.symm }, rfl, ?_⟩
  intro P c k b hb
  let θ : J.cocomplex.X 0 ⟶ J.cocomplex.X 0 := q ≫ τ₂
  have hθ : J.augmentationComplex.f ≫ θ = J.augmentationComplex.f := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ τ₂) hq).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun x => ρ ≫ x) h₂).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ J.augmentationComplex.f) hρ).trans
          (Category.id_comp _))))))
  have hE := J.augmentationComplex_shortExact
  have : Epi J.augmentationComplex.g := hE.epi_g
  let σ : J.cocomplex.cycles 1 ⟶ J.cocomplex.X 0 := hE.exact.desc (θ - 𝟙 _) (by
    rw [Preadditive.comp_sub, hθ, Category.comp_id, sub_self])
  have hσ : J.augmentationComplex.g ≫ σ = θ - 𝟙 _ := hE.exact.g_desc _ _
  let χ : J.cocomplex.cycles 1 ⟶ R.boundary := kernel.lift _ Z hZ
  have hdec : b = c ≫ χ + k ≫ R.toBoundary := by
    rw [← cancel_mono (kernel.ι R.complex.g), hb, Preadditive.add_comp, Category.assoc,
      Category.assoc, kernel.lift_ι, R.toBoundary_ι]
  have h1 : J.augmentationComplex.g ≫ χ = q ≫ R.toBoundary := by
    rw [← cancel_mono (kernel.ι R.complex.g), Category.assoc, Category.assoc, kernel.lift_ι,
      R.toBoundary_ι]
    exact hqZ
  have hχ : χ ≫ τ₃ = 𝟙 _ + σ ≫ J.augmentationComplex.g := by
    rw [← cancel_epi J.augmentationComplex.g, reassoc_of% h1, h₃, Preadditive.comp_add,
      Category.comp_id, reassoc_of% hσ, ← Category.assoc]
    change θ ≫ _ = _
    rw [Preadditive.sub_comp, Category.id_comp, add_sub_cancel]
  refine ⟨c ≫ σ + k ≫ τ₂, ?_⟩
  rw [hdec, Preadditive.add_comp, Category.assoc, hχ, Category.assoc, h₃]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.comp_id]
  change c ≫ J.cocomplex.iCycles 1 + c ≫ σ ≫ J.cocomplex.toCycles 0 1 ≫ J.cocomplex.iCycles 1 +
    k ≫ τ₂ ≫ J.cocomplex.toCycles 0 1 ≫ J.cocomplex.iCycles 1 = _
  simp only [HomologicalComplex.toCycles_i]
  abel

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

end TwoStepClutching

namespace CategoryTheory.CochainComplex.MappingFibre

open CategoryTheory.Sheaf.Leray in
/-- The homology projection of the underlying presheaf complex, followed by the sheafification
unit and the identification of the sheafified homology with the homology sheaf, is the projection
of the homology sheaf, through the sheafified cycles. -/
theorem homologyπ_toSheafify_sheafHomologyIso_inv {Y : TopCat.{0}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ) :
    (underlyingPresheafComplex K).homologyπ n ≫
        CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (homologyPresheaf K n) ≫
          (sheafHomologyIsoSheafification K n).inv.hom =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((underlyingPresheafComplex K).cycles n) ≫
        (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv.hom ≫
          (HomologicalComplex.cyclesMap (sheafificationComplexIso K).hom n).hom) ≫
        (K.homologyπ n).hom := by
  have e : (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((underlyingPresheafComplex K).sc n).map (TopCat.Sheaf.sheafification Y)).homologyπ =
      (TopCat.Sheaf.sheafification Y).map ((underlyingPresheafComplex K).sc n).homologyπ ≫
        (((underlyingPresheafComplex K).sc n).mapHomologyIso (TopCat.Sheaf.sheafification Y)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact CategoryTheory.Sheaf.Leray.SingularComparison.homologyπ_mapHomologyIso_hom _ _
  have hinv : (sheafHomologyIsoSheafification K n).inv =
      (mapComplexHomologyIso (underlyingPresheafComplex K) (TopCat.Sheaf.sheafification Y) n).inv ≫
        HomologicalComplex.homologyMap (sheafificationComplexIso K).hom n := rfl
  have hnat := HomologicalComplex.homologyπ_naturality (sheafificationComplexIso K).hom n
  rw [hinv, ← Category.assoc, CategoryTheory.toSheafify_naturality, Category.assoc]
  change CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      ((underlyingPresheafComplex K).cycles n) ≫
      ((TopCat.Sheaf.sheafification Y).map ((underlyingPresheafComplex K).sc n).homologyπ ≫
        (((underlyingPresheafComplex K).sc n).mapHomologyIso (TopCat.Sheaf.sheafification Y)).inv ≫
          HomologicalComplex.homologyMap (sheafificationComplexIso K).hom n).hom = _
  have h3 : (TopCat.Sheaf.sheafification Y).map ((underlyingPresheafComplex K).sc n).homologyπ ≫
        (((underlyingPresheafComplex K).sc n).mapHomologyIso (TopCat.Sheaf.sheafification Y)).inv ≫
          HomologicalComplex.homologyMap (sheafificationComplexIso K).hom n =
      (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
        HomologicalComplex.cyclesMap (sheafificationComplexIso K).hom n ≫ K.homologyπ n := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun φ => φ ≫
      HomologicalComplex.homologyMap (sheafificationComplexIso K).hom n) e.symm).trans
        ((Category.assoc _ _ _).trans (congrArg _ hnat)))
  exact congrArg (fun φ => CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
    ((underlyingPresheafComplex K).cycles n) ≫ φ.hom) h3

open CategoryTheory.Sheaf.Leray in
/-- The sheafified cycles map `Z(Γ(-, K)) → Γ(-, ZK)` followed by the inclusion of cycles is the
inclusion of cycles of the underlying presheaf complex. -/
theorem sheafifiedCycles_iCycles {Y : TopCat.{0}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ) :
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((underlyingPresheafComplex K).cycles n) ≫
        (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv.hom ≫
          (HomologicalComplex.cyclesMap (sheafificationComplexIso K).hom n).hom) ≫
        (K.iCycles n).hom = (underlyingPresheafComplex K).iCycles n := by
  have h1 := HomologicalComplex.cyclesMap_i (sheafificationComplexIso K).hom n
  have h2 : (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      (((underlyingPresheafComplex K).sc n).map (TopCat.Sheaf.sheafification Y)).iCycles =
      (TopCat.Sheaf.sheafification Y).map ((underlyingPresheafComplex K).sc n).iCycles :=
    (Iso.inv_comp_eq _).mpr (ShortComplex.mapCyclesIso_hom_iCycles _ _).symm
  have hS : (((underlyingPresheafComplex K).sc n).mapCyclesIso (TopCat.Sheaf.sheafification Y)).inv ≫
      HomologicalComplex.cyclesMap (sheafificationComplexIso K).hom n ≫ K.iCycles n =
      (TopCat.Sheaf.sheafification Y).map ((underlyingPresheafComplex K).sc n).iCycles ≫
        (sheafificationComplexIso K).hom.f n :=
    (congrArg _ h1).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun φ => φ ≫ (sheafificationComplexIso K).hom.f n) h2))
  have hu : CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((underlyingPresheafComplex K).X n) ≫
      ((sheafificationComplexIso K).hom.f n).hom = 𝟙 _ := by
    have hi := congrArg (fun q => q.f n) (sheafificationComplexIso_symm_hom_underlying K)
    change ((sheafificationComplexIso K).inv.f n).hom =
      CategoryTheory.toSheafify (Opens.grothendieckTopology Y) ((underlyingPresheafComplex K).X n) at hi
    rw [← hi]
    exact congrArg (fun φ => φ.hom)
      (HomologicalComplex.congr_hom (sheafificationComplexIso K).inv_hom_id n)
  have hS' := congrArg (fun φ => CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
    ((underlyingPresheafComplex K).cycles n) ≫ φ.hom) hS
  have hnat := (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Y)
    ((underlyingPresheafComplex K).iCycles n)).symm
  refine hS'.trans ?_
  change (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      ((underlyingPresheafComplex K).cycles n) ≫
      CategoryTheory.sheafifyMap (Opens.grothendieckTopology Y) ((underlyingPresheafComplex K).iCycles n)) ≫
      ((sheafificationComplexIso K).hom.f n).hom = _
  rw [hnat]
  exact (Category.assoc _ _ _).trans ((congrArg _ hu).trans (Category.comp_id _))

/-- Sections of the inclusion of cycles of a complex of sheaves are injective. -/
private theorem sheaf_iCycles_app_injective {Y : TopCat.{0}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ) (V : Opens Y) :
    Function.Injective ((K.iCycles n).hom.app (op V)) := by
  have : Mono (K.iCycles n).hom :=
    (CategoryTheory.Sheaf.Hom.mono_iff_presheaf_mono (Opens.grothendieckTopology Y) AddCommGrpCat
      (K.iCycles n)).mp (inferInstanceAs (Mono (K.sc n).iCycles))
  exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance

open CategoryTheory.Sheaf.Leray in
/-- **Edge compatibility.** The class of a section cocycle `z` over `U`, sent to the homology
presheaf, sheafified and identified with the homology sheaf, is the projection of the section of
the cycles sheaf representing `z`. -/
theorem sheafHomologyIso_inv_toSheafify_cocycleClass {Y : TopCat.{0}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (U : Opens Y)
    (z : CochainCocycle.Cocycle (sections K U) 1) (w : (K.cycles 1).obj.obj (op U))
    (hw : (K.iCycles 1).hom.app (op U) w = z.1) :
    letI := presheafEvaluation_additive (X := Y) U
    letI := presheafEvaluation_preservesFiniteLimits (X := Y) U
    letI := presheafEvaluation_preservesFiniteColimits (X := Y) U
    (sheafHomologyIsoSheafification K 1).inv.hom.app (op U)
      ((CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (homologyPresheaf K 1)).app (op U)
        ((mapComplexHomologyIso (underlyingPresheafComplex K) (presheafEvaluation U) 1).hom
          (CochainCocycle.cocycleClass _ 1 z))) =
      (K.homologyπ 1).hom.app (op U) w := by
  have := presheafEvaluation_additive (X := Y) U
  have := presheafEvaluation_preservesFiniteLimits (X := Y) U
  have := presheafEvaluation_preservesFiniteColimits (X := Y) U
  let S := (underlyingPresheafComplex K).sc 1
  let E := presheafEvaluation (X := Y) U
  let c : (S.map E).cycles :=
    (S.map E).abCyclesIso.inv ⟨z.1, CochainCocycle.sc_g_apply_eq_zero _ _ z⟩
  have hcc : CochainCocycle.cocycleClass _ 1 z = (S.map E).homologyπ c := rfl
  have hπ := ConcreteCategory.congr_hom
    (CategoryTheory.Sheaf.Leray.SingularComparison.homologyπ_mapHomologyIso_hom S E) c
  have hcyc : ((underlyingPresheafComplex K).iCycles 1).app (op U) ((S.mapCyclesIso E).hom c) = z.1 := by
    have h1 := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_hom_iCycles S E) c
    exact h1.trans (ShortComplex.abCyclesIso_inv_apply_iCycles (S.map E) ⟨z.1, CochainCocycle.sc_g_apply_eq_zero _ _ z⟩)
  have hEC := ConcreteCategory.congr_hom (NatTrans.congr_app
    (homologyπ_toSheafify_sheafHomologyIso_inv K 1) (op U)) ((S.mapCyclesIso E).hom c)
  have hI := ConcreteCategory.congr_hom (NatTrans.congr_app (sheafifiedCycles_iCycles K 1) (op U))
    ((S.mapCyclesIso E).hom c)
  have h1 : (mapComplexHomologyIso (underlyingPresheafComplex K) (presheafEvaluation U) 1).hom
      (CochainCocycle.cocycleClass _ 1 z) =
      ((underlyingPresheafComplex K).homologyπ 1).app (op U) ((S.mapCyclesIso E).hom c) := by
    exact hπ
  rw [h1]
  refine hEC.trans (congrArg ((K.homologyπ 1).hom.app (op U)) ?_)
  apply sheaf_iCycles_app_injective K 1 U
  exact hI.trans (hcyc.trans hw.symm)

/-- The base class `H¹(U, ℤ_Y) → H¹(Γ(U, f_*I))`: the inverse of `H¹(Γ(U, J)) ≃ H¹(U, ℤ_Y)`
followed by the cohomology of the comparison `γ : J → f_*I` on sections over `U`. -/
def localResolutionBaseClass {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (γ : J.cocomplex ⟶ CategoryTheory.Sheaf.Leray.pushedResolution f I)
    (U : Opens Y) : CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf Y) 1 U →+
      (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) U).homology 1 :=
  (HomologicalComplex.homologyMap (sectionsMap γ U) 1).hom.comp
    (sectionsCohomologyEquiv J U 0).symm.toAddMonoidHom

/-- The class in `H²(Γ(Y, J))` whose image under `H²(η)` is the transgression of `s`. -/
def canonicalClutchingCohomologyClass {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (η : TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0)
    [hη : IsIso η] (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (s : CategoryTheory.Sheaf.H.{0}
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1) 0) :
    (sections J.cocomplex ⊤).homology 2 :=
  (sectionsCohomologyEquiv J ⊤ 1).symm
    ((TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2).symm
      (CategoryTheory.Sheaf.H.map (@CategoryTheory.inv (TopCat.Sheaf AddCommGrpCat.{0} Y) inferInstance _ _ η hη) 2
        (CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I 0 s)))

/-- A global `2`-cocycle of `Γ(Y, J)` representing `canonicalClutchingCohomologyClass`. -/
def canonicalClutchingCocycle {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (η : TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0)
    [IsIso η] (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (s : CategoryTheory.Sheaf.H.{0}
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1) 0) :
    CochainCocycle.Cocycle (sections J.cocomplex ⊤) 2 :=
  Classical.choose (CochainCocycle.cocycleClass_surjective (sections J.cocomplex ⊤) 2
    (canonicalClutchingCohomologyClass f I η J s))

/-- The canonical clutching cocycle represents the canonical clutching class. -/
theorem canonicalClutchingCocycle_class {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (η : TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0)
    [IsIso η] (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (s : CategoryTheory.Sheaf.H.{0}
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1) 0) :
    CochainCocycle.cocycleClass (sections J.cocomplex ⊤) 2 (canonicalClutchingCocycle f I η J s) =
      canonicalClutchingCohomologyClass f I η J s :=
  Classical.choose_spec (CochainCocycle.cocycleClass_surjective (sections J.cocomplex ⊤) 2
    (canonicalClutchingCohomologyClass f I η J s))

/-- The class of the canonical clutching cocycle maps under `H²(η)` to the transgression of `s`. -/
theorem canonicalClutchingCocycle_represents {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (η : TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0)
    [IsIso η] (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (s : CategoryTheory.Sheaf.H.{0}
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1) 0) :
    CategoryTheory.Sheaf.H.map η 2
      (TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2
        (sectionsCohomologyEquiv J ⊤ 1
          (CochainCocycle.cocycleClass (sections J.cocomplex ⊤) 2 (canonicalClutchingCocycle f I η J s)))) =
      CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I 0 s := by
  rw [canonicalClutchingCocycle_class, canonicalClutchingCohomologyClass, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  have key : ∀ {A B : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}} (g : A ≅ B) (x : CategoryTheory.Sheaf.H.{0} B 2),
      CategoryTheory.Sheaf.H.map g.hom 2 (CategoryTheory.Sheaf.H.map g.inv 2 x) = x := by
    intro A B g x
    rw [← CategoryTheory.Sheaf.H.map_comp_apply, g.inv_hom_id, CategoryTheory.Sheaf.H.map_id_apply]
  let g : TopCat.ConstantSheaf.integralSheaf Y ≅
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0 := asIso η
  exact key g _

/-- **The literal `d₂` of a two-open clutching, on representatives.** If a global `2`-cocycle `z`
of `Γ(Y, J)` represents the transgression of `s` under `H²(η)`, and `jU`, `jV` are primitives of
`-z` on `U` and `V` whose difference on `U ∩ V` represents `h`, then the literal Leray `d₂` of `s` is
`H²(η)` of the transgression of `h`. -/
theorem literalD2_clutching_representatives {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (η : TopCat.ConstantSheaf.integralSheaf Y ⟶
      CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 0)
    [IsIso η] (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (hJ : ∀ n : ℕ, Injective (J.cocomplex.X n))
    (U V : Opens Y) (hUV : U ⊔ V = ⊤)
    (s : CategoryTheory.Sheaf.H.{0}
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1) 0)
    (z : CochainCocycle.Cocycle (sections J.cocomplex ⊤) 2)
    (hcanonical : CategoryTheory.Sheaf.H.map η 2
      (TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2
        (sectionsCohomologyEquiv J ⊤ 1 (CochainCocycle.cocycleClass (sections J.cocomplex ⊤) 2 z))) =
      CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I 0 s)
    (jU : (sections J.cocomplex U).X 1) (jV : (sections J.cocomplex V).X 1)
    (hU : (sections J.cocomplex U).d 1 2 jU = -((restriction J.cocomplex (U := U) le_top).f 2 z.val))
    (hV : (sections J.cocomplex V).d 1 2 jV = -((restriction J.cocomplex (U := V) le_top).f 2 z.val))
    (hclosed : (sections J.cocomplex (U ⊓ V)).d 1 2
      ((restriction J.cocomplex inf_le_left).f 1 jU - (restriction J.cocomplex inf_le_right).f 1 jV) = 0)
    (h : CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf Y) 1 (U ⊓ V))
    (hoverlap : sectionsCohomologyEquiv J (U ⊓ V) 0
      (CochainCocycle.cocycleClass (sections J.cocomplex (U ⊓ V)) 1
        (CochainCocycle.mkCocycle (sections J.cocomplex (U ⊓ V)) 1
          ((restriction J.cocomplex inf_le_left).f 1 jU - (restriction J.cocomplex inf_le_right).f 1 jV) hclosed)) = h):
    CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 2 0
      ((((CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).d
        (0, 1) (2, 0)).hom ((CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 0 1).symm s)) =
    CategoryTheory.Sheaf.H.map η 2
      (globalTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h) := by
  rw [CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂_d₂_eq_transgression f I 0, AddEquiv.apply_symm_apply,
    ← hcanonical]
  congr 1
  change TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2 _ =
    TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2
      (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h)
  congr 1
  rw [← hoverlap, sheafTransgressionBoundary_sections _ U V hUV J hJ]
  congr 1
  obtain ⟨_, hMV⟩ := mayerVietorisBoundary_liftDifference J.cocomplex U V hUV hJ z jU jV hU hV
  exact ((congrArg Neg.neg hMV).trans (neg_neg _)).symm

/-- The unit `F(A) → R⁰F(A)`, read in the homology of `F(I)` and followed into `F(I)⁰ / B⁰`, is
`F` of the augmentation followed into `F(I)⁰ / B⁰`. -/
theorem toRightDerivedZero_homologyι {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasInjectiveResolutions C] {A : C} (I : InjectiveResolution A) (F : C ⥤ D) [F.Additive] :
    F.toRightDerivedZero.app A ≫ (I.isoRightDerivedObj F 0).hom ≫
        ((F.mapHomologicalComplex _).obj I.cocomplex).homologyι 0 =
      F.map (I.ι.f 0) ≫ ((F.mapHomologicalComplex _).obj I.cocomplex).pOpcycles 0 := by
  rw [I.toRightDerivedZero_eq]
  simp only [HomologicalComplex.isoHomologyπ, asIso_hom]
  have h : ∀ {P : D} (a : P ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homology 0),
      (a ≫ (I.isoRightDerivedObj F 0).inv) ≫ (I.isoRightDerivedObj F 0).hom ≫
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyι 0 =
      a ≫ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyι 0 := by
    intro P a
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))
  refine (congrArg (fun x => x ≫ (I.isoRightDerivedObj F 0).hom ≫
    ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).homologyι 0)
      (Category.assoc _ _ _).symm).trans ((h _).trans ?_)
  rw [Category.assoc, HomologicalComplex.homology_π_ι,
    InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
  rfl

/-- The unit `ℤ_Y → R⁰f_*ℤ_X ≅ H⁰(f_*I)`, followed into `(f_*I)⁰ / B⁰`, is the pushed-forward
augmentation `ℤ_Y → f_*I⁰` followed into `(f_*I)⁰ / B⁰`. -/
theorem constantBaseUnit_homologyι {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    constantBaseUnit f ≫ (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 0).hom ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).homologyι 0 =
      (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0)) ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).pOpcycles 0 := by
  rw [constantBaseUnit, Category.assoc]
  exact (congrArg _ (toRightDerivedZero_homologyι I (CategoryTheory.Sheaf.Leray.pushforward f))).trans
    (Category.assoc _ _ _).symm

/-- A section cocycle, as a map out of the free sheaf, is killed by the differential. -/
theorem freeHom_symm_cocycle_comp_d {Y : TopCat.{0}}
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (U : Opens Y) (n : ℕ)
    (a : CochainCocycle.Cocycle (sections K U) n) :
    (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X n)).symm a.1 ≫ K.d n (n + 1) = 0 := by
  apply (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X (n + 1))).injective
  exact (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality U _ _).trans
    (((congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U _).apply_symm_apply a.1)).trans
      a.2).trans (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X (n + 1))).map_zero.symm)

/-- A section cocycle as a map from the free sheaf to the cycles. -/
def freeCycle {Y : TopCat.{0}} (K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (U : Opens Y) (n : ℕ) (a : CochainCocycle.Cocycle (sections K U) n) :
    TopCat.Sheaf.OpenRestriction.freeOpen U ⟶ K.cycles n :=
  K.liftCycles ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X n)).symm a.1) (n + 1) (by simp)
    (freeHom_symm_cocycle_comp_d K U n a)

/-- The local edge of a section class, transported to the homology sheaf of `f_*I`, is the
projection of the cycle represented by any cocycle of the class. -/
theorem localResolutionEdge_cocycleClass {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (U : Opens Y)
    (a : CochainCocycle.Cocycle (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) U) 1) :
    (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op U)
      (localResolutionEdge f I U 1 (CochainCocycle.cocycleClass _ 1 a)) =
    TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U _
      (freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) U 1 a ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).homologyπ 1) := by
  have hw : ((CategoryTheory.Sheaf.Leray.pushedResolution f I).iCycles 1).hom.app (op U)
      (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U _
        (freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) U 1 a)) = a.1 := by
    change TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U _
      (freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) U 1 a ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).iCycles 1) = a.1
    rw [freeCycle, HomologicalComplex.liftCycles_i]
    exact AddEquiv.apply_symm_apply _ _
  have hEC := sheafHomologyIso_inv_toSheafify_cocycleClass
    (CategoryTheory.Sheaf.Leray.pushedResolution f I) U a _ hw
  refine Eq.trans ?_ hEC
  have h1 : ∀ x, (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op U)
      ((CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 1).inv.hom.app (op U) x) = x := fun x => by
    exact congrArg (fun φ => φ.hom.app (op U) x) (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
      (TopCat.ConstantSheaf.integralSheaf X) I 1).inv_hom_id
  exact h1 _

/-- The global section of the map out of `ℤ_Y` given by a degree-zero class is `H.equiv₀`. -/
theorem integralHomGlobalEquiv_addEquiv₀ {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (x : CategoryTheory.Sheaf.H.{0} F 0) :
    TopCat.ConstantSheaf.integralHomGlobalEquiv Y F
      (CategoryTheory.Abelian.Ext.addEquiv₀ (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) x) =
      CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop x := rfl

/-- `H²(⊤, F) ≃ H²(Y, F)` is the Yoneda product with the terminal unit `ℤ_Y → ℤ_⊤`. -/
theorem terminalCohomologyEquiv_apply {Y : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} Y)
    (n : ℕ) (x : CategoryTheory.Sheaf.H'.{0} F n ⊤) :
    (TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv F n x :
        CategoryTheory.Abelian.Ext.{0} (TopCat.ConstantSheaf.integralSheaf Y) F n) =
      (CategoryTheory.Abelian.Ext.mk₀ (TopCat.Sheaf.OpenRestriction.terminalUnit Y)).comp
        (x : CategoryTheory.Abelian.Ext.{0} (TopCat.Sheaf.OpenRestriction.freeOpen (⊤ : Opens Y)) F n)
        (zero_add n) := by
  change (CategoryTheory.Abelian.Ext.mk₀ (TopCat.Sheaf.OpenRestriction.terminalUnit Y)).comp
    (CategoryTheory.Abelian.Ext.mapExactFunctor (𝟭 _) x) (zero_add n) = _
  exact congrArg (fun y => (CategoryTheory.Abelian.Ext.mk₀
    (TopCat.Sheaf.OpenRestriction.terminalUnit Y)).comp y (zero_add n))
    (CategoryTheory.Abelian.Ext.mapExactFunctor_id _)

/-- On an open `W`, the projection of a cocycle whose local edge is the restriction of a global
section `s` of `R¹f_*ℤ_X` is the map out of `ℤ_W` given by the restriction of the image of `s`. -/
theorem freeCycle_homologyπ {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (W : Opens Y)
    (s : (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 1).obj.obj (op ⊤))
    (a : CochainCocycle.Cocycle (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) W) 1)
    (ha : localResolutionEdge f I W 1 (CochainCocycle.cocycleClass _ 1 a) =
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map (homOfLE (show W ≤ ⊤ from le_top)).op s) :
    TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W _
      (freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) W 1 a ≫
        (CategoryTheory.Sheaf.Leray.pushedResolution f I).homologyπ 1) =
      ((CategoryTheory.Sheaf.Leray.pushedResolution f I).homology 1).obj.map
        (homOfLE (show W ≤ ⊤ from le_top)).op
        ((CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
          (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op ⊤) s) := by
  rw [← localResolutionEdge_cocycleClass f I W a, ha]
  exact ConcreteCategory.congr_hom ((CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
    (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.naturality
      (homOfLE (show W ≤ ⊤ from le_top)).op) s

open CategoryTheory.Abelian.ExtTransgression in
/-- From local lifts `aU`, `aV` of a global section `s` of `R¹f_*ℤ_X`, a morphism from the
Mayer–Vietoris sequence `0 → ℤ_{U∩V} → ℤ_U ⊕ ℤ_V → ℤ_{U∪V} → 0` to `0 → B¹ → Z¹ → H¹ → 0` of
`f_*I`, given on `ℤ_U ⊕ ℤ_V` by the two lifts and on `ℤ_{U∪V}` by `s`. -/
theorem exists_mayerVietoris_second {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (U V : Opens Y)
    (hUV : U ⊔ V = ⊤)
    (s : (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 1).obj.obj (op ⊤))
    (aU : CochainCocycle.Cocycle (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) U) 1)
    (aV : CochainCocycle.Cocycle (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) V) 1)
    (haU : localResolutionEdge f I U 1 (CochainCocycle.cocycleClass _ 1 aU) =
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op s)
    (haV : localResolutionEdge f I V 1 (CochainCocycle.cocycleClass _ 1 aV) =
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
        (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map (homOfLE (show V ≤ ⊤ from le_top)).op s) :
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) :=
      (Opens.mayerVietorisSquare U V).shortComplex
    let freeMap : Opens Y ⥤ TopCat.Sheaf AddCommGrpCat.{0} Y := (yoneda ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    ∃ φ : S ⟶ (homologyTwoStepResolution (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).second,
      S.f ≫ φ.τ₂ = freeMap.map (homOfLE inf_le_left : U ⊓ V ⟶ U) ≫
          freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) U 1 aU -
        freeMap.map (homOfLE inf_le_right : U ⊓ V ⟶ V) ≫
          freeCycle (CategoryTheory.Sheaf.Leray.pushedResolution f I) V 1 aV ∧
      TopCat.ConstantSheaf.integralHomGlobalEquiv Y _
        (TopCat.Sheaf.OpenRestriction.terminalUnit Y ≫
          freeMap.map (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens Y) ⟶ U ⊔ V) ≫ φ.τ₃) =
        (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
          (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op ⊤) s := by
  intro S freeMap
  have hS : S.ShortExact := (Opens.mayerVietorisSquare U V).shortComplex_shortExact
  have hthin : ∀ {W₁ W₂ W₃ : Opens Y} (a : W₁ ⟶ W₂) (b : W₂ ⟶ W₃) (c : W₁ ⟶ W₃),
      freeMap.map a ≫ freeMap.map b = freeMap.map c := fun a b c => by
    rw [← Functor.map_comp]; congr 1
  have hnat : ∀ {W W' : Opens Y} (i : W ⟶ W') {G : TopCat.Sheaf AddCommGrpCat.{0} Y}
      (h : TopCat.Sheaf.OpenRestriction.freeOpen W' ⟶ G),
      TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W G (freeMap.map i ≫ h) =
        G.obj.map i.op (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W' G h) :=
    fun i _ h => TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality_open i _ h
  let K := CategoryTheory.Sheaf.Leray.pushedResolution f I
  obtain ⟨inl, hinl⟩ : ∃ inl : TopCat.Sheaf.OpenRestriction.freeOpen U ⟶ S.X₂,
      inl = biprod.inl (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) := ⟨_, rfl⟩
  obtain ⟨inr, hinr⟩ : ∃ inr : TopCat.Sheaf.OpenRestriction.freeOpen V ⟶ S.X₂,
      inr = biprod.inr (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτU, hτV⟩ : ∃ τ₂ : S.X₂ ⟶ K.cycles 1,
      inl ≫ τ₂ = freeCycle K U 1 aU ∧ inr ≫ τ₂ = freeCycle K V 1 aV := by
    subst hinl hinr
    exact ⟨biprod.desc (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
      (freeCycle K U 1 aU) (freeCycle K V 1 aV),
      biprod.inl_desc (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _,
      biprod.inr_desc (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _⟩
  have hgU : inl ≫ S.g = freeMap.map (homOfLE le_sup_left : U ⟶ U ⊔ V) := by
    subst hinl; exact biprod.inl_desc (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _
  have hgV : inr ≫ S.g = freeMap.map (homOfLE le_sup_right : V ⟶ U ⊔ V) := by
    subst hinr; exact biprod.inr_desc (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _
  have hf : ∀ {G : TopCat.Sheaf AddCommGrpCat.{0} Y} (c : S.X₂ ⟶ G), S.f ≫ c =
      freeMap.map (homOfLE inf_le_left : U ⊓ V ⟶ U) ≫ inl ≫ c -
      freeMap.map (homOfLE inf_le_right : U ⊓ V ⟶ V) ≫ inr ≫ c := by
    intro G c
    subst hinl hinr
    have key : ∀ {C : Type 1} [Category.{0} C] [Preadditive C] {P Q R T : C}
        [HasBinaryBiproduct Q R] (a : P ⟶ Q) (b : P ⟶ R) (h : Q ⊞ R ⟶ T),
        biprod.lift a (-b) ≫ h = a ≫ biprod.inl ≫ h - b ≫ biprod.inr ≫ h := by
      intros; simp [biprod.lift_eq, sub_eq_add_neg]
    exact key (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _ c
  let σt := (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
    (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op ⊤) s
  let T₃ : S.X₃ ⟶ K.homology 1 := (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊔ V) _).symm
    ((K.homology 1).obj.map (homOfLE le_top : U ⊔ V ⟶ ⊤).op σt)
  have hT : ∀ {W : Opens Y} (i : W ⟶ U ⊔ V),
      TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W _ (freeMap.map i ≫ T₃) =
        (K.homology 1).obj.map (homOfLE le_top : W ⟶ ⊤).op σt := by
    intro W i
    rw [hnat, AddEquiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom ((K.homology 1).obj.map_comp _ _).symm σt).trans rfl
  have hπ : ∀ {W : Opens Y} (i : W ⟶ U ⊔ V)
      (a : CochainCocycle.Cocycle (sections K W) 1)
      (ha : localResolutionEdge f I W 1 (CochainCocycle.cocycleClass _ 1 a) =
        (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
          (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map (homOfLE (show W ≤ ⊤ from le_top)).op s),
      freeMap.map i ≫ T₃ = freeCycle K W 1 a ≫ K.homologyπ 1 := by
    intro W i a ha
    apply (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv W _).injective
    exact (hT i).trans (freeCycle_homologyπ f I W s a ha).symm
  let R := homologyTwoStepResolution K 0
  have hcomm : S.g ≫ T₃ = τ₂ ≫ R.second.g := by
    change S.g ≫ T₃ = τ₂ ≫ K.homologyπ 1
    have hext : ∀ {G : TopCat.Sheaf AddCommGrpCat.{0} Y} (u v : S.X₂ ⟶ G),
        inl ≫ u = inl ≫ v → inr ≫ u = inr ≫ v → u = v := by
      intro G u v h1 h2
      subst hinl hinr
      exact biprod.hom_ext' (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) _ _ h1 h2
    apply hext
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T₃) hgU)).trans
        ((hπ _ aU haU).trans ((congrArg (· ≫ K.homologyπ 1) hτU.symm).trans (Category.assoc _ _ _)))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T₃) hgV)).trans
        ((hπ _ aV haV).trans ((congrArg (· ≫ K.homologyπ 1) hτV.symm).trans (Category.assoc _ _ _)))
  have hR2 := R.second_shortExact
  let τ₁ : S.X₁ ⟶ R.second.X₁ := hR2.exact.lift (S.f ≫ τ₂)
    ((Category.assoc _ _ _).trans ((congrArg (S.f ≫ ·) hcomm.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T₃) S.zero).trans zero_comp))))
  have h₁ : τ₁ ≫ R.second.f = S.f ≫ τ₂ := hR2.exact.lift_f _ _
  refine ⟨{ τ₁ := τ₁, τ₂ := τ₂, τ₃ := T₃, comm₁₂ := h₁, comm₂₃ := hcomm.symm }, ?_, ?_⟩
  · refine (hf τ₂).trans ?_
    rw [hτU, hτV]
  · change TopCat.ConstantSheaf.integralHomGlobalEquiv Y _
      (TopCat.Sheaf.OpenRestriction.terminalUnit Y ≫ (freeMap.map
        (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens Y) ⟶ U ⊔ V) ≫ T₃)) = σt
    rw [TopCat.Sheaf.OpenRestriction.terminalUnit_comp, AddEquiv.apply_symm_apply]
    refine (hT _).trans ?_
    have hid : (homOfLE le_top : (⊤ : Opens Y) ⟶ ⊤) = 𝟙 _ := Subsingleton.elim _ _
    rw [hid]
    exact ConcreteCategory.congr_hom ((K.homology 1).obj.map_id _) σt

open CategoryTheory.Abelian.ExtTransgression in
/-- The first comparison for the base: a morphism from `0 → R⁰ → (f_*I)⁰/B⁰ → B¹ → 0` to the
augmentation `0 → ℤ_Y → J⁰ → Z¹J → 0` lying under the unit, which sends a boundary map of the form
`c ≫ γ + k ≫ d` to `c` up to a coboundary of `J`. -/
theorem exists_baseFirstComparison {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [IsIso (constantBaseUnit f)]
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (γ : J.cocomplex ⟶ CategoryTheory.Sheaf.Leray.pushedResolution f I)
    (hγ : J.ι.f 0 ≫ γ.f 0 =
      TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0)) :
    ∃ ψ : (homologyTwoStepResolution (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).first ⟶
        J.augmentationComplex,
      ψ.τ₁ ≫ constantBaseUnit f = (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 0).inv ∧
      ∀ {P : TopCat.Sheaf AddCommGrpCat.{0} Y} (c : P ⟶ J.cocomplex.cycles 1)
        (k : P ⟶ (CategoryTheory.Sheaf.Leray.pushedResolution f I).X 0)
        (b : P ⟶ (homologyTwoStepResolution (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).boundary),
        b ≫ kernel.ι (homologyTwoStepResolution
            (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).complex.g =
          c ≫ HomologicalComplex.cyclesMap γ 1 +
            k ≫ (CategoryTheory.Sheaf.Leray.pushedResolution f I).toCycles 0 1 →
        ∃ g : P ⟶ J.cocomplex.X 0, (b ≫ ψ.τ₃) ≫ J.cocomplex.iCycles 1 =
          c ≫ J.cocomplex.iCycles 1 + g ≫ J.cocomplex.d 0 1 := by
  let K := CategoryTheory.Sheaf.Leray.pushedResolution f I
  let R := homologyTwoStepResolution K 0
  let e₀ := CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
    (TopCat.ConstantSheaf.integralSheaf X) I 0
  have hJ1 : IsZero (J.cocomplex.homology 1) :=
    ((J.cocomplex.exactAt_iff' 0 1 2 (by simp) (by simp)).mpr (J.exact_succ 0)).isZero_homology
  let ρ : TopCat.ConstantSheaf.integralSheaf Y ⟶ R.F := constantBaseUnit f ≫ e₀.hom
  let τ₁ : R.F ⟶ TopCat.ConstantSheaf.integralSheaf Y := e₀.inv ≫ inv (constantBaseUnit f)
  have hρ : ρ ≫ τ₁ = 𝟙 _ := by
    change (constantBaseUnit f ≫ e₀.hom) ≫ e₀.inv ≫ inv (constantBaseUnit f) = _
    simp
  have hq : J.augmentationComplex.f ≫ γ.f 0 ≫ K.pOpcycles 0 = ρ ≫ R.ι := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ K.pOpcycles 0) ((Category.assoc _ _ _).trans
      ((congrArg _ hγ).trans (Category.id_comp _)))).trans ?_
    exact (constantBaseUnit_homologyι f I).symm
  have hZ : HomologicalComplex.cyclesMap γ 1 ≫ R.complex.g = 0 := by
    change HomologicalComplex.cyclesMap γ 1 ≫ K.homologyπ 1 = 0
    rw [← HomologicalComplex.homologyπ_naturality,
      show J.cocomplex.homologyπ 1 = 0 from hJ1.eq_of_tgt _ _, zero_comp]
  have hqZ : J.cocomplex.toCycles 0 1 ≫ HomologicalComplex.cyclesMap γ 1 =
      (γ.f 0 ≫ K.pOpcycles 0) ≫ R.complex.f := by
    change _ = (γ.f 0 ≫ K.pOpcycles 0) ≫ K.opcyclesToCycles 0 1
    rw [Category.assoc, HomologicalComplex.pOpcycles_opcyclesToCycles, ← cancel_mono (K.iCycles 1),
      Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i_assoc,
      Category.assoc, HomologicalComplex.toCycles_i, γ.comm]
  obtain ⟨ψ, hψ₁, hψ⟩ := InjectiveResolution.exists_first_comparison J R ρ τ₁ hρ
    (γ.f 0 ≫ K.pOpcycles 0) (HomologicalComplex.cyclesMap γ 1) hq hZ hqZ
  refine ⟨ψ, ?_, fun c k b hb => hψ c (k ≫ K.pOpcycles 0) b ?_⟩
  · rw [hψ₁]
    change (e₀.inv ≫ inv (constantBaseUnit f)) ≫ constantBaseUnit f = e₀.inv
    simp
  · refine hb.trans (congrArg (fun x => c ≫ HomologicalComplex.cyclesMap γ 1 + x) ?_)
    exact ((Category.assoc _ _ _).trans
      (congrArg (k ≫ ·) (HomologicalComplex.pOpcycles_opcyclesToCycles K 0 1))).symm

/-- If the restrictions of two cocycles to `U ∩ V` differ by the image of a cocycle under `γ` in
cohomology, they differ by it up to the coboundary of a `0`-cochain. -/
theorem exists_overlap_primitive {Y : TopCat.{0}}
    {J K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ} (γ : J ⟶ K) (U V : Opens Y)
    (aU : CochainCocycle.Cocycle (sections K U) 1) (aV : CochainCocycle.Cocycle (sections K V) 1)
    (cz : CochainCocycle.Cocycle (sections J (U ⊓ V)) 1)
    (h : HomologicalComplex.homologyMap (restriction K inf_le_left) 1
        (CochainCocycle.cocycleClass _ 1 aU) -
      HomologicalComplex.homologyMap (restriction K inf_le_right) 1
        (CochainCocycle.cocycleClass _ 1 aV) =
      HomologicalComplex.homologyMap (sectionsMap γ (U ⊓ V)) 1
        (CochainCocycle.cocycleClass _ 1 cz)) :
    ∃ k : (sections K (U ⊓ V)).X 0, (sections K (U ⊓ V)).d 0 1 k =
      (restriction K inf_le_left).f 1 aU.1 - (restriction K inf_le_right).f 1 aV.1 -
        (sectionsMap γ (U ⊓ V)).f 1 cz.1 := by
  have e1 := CochainCocycle.cohomologyHom_cocycleClass 1 (restriction K (inf_le_left : U ⊓ V ≤ U)) aU
  have e2 := CochainCocycle.cohomologyHom_cocycleClass 1 (restriction K (inf_le_right : U ⊓ V ≤ V)) aV
  have e3 := CochainCocycle.cohomologyHom_cocycleClass 1 (sectionsMap γ (U ⊓ V)) cz
  have h' : CochainCocycle.cocycleClass _ (0 + 1)
      (CochainCocycle.mapCocycle 1 (restriction K inf_le_left) aU -
        CochainCocycle.mapCocycle 1 (restriction K inf_le_right) aV) =
      CochainCocycle.cocycleClass _ (0 + 1) (CochainCocycle.mapCocycle 1 (sectionsMap γ (U ⊓ V)) cz) := by
    rw [map_sub]
    exact ((congrArg₂ (· - ·) e1.symm e2.symm).trans h).trans e3
  obtain ⟨b, hb⟩ := (CochainCocycle.cocycleClass_eq_iff_succ _ 0 _ _).mp h'
  exact ⟨b, hb⟩

/-- The cocycle relation `aU|_{U∩V} - aV|_{U∩V} = γ(c) + d k` as an identity of maps out of the
free sheaf on `U ∩ V` into the cycles. -/
theorem freeCycle_overlap {Y : TopCat.{0}}
    {J K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ} (γ : J ⟶ K) (U V : Opens Y)
    (aU : CochainCocycle.Cocycle (sections K U) 1) (aV : CochainCocycle.Cocycle (sections K V) 1)
    (cz : CochainCocycle.Cocycle (sections J (U ⊓ V)) 1) (k : (sections K (U ⊓ V)).X 0)
    (hk : (sections K (U ⊓ V)).d 0 1 k =
      (restriction K inf_le_left).f 1 aU.1 - (restriction K inf_le_right).f 1 aV.1 -
        (sectionsMap γ (U ⊓ V)).f 1 cz.1) :
    let freeMap : Opens Y ⥤ TopCat.Sheaf AddCommGrpCat.{0} Y := (yoneda ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    freeMap.map (homOfLE inf_le_left : U ⊓ V ⟶ U) ≫ freeCycle K U 1 aU -
        freeMap.map (homOfLE inf_le_right : U ⊓ V ⟶ V) ≫ freeCycle K V 1 aV =
      freeCycle J (U ⊓ V) 1 cz ≫ HomologicalComplex.cyclesMap γ 1 +
        (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 0)).symm k ≫ K.toCycles 0 1 := by
  intro freeMap
  rw [← cancel_mono (K.iCycles 1)]
  apply (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 1)).injective
  simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, freeCycle,
    HomologicalComplex.liftCycles_i, HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.toCycles_i, map_sub, map_add]
  have n1 := TopCat.Sheaf.OpenRestriction.freeHomAddEquiv_naturality_open
    (homOfLE inf_le_left : U ⊓ V ⟶ U) (K.X 1)
    ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X 1)).symm aU.1)
  have n2 := TopCat.Sheaf.OpenRestriction.freeHomAddEquiv_naturality_open
    (homOfLE inf_le_right : U ⊓ V ⟶ V) (K.X 1)
    ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv V (K.X 1)).symm aV.1)
  have r1 : TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 1)
      ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (J.X 1)).symm cz.1 ≫ γ.f 1) =
      (sectionsMap γ (U ⊓ V)).f 1 cz.1 :=
    (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality _ _ _).trans
      (congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (J.X 1)).apply_symm_apply _))
  have r2 : TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 1)
      ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 0)).symm k ≫ K.d 0 1) =
      (sections K (U ⊓ V)).d 0 1 k :=
    (TopCat.Sheaf.OpenRestriction.freeHomEquiv_naturality _ _ _).trans
      (congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 0)).apply_symm_apply _))
  refine (congrArg₂ (· - ·)
    (n1.trans (congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv U (K.X 1)).apply_symm_apply _)))
    (n2.trans (congrArg _ ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv V (K.X 1)).apply_symm_apply _)))).trans ((?_ : _ = _).trans (congrArg₂ (· + ·) r1.symm r2.symm))
  change (restriction K inf_le_left).f 1 aU.1 - (restriction K inf_le_right).f 1 aV.1 =
    (sectionsMap γ (U ⊓ V)).f 1 cz.1 + (sections K (U ⊓ V)).d 0 1 k
  rw [hk]
  abel

/-- The global two-open transgression in Yoneda form: minus the product of the terminal unit,
the inclusion `ℤ_⊤ → ℤ_{U∪V}` and the Mayer–Vietoris extension class with the given class. -/
theorem globalTransgressionBoundary_eq_neg {Y : TopCat.{0}} (U V : Opens Y) (hUV : U ⊔ V = ⊤)
    (h : CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf Y) 1 (U ⊓ V)) :
    (globalTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h :
      CategoryTheory.Abelian.Ext.{0} (TopCat.ConstantSheaf.integralSheaf Y)
        (TopCat.ConstantSheaf.integralSheaf Y) 2) =
      -(CategoryTheory.Abelian.Ext.mk₀ (TopCat.Sheaf.OpenRestriction.terminalUnit Y)).comp
        ((CategoryTheory.Abelian.Ext.mk₀
          ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
            presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} : Opens Y ⥤
              TopCat.Sheaf AddCommGrpCat.{0} Y).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens Y) ⟶ U ⊔ V))).comp
          ((Opens.mayerVietorisSquare U V).shortComplex_shortExact.extClass.comp h (by omega))
          (zero_add 2)) (zero_add 2) :=
  (terminalCohomologyEquiv_apply _ 2
      (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h)).trans
    ((congrArg (fun y => (CategoryTheory.Abelian.Ext.mk₀
        (TopCat.Sheaf.OpenRestriction.terminalUnit Y)).comp y (zero_add 2))
      (sheafTransgressionBoundary_apply _ U V hUV h
        (Opens.mayerVietorisSquare U V).shortComplex_shortExact)).trans
      (CategoryTheory.Abelian.Ext.comp_neg _ _ _))

open CategoryTheory.Abelian.ExtTransgression in
/-- The transgression of a global section `s` of `R¹f_*ℤ_X`, computed from a morphism `φ` from the
Mayer–Vietoris sequence to `0 → B¹ → Z¹ → H¹ → 0` of `f_*I` realising `s` on `ℤ_{U∪V}`, and a
morphism `ψ` from `0 → R⁰ → (f_*I)⁰/B⁰ → B¹ → 0` to the augmentation of `J` lying under the unit,
is the image under the unit of the transgression of the class of `φ.τ₁ ≫ ψ.τ₃`. -/
theorem resolutionTransgression_eq_of_comparisons {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (U V : Opens Y) (hUV : U ⊔ V = ⊤)
    (s : (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) 1).obj.obj (op ⊤))
    (h : CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf Y) 1 (U ⊓ V))
    (φ : (Opens.mayerVietorisSquare U V).shortComplex ⟶
      (homologyTwoStepResolution (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).second)
    (ψ : (homologyTwoStepResolution (CategoryTheory.Sheaf.Leray.pushedResolution f I) 0).first ⟶
        J.augmentationComplex)
    (hψ₁ : ψ.τ₁ ≫ constantBaseUnit f = (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
        (TopCat.ConstantSheaf.integralSheaf X) I 0).inv)
    (hφ₃ : TopCat.ConstantSheaf.integralHomGlobalEquiv Y _
        (TopCat.Sheaf.OpenRestriction.terminalUnit Y ≫
          (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
            presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} : Opens Y ⥤
              TopCat.Sheaf AddCommGrpCat.{0} Y).map
            (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens Y) ⟶ U ⊔ V) ≫ φ.τ₃) =
        (CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
          (TopCat.ConstantSheaf.integralSheaf X) I 1).hom.hom.app (op ⊤) s)
    (hcls : J.extMk ((φ.τ₁ ≫ ψ.τ₃) ≫ J.cocomplex.iCycles 1) 2 rfl
        ((Category.assoc _ _ _).trans ((congrArg (fun y => (φ.τ₁ ≫ ψ.τ₃) ≫ y)
          (J.cocomplex.iCycles_d 1 2)).trans Limits.comp_zero)) =
      (h : CategoryTheory.Abelian.Ext.{0}
        (TopCat.Sheaf.OpenRestriction.freeOpen (U ⊓ V)) (TopCat.ConstantSheaf.integralSheaf Y) 1)) :
    CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I 0
      ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm s) =
    CategoryTheory.Sheaf.H.map (constantBaseUnit f) 2
      (globalTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h) := by
  let K := CategoryTheory.Sheaf.Leray.pushedResolution f I
  let e₁ := CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
    (TopCat.ConstantSheaf.integralSheaf X) I 1
  let e₀ := CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f
    (TopCat.ConstantSheaf.integralSheaf X) I 0
  let x := (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm s
  let t : TopCat.ConstantSheaf.integralSheaf Y ⟶ K.homology 1 :=
    CategoryTheory.Abelian.Ext.addEquiv₀ (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
      x ≫ e₁.hom
  have ht : TopCat.Sheaf.OpenRestriction.terminalUnit Y ≫
      (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
        presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} : Opens Y ⥤
          TopCat.Sheaf AddCommGrpCat.{0} Y).map
        (homOfLE (le_of_eq hUV.symm) : (⊤ : Opens Y) ⟶ U ⊔ V) ≫ φ.τ₃ = t := by
    apply (TopCat.ConstantSheaf.integralHomGlobalEquiv Y _).injective
    refine hφ₃.trans ?_
    refine Eq.trans ?_ (TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality Y _ _).symm
    refine congrArg _ ?_
    refine Eq.trans ?_ (integralHomGlobalEquiv_addEquiv₀ _ x).symm
    exact ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).apply_symm_apply s).symm
  have key := InjectiveResolution.connectingTwo_comp_eq_neg J
    (homologyTwoStepResolution K 0) (Opens.mayerVietorisSquare U V).shortComplex_shortExact φ ψ
    (TopCat.Sheaf.OpenRestriction.terminalUnit Y) _ t ht _ hcls
  refine (CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution_apply_eq_connectingTwo
    f I 0 x).trans ?_
  change ((homologyTwoStepResolution K 0).connectingTwo (TopCat.ConstantSheaf.integralSheaf Y)
    (CategoryTheory.Abelian.Ext.mk₀ t)).comp (CategoryTheory.Abelian.Ext.mk₀ e₀.inv) (add_zero 2) = _
  rw [← hψ₁, ← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,
    ← CategoryTheory.Abelian.Ext.comp_assoc_of_third_deg_zero, key]
  have hG := globalTransgressionBoundary_eq_neg U V hUV h
  refine Eq.trans ?_ (CategoryTheory.Sheaf.H.map_apply (constantBaseUnit f) _).symm
  refine Eq.trans ?_ (congrArg (fun y => CategoryTheory.Abelian.Ext.comp y
    (CategoryTheory.Abelian.Ext.mk₀ (constantBaseUnit f)) (add_zero 2)) hG).symm
  rfl

open CategoryTheory.Abelian.ExtTransgression in
/-- **The literal `d₂` of a two-open clutching.** Let `γ : J → f_*I` lie over the unit
`ℤ_Y → f_*ℤ_X`, which is an isomorphism onto `R⁰f_*ℤ_X`. If `α`, `β` are local classes on `U`, `V`
lifting a global section `s` of `R¹f_*ℤ_X`, whose difference on `U ∩ V` is the image of a class `h`
of `H¹(U ∩ V, ℤ)`, then the transgression of `s` is the image under the unit of the two-open
transgression of `h`. -/
theorem literalD2_clutching {X Y : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [IsIso (constantBaseUnit f)]
    (J : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf Y))
    (γ : J.cocomplex ⟶ CategoryTheory.Sheaf.Leray.pushedResolution f I)
    (hγ : J.ι.f 0 ≫ γ.f 0 =
      TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) f ≫
        (CategoryTheory.Sheaf.Leray.pushforward f).map (I.ι.f 0))
    (U V : Opens Y) (hUV : U ⊔ V = ⊤)
    (s : (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1).obj.obj (op ⊤))
    (α : (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) U).homology 1)
    (β : (sections (CategoryTheory.Sheaf.Leray.pushedResolution f I) V).homology 1)
    (hα : localResolutionEdge f I U 1 α =
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map
        (homOfLE (show U ≤ ⊤ from le_top)).op s)
    (hβ : localResolutionEdge f I V 1 β =
      (CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) 1).obj.map
        (homOfLE (show V ≤ ⊤ from le_top)).op s)
    (h : CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf Y) 1 (U ⊓ V))
    (hoverlap : HomologicalComplex.homologyMap
        (restriction (CategoryTheory.Sheaf.Leray.pushedResolution f I) inf_le_left) 1 α -
      HomologicalComplex.homologyMap
        (restriction (CategoryTheory.Sheaf.Leray.pushedResolution f I) inf_le_right) 1 β =
        localResolutionBaseClass f I J γ (U ⊓ V) h) :
    CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I 0
      ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm s) =
    CategoryTheory.Sheaf.H.map (constantBaseUnit f) 2
      (globalTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf Y) U V hUV h) := by
  let K := CategoryTheory.Sheaf.Leray.pushedResolution f I
  obtain ⟨aU, rfl⟩ := CochainCocycle.cocycleClass_surjective (sections K U) 1 α
  obtain ⟨aV, rfl⟩ := CochainCocycle.cocycleClass_surjective (sections K V) 1 β
  obtain ⟨cz, hcz⟩ := CochainCocycle.cocycleClass_surjective (sections J.cocomplex (U ⊓ V)) 1
    ((sectionsCohomologyEquiv J (U ⊓ V) 0).symm h)
  have hov : HomologicalComplex.homologyMap (restriction K (inf_le_left : U ⊓ V ≤ U)) 1
        (CochainCocycle.cocycleClass _ 1 aU) -
      HomologicalComplex.homologyMap (restriction K (inf_le_right : U ⊓ V ≤ V)) 1
        (CochainCocycle.cocycleClass _ 1 aV) =
      HomologicalComplex.homologyMap (sectionsMap γ (U ⊓ V)) 1
        (CochainCocycle.cocycleClass _ 1 cz) := by
    refine hoverlap.trans ?_
    rw [hcz]
    rfl
  obtain ⟨k, hk⟩ := exists_overlap_primitive γ U V aU aV cz hov
  have hfo := freeCycle_overlap γ U V aU aV cz k hk
  obtain ⟨φ, hφ₂, hφ₃⟩ := exists_mayerVietoris_second f I U V hUV s aU aV hα hβ
  obtain ⟨ψ, hψ₁, hψ⟩ := exists_baseFirstComparison f I J γ hγ
  obtain ⟨g, hg⟩ := hψ (freeCycle J.cocomplex (U ⊓ V) 1 cz)
    ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (K.X 0)).symm k) φ.τ₁
    (φ.comm₁₂.trans (hφ₂.trans hfo))
  have hcls : J.extMk ((φ.τ₁ ≫ ψ.τ₃) ≫ J.cocomplex.iCycles 1) 2 rfl (by simp) =
      (h : CategoryTheory.Abelian.Ext.{0}
        (TopCat.Sheaf.OpenRestriction.freeOpen (U ⊓ V)) (TopCat.ConstantSheaf.integralSheaf Y) 1) := by
    have hc : freeCycle J.cocomplex (U ⊓ V) 1 cz ≫ J.cocomplex.iCycles 1 =
        (TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (J.cocomplex.X 1)).symm cz.1 :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    refine (InjectiveResolution.extMk_eq_of_eq_add_d J
      ((TopCat.Sheaf.OpenRestriction.freeHomAddEquiv (U ⊓ V) (J.cocomplex.X 1)).symm cz.1) _ g
      (hg.trans (congrArg (· + g ≫ J.cocomplex.d 0 1) hc)) 2 rfl
      (freeHom_symm_cocycle_comp_d J.cocomplex (U ⊓ V) 1 cz) _).trans ?_
    refine (sectionsCohomologyEquiv_cocycleClass J (U ⊓ V) 0 cz).symm.trans ?_
    rw [hcz, AddEquiv.apply_symm_apply]
  exact resolutionTransgression_eq_of_comparisons f I J U V hUV s h φ ψ hψ₁ hφ₃ hcls

/-- The orientation coordinate `H²(X, ℤ) ≃ ℤ` of a sphere covered by two contractible opens, on
the sheaf cohomology of `X`: `H²(X, ℤ) ≃ H²(⊤, ℤ)` followed by `sphereOrientationCoordinate`. -/
def globalSphereOrientationCoordinate {X : TopCat.{0}} [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (hLC : LocallyContractibleSpace X)
    (hS : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    [ContractibleSpace U] [ContractibleSpace V]
    (θ : ℤ ≃+ CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) 1 (U ⊓ V)) :
    CategoryTheory.Sheaf.H.{0} (TopCat.ConstantSheaf.integralSheaf X) 2 ≃+ ℤ :=
  (TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv (TopCat.ConstantSheaf.integralSheaf X) 2).symm.trans
    (sphereOrientationCoordinate hLC hS U V hUV θ)

/-- The global transgression of the chosen generator has orientation coordinate `1`. -/
theorem globalSphereOrientationCoordinate_primitive {X : TopCat.{0}} [T2Space X] [∀ W : Opens X, ParacompactSpace W]
    (hLC : LocallyContractibleSpace X)
    (hS : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (U V : Opens X) (hUV : U ⊔ V = ⊤)
    [ContractibleSpace U] [ContractibleSpace V]
    (θ : ℤ ≃+ CategoryTheory.Sheaf.H'.{0} (TopCat.ConstantSheaf.integralSheaf X) 1 (U ⊓ V)) :
    globalSphereOrientationCoordinate hLC hS U V hUV θ
      (globalTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf X) U V hUV (θ 1)) = 1 := by
  change sphereOrientationCoordinate hLC hS U V hUV θ
    ((TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2).symm
      (TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv _ 2
        (sheafTransgressionBoundary (TopCat.ConstantSheaf.integralSheaf X) U V hUV (θ 1)))) = 1
  rw [AddEquiv.symm_apply_apply]
  exact sphereOrientationCoordinate_primitive hLC hS U V hUV θ

end CategoryTheory.CochainComplex.MappingFibre
