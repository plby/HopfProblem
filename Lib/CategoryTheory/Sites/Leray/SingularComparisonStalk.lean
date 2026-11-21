/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularCechCup
public import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CanonicalPositive
public import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
public import Lib.AlgebraicTopology.SingularCochains.CoefficientIso
import Lib.CategoryTheory.Sites.Leray.SheafificationNeighborhoodGerm
import Lib.Algebra.Homology.FunctorCoherence

/-!
# The singular comparison on germs

Let `f : X → Y` be continuous, `X` locally contractible, and `I^•` an injective resolution of
`ℤ_X`. A singular class `α ∈ Hⁿ⁺¹(f⁻¹V; ℤ)` gives the sheaf class `a ∈ Hⁿ⁺¹(f⁻¹V; ℤ_X)` through
the comparison `C^•(f⁻¹V) → Γ(f⁻¹V, 𝒮^•_X) → Γ(f⁻¹V, I^•)` and the identification of the
cohomology of `Γ(f⁻¹V, I^•)` with sheaf cohomology (`singularToSheafClass`).

`singularToSheafClass_neighborhoodGerm`: the germ at `y ∈ V` of `a`, read in the stalk of
`Rⁿ⁺¹f_*ℤ_X`, is the germ of the image of `α` under the cohomology unit
`Hⁿ⁺¹(f⁻¹V; ℤ) → Γ(V, Rⁿ⁺¹f_*ℤ_X)`. Both are the class of the same local representative in
`Hⁿ⁺¹(Γ(f⁻¹V, I^•))`; the stalk of `Rⁿ⁺¹f_*ℤ_X` is the stalk of the sheafification of the
presheaf `V ↦ Hⁿ⁺¹(Γ(f⁻¹V, I^•))` (Hartshorne III.8.1, II.1.2).

`fibreInPreimage` is the inclusion of the point fibre `f⁻¹{y}` into `f⁻¹V`.

`singularToSheafClass_fibreRestriction`: restricted to the fibre `f⁻¹{y}` and read in singular
cohomology, `a` is the restriction of `α` to the fibre, with coefficients carried along
`ℤ ≅ ULift ℤ`; no sign enters.  Two squares give this.  First, the comparison of the
singular-cochain resolution `𝒮^•` of `ℤ_X` with `I^•` over the coefficient identification
`ℤ_X ≅ (ULift ℤ)_X` (`singularResolutionHom`) is compatible with dimension shifting, so `a` is the
singular-resolution class of the sheafified representative of `α` in
`Extⁿ⁺¹(ℤ_{f⁻¹V}, ℤ_X)`, followed by the coefficient identification (`singularToSheafClass_eq`).
Second, the inverse image along the fibre inclusion is compatible with the singular-resolution
identifications on `f⁻¹V` and on the fibre; on cochains it is the pullback along the inclusion of
the fibre into `f⁻¹V` (`constantSheafCohomologyIsoSingular_comparison`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Sheaf.Leray
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
open CategoryTheory.Sheaf.Leray.SingularComparison
open scoped ContinuousMap

universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The sheaf class `a ∈ Hⁿ⁺¹(f⁻¹V; ℤ_X)` of a singular class `α ∈ Hⁿ⁺¹(f⁻¹V; ℤ)`: the cohomology
of the comparison `C^•(f⁻¹V) → Γ(V, f_*I^•)` followed by the identification of
`Hⁿ⁺¹(Γ(f⁻¹V, I^•))` with sheaf cohomology. -/
def singularToSheafClass {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    (V : Opens Y) (n : ℕ) :
    (preCohomology f (n + 1)).obj (op V) →+
      CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.integralSheaf X) (n + 1)
        ((Opens.map f).obj V) :=
  ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V) ≫
    (canonicalResolutionCohomologyNormalizationPositive f I n).hom.app (op V)).hom

/-- The inclusion of the point fibre `f⁻¹{y}` into the inverse image `f⁻¹V` of an open
neighbourhood of `y`. -/
def fibreInPreimage {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y)
    (V : Opens Y) (hy : y ∈ V) : C(Fibre f y, (Opens.map f).obj V) :=
  ⟨fun t => ⟨t.1, by change f t.1 ∈ V; rw [t.2]; exact hy⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The germ at `y` of the sheaf class of a singular class `α`, in the stalk of `Rⁿ⁺¹f_*ℤ_X`,
is the germ of the cohomology unit of `α`. -/
theorem singularToSheafClass_neighborhoodGerm {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] [T1Space Y]
    (y : Y) (V : Opens Y) (hy : y ∈ V) (n : ℕ)
    (α : (preCohomology f (n + 1)).obj (op V)) :
    neighborhoodGerm f y (AddCommGrpCat.of (ULift.{0} ℤ)) I (n + 1)
      (canonicalResolutionCohomologyNormalizationPositive f I n) V hy
      (singularToSheafClass f hLC I V n α) =
    (higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) (n + 1)).presheaf.germ V y hy
      ((cohomologyUnit f hLC I (n + 1)).app (op V) α) := by
  refine derivedNeighborhoodGerm_eq_germ_of_localRepresentative f
    (TopCat.ConstantSheaf.integralSheaf X) I (n + 1)
    (canonicalResolutionCohomologyNormalizationPositive f I n) le_rfl
    ((cohomologyUnit f hLC I (n + 1)).app (op V) α)
    ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V) α)
    ?_ y hy
  have hinv : (higherDirectImageResolutionSheafificationIso f
        (TopCat.ConstantSheaf.integralSheaf X) I (n + 1)).hom.hom.app (op V)
        ((cohomologyUnit f hLC I (n + 1)).app (op V) α) =
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
        (homologyPresheaf (pushedResolution f I) (n + 1))).app (op V)
        ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V) α) := by
    have key := congrArg (fun φ => φ.hom.app (op V))
      (higherDirectImageResolutionSheafificationIso f
        (TopCat.ConstantSheaf.integralSheaf X) I (n + 1)).inv_hom_id
    simp only [cohomologyUnit]
    exact ConcreteCategory.congr_hom key _
  have hid : (homOfLE (le_refl V)).op = 𝟙 (op V) := rfl
  rw [hinv, hid, Functor.map_id]
  rfl


/-! ## The fibre restriction of the sheaf class -/

section FibreRestriction

open CategoryTheory.Abelian CategoryTheory.Abelian.Ext TopCat.Sheaf.OpenRestriction


/-- The map of indexed resolutions from the singular-cochain resolution of `ℤ_X` to the cycle
tower of an injective resolution `I` of the integral sheaf: the comparison `𝒮^• → I^•` on the
terms, and the coefficient identification `ℤ_X ≅ (ULift ℤ)_X` on the resolved sheaves. -/
def singularResolutionHom {X : TopCat.{0}} (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    AcyclicResolution.Hom (TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hLC)
      (InjectiveResolution.dimensionShiftTower I) :=
  ConstantCohomologyNaturality.homToExactAugmented
    (TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hLC)
    (ExactAugmentedCochainComplex.ofInjectiveResolution I)
    (fun k => (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
      (integerResolution X I)).f k)
    (integerCoefficientIso X).hom
    (fun k => by
      rw [TopCat.SingularCochainSheaf.resolution_d]
      exact (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
        (integerResolution X I)).comm k (k + 1))
    ((TopCat.SingularCochainSheaf.toInjectiveResolution_augmentation X (AddCommGrpCat.of ℤ) hLC
      (integerResolution X I)).trans (by simp [integerResolution]; rfl)).symm

/-- On sections over an open `U`, the singular resolution map followed by `Ext⁰ = Hom` is the
comparison `Γ(U, 𝒮^•) → Γ(U, I^•)` followed by the identification of sections with maps out of
the free sheaf on `U`. -/
theorem singularResolutionHom_sections {X : TopCat.{0}} (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (U : Opens X) :
    (TopCat.SingularCochainSheaf.evaluatedSectionsIso
        (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC) U).inv ≫
      (singularResolutionHom hLC I).evaluatedComplexMap (freeOpen U) ≫
        (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom =
    TopCat.SingularCochainSheaf.sectionsMap X
        (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
          (integerResolution X I)) U ≫
      (homSectionsComplexIso I.cocomplex U).inv := by
  apply HomologicalComplex.hom_ext
  intro k
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  let σ := TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
    (integerResolution X I)
  let E := TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC
  obtain ⟨φ, rfl⟩ := (freeHomEquiv U (E.complex.X k)).surjective s
  have h₁ : (TopCat.SingularCochainSheaf.evaluatedSectionsIso E U).inv.f k
      (freeHomEquiv U (E.complex.X k) φ) = Ext.mk₀ φ := by
    change Ext.addEquiv₀.symm ((freeHomAddEquiv U (E.complex.X k)).symm
      (freeHomEquiv U (E.complex.X k) φ)) = _
    rw [show (freeHomAddEquiv U (E.complex.X k)).symm (freeHomEquiv U (E.complex.X k) φ) = φ from
      (freeHomEquiv U (E.complex.X k)).symm_apply_apply φ]
    rfl
  change (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom.f k
      ((singularResolutionHom hLC I).evaluatedComplexMap (freeOpen U) |>.f k
        ((TopCat.SingularCochainSheaf.evaluatedSectionsIso E U).inv.f k
          (freeHomEquiv U (E.complex.X k) φ))) =
    (homSectionsComplexIso I.cocomplex U).inv.f k
      ((σ.f k).hom.app (op U) (freeHomEquiv U (E.complex.X k) φ))
  rw [h₁]
  let φ' : freeOpen U ⟶ (TopCat.SingularCochainSheaf.complexSheaf X (AddCommGrpCat.of ℤ)).X k := φ
  change Ext.addEquiv₀ ((Ext.mk₀ φ').comp (Ext.mk₀ (σ.f k)) (add_zero 0)) =
    (freeHomAddEquiv U (I.cocomplex.X k)).symm (freeHomEquiv U (I.cocomplex.X k) (φ' ≫ σ.f k))
  rw [Ext.mk₀_comp_mk₀]
  exact (Ext.addEquiv₀.apply_symm_apply _).trans ((freeHomEquiv U _).symm_apply_apply _).symm

/-- The sheafification unit on the singular cochains of an open `U`, as a map into the complex of
sections `Γ(U, 𝒮^•)` of the sheafified singular cochains. -/
def sectionsUnit (X : TopCat.{0}) (A : AddCommGrpCat.{0}) (U : Opens X) :
    AlgebraicTopology.SingularCochains.complex U A ⟶
      TopCat.SingularCochainSheaf.sectionsComplex X
        (TopCat.SingularCochainSheaf.complexSheaf X A) U where
  f k := (TopCat.SingularCochainSheaf.unit X A k).app (op U)
  comm' i j _ := congrArg (fun g => g.app (op U)) (TopCat.SingularCochainSheaf.unit_d X A i j)

/-- Dimension shifting carries the singular-resolution class of a section class `y` to the
class of its image under the comparison `Γ(U, 𝒮^•) → Γ(U, I^•)`. -/
theorem dimensionShiftIso_singularResolution {X : TopCat.{0}} (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] (U : Opens X) (n : ℕ)
    (y : (TopCat.SingularCochainSheaf.sectionsComplex X
      (TopCat.SingularCochainSheaf.complexSheaf X (AddCommGrpCat.of ℤ)) U).homology (n + 1)) :
    (InjectiveResolution.dimensionShiftIso I (freeOpen U) n).hom
      ((extFunctorObj (freeOpen U) (n + 1)).map (integerCoefficientIso X).hom
      (((TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hLC).extIsoHomology
          (freeOpen U)
          (TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen (AddCommGrpCat.of ℤ) hLC U)
          n).inv
        (HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
            (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC) U).inv
          (n + 1) y))) =
    HomologicalComplex.homologyMap (homSectionsComplexIso I.cocomplex U).inv (n + 1)
      (HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.sectionsMap X
        (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
          (integerResolution X I)) U) (n + 1) y) := by
  have hS := TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen (AddCommGrpCat.of ℤ) hLC U
  have hN := AcyclicResolution.Hom.extIsoHomology_naturality (singularResolutionHom hLC I)
    (freeOpen U) hS (InjectiveResolution.dimensionShiftAcyclic I (freeOpen U)) n
  let mapE := (extFunctorObj (freeOpen U) (n + 1)).map (integerCoefficientIso X).hom
  let Th := ((InjectiveResolution.dimensionShiftTower I).extIsoHomology (freeOpen U)
    (InjectiveResolution.dimensionShiftAcyclic I (freeOpen U)) n).hom
  let Hx := HomologicalComplex.homologyMap
    (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom (n + 1)
  let Se := (TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hLC).extIsoHomology
    (freeOpen U) hS n
  let Hψ := HomologicalComplex.homologyMap
    ((singularResolutionHom hLC I).evaluatedComplexMap (freeOpen U)) (n + 1)
  let He := HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
    (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC) U).inv (n + 1)
  have e1 : mapE ≫ Th ≫ Hx = Se.hom ≫ Hψ ≫ Hx :=
    (Category.assoc mapE Th Hx).symm.trans ((congrArg (fun k => k ≫ Hx) hN).trans
      (Category.assoc Se.hom Hψ Hx))
  have e2 : He ≫ Se.inv ≫ mapE ≫ Th ≫ Hx = He ≫ Hψ ≫ Hx :=
    (congrArg (fun k => He ≫ Se.inv ≫ k) e1).trans
      (congrArg (fun k => He ≫ k) (Iso.inv_hom_id_assoc Se (Hψ ≫ Hx)))
  have e2' : He ≫ Se.inv ≫ mapE ≫ (InjectiveResolution.dimensionShiftIso I (freeOpen U) n).hom =
      He ≫ Hψ ≫ Hx := e2
  have e3 : He ≫ Hψ ≫ Hx =
      HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.sectionsMap X
        (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
          (integerResolution X I)) U) (n + 1) ≫
      HomologicalComplex.homologyMap (homSectionsComplexIso I.cocomplex U).inv (n + 1) :=
    (congrArg (fun k => He ≫ k) (HomologicalComplex.homologyMap_comp
      ((singularResolutionHom hLC I).evaluatedComplexMap (freeOpen U))
      (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom (n + 1))).symm.trans
    ((HomologicalComplex.homologyMap_comp (TopCat.SingularCochainSheaf.evaluatedSectionsIso
      (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC) U).inv
      ((singularResolutionHom hLC I).evaluatedComplexMap (freeOpen U) ≫
        (InjectiveResolution.extZeroHomComplexIso I (freeOpen U)).hom) (n + 1)).symm.trans
    ((congrArg (fun g => HomologicalComplex.homologyMap g (n + 1))
      (singularResolutionHom_sections hLC I U)).trans
    (HomologicalComplex.homologyMap_comp _ _ (n + 1))))
  exact ConcreteCategory.congr_hom (e2'.trans e3) y

/-- On cohomology over `V`, the sheaf-side comparison of a singular class, read through the
pushforward and the sections of the injective resolution, is the class of the sectionwise
comparison of its representative. -/
theorem homSectionsHomologyIso_inv_presheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (V : Opens Y) (n : ℕ)
    (α : (preCohomology f (n + 1)).obj (op V)) :
    (homSectionsHomologyIso I.cocomplex ((Opens.map f).obj V) (n + 1)).inv
        ((homologyPresheafPushforwardIso f I.cocomplex (n + 1)).hom.app (op V)
          ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V) α)) =
      HomologicalComplex.homologyMap (homSectionsComplexIso I.cocomplex ((Opens.map f).obj V)).inv
        (n + 1)
        (HomologicalComplex.homologyMap
          (TopCat.SingularCochainSheaf.sectionsMap X
            (TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
              (integerResolution X I)) ((Opens.map f).obj V)) (n + 1)
          (HomologicalComplex.homologyMap
            (sectionsUnit X (AddCommGrpCat.of ℤ) ((Opens.map f).obj V)) (n + 1)
            (singularEvaluation f V (n + 1) α))) := by
  have := presheafEvaluation_additive V
  have := presheafEvaluation_preservesFiniteLimits V
  have := presheafEvaluation_preservesFiniteColimits V
  have := presheafEvaluation_additive ((Opens.map f).obj V)
  have := presheafEvaluation_preservesFiniteLimits ((Opens.map f).obj V)
  have := presheafEvaluation_preservesFiniteColimits ((Opens.map f).obj V)
  have := CategoryTheory.Sheaf.Leray.presheafPushforward_additive f
  have := CategoryTheory.Sheaf.Leray.presheafPushforward_preservesFiniteLimits f
  have := CategoryTheory.Sheaf.Leray.presheafPushforward_preservesFiniteColimits f
  let G := presheafEvaluation (X := Y) V
  let Fp := CategoryTheory.Sheaf.Leray.presheafPushforward f
  let uI := underlyingPresheafComplex I.cocomplex
  have M1 := mapComplexHomologyIso_hom_naturality (presheafComparison f hLC I) G (n + 1)
  have M2 := congrArg Iso.hom (ShortComplex.mapHomologyIso_comp Fp G (uI.sc (n + 1)))
  let W := (Opens.map f).obj V
  let a := HomologicalComplex.homologyMap
    ((G.mapHomologicalComplex _).map (presheafComparison f hLC I)) (n + 1)
  let b := (mapComplexHomologyIso (underlyingPresheafComplex (pushedResolution f I)) G (n + 1)).hom
  let c := G.map (homologyPresheafPushforwardIso f I.cocomplex (n + 1)).hom
  let d := (homSectionsHomologyIso I.cocomplex W (n + 1)).inv
  let a0 := (mapComplexHomologyIso (singularPresheafComplex f) G (n + 1)).hom
  let g := G.map (HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1))
  let m := (mapComplexHomologyIso uI (presheafEvaluation W) (n + 1)).hom
  let h := HomologicalComplex.homologyMap (homSectionsComplexIso I.cocomplex W).inv (n + 1)
  have M2' : b ≫ c = m := M2.symm
  have M3 : m ≫ d = h := Iso.hom_inv_id_assoc _ _
  have key : a0 ≫ g ≫ c ≫ d = a ≫ h :=
    (Category.assoc a0 g (c ≫ d)).symm.trans ((congrArg (fun k => k ≫ c ≫ d) M1.symm).trans
      ((Category.assoc a b (c ≫ d)).trans ((congrArg (fun k => a ≫ k)
        (Category.assoc b c d).symm).trans ((congrArg (fun k => a ≫ k ≫ d) M2').trans
          (congrArg (fun k => a ≫ k) M3)))))
  let σ := TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
    (integerResolution X I)
  have M4 : (G.mapHomologicalComplex _).map (presheafComparison f hLC I) =
      sectionsUnit X (AddCommGrpCat.of ℤ) W ≫ TopCat.SingularCochainSheaf.sectionsMap X σ W := by
    apply HomologicalComplex.hom_ext
    intro k
    rfl
  let z := singularEvaluation f V (n + 1) α
  have hα : a0 z = α := Iso.inv_hom_id_apply _ _
  have ha : a z = HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.sectionsMap X σ W)
      (n + 1) (HomologicalComplex.homologyMap (sectionsUnit X (AddCommGrpCat.of ℤ) W) (n + 1) z) :=
    (congrArg (fun k : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (singularPresheafComplex f) ⟶
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (underlyingPresheafComplex (pushedResolution f I)) =>
        HomologicalComplex.homologyMap k (n + 1) z) M4).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ (n + 1)) z)
  exact (congrArg (fun t => d (c (g t))) hα).symm.trans
    ((ConcreteCategory.congr_hom key z).trans (congrArg (fun t => h t) ha))

/-- The sheaf class of a singular class on `f⁻¹V`: the class of its sheafified cochain in
`H^{n+1}(Γ(f⁻¹V, 𝒮^•))`, read in `Ext^{n+1}(ℤ_{f⁻¹V}, ℤ_X)` through the singular resolution,
followed by the coefficient identification `ℤ_X ≅ (ULift ℤ)_X`. -/
theorem singularToSheafClass_eq {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] (V : Opens Y) (n : ℕ)
    (α : (preCohomology f (n + 1)).obj (op V)) :
    singularToSheafClass f hLC I V n α =
      (extFunctorObj (freeOpen ((Opens.map f).obj V)) (n + 1)).map (integerCoefficientIso X).hom
      (((TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hLC).extIsoHomology
          (freeOpen ((Opens.map f).obj V))
          (TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen (AddCommGrpCat.of ℤ) hLC
            ((Opens.map f).obj V)) n).inv
        (HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
            (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hLC)
            ((Opens.map f).obj V)).inv (n + 1)
          (HomologicalComplex.homologyMap
            (sectionsUnit X (AddCommGrpCat.of ℤ) ((Opens.map f).obj V)) (n + 1)
            (singularEvaluation f V (n + 1) α)))) := by
  let W := (Opens.map f).obj V
  let σ := TopCat.SingularCochainSheaf.toInjectiveResolution X (AddCommGrpCat.of ℤ) hLC
    (integerResolution X I)
  have hL : singularToSheafClass f hLC I V n α =
      (InjectiveResolution.dimensionShiftIso I (freeOpen W) n).inv
        ((homSectionsHomologyIso I.cocomplex W (n + 1)).inv
          ((homologyPresheafPushforwardIso f I.cocomplex (n + 1)).hom.app (op V)
            ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V)
              α))) :=
    rfl
  have hx : (homSectionsHomologyIso I.cocomplex W (n + 1)).inv
        ((homologyPresheafPushforwardIso f I.cocomplex (n + 1)).hom.app (op V)
          ((HomologicalComplex.homologyMap (presheafComparison f hLC I) (n + 1)).app (op V) α)) =
      HomologicalComplex.homologyMap (homSectionsComplexIso I.cocomplex W).inv (n + 1)
        (HomologicalComplex.homologyMap
          (TopCat.SingularCochainSheaf.sectionsMap X σ W) (n + 1)
          (HomologicalComplex.homologyMap (sectionsUnit X (AddCommGrpCat.of ℤ) W) (n + 1)
            (singularEvaluation f V (n + 1) α))) :=
    homSectionsHomologyIso_inv_presheafComparison f hLC I V n α
  apply ((ConcreteCategory.isIso_iff_bijective
    (InjectiveResolution.dimensionShiftIso I (freeOpen W) n).hom).mp inferInstance).1
  rw [hL, Iso.inv_hom_id_apply, hx]
  exact (dimensionShiftIso_singularResolution hLC I W n _).symm

open ConstantCohomologyNaturality in
/-- The evaluation on the point fibre of a class over the inverse image `f⁻¹V` is the endpoint
comparison along the inverse image under the fibre inclusion, from the free sheaf on `f⁻¹V` to the
constant sheaf on the fibre, followed by the identification of the inverse image of the constant
sheaf. -/
theorem cohomologyEvaluation_eq_comparison {X Y : TopCat.{0}} (f : X ⟶ Y) (y : Y)
    [T2Space X] [T1Space Y] (A : AddCommGrpCat.{0}) (n : ℕ) (V : Opens Y) (hy : y ∈ V)
    (α : Ext.{0} (C := TopCat.Sheaf AddCommGrpCat.{0} X)
      ((CategoryTheory.Sheaf.Leray.freeOpenFunctor X).obj ((Opens.map f).obj V))
      (TopCat.ConstantSheaf.sheaf X A) n) :
    cohomologyEvaluation (fibreInclusion f y)
        (fibreInclusion_isClosedMap f y) (fibreInclusion_finite_fibres f y)
        (TopCat.ConstantSheaf.pushforwardHom A (fibreInclusion f y))
        ((Opens.map f).obj V)
        (fibre_mem_preimage (fibreInclusion f y) f y (map_fibreInclusion f y) V hy) n α =
      (Ext.ExactFunctorComparison.map (inverseImage (fibreInclusion f y))
        (inverseImageUnit (fibreInclusion f y) ((Opens.map f).obj V)
          (fibre_mem_preimage (fibreInclusion f y) f y (map_fibreInclusion f y) V hy))
        (TopCat.ConstantSheaf.sheaf X A) n α).comp
        (Ext.mk₀ ((constantInverseImageIso (fibreInclusion f y)).inv.app A)) (add_zero n) := by
  rw [← neighborhoodEvaluation_openComparison f y A n V hy α]
  refine (congrArg (fun e => pullback (fibreIntoPreimage f y V hy) A n e)
    (openComparison_apply A n ((Opens.map f).obj V) α)).trans ?_
  rw [pullback_comparison, ← inverseImageUnit_comp]
  rfl

/-- The inverse of the identification of degree-zero `Ext` out of the free sheaf on `U` with
sections over `U` sends a section to the class of its representing morphism. -/
theorem evaluatedSectionsIso_inv_f {X : TopCat.{0}}
    (E : ExactAugmentedCochainComplex (C := TopCat.Sheaf AddCommGrpCat.{0} X)) (U : Opens X)
    (k : ℕ) (s : (E.complex.X k).obj.obj (op U)) :
    (TopCat.SingularCochainSheaf.evaluatedSectionsIso E U).inv.f k s =
      Ext.mk₀ ((freeHomEquiv U (E.complex.X k)).symm s) :=
  rfl

open ConstantCohomologyNaturality in
/-- Over an open `W` containing the image of `g : T → X`, the sheafified class of a singular
cochain on `W`, carried to the global sections on `T` through the inverse image along `g`, is the
sheafified class of its pullback along `ι : T → W`. -/
theorem crossEvaluatedMap_sectionsUnit {T X : TopCat.{0}} (g : T ⟶ X)
    (hT : LocallyContractibleSpace T) (hX : LocallyContractibleSpace X) (W : Opens X)
    (hW : ∀ t, g t ∈ W) (ι : C(T, W)) (hι : ∀ t, ((ι t : W) : X) = g t) (k : ℕ)
    (c : (AlgebraicTopology.SingularCochains.complex W (AddCommGrpCat.of ℤ)).X k) :
    (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
        (TopCat.SingularCochainSheaf.resolution T (AddCommGrpCat.of ℤ) hT)).hom.f k
      ((crossEvaluatedMap (inverseImage g) (inverseImageUnit g W hW)
          (TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hX)
          (TopCat.SingularCochainSheaf.resolution T (AddCommGrpCat.of ℤ) hT)
          (resolutionInverseImageHom g (AddCommGrpCat.of ℤ) hT hX)).f k
        ((TopCat.SingularCochainSheaf.evaluatedSectionsIso
            (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hX) W).inv.f k
          ((sectionsUnit X (AddCommGrpCat.of ℤ) W).f k c))) =
    (TopCat.SingularCochainSheaf.globalCochainComparison T (AddCommGrpCat.of ℤ)).f k
      ((AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) ι).f k c) := by
  let Z := AddCommGrpCat.of ℤ
  let M := TopCat.SingularCochainSheaf.sheaf X Z k
  let s := (TopCat.SingularCochainSheaf.unit X Z k).app (op W) c
  let φs : freeOpen W ⟶ M := (freeHomEquiv W M).symm s
  let Tr := cochainTranspose g Z k
  let η := inverseImageUnit g W hW
  let r := (homOfLE (top_le_map g W hW)).op
  have h1 : (crossEvaluatedMap (inverseImage g) η
          (TopCat.SingularCochainSheaf.resolution X Z hX)
          (TopCat.SingularCochainSheaf.resolution T Z hT)
          (resolutionInverseImageHom g Z hT hX)).f k (Ext.mk₀ φs) =
      Ext.mk₀ (η ≫ (inverseImage g).map φs ≫ Tr) := by
    change (Ext.ExactFunctorComparison.map (inverseImage g) η M 0 (Ext.mk₀ φs)).comp
      (Ext.mk₀ Tr) (add_zero 0) = _
    rw [Ext.ExactFunctorComparison.map_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]
  have h2 : (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
        (TopCat.SingularCochainSheaf.resolution T Z hT)).hom.f k
        (Ext.mk₀ (η ≫ (inverseImage g).map φs ≫ Tr)) =
      TopCat.ConstantSheaf.integralHomGlobalEquiv T (TopCat.SingularCochainSheaf.sheaf T Z k)
        (η ≫ (inverseImage g).map φs ≫ Tr) :=
    (h0GlobalIso_mk₀ (TopCat.SingularCochainSheaf.sheaf T Z k) _).trans
      (integralHomGlobalEquiv_eq _ _).symm
  have h3 : TopCat.ConstantSheaf.integralHomGlobalEquiv T (TopCat.SingularCochainSheaf.sheaf T Z k)
        (η ≫ (inverseImage g).map φs ≫ Tr) =
      Tr.hom.app (op ⊤) (unitSection g W hW M s) := by
    rw [← Category.assoc, TopCat.ConstantSheaf.integralHomGlobalEquiv_naturality,
      integralHomGlobalEquiv_inverseImageUnit_comp, Equiv.apply_symm_apply]
  have hcp : (inverseImageAdjunction g).unit.app M ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} g).map Tr =
      TopCat.SingularCochainSheaf.cochainPullback g Z k :=
    ((inverseImageAdjunction g).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  have h4 : Tr.hom.app (op ⊤) (unitSection g W hW M s) =
      (TopCat.SingularCochainSheaf.sheaf T Z k).obj.map r
        ((TopCat.SingularCochainSheaf.cochainPullback g Z k).hom.app (op W) s) := by
    have hn := ConcreteCategory.congr_hom (Tr.hom.naturality r)
      (((inverseImageAdjunction g).unit.app M).hom.app (op W) s)
    refine hn.trans ?_
    exact congrArg (fun t => (TopCat.SingularCochainSheaf.sheaf T Z k).obj.map r t)
      (ConcreteCategory.congr_hom (congrArg (fun θ => θ.hom.app (op W)) hcp) s)
  have h5 : (TopCat.SingularCochainSheaf.cochainPullback g Z k).hom.app (op W) s =
      (TopCat.SingularCochainSheaf.unit T Z k).app (op ((Opens.map g).obj W))
        ((AlgebraicTopology.SingularCochains.pullback Z
          (TopCat.SingularCochainSheaf.preimageMap g W)).f k c) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (TopCat.SingularCochainSheaf.unit_cochainPullback g Z k) (op W)) c
  have h6 := (ConcreteCategory.congr_hom ((TopCat.SingularCochainSheaf.unit T Z k).naturality r)
    ((AlgebraicTopology.SingularCochains.pullback Z
          (TopCat.SingularCochainSheaf.preimageMap g W)).f k c)).symm
  have hmap : (TopCat.SingularCochainSheaf.preimageMap g W).comp
      ((Opens.toTopCat T).map (homOfLE (top_le_map g W hW))).hom =
      ι.comp (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens T), T)) := by
    ext t
    exact (hι t.1).symm
  have h8 := congrArg (fun q => q.f k c)
    ((AlgebraicTopology.SingularCochains.pullback_comp Z _ _).symm.trans
      ((congrArg (AlgebraicTopology.SingularCochains.pullback Z) hmap).trans
        (AlgebraicTopology.SingularCochains.pullback_comp Z _ _)))
  refine (congrArg (fun t => (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
        (TopCat.SingularCochainSheaf.resolution T Z hT)).hom.f k
      ((crossEvaluatedMap (inverseImage g) η
          (TopCat.SingularCochainSheaf.resolution X Z hX)
          (TopCat.SingularCochainSheaf.resolution T Z hT)
          (resolutionInverseImageHom g Z hT hX)).f k t))
    (evaluatedSectionsIso_inv_f
      (TopCat.SingularCochainSheaf.exactAugmentedComplex X Z hX) W k s)).trans ?_
  refine (congrArg (fun t => (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
        (TopCat.SingularCochainSheaf.resolution T Z hT)).hom.f k t) h1).trans ?_
  refine h2.trans (h3.trans (h4.trans ?_))
  refine (congrArg (fun t => (TopCat.SingularCochainSheaf.sheaf T Z k).obj.map r t) h5).trans ?_
  refine h6.trans ?_
  exact congrArg (fun q => (TopCat.SingularCochainSheaf.unit T Z k).app (op ⊤) q) h8

/-- Homology of a composite of five chain maps. -/
private theorem homologyMap_comp₅ {K₀ K₁ K₂ K₃ K₄ K₅ : CochainComplex AddCommGrpCat.{0} ℕ}
    (a : K₀ ⟶ K₁) (b : K₁ ⟶ K₂) (c : K₂ ⟶ K₃) (d : K₃ ⟶ K₄) (e : K₄ ⟶ K₅) (i : ℕ) :
    HomologicalComplex.homologyMap (a ≫ b ≫ c ≫ d ≫ e) i =
      HomologicalComplex.homologyMap a i ≫ HomologicalComplex.homologyMap b i ≫
        HomologicalComplex.homologyMap c i ≫ HomologicalComplex.homologyMap d i ≫
          HomologicalComplex.homologyMap e i := by
  simp only [HomologicalComplex.homologyMap_comp]

open ConstantCohomologyNaturality in
/-- The cochain form of `crossEvaluatedMap_sectionsUnit`: the sheafification unit over `W`, carried
to global sections on `T`, is pullback along `ι` followed by the global sheafification unit. -/
theorem crossEvaluatedMap_sectionsUnit_complex {T X : TopCat.{0}} (g : T ⟶ X)
    (hT : LocallyContractibleSpace T) (hX : LocallyContractibleSpace X) (W : Opens X)
    (hW : ∀ t, g t ∈ W) (ι : C(T, W)) (hι : ∀ t, ((ι t : W) : X) = g t) :
    sectionsUnit X (AddCommGrpCat.of ℤ) W ≫
      (TopCat.SingularCochainSheaf.evaluatedSectionsIso
        (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hX) W).inv ≫
      crossEvaluatedMap (inverseImage g) (inverseImageUnit g W hW)
          (TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hX)
          (TopCat.SingularCochainSheaf.resolution T (AddCommGrpCat.of ℤ) hT)
          (resolutionInverseImageHom g (AddCommGrpCat.of ℤ) hT hX) ≫
      (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso
        (TopCat.SingularCochainSheaf.resolution T (AddCommGrpCat.of ℤ) hT)).hom ≫
      (TopCat.SingularCochainSheaf.resolutionGlobalComplexIso T (AddCommGrpCat.of ℤ) hT).hom =
    AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) ι ≫
      TopCat.SingularCochainSheaf.globalCochainComparison T (AddCommGrpCat.of ℤ) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro c
  exact crossEvaluatedMap_sectionsUnit g hT hX W hW ι hι k c

open ConstantCohomologyNaturality in
/-- Positive-degree form: the class in `Ext^{n+1}(ℤ_W, ℤ_X)` of a singular class `β` on `W`,
restricted to `T` through the inverse image along `g`, has global singular-cochain class the
pullback of `β` along `ι`. -/
theorem constantSheafGlobalIso_comparison {T X : TopCat.{0}} (g : T ⟶ X)
    (hT : LocallyContractibleSpace T) (hX : LocallyContractibleSpace X) [MetrizableSpace T]
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] (W : Opens X)
    (hW : ∀ t, g t ∈ W) (ι : C(T, W)) (hι : ∀ t, ((ι t : W) : X) = g t) (n : ℕ)
    (β : (AlgebraicTopology.SingularCochains.complex W (AddCommGrpCat.of ℤ)).homology (n + 1)) :
    (TopCat.SingularCochainSheaf.constantSheafGlobalIso T (AddCommGrpCat.of ℤ) hT n).hom
      ((Ext.ExactFunctorComparison.map (inverseImage g) (inverseImageUnit g W hW)
          (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) (n + 1)
          (((TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hX).extIsoHomology
              (freeOpen W)
              (TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen (AddCommGrpCat.of ℤ)
                hX W)
              n).inv
            (HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
                (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hX) W).inv
              (n + 1)
              (HomologicalComplex.homologyMap (sectionsUnit X (AddCommGrpCat.of ℤ) W) (n + 1)
                β)))).comp
        (Ext.mk₀ ((constantInverseImageIso g).inv.app (AddCommGrpCat.of ℤ))) (add_zero (n + 1))) =
    HomologicalComplex.homologyMap
      (TopCat.SingularCochainSheaf.globalCochainComparison T (AddCommGrpCat.of ℤ)) (n + 1)
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) ι) (n + 1) β) := by
  let Z := AddCommGrpCat.of ℤ
  let S := TopCat.SingularCochainSheaf.resolution X Z hX
  let R := TopCat.SingularCochainSheaf.resolution T Z hT
  let η := inverseImageUnit g W hW
  let φ := resolutionInverseImageHom g Z hT hX
  have hS := TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen Z hX W
  have hR := TopCat.SheafCohomology.AcyclicResolution.isAcyclicFor R
    (TopCat.SingularCochainSheaf.resolution_isAcyclic T Z hT)
  have CN := crossExtIsoHomology_naturality (inverseImage g) η S R φ hS hR n
  let cH := crossHom (inverseImage g) η S R φ 0 (n + 1)
  let Rh := (R.extIsoHomology (TopCat.ConstantSheaf.integralSheaf T) hR n).hom
  let Hz := HomologicalComplex.homologyMap
    (TopCat.SheafCohomology.AcyclicResolution.extZeroGlobalIso R).hom (n + 1)
  let Hr := HomologicalComplex.homologyMap
    (TopCat.SingularCochainSheaf.resolutionGlobalComplexIso T Z hT).hom (n + 1)
  let Se := S.extIsoHomology (freeOpen W) hS n
  let Hc := HomologicalComplex.homologyMap (crossEvaluatedMap (inverseImage g) η S R φ) (n + 1)
  let He := HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
    (TopCat.SingularCochainSheaf.exactAugmentedComplex X Z hX) W).inv (n + 1)
  let Hu := HomologicalComplex.homologyMap (sectionsUnit X Z W) (n + 1)
  have e1 : cH ≫ Rh ≫ Hz ≫ Hr = Se.hom ≫ Hc ≫ Hz ≫ Hr :=
    (Category.assoc cH Rh (Hz ≫ Hr)).symm.trans ((congrArg (fun k => k ≫ Hz ≫ Hr) CN).trans
      (Category.assoc Se.hom Hc (Hz ≫ Hr)))
  have e2 : Hu ≫ He ≫ Se.inv ≫ cH ≫ Rh ≫ Hz ≫ Hr = Hu ≫ He ≫ Hc ≫ Hz ≫ Hr :=
    (congrArg (fun k => Hu ≫ He ≫ Se.inv ≫ k) e1).trans
      (congrArg (fun k => Hu ≫ He ≫ k) (Iso.inv_hom_id_assoc Se (Hc ≫ Hz ≫ Hr)))
  have e3 : Hu ≫ He ≫ Hc ≫ Hz ≫ Hr =
      HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) ι) (n + 1) ≫
      HomologicalComplex.homologyMap
        (TopCat.SingularCochainSheaf.globalCochainComparison T (AddCommGrpCat.of ℤ)) (n + 1) :=
    (homologyMap_comp₅ _ _ _ _ _ (n + 1)).symm.trans
      ((congrArg (fun q => HomologicalComplex.homologyMap q (n + 1))
        (crossEvaluatedMap_sectionsUnit_complex g hT hX W hW ι hι)).trans
          (HomologicalComplex.homologyMap_comp _ _ (n + 1)))
  have e2' : Hu ≫ He ≫ Se.inv ≫ cH ≫
      (TopCat.SingularCochainSheaf.constantSheafGlobalIso T (AddCommGrpCat.of ℤ) hT n).hom =
      Hu ≫ He ≫ Hc ≫ Hz ≫ Hr :=
    (congrArg (fun k => Hu ≫ He ≫ Se.inv ≫ cH ≫ k) (Category.assoc Rh Hz Hr)).trans e2
  exact ConcreteCategory.congr_hom (e2'.trans e3) β

open ConstantCohomologyNaturality in
/-- The singular class of the restriction to `T`, through the inverse image along `g`, of the
singular-resolution class of a singular class `β` on `W` is the pullback of `β` along `ι`. -/
theorem constantSheafCohomologyIsoSingular_comparison {T X : TopCat.{0}} (g : T ⟶ X)
    (hT : LocallyContractibleSpace T) (hX : LocallyContractibleSpace X) [MetrizableSpace T]
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] (W : Opens X)
    (hW : ∀ t, g t ∈ W) (ι : C(T, W)) (hι : ∀ t, ((ι t : W) : X) = g t) (n : ℕ)
    (β : (AlgebraicTopology.SingularCochains.complex W (AddCommGrpCat.of ℤ)).homology (n + 1)) :
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular T (AddCommGrpCat.of ℤ) hT n).hom
      ((Ext.ExactFunctorComparison.map (inverseImage g) (inverseImageUnit g W hW)
          (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) (n + 1)
          (((TopCat.SingularCochainSheaf.resolution X (AddCommGrpCat.of ℤ) hX).extIsoHomology
              (freeOpen W)
              (TopCat.SingularCochainSheaf.resolution_isAcyclicFor_freeOpen (AddCommGrpCat.of ℤ)
                hX W)
              n).inv
            (HomologicalComplex.homologyMap (TopCat.SingularCochainSheaf.evaluatedSectionsIso
                (TopCat.SingularCochainSheaf.exactAugmentedComplex X (AddCommGrpCat.of ℤ) hX) W).inv
              (n + 1)
              (HomologicalComplex.homologyMap (sectionsUnit X (AddCommGrpCat.of ℤ) W) (n + 1)
                β)))).comp
        (Ext.mk₀ ((constantInverseImageIso g).inv.app (AddCommGrpCat.of ℤ))) (add_zero (n + 1))) =
    HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) ι) (n + 1) β := by
  have hiso := TopCat.SingularCochainSheaf.globalCochainComparison_homology_isIso_succ_of_metrizable
    T (AddCommGrpCat.of ℤ) n
  apply ((ConcreteCategory.isIso_iff_bijective _).mp hiso).1
  exact (ConcreteCategory.congr_hom
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular_global
      T (AddCommGrpCat.of ℤ) hT n) _).trans
    (constantSheafGlobalIso_comparison g hT hX W hW ι hι n β)

/-- On a locally contractible metrizable space, the comparison with singular cohomology carries
the coefficient identification `ℤ_T ≅ (ULift ℤ)_T` to the coefficient map `ℤ ≅ ULift ℤ` on
singular cochains. -/
theorem constantSheafCohomologyIsoSingular_ulift (F : Type) [TopologicalSpace F]
    (hF : LocallyContractibleSpace F) [MetrizableSpace F] (n : ℕ)
    (L : CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of F) (AddCommGrpCat.of ℤ))
      (n + 1)) :
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of F)
        (AddCommGrpCat.of (ULift.{0} ℤ)) hF n).hom
      (L.comp (Ext.mk₀ (integerCoefficientIso (TopCat.of F)).hom) (add_zero (n + 1))) =
    HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.coefficientMap F AddEquiv.ulift.symm.toAddMonoidHom)
        (n + 1)
      ((TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular (TopCat.of F)
        (AddCommGrpCat.of ℤ) hF n).hom L) := by
  have h := ConcreteCategory.congr_hom
    (ConstantCohomologyNaturality.constantSheafCohomologyIsoSingular_coefficient
      (AddEquiv.ulift.symm.toAddCommGrpIso :
        AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of (ULift.{0} ℤ)).hom
      (TopCat.of F) hF n) L
  have h4 : ConstantCohomologyNaturality.coefficientComplexMap
      (AddEquiv.ulift.symm.toAddCommGrpIso :
        AddCommGrpCat.of ℤ ≅ AddCommGrpCat.of (ULift.{0} ℤ)).hom
      F = AlgebraicTopology.SingularCochains.coefficientMap F
        AddEquiv.ulift.symm.toAddMonoidHom := by
    apply HomologicalComplex.hom_ext
    intro k
    rfl
  rw [h4] at h
  exact h

open ConstantCohomologyNaturality in
/-- Restricting the class `c ∘ (ℤ_X ≅ (ULift ℤ)_X)` to `T` through the inverse image along `g`
is the restriction of `c` followed by the coefficient identification on `T`. -/
theorem comparison_integerCoefficientIso {T X : TopCat.{0}} (g : T ⟶ X)
    {P : TopCat.Sheaf AddCommGrpCat.{0} X}
    (η : TopCat.ConstantSheaf.integralSheaf T ⟶ (inverseImage g).obj P) {n : ℕ}
    (c : Ext P (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) n) :
    (Ext.ExactFunctorComparison.map (inverseImage g) η
        (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of (ULift.{0} ℤ))) n
        ((extFunctorObj P n).map (integerCoefficientIso X).hom c)).comp
      (Ext.mk₀ ((constantInverseImageIso g).inv.app (AddCommGrpCat.of (ULift.{0} ℤ))))
        (add_zero n) =
    ((Ext.ExactFunctorComparison.map (inverseImage g) η
        (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) n c).comp
      (Ext.mk₀ ((constantInverseImageIso g).inv.app (AddCommGrpCat.of ℤ))) (add_zero n)).comp
      (Ext.mk₀ (integerCoefficientIso T).hom) (add_zero n) := by
  have hc : (extFunctorObj P n).map (integerCoefficientIso X).hom c =
      c.comp (Ext.mk₀ (integerCoefficientIso X).hom) (add_zero n) := rfl
  rw [hc, Ext.ExactFunctorComparison.map_naturality, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  exact (constantInverseImageIso g).inv.naturality _

open ConstantCohomologyNaturality in
/-- Restricted to the point fibre and read in singular cohomology, the sheaf class of a singular
class `α ∈ Hⁿ⁺¹(f⁻¹V; ℤ)` is the restriction of `α` to the fibre, with coefficients carried along
`ℤ ≅ ULift ℤ`.  The sheaf class is the singular-resolution class of `α` (resolution comparison over
`f⁻¹V`, `singularToSheafClass_eq`); the inverse image along the fibre inclusion carries it to the
global singular-resolution class of the restricted cochain
(`constantSheafCohomologyIsoSingular_comparison`), and the coefficient identification commutes
with the comparison (`constantSheafCohomologyIsoSingular_ulift`). -/
theorem singularToSheafClass_fibreRestriction {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ W : Opens X, ParacompactSpace W] [T1Space Y]
    (y : Y) (V : Opens Y) (hy : y ∈ V) (n : ℕ)
    (hF : LocallyContractibleSpace (Fibre f y)) [MetrizableSpace (Fibre f y)]
    (α : (preCohomology f (n + 1)).obj (op V)) :
    (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
      (TopCat.of (Fibre f y)) (AddCommGrpCat.of (ULift.{0} ℤ)) hF n).hom
      (cohomologyEvaluation (fibreInclusion f y) (fibreInclusion_isClosedMap f y)
        (fibreInclusion_finite_fibres f y)
        (TopCat.ConstantSheaf.pushforwardHom (AddCommGrpCat.of (ULift.{0} ℤ)) (fibreInclusion f y))
        ((Opens.map f).obj V)
        (fibre_mem_preimage (fibreInclusion f y) f y (map_fibreInclusion f y) V hy) (n + 1)
        (singularToSheafClass f hLC I V n α)) =
    HomologicalComplex.homologyMap
      (AlgebraicTopology.SingularCochains.coefficientMap (Fibre f y)
        AddEquiv.ulift.symm.toAddMonoidHom) (n + 1)
      (HomologicalComplex.homologyMap
        (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ)
          (fibreInPreimage f y V hy)) (n + 1) (singularEvaluation f V (n + 1) α)) := by
  rw [singularToSheafClass_eq f hLC I V n α]
  refine (congrArg (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of (Fibre f y)) (AddCommGrpCat.of (ULift.{0} ℤ)) hF n).hom
      ((cohomologyEvaluation_eq_comparison f y _ (n + 1) V hy _).trans
        (comparison_integerCoefficientIso (fibreInclusion f y) _ _))).trans ?_
  refine (constantSheafCohomologyIsoSingular_ulift (Fibre f y) hF n _).trans ?_
  exact congrArg _ (constantSheafCohomologyIsoSingular_comparison (fibreInclusion f y) hF hLC
    ((Opens.map f).obj V) _ (fibreInPreimage f y V hy) (fun _ => rfl) n _)

end FibreRestriction

end CategoryTheory.Sheaf.Leray.SingularComparison
