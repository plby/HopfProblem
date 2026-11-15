/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.HigherDirectImageSheafification
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.SingularCochainSheaf.Sheaf
public import Lib.Topology.Sheaves.SingularCochainSheaf.AllOpenComparison
public import Lib.Topology.Sheaves.SingularCochainSheaf.InjectiveComparison
public import Lib.CategoryTheory.Sites.Leray.ResolutionTransgression
public import Lib.CategoryTheory.Sites.Leray.ResolutionPostnikov
public import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
public import Lib.Topology.Sheaves.Cohomology.Cech.Ext
public import Lib.Topology.Sheaves.Cohomology.Cech.SheafificationComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.TwoBoundary
public import Lib.Algebra.Homology.DerivedCategory.Ext.TwoStepResolutionNaturality
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Comparison of singular cochains with a fixed injective resolution over a base

Let `f : X → Y` be continuous, `X` locally contractible, and `I^•` an injective resolution of
`ℤ_X`.  For every base open `U` there are restriction-compatible maps

`C^•(f⁻¹U; ℤ) ⟶ Γ(f⁻¹U, 𝒮^•_X) ⟶ Γ(U, f_*I^•)`,

the first by sheafification of singular cochains, the second by the resolution comparison
`𝒮^•_X → I^•` extending the identity of `ℤ_X`.  When `X` is Hausdorff and all its open subspaces
are paracompact, both are quasi-isomorphisms on every open.  Applied on the intersections of a
base cover they give, in each bidegree, the components of maps of full Čech double complexes;
these preserve the Čech degree and commute with refinement.

On cohomology they give the unit `Hᵇ(f⁻¹U; ℤ) → Γ(U, Rᵇf_*ℤ_X)`, whose sheafification is an
isomorphism.  For a compact Hausdorff base, Čech cohomology of the presheaf `U ↦ Hᵇ(f⁻¹U; ℤ)`
therefore agrees with `Hᵃ(Y; Rᵇf_*ℤ_X)`, which is the page-two term of the resolution Leray
spectral sequence.

Sheafifying `U ↦ C^•(f⁻¹U; ℤ)` gives a complex `𝒮^•_Y` of sheaves on the base whose homology
sheaves have the same Čech cohomology as the singular cohomology presheaves.  The two Čech
connecting maps of its canonical four-term sequence define the singular two-lift map
`Ȟ⁰(Y; Hᵇ) → Ȟ²(Y; Hᵇ⁻¹)`, and the page-two comparison carries it to the resolution
transgression (`pageTwoComparison_singularLift`).

## References

* [D. Sella, *Comparison of sheaf cohomology and singular cohomology*][sella16], Lemma 0.1 and
  Proposition 0.2.
* [R. Godement, *Topologie algébrique et théorie des faisceaux*][godement58], II.5.10.
* [C. A. Weibel, *An introduction to homological algebra*][weibel94], Theorem 2.3.7.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The constant sheaf on the group `ℤ` is the integral sheaf (the constant sheaf on `ULift ℤ`). -/
def integerCoefficientIso (X : TopCat.{0}) :
    TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ) ≅ TopCat.ConstantSheaf.integralSheaf X :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapIso
    (AddEquiv.ulift.symm.toAddCommGrpIso)

/-- An injective resolution of the integral sheaf, read as a resolution of the constant sheaf `ℤ_X`. -/
def integerResolution (X : TopCat.{0})
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    InjectiveResolution (TopCat.ConstantSheaf.sheaf X (AddCommGrpCat.of ℤ)) :=
  { cocomplex := I.cocomplex
    injective := I.injective
    ι := (CochainComplex.single₀ _).map (integerCoefficientIso X).hom ≫ I.ι
    quasiIso := by infer_instance }

/-- Pushforward of abelian presheaves is additive. -/
instance presheafPushforward_additive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Presheaf.pushforward AddCommGrpCat f).Additive :=
  { map_add := by intros; rfl }

/-- The pushforward `U ↦ C^•(f⁻¹U; ℤ)` of the singular-cochain presheaf complex along `f`. -/
abbrev singularPresheafComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).obj
    (_root_.TopCat.SingularCochainSheaf.complex X (AddCommGrpCat.of ℤ))

/-- The pushforward `U ↦ Γ(f⁻¹U, 𝒮^•_X)` of the sheafified singular cochains along `f`. -/
abbrev sheafifiedSingularPresheafComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).obj
    (_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.TopCat.SingularCochainSheaf.complexSheaf X (AddCommGrpCat.of ℤ)))

/-- The sheafification maps `C^•(f⁻¹U; ℤ) → Γ(f⁻¹U, 𝒮^•_X)`, natural in the base open `U`. -/
def presheafUnit {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularPresheafComplex f ⟶ sheafifiedSingularPresheafComplex f :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).map
    (_root_.TopCat.SingularCochainSheaf.unitComplex X (AddCommGrpCat.of ℤ))

/-- The resolution comparison `Γ(f⁻¹U, 𝒮^•_X) → Γ(U, f_*I^•)` induced by the chain map `𝒮^•_X → I^•` extending the identity of `ℤ_X`. -/
def presheafResolutionMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    sheafifiedSingularPresheafComplex f ⟶ _root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) :=
  ((TopCat.Presheaf.pushforward AddCommGrpCat f).mapHomologicalComplex _).map
    (((TopCat.Sheaf.forget AddCommGrpCat X).mapHomologicalComplex _).map
      (_root_.TopCat.SingularCochainSheaf.toInjectiveResolution X
        (AddCommGrpCat.of ℤ) hLC (integerResolution X I)))

/-- The composite comparison `C^•(f⁻¹U; ℤ) → Γ(U, f_*I^•)`. -/
def presheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    singularPresheafComplex f ⟶ _root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) :=
  presheafUnit f ≫ presheafResolutionMap f hLC I

/-- The sheafification comparison on full Čech cochains of a base cover, in Čech degree `a` and singular degree `b`. -/
def unitCechMap {X Y : TopCat.{0}} (f : X ⟶ Y)  {ι : Type} (U : ι → Opens Y) (a b : ℕ) :
    TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a →+
      TopologicalSpace.OpenCover.FullCech.cochains U ((sheafifiedSingularPresheafComplex f).X b) a :=
  _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((presheafUnit f).f b) a

/-- The sheafification comparison on Čech cochains commutes with refinement. -/
theorem unitCechMap_refine {X Y : TopCat.{0}} (f : X ⟶ Y)
    {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens Y}
    (r : TopologicalSpace.OpenCover.Refinement V U) (a b : ℕ) :
    (TopologicalSpace.OpenCover.FullCech.refine r ((sheafifiedSingularPresheafComplex f).X b) a).comp (unitCechMap f  U a b) =
      (unitCechMap f  V a b).comp (TopologicalSpace.OpenCover.FullCech.refine r ((singularPresheafComplex f).X b) a) :=
  by
    exact TopologicalSpace.OpenCover.FullCech.refine_coefficientMap r _ a _ ((presheafUnit f).f b)

/-- On every base open, the sheafification comparison is a quasi-isomorphism. -/
theorem unitSections_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (U : Opens Y) (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((((CategoryTheory.evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (op U)).mapHomologicalComplex _).map
        (presheafUnit f)) b) :=
  by
    exact TopCat.SingularCochainSheaf.comparisonOnOpen_homology_isIso X hLC (AddCommGrpCat.of ℤ)
      ((Opens.map f).obj U) b

/-- The resolution comparison on full Čech cochains of a base cover, in Čech degree `a` and degree `b`. -/
def resolutionCechMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) {ι : Type} (U : ι → Opens Y) (a b : ℕ) :
    TopologicalSpace.OpenCover.FullCech.cochains U ((sheafifiedSingularPresheafComplex f).X b) a →+
      TopologicalSpace.OpenCover.FullCech.cochains U ((_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I)).X b) a :=
  _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((presheafResolutionMap f hLC I).f b) a

/-- The resolution comparison on Čech cochains commutes with refinement. -/
theorem resolutionCechMap_refine {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    {ι κ : Type} {U : ι → Opens Y} {V : κ → Opens Y}
    (r : TopologicalSpace.OpenCover.Refinement V U) (a b : ℕ) :
    (TopologicalSpace.OpenCover.FullCech.refine r ((_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I)).X b) a).comp (resolutionCechMap f hLC I U a b) =
      (resolutionCechMap f hLC I V a b).comp (TopologicalSpace.OpenCover.FullCech.refine r ((sheafifiedSingularPresheafComplex f).X b) a) :=
  by
    exact TopologicalSpace.OpenCover.FullCech.refine_coefficientMap r _ a _ ((presheafResolutionMap f hLC I).f b)

/-- On every base open, the resolution comparison is a quasi-isomorphism. -/
theorem resolutionSections_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (U : Opens Y) (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((((CategoryTheory.evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj (op U)).mapHomologicalComplex _).map
        (presheafResolutionMap f hLC I)) b) :=
  by
    exact TopCat.SingularCochainSheaf.sectionsComparison_isIso X (AddCommGrpCat.of ℤ) hLC
      (integerResolution X I) ((Opens.map f).obj U) b

/-! ## Cohomology presheaves and the page-two comparison -/

/-- The presheaf `U ↦ Hᵇ(f⁻¹U; ℤ)` of singular cohomology of inverse images. -/
abbrev preCohomology {X Y : TopCat.{0}} (f : X ⟶ Y) (b : ℕ) : TopCat.Presheaf AddCommGrpCat.{0} Y :=
  (singularPresheafComplex f).homology b

/-- The map `Hᵇ(f⁻¹U; ℤ) → Γ(U, Rᵇf_*ℤ_X)`: cohomology of the comparison
`C^•(f⁻¹U; ℤ) → Γ(U, f_*I^•)`, followed by the sheafification unit of the resolution
cohomology presheaf and the identification of its sheafification with `Rᵇf_*ℤ_X`. -/
def cohomologyUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (b : ℕ) :
    preCohomology f b ⟶ (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b).presheaf :=
  HomologicalComplex.homologyMap (presheafComparison f hLC I) b ≫
    CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
      (_root_.CategoryTheory.Sheaf.Leray.homologyPresheaf (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) b) ≫
    (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
      (TopCat.ConstantSheaf.integralSheaf X) I b).inv.hom

/-- On every base open the comparison `C^•(f⁻¹U; ℤ) → Γ(U, f_*I^•)` is a quasi-isomorphism,
so it induces an isomorphism of cohomology presheaves. -/
private theorem presheafComparison_homologyMap_isIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap (presheafComparison f hLC I) b) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (unop U)
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (unop U)
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (unop U)
  let E := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (X := Y) (unop U)
  have h1 := unitSections_isIso f hLC (unop U) b
  have h2 := resolutionSections_isIso f hLC I (unop U) b
  have hcomp : IsIso (HomologicalComplex.homologyMap
      ((E.mapHomologicalComplex _).map (presheafComparison f hLC I)) b) := by
    rw [presheafComparison, Functor.map_comp, HomologicalComplex.homologyMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have hnat := _root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso_hom_naturality
    (presheafComparison f hLC I) E b
  have : IsIso (E.map (HomologicalComplex.homologyMap (presheafComparison f hLC I) b)) := by
    have hE : E.map (HomologicalComplex.homologyMap (presheafComparison f hLC I) b) =
        (_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso _ E b).inv ≫
          HomologicalComplex.homologyMap
            ((E.mapHomologicalComplex _).map (presheafComparison f hLC I)) b ≫
          (_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso _ E b).hom := by
      rw [hnat, Iso.inv_hom_id_assoc]
    rw [hE]
    infer_instance
  exact this

/-- Sheafifying the cohomology unit gives an isomorphism onto `Rᵇf_*ℤ_X`
(Sella, Proposition 0.2; Hartshorne III.8.1). -/
theorem cohomologyUnit_sheafification_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] (b : ℕ) :
    IsIso ((TopCat.Sheaf.sheafification Y).map (cohomologyUnit f hLC I b)) := by
  have := presheafComparison_homologyMap_isIso f hLC I b
  have h2 : IsIso ((TopCat.Sheaf.sheafification Y).map (CategoryTheory.toSheafify
      (Opens.grothendieckTopology Y) (_root_.CategoryTheory.Sheaf.Leray.homologyPresheaf
        (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) b))) :=
    ((Opens.grothendieckTopology Y).W_iff _).1 ((Opens.grothendieckTopology Y).W_toSheafify _)
  have h3 : IsIso (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
      (TopCat.ConstantSheaf.integralSheaf X) I b).inv.hom :=
    Iso.isIso_hom ((sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat).mapIso
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
        (TopCat.ConstantSheaf.integralSheaf X) I b).symm)
  rw [cohomologyUnit, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- The Čech cohomology `Ȟᵃ(Y; U ↦ Hᵇ(f⁻¹U; ℤ))`: the page-two term of the singular Čech
model. -/
abbrev singularPageTwo {X Y : TopCat.{0}} (f : X ⟶ Y) (a b : ℕ) : AddCommGrpCat.{0} :=
  TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (preCohomology f b) a

/-- The map from the singular page-two term to `Hᵃ(Y; Rᵇf_*ℤ_X)`: change of coefficients
along the cohomology unit followed by the Čech-to-sheaf-cohomology comparison. -/
def pageTwoCohomologyMap {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    singularPageTwo f a b →+ CategoryTheory.Sheaf.H.{0}
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b) a :=
  ((((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).app
    (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b)).hom).comp
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I b) a).hom

/-- Singular cochains on an empty space vanish, so the singular cohomology presheaf vanishes on
the empty open. -/
private theorem preCohomology_empty_isZero {X Y : TopCat.{0}} (f : X ⟶ Y) (b : ℕ) :
    IsZero ((preCohomology f b).obj (op (⊥ : Opens Y))) := by
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_additive (⊥ : Opens Y)
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteLimits (⊥ : Opens Y)
  have := _root_.CategoryTheory.Sheaf.Leray.presheafEvaluation_preservesFiniteColimits (⊥ : Opens Y)
  refine IsZero.of_iso ?_ (_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
    (singularPresheafComplex f) (_root_.CategoryTheory.Sheaf.Leray.presheafEvaluation (⊥ : Opens Y)) b).symm
  apply ShortComplex.isZero_homology_of_isZero_X₂
  change IsZero (AddCommGrpCat.of (AlgebraicTopology.SingularCochains.Cochains
    ((Opens.map f).obj (⊥ : Opens Y)) (AddCommGrpCat.of ℤ) b))
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun u v => ?_⟩
  refine AlgebraicTopology.SingularCochains.cochain_ext _ b fun σ => ?_
  exact ((σ ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (b + 1))).2⟩).2).elim

/-- The page-two comparison map is bijective: on a compact Hausdorff base, Čech cohomology
depends only on the sheafification of the coefficient presheaf (Godement II.5.10) and agrees
with sheaf cohomology (Godement II.5.10.1). -/
theorem pageTwoCohomologyMap_bijective {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    Function.Bijective (pageTwoCohomologyMap f hLC I a b) := by
  have hsh := cohomologyUnit_sheafification_isIso f hLC I b
  have hQ : IsZero ((_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) b).presheaf.obj (op (⊥ : Opens Y))) :=
    ((_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f
      (TopCat.ConstantSheaf.integralSheaf X) b).isTerminalOfEmpty).isZero
  have h1 := TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_isIso_of_sheafification
    (cohomologyUnit f hLC I b) (preCohomology_empty_isZero f b) hQ a
  have e1 : (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a ≫
      (TopologicalSpace.OpenCover.SetOpenCover.extToCechCohomology Y).app a = 𝟙 _ :=
    congrArg (fun η => CohomologicalDeltaFunctor.Hom.app η a)
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt_comp_extToCechCohomology Y)
  have e2 : (TopologicalSpace.OpenCover.SetOpenCover.extToCechCohomology Y).app a ≫
      (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a = 𝟙 _ :=
    congrArg (fun η => CohomologicalDeltaFunctor.Hom.app η a)
      (TopologicalSpace.OpenCover.SetOpenCover.extToCechCohomology_comp_cechCohomologyToExt Y)
  have h2 : IsIso (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).app
      (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b)) :=
    have : IsIso ((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a) :=
      ⟨_, e1, e2⟩
    inferInstance
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h2).comp
    ((ConcreteCategory.isIso_iff_bijective _).1 h1)

/-- The page-two comparison `Ψ₂^{a,b}` from the singular page-two term to the page-two term of
the resolution Leray spectral sequence. -/
def pageTwoComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    singularPageTwo f a b ≃+
      ((_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence f I).page 2).X (a, b) :=
  (AddEquiv.ofBijective (pageTwoCohomologyMap f hLC I a b)
    (pageTwoCohomologyMap_bijective f hLC I a b)).trans
      (_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I a b).symm

/-- In sheaf-cohomology coordinates the page-two comparison is the Čech-to-sheaf-cohomology
map applied after change of coefficients along the cohomology unit. -/
theorem pageTwoComparison_coordinate {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (a b : ℕ)
    (x : singularPageTwo f a b) :
    _root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I a b (pageTwoComparison f hLC I a b x) =
      (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).app
        (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b))
          (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap (cohomologyUnit f hLC I b) a x) := by
  rw [pageTwoComparison, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-! ## Comparison of canonical two-extensions -/

/-- The complex `𝒮^•_Y` of sheaves on the base obtained by sheafifying the presheaf complex
`U ↦ C^•(f⁻¹U; ℤ)`. -/
def singularSheafComplex {X Y : TopCat.{0}} (f : X ⟶ Y) :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ :=
  ((TopCat.Sheaf.sheafification Y).mapHomologicalComplex (ComplexShape.up ℕ)).obj (singularPresheafComplex f)

/-- The unit `Hᵇ(f⁻¹U; ℤ) → Γ(U, Hᵇ(𝒮^•_Y))`: sheafification of the cohomology presheaf,
followed by the identification of the sheafified homology with the homology of the sheafified
complex (sheafification is exact). -/
def singularHomologySheafUnit {X Y : TopCat.{0}} (f : X ⟶ Y) (b : ℕ) :
    preCohomology f b ⟶ ((singularSheafComplex f).homology b).obj :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (preCohomology f b) ≫
    (CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
      (TopCat.Sheaf.sheafification Y) b).inv.hom

/-- On a compact Hausdorff base, the unit induces a bijection on Čech cohomology: Čech
cohomology depends only on the sheafification of the coefficient presheaf (Godement II.5.10). -/
theorem singularHomologySheafUnit_cech_bijective {X Y : TopCat.{0}} (f : X ⟶ Y)
    [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    Function.Bijective (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
      (singularHomologySheafUnit f b) a) := by
  have h1 : IsIso ((TopCat.Sheaf.sheafification Y).map (CategoryTheory.toSheafify
      (Opens.grothendieckTopology Y) (preCohomology f b))) :=
    ((Opens.grothendieckTopology Y).W_iff _).1 ((Opens.grothendieckTopology Y).W_toSheafify _)
  have h2 : IsIso (CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
      (TopCat.Sheaf.sheafification Y) b).inv.hom :=
    Iso.isIso_hom ((TopCat.Sheaf.forget AddCommGrpCat Y).mapIso
      (CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
        (TopCat.Sheaf.sheafification Y) b).symm)
  have : IsIso ((TopCat.Sheaf.sheafification Y).map (singularHomologySheafUnit f b)) := by
    have e := (TopCat.Sheaf.sheafification Y).map_comp (CategoryTheory.toSheafify
      (Opens.grothendieckTopology Y) (preCohomology f b)) (CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
        (singularPresheafComplex f) (TopCat.Sheaf.sheafification Y) b).inv.hom
    have hc : IsIso ((TopCat.Sheaf.sheafification Y).map (CategoryTheory.toSheafify
        (Opens.grothendieckTopology Y) (preCohomology f b)) ≫
        (TopCat.Sheaf.sheafification Y).map (CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
          (singularPresheafComplex f) (TopCat.Sheaf.sheafification Y) b).inv.hom) := inferInstance
    exact e ▸ hc
  have hQ : IsZero (((singularSheafComplex f).homology b).obj.obj (op (⊥ : Opens Y))) :=
    ((singularSheafComplex f).homology b).isTerminalOfEmpty.isZero
  exact (ConcreteCategory.isIso_iff_bijective _).1
    (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_isIso_of_sheafification
      (singularHomologySheafUnit f b) (preCohomology_empty_isZero f b) hQ a)

/-- The singular page-two term `Ȟᵃ(Y; U ↦ Hᵇ(f⁻¹U; ℤ))` is the Čech cohomology of the
homology sheaf `Hᵇ(𝒮^•_Y)`. -/
def singularHomologySheafCechEquiv {X Y : TopCat.{0}} (f : X ⟶ Y)
    [CompactSpace Y] [T2Space Y] (a b : ℕ) :
    singularPageTwo f a b ≃+ TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0})
      ((singularSheafComplex f).homology b).obj a :=
  AddEquiv.ofBijective
    (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
      (singularHomologySheafUnit f b) a).hom
    (singularHomologySheafUnit_cech_bijective f a b)

/-- The singular two-lift map `Ȟ⁰(Y; Hᵇ) → Ȟ²(Y; Hᵇ⁻¹)` for `b = q + 1`: the composite of the two
Čech connecting maps of the canonical four-term sequence of `𝒮^•_Y` in degrees `q`, `q + 1`. -/
def singularLift {X Y : TopCat.{0}} (f : X ⟶ Y) [CompactSpace Y] [T2Space Y] (q : ℕ) :
    singularPageTwo f 0 (q + 1) →+ singularPageTwo f 2 q :=
  (singularHomologySheafCechEquiv f 2 q).symm.toAddMonoidHom.comp
    ((TopologicalSpace.OpenCover.SetOpenCover.refinedLift
      (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution (singularSheafComplex f) q)).hom.comp
        (singularHomologySheafCechEquiv f 0 (q + 1)).toAddMonoidHom)

/-- The comparison chain map `𝒮^•_Y → f_*I^•`: the sheafified comparison
`C^•(f⁻¹U; ℤ) → Γ(U, f_*I^•)`. -/
private def sheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) :
    singularSheafComplex f ⟶ _root_.CategoryTheory.Sheaf.Leray.pushedResolution f I :=
  ((TopCat.Sheaf.sheafification Y).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (presheafComparison f hLC I) ≫
    (_root_.CategoryTheory.Sheaf.Leray.sheafificationComplexIso
      (_root_.CategoryTheory.Sheaf.Leray.pushedResolution f I)).hom

/-- The map `Hᵇ(𝒮^•_Y) → Rᵇf_*ℤ_X` induced by the comparison chain map. -/
private def homologySheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (b : ℕ) :
    (singularSheafComplex f).homology b ⟶
      _root_.CategoryTheory.Sheaf.Leray.higherDirectImageSheaf f (TopCat.ConstantSheaf.integralSheaf X) b :=
  HomologicalComplex.homologyMap (sheafComparison f hLC I) b ≫
    (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I b).inv

set_option backward.isDefEq.respectTransparency false in
/-- The cohomology unit factors through the homology sheaf of `𝒮^•_Y`. -/
private theorem singularHomologySheafUnit_comp_homologySheafComparison {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hLC : LocallyContractibleSpace X)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) (b : ℕ) :
    singularHomologySheafUnit f b ≫ (homologySheafComparison f hLC I b).hom =
      cohomologyUnit f hLC I b := by
  let sh := TopCat.Sheaf.sheafification Y
  let J := _root_.CategoryTheory.Sheaf.Leray.pushedResolution f I
  let A := (sh.mapHomologicalComplex (ComplexShape.up ℕ)).map (presheafComparison f hLC I)
  let B := (_root_.CategoryTheory.Sheaf.Leray.sheafificationComplexIso J).hom
  have hφ : HomologicalComplex.homologyMap (sheafComparison f hLC I) b =
      HomologicalComplex.homologyMap A b ≫ HomologicalComplex.homologyMap B b :=
    HomologicalComplex.homologyMap_comp _ _ _
  have key : (_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
        sh b).inv ≫ (HomologicalComplex.homologyMap A b ≫ HomologicalComplex.homologyMap B b) ≫
        (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I b).inv =
      sh.map (HomologicalComplex.homologyMap (presheafComparison f hLC I) b) ≫
        (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
          (TopCat.ConstantSheaf.integralSheaf X) I b).inv := by
    rw [Category.assoc,
      ← _root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso_inv_naturality_assoc]
    change _ = _ ≫ ((_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso
        (_root_.CategoryTheory.Sheaf.Leray.underlyingPresheafComplex J) sh b).inv ≫
          HomologicalComplex.homologyMap B b) ≫
        (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I b).inv
    simp only [Category.assoc]
    rfl
  have key' := congrArg (fun φ => φ.hom) key
  have nat := CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Y)
    (HomologicalComplex.homologyMap (presheafComparison f hLC I) b)
  calc singularHomologySheafUnit f b ≫ (homologySheafComparison f hLC I b).hom
      = CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (preCohomology f b) ≫
          ((_root_.CategoryTheory.Sheaf.Leray.mapComplexHomologyIso (singularPresheafComplex f)
            sh b).inv ≫ (HomologicalComplex.homologyMap A b ≫ HomologicalComplex.homologyMap B b) ≫
            (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I b).inv).hom := by
        change (_ ≫ _) ≫ (HomologicalComplex.homologyMap (sheafComparison f hLC I) b ≫ _).hom = _
        rw [hφ, Category.assoc]
        rfl
    _ = CategoryTheory.toSheafify (Opens.grothendieckTopology Y) (preCohomology f b) ≫
          (sh.map (HomologicalComplex.homologyMap (presheafComparison f hLC I) b)).hom ≫
          (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionSheafificationIso f
            (TopCat.ConstantSheaf.integralSheaf X) I b).inv.hom := by
        rw [key']
        rfl
    _ = cohomologyUnit f hLC I b := by
        change _ ≫ CategoryTheory.sheafifyMap _ _ ≫ _ = _
        rw [← Category.assoc, ← nat, Category.assoc]
        rfl

section TwoExtensions
variable {Y : TopCat.{0}}

/-- A chain map induces a map between the canonical four-term homology sequences
`0 → Hⁿ → Kⁿ/Bⁿ → Zⁿ⁺¹ → Hⁿ⁺¹ → 0`. -/
private def homologyTwoStepResolutionMap {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (φ : K ⟶ L) (n : ℕ) :
    CategoryTheory.Abelian.ExtTransgression.TwoStepResolution.Hom
      (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution K n)
      (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution L n) where
  τF := HomologicalComplex.homologyMap φ n
  τ₁ := HomologicalComplex.opcyclesMap φ n
  τ₂ := HomologicalComplex.cyclesMap φ (n + 1)
  τ₃ := HomologicalComplex.homologyMap φ (n + 1)
  comm_ι := HomologicalComplex.homologyι_naturality φ n
  comm_f := HomologicalComplex.opcyclesToCycles_naturality φ n (n + 1)
  comm_g := (HomologicalComplex.homologyπ_naturality φ (n + 1)).symm

/-- The Čech-to-Ext comparison commutes with change of coefficients along a map of sheaves. -/
theorem cechCohomologyToExt_coefficientMap [CompactSpace Y] [T2Space Y]
    {F G : TopCat.Sheaf AddCommGrpCat.{0} Y} (θ : F ⟶ G) (a : ℕ)
    (x : TopologicalSpace.OpenCover.SetOpenCover.cechCohomology (A := AddCommGrpCat.{0}) F.obj a) :
    (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).app G)
        (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap θ.hom a x) =
      ((((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).app F) x).comp
        (Abelian.Ext.mk₀ θ) (add_zero a) :=
  ConcreteCategory.congr_hom (((TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyToExt Y).app a).naturality θ) x

set_option backward.isDefEq.respectTransparency false in
/-- The resolution transgression of a class pushed along a chain map into the pushed resolution
is the two-step class of the source complex, pushed along the same map. -/
private theorem resolutionTransgression_comparison {X : TopCat.{0}} (f : X ⟶ Y)
    (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X))
    {K : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (φ : K ⟶ _root_.CategoryTheory.Sheaf.Leray.pushedResolution f I) (q : ℕ)
    (e : Abelian.Ext.{0} (TopCat.ConstantSheaf.integralSheaf Y) (K.homology (q + 1)) 0) :
    _root_.CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I q
        (e.comp (Abelian.Ext.mk₀ (HomologicalComplex.homologyMap φ (q + 1) ≫
          (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I (q + 1)).inv))
          (add_zero 0)) =
      ((CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution K q).connectingTwo
          (TopCat.ConstantSheaf.integralSheaf Y) e).comp
        (Abelian.Ext.mk₀ (HomologicalComplex.homologyMap φ q ≫
          (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I q).inv))
        (add_zero 2) := by
  rw [_root_.CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution_apply_eq_connectingTwo,
    _root_.CategoryTheory.Sheaf.Leray.resolutionExtZeroIso_hom_apply,
    _root_.CategoryTheory.Sheaf.Leray.resolutionCohomologyIso_hom_apply]
  have h1 : Abelian.Ext.mk₀ (Abelian.Ext.addEquiv₀ (e.comp (Abelian.Ext.mk₀
        (HomologicalComplex.homologyMap φ (q + 1) ≫
          (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I (q + 1)).inv))
          (add_zero 0)) ≫
        (_root_.CategoryTheory.Sheaf.Leray.higherDirectImageResolutionIso f _ I (q + 1)).hom) =
      e.comp (Abelian.Ext.mk₀ (HomologicalComplex.homologyMap φ (q + 1))) (add_zero 0) := by
    rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_addEquiv₀_apply,
      Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [h1]
  erw [(homologyTwoStepResolutionMap φ q).connectingTwo_naturality]
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  rfl

end TwoExtensions

set_option backward.isDefEq.respectTransparency false in
/-- Equation (K): the page-two comparison carries the singular two-lift map to the resolution
transgression. Both sides are the image of `[δh]` for a refined pair `(z, h)`; formally, the
sheafified comparison `𝒮^•_Y → f_*I^•` maps the canonical four-term sequence of `𝒮^•_Y` to that
of `f_*I^•`, the Čech two-boundary is carried to the Ext two-step class, and that class is
natural in maps of four-term sequences. -/
theorem pageTwoComparison_singularLift {X Y : TopCat.{0}} (f : X ⟶ Y) (hLC : LocallyContractibleSpace X) (I : InjectiveResolution (TopCat.ConstantSheaf.integralSheaf X)) [T2Space X] [∀ V : Opens X, ParacompactSpace V] [CompactSpace Y] [T2Space Y] (q : ℕ)
    (x : singularPageTwo f 0 (q + 1)) :
    pageTwoComparison f hLC I 2 q (singularLift f q x) =
    (_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 2 q).symm
      (_root_.CategoryTheory.Sheaf.Leray.resolutionTransgressionAddOfResolution f I q
        (_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 0 (q + 1)
          (pageTwoComparison f hLC I 0 (q + 1) x))) := by
  apply (_root_.CategoryTheory.Sheaf.Leray.resolutionPostnikovE₂AddEquiv f I 2 q).injective
  rw [AddEquiv.apply_symm_apply, pageTwoComparison_coordinate, pageTwoComparison_coordinate,
    ← singularHomologySheafUnit_comp_homologySheafComparison f hLC I q,
    ← singularHomologySheafUnit_comp_homologySheafComparison f hLC I (q + 1),
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp,
    TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    cechCohomologyToExt_coefficientMap, cechCohomologyToExt_coefficientMap]
  have hlift : TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
      (singularHomologySheafUnit f q) 2 (singularLift f q x) =
      TopologicalSpace.OpenCover.SetOpenCover.refinedLift
        (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution (singularSheafComplex f) q)
        (TopologicalSpace.OpenCover.SetOpenCover.cechCohomologyCoefficientMap
          (singularHomologySheafUnit f (q + 1)) 0 x) :=
    (singularHomologySheafCechEquiv f 2 q).apply_symm_apply _
  rw [hlift]
  exact (congrArg (fun z => Abelian.Ext.comp z (Abelian.Ext.mk₀ (homologySheafComparison f hLC I q)) (add_zero 2))
    (TopologicalSpace.OpenCover.SetOpenCover.refinedLift_compare
      (CategoryTheory.Abelian.ExtTransgression.homologyTwoStepResolution (singularSheafComplex f) q) _)).trans
    (resolutionTransgression_comparison f I (sheafComparison f hLC I) q _).symm

end CategoryTheory.Sheaf.Leray.SingularComparison
