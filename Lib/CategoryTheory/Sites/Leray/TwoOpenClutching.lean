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
