/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
public import Lib.Topology.Sheaves.Cohomology.HomeomorphProjectiveDimension
public import Lib.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Lib.AlgebraicTopology.SingularCochains.Relative

/-!
# Topological invariants of a homeomorphism over a base

A homeomorphism `H : X ≅ Y` carries an injective resolution of an abelian sheaf on `X` to one of
the transported sheaf on `Y`. If `H` lies over a base, `q ∘ H = p`, the pushed-forward resolutions
along `p` and `q` are identified, hence so are the resolution Leray spectral sequences and spectral
objects, with all their differentials. A homeomorphism also identifies fundamental groups and
singular homology and cohomology.
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ComplexGeometry.CuspFilling

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The image of an injective resolution under the sheaf equivalence of a homeomorphism. -/
def transportedResolution {X Y : TopCat.{u}} (H : X ≅ Y)
    {F : CategoryTheory.Sheaf.Leray.AbelianSheaf X} (I : InjectiveResolution F) :
    InjectiveResolution ((TopCat.Sheaf.equivalenceOfIso H).functor.obj F) where
  cocomplex := ((TopCat.Sheaf.equivalenceOfIso H).functor.mapHomologicalComplex _).obj I.cocomplex
  injective n := ((TopCat.Sheaf.equivalenceOfIso H).map_injective_iff _).2 (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (TopCat.Sheaf.equivalenceOfIso H).functor
      (ComplexShape.up ℕ) 0).inv.app F ≫
    ((TopCat.Sheaf.equivalenceOfIso H).functor.mapHomologicalComplex _).map I.ι
  quasiIso := inferInstance

/-- Over a base, the pushed-forward resolutions along `p` and `q` agree. -/
def pushedResolutionIso {X Y B : TopCat.{u}} (H : X ≅ Y)
    (p : X ⟶ B) (q : Y ⟶ B) (hover : H.hom ≫ q=p)
    {F : CategoryTheory.Sheaf.Leray.AbelianSheaf X} (I : InjectiveResolution F) :
    CategoryTheory.Sheaf.Leray.pushedResolution p I ≅
      CategoryTheory.Sheaf.Leray.pushedResolution q (transportedResolution H I) := by
  subst hover
  exact Iso.refl _

/-- Over a base, the resolution Leray spectral sequences along `p` and `q` agree. -/
def leraySpectralSequenceIso {X Y B : TopCat.{u}} (H : X ≅ Y)
    (p : X ⟶ B) (q : Y ⟶ B) (hover : H.hom ≫ q=p)
    {F : CategoryTheory.Sheaf.Leray.AbelianSheaf X} (I : InjectiveResolution F) :
    CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence p I ≅
      CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralSequence q (transportedResolution H I) := by
  subst hover
  exact Iso.refl _

/-- Over a base, the resolution Leray spectral objects along `p` and `q` agree. -/
def leraySpectralObjectIso {X Y B : TopCat.{u}} (H : X ≅ Y)
    (p : X ⟶ B) (q : Y ⟶ B) (hover : H.hom ≫ q=p)
    {F : CategoryTheory.Sheaf.Leray.AbelianSheaf X} (I : InjectiveResolution F) :
    CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject p I ≅
      CategoryTheory.Sheaf.Leray.resolutionPostnikovSpectralObject q (transportedResolution H I) := by
  subst hover
  exact Iso.refl _

/-- A homeomorphism identifies fundamental groups, singular homology and singular cohomology. -/
theorem topological_invariants {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) :
    (∀ x, Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (H x))) ∧
    (∀ n, Nonempty (SingularMayerVietoris.SingularHomology X n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology Y n)) ∧
    ∀ n, Nonempty (RelativeSingularCohomology.SingularCohomology X n ≅
      RelativeSingularCohomology.SingularCohomology Y n) :=
  ⟨fun x => ⟨FundamentalGroup.mulEquivOfHomotopyEquiv H.toHomotopyEquiv x⟩,
    fun n => ⟨SingularHomology.homeomorphHomologyEquiv H n⟩,
    fun n => ⟨(AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso
      RelativeSingularCohomology.intCoeff H.toHomotopyEquiv n).symm⟩⟩

end ComplexGeometry.CuspFilling
end
