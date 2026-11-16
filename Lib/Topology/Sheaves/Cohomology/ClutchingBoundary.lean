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
