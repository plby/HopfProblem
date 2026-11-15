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

end CategoryTheory.Sheaf.Leray.SingularComparison
