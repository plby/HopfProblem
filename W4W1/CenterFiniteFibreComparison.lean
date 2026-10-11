/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Mathlib.Topology.Metrizable.Urysohn
import W4W1.CenterFiniteRadiusPreimage
import W4W1.CenterHigherNearbyComparison

/-!
# Ext-to-native comparison on charged finite center fibres

This CHARGED production adapter uses the all-positive-degree constant-sheaf comparison together
with the literal finite-fibre/filling homotopy equivalence.  It addresses only the second field of
the factored finite-point comparison; the stalk-to-fibre map remains governed by the cofinal
evaluation
criterion.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.SingularCochains
open scoped ContinuousMap

namespace W4W1.CenterFiniteFibreComparison

open W4W1.CenterFiniteRadiusPreimage
open W4W1.CenterHigherCohomologySpecialization
open W4W1.CenterHigherNearbyComparison
open SpecialPeriods.Threefold.EllipticGeometry

/-- Definitional carrier normalization between the literal point fibre used by Leray evaluation
and the preimage-singleton fibre used by the charged geometric adapter. -/
def specialFibreHomeomorph (ell : ℤ) (j : Elliptic.Kind) :
    SpecialFibre ell j ≃ₜ finiteFibre ell j :=
  Homeomorph.refl _

/-- Definitional elliptic-branch normalization for the fixed finite filling model. -/
def localSpaceFiniteFillingHomeomorph (j : Elliptic.Kind) :
    LocalSpace j ≃ₜ FiniteFilling j :=
  Homeomorph.refl _

/-- The literal charged finite fibre and the fixed local filling model are homotopy equivalent. -/
def specialFibreFillingHomotopyEquiv (ell : ℤ) (j : Elliptic.Kind) :
    SpecialFibre ell j ≃ₕ FiniteFilling j :=
  (specialFibreHomeomorph ell j).toHomotopyEquiv.trans
    ((centralSurfaceFiniteFibreHomeomorph ell j).symm.toHomotopyEquiv.trans
      ((pieceSurfaceHomotopyEquiv j).trans
        (localSpaceFiniteFillingHomeomorph j).toHomotopyEquiv))

/-- The positive-degree Ext group of the actual finite fibre is canonically identified with
native singular cohomology of the fixed finite filling, using the explicit homotopy equivalence. -/
def fibreExtToFilling (ell : ℤ) (m : ℕ) (j : Elliptic.Kind) :
    SpecialFibreExt ell j m ≅ (complex (FiniteFilling j) A).homology (m + 1) := by
  let p := (SpecialPeriods.EllipticFilling.specialLocalData j).centralPeriod
  letI : MulAction (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction j p j.twist (Elliptic.mainTwist_admissible j).1
  letI : ContinuousConstSMul (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction_continuous j p j.twist (Elliptic.mainTwist_admissible j).1
  letI : IsCancelSMul (Elliptic.CyclicGroup j) p.val.Torus :=
    Elliptic.affineAction_free j p j.twist (Elliptic.mainTwist_admissible j)
  letI : T2Space (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.spaceT2Space (Elliptic.CyclicGroup j) p.val.Torus
  letI : SecondCountableTopology
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.spaceSecondCountableTopology
      (Elliptic.CyclicGroup j) p.val.Torus
  letI : StronglyLocallyContractibleSpace ComplexPlane₂ :=
    normedSpaceStronglyLocallyContractible ComplexPlane₂
  letI : ChartedSpace ComplexPlane₂
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    Elliptic.FiniteQuotient.chartedSpace
      (E := ComplexPlane₂) (Elliptic.CyclicGroup j) p.val.Torus
  letI : StronglyLocallyContractibleSpace
      (SpecialPeriods.EllipticFilling.SpecialCentralSurface j) :=
    chartedSpaceStronglyLocallyContractible ComplexPlane₂ _
  letI : T2Space (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).t2Space
  letI : SecondCountableTopology (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).symm.secondCountableTopology
  letI : StronglyLocallyContractibleSpace (SpecialFibre ell j) :=
    (centralSurfaceFiniteFibreHomeomorph ell j).symm.isOpenEmbedding
      |>.stronglyLocallyContractibleSpace
  letI : MetrizableSpace (SpecialFibre ell j) := by infer_instance
  let hFibreLC : LocallyContractibleSpace (SpecialFibre ell j) :=
    StronglyLocallyContractibleSpace.locallyContractible
  letI : T2Space (FiniteFilling j) :=
    SpecialPeriods.Threefold.localPiece_t2Space (Option.some (Option.some j))
  letI : SecondCountableTopology (FiniteFilling j) :=
    SpecialPeriods.Threefold.localPiece_secondCountable (Option.some (Option.some j))
  letI : ChartedSpace (ℂ × ComplexPlane₂) (FiniteFilling j) :=
    SpecialPeriods.Threefold.localPieceChartedSpace (Option.some (Option.some j))
  letI : StronglyLocallyContractibleSpace ℂ :=
    normedSpaceStronglyLocallyContractible ℂ
  letI : StronglyLocallyContractibleSpace (ℂ × ComplexPlane₂) := inferInstance
  letI : StronglyLocallyContractibleSpace (FiniteFilling j) :=
    chartedSpaceStronglyLocallyContractible (ℂ × ComplexPlane₂) _
  letI : LocallyCompactSpace (FiniteFilling j) :=
    ChartedSpace.locallyCompactSpace (ℂ × ComplexPlane₂) _
  letI : MetrizableSpace (FiniteFilling j) :=
    metrizableSpace_of_t3_secondCountable _
  let hFillingLC : LocallyContractibleSpace (FiniteFilling j) :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
      (TopCat.of (SpecialFibre ell j)) A hFibreLC m).trans
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso A
      (specialFibreFillingHomotopyEquiv ell j) (m + 1)).symm

/-- The finite comparison package is reduced to the sole cofinal evaluation-bijectivity
obligation; its Ext-to-filling field is now unconditional. -/
def requiredSpecialComparisonOfCofinalEvaluation
    (ell : ℤ) (m : ℕ) (j : Elliptic.Kind)
    (hlocal : RequiredCofinalFibreEvaluation ell m j) :
    RequiredSpecialFibreComparison ell m j :=
  RequiredSpecialFibreComparison.ofCofinalEvaluation hlocal
    (fibreExtToFilling ell m j)

end W4W1.CenterFiniteFibreComparison
