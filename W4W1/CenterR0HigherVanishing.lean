/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import W4W1.CenterLerayAbutment
import W4W1.CenterR0H2Coordinate

/-!
# Local high-degree vanishings in the constant row

The literal zero-center Leray page has

`E₂^(p,0) = Hᵖ(B,R⁰f_*ℤ)`.

The already proved identification `R⁰f_*ℤ ≅ ℤ_B` and the two-sphere uniformization of `B`
therefore make the specific terms `E₂^(3,0)` and `E₂^(4,0)` vanish.  These two local facts are
exactly the off-axis input needed to control `d₂ : E₂^(0,2) ⟶ E₂^(2,1)`.  The same direct
constant-sheaf calculation at `E₂^(5,0)` kills the page-three target escape route for
`d₂ : E₂^(0,3) ⟶ E₂^(2,2)`.  No global cohomological-dimension or three-column-support
statement is asserted.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicTopology.SingularCochains
open CategoryTheory.Sheaf.Leray

namespace W4W1.CenterR0HigherVanishing

open W4W1.CenterLerayAbutment
open W4W1.CenterR0H2Coordinate

/-- Third integral singular homology of the actual compactified base vanishes. -/
theorem baseHomologyThree_subsingleton :
    Subsingleton ((chains Base).homology 3) := by
  let _ := SphereHomology.unitSphere_homology_subsingleton 1 3 (by decide) (by decide)
  exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
    baseSphereHomeomorph 3).injective.subsingleton

/-- Fourth integral singular homology of the actual compactified base vanishes. -/
theorem baseHomologyFour_subsingleton :
    Subsingleton ((chains Base).homology 4) := by
  let _ := SphereHomology.unitSphere_homology_subsingleton 1 4 (by decide) (by decide)
  exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
    baseSphereHomeomorph 4).injective.subsingleton

/-- Fifth integral singular homology of the actual compactified base vanishes. -/
theorem baseHomologyFive_subsingleton :
    Subsingleton ((chains Base).homology 5) := by
  let _ := SphereHomology.unitSphere_homology_subsingleton 1 5 (by decide) (by decide)
  exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
    baseSphereHomeomorph 5).injective.subsingleton

/-- Third native integral singular cohomology of the actual compactified base vanishes. -/
theorem baseSingularH3_subsingleton :
    Subsingleton ((complex Base IntegralCoefficients).homology 3) := by
  let hfree : Module.Free ℤ ((chains Base).homology 2) :=
    Module.Free.of_equiv baseHomologyTwoEquivInt.symm
  let hprojective : Module.Projective ℤ ((chains Base).homology 2) :=
    @Module.Projective.of_free ℤ inferInstance _ inferInstance inferInstance hfree
  exact
    @uliftIntCohomology_subsingleton_of_projective_of_homology
      Base inferInstance 2 hprojective baseHomologyThree_subsingleton

/-- Fourth native integral singular cohomology of the actual compactified base vanishes. -/
theorem baseSingularH4_subsingleton :
    Subsingleton ((complex Base IntegralCoefficients).homology 4) := by
  exact uliftIntCohomology_subsingleton_of_adjacent_homology Base 3
    baseHomologyThree_subsingleton baseHomologyFour_subsingleton

/-- Fifth native integral singular cohomology of the actual compactified base vanishes. -/
theorem baseSingularH5_subsingleton :
    Subsingleton ((complex Base IntegralCoefficients).homology 5) := by
  exact uliftIntCohomology_subsingleton_of_adjacent_homology Base 4
    baseHomologyFour_subsingleton baseHomologyFive_subsingleton

/-- Ext-defined degree-three cohomology of the integral constant sheaf on the actual base
vanishes. -/
theorem baseConstantH3_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of Base) IntegralCoefficients) 3) := by
  let e := baseSphereHomeomorph
  let _ : MetrizableSpace Base := e.isEmbedding.metrizableSpace
  let _ : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    normedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2))
  let _ : StronglyLocallyContractibleSpace SphereTwo :=
    chartedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2)) _
  let _ : StronglyLocallyContractibleSpace Base :=
    e.isOpenEmbedding.stronglyLocallyContractibleSpace
  let hLC : LocallyContractibleSpace Base :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (TopCat.of Base) IntegralCoefficients hLC 2).mpr baseSingularH3_subsingleton

/-- Ext-defined degree-four cohomology of the integral constant sheaf on the actual base
vanishes. -/
theorem baseConstantH4_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of Base) IntegralCoefficients) 4) := by
  let e := baseSphereHomeomorph
  let _ : MetrizableSpace Base := e.isEmbedding.metrizableSpace
  let _ : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    normedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2))
  let _ : StronglyLocallyContractibleSpace SphereTwo :=
    chartedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2)) _
  let _ : StronglyLocallyContractibleSpace Base :=
    e.isOpenEmbedding.stronglyLocallyContractibleSpace
  let hLC : LocallyContractibleSpace Base :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (TopCat.of Base) IntegralCoefficients hLC 3).mpr baseSingularH4_subsingleton

/-- Ext-defined degree-five cohomology of the integral constant sheaf on the actual base
vanishes. -/
theorem baseConstantH5_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of Base) IntegralCoefficients) 5) := by
  let e := baseSphereHomeomorph
  let _ : MetrizableSpace Base := e.isEmbedding.metrizableSpace
  let _ : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    normedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2))
  let _ : StronglyLocallyContractibleSpace SphereTwo :=
    chartedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2)) _
  let _ : StronglyLocallyContractibleSpace Base :=
    e.isOpenEmbedding.stronglyLocallyContractibleSpace
  let hLC : LocallyContractibleSpace Base :=
    StronglyLocallyContractibleSpace.locallyContractible
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (TopCat.of Base) IntegralCoefficients hLC 4).mpr baseSingularH5_subsingleton

/-- The literal Leray term `H³(B,R⁰f_*ℤ)` vanishes. -/
theorem actualE₂ThreeZero_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.Leray.E₂
      (CenterPageEntrance.centerProjection 0)
      (CenterPageEntrance.integralCoefficients 0) 3 0) := by
  let r0 := CenterFamily.centerProjection_integralConstant_r0Iso 0
  let h3 := (CategoryTheory.Sheaf.functorH
    (Opens.grothendieckTopology (TopCat.of Base)) 3).mapIso r0
  exact h3.symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    baseConstantH3_subsingleton

/-- The literal Leray term `H⁴(B,R⁰f_*ℤ)` vanishes. -/
theorem actualE₂FourZero_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.Leray.E₂
      (CenterPageEntrance.centerProjection 0)
      (CenterPageEntrance.integralCoefficients 0) 4 0) := by
  let r0 := CenterFamily.centerProjection_integralConstant_r0Iso 0
  let h4 := (CategoryTheory.Sheaf.functorH
    (Opens.grothendieckTopology (TopCat.of Base)) 4).mapIso r0
  exact h4.symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    baseConstantH4_subsingleton

/-- The literal Leray term `H⁵(B,R⁰f_*ℤ)` vanishes. -/
theorem actualE₂FiveZero_subsingleton :
    Subsingleton (CategoryTheory.Sheaf.Leray.E₂
      (CenterPageEntrance.centerProjection 0)
      (CenterPageEntrance.integralCoefficients 0) 5 0) := by
  let r0 := CenterFamily.centerProjection_integralConstant_r0Iso 0
  let h5 := (CategoryTheory.Sheaf.functorH
    (Opens.grothendieckTopology (TopCat.of Base)) 5).mapIso r0
  exact h5.symm.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
    baseConstantH5_subsingleton

/-- The genuine page-two group `E₂^(3,0)` of the pushed-resolution spectral sequence
vanishes. -/
theorem pageTwoThreeZero_subsingleton :
    Subsingleton (((spectralSequence.page 2).X (3, 0) : AddCommGrpCat) : Type 1) := by
  exact (resolutionPostnikovE₂AddEquiv
    (CenterPageEntrance.centerProjection 0) Resolution 3 0).subsingleton_congr.mpr
      actualE₂ThreeZero_subsingleton

/-- The genuine page-two object `E₂^(3,0)` is zero. -/
theorem pageTwoThreeZero_isZero :
    IsZero ((spectralSequence.page 2).X (3, 0)) := by
  let _ : Subsingleton (((spectralSequence.page 2).X (3, 0) : AddCommGrpCat) : Type 1) :=
    pageTwoThreeZero_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The genuine page-two group `E₂^(4,0)` of the pushed-resolution spectral sequence
vanishes. -/
theorem pageTwoFourZero_subsingleton :
    Subsingleton (((spectralSequence.page 2).X (4, 0) : AddCommGrpCat) : Type 1) := by
  exact (resolutionPostnikovE₂AddEquiv
    (CenterPageEntrance.centerProjection 0) Resolution 4 0).subsingleton_congr.mpr
      actualE₂FourZero_subsingleton

/-- The genuine page-two object `E₂^(4,0)` is zero. -/
theorem pageTwoFourZero_isZero :
    IsZero ((spectralSequence.page 2).X (4, 0)) := by
  let _ : Subsingleton (((spectralSequence.page 2).X (4, 0) : AddCommGrpCat) : Type 1) :=
    pageTwoFourZero_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The genuine page-two group `E₂^(5,0)` of the pushed-resolution spectral sequence
vanishes. -/
theorem pageTwoFiveZero_subsingleton :
    Subsingleton (((spectralSequence.page 2 (by omega)).X (5, 0) : AddCommGrpCat) : Type 1) := by
  exact (resolutionPostnikovE₂AddEquiv
    (CenterPageEntrance.centerProjection 0) Resolution 5 0).subsingleton_congr.mpr
      actualE₂FiveZero_subsingleton

/-- The genuine page-two object `E₂^(5,0)` is zero. -/
theorem pageTwoFiveZero_isZero :
    IsZero ((spectralSequence.page 2 (by omega)).X (5, 0)) := by
  let _ : Subsingleton
      (((spectralSequence.page 2 (by omega)).X (5, 0) : AddCommGrpCat) : Type 1) :=
    pageTwoFiveZero_subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end W4W1.CenterR0HigherVanishing
