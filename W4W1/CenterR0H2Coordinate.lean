/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/

import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Hopf.Proof.SingularHomology
import Hopf.Proof.SphereTopology
import Hopf.Proof.LCP.AnalyticFillings
import W4W1.CenterR0Comparison
import W4W1.CenterPageEntrance

/-!
# The degree-two coordinate on the center family's actual `R⁰`

For `i = 0, 1, 2`, the outer terms of the literal resolution transgressions are

* `H⁰(B, R¹f_*ℤ)`, `H⁰(B, R²f_*ℤ)`, and `H⁰(B, R³f_*ℤ)`, and
* `H²(B, R⁰f_*ℤ)`, `H²(B, R¹f_*ℤ)`, and `H²(B, R²f_*ℤ)`.

This CHARGED owner computes only the first target, which is independently complete.  The existing
degree-zero comparison identifies the actual `R⁰` with the integral constant sheaf.  The triangle
uniformization identifies its base with the two-sphere; sphere homology, the local integral
universal coefficient theorem, and the canonical constant-sheaf/singular comparison then give a
literal integral-linear coordinate
`CenterPageEntrance.E₂ 0 2 0 ≃ₗ[ℤ] ℤ`.

The three source calculations still require extension across the punctures of the known
regular-locus local systems.  No present theorem computes the remaining two degree-two targets.
This file assumes no proper base change or local-system extension, constructs no spectral
sequence, differential identification, abutment, filtration, or world arrow, and packages no
unresolved coordinate as data.
-/

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT

namespace W4W1.CenterR0H2Coordinate

/-- The literal compactified triangle base of the center projection. -/
abbrev Base := SpecialPeriods.TriangleCompactifiedOrbitSpace

/-- The small integral coefficient object used by the actual center-family sheaves. -/
abbrev IntegralCoefficients : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (ULift.{0} ℤ)

/-- The additive structure on constant-sheaf cohomology used by the displayed linear
coordinates. -/
local instance baseCohomologyAddCommGroup (n : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of Base) IntegralCoefficients) n) :=
  CategoryTheory.Sheaf.instAddCommGroupH _ n

/-- The standard two-sphere in the repository's unit-sphere convention. -/
abbrev SphereTwo := SphereHomology.UnitSphere 2

/-- Uniformization followed by stereographic compactification identifies the actual base with
the standard two-sphere. -/
def baseSphereHomeomorph : Base ≃ₜ SphereTwo :=
  SpecialPeriods.Triangle.triangleSphereUniformizationHomeomorph.trans
    (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) (by
      simp [Complex.finrank_real_complex]))

/-- The orientation coordinate on second integral singular homology of the actual base. -/
def baseHomologyTwoEquivInt :
    (chains Base).homology 2 ≃ₗ[ℤ] ℤ :=
  (PeriodTorusHigherHomology.homeomorphHomologyEquiv baseSphereHomeomorph 2).trans
    (SphereHomology.unitSphereHomologyTopEquiv 1)

/-- First integral singular homology of the actual base vanishes. -/
theorem baseHomologyOne_subsingleton :
    Subsingleton ((chains Base).homology 1) := by
  let _ := SphereHomology.unitSphere_homology_one_subsingleton 0
  exact (PeriodTorusHigherHomology.homeomorphHomologyEquiv
    baseSphereHomeomorph 1).injective.subsingleton

/-- Kronecker evaluation and the orientation coordinate identify native integral singular
cohomology in degree two with the integers. -/
def baseSingularH2EquivInt :
    (complex Base IntegralCoefficients).homology 2 ≃ₗ[ℤ] ℤ := by
  letI : Subsingleton ((chains Base).homology 1) :=
    baseHomologyOne_subsingleton
  letI : Module.Free ℤ ((chains Base).homology 1) :=
    Module.Free.of_subsingleton ℤ _
  letI : Module.Projective ℤ ((chains Base).homology 1) :=
    Module.Projective.of_free
  let f := uliftIntCohomologyEvaluation (chains Base) 1
  letI : IsIso f :=
    singularUliftIntCohomologyEvaluation_isIso_of_projective Base 1
  exact ((asIso f).addCommGroupIsoToAddEquiv.toIntLinearEquiv).trans
    (baseHomologyTwoEquivInt.dualMap.symm.trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- Ext-defined degree-two cohomology of the integral constant sheaf on the actual base has its
canonical comparison-induced integral coordinate. -/
def baseConstantH2EquivInt :
    CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.sheaf (TopCat.of Base) IntegralCoefficients) 2 ≃ₗ[ℤ] ℤ := by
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
  exact (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular
    (TopCat.of Base) IntegralCoefficients hLC 1).addCommGroupIsoToAddEquiv
      |>.toIntLinearEquiv
      |>.trans baseSingularH2EquivInt

/-- The actual outer target `E₂^{2,0} = H²(B, R⁰f_*ℤ)` at zero framing is a free rank-one
integral module. -/
def centerE₂TwoZeroEquivInt :
    CenterPageEntrance.E₂ 0 2 0 ≃ₗ[ℤ] ℤ := by
  let r0 := CenterFamily.centerProjection_integralConstant_r0Iso 0
  let h2 := (CategoryTheory.Sheaf.functorH
    (Opens.grothendieckTopology (TopCat.of Base)) 2).mapIso r0
  exact h2.symm.addCommGroupIsoToAddEquiv.toIntLinearEquiv.trans
    baseConstantH2EquivInt

end W4W1.CenterR0H2Coordinate
