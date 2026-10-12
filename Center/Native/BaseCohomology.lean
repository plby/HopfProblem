/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Proof.Topology.Sheaves.Cohomology.SphereTwo
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularCochains.Vanishing
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Center.Native.BaseSphere
import Center.Native.LerayPage

/-!
# Sheaf cohomology of the compactified base

The compactified base `ℍ/Γ ∪ {cusp}` is the two-sphere (`compactBaseHomeomorphSphere`), so

* the constant integral sheaf on it has projective dimension less than three
  (`baseUnitSheaf_hasProjectiveDimensionLT_three`, Godement's covering-dimension theorem through
  `Center.Proof.Topology.Sheaves.Cohomology.SphereTwo`): every abelian sheaf on the base has
  vanishing cohomology in degrees `≥ 3`, in particular every Leray term `E₂^{a,b}` of the
  projection `X_ℓ → ℍ/Γ ∪ {cusp}` with `a ≥ 3` vanishes, for every `ℓ`
  (`e₂_subsingleton_of_three_le`, `pageTwo_isZero_of_three_le`);
* the constant integral sheaf has `H² ≅ ℤ` (`baseConstantH2EquivInt`), by the comparison with
  singular cohomology on the locally contractible base and the singular homology of the sphere.

This is the native analogue of `W4W1/CenterBaseCohomologicalDimension.lean` and of the base
part of `W4W1/CenterR0H2Coordinate.lean`.  Everything in this module is proved.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TopologicalSpace Opposite
open AlgebraicTopology.SingularCochains
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
open CategoryTheory.Sheaf.Leray

attribute [local instance] HasDerivedCategory.standard

namespace Center.Native

/-- The standard two-sphere. -/
abbrev SphereTwo := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The small integral coefficient object. -/
abbrev IntegralCoefficients : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

/-- The constant integral sheaf on the compactified base. -/
abbrev baseUnitSheaf : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat :=
  TopCat.ConstantSheaf.integralSheaf CompactBaseCat

/-! ## The cohomological dimension of the base -/

/-- The constant integral sheaf on the compactified base has projective dimension less than
three (the base is the two-sphere). -/
theorem baseUnitSheaf_hasProjectiveDimensionLT_three : HasProjectiveDimensionLT baseUnitSheaf 3 :=
  TopCat.Sheaf.hasProjectiveDimensionLT_three_of_homeomorph_sphereTwo compactBaseHomeomorphSphere

/-- Every abelian sheaf on the compactified base has trivial cohomology in degrees `≥ 3`. -/
theorem baseSheafCohomology_subsingleton (F : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat)
    (n : ℕ) (hn : 3 ≤ n) : Subsingleton (CategoryTheory.Sheaf.H.{0} F n) := by
  let _ : HasProjectiveDimensionLT baseUnitSheaf 3 := baseUnitSheaf_hasProjectiveDimensionLT_three
  exact HasProjectiveDimensionLT.subsingleton baseUnitSheaf 3 n hn F

namespace CuspCapData

variable (D : CuspCapData) (ℓ : ℤ)

instance e₂AddCommGroup' (a b : ℕ) :
    AddCommGroup (CategoryTheory.Sheaf.Leray.E₂ (D.projectionHom ℓ) (D.Coefficients ℓ) a b) :=
  CategoryTheory.Sheaf.Leray.sheafCohomologyAddCommGroup _ _

/-- The Leray terms `Hᵃ(ℍ/Γ ∪ {cusp}, Rᵇ(projection ℓ)_* ℤ)` vanish for `a ≥ 3`. -/
theorem e₂_subsingleton_of_three_le (a b : ℕ) (ha : 3 ≤ a) :
    Subsingleton (CategoryTheory.Sheaf.Leray.E₂ (D.projectionHom ℓ) (D.Coefficients ℓ) a b) :=
  baseSheafCohomology_subsingleton _ a ha

/-- The page-two groups of the Leray spectral sequence of `projection ℓ` vanish in columns
`a ≥ 3`. -/
theorem pageTwo_subsingleton_of_three_le (a b : ℕ) (ha : 3 ≤ a) :
    Subsingleton ((((D.spectralSequence ℓ).page 2).X (a, b) : AddCommGrpCat) : Type 1) :=
  (resolutionPostnikovE₂AddEquiv (D.projectionHom ℓ) (D.Resolution ℓ) a b).toEquiv
    |>.subsingleton_congr.mpr (D.e₂_subsingleton_of_three_le ℓ a b ha)

theorem pageTwo_isZero_of_three_le (a b : ℕ) (ha : 3 ≤ a) :
    IsZero (((D.spectralSequence ℓ).page 2).X (a, b)) := by
  let _ := D.pageTwo_subsingleton_of_three_le ℓ a b ha
  exact AddCommGrpCat.isZero_of_subsingleton _

end CuspCapData

/-! ## `H²(ℍ/Γ ∪ {cusp}; ℤ) ≅ ℤ` and `H¹ = 0` -/

/-- Second integral singular homology of the compactified base is `ℤ`. -/
def baseHomologyTwoEquivInt : (chains CompactBase).homology 2 ≃ₗ[ℤ] ℤ :=
  (SingularHomology.homeomorphHomologyEquiv compactBaseHomeomorphSphere 2).trans
    (SphereHomology.unitSphereHomologyTopEquiv 1)

/-- First integral singular homology of the compactified base vanishes. -/
theorem baseHomologyOne_subsingleton : Subsingleton ((chains CompactBase).homology 1) := by
  let _ := SphereHomology.unitSphere_homology_one_subsingleton 0
  exact (SingularHomology.homeomorphHomologyEquiv compactBaseHomeomorphSphere 1).injective
    |>.subsingleton

/-- Integral singular cohomology of the compactified base in degree two is `ℤ`. -/
def baseSingularH2EquivInt :
    (complex CompactBase IntegralCoefficients).homology 2 ≃ₗ[ℤ] ℤ := by
  letI : Subsingleton ((chains CompactBase).homology 1) := baseHomologyOne_subsingleton
  letI : Module.Free ℤ ((chains CompactBase).homology 1) := Module.Free.of_subsingleton ℤ _
  letI : Module.Projective ℤ ((chains CompactBase).homology 1) := Module.Projective.of_free
  let f := uliftIntCohomologyEvaluation (chains CompactBase) 1
  letI : IsIso f := singularUliftIntCohomologyEvaluation_isIso_of_projective CompactBase 1
  exact ((asIso f).addCommGroupIsoToAddEquiv.toIntLinearEquiv).trans
    (baseHomologyTwoEquivInt.dualMap.symm.trans (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- The compactified base is metrizable. -/
instance : MetrizableSpace CompactBase :=
  compactBaseHomeomorphSphere.isEmbedding.metrizableSpace

/-- The compactified base is locally contractible. -/
theorem compactBase_locallyContractibleSpace : LocallyContractibleSpace CompactBase := by
  let _ : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    normedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2))
  let _ : StronglyLocallyContractibleSpace SphereTwo :=
    chartedSpaceStronglyLocallyContractible (EuclideanSpace ℝ (Fin 2)) _
  let _ : StronglyLocallyContractibleSpace CompactBase :=
    compactBaseHomeomorphSphere.isOpenEmbedding.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- `H²(ℍ/Γ ∪ {cusp}; ℤ) ≅ ℤ` for the constant integral sheaf. -/
def baseConstantH2EquivInt :
    CategoryTheory.Sheaf.H.{0} (TopCat.ConstantSheaf.sheaf CompactBaseCat IntegralCoefficients) 2
      ≃ₗ[ℤ] ℤ :=
  (TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular CompactBaseCat
    IntegralCoefficients compactBase_locallyContractibleSpace 1).addCommGroupIsoToAddEquiv
      |>.toIntLinearEquiv |>.trans baseSingularH2EquivInt

end Center.Native
