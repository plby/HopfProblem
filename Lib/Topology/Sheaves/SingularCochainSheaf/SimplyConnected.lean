/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.CoefficientNormalization
import Lib.AlgebraicTopology.SingularHomology.SimplyConnectedFirstHomology
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences

/-!
# Low-degree constant-sheaf cohomology of a simply connected space

For a simply connected, locally contractible, metrizable space `Y`, the cohomology of the
constant sheaf `ℤ_Y` agrees with singular cohomology with coefficients in the small integral
group `ULift ℤ` in positive degrees (`constantSheafCohomologyIsoSingular`). Since
`H₀(Y; ℤ) ≅ ℤ` is free and `H₁(Y; ℤ) = 0`, the universal coefficient theorem gives
`H¹(Y; ℤ_Y) = 0` and an injection `H²(Y; ℤ_Y) → Hom(H₂(Y), ℤ)`, so `H²(Y; ℤ_Y)` is torsion-free.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], Theorem 3.2
* [Glen E. Bredon, *Sheaf Theory*][bredon97], III §1
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard

namespace TopCat.SingularCochainSheaf

open AlgebraicTopology.SingularCochains AlgebraicTopology.SingularCochains.DualEvaluation
open AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT
open SingularChains

/-- A simply connected, locally contractible, metrizable space has `H¹(Y; ℤ_Y) = 0` and
torsion-free `H²(Y; ℤ_Y)`. -/
theorem constantSheaf_lowCohomology
    (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y]
    [MetrizableSpace Y] (hLC : LocallyContractibleSpace Y) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (TopCat.ConstantSheaf.integralSheaf (TopCat.of Y)) 1) ∧
      Module.IsTorsionFree ℤ (CategoryTheory.Sheaf.H.{0} (TopCat.ConstantSheaf.integralSheaf (TopCat.of Y)) 2) := by
  have h1 := SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected Y
  have : Module.Free ℤ ((chains Y).homology 0) :=
    Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv Y).symm
  have : Module.Projective ℤ ((chains Y).homology 0) := Module.Projective.of_free
  have : Subsingleton ((chains Y).homology 1) := h1
  have : Module.Free ℤ ((chains Y).homology 1) := Module.Free.of_subsingleton ℤ _
  have : Module.Projective ℤ ((chains Y).homology 1) := Module.Projective.of_free
  refine ⟨(constantSheafCohomology_subsingleton_iff_singular (TopCat.of Y) _ hLC 0).mpr
    (uliftIntCohomology_subsingleton_of_projective_of_homology Y 0 h1), ?_⟩
  -- degree two: the sheaf cohomology injects into `Hom(H₂(Y), ℤ)`
  let E := constantSheafCohomologyIsoSingular (TopCat.of Y)
    (AddCommGrpCat.of (ULift.{0} ℤ)) hLC 1
  let f := uliftIntCohomologyEvaluation (chains Y) 1
  have : IsIso f := singularUliftIntCohomologyEvaluation_isIso_of_projective Y 1
  have hf : Function.Injective f := ((ConcreteCategory.isIso_iff_bijective f).mp inferInstance).1
  have hE : Function.Injective E.hom :=
    ((ConcreteCategory.isIso_iff_bijective E.hom).mp inferInstance).1
  let g : CategoryTheory.Sheaf.H.{0} (TopCat.ConstantSheaf.integralSheaf (TopCat.of Y)) 2 →+
      ((chains Y).homology 2 →+ ℤ) :=
    LinearMap.toAddMonoidHom' |>.comp (f.hom.comp E.hom.hom)
  exact PoincareDuality.isTorsionFree_of_injective g
    (LinearMap.toAddMonoidHom_injective.comp (hf.comp hE))
    (PoincareDuality.isTorsionFree_addMonoidHom_int _)

end TopCat.SingularCochainSheaf
