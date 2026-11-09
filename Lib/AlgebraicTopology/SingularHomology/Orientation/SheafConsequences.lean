/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Orientation.SixManifold
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison

/-!
# Singular cohomology from sheaf cohomology

On a metrizable, locally contractible space `M`, the positive-degree sheaf cohomology of the
integral constant sheaf vanishes exactly when the singular cohomology with coefficients in the
small copy `ULift ℤ` of the integers does; normalising the coefficients to `ℤ` gives vanishing of
`H^q(M; ℤ)` (part of the accepted textbook P49).

## Main results

* `PoincareDuality.singularCohomology_subsingleton_of_integralSheaf`

## Tags

sheaf cohomology, singular cohomology, constant sheaf
-/

noncomputable section

open CategoryTheory

namespace PoincareDuality

open RelativeSingularCohomology

/-- Vanishing of `H^q(M; ℤ_M)` for the integral constant sheaf gives vanishing of the singular
cohomology `H^q(M; ℤ)`, `q > 0`, on a metrizable, locally contractible space. -/
theorem singularCohomology_subsingleton_of_integralSheaf (M : Type) [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] (hLC : LocallyContractibleSpace M) (q : ℕ) (hq : 0 < q)
    (h : Subsingleton (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.integralSheaf (TopCat.of M)) q)) :
    Subsingleton (SingularCohomology M q) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have : TopologicalSpace.MetrizableSpace (TopCat.of M) := inferInstanceAs
    (TopologicalSpace.MetrizableSpace M)
  have hL : Subsingleton (SingularIntegralCohomology.LiftedCoh (TopCat.of M) (r + 1)) :=
    (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular (TopCat.of M)
      (AddCommGrpCat.of (ULift.{0} ℤ)) hLC r).mp h
  exact (SingularIntegralCohomology.coefficientNormalization (TopCat.of M) (r + 1)).symm.injective
    |>.subsingleton

end PoincareDuality
