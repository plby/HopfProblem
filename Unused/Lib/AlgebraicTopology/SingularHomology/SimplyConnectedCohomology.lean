/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.SimplyConnectedFirstHomology
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityConsequences

/-!
# Low-degree integral cohomology of a simply connected space

For a simply connected space `Y`, `H₀(Y; ℤ) ≅ ℤ` is free and `H₁(Y; ℤ) = 0` (first Hurewicz
theorem), so the universal coefficient theorem gives `H¹(Y; ℤ) ≅ Hom(H₁(Y), ℤ) = 0` and
`H²(Y; ℤ) ≅ Hom(H₂(Y), ℤ)`, which is torsion-free (Hatcher, Theorem 3.2).

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], Theorem 2A.1 and Theorem 3.2
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap

namespace PoincareDuality

/-- A simply connected space has `H¹(Y; ℤ) = 0` and torsion-free `H²(Y; ℤ)`. -/
theorem simplyConnected_lowCohomology
    (Y : Type) [TopologicalSpace Y] [SimplyConnectedSpace Y] :
    Subsingleton (RelativeSingularCohomology.SingularCohomology Y 1) ∧
      Module.IsTorsionFree ℤ (RelativeSingularCohomology.SingularCohomology Y 2) := by
  have h1 := SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected Y
  have : Module.Free ℤ (SingularMayerVietoris.SingularHomology Y 0) :=
    Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv Y).symm
  have : Module.Projective ℤ (SingularMayerVietoris.SingularHomology Y 0) :=
    Module.Projective.of_free
  have : Module.Free ℤ (SingularMayerVietoris.SingularHomology Y 1) :=
    Module.Free.of_subsingleton ℤ _
  have : Module.Projective ℤ (SingularMayerVietoris.SingularHomology Y 1) :=
    Module.Projective.of_free
  exact ⟨cohomology_succ_subsingleton Y 0 h1, cohomology_succ_isTorsionFree Y 1⟩

end PoincareDuality

/-! ## `Lib.AlgebraicTopology.SingularHomology.SimplyConnectedCohomology` -/
#check @PoincareDuality.simplyConnected_lowCohomology
#print axioms PoincareDuality.simplyConnected_lowCohomology
