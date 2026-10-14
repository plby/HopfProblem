/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity

/-!
# First homology of a simply connected space

`SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected`: `H₁(X; ℤ) = 0` for a
simply connected space, from the first Hurewicz theorem `H₁(X) ≅ π₁(X)^{ab}` of
`Lib/AlgebraicTopology/SingularHomology/FirstHurewicz.lean` (Hatcher, Theorem 2A.1).

(Promoted verbatim from `Center/Native/ClosedCenter.lean`, 2026-10-14; the namespace `Center.Native`
was dropped.)
-/

/-- `H₁(X; ℤ) = 0` for a simply connected space: the first Hurewicz theorem
(`Lib/AlgebraicTopology/SingularHomology/FirstHurewicz.lean`, `H₁(X) ≅ π₁(X)^{ab}`). -/
theorem SingularMayerVietoris.singularHomology_one_subsingleton_of_simplyConnected
    (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    Subsingleton (SingularMayerVietoris.SingularHomology X 1) := by
  have hpc : PathConnectedSpace X := inferInstance
  obtain ⟨b⟩ := hpc.nonempty
  have h1 : Subsingleton (FundamentalGroup X b) :=
    ⟨fun a c => ((FundamentalGroup.simplyConnectedSpace_iff_eq_one b).mp ‹_› a).trans
      (((FundamentalGroup.simplyConnectedSpace_iff_eq_one b).mp ‹_› c).symm)⟩
  have h2 : Subsingleton (SingularChains.AbelianPi1 X b) := by
    refine ⟨fun a c => ?_⟩
    apply Additive.toMul.injective
    induction (Additive.toMul a) using QuotientGroup.induction_on with
    | _ a' =>
    induction (Additive.toMul c) using QuotientGroup.induction_on with
    | _ c' =>
    rw [Subsingleton.elim a' c']
  exact (SingularChains.firstHurewiczEquiv b).toEquiv.subsingleton_congr.mp h2
