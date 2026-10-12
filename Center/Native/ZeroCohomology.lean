/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.Vanishing
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
import Lib.Analysis.Normed.LocallyContractible
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Center.Native.ClosedCenter

/-!
# The constant-sheaf cohomology of the zero member from its homology receipts

The abutment argument of `Center/Native/LowerPage.lean` consumes the vanishing of the
constant-sheaf cohomology `Hⁿ(X_0; ℤ)` for `1 ≤ n ≤ 4`.  This follows from the receipts of the
paper's §4 already in the register: the singular homology `H_k(X_0; ℤ) = 0` for `0 < k < 6` (P7)
gives the vanishing of singular cohomology in degrees `1` to `5` by the universal coefficient
theorem (`Lib/AlgebraicTopology/SingularCochains/Vanishing.lean`; in degree one the free
`H_0 = ℤ` of the path-connected — simply connected, P5 — space is used), and the zero member is
a smooth manifold (P4), hence locally contractible, so its constant-sheaf cohomology is its
singular cohomology (`Lib/Topology/Sheaves/SingularCochainSheaf/Vanishing.lean`).

Everything in this module is proved.
-/

noncomputable section

open AlgebraicTopology.SingularCochains

namespace Center.Native

variable (X : ClosedCenter)

/-- The zero member is locally contractible: it is a manifold modelled on a normed space. -/
theorem ClosedCenter.locallyContractibleSpace_zero : LocallyContractibleSpace (X.Space 0) := by
  let _ : StronglyLocallyContractibleSpace X.Model :=
    normedSpaceStronglyLocallyContractible X.Model
  let _ : StronglyLocallyContractibleSpace (X.Space 0) :=
    chartedSpaceStronglyLocallyContractible X.Model (X.Space 0)
  exact StronglyLocallyContractibleSpace.locallyContractible

namespace ClosedCenter.Receipts

variable {X} (R : X.Receipts)
include R

/-- Integral singular cohomology of `X_0` vanishes in degrees `1` to `5`. -/
theorem singularCohomology_subsingleton (n : ℕ) (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Subsingleton ((complex (X.Space 0) (AddCommGrpCat.of (ULift.{0} ℤ))).homology n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- degree one: `H₀ = ℤ` is free since `X_0` is path connected, and `H₁ = 0`
    have : PathConnectedSpace (X.Space 0) := by
      let _ := R.simplyConnected_zero
      infer_instance
    let _ : Module.Free ℤ ((chains (X.Space 0)).homology 0) :=
      Module.Free.of_equiv (SingularHomology.connectedHomologyZeroEquiv (X.Space 0)).symm
    let _ : Module.Projective ℤ ((chains (X.Space 0)).homology 0) := Module.Projective.of_free
    exact uliftIntCohomology_subsingleton_of_projective_of_homology (X.Space 0) 0
      (R.homology_subsingleton 1 (by omega) (by omega))
  · exact uliftIntCohomology_subsingleton_of_adjacent_homology (X.Space 0) m
      (R.homology_subsingleton m hm (by omega))
      (R.homology_subsingleton (m + 1) (by omega) (by omega))

/-- The constant-sheaf cohomology of `X_0` vanishes in degrees `1` to `5`. -/
theorem sheafCohomology_subsingleton (n : ℕ) (h1 : 1 ≤ n) (h5 : n ≤ 5) :
    Subsingleton (CategoryTheory.Sheaf.H.{0}
      (TopCat.ConstantSheaf.integralSheaf (TopCat.of (X.Space 0))) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (TopCat.SingularCochainSheaf.constantSheafCohomology_subsingleton_iff_singular
    (TopCat.of (X.Space 0)) _ X.locallyContractibleSpace_zero m).mpr
    (R.singularCohomology_subsingleton (m + 1) h1 h5)

end ClosedCenter.Receipts

end Center.Native
