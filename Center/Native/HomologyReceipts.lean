/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData
import Center.Native.LowerPage
import Center.Native.HomologyTopology
import Lib.CategoryTheory.Sites.Leray.ResolutionAbutment
import Lib.Topology.Sheaves.SingularCochainSheaf.SimplyConnected
import Lib.AlgebraicTopology.SingularHomology.Orientation.DualityUnions

/-!
# The homology receipts of the native zero member

The total groups `Aⁿ = Hⁿ(X₀; ℤ)` of the Leray page of the native projection `f : X₀ → B`, their
low-degree properties `A¹ = 0` and `A²` torsion-free (textbook P030), and the four surjective cap
maps of the closed oriented six-manifold `X₀` that feed the vanishing of `H_k(X₀; ℤ)`,
`2 ≤ k ≤ 5` (textbook P033).
-/

noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite
open TopologicalSpace
open scoped ContinuousMap
attribute [local instance] HasDerivedCategory.standard
open Center.Native

namespace Center.Native.Homology

/-- The total group `Aⁿ` of the Leray page of `f : X₀ → B` is additively `Hⁿ(X₀; ℤ)`. -/
def totalCohomologyAddEquiv_zero (n : ℕ) :
    toricCuspCap.Total 0 n ≃+ CategoryTheory.Sheaf.H.{0} (toricCuspCap.Coefficients 0) n :=
  CategoryTheory.Sheaf.Leray.resolutionPostnikovTotalCohomologyAddEquiv (toricCuspCap.projectionHom 0) (toricCuspCap.Resolution 0) n

/-- The additive equivalence is the landed abutment equivalence. -/
theorem totalCohomologyAddEquiv_zero_toEquiv (n : ℕ) :
    (totalCohomologyAddEquiv_zero n).toEquiv = toricCuspCap.totalCohomologyEquiv 0 n :=
  rfl

/-- `A¹ = 0` and `A²` is torsion-free: `X₀` is simply connected, locally contractible and
metrizable. -/
theorem independentLowTotal_zero :
    Subsingleton (toricCuspCap.Total 0 1) ∧ Module.IsTorsionFree ℤ (toricCuspCap.Total 0 2) := by
  have : SimplyConnectedSpace (toricCuspCap.Glued 0) := toric_simplyConnectedSpace_zero
  have : MetrizableSpace (toricCuspCap.Glued 0) := native_metrizableSpace_zero
  obtain ⟨h1, h2⟩ := TopCat.SingularCochainSheaf.constantSheaf_lowCohomology
    (toricCuspCap.Glued 0) native_locallyContractibleSpace_zero
  refine ⟨(totalCohomologyAddEquiv_zero 1).injective.subsingleton, ?_⟩
  exact (totalCohomologyAddEquiv_zero 2).injective.moduleIsTorsionFree
    (totalCohomologyAddEquiv_zero 2).toAddMonoidHom fun r m => map_zsmul _ r m

end Center.Native.Homology
