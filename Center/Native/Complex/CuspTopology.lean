/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData

/-!
# Topology of the native toric cap

The native toric threefold is Hausdorff and second countable with open-embedding charts, and the
deck group acts freely and properly discontinuously on the tube with quotient covering map onto
the cap (`native_topological_inputs`).
-/

open Topology
namespace Center.Native.Complex.CuspFilling

/-- The topological hypotheses of the holomorphic quotient theorem hold for the native toric cap. -/
theorem native_topological_inputs :
    T2Space Center.Native.ToricCap.Threefold ∧
    SecondCountableTopology Center.Native.ToricCap.Threefold ∧
    (∀ σ : Center.Native.ToricCap.Tri,
      IsOpenEmbedding (Center.Native.ToricCap.chart σ)) ∧
    ProperlyDiscontinuousSMul Center.Native.ToricCap.Deck Center.Native.ToricCap.Tube ∧
    IsCancelSMul Center.Native.ToricCap.Deck Center.Native.ToricCap.Tube ∧
    IsQuotientCoveringMap Center.Native.ToricCap.capMk Center.Native.ToricCap.Deck :=
  ⟨inferInstance, inferInstance, Center.Native.ToricCap.chart_isOpenEmbedding, inferInstance,
    inferInstance, Center.Native.ToricCap.isQuotientCoveringMap_capMk⟩

end Center.Native.Complex.CuspFilling
