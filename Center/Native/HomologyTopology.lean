/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.RawLowerPage
import Center.Native.ForwardPageGeometry
import Center.Native.CharacterSection
import Center.Native.CuspFibre.Geometry
import Lib.Geometry.Toric.A2.HomologySurjectivity

/-!
# The topology of the native zero member and of its projection

The zero member `X₀` of the native closed family is a compact Hausdorff second-countable,
simply connected, locally contractible and metrizable space (`nativeTopology_zero`, textbook
P003–P004). Its projection `f : X₀ → B = ℍ/Γ ∪ {cusp}` satisfies the topological input C1
(`projectionTopology_zero`, textbook P004–P004a): `f` is continuous, proper (a continuous map from
a compact space to a Hausdorff one) and surjective with connected fibres, and `X₀` is locally
contractible and Hausdorff with every open subspace paracompact (open subspaces of a metrizable
space are metrizable). The fibres are the actual local models: over a regular point the torus
`T⁴`, over the cone point `pᵢ` the quotient `T⁴/Cᵢ`, over the cusp the central fibre `W` of the
cap, which is the central fibre of the standard `A₂` model.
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

/-- The zero member of the native closed family is compact, Hausdorff, second countable, simply
connected, locally contractible and metrizable. -/
theorem nativeTopology_zero :
    CompactSpace (closedCenter.Space 0) ∧ T2Space (closedCenter.Space 0) ∧
    SecondCountableTopology (closedCenter.Space 0) ∧ SimplyConnectedSpace (closedCenter.Space 0) ∧
    LocallyContractibleSpace (closedCenter.Space 0) ∧ MetrizableSpace (closedCenter.Space 0) :=
  ⟨inferInstance, inferInstance, inferInstance, toric_simplyConnectedSpace_zero,
    native_locallyContractibleSpace_zero, native_metrizableSpace_zero⟩

end Center.Native.Homology
