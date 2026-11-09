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

/-- Every fibre of the projection of the zero member is connected: over a regular point it is
the torus `T⁴`, over a translate of the cone point `pᵢ` the quotient `T⁴/Cᵢ`, and over the cusp
the central fibre `W` of the cap. -/
theorem isConnected_fibre_zero (y : CompactBase) :
    IsConnected ((toricProjection 0) ⁻¹' {y}) := by
  rw [isConnected_iff_connectedSpace]
  induction y using OnePoint.rec with
  | infty =>
    have := CuspFibre.nativeModelHypotheses
    have e := (CuspFibre.nativeFibreEquiv.trans (CuspFibre.projectionFibreHomeo 0))
    exact e.surjective.connectedSpace e.continuous
  | coe b =>
    induction b using Quotient.inductionOn with
    | h z =>
      by_cases hz : z ∈ regularLocus
      · obtain ⟨U, hU, hzU⟩ := exists_isFreeOpen_mem hz
        have e := regularFibreHomeo 0 hU ⟨z, hzU⟩
        exact e.surjective.connectedSpace e.continuous
      · obtain ⟨i, g, rfl⟩ := CharacterSection.exists_eq_smul_point_of_notMem_regularLocus hz
        have hb : ((Quotient.mk _ (g • FinitePoint.Charts.point i) : BaseOrbifold) :
            CompactBase) = FinitePoint.Charts.basePoint i := by
          show ((baseMk (g • FinitePoint.Charts.point i) : BaseOrbifold) : CompactBase) =
            (baseMk (FinitePoint.Charts.point i) : CompactBase)
          congr 1
          exact Quotient.sound ⟨g, rfl⟩
        rw [hb]
        have e := FinitePoint.Charts.fibreHomeo 0 i
        exact e.surjective.connectedSpace e.continuous

/-- The topological input C1 at framing zero: the projection of the zero member is continuous,
proper and surjective with connected fibres, and the zero member is locally contractible and
Hausdorff with every open subspace paracompact. -/
theorem projectionTopology_zero : ForwardPage.ProjectionTopology 0 := by
  have hT2 : T2Space (ToricClosed 0) := closedCenter.t2Space 0
  have hcpt : CompactSpace (ToricClosed 0) := closedCenter.compactSpace 0
  have hmet : MetrizableSpace (ToricClosed 0) := native_metrizableSpace_zero
  refine ⟨continuous_toricProjection 0, (continuous_toricProjection 0).isProperMap,
    fun y => ?_, isConnected_fibre_zero, native_locallyContractibleSpace_zero, fun U => ?_, hT2⟩
  · obtain ⟨x, hx⟩ := (isConnected_fibre_zero y).nonempty
    exact ⟨x, hx⟩
  · let _ := metrizableSpaceMetric U
    infer_instance

end Center.Native.Homology
