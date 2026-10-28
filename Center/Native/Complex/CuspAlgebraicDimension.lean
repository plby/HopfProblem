/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspCompactness
import Lib.Geometry.Complex.Meromorphic.AlgebraicDimension

/-!
# The algebraic dimension of the native completion

The projection of the completion followed by the sphere coordinate of the compact base is a
holomorphic nonconstant map of the compact connected completion to the Riemann sphere, hence a
transcendental meromorphic function: the algebraic dimension is at least one.
-/

noncomputable section
open Manifold
open scoped ContDiff
namespace Center.Native.Complex.CuspFilling
open ComplexGeometry ComplexGeometry.Meromorphic
/-- The completion's map to the Riemann sphere: the projection followed by the sphere coordinate
of the compact base. -/
def nativeSphereMap {c : ℂ} {hc : AdmissibleConstant c} (D : NativeFilledComparison c hc) :
    NativeCompletion D.attachment → RiemannSphere :=
  compactBaseSphere ∘ completionProjection D.attachment
/-- The completion's map to the Riemann sphere is holomorphic and not constant. -/
theorem nativeSphereMap_holomorphic_nonconstant {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    Hol (completionAtlas D.attachment).charts (inferInstance : ChartedSpace ℂ RiemannSphere)
      (nativeSphereMap D) ∧ ∃ x y, nativeSphereMap D x ≠ nativeSphereMap D y := by
  refine ⟨?_, ?_⟩
  · have h1 := (completionAtlas_spec D.attachment).2.2.2.2
    have h2 := compactBase_compatibility.1.1
    unfold Hol at *
    let _ := (completionAtlas D.attachment).charts
    let _ := compactBaseAtlas.charts
    exact h2.comp h1
  · obtain ⟨x, y, hxy⟩ := (native_completion_compact_connected D).2.2
    exact ⟨x, y, fun h => hxy (compactBaseSphere.injective h)⟩
/-- The completion has a transcendental meromorphic function: its algebraic dimension is at least
one. -/
theorem native_meromorphic_algebraic_dimension {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    letI : ConnectedSpace (NativeCompletion D.attachment) := (native_completion_compact_connected D).2.1
    let A := completionAtlas D.attachment
    let f := nativeSphereMap D
    let hf := (nativeSphereMap_holomorphic_nonconstant D).1
    let hn := (nativeSphereMap_holomorphic_nonconstant D).2
    (∀ z : ℂ, sphereMeromorphicCoordinate A f hf hn ≠ algebraMap ℂ (FunctionField A) z) ∧
    Transcendental ℂ (sphereMeromorphicCoordinate A f hf hn) ∧
    Function.Injective (rationalPullback A f hf hn) ∧ 1 ≤ algebraicDimension A := by
  let _ : ConnectedSpace (NativeCompletion D.attachment) := (native_completion_compact_connected D).2.1
  have := (completionAtlas_spec D.attachment).1
  have := (completionAtlas_spec D.attachment).2.1
  have := (native_completion_compact_connected D).1
  exact sphere_map_meromorphic_consequence (completionAtlas D.attachment) (nativeSphereMap D)
    (nativeSphereMap_holomorphic_nonconstant D).1 (nativeSphereMap_holomorphic_nonconstant D).2
end Center.Native.Complex.CuspFilling
end

