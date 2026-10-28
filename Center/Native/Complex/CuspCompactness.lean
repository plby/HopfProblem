/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspAnalyticRealization

/-!
# Compactness, connectedness and nonconstant projection of the completion

The completion is homeomorphic to the compact simply connected native closed center, and its
projection to the compact base takes the cusp on the central divisor and a base point on the open
center.
-/

namespace Center.Native.Complex.CuspFilling
/-- The completion is compact and connected, and its projection to the compact base is not
constant. -/
theorem native_completion_compact_connected {c : ℂ} {hc : AdmissibleConstant c}
    (D : NativeFilledComparison c hc) :
    CompactSpace (NativeCompletion D.attachment) ∧ ConnectedSpace (NativeCompletion D.attachment) ∧
    ∃ x y : NativeCompletion D.attachment,
      completionProjection D.attachment x ≠ completionProjection D.attachment y := by
  obtain ⟨H, -⟩ := native_completed_comparison D
  have : SimplyConnectedSpace (Center.Native.closedCenter.Space 0) :=
    Center.Native.toric_simplyConnectedSpace_zero
  refine ⟨H.compactSpace, H.surjective.connectedSpace H.continuous, ?_⟩
  obtain ⟨y, hy⟩ := D.attachment.nonempty_divisor
  refine ⟨Glue.inl _ _ (Center.Native.openCenterMk (UpperHalfPlane.I, 0)), Glue.inr _ _ y, ?_⟩
  change (Center.Native.baseProjection (Center.Native.openCenterMk (UpperHalfPlane.I, 0)) :
    Center.Native.CompactBase) ≠ D.attachment.projection y
  rw [D.attachment.projection_zero y hy]
  exact OnePoint.coe_ne_infty _
end Center.Native.Complex.CuspFilling

