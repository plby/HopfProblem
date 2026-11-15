/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

/-!
# Unused declarations of `Lib.Analysis.Complex.RiemannMapping.TriangleQuotient`

Moved here verbatim from `Lib/Analysis/Complex/RiemannMapping/TriangleQuotient.lean`: continuity
of the finite-boundary extension of the chamber Riemann map, the closed-disc homeomorphism of the
compactified chamber and its computation rule, and the norm of the principal root of a power.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uG
section
variable {G : Type uG} [Group G] [MulAction G UpperHalfPlane]
variable {m n : ℕ} (T : ReflectedTriangle G m n)

/-- The finite-boundary extension is continuous. -/
theorem triangleFiniteRiemannMap_continuous : Continuous (triangleFiniteRiemannMap T) :=
  (triangleChamber_denseInducing T).continuous_extend (triangleRiemannMap_dense_limit T)

/-- The conformal disc map extends to a homeomorphism of the compactified closed chamber with the closed unit disc. -/
def triangleClosedDiscHomeomorph : triangleClosedChamber T ≃ₜ Metric.closedBall (0 : ℂ) 1 := by
  letI : CompactSpace (triangleClosedChamber T) := T.compactTriangle.symm.compactSpace
  let F : triangleClosedChamber T → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨triangleClosedRiemannMap T x,by
      simpa only [Metric.mem_closedBall,dist_zero_right] using triangleClosedRiemannMap_norm_le T x⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      exact triangleClosedRiemannMap_injective T (congrArg Subtype.val hxy)
    · intro z
      have hz : z.val ∈ Set.range (triangleClosedRiemannMap T) := by
        rw [triangleClosedRiemannMap_range T]
        exact z.property
      obtain ⟨x,hx⟩ := hz
      exact ⟨x,Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    ((triangleClosedRiemannMap_continuous T).subtype_mk _)

/-- The closed-disc homeomorphism computes the continuous extension of the chamber Riemann map. -/
theorem triangleClosedDiscHomeomorph_apply (x : triangleClosedChamber T) :
    (triangleClosedDiscHomeomorph T x).val = triangleClosedRiemannMap T x := rfl

/-- Taking the principal root of a kth power preserves its norm. -/
theorem triangleCornerRoot_norm_power (k : ℕ) (hk : 0 < k) (w : ℂ) :
    ‖triangleCornerRoot k (w^k)‖ = ‖w‖ := by
  have h := congrArg norm (triangleCornerRoot_pow k hk.ne' (w^k))
  rw [norm_pow,norm_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hk.ne').mp h

end
end ComplexGeometry
end
