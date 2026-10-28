/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Gluing.DiagramComparison
import Center.Native.ToricCap.CuspData
import Center.Native.Complex.AnnularComparison

/-!
# Native supported regluing and the exact common height

The native closed center at framing zero is the gluing along the collar reparametrised by any
homeomorphism of the collar radius which is the identity beyond `1/2`, through the extension of
the inverse reparametrisation by the identity on the open center. At the reparametrised radius
`exp (-2π/r)` the logarithmic and horocyclic parameters agree, so the reparametrised collar has
exactly the analytic cusp height `exp (2πi (s + i/r))`.
-/

noncomputable section
open Set Function Topology
namespace Center.Native.Complex.CuspFilling
/-- The native gluing admits the same collar reparametrisation. -/
theorem native_regluing (F : Center.Native.Collar ≃ₜ Center.Native.Collar)
    (hF : ∀ r, (1 / 2 : ℝ) < r.val → F r = r) :
    let D := Center.Native.toricCuspCap
    let ψ := (Homeomorph.refl Center.Native.MappingTorus).prodCongr F
    ∃ K : Center.Native.OpenCenter ≃ₜ Center.Native.OpenCenter,
    ∃ H : D.Glued 0 ≃ₜ Glue D.cuspEnd (D.shearedCollar 0 ∘ ψ),
      (∀ p, K (D.cuspEnd p) = D.cuspEnd (p.1, F.symm p.2)) ∧
      (∀ x, x ∉ D.cuspEnd '' {p | (p.2 : ℝ) ≤ 1 / 2} → K x = x) ∧
      (∀ x, H (D.inclusion 0 x) = Glue.inl _ _ (K x)) ∧
      (∀ y, H (D.capInclusion 0 y) = Glue.inr _ _ y) := by
  dsimp only
  apply Collar.supported_regluing _ _ Center.Native.toricCuspCap.cuspEnd_isOpenEmbedding _
    Center.Native.toricCuspCap.isClosed_inner
  intro p hp
  have h := hF p.2 (lt_of_not_ge hp)
  exact Prod.ext rfl h

/-- At the reparametrised radius the logarithmic and horocyclic parameters agree. -/
theorem parameter_identity (s r : ℝ) (hr : 0 < r) :
    Center.Native.Complex.nativeSigma s (Real.exp (-2 * Real.pi / r)) =
      Center.Native.Complex.nativeS (1 / 2) s r := by
  simp only [Center.Native.Complex.nativeSigma, Center.Native.Complex.nativeS, Real.log_exp]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

/-- The reparametrised native collar has exactly the analytic cusp height. -/
theorem collar_common_height (F : Center.Native.Collar ≃ₜ Center.Native.Collar)
    (r : Center.Native.Collar)
    (hF : (F r).val = Real.exp (-2 * Real.pi / r.val))
    (s : ℝ) (x : Center.Native.E 4) :
    Center.Native.ToricCap.capHeight
        (Center.Native.ToricCap.collar (Center.Native.Complex.nativeBoundaryMk s x, F r)) =
      Center.Native.Complex.nativeQ (1 / 2) s r.val := by
  rw [Center.Native.Complex.nativeBoundaryMk, Center.Native.ToricCap.capHeight_collar_mk]
  unfold Center.Native.ToricCap.logHeight Center.Native.Complex.nativeQ
    Center.Native.Complex.nativeS
  rw [hF, Real.log_exp]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : (r.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.property.1.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

end Center.Native.Complex.CuspFilling
end
