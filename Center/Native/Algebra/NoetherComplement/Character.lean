/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Center.Native.FinitePointLattices
import Center.Native.LatticeTable
import Center.Native.Algebra.NoetherComplement.BaseData

/-!
# The primitive character of the homology lattice

An integer character `α` of `Λ = ℤ⁴` invariant under the homology representation is determined by
its value on the invariant vector `v₁`: invariance under `A₁` and `A₂` forces `α(ũ) = α(w̃) =
α(δ̃) = 0`, so `α(v₁) = 1` gives `α = γ` (`signed_character_unique`). The kernel of `γ` has the
basis `(ũ, w̃, δ̃)` (`kernelBasis`), and `Λ / ker γ ≅ ℤ` is torsion-free (`kernel_primitive`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- A character of `Λ` is determined by its values on the standard basis. -/
private theorem character_expand (alpha : Λ →ₗ[ℤ] ℤ) (x : Λ) :
    alpha x = x 0 * alpha eγ + x 1 * alpha eu + x 2 * alpha ew + x 3 * alpha eδ := by
  have hx : x = x 0 • eγ + x 1 • eu + x 2 • ew + x 3 • eδ := by
    ext i
    fin_cases i <;> simp [eγ, eu, ew, eδ]
  conv_lhs => rw [hx]
  simp only [map_add, map_zsmul, smul_eq_mul]

/-- An invariant integer character taking the value `1` on `v₁` is the primitive character
`γ`. -/
theorem signed_character_unique (alpha : Λ →ₗ[ℤ] ℤ)
    (hinv : ∀ g x, alpha ((homologyRep g : M4).mulVec x) = alpha x)
    (hunit : alpha v₁ = 1) : alpha = γ := by
  have e1 : (homologyRep a₁ : M4).mulVec eu = -ew + eδ := by
    rw [homologyRep_a₁, A₁gl_val]; ext i; fin_cases i <;> rfl
  have e2 : (homologyRep a₁ : M4).mulVec ew = eu - ew := by
    rw [homologyRep_a₁, A₁gl_val]; ext i; fin_cases i <;> rfl
  have e3 : (homologyRep a₂ : M4).mulVec eu = ew := by
    rw [homologyRep_a₂, A₂gl_val]; ext i; fin_cases i <;> rfl
  have e4 : (homologyRep a₂ : M4).mulVec ew = -eu + eδ := by
    rw [homologyRep_a₂, A₂gl_val]; ext i; fin_cases i <;> rfl
  have ev : v₁ = eγ + (2 : ℤ) • eu - (4 : ℤ) • ew := by
    ext i; fin_cases i <;> rfl
  have h1 := hinv a₁ eu
  have h2 := hinv a₁ ew
  have h3 := hinv a₂ eu
  have h4 := hinv a₂ ew
  rw [e1, map_add, map_neg] at h1
  rw [e2, map_sub] at h2
  rw [e3] at h3
  rw [e4, map_add, map_neg] at h4
  rw [ev, map_sub, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at hunit
  have hb : alpha eu = 0 := by linarith
  have hc : alpha ew = 0 := by linarith
  have hd : alpha eδ = 0 := by linarith
  have ha : alpha eγ = 1 := by linarith
  refine LinearMap.ext fun x => ?_
  rw [character_expand alpha, ha, hb, hc, hd]
  simp [γ]

/-- The basis `(ũ, w̃, δ̃)` of the kernel of `γ`. -/
def kernelBasis : Basis (Fin 3) ℤ (LinearMap.ker γ) :=
  Basis.ofEquivFun FinitePoint.Lattice.kernelCoordinates

/-- The kernel basis vectors are `ũ`, `w̃`, `δ̃`. -/
theorem kernelBasis_values :
    ((kernelBasis 0 : LinearMap.ker γ) : Λ) = eu ∧
    ((kernelBasis 1 : LinearMap.ker γ) : Λ) = ew ∧
    ((kernelBasis 2 : LinearMap.ker γ) : Λ) = eδ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext j
    fin_cases j <;>
      simp [kernelBasis, Basis.coe_ofEquivFun, FinitePoint.Lattice.kernelCoordinates, eu, ew, eδ]

/-- The quotient of `Λ` by the kernel of `γ` is torsion-free. -/
theorem kernel_primitive : NoZeroSMulDivisors ℤ (Λ ⧸ LinearMap.ker γ) := by
  let f := (LinearMap.ker γ).liftQ γ le_rfl
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  exact Function.Injective.noZeroSMulDivisors f hf (map_zero f) (map_smul f)

end
end Center.Native.Algebra.NoetherComplement
