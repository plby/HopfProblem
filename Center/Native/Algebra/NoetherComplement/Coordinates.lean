/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Center.Native.EulerClass
import Center.Native.Algebra.NoetherComplement.Character
import Lib.RepresentationTheory.CyclicFreeProductPositive

/-!
# Coordinates of the native marked extension

In the splitting `Λ = ker γ ⊕ ℤ γ̃` the native extension has the cocycle values
`η(a₁) = (0, 6, -6, -2)`, `η(a₂) = (0, 0, -6, 3)`, `η(a₀) = -δ̃`, charges `(1, -1)` and kernel
marks `(0, 2, -4, 0)`, `(0, -3, 3, 0)` (`marked_coordinates`). The cocycle norms over the finite
generators vanish and the marks are fixed (`finite_norms`), and the framing class `ℓ` of the cusp
is `ℓ γ̃` (`cusp_framing_coordinates`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The presentation of the native extension in the splitting along `γ̃`. -/
abbrev presentation := nativePresentation eγ γ_eγ

/-- The cocycle in kernel coordinates: `η(g) = A_g γ̃ - γ̃`. -/
private theorem eta_val (g : Γ) :
    ((presentation.eta g : LinearMap.ker γ) : Λ) = nativeAction g eγ - eγ :=
  (extract_equations nativeExtension eγ γ_eγ).1 g

/-- The kernel marks: `m_i = v_i - γ(v_i) γ̃`. -/
private theorem mark_val (i : Fin 2) :
    ((presentation.mark i : LinearMap.ker γ) : Λ) =
      ![v₁, v₂] i - γ (![v₁, v₂] i) • eγ :=
  (extract_equations nativeExtension eγ γ_eγ).2.1 i

/-- The native presentation in coordinates. -/
theorem marked_coordinates :
    (presentation.eta a₁ : Λ) = ![0,6,-6,-2] ∧
    (presentation.eta a₂ : Λ) = ![0,0,-6,3] ∧
    (presentation.eta a₀ : Λ) = -eδ ∧
    presentation.charge = ![1,-1] ∧
    (presentation.mark 0 : Λ) = ![0,2,-4,0] ∧
    (presentation.mark 1 : Λ) = ![0,-3,3,0] := by
  obtain ⟨-, -, -, h1, h2⟩ := native_normalized_view
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [eta_val, nativeAction_apply, homologyRep_a₀]
    funext j
    fin_cases j <;> simp [M₀, eγ, eδ]
  · funext i
    fin_cases i
    · exact γ_v₁
    · exact γ_v₂
  · rw [mark_val]
    funext j
    fin_cases j <;> simp [v₁, ε, eγ, γ]
  · rw [mark_val]
    funext j
    fin_cases j <;> simp [v₂, ε', eγ, γ]

/-- The cocycle norms over the finite generators vanish and the marks are fixed. -/
theorem finite_norms :
    (∑ j ∈ Finset.range 3, (nativeExtension.R a₁ ^ j) (presentation.eta a₁)) = 0 ∧
    (∑ j ∈ Finset.range 4, (nativeExtension.R a₂ ^ j) (presentation.eta a₂)) = 0 ∧
    (∀ i : Fin 2, nativeExtension.R (![a₁,a₂] i) (presentation.mark i) - presentation.mark i +
      presentation.charge i • presentation.eta (![a₁,a₂] i) = 0) := by
  refine ⟨cocycle_norm_eq_zero presentation a₁ 3 a₁_pow_three,
    cocycle_norm_eq_zero presentation a₂ 4 a₂_pow_four, fun i => ?_⟩
  have hfix := nativeAffineData.fixed i
  apply Subtype.ext
  have hR : ∀ g (k : LinearMap.ker γ), ((nativeExtension.R g k : LinearMap.ker γ) : Λ) =
      nativeAction g k := fun _ _ => rfl
  have hc : presentation.charge i = γ (![v₁, v₂] i) := rfl
  simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, hR, mark_val, eta_val, hc,
    ZeroMemClass.coe_zero, map_sub, map_zsmul]
  have hfix' : nativeAction (![a₁,a₂] i) (![v₁, v₂] i) = ![v₁, v₂] i := by
    fin_cases i <;> exact hfix
  rw [hfix']
  rw [smul_sub]
  abel

/-- The framing class `ℓ` of the cusp is `ℓ γ̃`. -/
theorem cusp_framing_coordinates (ell : ℤ) :
    (nativeReconstruction eγ γ_eγ).totalEquiv (0,ell) = ell • eγ := by
  rw [(native_reconstruction_equations eγ γ_eγ).1, Submodule.coe_zero, zero_add]

end
end Center.Native.Algebra.NoetherComplement
