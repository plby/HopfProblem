/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Coordinates
import Lib.Algebra.MarkedLatticeExtensions.InvariantLift

/-!
# The native extension does not split

In the splitting along `v₁` the native presentation has `η(a₁) = 0`, `η(a₂) = (0, 2, 0, -1)`,
marks `0` and `(0, -1, -1, 0)` (`canonical_view`). The vectors fixed by `A₁` are `ℤ v₁ ⊕ ℤ δ̃`,
those fixed by `A₂` are `ℤ (-v₂) ⊕ ℤ δ̃`, and the invariant vectors are `ℤ δ̃`
(`fixed_lattices`). As every invariant vector has charge zero, no nonzero multiple of the cocycle
is a coboundary (`cocycle_infinite_order`), although each finite factor separately has an
invariant splitting vector (`finite_factor_splittings`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The native presentation in the splitting along `v₁`. -/
theorem canonical_view :
    let P := nativePresentation v₁ γ_v₁
    P.eta a₁ = 0 ∧ (P.eta a₂ : Λ) = ![0,2,0,-1] ∧
    P.mark 0 = 0 ∧ (P.mark 1 : Λ) = ![0,-1,-1,0] ∧
    (∀ ell : ℤ, (nativeReconstruction v₁ γ_v₁).totalEquiv.symm (ell • eγ) =
      (-ell • (presentation.mark 0),ell)) := by
  intro P
  obtain ⟨-, hm0, he1, -, -⟩ := native_normalized_view
  have eS := extract_equations nativeExtension v₁ γ_v₁
  refine ⟨he1, ?_, hm0, ?_, fun ell => ?_⟩
  · have := eS.1 a₂
    change ((P.eta a₂ : LinearMap.ker γ) : Λ) = nativeAction a₂ v₁ - v₁ at this
    rw [this, nativeAction_apply, homologyRep_a₂, A₂gl_val]
    funext j
    fin_cases j <;> simp [A₂, v₁, ε]
  · have := eS.2.1 1
    change ((P.mark 1 : LinearMap.ker γ) : Λ) = v₂ - γ v₂ • v₁ at this
    rw [this, γ_v₂]
    funext j
    fin_cases j <;> simp [v₁, v₂, ε, ε']
  · rw [AddEquiv.symm_apply_eq, (native_reconstruction_equations v₁ γ_v₁).1]
    have hm := (marked_coordinates).2.2.2.2.1
    rw [Submodule.coe_smul, hm]
    funext j
    fin_cases j <;> simp [v₁, ε, eγ] <;> ring

/-- The lattices of vectors fixed by `A₁`, by `A₂`, and by the whole homology representation. -/
theorem fixed_lattices (x : Λ) :
    (A₁.mulVec x = x ↔ ∃ a d : ℤ, x = a • v₁ + d • eδ) ∧
    (A₂.mulVec x = x ↔ ∃ a d : ℤ, x = a • (-v₂) + d • eδ) ∧
    ((∀ g, (homologyRep g : M4).mulVec x = x) ↔ ∃ d : ℤ, x = d • eδ) := by
  have k1 : A₁.mulVec x = x ↔ x 1 = 2 * x 0 ∧ x 2 = -4 * x 0 := by
    constructor
    · intro h
      have h1 := congrFun h 1
      have h3 := congrFun h 3
      simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 h3
      omega
    · rintro ⟨h1, h2⟩
      funext j
      fin_cases j <;> simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> omega
  have k2 : A₂.mulVec x = x ↔ x 1 = 3 * x 0 ∧ x 2 = -3 * x 0 := by
    constructor
    · intro h
      have h1 := congrFun h 1
      have h3 := congrFun h 3
      simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 h3
      omega
    · rintro ⟨h1, h2⟩
      funext j
      fin_cases j <;> simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> omega
  refine ⟨k1.trans ⟨fun ⟨h1, h2⟩ => ⟨x 0, x 3, ?_⟩, ?_⟩, k2.trans ⟨fun ⟨h1, h2⟩ =>
    ⟨x 0, x 3, ?_⟩, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
  · funext j
    fin_cases j <;> simp [v₁, ε, eδ, h1, h2] <;> ring
  · rintro ⟨a, d, rfl⟩
    simp [v₁, ε, eδ]
    constructor <;> ring
  · funext j
    fin_cases j <;> simp [v₂, ε', eδ, h1, h2] <;> ring
  · rintro ⟨a, d, rfl⟩
    simp [v₂, ε', eδ]
    ring
  · have h1 := h a₁
    have h2 := h a₂
    rw [homologyRep_a₁, A₁gl_val, k1] at h1
    rw [homologyRep_a₂, A₂gl_val, k2] at h2
    refine ⟨x 3, ?_⟩
    funext j
    fin_cases j <;> simp [eδ] <;> omega
  · rintro ⟨d, rfl⟩ g
    induction g using gamma_induction with
    | h1 => simp
    | ha₁ =>
      rw [homologyRep_a₁, A₁gl_val]
      funext j
      fin_cases j <;> simp [A₁, eδ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    | ha₂ =>
      rw [homologyRep_a₂, A₂gl_val]
      funext j
      fin_cases j <;> simp [A₂, eδ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    | hmul x y hx hy =>
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hy, hx]

/-- No nonzero multiple of the native cocycle is a coboundary. -/
theorem cocycle_infinite_order (r : ℤ) (t : LinearMap.ker γ)
    (h : ∀ g, r • presentation.eta g = nativeExtension.R g t - t) : r = 0 := by
  refine infinite_cocycle_order nativeExtension eγ γ_eγ (fun x hx => ?_) r t h
  obtain ⟨d, rfl⟩ := ((fixed_lattices x).2.2).1 fun g => by
    rw [← nativeAction_apply]
    exact hx g
  change γ (d • eδ) = 0
  rw [map_zsmul]
  simp [γ, eδ]

/-- Each finite factor has an invariant vector of charge one. -/
theorem finite_factor_splittings :
    (∃ s : Λ, γ s = 1 ∧ A₁.mulVec s = s) ∧
    (∃ s : Λ, γ s = 1 ∧ A₂.mulVec s = s) :=
  ⟨⟨v₁, γ_v₁, A₁_mulVec_v₁⟩, ⟨-v₂, by rw [map_neg, γ_v₂, neg_neg], by
    rw [Matrix.mulVec_neg, A₂_mulVec_v₂]⟩⟩

end
end Center.Native.Algebra.NoetherComplement
