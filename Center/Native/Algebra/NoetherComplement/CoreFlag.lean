/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.ProjectorExchangeCore
import Center.Native.Algebra.NoetherComplement.Nonsplitting

/-!
# The primitive flags of the core

The flags `ℤ δ̃ ⊂ K ⊂ Λ` and `ℤ γ ⊂ V₀ ⊂ V` consist of primitive sublattices
(`primitive_flag`), and under the dot product each member of one flag is the annihilator of the
corresponding member of the other (`annihilator_flag`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.ProjectorExchangeCore

/-- A sublattice is primitive when it is the kernel of a map to a torsion-free lattice. -/
private theorem primitive_of_ker {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [NoZeroSMulDivisors ℤ N] (f : M →ₗ[ℤ] N) (L : Submodule ℤ M) (hL : LinearMap.ker f = L) :
    NoZeroSMulDivisors ℤ (M ⧸ L) := by
  subst hL
  let g := (LinearMap.ker f).liftQ f le_rfl
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  exact Function.Injective.noZeroSMulDivisors g hg (map_zero g) (map_smul g)

/-- The coordinates `(x₀, x₁, x₂)` of a vector of `ℤ⁴`. -/
private def firstThree : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x 0, x 1, x 2]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

/-- The coordinates `(x₁, x₂, x₃)` of a vector of `ℤ⁴`. -/
private def lastThree : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x 1, x 2, x 3]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

private theorem mem_deltaLine' (x : Λ) : x ∈ deltaLine ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  rw [deltaLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [eδ]
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x 3, ?_⟩
    funext i
    fin_cases i <;> simp [eδ, h0, h1, h2]

private theorem mem_gammaLine' (x : V) : x ∈ gammaLine ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [gammaLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    simp [vγ]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [vγ, h1, h2, h3]

/-- The two flags are primitive. -/
theorem primitive_flag : deltaLine ≤ K ∧ gammaLine ≤ V0 ∧
    NoZeroSMulDivisors ℤ (Λ ⧸ deltaLine) ∧ NoZeroSMulDivisors ℤ (Λ ⧸ K) ∧
    NoZeroSMulDivisors ℤ (V ⧸ gammaLine) ∧ NoZeroSMulDivisors ℤ (V ⧸ V0) := by
  refine ⟨deltaLine_le_K, gammaLine_le_V0, ?_, kernel_primitive, ?_, ?_⟩
  · refine primitive_of_ker firstThree deltaLine ?_
    ext x
    rw [LinearMap.mem_ker, mem_deltaLine']
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h0, h1, h2⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  · refine primitive_of_ker lastThree gammaLine ?_
    ext x
    rw [LinearMap.mem_ker, mem_gammaLine']
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨h1, h2, h3⟩
      funext i
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
  · exact primitive_of_ker (LinearMap.proj (R := ℤ) (i := 3)) V0 rfl

/-- The annihilators of the two flags under the dot product. -/
theorem annihilator_flag (x : V) :
    ((∀ y ∈ deltaLine, dotProduct x y = 0) ↔ x ∈ V0) ∧
    ((∀ y ∈ K, dotProduct x y = 0) ↔ x ∈ gammaLine) := by
  constructor
  · constructor
    · intro h
      have := h eδ (Submodule.mem_span_singleton_self _)
      change x 3 = 0
      simpa [dotProduct, Fin.sum_univ_four, eδ] using this
    · intro hx y hy
      have hx3 : x 3 = 0 := hx
      obtain ⟨h0, h1, h2⟩ := (mem_deltaLine' y).mp hy
      simp [dotProduct, Fin.sum_univ_four, h0, h1, h2, hx3]
  · constructor
    · intro h
      have hu := h eu (by change γ eu = 0; decide)
      have hw := h ew (by change γ ew = 0; decide)
      have hd := h eδ (by change γ eδ = 0; decide)
      simp [dotProduct, Fin.sum_univ_four, eu, ew, eδ] at hu hw hd
      exact (mem_gammaLine' x).mpr ⟨hu, hw, hd⟩
    · intro hx y hy
      obtain ⟨h1, h2, h3⟩ := (mem_gammaLine' x).mp hx
      have hy0 : y 0 = 0 := hy
      simp [dotProduct, Fin.sum_univ_four, h1, h2, h3, hy0]

end
end Center.Native.Algebra.NoetherComplement
