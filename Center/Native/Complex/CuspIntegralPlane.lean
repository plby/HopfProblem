/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.CuspGauge

/-!
# Integral, real and complex nilpotent subspaces

For the native monodromy `M₀ = I + N`, the integral endomorphism `N` has kernel and image the
primitive plane `L = ℤe₂ ⊕ ℤe₃`, with `ℤ⁴/L ≅ ℤ²`; over `ℝ` and `ℂ` its kernel and image are the
spans of `e₂, e₃` (`nilpotent_integral_and_scalar_kernels`).
-/

noncomputable section
open scoped Matrix
namespace Center.Native.Complex.CuspFilling

/-- The native nilpotent part over a field. -/
private theorem nilpotent_mulVec_field (𝕜 : Type) [Field 𝕜] (x : Fin 4 → 𝕜) :
    (nativeNilpotent.map (Int.cast : ℤ → 𝕜)).mulVec x = ![0, 0, x 1, -x 0] := by
  funext i
  fin_cases i <;>
    simp [nativeNilpotent, Center.Native.M₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.one_apply]

private theorem span_last_mem (𝕜 : Type) [Field 𝕜] (x : Fin 4 → 𝕜) :
    x ∈ Submodule.span 𝕜 {Pi.single 2 1, Pi.single 3 1} ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
  · rintro ⟨h0, h1⟩
    refine ⟨x 2, x 3, ?_⟩
    funext i
    fin_cases i <;> simp [h0, h1]

private theorem scalar_kernels (𝕜 : Type) [Field 𝕜] :
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → 𝕜))).ker =
      Submodule.span 𝕜 {Pi.single 2 1, Pi.single 3 1} ∧
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → 𝕜))).range =
      Submodule.span 𝕜 {Pi.single 2 1, Pi.single 3 1} := by
  constructor
  · ext x
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, nilpotent_mulVec_field, span_last_mem]
    simp [funext_iff, Fin.forall_fin_succ, and_comm]
  · ext x
    rw [LinearMap.mem_range, span_last_mem]
    constructor
    · rintro ⟨y, rfl⟩
      rw [Matrix.toLin'_apply, nilpotent_mulVec_field]
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨![-x 3, x 2, 0, 0], ?_⟩
      rw [Matrix.toLin'_apply, nilpotent_mulVec_field]
      funext i
      fin_cases i <;> simp [h0, h1]

/-- The projection to the first two integral coordinates. -/
private def firstTwo : (Fin 4 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x 0, x 1]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

private theorem firstTwo_ker : LinearMap.ker firstTwo = nativeLastPlane := by
  ext x
  rw [LinearMap.mem_ker, nativeLastPlane_mem]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i <;> simp [firstTwo, h0, h1]

private theorem firstTwo_surjective : Function.Surjective firstTwo := by
  intro y
  refine ⟨![y 0, y 1, 0, 0], ?_⟩
  funext i
  fin_cases i <;> rfl

/-- The integral nilpotent part has kernel and image the primitive last plane, and its real and
complex extensions have kernel and image the spans of `e₂, e₃`. -/
theorem nilpotent_integral_and_scalar_kernels :
    (Matrix.toLin' nativeNilpotent).ker=nativeLastPlane ∧
    (Matrix.toLin' nativeNilpotent).range=nativeLastPlane ∧
    Nonempty (((Fin 4 → ℤ) ⧸ nativeLastPlane) ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → ℝ))).ker=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} ∧
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → ℝ))).range=
      Submodule.span ℝ {Pi.single 2 1,Pi.single 3 1} ∧
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → ℂ))).ker=
      Submodule.span ℂ {Pi.single 2 1,Pi.single 3 1} ∧
    (Matrix.toLin' (nativeNilpotent.map (Int.cast : ℤ → ℂ))).range=
      Submodule.span ℂ {Pi.single 2 1,Pi.single 3 1} := by
  obtain ⟨hrange, hker, -, -⟩ := nativeNilpotent_exact
  refine ⟨hker, hrange, ⟨?_⟩, (scalar_kernels ℝ).1, (scalar_kernels ℝ).2,
    (scalar_kernels ℂ).1, (scalar_kernels ℂ).2⟩
  exact (Submodule.quotEquivOfEq _ _ firstTwo_ker.symm).trans
    (firstTwo.quotKerEquivOfSurjective firstTwo_surjective)

end Center.Native.Complex.CuspFilling
end
