/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Smooth.ClosedCenter
import Center.Native.ClosedCenterData
import Center.Native.DeckGroupCharacter
import Center.Native.Algebra.MappingTorusTranslations

/-!
# The smooth filling gauge of the native center

Native applications of the smooth filling-gauge library: the cusp nilpotent `N_Λ = M₀ - I` with
`N_Λ(a, b, c, d) = (0, 0, b, -a)`, `N_Λ² = 0` and `ker N_Λ = im N_Λ = ℤ e_w ⊕ ℤ e_δ`, and the full
coinvariants `Λ / (I - M₀) Λ ≅ ℤ²`, `[(a, b, c, d)] ↦ (a, b)`, agreeing with the coordinates of the
mapping-torus translation datum.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace Center.Native.Algebra.SmoothFillingGauge

open _root_.Center.Native

/-! ### The cusp nilpotent and the full coinvariants -/

/-- The cusp nilpotent `N_Λ = M₀ - I` on the lattice. -/
def latticeNilpotent : Λ →ₗ[ℤ] Λ := Matrix.toLin' (M₀ - 1)

private theorem latticeNilpotent_apply (x : Λ) : latticeNilpotent x = ![0, 0, x 1, -x 0] := by
  rw [latticeNilpotent, Matrix.toLin'_apply, M₀_sub_one_mulVec]

/-- `N_Λ² = 0`, and `ker N_Λ = im N_Λ` is the set of vectors with vanishing first two
coordinates. -/
theorem lattice_kernel_image (x : Λ) :
  latticeNilpotent (latticeNilpotent x) = 0 ∧
  (x ∈ LinearMap.ker latticeNilpotent ↔ x 0 = 0 ∧ x 1 = 0) ∧
  (x ∈ LinearMap.range latticeNilpotent ↔ x 0 = 0 ∧ x 1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [latticeNilpotent_apply, latticeNilpotent_apply]
    funext i; fin_cases i <;> simp
  · rw [LinearMap.mem_ker, latticeNilpotent_apply]
    constructor
    · intro h
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp at h2 h3
      exact ⟨h3, h2⟩
    · rintro ⟨h0, h1⟩
      funext i; fin_cases i <;> simp [h0, h1]
  · rw [LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      rw [latticeNilpotent_apply]
      simp
    · rintro ⟨h0, h1⟩
      refine ⟨![-x 3, x 2, 0, 0], ?_⟩
      rw [latticeNilpotent_apply]
      funext i; fin_cases i <;> simp [h0, h1]

/-- The integral coinvariants `Λ / (I - M₀) Λ`. -/
abbrev integralCoinvariants := Λ ⧸ LinearMap.range (LinearMap.id - Matrix.toLin' M₀)

private theorem range_eq_ker :
    LinearMap.range (LinearMap.id - Matrix.toLin' M₀) =
      LinearMap.ker ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 4 => ℤ) 0).prod
        (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 4 => ℤ) 1)) := by
  have hneg : (LinearMap.id - Matrix.toLin' M₀ : Λ →ₗ[ℤ] Λ) = -latticeNilpotent := by
    rw [latticeNilpotent, map_sub, Matrix.toLin'_one, neg_sub]
  ext x
  rw [hneg, LinearMap.range_neg, (lattice_kernel_image x).2.2, LinearMap.mem_ker]
  simp [Prod.ext_iff]

/-- The coordinates `[(a, b, c, d)] ↦ (a, b)` of the integral coinvariants. -/
def integralCoinvariantCoordinates : integralCoinvariants ≃ₗ[ℤ] (ℤ × ℤ) :=
  (Submodule.quotEquivOfEq _ _ range_eq_ker).trans
    (LinearMap.quotKerEquivOfSurjective _ (fun p => ⟨![p.1, p.2, 0, 0], by simp⟩))

/-- The coinvariant coordinates on representatives. -/
theorem integralCoinvariantCoordinates_mk (x : Λ) :
  integralCoinvariantCoordinates (Submodule.Quotient.mk x) = (x 0,x 1) := rfl

open _root_.Center.Native.Algebra.MappingTorusTranslations

/-- The coinvariant coordinates agree with those of the mapping-torus translation datum. -/
theorem coinvariants_native_comparison (x : Λ) :
  coinvariantCoordinates (nativeData.image.mkQ (latticeCoordinates x))=
    integralCoinvariantCoordinates (Submodule.Quotient.mk x) := by
  rw [coinvariantCoordinates_mk, integralCoinvariantCoordinates_mk]

end Center.Native.Algebra.SmoothFillingGauge
