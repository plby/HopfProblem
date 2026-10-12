/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.DeckGroupStructure
import Center.Native.EulerClass

/-!
# The cusp lift and the fractional Euler number

The cusp loop `a₀ = (a₁ a₂)⁻¹` of the base lifts to the deck transformation
`ã₀ = (ã₁ ã₂)⁻¹`, an affine lift `(h, x) ↦ (a₀ · h, M₀ x + c₀)` with linear part the cusp
monodromy `M₀ = (A₁ A₂)⁻¹` and affine part

  `c₀ = -M₀ (A₁ v₂ / 4 + v₁ / 3)`   (`cuspShift`).

Its charge is `γ(c₀) = -(1/4) γ(v₂) - (1/3) γ(v₁) = 1/4 - 1/3 = -1/12`: the fractional Euler number
`e = ℓ₀ - 1/12` of the paper's (2.17) at `ℓ₀ = 0`, read off the deck group.  The framing shear by
`ℓ` adds `ℓ` lattice units along `γ̃`, giving `e = ℓ - 1/12 = p/12`.  In particular the affine
cusp map `x ↦ M₀ x + c₀` is **not** conjugate to the linear `M₀` by a translation on the torus
(a translation conjugate would need `c₀ ∈ (M₀ - 1)ℝⁿ + Λ`, on which `γ` is integral); the paper's
identification of the cusp boundary with the mapping torus of `M₀` is through an isotopy, not a
conjugacy.  Accordingly `MappingTorus` (`Center/Native/CuspShear.lean`) is the mapping torus of the
affine cusp map `x ↦ M₀ x + c₀`.
-/

open Matrix UpperHalfPlane

noncomputable section

namespace Center.Native

namespace LatticeData

variable {n : ℕ} (D : LatticeData n)

/-- The cusp lift `ã₀ = (ã₁ ã₂)⁻¹`. -/
def liftHomeo₀ : Total n ≃ₜ Total n := (D.liftHomeo₁ * D.liftHomeo₂)⁻¹

theorem liftHomeo₀_mem : D.liftHomeo₀ ∈ D.DeckGroup :=
  D.DeckGroup.inv_mem (D.DeckGroup.mul_mem D.liftHomeo₁_mem D.liftHomeo₂_mem)

/-- The affine part of `ã₁ ã₂`. -/
def productShift : E n := (realMat D.A₁).mulVec D.shift₂ + D.shift₁

/-- The affine part of the cusp lift: `c₀ = -M₀ (A₁ v₂/4 + v₁/3)`, with `M₀ = (A₁ A₂)⁻¹`. -/
def cuspShift : E n := -(D.linRepReal a₀).mulVec D.productShift

theorem liftHomeo₁_mul_liftHomeo₂_isAffineLift :
    D.IsAffineLift (D.liftHomeo₁ * D.liftHomeo₂) (a₁ * a₂) D.productShift := by
  have := D.isAffineLift_mul D.liftHomeo₁_isAffineLift D.liftHomeo₂_isAffineLift
  simpa [productShift, linRepReal, linRep_a₁, A₁unit] using this

/-- The cusp lift is the affine lift of `a₀` with affine part `cuspShift`. -/
theorem liftHomeo₀_isAffineLift : D.IsAffineLift D.liftHomeo₀ a₀ D.cuspShift := by
  have := D.isAffineLift_inv D.liftHomeo₁_mul_liftHomeo₂_isAffineLift
  simpa [liftHomeo₀, a₀, cuspShift] using this

end LatticeData

/-! ## The paper's instance: the charge of the cusp lift is `-1/12` -/

/-- For the paper's character `γ = proj 0`, the real charge is the first coordinate. -/
theorem chargeReal_γ (x : E 4) : chargeReal γ x = x 0 := by
  simp [chargeReal, γ, Pi.single_apply]

theorem paperData_linRep : paperData.linRep = homologyRep := by
  apply Γ.hom_ext
  · rw [LatticeData.linRep_a₁, homologyRep_a₁]; exact Units.ext rfl
  · rw [LatticeData.linRep_a₂, homologyRep_a₂]; exact Units.ext rfl

/-- The first row of every monodromy matrix is `e₀` (invariance of `γ`). -/
theorem homologyRep_apply_zero (g : Γ) (j : Fin 4) :
    (homologyRep g : M4) 0 j = if 0 = j then 1 else 0 := by
  have h := γ_homologyRep g (Pi.single j 1)
  simp only [γ, LinearMap.proj_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  simpa using h

/-- `γ` is invariant under the real monodromy of every `g ∈ Γ`. -/
theorem chargeReal_linRepReal (g : Γ) (x : E 4) :
    chargeReal γ ((paperData.linRepReal g).mulVec x) = chargeReal γ x := by
  rw [chargeReal_γ, chargeReal_γ, LatticeData.linRepReal, paperData_linRep]
  simp [realMat, Matrix.mulVec, dotProduct, homologyRep_apply_zero]

theorem chargeReal_realMat_A₁ (x : E 4) :
    chargeReal γ ((realMat A₁).mulVec x) = chargeReal γ x := by
  have := chargeReal_linRepReal a₁ x
  rwa [LatticeData.linRepReal, LatticeData.linRep_a₁] at this

/-- The charge of the cusp lift is the fractional Euler number `-1/12`. -/
theorem chargeReal_cuspShift : chargeReal γ paperData.cuspShift = -(1 / 12) := by
  have hneg : ∀ x : E 4, chargeReal γ (-x) = -chargeReal γ x := by
    intro x; rw [chargeReal_γ, chargeReal_γ, Pi.neg_apply]
  have hadd : ∀ x y : E 4, chargeReal γ (x + y) = chargeReal γ x + chargeReal γ y := by
    intro x y; rw [chargeReal_γ, chargeReal_γ, chargeReal_γ, Pi.add_apply]
  rw [LatticeData.cuspShift, hneg, chargeReal_linRepReal, LatticeData.productShift, hadd,
    paperData_A₁, chargeReal_realMat_A₁, LatticeData.shift₁, LatticeData.shift₂, chargeReal_γ,
    chargeReal_γ]
  simp [realVec, v₁, v₂, ε, ε']
  norm_num

end Center.Native
