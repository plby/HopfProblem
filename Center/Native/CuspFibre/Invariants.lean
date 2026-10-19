/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.TorusInvariants

/-!
# Integral invariants of the cusp monodromy

The exterior coordinates are those of `TorusExterior`: in degree two the ordered basis is
`(γu, γw, γδ, uw, uδ, wδ)`, and in degree three it is `(γuw, γuδ, γwδ, uwδ)`.
The fixed lattices have explicit integral bases of sizes `(1, 2, 4, 2, 1)`.
This calculation concerns the target of specialization, independently of the central fibre.
-/

noncomputable section

open scoped Matrix

namespace Center.Native.CuspFibre

/-- The dimensions of the exterior powers of a lattice of rank four. -/
abbrev exteriorRank (b : Fin 5) : ℕ :=
  match b.val with | 0 => 1 | 1 => 4 | 2 => 6 | 3 => 4 | _ => 1

/-- The ranks of the invariant lattices of the cusp monodromy. -/
abbrev invariantRank (b : Fin 5) : ℕ :=
  match b.val with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 2 | _ => 1

/-- The exterior powers of the contragredient cusp monodromy in torus coordinates. -/
def monodromy : (b : Fin 5) → Matrix (Fin (exteriorRank b)) (Fin (exteriorRank b)) ℤ
  | 0 => 1
  | 1 => T₀
  | 2 => LocalSystemMatrices.exteriorSquare T₀
  | 3 => LocalSystemMatrices.exteriorCube T₀
  | 4 => !![T₀.det]

/-- The full integral monodromy-invariant lattice in degree `b`. -/
def Invariants (b : Fin 5) : AddSubgroup (Fin (exteriorRank b) → ℤ) :=
  fixedVectors (monodromy b) (monodromy b)

theorem mem_Invariants_iff (b : Fin 5) (z : Fin (exteriorRank b) → ℤ) :
    z ∈ Invariants b ↔ monodromy b *ᵥ z = z := by
  change (_ ∧ _) ↔ _
  exact ⟨And.left, fun h => ⟨h, h⟩⟩

theorem T₀_eq_inverse_transpose : T₀ = M₀invᵀ := by decide

theorem det_T₀ : T₀.det = 1 := by decide

theorem wedge3_T₀ : wedge3 T₀ =
    !![1, 0, 0, 1; 0, 1, -1, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by decide

theorem mem_invariants_one (z : Fin 4 → ℤ) :
    z ∈ Invariants 1 ↔ z 2 = 0 ∧ z 3 = 0 := by
  rw [mem_Invariants_iff]
  change T₀ *ᵥ z = z ↔ _
  simp [T₀, funext_iff,
    dotProduct, Fin.sum_univ_succ, Fin.forall_fin_succ]
  omega

theorem mem_invariants_two (z : Fin 6 → ℤ) :
    z ∈ Invariants 2 ↔ z 4 = -z 1 ∧ z 5 = 0 := by
  rw [mem_Invariants_iff]
  change LocalSystemMatrices.exteriorSquare T₀ *ᵥ z = z ↔ _
  simp [← wedge2_eq_exteriorSquare,
    wedge2_T₀, funext_iff, dotProduct, Fin.sum_univ_succ,
    Fin.forall_fin_succ]
  omega

theorem mem_invariants_three (z : Fin 4 → ℤ) :
    z ∈ Invariants 3 ↔ z 2 = 0 ∧ z 3 = 0 := by
  rw [mem_Invariants_iff]
  change LocalSystemMatrices.exteriorCube T₀ *ᵥ z = z ↔ _
  simp [← wedge3_eq_exteriorCube,
    wedge3_T₀, funext_iff, dotProduct, Fin.sum_univ_succ,
    Fin.forall_fin_succ]
  omega

/-- Integral linear combinations of the invariant basis. In degree two the basis is
`(γu, γδ, uw, γw - uδ)`. -/
def invariantVector : (b : Fin 5) → (Fin (invariantRank b) → ℤ) →
    (Fin (exteriorRank b) → ℤ)
  | 0, z => z
  | 1, z => ![z 0, z 1, 0, 0]
  | 2, z => ![z 0, z 3, z 1, z 2, -z 3, 0]
  | 3, z => ![z 0, z 1, 0, 0]
  | 4, z => z

/-- The coordinates on the invariant lattice, obtained by selecting ambient coordinates. -/
def invariantCoordinates : (b : Fin 5) → (Fin (exteriorRank b) → ℤ) →
    (Fin (invariantRank b) → ℤ)
  | 0, z => z
  | 1, z => ![z 0, z 1]
  | 2, z => ![z 0, z 2, z 3, z 1]
  | 3, z => ![z 0, z 1]
  | 4, z => z

theorem invariantVector_mem (b : Fin 5) (z : Fin (invariantRank b) → ℤ) :
    invariantVector b z ∈ Invariants b := by
  fin_cases b
  · simp [mem_Invariants_iff, monodromy]
  · exact (mem_invariants_one _).mpr ⟨rfl, rfl⟩
  · exact (mem_invariants_two _).mpr ⟨rfl, rfl⟩
  · exact (mem_invariants_three _).mpr ⟨rfl, rfl⟩
  · apply (mem_Invariants_iff 4 _).mpr
    change (!![T₀.det] : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ z = z
    ext i
    fin_cases i
    simp [det_T₀, Matrix.mulVec, dotProduct]

theorem invariantVector_coordinates (b : Fin 5) (z : Invariants b) :
    invariantVector b (invariantCoordinates b z.1) = z.1 := by
  fin_cases b
  · rfl
  · have hz := (mem_invariants_one z.1).mp z.2
    ext i; fin_cases i <;> first | rfl | exact hz.1.symm | exact hz.2.symm
  · have hz := (mem_invariants_two z.1).mp z.2
    ext i; fin_cases i <;> first | rfl | exact hz.1.symm | exact hz.2.symm
  · have hz := (mem_invariants_three z.1).mp z.2
    ext i; fin_cases i <;> first | rfl | exact hz.1.symm | exact hz.2.symm
  · rfl

/-- Explicit integral coordinates on all five invariant lattices. -/
def invariantsEquiv (b : Fin 5) : Invariants b ≃+ (Fin (invariantRank b) → ℤ) where
  toFun z := invariantCoordinates b z.1
  invFun z := ⟨invariantVector b z, invariantVector_mem b z⟩
  left_inv z := Subtype.ext (invariantVector_coordinates b z)
  right_inv z := by
    fin_cases b <;> funext i <;> fin_cases i <;> rfl
  map_add' z w := by
    fin_cases b <;> funext i <;> fin_cases i <;> rfl

/-- The integral basis of the invariant lattice in each degree. -/
def invariantBasis (b : Fin 5) : Module.Basis (Fin (invariantRank b)) ℤ (Invariants b) :=
  (Pi.basisFun ℤ (Fin (invariantRank b))).map (invariantsEquiv b).toIntLinearEquiv.symm

instance invariants_free (b : Fin 5) : Module.Free ℤ (Invariants b) :=
  Module.Free.of_basis (invariantBasis b)

theorem invariants_finrank (b : Fin 5) :
    Module.finrank ℤ (Invariants b) = invariantRank b := by
  simpa using Module.finrank_eq_card_basis (invariantBasis b)

end Center.Native.CuspFibre
