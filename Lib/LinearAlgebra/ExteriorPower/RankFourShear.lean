/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.Model

/-!
# The fixed lattices of the rank-four shear

The cohomological monodromy `T₀ = (M₀⁻¹)ᵗ` of the marked `A₂` model acts on `V = ℤ⁴` by
`T₀γ = γ`, `T₀u = u`, `T₀w = w − u`, `T₀δ = δ + γ`, and on the exterior powers `∧ᵇV` by the
matrices of minors.  Its fixed lattices are computed over `ℤ`, with no rational change of basis:

* `b = 0`: `1`;  `b = 1`: `γ, u`;  `b = 2`: `γu, γδ, uw, γw − uδ`;  `b = 3`: `γuw, γuδ`;
  `b = 4`: `γuwδ`.

In the ordered degree-two basis `(γu, γw, γδ, uw, uδ, wδ)` a fixed vector `(a₀, …, a₅)` satisfies
exactly `a₅ = 0` and `a₄ = −a₁` (`invariant_degree_two`).

## Main definitions

* `Geometry.Toric.A2.monodromy`: the monodromy matrices on `∧ᵇV`.
* `Geometry.Toric.A2.Invariants`, `invariantCoordinates`: the fixed lattices and their integral
  coordinates.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

abbrev exteriorRank (b : Fin 5) : ℕ := match b.val with | 0 => 1 | 1 => 4 | 2 => 6 | 3 => 4 | _ => 1
abbrev invariantRank (b : Fin 5) : ℕ := match b.val with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 2 | _ => 1

/-- The monodromy on the exterior powers: `1`, `T₀`, `∧²T₀`, `∧³T₀`, `det T₀`. -/
def monodromy : (b : Fin 5) → Matrix (Fin (exteriorRank b)) (Fin (exteriorRank b)) ℤ
 | 0 => 1 | 1 => T0 | 2 => LocalSystemMatrices.exteriorSquare T0 | 3 => LocalSystemMatrices.exteriorCube T0 | 4 => !![T0.det]

/-- The fixed lattice of the monodromy in degree `b`. -/
def Invariants (b : Fin 5) : AddSubgroup (Fin (exteriorRank b) → ℤ) where
 carrier := {x | monodromy b *ᵥ x=x}
 zero_mem' := by simp
 add_mem' := fun {x y} hx hy => by
   show monodromy _ *ᵥ (x + y) = x + y
   rw [Matrix.mulVec_add]
   exact congrArg₂ (· + ·) hx hy
 neg_mem' := fun {x} hx => by
   show monodromy _ *ᵥ (-x) = -x
   rw [Matrix.mulVec_neg]
   exact congrArg Neg.neg hx

/-- The fixed vector with the given integral coordinates. -/
def invariantVector : (b : Fin 5) → (Fin (invariantRank b) → ℤ) → (Fin (exteriorRank b) → ℤ)
 | 0,z => z | 1,z => ![z 0,z 1,0,0] | 2,z => ![z 0,z 3,z 1,z 2,-z 3,0] | 3,z => ![z 0,z 1,0,0] | 4,z => z

/-! ### The matrices -/

theorem T0_eq : T0 = !![1,0,0,1; 0,1,-1,0; 0,0,1,0; 0,0,0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem exteriorSquare_T0 : LocalSystemMatrices.exteriorSquare T0 =
    !![1,-1,0,0,-1,1; 0,1,0,0,0,-1; 0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,-1; 0,0,0,0,0,1] := by
  ext i j
  simp only [LocalSystemMatrices.exteriorSquare, Matrix.det_fin_two, Matrix.submatrix_apply, T0_eq]
  fin_cases i <;> fin_cases j <;> simp [LocalSystemMatrices.pairIndices]

theorem exteriorCube_T0 : LocalSystemMatrices.exteriorCube T0 =
    !![1,0,0,1; 0,1,-1,0; 0,0,1,0; 0,0,0,1] := by
  ext i j
  simp only [LocalSystemMatrices.exteriorCube, Matrix.det_fin_three, Matrix.submatrix_apply, T0_eq]
  fin_cases i <;> fin_cases j <;> simp [LocalSystemMatrices.tripleIndices]

theorem det_T0 : T0.det = 1 := by
  rw [T0_eq]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-! ### The fixed vectors in each degree -/

theorem shear_fixed_iff (x : Fin 4 → ℤ) :
    (!![1,0,0,1; 0,1,-1,0; 0,0,1,0; 0,0,0,1] : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ x = x ↔
      x 2 = 0 ∧ x 3 = 0 := by
  rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

theorem mem_invariants_zero (x : Fin 1 → ℤ) : x ∈ Invariants 0 := by
  show (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x = x
  rw [Matrix.one_mulVec]

theorem mem_invariants_one (x : Fin 4 → ℤ) : x ∈ Invariants 1 ↔ x 2 = 0 ∧ x 3 = 0 := by
  show T0 *ᵥ x = x ↔ _
  rw [T0_eq]
  exact shear_fixed_iff x

theorem invariant_degree_two (z : Fin 6 → ℤ) : z∈Invariants 2 ↔ z 5=0 ∧ z 4 = -z 1 := by
  show LocalSystemMatrices.exteriorSquare T0 *ᵥ z = z ↔ _
  rw [exteriorSquare_T0, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  omega

theorem mem_invariants_three (x : Fin 4 → ℤ) : x ∈ Invariants 3 ↔ x 2 = 0 ∧ x 3 = 0 := by
  show LocalSystemMatrices.exteriorCube T0 *ᵥ x = x ↔ _
  rw [exteriorCube_T0]
  exact shear_fixed_iff x

theorem mem_invariants_four (x : Fin 1 → ℤ) : x ∈ Invariants 4 := by
  show !![T0.det] *ᵥ x = x
  rw [det_T0]
  funext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]

/-! ### The integral coordinates -/

/-- Degree zero: the fixed lattice is everything. -/
def invariantCoordinatesZero : Invariants 0 ≃+ (Fin 1 → ℤ) where
  toFun x := x.1
  invFun z := ⟨z, mem_invariants_zero z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Degree one: the first two coordinates. -/
def invariantCoordinatesOne : Invariants 1 ≃+ (Fin 2 → ℤ) where
  toFun x := ![x.1 0, x.1 1]
  invFun z := ⟨![z 0, z 1, 0, 0], (mem_invariants_one _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h2, h3⟩ := (mem_invariants_one x.1).mp x.2
    refine Subtype.ext ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm
  right_inv z := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl

/-- Degree two: the coordinates `(a₀, a₂, a₃, a₁)` of a fixed vector `(a₀, a₁, a₂, a₃, −a₁, 0)`. -/
def invariantCoordinatesTwo : Invariants 2 ≃+ (Fin 4 → ℤ) where
  toFun x := ![x.1 0, x.1 2, x.1 3, x.1 1]
  invFun z := ⟨![z 0, z 3, z 1, z 2, -z 3, 0], (invariant_degree_two _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h5, h4⟩ := (invariant_degree_two x.1).mp x.2
    refine Subtype.ext ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h4.symm
    · exact h5.symm
  right_inv z := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl

/-- Degree three: the first two coordinates. -/
def invariantCoordinatesThree : Invariants 3 ≃+ (Fin 2 → ℤ) where
  toFun x := ![x.1 0, x.1 1]
  invFun z := ⟨![z 0, z 1, 0, 0], (mem_invariants_three _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨h2, h3⟩ := (mem_invariants_three x.1).mp x.2
    refine Subtype.ext ?_
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm
  right_inv z := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl

/-- Degree four: the fixed lattice is everything. -/
def invariantCoordinatesFour : Invariants 4 ≃+ (Fin 1 → ℤ) where
  toFun x := x.1
  invFun z := ⟨z, mem_invariants_four z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def invariantCoordinates (b : Fin 5) : Invariants b ≃+ (Fin (invariantRank b) → ℤ) :=
  match b with
  | 0 => invariantCoordinatesZero
  | 1 => invariantCoordinatesOne
  | 2 => invariantCoordinatesTwo
  | 3 => invariantCoordinatesThree
  | 4 => invariantCoordinatesFour

theorem invariantCoordinates_symm (b : Fin 5) (z : Fin (invariantRank b) → ℤ) :
  ((invariantCoordinates b).symm z).1 = invariantVector b z := by
  match b with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl

end Geometry.Toric.A2
