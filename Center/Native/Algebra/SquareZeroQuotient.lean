/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Lib.LinearAlgebra.SquareZero.Quotient

/-!
# The native cusp square-zero operator

The cusp operator `N = M₀ - 1`, `N(x) = (0, 0, x₁, -x₀)`, on the homology lattice is square-zero
with `ker N = im N = ⟨w̃, δ̃⟩` and `γ N = 0` (`native_squareZero_facts`). Its quotient-to-image
isomorphism `Λ / im N ≃ im N` is the unimodular exchange `B₀` in the coordinates `(γ̄, ū)` and
`(w̃, δ̃)` (`native_squareZero_coordinates`), and `γ` descends to a surjective character on the
quotient with kernel the image of `ker γ` (`native_squareZero_character_exact`).
-/

noncomputable section

open scoped TensorProduct

open CategoryTheory

namespace Center.Native.Algebra

open MarkedLatticeExtension

universe u v w

/-- The cusp square-zero operator `N = M₀ - 1`. -/
def nativeNLambda : Module.End ℤ Center.Native.Λ := Matrix.toLin' (Center.Native.M₀ - 1)

theorem nativeNLambda_apply (x : Center.Native.Λ) : nativeNLambda x = ![0, 0, x 1, -x 0] := by
  rw [nativeNLambda, Matrix.toLin'_apply, Center.Native.M₀_sub_one_mulVec]

theorem mem_range_nativeNLambda (y : Center.Native.Λ) :
    y ∈ LinearMap.range nativeNLambda ↔ y 0 = 0 ∧ y 1 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [nativeNLambda_apply]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    refine ⟨![-y 3, y 2, 0, 0], ?_⟩
    rw [nativeNLambda_apply]
    funext j
    fin_cases j <;> simp [h0, h1]

theorem native_squareZero_facts :
    nativeNLambda*nativeNLambda = 0 ∧
    LinearMap.ker nativeNLambda = LinearMap.range nativeNLambda ∧
    LinearMap.range nativeNLambda = Submodule.span ℤ {Center.Native.ew,Center.Native.eδ} ∧
    Center.Native.γ.comp nativeNLambda = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, nativeNLambda_apply, nativeNLambda_apply, LinearMap.zero_apply]
    funext j
    fin_cases j <;> simp
  · ext y
    rw [mem_range_nativeNLambda, LinearMap.mem_ker, nativeNLambda_apply]
    constructor
    · intro h
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp at h2 h3
      exact ⟨h3, h2⟩
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j <;> simp [h0, h1]
  · ext y
    rw [mem_range_nativeNLambda, Submodule.mem_span_pair]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨y 2, y 3, ?_⟩
      funext j
      fin_cases j <;> simp [Center.Native.ew, Center.Native.eδ, h0, h1]
    · rintro ⟨a, b, rfl⟩
      simp [Center.Native.ew, Center.Native.eδ]
  · refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, nativeNLambda_apply, LinearMap.zero_apply]
    rfl

/-- The quotient-to-image isomorphism of the cusp operator. -/
def nativeSquareZeroEquiv : (Center.Native.Λ ⧸ LinearMap.range nativeNLambda) ≃ₗ[ℤ]
    LinearMap.range nativeNLambda :=
  squareZeroEquiv nativeNLambda native_squareZero_facts.1 native_squareZero_facts.2.1

/-- The first two coordinates `(x₀, x₁)` of the homology lattice. -/
def firstCoordinates : Center.Native.Λ →ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x := ![x 0, x 1]
  map_add' x y := by funext j; fin_cases j <;> rfl
  map_smul' c x := by funext j; fin_cases j <;> rfl

theorem firstCoordinates_surjective : Function.Surjective firstCoordinates := by
  intro c
  refine ⟨![c 0, c 1, 0, 0], ?_⟩
  funext j
  fin_cases j <;> rfl

theorem range_nativeNLambda_eq_ker :
    LinearMap.range nativeNLambda = LinearMap.ker firstCoordinates := by
  ext y
  rw [mem_range_nativeNLambda, LinearMap.mem_ker]
  constructor
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j <;> simp [firstCoordinates, h0, h1]
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩

/-- The coordinates `(γ̄, ū)` of the quotient by the image. -/
def nativeQuotientCoordinates : (Center.Native.Λ ⧸ LinearMap.range nativeNLambda) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Submodule.quotEquivOfEq _ _ range_nativeNLambda_eq_ker).trans
    (firstCoordinates.quotKerEquivOfSurjective firstCoordinates_surjective)

/-- The coordinates `(w̃, δ̃)` of the image. -/
def nativeImageCoordinates : LinearMap.range nativeNLambda ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun y := ![y.1 2, y.1 3]
  invFun c := ⟨![0, 0, c 0, c 1], (mem_range_nativeNLambda _).2 ⟨rfl, rfl⟩⟩
  map_add' x y := by funext j; fin_cases j <;> rfl
  map_smul' c x := by funext j; fin_cases j <;> rfl
  left_inv y := by
    obtain ⟨h0, h1⟩ := (mem_range_nativeNLambda y.1).1 y.2
    apply Subtype.ext
    funext j
    fin_cases j <;> simp [h0, h1]
  right_inv c := by
    funext j
    fin_cases j <;> rfl

theorem native_squareZero_coordinates :
    (∀ x, nativeQuotientCoordinates ((LinearMap.range nativeNLambda).mkQ x) = ![x 0,x 1]) ∧
    (∀ x : LinearMap.range nativeNLambda, nativeImageCoordinates x = ![x.1 2,x.1 3]) ∧
    (∀ x, (nativeSquareZeroEquiv ((LinearMap.range nativeNLambda).mkQ x) : Center.Native.Λ) = nativeNLambda x) ∧
    (∀ x, nativeImageCoordinates (nativeSquareZeroEquiv x) = Center.Native.B₀.mulVec (nativeQuotientCoordinates x)) := by
  have h1 : ∀ x, nativeQuotientCoordinates ((LinearMap.range nativeNLambda).mkQ x) = ![x 0,x 1] :=
    fun x => rfl
  refine ⟨h1, fun _ => rfl, fun _ => rfl, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [h1]
  change ![(nativeNLambda x) 2, (nativeNLambda x) 3] = _
  rw [nativeNLambda_apply]
  funext j
  fin_cases j <;> simp [Center.Native.B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The character `γ` on the quotient by the image. -/
def nativeSquareZeroCharacter : (Center.Native.Λ ⧸ LinearMap.range nativeNLambda) →ₗ[ℤ] ℤ :=
  squareZeroCharacter nativeNLambda Center.Native.γ native_squareZero_facts.2.2.2

theorem native_squareZero_character_exact :
    Function.Surjective nativeSquareZeroCharacter ∧
    LinearMap.ker nativeSquareZeroCharacter = (LinearMap.ker Center.Native.γ).map (LinearMap.range nativeNLambda).mkQ ∧
    (∀ x, nativeSquareZeroCharacter ((LinearMap.range nativeNLambda).mkQ x) = Center.Native.γ x) := by
  have hex := squareZero_character_exact nativeNLambda native_squareZero_facts.1 Center.Native.γ
    native_input_comparisons.1 native_squareZero_facts.2.2.2
  refine ⟨hex.2.2.2.1, ?_, hex.2.2.2.2⟩
  ext q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [LinearMap.mem_ker, Submodule.mem_map]
  change Center.Native.γ x = 0 ↔ _
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hxy
    have h0 : Center.Native.γ (y - x) = 0 := hex.1 hxy
    rw [map_sub, LinearMap.mem_ker.1 hy, zero_sub, neg_eq_zero] at h0
    exact h0

end Center.Native.Algebra
