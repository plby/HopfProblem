/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Center.Native.FinitePointLattices

/-!
# The marked cohomology of the regular fibre `T⁴`

The degree-one classes `γ, u, w, δ ∈ H¹(T⁴; ℤ)` dual to the coordinate circles, the classes
`αᵢ, βᵢ, ηᵢ` adapted to the two finite cone points, their cup products `aᵢ, θᵢ, q, h, vol, ζᵢ`,
and the relations between them that follow from the anticommutativity and the vanishing squares
of degree-one classes.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native.FinitePoint Center.Native.FinitePoint.Lattice
open SingularIntegralCohomology

namespace Center.Native.FinitePoint.Cohomology

/-! ## The marked elements -/

/-- The class `γ = χ_{e₀}^* e ∈ H¹(T⁴)` dual to the first coordinate circle. -/
def gamma : Coh (torus 4) 1 :=
  pullback (character (Pi.single 0 1)) 1 circleGenerator

/-- The class `u = χ_{e₁}^* e ∈ H¹(T⁴)` dual to the second coordinate circle. -/
def uClass : Coh (torus 4) 1 :=
  pullback (character (Pi.single 1 1)) 1 circleGenerator

/-- The class `w = χ_{e₂}^* e ∈ H¹(T⁴)` dual to the third coordinate circle. -/
def wClass : Coh (torus 4) 1 :=
  pullback (character (Pi.single 2 1)) 1 circleGenerator

/-- The class `δ = χ_{e₃}^* e ∈ H¹(T⁴)` dual to the fourth coordinate circle. -/
def delta : Coh (torus 4) 1 :=
  pullback (character (Pi.single 3 1)) 1 circleGenerator

/-- `α₁ = u - 2γ`, `α₂ = u - 3γ`. -/
def alpha (i : Fin 2) : Coh (torus 4) 1 :=
  uClass - (if i = 0 then (2 : ℤ) else 3) • gamma

/-- `β₁ = w + 4γ`, `β₂ = w + 3γ`. -/
def beta (i : Fin 2) : Coh (torus 4) 1 :=
  wClass + (if i = 0 then (4 : ℤ) else 3) • gamma

/-- `η₁ = 2u + w + 3δ`, `η₂ = u + w + 2δ`. -/
def eta (i : Fin 2) : Coh (torus 4) 1 :=
  if i = 0 then (2 : ℤ) • uClass + wClass + (3 : ℤ) • delta
  else uClass + wClass + (2 : ℤ) • delta

/-- `aᵢ = αᵢ ∪ βᵢ ∈ H²(T⁴)`. -/
def a (i : Fin 2) : Coh (torus 4) 2 :=
  cup (torus 4) 1 1 (alpha i) (beta i)

/-- `θᵢ = aᵢ ∪ δ ∈ H³(T⁴)`. -/
def theta (i : Fin 2) : Coh (torus 4) 3 :=
  cup (torus 4) 2 1 (a i) delta

/-- `q = u ∪ w + 6 γ ∪ δ ∈ H²(T⁴)`. -/
def q : Coh (torus 4) 2 :=
  cup (torus 4) 1 1 uClass wClass + (6 : ℤ) • cup (torus 4) 1 1 gamma delta

/-- `h = γ ∪ u ∪ w ∈ H³(T⁴)`. -/
def h : Coh (torus 4) 3 :=
  cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 uClass wClass)

/-- `vol = h ∪ δ = γ ∪ u ∪ w ∪ δ ∈ H⁴(T⁴)`. -/
def volume : Coh (torus 4) 4 :=
  cup (torus 4) 3 1 h delta

/-- `ζᵢ = -(u ∪ w) ∪ δ + cᵢ (γ ∪ w) ∪ δ + dᵢ (γ ∪ u) ∪ δ` with `(c₁, d₁) = (2, 4)`,
`(c₂, d₂) = (3, 3)`. -/
def zeta (i : Fin 2) : Coh (torus 4) 3 :=
  -cup (torus 4) 2 1 (cup (torus 4) 1 1 uClass wClass) delta +
    (if i = 0 then (2 : ℤ) else 3) • cup (torus 4) 2 1 (cup (torus 4) 1 1 gamma wClass) delta +
    (if i = 0 then (4 : ℤ) else 3) • cup (torus 4) 2 1 (cup (torus 4) 1 1 gamma uClass) delta

/-- `tᵢ = -σᵢ γ`. -/
def t (i : Fin 2) : Coh (torus 4) 1 :=
  (-sign i) • gamma

/-! ## Squares and anticommutation of the coordinate classes -/

theorem gamma_eq : gamma = characterClass 4 (Pi.single 0 1) := rfl
theorem uClass_eq : uClass = characterClass 4 (Pi.single 1 1) := rfl
theorem wClass_eq : wClass = characterClass 4 (Pi.single 2 1) := rfl
theorem delta_eq : delta = characterClass 4 (Pi.single 3 1) := rfl

theorem cup_gamma_gamma : cup (torus 4) 1 1 gamma gamma = 0 := characterClass_sq 4 _
theorem cup_uClass_uClass : cup (torus 4) 1 1 uClass uClass = 0 := characterClass_sq 4 _
theorem cup_wClass_wClass : cup (torus 4) 1 1 wClass wClass = 0 := characterClass_sq 4 _
theorem cup_delta_delta : cup (torus 4) 1 1 delta delta = 0 := characterClass_sq 4 _

theorem cup_uClass_gamma : cup (torus 4) 1 1 uClass gamma = -cup (torus 4) 1 1 gamma uClass :=
  characterClass_anticomm 4 _ _
theorem cup_wClass_gamma : cup (torus 4) 1 1 wClass gamma = -cup (torus 4) 1 1 gamma wClass :=
  characterClass_anticomm 4 _ _
theorem cup_wClass_uClass : cup (torus 4) 1 1 wClass uClass = -cup (torus 4) 1 1 uClass wClass :=
  characterClass_anticomm 4 _ _

/-- Associativity of the cup product without the transport along `p + q + r = p + (q + r)`
(the degrees are concrete numerals). -/
theorem cup_assoc_cast (X : TopCat.{0}) (p q r : ℕ) (x : Coh X p) (y : Coh X q) (z : Coh X r) :
    HEq (cup X (p+q) r (cup X p q x y) z) (cup X p (q+r) x (cup X q r y z)) :=
  (cast_coh_heq X (Nat.add_assoc p q r) _).symm.trans (heq_of_eq (cup_assoc X p q r x y z))

theorem cup_gamma_cup_gamma (x : Coh (torus 4) 1) :
    cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 gamma x) = 0 := by
  have hh := cup_assoc_cast (torus 4) 1 1 1 gamma gamma x
  rw [cup_gamma_gamma, map_zero, LinearMap.zero_apply] at hh
  exact (eq_of_heq hh).symm

/-! ## The cup markings -/

/-- `η₁ = 2α₁ + β₁ + 3δ`. -/
theorem eta_three : eta 0 = (2 : ℤ) • alpha 0 + beta 0 + (3 : ℤ) • delta := by
  simp only [eta, alpha, beta, if_true]
  module

/-- `η₂ = α₂ + β₂ + 2δ`. -/
theorem eta_four : eta 1 = alpha 1 + beta 1 + (2 : ℤ) • delta := by
  simp only [eta, alpha, beta, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false]
  module

/-- `a₁ = q - 2 γ ∪ η₁`. -/
theorem a_three : a 0 = q - (2 : ℤ) • cup (torus 4) 1 1 gamma (eta 0) := by
  simp only [a, q, alpha, beta, eta, if_true, map_add, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, cup_uClass_gamma, cup_gamma_gamma]
  module

/-- `a₂ = q - 3 γ ∪ η₂`. -/
theorem a_four : a 1 = q - (3 : ℤ) • cup (torus 4) 1 1 gamma (eta 1) := by
  simp only [a, q, alpha, beta, eta, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, map_add,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    cup_uClass_gamma, cup_gamma_gamma]
  module

/-- `θᵢ = -ζᵢ`. -/
theorem theta_zeta (i : Fin 2) : theta i = -zeta i := by
  simp only [theta, zeta, a, alpha, beta, map_add, map_sub, map_smul, map_neg, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, cup_uClass_gamma,
    cup_gamma_gamma, map_zero, LinearMap.zero_apply]
  module

/-- `γ ∪ aᵢ = h`. -/
theorem gamma_a (i : Fin 2) : cup (torus 4) 1 2 gamma (a i) = h := by
  simp only [h, a, alpha, beta, map_add, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, cup_uClass_gamma, cup_gamma_gamma, map_zero,
    map_neg, cup_gamma_cup_gamma]
  module

/-- `γ ∪ θᵢ = vol`. -/
theorem gamma_theta (i : Fin 2) : cup (torus 4) 1 3 gamma (theta i) = volume := by
  have hh := cup_assoc_cast (torus 4) 1 2 1 gamma (a i) delta
  rw [gamma_a] at hh
  exact (eq_of_heq hh).symm

/-- `tᵢ = -σᵢ γ`. -/
theorem t_gamma (i : Fin 2) : t i = (-sign i) • gamma :=
  rfl

/-! ## The coordinate bases of `H*(T³)` and the exterior action of `Bᵢ` -/

/-- The basis `(u, w, δ)` of `H¹(T³)` dual to the coordinate circles. -/
def basisOne : Module.Basis (Fin 3) ℤ (Coh (torus 3) 1) :=
  (Pi.basisFun ℤ (Fin 3)).map (characterClassEquiv 3)

theorem basisOne_apply (j : Fin 3) :
    basisOne j = pullback (character (Pi.single j 1)) 1 circleGenerator := by
  rw [basisOne, Module.Basis.map_apply, Pi.basisFun_apply, characterClassEquiv_apply,
    characterClass_apply]

/-- `Bᵢᵀ` is the matrix of the pullback along `Bᵢ` on `H¹(T³)`. -/
theorem action_one (i : Fin 2) :
    LinearMap.toMatrix basisOne basisOne (pullback (torusMap (kernelMatrix i)) 1) = exteriorOne i := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisOne, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_apply, Pi.basisFun_repr, characterClassEquiv_apply,
    characterClass_natural, ← characterClassEquiv_apply, LinearEquiv.symm_apply_apply]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;>
    simp [kernelMatrix, exteriorOne, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The three coordinate planes of `T³` in the order `{0,1}, {0,2}, {1,2}`. -/
def planeIndex : Fin 3 ≃ (Fin 2 ↪o Fin 3) :=
  (Fin.revPerm : Equiv.Perm (Fin 3)).trans (coordinateIndexEquiv 3 2)

theorem planeIndex_val : ∀ (k : Fin 3) (a : Fin 2),
    planeIndex k a = ![![0, 1], ![0, 2], ![1, 2]] k a := by
  decide

/-- The basis `(u ∪ w, u ∪ δ, w ∪ δ)` of `H²(T³)`. -/
def basisTwo : Module.Basis (Fin 3) ℤ (Coh (torus 3) 2) :=
  (coordinateCohomologyBasis 3 2).reindex planeIndex.symm

theorem basisTwo_apply (j : Fin 3) : basisTwo j =
    ![cup (torus 3) 1 1 (basisOne 0) (basisOne 1),
      cup (torus 3) 1 1 (basisOne 0) (basisOne 2),
      cup (torus 3) 1 1 (basisOne 1) (basisOne 2)] j := by
  rw [basisTwo, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_two]
  fin_cases j <;> simp [planeIndex_val, basisOne_apply, characterClass_apply]

/-- `∧²Bᵢᵀ` is the matrix of the pullback along `Bᵢ` on `H²(T³)`: its entries are the `2 × 2`
minors, the periods of the pulled-back coordinate planes. -/
theorem action_two (i : Fin 2) :
    LinearMap.toMatrix basisTwo basisTwo (pullback (torusMap (kernelMatrix i)) 2) = exteriorTwo i := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisTwo, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    Equiv.symm_symm, coordinateCohomologyBasis_repr, coordinateCohomologyBasis_apply,
    orderedCup_natural]
  change evaluation (torus 3) 2 (gradedMarking 3 2 (exteriorPower.ιMulti ℤ 2 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

/-- The unique empty coordinate tuple. -/
def pointIndex : Fin 1 ≃ (Fin 0 ↪o Fin 3) := coordinateIndexEquiv 3 0

/-- The basis `(1)` of `H⁰(T³)`. -/
def basisZero : Module.Basis (Fin 1) ℤ (Coh (torus 3) 0) :=
  (coordinateCohomologyBasis 3 0).reindex pointIndex.symm

theorem basisZero_apply (j : Fin 1) : basisZero j = GradedMonoid.GOne.one := by
  rw [basisZero, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_zero]
  rfl

/-- `Bᵢ` acts trivially on `H⁰(T³)`. -/
theorem action_zero (i : Fin 2) :
    LinearMap.toMatrix basisZero basisZero (pullback (torusMap (kernelMatrix i)) 0) = 1 := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisZero, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 3) 0 (gradedMarking 3 0 (exteriorPower.ιMulti ℤ 0 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

/-- The unique full coordinate tuple. -/
def cubeIndex : Fin 1 ≃ (Fin 3 ↪o Fin 3) := coordinateIndexEquiv 3 3

theorem cubeIndex_val : ∀ (k : Fin 1) (a : Fin 3), cubeIndex k a = a := by
  decide

/-- The basis `(u ∪ w ∪ δ)` of `H³(T³)`. -/
def basisThree : Module.Basis (Fin 1) ℤ (Coh (torus 3) 3) :=
  (coordinateCohomologyBasis 3 3).reindex cubeIndex.symm

theorem basisThree_apply (j : Fin 1) :
    basisThree j = cup (torus 3) 2 1 (basisTwo 0) (basisOne 2) := by
  rw [basisThree, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_three, basisTwo_apply]
  simp [cubeIndex_val, basisOne_apply, characterClass_apply]

/-- `Bᵢ` acts trivially on `H³(T³)`: `det Bᵢ = 1`. -/
theorem action_three (i : Fin 2) :
    LinearMap.toMatrix basisThree basisThree (pullback (torusMap (kernelMatrix i)) 3) = 1 := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisThree, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 3) 3 (gradedMarking 3 3 (exteriorPower.ιMulti ℤ 3 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

/-- The invariants of the trivial action on `H⁰(T³) ≅ ℤ` are everything. -/
theorem kernel_zero : LinearMap.ker (Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℤ) - 1)) =
    Submodule.span ℤ ({![1]} : Set (Fin 1 → ℤ)) := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton, sub_self, map_zero, LinearMap.zero_apply]
  refine ⟨fun _ => ⟨x 0, ?_⟩, fun _ => rfl⟩
  ext j; fin_cases j; simp

/-- The invariants of the trivial action on `H³(T³) ≅ ℤ` are everything. -/
theorem kernel_three : LinearMap.ker (Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℤ) - 1)) =
    Submodule.span ℤ ({![1]} : Set (Fin 1 → ℤ)) :=
  kernel_zero

end Center.Native.FinitePoint.Cohomology
