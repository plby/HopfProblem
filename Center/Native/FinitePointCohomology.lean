/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.AlgebraicTopology.SingularCochains.LatticeTorus
import Center.Native.FinitePointLattices
import Center.Native.FinitePointMappingTori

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

/-! ## Normal forms of nested cup products of the coordinate classes -/

section Normalization

variable (X : TopCat.{0})

theorem cup_assoc_111 (x y z : Coh X 1) :
    cup X 2 1 (cup X 1 1 x y) z = cup X 1 2 x (cup X 1 1 y z) :=
  eq_of_heq (cup_assoc_cast X 1 1 1 x y z)

theorem cup_assoc_112 (x y : Coh X 1) (z : Coh X 2) :
    cup X 2 2 (cup X 1 1 x y) z = cup X 1 3 x (cup X 1 2 y z) :=
  eq_of_heq (cup_assoc_cast X 1 1 2 x y z)

theorem cup_assoc_121 (x : Coh X 1) (y : Coh X 2) (z : Coh X 1) :
    cup X 3 1 (cup X 1 2 x y) z = cup X 1 3 x (cup X 2 1 y z) :=
  eq_of_heq (cup_assoc_cast X 1 2 1 x y z)

theorem cup_assoc_211 (x : Coh X 2) (y z : Coh X 1) :
    cup X 3 1 (cup X 2 1 x y) z = cup X 2 2 x (cup X 1 1 y z) :=
  eq_of_heq (cup_assoc_cast X 2 1 1 x y z)

/-- Two anticommuting degree-one classes anticommute in front of a third. -/
theorem cup_swap_12 {x y : Coh X 1} (hxy : cup X 1 1 y x = -cup X 1 1 x y) (z : Coh X 1) :
    cup X 1 2 y (cup X 1 1 x z) = -cup X 1 2 x (cup X 1 1 y z) := by
  rw [← cup_assoc_111, hxy, map_neg, LinearMap.neg_apply, cup_assoc_111]

theorem cup_sq_12 {x : Coh X 1} (hx : cup X 1 1 x x = 0) (z : Coh X 1) :
    cup X 1 2 x (cup X 1 1 x z) = 0 := by
  rw [← cup_assoc_111, hx, map_zero, LinearMap.zero_apply]

theorem cup_swap_13 {x y : Coh X 1} (hxy : cup X 1 1 y x = -cup X 1 1 x y) (z : Coh X 2) :
    cup X 1 3 y (cup X 1 2 x z) = -cup X 1 3 x (cup X 1 2 y z) := by
  rw [← cup_assoc_112, hxy, map_neg, LinearMap.neg_apply, cup_assoc_112]

theorem cup_sq_13 {x : Coh X 1} (hx : cup X 1 1 x x = 0) (z : Coh X 2) :
    cup X 1 3 x (cup X 1 2 x z) = 0 := by
  rw [← cup_assoc_112, hx, map_zero, LinearMap.zero_apply]

end Normalization

theorem cup_delta_gamma : cup (torus 4) 1 1 delta gamma = -cup (torus 4) 1 1 gamma delta :=
  characterClass_anticomm 4 _ _
theorem cup_delta_uClass : cup (torus 4) 1 1 delta uClass = -cup (torus 4) 1 1 uClass delta :=
  characterClass_anticomm 4 _ _
theorem cup_delta_wClass : cup (torus 4) 1 1 delta wClass = -cup (torus 4) 1 1 wClass delta :=
  characterClass_anticomm 4 _ _
theorem cup_uClass_gamma_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 uClass (cup (torus 4) 1 1 gamma z) = -cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 uClass z) :=
  cup_swap_12 _ cup_uClass_gamma z
theorem cup_uClass_gamma_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 uClass (cup (torus 4) 1 2 gamma z) = -cup (torus 4) 1 3 gamma (cup (torus 4) 1 2 uClass z) :=
  cup_swap_13 _ cup_uClass_gamma z
theorem cup_wClass_gamma_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 wClass (cup (torus 4) 1 1 gamma z) = -cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 wClass z) :=
  cup_swap_12 _ cup_wClass_gamma z
theorem cup_wClass_gamma_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 wClass (cup (torus 4) 1 2 gamma z) = -cup (torus 4) 1 3 gamma (cup (torus 4) 1 2 wClass z) :=
  cup_swap_13 _ cup_wClass_gamma z
theorem cup_wClass_uClass_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 wClass (cup (torus 4) 1 1 uClass z) = -cup (torus 4) 1 2 uClass (cup (torus 4) 1 1 wClass z) :=
  cup_swap_12 _ cup_wClass_uClass z
theorem cup_wClass_uClass_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 wClass (cup (torus 4) 1 2 uClass z) = -cup (torus 4) 1 3 uClass (cup (torus 4) 1 2 wClass z) :=
  cup_swap_13 _ cup_wClass_uClass z
theorem cup_delta_gamma_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 delta (cup (torus 4) 1 1 gamma z) = -cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 delta z) :=
  cup_swap_12 _ cup_delta_gamma z
theorem cup_delta_gamma_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 delta (cup (torus 4) 1 2 gamma z) = -cup (torus 4) 1 3 gamma (cup (torus 4) 1 2 delta z) :=
  cup_swap_13 _ cup_delta_gamma z
theorem cup_delta_uClass_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 delta (cup (torus 4) 1 1 uClass z) = -cup (torus 4) 1 2 uClass (cup (torus 4) 1 1 delta z) :=
  cup_swap_12 _ cup_delta_uClass z
theorem cup_delta_uClass_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 delta (cup (torus 4) 1 2 uClass z) = -cup (torus 4) 1 3 uClass (cup (torus 4) 1 2 delta z) :=
  cup_swap_13 _ cup_delta_uClass z
theorem cup_delta_wClass_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 delta (cup (torus 4) 1 1 wClass z) = -cup (torus 4) 1 2 wClass (cup (torus 4) 1 1 delta z) :=
  cup_swap_12 _ cup_delta_wClass z
theorem cup_delta_wClass_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 delta (cup (torus 4) 1 2 wClass z) = -cup (torus 4) 1 3 wClass (cup (torus 4) 1 2 delta z) :=
  cup_swap_13 _ cup_delta_wClass z
theorem cup_gamma_gamma_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 gamma (cup (torus 4) 1 1 gamma z) = 0 :=
  cup_sq_12 _ cup_gamma_gamma z
theorem cup_gamma_gamma_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 gamma (cup (torus 4) 1 2 gamma z) = 0 :=
  cup_sq_13 _ cup_gamma_gamma z
theorem cup_uClass_uClass_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 uClass (cup (torus 4) 1 1 uClass z) = 0 :=
  cup_sq_12 _ cup_uClass_uClass z
theorem cup_uClass_uClass_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 uClass (cup (torus 4) 1 2 uClass z) = 0 :=
  cup_sq_13 _ cup_uClass_uClass z
theorem cup_wClass_wClass_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 wClass (cup (torus 4) 1 1 wClass z) = 0 :=
  cup_sq_12 _ cup_wClass_wClass z
theorem cup_wClass_wClass_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 wClass (cup (torus 4) 1 2 wClass z) = 0 :=
  cup_sq_13 _ cup_wClass_wClass z
theorem cup_delta_delta_12 (z : Coh (torus 4) 1) :
    cup (torus 4) 1 2 delta (cup (torus 4) 1 1 delta z) = 0 :=
  cup_sq_12 _ cup_delta_delta z
theorem cup_delta_delta_13 (z : Coh (torus 4) 2) :
    cup (torus 4) 1 3 delta (cup (torus 4) 1 2 delta z) = 0 :=
  cup_sq_13 _ cup_delta_delta z

/-- The rewriting rules bringing a nested cup product of the coordinate classes to the sorted
right-nested normal form. -/
syntax "cup_normal" : tactic
macro_rules
  | `(tactic| cup_normal) => `(tactic| simp only [cup_assoc_111, cup_assoc_112, cup_assoc_121,
      cup_assoc_211, map_add, map_sub, map_neg, map_smul, map_zero, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_neg, neg_neg, smul_zero, neg_zero, cup_uClass_gamma, cup_wClass_gamma, cup_wClass_uClass, cup_delta_gamma, cup_delta_uClass, cup_delta_wClass, cup_gamma_gamma, cup_uClass_uClass, cup_wClass_wClass, cup_delta_delta, cup_uClass_gamma_12, cup_wClass_gamma_12, cup_wClass_uClass_12, cup_delta_gamma_12, cup_delta_uClass_12, cup_delta_wClass_12, cup_gamma_gamma_12, cup_uClass_uClass_12, cup_wClass_wClass_12, cup_delta_delta_12, cup_uClass_gamma_13, cup_wClass_gamma_13, cup_wClass_uClass_13, cup_delta_gamma_13, cup_delta_uClass_13, cup_delta_wClass_13, cup_gamma_gamma_13, cup_uClass_uClass_13, cup_wClass_wClass_13, cup_delta_delta_13])

/-! ## The marked pairing coefficients -/

/-- `(γ ∪ ηᵢ)² = 0`. -/
theorem gammaEta_square (i : Fin 2) :
    cup (torus 4) 2 2 (cup (torus 4) 1 1 gamma (eta i)) (cup (torus 4) 1 1 gamma (eta i)) = 0 := by
  fin_cases i <;> simp only [eta, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true, one_ne_zero,
    if_false] <;> cup_normal <;> module

/-- `(γ ∪ ηᵢ) ∪ q = 3 vol` resp. `2 vol`. -/
theorem gammaEta_q (i : Fin 2) :
    cup (torus 4) 2 2 (cup (torus 4) 1 1 gamma (eta i)) q =
      (if i = 0 then (3 : ℤ) else 2) • volume := by
  fin_cases i <;> simp only [eta, q, volume, h, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true,
    one_ne_zero, if_false] <;> cup_normal <;> module

/-- `q ∪ q = 12 vol`. -/
theorem q_square : cup (torus 4) 2 2 q q = (12 : ℤ) • volume := by
  simp only [q, volume, h]
  cup_normal
  module

/-- `γ ∪ h = 0`. -/
theorem gamma_h : cup (torus 4) 1 3 gamma h = 0 := by
  simp only [h]
  cup_normal

/-- `γ ∪ ζᵢ = -vol`. -/
theorem gamma_zeta (i : Fin 2) : cup (torus 4) 1 3 gamma (zeta i) = -volume := by
  fin_cases i <;> simp only [zeta, volume, h, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true,
    one_ne_zero, if_false] <;> cup_normal <;> module

/-- `ηᵢ ∪ h = -3 vol` resp. `-2 vol`. -/
theorem eta_h (i : Fin 2) :
    cup (torus 4) 1 3 (eta i) h = -(if i = 0 then (3 : ℤ) else 2) • volume := by
  fin_cases i <;> simp only [eta, volume, h, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true,
    one_ne_zero, if_false] <;> cup_normal <;> module

/-- `ηᵢ ∪ ζᵢ = 0`. -/
theorem eta_zeta (i : Fin 2) : cup (torus 4) 1 3 (eta i) (zeta i) = 0 := by
  fin_cases i <;> simp only [eta, zeta, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true,
    one_ne_zero, if_false] <;> cup_normal <;> module

/-! ## The cyclic action on `H*(T⁴)` -/

/-- The pullback along `ρᵢ(c)` on `Hʳ(T⁴)`. -/
def actionPullback (i : Fin 2) (r : ℕ) (c : Multiplicative (ZMod (order i))) :
    Coh (torus 4) r →ₗ[ℤ] Coh (torus 4) r :=
  pullback (TopCat.ofHom (⟨cyclicAction i c, (cyclicAction i c).continuous⟩)) r

/-- The invariants of the cyclic action on `Hʳ(T⁴)`: the kernel of `ρᵢ(gᵢ)^* - 1`. -/
def invariants (i : Fin 2) (r : ℕ) : Submodule ℤ (Coh (torus 4) r) :=
  LinearMap.ker (actionPullback i r (Multiplicative.ofAdd 1) - LinearMap.id)

/-- `ρᵢ([k])` is the affine map `x ↦ Aᵢᵏ x + (k/mᵢ) vᵢ`. -/
theorem cyclicAction_ofHom (i : Fin 2) (k : ℕ) :
    TopCat.ofHom (⟨cyclicAction i (Multiplicative.ofAdd (k : ZMod (order i))),
        (cyclicAction i (Multiplicative.ofAdd (k : ZMod (order i)))).continuous⟩ :
        C(torus 4, torus 4)) =
      affineTorusMap (matrix i ^ k) (fun j => (k : ℝ) / order i * (translation i j : ℝ)) := by
  ext x j
  change cyclicAction i (Multiplicative.ofAdd (k : ZMod (order i))) x j = _
  rw [cyclicAction_nat, affineTorusMap_apply]
  rfl

/-- The pullback along `ρᵢ([k])` is the pullback along the linear map `Aᵢᵏ`. -/
theorem actionPullback_ofAdd (i : Fin 2) (r : ℕ) (k : ℕ) :
    actionPullback i r (Multiplicative.ofAdd (k : ZMod (order i))) =
      pullback (torusMap (matrix i ^ k)) r := by
  rw [actionPullback, cyclicAction_ofHom, pullback_affine]

theorem actionPullback_generator (i : Fin 2) (r : ℕ) :
    actionPullback i r (Multiplicative.ofAdd 1) = pullback (torusMap (matrix i)) r := by
  have := actionPullback_ofAdd i r 1
  rwa [Nat.cast_one, pow_one] at this

theorem actionPullback_one (i : Fin 2) (r : ℕ) : actionPullback i r 1 = LinearMap.id := by
  have : TopCat.ofHom (⟨cyclicAction i 1, (cyclicAction i 1).continuous⟩ : C(torus 4, torus 4)) =
      𝟙 (torus 4) := by
    refine TopCat.ext fun x => ?_
    change cyclicAction i 1 x = x
    rw [map_one]
    rfl
  rw [actionPullback, this, pullback_id]

theorem actionPullback_mul (i : Fin 2) (r : ℕ) (c d : Multiplicative (ZMod (order i))) :
    actionPullback i r (c * d) = (actionPullback i r d).comp (actionPullback i r c) := by
  unfold actionPullback
  rw [← pullback_comp]
  congr 1
  refine TopCat.ext fun x => ?_
  change cyclicAction i (c * d) x = cyclicAction i c (cyclicAction i d x)
  rw [map_mul]
  rfl

/-- A class is invariant under the cyclic group as soon as it is invariant under the generator. -/
theorem invariants_iff (i : Fin 2) (r : ℕ) (x : Coh (torus 4) r) :
    x ∈ invariants i r ↔ ∀ c : Multiplicative (ZMod (order i)), actionPullback i r c x = x := by
  rw [invariants, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  refine ⟨fun hx c => ?_, fun hx => hx _⟩
  have : NeZero (order i) := ⟨(order_pos i).ne'⟩
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (Multiplicative.toAdd c)
  have hc : c = Multiplicative.ofAdd (1 : ZMod (order i)) ^ k := by
    rw [← ofAdd_nsmul, Nat.smul_one_eq_cast, hk, ofAdd_toAdd]
  rw [hc]
  clear hc hk
  induction k with
  | zero => rw [pow_zero, actionPullback_one, LinearMap.id_apply]
  | succ k ih => rw [pow_succ, actionPullback_mul, LinearMap.comp_apply, ih, hx]

theorem mem_invariants_iff (i : Fin 2) (r : ℕ) (x : Coh (torus 4) r) :
    x ∈ invariants i r ↔ pullback (torusMap (matrix i)) r x = x := by
  rw [invariants, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    actionPullback_generator]

/-! ## The pullback of the coordinate classes along `Aᵢ` -/

theorem characterClass_four (v : Fin 4 → ℤ) :
    characterClass 4 v = v 0 • gamma + v 1 • uClass + v 2 • wClass + v 3 • delta := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 +
      v 3 • Pi.single 3 1 := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]
  rfl

theorem pullback_gamma (i : Fin 2) : pullback (torusMap (matrix i)) 1 gamma = gamma := by
  conv_lhs => rw [gamma_eq, characterClass_natural, characterClass_four]
  fin_cases i <;> simp [matrix, Center.Native.A₁, Center.Native.A₂, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, gamma_eq]

theorem pullback_uClass (i : Fin 2) : pullback (torusMap (matrix i)) 1 uClass =
    if i = 0 then (6 : ℤ) • gamma + wClass else -wClass := by
  conv_lhs => rw [uClass_eq, characterClass_natural, characterClass_four]
  fin_cases i <;> simp [matrix, Center.Native.A₁, Center.Native.A₂, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

theorem pullback_wClass (i : Fin 2) : pullback (torusMap (matrix i)) 1 wClass =
    if i = 0 then -(6 : ℤ) • gamma - uClass - wClass else -(6 : ℤ) • gamma + uClass := by
  conv_lhs => rw [wClass_eq, characterClass_natural, characterClass_four]
  fin_cases i <;> simp [matrix, Center.Native.A₁, Center.Native.A₂, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  module

theorem pullback_delta (i : Fin 2) : pullback (torusMap (matrix i)) 1 delta =
    if i = 0 then -(2 : ℤ) • gamma + uClass + delta else (3 : ℤ) • gamma + wClass + delta := by
  conv_lhs => rw [delta_eq, characterClass_natural, characterClass_four]
  fin_cases i <;> simp [matrix, Center.Native.A₁, Center.Native.A₂, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

theorem pullback_cup_11 {X Y : TopCat.{0}} (f : X ⟶ Y) (a b : Coh Y 1) :
    pullback f 2 (cup Y 1 1 a b) = cup X 1 1 (pullback f 1 a) (pullback f 1 b) :=
  pullback_cup f 1 1 a b
theorem pullback_cup_12 {X Y : TopCat.{0}} (f : X ⟶ Y) (a : Coh Y 1) (b : Coh Y 2) :
    pullback f 3 (cup Y 1 2 a b) = cup X 1 2 (pullback f 1 a) (pullback f 2 b) :=
  pullback_cup f 1 2 a b
theorem pullback_cup_21 {X Y : TopCat.{0}} (f : X ⟶ Y) (a : Coh Y 2) (b : Coh Y 1) :
    pullback f 3 (cup Y 2 1 a b) = cup X 2 1 (pullback f 2 a) (pullback f 1 b) :=
  pullback_cup f 2 1 a b
theorem pullback_cup_31 {X Y : TopCat.{0}} (f : X ⟶ Y) (a : Coh Y 3) (b : Coh Y 1) :
    pullback f 4 (cup Y 3 1 a b) = cup X 3 1 (pullback f 3 a) (pullback f 1 b) :=
  pullback_cup f 3 1 a b

/-! ## The coordinate bases of `H*(T⁴)` and the matrices of `Aᵢ^*` -/

/-- The six coordinate planes of `T⁴` in the Pascal order. -/
def squareIndex : Fin 6 ≃ (Fin 2 ↪o Fin 4) := coordinateIndexEquiv 4 2

theorem squareIndex_val : ∀ (k : Fin 6) (a : Fin 2),
    squareIndex k a = ![![2,3],![1,3],![1,2],![0,3],![0,2],![0,1]] k a := by decide

/-- The basis `(w ∪ δ, u ∪ δ, u ∪ w, γ ∪ δ, γ ∪ w, γ ∪ u)` of `H²(T⁴)`. -/
def basisTwo4 : Module.Basis (Fin 6) ℤ (Coh (torus 4) 2) :=
  (coordinateCohomologyBasis 4 2).reindex squareIndex.symm

theorem basisTwo4_apply (j : Fin 6) : basisTwo4 j =
    ![cup (torus 4) 1 1 wClass delta, cup (torus 4) 1 1 uClass delta,
      cup (torus 4) 1 1 uClass wClass, cup (torus 4) 1 1 gamma delta,
      cup (torus 4) 1 1 gamma wClass, cup (torus 4) 1 1 gamma uClass] j := by
  rw [basisTwo4, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_two]
  fin_cases j <;> simp [squareIndex_val, gamma_eq, uClass_eq, wClass_eq, delta_eq]

/-- The matrix of `Aᵢ^*` on `H²(T⁴)`: the `2 × 2` minors of `Aᵢ`. -/
theorem actionTwo4 (i : Fin 2) :
    LinearMap.toMatrix basisTwo4 basisTwo4 (pullback (torusMap (matrix i)) 2) =
    if i = 0 then
      !![-1,1,0,0,0,0; -1,0,0,0,0,0; 1,-1,1,0,0,0; -6,6,0,1,0,0; -2,2,0,0,-1,1; -8,6,-6,1,-1,0]
    else !![0,-1,0,0,0,0; 1,0,0,0,0,0; 1,0,1,0,0,0; -6,0,0,1,0,0; -6,3,-6,1,0,-1; -3,0,0,0,1,0] := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisTwo4, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 4) 2 (gradedMarking 4 2 (exteriorPower.ιMulti ℤ 2 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

/-- The four coordinate hyperplanes of `T⁴` in the Pascal order. -/
def cubeIndex4 : Fin 4 ≃ (Fin 3 ↪o Fin 4) := coordinateIndexEquiv 4 3

theorem cubeIndex4_val : ∀ (k : Fin 4) (a : Fin 3),
    cubeIndex4 k a = ![![1,2,3],![0,2,3],![0,1,3],![0,1,2]] k a := by decide

/-- The basis `(u ∪ w ∪ δ, γ ∪ w ∪ δ, γ ∪ u ∪ δ, γ ∪ u ∪ w)` of `H³(T⁴)`. -/
def basisThree4 : Module.Basis (Fin 4) ℤ (Coh (torus 4) 3) :=
  (coordinateCohomologyBasis 4 3).reindex cubeIndex4.symm

theorem basisThree4_apply (j : Fin 4) : basisThree4 j =
    ![cup (torus 4) 2 1 (cup (torus 4) 1 1 uClass wClass) delta,
      cup (torus 4) 2 1 (cup (torus 4) 1 1 gamma wClass) delta,
      cup (torus 4) 2 1 (cup (torus 4) 1 1 gamma uClass) delta,
      cup (torus 4) 2 1 (cup (torus 4) 1 1 gamma uClass) wClass] j := by
  rw [basisThree4, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_three]
  fin_cases j <;> simp [cubeIndex4_val, gamma_eq, uClass_eq, wClass_eq, delta_eq]

/-- The matrix of `Aᵢ^*` on `H³(T⁴)`: the `3 × 3` minors of `Aᵢ`. -/
theorem actionThree4 (i : Fin 2) :
    LinearMap.toMatrix basisThree4 basisThree4 (pullback (torusMap (matrix i)) 3) =
    if i = 0 then !![1,0,0,0; 0,-1,1,0; -6,-1,0,0; -2,1,-1,1]
    else !![1,0,0,0; -6,0,-1,0; 0,1,0,0; 3,1,0,1] := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisThree4, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 4) 3 (gradedMarking 4 3 (exteriorPower.ιMulti ℤ 3 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

/-- The unique full coordinate tuple of `T⁴`. -/
def topIndex : Fin 1 ≃ (Fin 4 ↪o Fin 4) := coordinateIndexEquiv 4 4

theorem topIndex_val : ∀ (k : Fin 1) (a : Fin 4), topIndex k a = a := by decide

/-- The basis `(vol)` of `H⁴(T⁴)`. -/
def basisFour4 : Module.Basis (Fin 1) ℤ (Coh (torus 4) 4) :=
  (coordinateCohomologyBasis 4 4).reindex topIndex.symm

theorem basisFour4_apply (j : Fin 1) : basisFour4 j = volume := by
  rw [basisFour4, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_four]
  simp only [topIndex_val, ← gamma_eq, ← uClass_eq, ← wClass_eq, ← delta_eq, volume, h]
  cup_normal

/-- `Aᵢ` acts trivially on `H⁴(T⁴)`: `det Aᵢ = 1`. -/
theorem actionFour4 (i : Fin 2) :
    LinearMap.toMatrix basisFour4 basisFour4 (pullback (torusMap (matrix i)) 4) = 1 := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisFour4, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 4) 4 (gradedMarking 4 4 (exteriorPower.ιMulti ℤ 4 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

theorem pullback_four (i : Fin 2) (x : Coh (torus 4) 4) :
    pullback (torusMap (matrix i)) 4 x = x := by
  have := actionFour4 i
  rw [← LinearMap.toMatrix_one basisFour4] at this
  exact LinearMap.congr_fun ((LinearMap.toMatrix basisFour4 basisFour4).injective this) x

theorem exists_smul_volume (x : Coh (torus 4) 4) : ∃ a : ℤ, x = a • volume := by
  refine ⟨basisFour4.repr x 0, ?_⟩
  conv_lhs => rw [← basisFour4.sum_repr x]
  simp [basisFour4_apply]

/-- The unique empty coordinate tuple of `T⁴`. -/
def pointIndex4 : Fin 1 ≃ (Fin 0 ↪o Fin 4) := coordinateIndexEquiv 4 0

/-- The basis `(1)` of `H⁰(T⁴)`. -/
def basisZero4 : Module.Basis (Fin 1) ℤ (Coh (torus 4) 0) :=
  (coordinateCohomologyBasis 4 0).reindex pointIndex4.symm

theorem basisZero4_apply (j : Fin 1) : basisZero4 j = GradedMonoid.GOne.one := by
  rw [basisZero4, Module.Basis.reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_apply,
    orderedCup_zero]
  rfl

theorem actionZero4 (i : Fin 2) :
    LinearMap.toMatrix basisZero4 basisZero4 (pullback (torusMap (matrix i)) 0) = 1 := by
  ext i' j
  rw [LinearMap.toMatrix_apply, basisZero4, Module.Basis.reindex_apply,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm, coordinateCohomologyBasis_repr,
    coordinateCohomologyBasis_apply, orderedCup_natural]
  change evaluation (torus 4) 0 (gradedMarking 4 0 (exteriorPower.ιMulti ℤ 0 _)) _ = _
  rw [determinant_period]
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide

theorem pullback_zero (i : Fin 2) (x : Coh (torus 4) 0) :
    pullback (torusMap (matrix i)) 0 x = x := by
  have := actionZero4 i
  rw [← LinearMap.toMatrix_one basisZero4] at this
  exact LinearMap.congr_fun ((LinearMap.toMatrix basisZero4 basisZero4).injective this) x

theorem exists_smul_one (x : Coh (torus 4) 0) :
    ∃ a : ℤ, x = a • (GradedMonoid.GOne.one : Coh (torus 4) 0) := by
  refine ⟨basisZero4.repr x 0, ?_⟩
  conv_lhs => rw [← basisZero4.sum_repr x]
  simp [basisZero4_apply]

/-! ## The invariant classes generate the invariants -/

theorem invariants_one (i : Fin 2) (x : Coh (torus 4) 1)
    (hx : pullback (torusMap (matrix i)) 1 x = x) : ∃ a b : ℤ, x = a • gamma + b • eta i := by
  obtain ⟨v, rfl⟩ := (characterClassEquiv 4).surjective x
  rw [characterClassEquiv_apply, characterClass_natural] at hx
  have hv := (characterClassEquiv 4).injective hx
  fin_cases i
  · refine ⟨v 0, v 2, ?_⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [matrix, Center.Native.A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    rw [characterClassEquiv_apply, characterClass_four]
    simp only [eta, Fin.zero_eta, Fin.isValue, if_true]
    rw [show v 1 = 2 * v 2 by omega, show v 3 = 3 * v 2 by omega]
    module
  · refine ⟨v 0, v 2, ?_⟩
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    have h3 := congrFun hv 3
    simp [matrix, Center.Native.A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    rw [characterClassEquiv_apply, characterClass_four]
    simp only [eta, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    rw [show v 1 = v 2 by omega, show v 3 = 2 * v 2 by omega]
    module

theorem invariants_two (i : Fin 2) (x : Coh (torus 4) 2)
    (hx : pullback (torusMap (matrix i)) 2 x = x) :
    ∃ a b : ℤ, x = a • cup (torus 4) 1 1 gamma (eta i) + b • q := by
  have hM := LinearMap.toMatrix_mulVec_repr basisTwo4 basisTwo4 (pullback (torusMap (matrix i)) 2) x
  rw [hx, actionTwo4] at hM
  have hsum := basisTwo4.sum_repr x
  set c : Fin 6 → ℤ := ⇑(basisTwo4.repr x) with hc
  clear_value c
  have h0 := congrFun hM 0
  have h1 := congrFun hM 1
  have h2 := congrFun hM 2
  have h3 := congrFun hM 3
  have h4 := congrFun hM 4
  have h5 := congrFun hM 5
  rw [← hsum]
  simp only [Fin.sum_univ_six, basisTwo4_apply, Matrix.cons_val]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
    refine ⟨c 4, c 2, ?_⟩
    rw [show c 0 = 0 by omega, show c 1 = 0 by omega, show c 3 = 6 * c 2 + 3 * c 4 by omega,
      show c 5 = 2 * c 4 by omega]
    simp only [eta, q, Fin.zero_eta, Fin.isValue, if_true]
    cup_normal
    module
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5
    refine ⟨c 4, c 2, ?_⟩
    rw [show c 0 = 0 by omega, show c 1 = 0 by omega, show c 3 = 6 * c 2 + 2 * c 4 by omega,
      show c 5 = c 4 by omega]
    simp only [eta, q, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    cup_normal
    module

theorem invariants_three (i : Fin 2) (x : Coh (torus 4) 3)
    (hx : pullback (torusMap (matrix i)) 3 x = x) :
    ∃ a b : ℤ, x = a • h + b • zeta i := by
  have hM := LinearMap.toMatrix_mulVec_repr basisThree4 basisThree4
    (pullback (torusMap (matrix i)) 3) x
  rw [hx, actionThree4] at hM
  have hsum := basisThree4.sum_repr x
  set c : Fin 4 → ℤ := ⇑(basisThree4.repr x) with hc
  clear_value c
  have h0 := congrFun hM 0
  have h1 := congrFun hM 1
  have h2 := congrFun hM 2
  have h3 := congrFun hM 3
  rw [← hsum]
  simp only [Fin.sum_univ_four, basisThree4_apply, Matrix.cons_val]
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    refine ⟨c 3, -c 0, ?_⟩
    rw [show c 1 = -2 * c 0 by omega, show c 2 = -4 * c 0 by omega]
    simp only [zeta, h, Fin.zero_eta, Fin.isValue, if_true]
    cup_normal
    module
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
    refine ⟨c 3, -c 0, ?_⟩
    rw [show c 1 = -3 * c 0 by omega, show c 2 = -3 * c 0 by omega]
    simp only [zeta, h, Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    cup_normal
    module

/-! ## The invariant classes are invariant and independent -/

theorem eta_mem (i : Fin 2) : eta i ∈ invariants i 1 := by
  rw [mem_invariants_iff]
  fin_cases i <;> simp only [eta, Fin.zero_eta, Fin.mk_one, Fin.isValue, if_true, one_ne_zero,
    if_false, map_add, map_smul, pullback_uClass, pullback_wClass, pullback_delta] <;> module

theorem gamma_mem (i : Fin 2) : gamma ∈ invariants i 1 := by
  rw [mem_invariants_iff, pullback_gamma]

theorem gammaEta_mem (i : Fin 2) : cup (torus 4) 1 1 gamma (eta i) ∈ invariants i 2 := by
  rw [mem_invariants_iff, pullback_cup_11, pullback_gamma, (mem_invariants_iff _ _ _).mp (eta_mem i)]

theorem q_mem (i : Fin 2) : q ∈ invariants i 2 := by
  rw [mem_invariants_iff]
  fin_cases i <;> simp only [q, map_add, map_smul, pullback_cup_11, pullback_gamma,
    pullback_uClass, pullback_wClass, pullback_delta, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    if_true, one_ne_zero, if_false] <;> cup_normal <;> module

theorem h_mem (i : Fin 2) : h ∈ invariants i 3 := by
  rw [mem_invariants_iff]
  fin_cases i <;> simp only [h, pullback_cup_12, pullback_cup_11, pullback_gamma,
    pullback_uClass, pullback_wClass, Fin.zero_eta, Fin.mk_one, Fin.isValue,
    if_true, one_ne_zero, if_false] <;> cup_normal <;> module

theorem zeta_mem (i : Fin 2) : zeta i ∈ invariants i 3 := by
  rw [mem_invariants_iff]
  fin_cases i <;> simp only [zeta, map_add, map_neg, map_smul, pullback_cup_21, pullback_cup_11,
    pullback_gamma, pullback_uClass, pullback_wClass, pullback_delta, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, if_true, one_ne_zero, if_false] <;> cup_normal <;> module

theorem volume_mem (i : Fin 2) : volume ∈ invariants i 4 := by
  rw [mem_invariants_iff, pullback_four]

theorem one_mem (i : Fin 2) : (GradedMonoid.GOne.one : Coh (torus 4) 0) ∈ invariants i 0 := by
  rw [mem_invariants_iff, pullback_zero]

theorem gammaEta_basisTwo4 (i : Fin 2) : cup (torus 4) 1 1 gamma (eta i) =
    (if i = 0 then (2 : ℤ) else 1) • basisTwo4 5 + basisTwo4 4 +
      (if i = 0 then (3 : ℤ) else 2) • basisTwo4 3 := by
  fin_cases i <;> simp only [basisTwo4_apply, Matrix.cons_val, eta, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, if_true, one_ne_zero, if_false] <;> cup_normal
  module

theorem q_basisTwo4 : q = basisTwo4 2 + (6 : ℤ) • basisTwo4 3 := by
  simp only [basisTwo4_apply, Matrix.cons_val, q]

theorem h_basisThree4 : h = basisThree4 3 := by
  simp only [basisThree4_apply, Matrix.cons_val, h]
  cup_normal

theorem zeta_basisThree4 (i : Fin 2) : zeta i = -basisThree4 0 +
    (if i = 0 then (2 : ℤ) else 3) • basisThree4 1 + (if i = 0 then (4 : ℤ) else 3) • basisThree4 2 := by
  fin_cases i <;> simp only [basisThree4_apply, Matrix.cons_val, zeta, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, if_true, one_ne_zero, if_false]

theorem gammaEta_q_independent (i : Fin 2) (a b : ℤ)
    (hab : a • cup (torus 4) 1 1 gamma (eta i) + b • q = 0) : a = 0 ∧ b = 0 := by
  rw [gammaEta_basisTwo4, q_basisTwo4] at hab
  have h2 := congrArg (fun y => basisTwo4.repr y 2) hab
  have h4 := congrArg (fun y => basisTwo4.repr y 4) hab
  fin_cases i <;> simp [Module.Basis.repr_self] at h2 h4 <;> exact ⟨by omega, by omega⟩

theorem h_zeta_independent (i : Fin 2) (a b : ℤ) (hab : a • h + b • zeta i = 0) :
    a = 0 ∧ b = 0 := by
  rw [h_basisThree4, zeta_basisThree4] at hab
  have h0 := congrArg (fun y => basisThree4.repr y 0) hab
  have h3 := congrArg (fun y => basisThree4.repr y 3) hab
  fin_cases i <;> simp [Module.Basis.repr_self] at h0 h3 <;> exact ⟨by omega, by omega⟩

theorem gamma_eta_independent (i : Fin 2) (a b : ℤ) (hab : a • gamma + b • eta i = 0) :
    a = 0 ∧ b = 0 := by
  have key : a • gamma + b • eta i = characterClass 4
      (a • Pi.single 0 1 + b • (if i = 0 then ![0, 2, 1, 3] else ![0, 1, 1, 2])) := by
    simp only [map_add, map_smul]
    rw [← gamma_eq]
    fin_cases i <;> simp [characterClass_four, eta]
  rw [key] at hab
  have hv := (characterClassEquiv 4).map_eq_zero_iff.mp hab
  have h0 := congrFun hv 0
  have h2 := congrFun hv 2
  fin_cases i <;> simp at h0 h2 <;> omega

theorem volume_independent (a : ℤ) (ha : a • volume = 0) : a = 0 := by
  rw [← basisFour4_apply 0] at ha
  have := congrArg (fun y => basisFour4.repr y 0) ha
  simpa [Module.Basis.repr_self] using this

theorem one_independent (a : ℤ) (ha : a • (GradedMonoid.GOne.one : Coh (torus 4) 0) = 0) :
    a = 0 := by
  rw [← basisZero4_apply 0] at ha
  have := congrArg (fun y => basisZero4.repr y 0) ha
  simpa [Module.Basis.repr_self] using this

/-! ## The invariant bases -/

/-- `(a, b) ↦ a • v₁ + b • v₂`. -/
def pairMap {r : ℕ} (v₁ v₂ : Coh (torus 4) r) : (Fin 2 → ℤ) →ₗ[ℤ] Coh (torus 4) r :=
  (LinearMap.proj 0).smulRight v₁ + (LinearMap.proj 1).smulRight v₂

theorem pairMap_apply {r : ℕ} (v₁ v₂ : Coh (torus 4) r) (x : Fin 2 → ℤ) :
    pairMap v₁ v₂ x = x 0 • v₁ + x 1 • v₂ := rfl

/-- The identification of the invariants with `ℤ²` through two invariant classes that generate
them and are independent. -/
def pairEquiv (i : Fin 2) (r : ℕ) (v₁ v₂ : Coh (torus 4) r) (h₁ : v₁ ∈ invariants i r)
    (h₂ : v₂ ∈ invariants i r) (hspan : ∀ x ∈ invariants i r, ∃ a b : ℤ, x = a • v₁ + b • v₂)
    (hind : ∀ a b : ℤ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0) :
    (Fin 2 → ℤ) ≃ₗ[ℤ] invariants i r :=
  LinearEquiv.ofBijective ((pairMap v₁ v₂).codRestrict (invariants i r) fun x => by
      rw [pairMap_apply]; exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂))
    ⟨fun x y hxy => by
      have hv := congrArg Subtype.val hxy
      simp only [LinearMap.codRestrict_apply, pairMap_apply] at hv
      have hh := hind (x 0 - y 0) (x 1 - y 1) (by
        rw [sub_smul, sub_smul, sub_add_sub_comm, hv, sub_self])
      ext j; fin_cases j <;> simp <;> omega,
     fun ⟨x, hx⟩ => by
      obtain ⟨a, b, rfl⟩ := hspan x hx
      exact ⟨![a, b], Subtype.ext (by simp [LinearMap.codRestrict_apply, pairMap_apply])⟩⟩

theorem pairEquiv_single (i : Fin 2) (r : ℕ) (v₁ v₂ : Coh (torus 4) r) (h₁ h₂ hspan hind)
    (j : Fin 2) :
    ((pairEquiv i r v₁ v₂ h₁ h₂ hspan hind (Pi.single j 1) : invariants i r) : Coh (torus 4) r) =
      ![v₁, v₂] j := by
  change pairMap v₁ v₂ (Pi.single j 1) = _
  rw [pairMap_apply]
  fin_cases j <;> simp

/-- `a ↦ a • v`. -/
def singleMap {r : ℕ} (v : Coh (torus 4) r) : (Fin 1 → ℤ) →ₗ[ℤ] Coh (torus 4) r :=
  (LinearMap.proj 0).smulRight v

theorem singleMap_apply {r : ℕ} (v : Coh (torus 4) r) (x : Fin 1 → ℤ) :
    singleMap v x = x 0 • v := rfl

/-- The identification of the invariants with `ℤ` through one invariant class that generates them
and is not torsion. -/
def singleEquiv (i : Fin 2) (r : ℕ) (v : Coh (torus 4) r) (h₁ : v ∈ invariants i r)
    (hspan : ∀ x ∈ invariants i r, ∃ a : ℤ, x = a • v) (hind : ∀ a : ℤ, a • v = 0 → a = 0) :
    (Fin 1 → ℤ) ≃ₗ[ℤ] invariants i r :=
  LinearEquiv.ofBijective ((singleMap v).codRestrict (invariants i r) fun x => by
      rw [singleMap_apply]; exact Submodule.smul_mem _ _ h₁)
    ⟨fun x y hxy => by
      have hv := congrArg Subtype.val hxy
      simp only [LinearMap.codRestrict_apply, singleMap_apply] at hv
      have hh := hind (x 0 - y 0) (by rw [sub_smul, hv, sub_self])
      ext j; fin_cases j; simp; omega,
     fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := hspan x hx
      exact ⟨![a], Subtype.ext (by simp [LinearMap.codRestrict_apply, singleMap_apply])⟩⟩

theorem singleEquiv_single (i : Fin 2) (r : ℕ) (v : Coh (torus 4) r) (h₁ hspan hind) (j : Fin 1) :
    ((singleEquiv i r v h₁ hspan hind (Pi.single j 1) : invariants i r) : Coh (torus 4) r) =
      ![v] j := by
  change singleMap v (Pi.single j 1) = _
  rw [singleMap_apply]
  fin_cases j; simp

/-- The invariants of `H⁰(T⁴)` are `ℤ · 1`. -/
def invariantBasis0 (i : Fin 2) : (Fin 1 → ℤ) ≃ₗ[ℤ] invariants i 0 :=
  singleEquiv i 0 GradedMonoid.GOne.one (one_mem i) (fun x _ => exists_smul_one x)
    one_independent

theorem invariantBasis0_single (i : Fin 2) (j : Fin 1) :
    ((invariantBasis0 i (Pi.single j 1)) : Coh (torus 4) 0) = ![GradedMonoid.GOne.one] j :=
  singleEquiv_single _ _ _ _ _ _ j

/-- The invariants of `H¹(T⁴)` are `ℤγ ⊕ ℤηᵢ`. -/
def invariantBasis1 (i : Fin 2) : (Fin 2 → ℤ) ≃ₗ[ℤ] invariants i 1 :=
  pairEquiv i 1 gamma (eta i) (gamma_mem i) (eta_mem i)
    (fun x hx => invariants_one i x ((mem_invariants_iff _ _ _).mp hx))
    (gamma_eta_independent i)

theorem invariantBasis1_single (i : Fin 2) (j : Fin 2) :
    ((invariantBasis1 i (Pi.single j 1)) : Coh (torus 4) 1) = ![gamma, eta i] j :=
  pairEquiv_single _ _ _ _ _ _ _ _ j

/-- The invariants of `H²(T⁴)` are `ℤ(γ ∪ ηᵢ) ⊕ ℤq`. -/
def invariantBasis2 (i : Fin 2) : (Fin 2 → ℤ) ≃ₗ[ℤ] invariants i 2 :=
  pairEquiv i 2 (cup (torus 4) 1 1 gamma (eta i)) q (gammaEta_mem i) (q_mem i)
    (fun x hx => invariants_two i x ((mem_invariants_iff _ _ _).mp hx))
    (gammaEta_q_independent i)

theorem invariantBasis2_single (i : Fin 2) (j : Fin 2) :
    ((invariantBasis2 i (Pi.single j 1)) : Coh (torus 4) 2) =
      ![cup (torus 4) 1 1 gamma (eta i), q] j :=
  pairEquiv_single _ _ _ _ _ _ _ _ j

/-- The invariants of `H³(T⁴)` are `ℤh ⊕ ℤζᵢ`. -/
def invariantBasis3 (i : Fin 2) : (Fin 2 → ℤ) ≃ₗ[ℤ] invariants i 3 :=
  pairEquiv i 3 h (zeta i) (h_mem i) (zeta_mem i)
    (fun x hx => invariants_three i x ((mem_invariants_iff _ _ _).mp hx))
    (h_zeta_independent i)

theorem invariantBasis3_single (i : Fin 2) (j : Fin 2) :
    ((invariantBasis3 i (Pi.single j 1)) : Coh (torus 4) 3) = ![h, zeta i] j :=
  pairEquiv_single _ _ _ _ _ _ _ _ j

/-- The invariants of `H⁴(T⁴)` are `ℤ · vol`. -/
def invariantBasis4 (i : Fin 2) : (Fin 1 → ℤ) ≃ₗ[ℤ] invariants i 4 :=
  singleEquiv i 4 volume (volume_mem i) (fun x _ => exists_smul_volume x) volume_independent

theorem invariantBasis4_single (i : Fin 2) (j : Fin 1) :
    ((invariantBasis4 i (Pi.single j 1)) : Coh (torus 4) 4) = ![volume] j :=
  singleEquiv_single _ _ _ _ _ _ j

/-! ## The pullback along the orbit map -/

/-- The pullback along the orbit map `πᵢ : T → Sᵢ`. -/
def coverPullback (i : Fin 2) (r : ℕ) : Coh (TopCat.of (Space i)) r →ₗ[ℤ] Coh (torus 4) r :=
  pullback (TopCat.ofHom (orbitMap i)) r

/-- The orbit map is constant on the orbits of the cyclic action. -/
theorem orbitMap_cyclicAction (i : Fin 2) (c : Multiplicative (ZMod (order i)))
    (x : Center.Native.Torus 4) : orbitMap i (cyclicAction i c x) = orbitMap i x :=
  Quotient.sound ⟨c, rfl⟩

/-- The image of the pullback along the orbit map is invariant under the cyclic action. -/
theorem coverPullback_invariant (i : Fin 2) (r : ℕ) (c : Multiplicative (ZMod (order i)))
    (x : Coh (TopCat.of (Space i)) r) :
    actionPullback i r c (coverPullback i r x) = coverPullback i r x := by
  have h : TopCat.ofHom (⟨cyclicAction i c, (cyclicAction i c).continuous⟩ : C(torus 4, torus 4)) ≫
      TopCat.ofHom (orbitMap i) = TopCat.ofHom (orbitMap i) :=
    TopCat.ext fun y => orbitMap_cyclicAction i c y
  rw [actionPullback, coverPullback, ← LinearMap.comp_apply, ← pullback_comp, h]

/-! ## The image of the pullback in degree one

Through the homeomorphism `Sᵢ ≃ T/⟨gᵢ⟩` the orbit map is the projection of the affine cyclic
quotient, so the image of `πᵢ^*` on `H¹` consists of the character classes of the lattice
functionals invariant under `Aᵢ` and divisible by `mᵢ` on `vᵢ`; these are `ℤ (mᵢ γ) ⊕ ℤ ηᵢ`. -/

/-- The orbit map is the projection `T → T/⟨gᵢ⟩` followed by the homeomorphism `T/⟨gᵢ⟩ ≃ Sᵢ`. -/
theorem orbitMap_eq_projection (i : Fin 2) :
    TopCat.ofHom (orbitMap i) = TopCat.ofHom (AffineCyclicQuotient.projection (MappingTori.datum i)) ≫
      TopCat.ofHom ⟨(MappingTori.quotientEquiv i).symm, (MappingTori.quotientEquiv i).symm.continuous⟩ :=
  TopCat.ext fun y => ((MappingTori.quotientEquiv i).symm_apply_apply (orbitMap i y)).symm

/-- The pullback along the homeomorphism `T/⟨gᵢ⟩ ≃ Sᵢ` is onto. -/
theorem pullback_quotientEquiv_surjective (i : Fin 2) (r : ℕ) :
    Function.Surjective (pullback (TopCat.ofHom ⟨(MappingTori.quotientEquiv i).symm,
      (MappingTori.quotientEquiv i).symm.continuous⟩) r) := by
  intro y
  refine ⟨pullback (TopCat.ofHom ⟨MappingTori.quotientEquiv i,
    (MappingTori.quotientEquiv i).continuous⟩) r y, ?_⟩
  rw [← LinearMap.comp_apply, ← pullback_comp]
  have h : TopCat.ofHom ⟨(MappingTori.quotientEquiv i).symm,
      (MappingTori.quotientEquiv i).symm.continuous⟩ ≫
      TopCat.ofHom ⟨MappingTori.quotientEquiv i, (MappingTori.quotientEquiv i).continuous⟩ =
      𝟙 (TopCat.of (AffineCyclicQuotient.QuotientSpace (MappingTori.datum i))) :=
    TopCat.ext fun z => (MappingTori.quotientEquiv i).apply_symm_apply z
  rw [h, pullback_id, LinearMap.id_apply]

/-- The image of `πᵢ^*` is the image of the pullback along the projection `T → T/⟨gᵢ⟩`. -/
theorem range_coverPullback (i : Fin 2) (r : ℕ) :
    LinearMap.range (coverPullback i r) =
      LinearMap.range (pullback (TopCat.ofHom (AffineCyclicQuotient.projection (MappingTori.datum i))) r) := by
  rw [coverPullback, orbitMap_eq_projection, pullback_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.mpr (pullback_quotientEquiv_surjective i r), Submodule.map_top]

theorem evaluation_gamma_torusH1 (w : Center.Native.Λ) :
    evaluation (torus 4) 1 gamma (torusH1 4 w) = w 0 := by
  rw [gamma_eq, characterClass_torusH1]
  simp [Pi.single_apply]

theorem evaluation_eta_torusH1 (i : Fin 2) (w : Center.Native.Λ) :
    evaluation (torus 4) 1 (eta i) (torusH1 4 w) = etaLattice i w := by
  rw [etaLattice_apply]
  fin_cases i <;> simp [eta, uClass_eq, wClass_eq, delta_eq, characterClass_torusH1, Pi.single_apply]

/-- `ηᵢ` is invariant under `Aᵢ`. -/
theorem etaLattice_mulVec (i : Fin 2) (x : Center.Native.Λ) :
    etaLattice i ((matrix i).mulVec x) = etaLattice i x := by
  have hmem : (matrix i - 1).mulVec x ∈ LinearMap.ker (Center.Native.γ.prod (etaLattice i)) := by
    rw [kernel_character_pair]
    exact ⟨x, Matrix.toLin'_apply _ _⟩
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero, Matrix.sub_mulVec,
    Matrix.one_mulVec] at hmem
  have h2 : etaLattice i ((matrix i).mulVec x - x) = 0 := hmem.2
  rw [map_sub, sub_eq_zero] at h2
  exact h2

/-- The character class of an `Aᵢ`-invariant lattice functional is invariant under `Aᵢ^*`. -/
theorem characterClass_latticeVector_invariant (i : Fin 2) (ξ : Center.Native.Λ →ₗ[ℤ] ℤ)
    (hA : ∀ lam, ξ ((matrix i).mulVec lam) = ξ lam) :
    pullback (torusMap (matrix i)) 1 (characterClass 4 (AffineCyclicQuotient.latticeVector ξ)) =
      characterClass 4 (AffineCyclicQuotient.latticeVector ξ) := by
  rw [characterClass_natural]
  congr 1
  funext j
  rw [AffineCyclicQuotient.latticeVector_apply, ← hA, Matrix.mulVec_single_one,
    ← AffineCyclicQuotient.latticeVector_dot, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem eta_eq_latticeVector (i : Fin 2) :
    eta i = characterClass 4 (AffineCyclicQuotient.latticeVector (etaLattice i)) := by
  rw [characterClass_four]
  simp only [AffineCyclicQuotient.latticeVector_apply, etaLattice_apply]
  fin_cases i <;> simp [eta]

/-- **The image of `πᵢ^*` on `H¹`** is `ℤ (mᵢ γ) ⊕ ℤ ηᵢ`. -/
theorem image_one (i : Fin 2) : LinearMap.range (coverPullback i 1) =
    Submodule.span ℤ ({(order i : ℤ) • gamma,eta i} : Set (Coh (torus 4) 1)) := by
  rw [range_coverPullback]
  apply le_antisymm
  · intro x hx
    rw [AffineCyclicQuotient.mem_range_pullback_projection_iff] at hx
    obtain ⟨ξ, hA, hv, rfl⟩ := hx
    obtain ⟨a, b, hab⟩ := invariants_one i _ (characterClass_latticeVector_invariant i ξ hA)
    have hval : ξ (translation i) = a * sign i := by
      have h := characterClass_torusH1 4 (AffineCyclicQuotient.latticeVector ξ) (translation i)
      rw [AffineCyclicQuotient.latticeVector_dot, hab, map_add, map_smul, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, evaluation_gamma_torusH1,
        evaluation_eta_torusH1, MappingTori.etaLattice_translation, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero] at h
      rw [← h]
      exact congrArg _ (translation_character i)
    have hdvd : (order i : ℤ) ∣ a := by
      have h : (order i : ℤ) ∣ a * sign i := hval ▸ hv
      rcases sign_eq i with hs | hs
      · rwa [hs, mul_one] at h
      · rwa [hs, mul_neg_one, Int.dvd_neg] at h
    obtain ⟨k, hk⟩ := hdvd
    rw [hab, hk, mul_comm, mul_smul]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · rw [SetLike.mem_coe, AffineCyclicQuotient.mem_range_pullback_projection_iff]
      refine ⟨(order i : ℤ) • Center.Native.γ, fun lam => ?_, ?_, ?_⟩
      · show (order i : ℤ) • Center.Native.γ ((matrix i).mulVec lam) = _
        rw [invariant_character]
        rfl
      · exact Dvd.intro _ rfl
      · have h : AffineCyclicQuotient.latticeVector ((order i : ℤ) • Center.Native.γ) =
            (order i : ℤ) • Pi.single 0 1 := by
          funext j
          simp [AffineCyclicQuotient.latticeVector_apply, Center.Native.γ, Pi.single_apply, eq_comm]
        rw [h, map_smul, gamma_eq]
    · rw [SetLike.mem_coe, AffineCyclicQuotient.mem_range_pullback_projection_iff]
      refine ⟨etaLattice i, etaLattice_mulVec i, ?_, eta_eq_latticeVector i⟩
      show (order i : ℤ) ∣ etaLattice i (translation i)
      rw [MappingTori.etaLattice_translation]
      exact dvd_zero _

/-- **The image of `πᵢ^*` meets the line `ℤ γ` in `ℤ (mᵢ γ)`.** -/
theorem line_intersection_N14d (i : Fin 2) :
    LinearMap.range (coverPullback i 1) ⊓ Submodule.span ℤ ({gamma} : Set (Coh (torus 4) 1)) =
      Submodule.span ℤ ({(order i : ℤ) • gamma} : Set (Coh (torus 4) 1)) := by
  rw [image_one]
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_inf, Submodule.mem_span_pair, Submodule.mem_span_singleton] at hx
    obtain ⟨⟨a, b, rfl⟩, k, hk⟩ := hx
    have h := congrArg (fun y => evaluation (torus 4) 1 y (torusH1 4 (Pi.single 1 1))) hk
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      evaluation_gamma_torusH1, evaluation_eta_torusH1, etaLattice_apply, Pi.single_apply,
      smul_eq_mul] at h
    have hb : b = 0 := by
      fin_cases i <;> simp at h <;> omega
    rw [hb, zero_smul, add_zero]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_inf]
    exact ⟨Submodule.subset_span (Set.mem_insert _ _),
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

end Center.Native.FinitePoint.Cohomology
