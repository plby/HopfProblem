/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.AlgebraicTopology.SingularCochains.TorusCup
import Lib.AlgebraicTopology.SingularCochains.TorusExterior

/-!
# Cup products of period classes and the exterior cohomology of the product torus

For period characters `x₁, …, x_b : Hom(ℤʳ, ℤ)` the ordered cup product
`x₁♯ ⌣ ⋯ ⌣ x_b♯ ∈ Hᵇ((S¹)ʳ; ℤ)` of their period classes (the unit class for `b = 0`) defines the
isomorphism `Φ : ⋀ᵇ Hom(ℤʳ, ℤ) ≅ Hᵇ((S¹)ʳ; ℤ)`, `x₁ ∧ ⋯ ∧ x_b ↦ x₁♯ ⌣ ⋯ ⌣ x_b♯`, which is
multiplicative and natural for integer matrices (Hatcher, Example 3.16).  It is the coordinate
exterior marking `⋀ᵇ ℤʳ ≅ Hᵇ(Tʳ; ℤ)` of `SingularIntegralCohomology.gradedMarking` read through
the identification `Hom(ℤʳ, ℤ) ≅ ℤʳ`, `x ↦ (x eⱼ)ⱼ`: the period class of `x` is the character
class of `(x eⱼ)ⱼ`, since both have the periods of `x` on the period loops.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
universe u v w

namespace PeriodTorusHigherHomology

open SingularIntegralCohomology

/-- The coordinates `x ↦ (x eⱼ)ⱼ` of a period character. -/
private abbrev dualVector (r : ℕ) : Module.Dual ℤ (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
  (Pi.basisFun ℤ (Fin r)).dualBasis.equivFun

private theorem dualVector_apply (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) (j : Fin r) :
    dualVector r x j = x (Pi.single j 1) := by
  simp [dualVector, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]

private theorem sum_dualVector (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) (v : Fin r → ℤ) :
    ∑ j, dualVector r x j * v j = x v := by
  conv_rhs => rw [pi_eq_sum_univ v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualVector_apply, map_smul, smul_eq_mul, mul_comm]
  congr 2
  funext i
  simp [Pi.single_apply, eq_comm]

/-- The period class of `x` is the character class of its coordinate vector. -/
private theorem periodClass_eq_characterClass (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) :
    periodClass r x = characterClass r (dualVector r x) := by
  refine (periodClass_unique r x _ fun v => ?_).symm
  have h := characterClass_period r (dualVector r x) v
  rw [sum_dualVector] at h
  refine Eq.trans (congrArg (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
    (AlgebraicTopology.SingularCochains.chains (ProductTorus r)) 0 (characterClass r (dualVector r x)))
      (coordinateH1_apply r v).symm) ?_
  exact (evaluation_eq_localUCT (torus r) 0 _ _).symm.trans h

/-- Cup products with the degree written as `1 + b` or as `b + 1` have the same total image. -/
private theorem of_cupProduct_one (r b m : ℕ) (h : 1 + b = m)
    (x : Coh (torus r) 1) (y : Coh (torus r) b) :
    DirectSum.of (fun k => Coh (torus r) k) m (SingularCapProduct.cupProduct _ 1 b m h x y) =
      DirectSum.of (fun k => Coh (torus r) k) 1 x * DirectSum.of (fun k => Coh (torus r) k) b y := by
  subst h
  rw [DirectSum.of_mul_of]
  rfl

/-- The ordered cup product `x₁♯ ⌣ ⋯ ⌣ x_b♯` of the period classes; the unit class for
`b = 0`. -/
def periodCup (r b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ)) : AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b :=
  match b, v with
  | 0, _ => unitClass (torus r)
  | b + 1, v => SingularCapProduct.cupProduct (_root_.PeriodTorusHigherHomology.ProductTorus r) 1 b
      (b + 1) (by omega) (periodClass r (v 0)) (periodCup r b (fun i => v i.succ))

/-- The ordered cup product of period classes, inductively. -/
theorem periodCup_succ (r b : ℕ) (v : Fin (b + 1) → Module.Dual ℤ (Fin r → ℤ)) :
    periodCup r (b + 1) v = SingularCapProduct.cupProduct (_root_.PeriodTorusHigherHomology.ProductTorus r) 1 b (b + 1) (by omega)
      (periodClass r (v 0)) (periodCup r b (fun i => v i.succ)) :=
  rfl

/-- The empty ordered cup product is the class of the constant cocycle `1`. -/
theorem periodCup_zero (r : ℕ) (v : Fin 0 → Module.Dual ℤ (Fin r → ℤ))
    (z : (AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).cycles 0)
    (hz : ∀ σ : TopCat.SingularSmallChains.SingularSimplex (_root_.PeriodTorusHigherHomology.ProductTorus r) 0,
      AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ)
        (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0
        ((AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).iCycles 0 z)
        (TopCat.SingularSmallChains.simplexChain (_root_.PeriodTorusHigherHomology.ProductTorus r) 0 σ) = 1) :
    periodCup r 0 v = (AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).homologyπ 0 z := by
  rw [← categoricalCocycle_class (torus r) 0 z]
  change unitClass (torus r) = _
  rw [unitClass]
  congr 1
  apply Subtype.ext
  refine (AlgebraicTopology.SingularCochains.cochain_ext (AddCommGrpCat.of ℤ) 0 fun σ => ?_)
  exact (unitCochain_simplex (torus r) σ).trans (hz σ).symm

/-- The total image of an ordered cup product of period classes is the ordered product of the
character classes. -/
private theorem of_periodCup (r : ℕ) : ∀ (b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ)),
    DirectSum.of (fun k => Coh (torus r) k) b (periodCup r b v) =
      (List.ofFn fun j => DirectSum.of (fun k => Coh (torus r) k) 1
        (characterClass r (dualVector r (v j)))).prod
  | 0, v => by
    rw [List.ofFn_zero, List.prod_nil]
    rfl
  | b + 1, v => by
    rw [periodCup_succ, of_cupProduct_one, of_periodCup r b, List.ofFn_succ, List.prod_cons,
      periodClass_eq_characterClass]

private theorem periodCup_eq_orderedCup (r b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ)) :
    periodCup r b v = orderedCup r b (fun j => dualVector r (v j)) := by
  apply DirectSum.of_injective (β := fun k => Coh (torus r) k) b
  rw [of_periodCup, orderedCup_total]

/-- The exterior powers of the coordinate identification `Hom(ℤʳ, ℤ) ≅ ℤʳ`. -/
private def exteriorDualVector (r b : ℕ) :
    (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) ≃ₗ[ℤ] (⋀[ℤ]^b (Fin r → ℤ)) :=
  LinearEquiv.ofLinearMap (exteriorPower.map b (dualVector r).toLinearMap)
    (exteriorPower.map b (dualVector r).symm.toLinearMap)
    (by rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id])

/-- The exterior cohomology isomorphism `Φ : ⋀ᵇ Hom(ℤʳ, ℤ) ≅ Hᵇ((S¹)ʳ; ℤ)`. -/
def exteriorCohomology (r b : ℕ) : (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) ≃ₗ[ℤ] AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b :=
  (exteriorDualVector r b).trans (gradedMarking r b)

/-- `Φ(x₁ ∧ ⋯ ∧ x_b) = x₁♯ ⌣ ⋯ ⌣ x_b♯`. -/
theorem exteriorCohomology_ιMulti (r b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ)) :
    exteriorCohomology r b (exteriorPower.ιMulti ℤ b v) = periodCup r b v := by
  rw [periodCup_eq_orderedCup, orderedCup_gradedMarkingHom, ← gradedMarking_toLinearMap]
  change gradedMarking r b (exteriorPower.map b (dualVector r).toLinearMap
    (exteriorPower.ιMulti ℤ b v)) = _
  rw [exteriorPower.map_apply_ιMulti]
  rfl

/-- `Φ` is multiplicative on wedges. -/
theorem exteriorCohomology_cup (r b d : ℕ)
    (v : Fin b → Module.Dual ℤ (Fin r → ℤ)) (w : Fin d → Module.Dual ℤ (Fin r → ℤ)) :
    AlgebraicTopology.SingularCochains.cohomologyCup (_root_.PeriodTorusHigherHomology.ProductTorus r) b d
      (exteriorCohomology r b (exteriorPower.ιMulti ℤ b v))
      (exteriorCohomology r d (exteriorPower.ιMulti ℤ d w)) =
    exteriorCohomology r (b + d) (exteriorPower.ιMulti ℤ (b + d) (Fin.append v w)) := by
  rw [exteriorCohomology_ιMulti, exteriorCohomology_ιMulti, exteriorCohomology_ιMulti]
  apply DirectSum.of_injective (β := fun k => Coh (torus r) k) (b + d)
  have h : DirectSum.of (fun k => Coh (torus r) k) (b + d)
      (AlgebraicTopology.SingularCochains.cohomologyCup (ProductTorus r) b d
        (periodCup r b v) (periodCup r d w)) =
      DirectSum.of (fun k => Coh (torus r) k) b (periodCup r b v) *
        DirectSum.of (fun k => Coh (torus r) k) d (periodCup r d w) := by
    rw [DirectSum.of_mul_of]
    rfl
  rw [h, of_periodCup, of_periodCup, of_periodCup, ← List.prod_append]
  congr 1
  have hf : (fun j => DirectSum.of (fun k => Coh (torus r) k) 1
      (characterClass r (dualVector r (Fin.append v w j)))) =
      Fin.append (fun j => DirectSum.of (fun k => Coh (torus r) k) 1
        (characterClass r (dualVector r (v j))))
        (fun j => DirectSum.of (fun k => Coh (torus r) k) 1
          (characterClass r (dualVector r (w j)))) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [hf, List.ofFn_fin_append]

/-- The coordinate identification turns the dual of a matrix map into the transpose. -/
private theorem dualVector_dualMap {r s : ℕ} (A : Matrix (Fin s) (Fin r) ℤ)
    (x : Module.Dual ℤ (Fin s → ℤ)) :
    dualVector r (A.mulVecLin.dualMap x) = Matrix.toLin' A.transpose (dualVector s x) := by
  funext j
  rw [dualVector_apply, LinearMap.dualMap_apply, Matrix.toLin'_apply, Matrix.mulVecLin_apply,
    ← sum_dualVector s x]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `Φ` is natural: `A_T^* ∘ Φ = Φ ∘ ⋀ᵇ A^*` for the torus map `A_T` of an integer matrix. -/
theorem exteriorCohomology_natural (r s b : ℕ) (A : Matrix (Fin s) (Fin r) ℤ)
    (x : (⋀[ℤ]^b (Module.Dual ℤ (Fin s → ℤ)))) :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback (AddCommGrpCat.of ℤ) (_root_.PeriodTorusHigherHomology.torusMatrixMap A)) b
      (exteriorCohomology s b x) =
    exteriorCohomology r b (exteriorPower.map b A.mulVecLin.dualMap x) := by
  have h := gradedMarking_natural A b (exteriorDualVector s b x)
  refine h.trans ?_
  change gradedMarking r b (exteriorPower.map b (Matrix.toLin' A.transpose)
    (exteriorPower.map b (dualVector s).toLinearMap x)) =
    gradedMarking r b (exteriorPower.map b (dualVector r).toLinearMap
      (exteriorPower.map b A.mulVecLin.dualMap x))
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← exteriorPower.map_comp,
    ← exteriorPower.map_comp]
  congr 3
  exact LinearMap.ext fun y => (dualVector_dualMap A y).symm

end PeriodTorusHigherHomology
