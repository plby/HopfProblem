/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularCochains.TorusCupProduct
import Lib.AlgebraicTopology.SingularCohomology.Torus

/-!
# Evaluation of the exterior cohomology of the product torus on coordinate subtori

Let `β_b : Hᵇ((S¹)ʳ; ℤ) → ℤ^(r choose b)` evaluate a class on the oriented coordinate subtori
(on the base point for `b = 0`) and let `d_b : ⋀ᵇ Hom(ℤʳ, ℤ) → ℤ^(r choose b)` be the determinant
pairing with the wedges of the coordinate vectors of the subtori.  Then `β_b ∘ Φ = d_b` for the
exterior cohomology isomorphism `Φ`; both maps are bijective, and the evaluation coordinate
`τ_b = d_b⁻¹ ∘ β_b` satisfies `τ_b ∘ Φ = id`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
open scoped DirectSum
universe u v w

namespace PeriodTorusHigherHomology

open SingularIntegralCohomology

/-- The determinant pairing `d_b : ⋀ᵇ Hom(ℤʳ, ℤ) → ℤ^(r choose b)` with the wedges of the
coordinate vectors of the coordinate subtori. -/
def determinantCoordinateMap (r b : ℕ) :
    (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) →ₗ[ℤ] (Fin (r.choose b) → ℤ) :=
  LinearMap.pi (fun i => (LinearMap.evalAddMonoidHom
    (exteriorPower.ιMulti ℤ b (fun c j => _root_.PeriodTorusHigherHomology.coordinateTorusMatrix r b i j c))).toIntLinearMap.comp
      (exteriorPower.pairingDual ℤ (Fin r → ℤ) b))

private theorem determinantCoordinateMap_ιMulti (r b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ))
    (i : Fin (r.choose b)) :
    determinantCoordinateMap r b (exteriorPower.ιMulti ℤ b v) i =
      Matrix.det (fun a c : Fin b => v a (fun j => _root_.PeriodTorusHigherHomology.coordinateTorusMatrix r b i j c)) := by
  change exteriorPower.pairingDual ℤ (Fin r → ℤ) b (exteriorPower.ιMulti ℤ b v)
    (exteriorPower.ιMulti ℤ b (fun c j => coordinateTorusMatrix r b i j c)) = _
  rw [exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

/-- Point evaluation `H⁰((S¹)ʳ; ℤ) → ℤ` at the base point. -/
def zeroDegreePointEvaluation (r : ℕ) :
    AlgebraicTopology.SingularCochains.integralCohomology
      (_root_.PeriodTorusHigherHomology.ProductTorus r) 0 →ₗ[ℤ] ℤ := by
  let K := AlgebraicTopology.SingularCochains.complex
    (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)
  let e := (K.sc 0).asIsoHomologyπ (show (K.sc 0).f = 0 from K.dTo_eq_zero (by simp only [CochainComplex.prev_nat_zero]; decide))
  let evaluation : K.X 0 →+ ℤ :=
    { toFun := fun c => AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom
        (AddCommGrpCat.of ℤ) (AlgebraicTopology.SingularCochains.chains
          (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0 c
        (TopCat.SingularSmallChains.simplexChain (_root_.PeriodTorusHigherHomology.ProductTorus r) 0
          (ContinuousMap.const _ 0))
      map_zero' := rfl
      map_add' := by intros; rfl }
  exact (evaluation.comp ((e.inv ≫ K.iCycles 0).hom)).toIntLinearMap

/-- `β_b`: evaluation on the coordinate subtori, and on the base point in degree `0`. -/
def subtorusEvaluation (r b : ℕ) : AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b →ₗ[ℤ] (Fin (r.choose b) → ℤ) := by
  cases b with
  | zero => exact LinearMap.pi (fun _ => zeroDegreePointEvaluation r)
  | succ q =>
    apply LinearMap.pi
    intro i
    let K := AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)
    let c : K.homology (q + 1) := _root_.PeriodTorusHigherHomology.coordinateTorusClass r (q + 1) i
    let e : (Module.Dual ℤ (K.homology (q + 1))) →+ ℤ := LinearMap.evalAddMonoidHom c
    exact (e.comp (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear K q).hom).toIntLinearMap

/-- In positive degree `β_b` is the universal-coefficient evaluation on the coordinate
subtori. -/
theorem subtorusEvaluation_succ (r q : ℕ) (x : AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) (q + 1)) (i : Fin (r.choose (q + 1))) :
    subtorusEvaluation r (q + 1) x i =
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
      (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) q x (_root_.PeriodTorusHigherHomology.coordinateTorusClass r (q + 1) i) :=
  rfl

/-- In degree `0`, `β_0` evaluates a representing cocycle on the base point. -/
theorem subtorusEvaluation_zero (r : ℕ) (z : (AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).cycles 0) (i : Fin (r.choose 0)) :
    subtorusEvaluation r 0 ((AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).homologyπ 0 z) i =
    AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ) (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0
      ((AlgebraicTopology.SingularCochains.complex (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)).iCycles 0 z)
      (TopCat.SingularSmallChains.simplexChain (_root_.PeriodTorusHigherHomology.ProductTorus r) 0 (ContinuousMap.const _ 0)) := by
  let K := AlgebraicTopology.SingularCochains.complex
    (_root_.PeriodTorusHigherHomology.ProductTorus r) (AddCommGrpCat.of ℤ)
  have hf : (K.sc 0).f = 0 :=
    K.dTo_eq_zero (by simp only [CochainComplex.prev_nat_zero]; decide)
  have h : ((K.sc 0).asIsoHomologyπ hf).inv (K.homologyπ 0 z) = z :=
    ConcreteCategory.congr_hom ((K.sc 0).homologyπ_comp_asIsoHomologyπ_inv hf) z
  change AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom (AddCommGrpCat.of ℤ)
    (AlgebraicTopology.SingularCochains.chains (_root_.PeriodTorusHigherHomology.ProductTorus r)) 0
    (K.iCycles 0 (((K.sc 0).asIsoHomologyπ hf).inv (K.homologyπ 0 z))) _ = _
  rw [h]

/-- `β_b` is evaluation on the coordinate subtori, in every degree. -/
private theorem subtorusEvaluation_eq_evaluation (r b : ℕ)
    (y : Coh (torus r) b) (i : Fin (r.choose b)) :
    subtorusEvaluation r b y i = evaluation (torus r) b y (coordinateTorusClass r b i) := by
  cases b with
  | zero =>
    obtain ⟨φ, rfl⟩ := CochainCocycle.cocycleClass_surjective _ 0 y
    rw [coordinateTorusClass_zero]
    refine Eq.trans ?_ (evaluation_cocycleClass (torus r) 0 φ (SingularHomology.pointCycle 0)).symm
    refine (subtorusEvaluation_zero r
      (((AlgebraicTopology.SingularCochains.complex (ProductTorus r) (AddCommGrpCat.of ℤ)).sc 0).abCyclesIso.inv
        (CochainCocycle.ofCocycle _ 0 φ)) i).trans ?_
    have h2 := ((AlgebraicTopology.SingularCochains.complex (ProductTorus r)
      (AddCommGrpCat.of ℤ)).sc 0).abCyclesIso_inv_apply_iCycles (CochainCocycle.ofCocycle _ 0 φ)
    exact congrArg (fun c => AlgebraicTopology.SingularCochains.DualEvaluation.cochainAddHom
      (AddCommGrpCat.of ℤ) (AlgebraicTopology.SingularCochains.chains (ProductTorus r)) 0 c
      (TopCat.SingularSmallChains.simplexChain (ProductTorus r) 0 (ContinuousMap.const _ 0))) h2
  | succ q =>
    rw [subtorusEvaluation_succ]
    exact (evaluation_eq_localUCT (torus r) q y _).symm

/-- The Pascal coordinate subtorus classes are the coordinate classes of the increasing
tuples. -/
private theorem coordinateTorusClass_eq (r b : ℕ) (i : Fin (r.choose b)) :
    coordinateTorusClass r b i = coordinateClass (coordinateIndexEquiv r b i) := by
  rw [coordinateClass, ← coordinateIndexEquiv_map]
  rfl

/-- `β_b` is the coordinate map of the dual basis of the coordinate subtorus classes. -/
private theorem subtorusEvaluation_eq_repr (r b : ℕ) (y : Coh (torus r) b) :
    subtorusEvaluation r b y = LinearEquiv.funCongrLeft ℤ ℤ (coordinateIndexEquiv r b)
      ((coordinateCohomologyBasis r b).equivFun y) := by
  funext i
  rw [subtorusEvaluation_eq_evaluation, coordinateTorusClass_eq, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Module.Basis.equivFun_apply, coordinateCohomologyBasis_repr]

private theorem subtorusEvaluation_bijective (r b : ℕ) :
    Function.Bijective (subtorusEvaluation r b) := by
  have h : ⇑(subtorusEvaluation r b) = ⇑((coordinateCohomologyBasis r b).equivFun.trans
      (LinearEquiv.funCongrLeft ℤ ℤ (coordinateIndexEquiv r b))) :=
    funext fun y => subtorusEvaluation_eq_repr r b y
  rw [h]
  exact LinearEquiv.bijective _

/-- The coordinates `x ↦ (x eⱼ)ⱼ` of a period character. -/
private abbrev dualVector (r : ℕ) : Module.Dual ℤ (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
  (Pi.basisFun ℤ (Fin r)).dualBasis.equivFun

private theorem dualVector_apply (r : ℕ) (x : Module.Dual ℤ (Fin r → ℤ)) (j : Fin r) :
    dualVector r x j = x (Pi.single j 1) := by
  simp [dualVector, Module.Basis.equivFun_apply, Module.Basis.dualBasis_repr]

private theorem exteriorCohomology_eq (r b : ℕ) (x : ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) :
    exteriorCohomology r b x =
      gradedMarking r b (exteriorPower.map b (dualVector r).toLinearMap x) :=
  rfl

/-- `β_b ∘ Φ = d_b`, as a statement about each coordinate subtorus. -/
private theorem evaluation_exteriorCohomology (r b : ℕ) (x : ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ)))
    (i : Fin (r.choose b)) :
    evaluation (torus r) b (exteriorCohomology r b x) (coordinateTorusClass r b i) =
      determinantCoordinateMap r b x i := by
  have key : ((evaluation (torus r) b).flip (coordinateTorusClass r b i)).comp
      (exteriorCohomology r b).toLinearMap =
      (LinearMap.proj i).comp (determinantCoordinateMap r b) := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [exteriorCohomology_eq, exteriorPower.map_apply_ιMulti, coordinateTorusClass_eq]
    erw [LinearMap.flip_apply]
    rw [determinant_period, determinantCoordinateMap_ιMulti]
    congr 1
    funext a c
    rw [LinearEquiv.coe_coe, Function.comp_apply, dualVector_apply, coordinateTorusMatrix_eq]
    congr 1
    funext j
    rw [Pi.single_apply]
    rfl
  exact LinearMap.congr_fun key x

/-- The determinant pairing is bijective. -/
theorem determinantCoordinateMap_bijective (r b : ℕ) :
    Function.Bijective (determinantCoordinateMap r b) := by
  have h : ⇑(determinantCoordinateMap r b) = ⇑(subtorusEvaluation r b) ∘ ⇑(exteriorCohomology r b) :=
    funext fun x => funext fun i =>
      ((subtorusEvaluation_eq_evaluation r b _ i).trans (evaluation_exteriorCohomology r b x i)).symm
  rw [h]
  exact (subtorusEvaluation_bijective r b).comp (exteriorCohomology r b).bijective

/-- `d_b` as a linear isomorphism. -/
def determinantCoordinate (r b : ℕ) : (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) ≃ₗ[ℤ] (Fin (r.choose b) → ℤ) :=
  LinearEquiv.ofBijective (determinantCoordinateMap r b) (determinantCoordinateMap_bijective r b)

/-- `d_b(x₁ ∧ ⋯ ∧ x_b)` is the determinant of the values of the `xₐ` on the coordinate vectors
of the subtorus. -/
theorem determinantCoordinate_ιMulti (r b : ℕ) (v : Fin b → Module.Dual ℤ (Fin r → ℤ)) (i : Fin (r.choose b)) :
    determinantCoordinate r b (exteriorPower.ιMulti ℤ b v) i =
      Matrix.det (fun a c : Fin b => v a (fun j => _root_.PeriodTorusHigherHomology.coordinateTorusMatrix r b i j c)) :=
  determinantCoordinateMap_ιMulti r b v i

/-- `β_b ∘ Φ = d_b`. -/
theorem subtorusEvaluation_exteriorCohomology (r b : ℕ) (x : (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ)))) :
    subtorusEvaluation r b (exteriorCohomology r b x) = determinantCoordinate r b x := by
  funext i
  exact (subtorusEvaluation_eq_evaluation r b _ i).trans (evaluation_exteriorCohomology r b x i)

/-- The evaluation coordinate `τ_b = d_b⁻¹ ∘ β_b : Hᵇ((S¹)ʳ; ℤ) → ⋀ᵇ Hom(ℤʳ, ℤ)`. -/
def evaluationMarking (r b : ℕ) : AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b →ₗ[ℤ] (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) :=
  (determinantCoordinate r b).symm.toLinearMap.comp (subtorusEvaluation r b)

/-- `τ_b ∘ Φ = id`. -/
theorem evaluationMarking_exteriorCohomology (r b : ℕ) (x : (⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ)))) :
    evaluationMarking r b (exteriorCohomology r b x) = x := by
  rw [evaluationMarking, LinearMap.comp_apply, subtorusEvaluation_exteriorCohomology,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end PeriodTorusHigherHomology
