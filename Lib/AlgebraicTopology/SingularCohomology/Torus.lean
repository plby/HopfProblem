/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularCochains
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup
import Lib.AlgebraicTopology.SingularCochains.TorusCupProduct

/-!
# The integral cohomology ring of the product torus

The cup product makes `⨁ᵇ Hᵇ((S¹)ʳ; ℤ)` a graded ring, and the exterior cohomology isomorphisms
`Φ : ⋀ᵇ Hom(ℤʳ, ℤ) ≅ Hᵇ((S¹)ʳ; ℤ)` assemble to a ring isomorphism
`⋀* Hom(ℤʳ, ℤ) ≅ H*((S¹)ʳ; ℤ)` (Hatcher, Theorem 3.15 and Example 3.16): on wedges it is the
ordered cup product of period classes.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
open scoped DirectSum
universe u v w

namespace PeriodTorusHigherHomology

/-- The cup product makes `⨁ᵇ Hᵇ((S¹)ʳ; ℤ)` a graded ring with unit the constant class. -/
instance cohomologyGRing (r : ℕ) : DirectSum.GRing (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) :=
  SingularIntegralCohomology.gradedRing (SingularIntegralCohomology.torus r)

/-- Products of homogeneous classes in the total cohomology ring are cup products. -/
theorem gradedCohomology_mul_components (r b d : ℕ)
    (x : (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b) (y : (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) d) :
    DirectSum.of (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b x * DirectSum.of (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) d y =
    DirectSum.of (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) (b + d)
      (AlgebraicTopology.SingularCochains.cohomologyCup (_root_.PeriodTorusHigherHomology.ProductTorus r) b d x y) :=
  DirectSum.of_mul_of x y

/-- The exterior product `⋀ⁱ M × ⋀ʲ M → ⋀ⁱ⁺ʲ M` as a bilinear map. -/
private def wedgeMul (r i j : ℕ) :
    (⋀[ℤ]^i (Module.Dual ℤ (Fin r → ℤ))) →ₗ[ℤ] (⋀[ℤ]^j (Module.Dual ℤ (Fin r → ℤ))) →ₗ[ℤ]
      (⋀[ℤ]^(i + j) (Module.Dual ℤ (Fin r → ℤ))) :=
  LinearMap.mk₂ ℤ (fun x y => ⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

private theorem wedgeMul_ιMulti (r i j : ℕ) (v : Fin i → Module.Dual ℤ (Fin r → ℤ))
    (w : Fin j → Module.Dual ℤ (Fin r → ℤ)) :
    wedgeMul r i j (exteriorPower.ιMulti ℤ i v) (exteriorPower.ιMulti ℤ j w) =
      exteriorPower.ιMulti ℤ (i + j) (Fin.append v w) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti ℤ i v * ExteriorAlgebra.ιMulti ℤ j w =
    ExteriorAlgebra.ιMulti ℤ (i + j) (Fin.append v w)
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    ← List.prod_append]
  congr 1
  have hf : (fun k => ExteriorAlgebra.ι ℤ (Fin.append v w k)) =
      Fin.append (fun k => ExteriorAlgebra.ι ℤ (v k)) (fun k => ExteriorAlgebra.ι ℤ (w k)) := by
    funext k
    refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · rw [Fin.append_left, Fin.append_left]
    · rw [Fin.append_right, Fin.append_right]
  rw [hf, List.ofFn_fin_append]

/-- `Φ` carries the exterior product to the cup product. -/
private theorem exteriorCohomology_wedgeMul (r i j : ℕ)
    (x : ⋀[ℤ]^i (Module.Dual ℤ (Fin r → ℤ))) (y : ⋀[ℤ]^j (Module.Dual ℤ (Fin r → ℤ))) :
    exteriorCohomology r (i + j) (wedgeMul r i j x y) =
      AlgebraicTopology.SingularCochains.cohomologyCup (ProductTorus r) i j
        (exteriorCohomology r i x) (exteriorCohomology r j y) := by
  have key : (wedgeMul r i j).compr₂ (exteriorCohomology r (i + j)).toLinearMap =
      (AlgebraicTopology.SingularCochains.cohomologyCup (ProductTorus r) i j).compl₁₂
        (exteriorCohomology r i).toLinearMap (exteriorCohomology r j).toLinearMap := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v => ?_
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun w => ?_
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.compr₂_apply,
      LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
    rw [wedgeMul_ιMulti, exteriorCohomology_cup]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The componentwise extension of the exterior cohomology isomorphisms, additively. -/
private abbrev gradedExteriorAddEquiv (r : ℕ) :
    (⨁ b : ℕ, (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) b) ≃+
      (⨁ b : ℕ, (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b) :=
  DirectSum.congrAddEquiv (fun b => (exteriorCohomology r b).toAddEquiv)

private theorem gradedExteriorAddEquiv_of (r b : ℕ) (x : ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) :
    gradedExteriorAddEquiv r (DirectSum.of (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) b x) =
      DirectSum.of (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b (exteriorCohomology r b x) := by
  change DirectSum.map (fun b => (exteriorCohomology r b).toAddMonoidHom) (DirectSum.of _ b x) = _
  rw [DirectSum.map_of]
  rfl

private theorem gradedExteriorAddEquiv_mul (r : ℕ)
    (a c : ⨁ b : ℕ, (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) b) :
    gradedExteriorAddEquiv r (a * c) = gradedExteriorAddEquiv r a * gradedExteriorAddEquiv r c := by
  induction a using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | of i x =>
    induction c using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | of j y =>
      rw [DirectSum.of_mul_of, gradedExteriorAddEquiv_of, gradedExteriorAddEquiv_of,
        gradedExteriorAddEquiv_of, gradedCohomology_mul_components]
      exact congrArg _ (exteriorCohomology_wedgeMul r i j x y)
    | add c c' hc hc' => rw [mul_add, map_add, hc, hc', map_add, mul_add]
  | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add, add_mul]

/-- The graded ring isomorphism `⨁ᵇ ⋀ᵇ Hom(ℤʳ, ℤ) ≅ ⨁ᵇ Hᵇ((S¹)ʳ; ℤ)` of the exterior cohomology
isomorphisms. -/
def gradedExteriorCohomology (r : ℕ) :
    (⨁ b : ℕ, (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) b) ≃+* (⨁ b : ℕ, (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b) :=
  { gradedExteriorAddEquiv r with
    map_mul' := gradedExteriorAddEquiv_mul r }

/-- On a homogeneous element the graded isomorphism is `Φ` of the component. -/
theorem gradedExteriorCohomology_component (r b : ℕ)
    (x : ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) :
    gradedExteriorCohomology r (DirectSum.of (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ))) b x) =
      DirectSum.of (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b (exteriorCohomology r b x) :=
  gradedExteriorAddEquiv_of r b x

/-- The ring isomorphism `⋀* Hom(ℤʳ, ℤ) ≅ H*((S¹)ʳ; ℤ)`. -/
def exteriorAlgebraCohomology (r : ℕ) :
    ExteriorAlgebra ℤ (Module.Dual ℤ (Fin r → ℤ)) ≃+* (⨁ b : ℕ, (fun b : ℕ => AlgebraicTopology.SingularCochains.integralCohomology (_root_.PeriodTorusHigherHomology.ProductTorus r) b) b) :=
  (DirectSum.decomposeRingEquiv (fun b : ℕ => ⋀[ℤ]^b (Module.Dual ℤ (Fin r → ℤ)))).trans (gradedExteriorCohomology r)

end PeriodTorusHigherHomology
