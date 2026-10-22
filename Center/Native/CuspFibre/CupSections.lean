/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Center.Native.CuspFibre.CollapseFormula
import Center.Native.CuspFibre.CupSpecialization
import Center.Native.CuspFibre.DegreeTwoSpecialization
import Center.Native.CuspFibre.LowDegrees
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.UnitPairing
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.Geometry.Toric.A2.CollapseMatrix
import Lib.Geometry.Toric.A2.HomologySurjectivity

/-!
# Homology sections of the collapse represented by coordinate subtori

Assume the collapse formula `CF2`. Let `q₁ = g∧u∧w`, `q₂ = g∧u∧d` in `H₃(F)` and `q₄` the top
class of `F`, and `α₁ = aC`, `α₂ = -bD`, `α₄ = DC`. The pullbacks along the collapse pair with the
`qⱼ` by the Kronecker delta, so evaluation on the `αᵢ` gives the homology sections
`σ₃(x) = ⟨aC, x⟩ q₁ - ⟨bD, x⟩ q₂` and `σ₄(x) = ⟨DC, x⟩ q₄` of the collapse, and the images of the
`qⱼ` are integral bases of `H₃(W)` and `H₄(W)`.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-- The homology section of the collapse in degree three, `x ↦ ⟨aC, x⟩ q₁ - ⟨bD, x⟩ q₂`. -/
def cupHomologySectionThree [ModelHypotheses] : H W 3 →ₗ[ℤ] H F 3 :=
  let f : H W 3 →+ H F 3 :=
    { toFun := fun x =>
        (((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 2).hom) cupAC x) • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0] -
      (((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 2).hom) cupBD x) • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0]
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, add_zsmul]; abel }
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r x => by simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ r x }

/-- The degree-three section evaluated. -/
theorem cupHomologySectionThree_apply [ModelHypotheses] (x : H W 3) :
    cupHomologySectionThree x=
      (((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 2).hom) cupAC x) • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0] -
      (((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 2).hom) cupBD x) • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0] :=
  rfl

/-- The homology section of the collapse in degree four, `x ↦ ⟨DC, x⟩ q₄`. -/
def cupHomologySectionFour [ModelHypotheses] : H W 4 →ₗ[ℤ] H F 4 :=
  let f : H W 4 →+ H F 4 :=
    { toFun := fun x => (((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 3).hom) cupDC x) • PeriodTorusHigherHomology.productTorusTopClass 4
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, add_zsmul] }
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r x => by simpa only [Int.cast_id, RingHom.id_apply] using map_intCast_smul f ℤ ℤ r x }

/-- The degree-four section evaluated. -/
theorem cupHomologySectionFour_apply [ModelHypotheses] (x : H W 4) :
    cupHomologySectionFour x=(((AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation (SingularChains.singularComplex W) 3).hom) cupDC x) • PeriodTorusHigherHomology.productTorusTopClass 4 :=
  rfl

/-! ### Unit pairings -/

/-- The evaluation of a normalized class on a homology class of the nearby torus, in exterior
coordinates (degree three). -/
private theorem evaluation_three (y : Hco F 3) (z : H F 3) :
    evaluation (TopCat.of F) 3 (coefficientNormalization (TopCat.of F) 3 y) z =
      torusExteriorCoordinates 3 y ⬝ᵥ PeriodTorusHigherHomology.coordinateTorusH3Coordinates z := by
  exact (coefficientNormalization_evaluation (TopCat.of F) 2 y z).trans
    (torusExteriorCoordinates_evaluation 2 y z)

/-- The same in degree four. -/
private theorem evaluation_four (y : Hco F 4) (z : H F 4) :
    evaluation (TopCat.of F) 4 (coefficientNormalization (TopCat.of F) 4 y) z =
      torusExteriorCoordinates 4 y ⬝ᵥ torusHomologyExteriorCoordinates 4 z := by
  exact (coefficientNormalization_evaluation (TopCat.of F) 3 y z).trans
    (torusExteriorCoordinates_evaluation 3 y z)

/-- The pullback commutes with the normalization of the coefficients. -/
private theorem pullback_normalization [ModelHypotheses] (r : ℕ) (a : Hco W r) :
    pullback (TopCat.ofHom collapse) r (coefficientNormalization (TopCat.of W) r a) =
      coefficientNormalization (TopCat.of F) r (Hpull collapse r a) :=
  (coefficientEquiv_pullback ULift.ringEquiv (TopCat.ofHom collapse) r a).symm

/-- The test classes in degree three: `aC` and `-bD`. -/
private def testThree [ModelHypotheses] : Fin 2 → Coh (TopCat.of W) 3 :=
  ![coefficientNormalization (TopCat.of W) 3 cupAC, -coefficientNormalization (TopCat.of W) 3 cupBD]

/-- The test cycles in degree three: `g∧u∧w` and `g∧u∧d`. -/
private def cyclesThree : Fin 2 → Hom (TopCat.of F) 3 :=
  ![PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0],
    PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0]]

private theorem pairing_value_three [ModelHypotheses] (y : Hco W 3) (v : Fin 4 → ℤ) :
    evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3 (coefficientNormalization (TopCat.of W) 3 y))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm v) =
      torusExteriorCoordinates 3 (Hpull collapse 3 y) ⬝ᵥ v := by
  rw [pullback_normalization, evaluation_three, LinearEquiv.apply_symm_apply]

private theorem pairing_value_three_neg [ModelHypotheses] (y : Hco W 3) (v : Fin 4 → ℤ) :
    evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3
      (-coefficientNormalization (TopCat.of W) 3 y))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm v) =
      -(torusExteriorCoordinates 3 (Hpull collapse 3 y) ⬝ᵥ v) := by
  rw [map_neg, map_neg]
  exact congrArg Neg.neg (pairing_value_three y v)

private theorem pairing_three [ModelHypotheses] (hCF2 : CollapseFormula) (i j : Fin 2) :
    evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3 (testThree i)) (cyclesThree j) =
      if i = j then 1 else 0 := by
  have hA := cupAC_pullback hCF2
  have hB := cupBD_pullback hCF2
  fin_cases i <;> fin_cases j
  · show evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3
      (coefficientNormalization (TopCat.of W) 3 cupAC))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0]) = 1
    rw [pairing_value_three, hA]; decide
  · show evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3
      (coefficientNormalization (TopCat.of W) 3 cupAC))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0]) = 0
    rw [pairing_value_three, hA]; decide
  · show evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3
      (-coefficientNormalization (TopCat.of W) 3 cupBD))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0]) = 0
    rw [pairing_value_three_neg, hB]; decide
  · show evaluation (TopCat.of F) 3 (pullback (TopCat.ofHom collapse) 3
      (-coefficientNormalization (TopCat.of W) 3 cupBD))
      (PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0]) = 1
    rw [pairing_value_three_neg, hB]; decide

/-- The test class in degree four: `DC`. -/
private def testFour [ModelHypotheses] : Fin 1 → Coh (TopCat.of W) 4 :=
  ![coefficientNormalization (TopCat.of W) 4 cupDC]

/-- The test cycle in degree four: the top class. -/
private def cyclesFour : Fin 1 → Hom (TopCat.of F) 4 :=
  ![PeriodTorusHigherHomology.productTorusTopClass 4]

private theorem pairing_four [ModelHypotheses] (hCF2 : CollapseFormula) (i j : Fin 1) :
    evaluation (TopCat.of F) 4 (pullback (TopCat.ofHom collapse) 4 (testFour i)) (cyclesFour j) =
      if i = j then 1 else 0 := by
  fin_cases i; fin_cases j
  show evaluation (TopCat.of F) 4 (pullback (TopCat.ofHom collapse) 4
    (coefficientNormalization (TopCat.of W) 4 cupDC)) (PeriodTorusHigherHomology.productTorusTopClass 4) = 1
  rw [pullback_normalization, evaluation_four, cupDC_pullback hCF2]
  have h4 : torusHomologyExteriorCoordinates 4 (PeriodTorusHigherHomology.productTorusTopClass 4) = ![1] :=
    torusHomologyExteriorCoordinates_four
  rw [h4]
  decide

/-- Evaluation of normalized classes of the central fibre. -/
private theorem evaluation_normalization_W (k : ℕ) (a : Hco W (k+1)) (x : H W (k+1)) :
    evaluation (TopCat.of W) (k+1) (coefficientNormalization (TopCat.of W) (k+1) a) x =
      (AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.uliftIntCohomologyEvaluation
        (SingularChains.singularComplex W) k).hom a x :=
  coefficientNormalization_evaluation (TopCat.of W) k a x

private theorem rank_three [ModelHypotheses] :
    Module.Free ℤ (Hom (TopCat.of W) 3) ∧ Module.Finite ℤ (Hom (TopCat.of W) 3) ∧
      Module.finrank ℤ (Hom (TopCat.of W) 3) = 2 :=
  ⟨Module.Free.of_equiv (fibreHomologyCoordinates 3).symm,
    Module.Finite.equiv (fibreHomologyCoordinates 3).symm,
    (fibreHomologyCoordinates 3).finrank_eq.trans (Module.finrank_fin_fun ℤ)⟩

private theorem rank_four [ModelHypotheses] :
    Module.Free ℤ (Hom (TopCat.of W) 4) ∧ Module.Finite ℤ (Hom (TopCat.of W) 4) ∧
      Module.finrank ℤ (Hom (TopCat.of W) 4) = 1 :=
  ⟨Module.Free.of_equiv (fibreHomologyCoordinates 4).symm,
    Module.Finite.equiv (fibreHomologyCoordinates 4).symm,
    (fibreHomologyCoordinates 4).finrank_eq.trans (Module.finrank_fin_fun ℤ)⟩

/-- The unit-pairing data in degree three. -/
private theorem section_three [ModelHypotheses] (hCF2 : CollapseFormula) :
    ∃ (b : Module.Basis (Fin 2) ℤ (Hom (TopCat.of W) 3)),
      (Hmap collapse 3).comp cupHomologySectionThree = LinearMap.id ∧
      (∀ i, b i = pushforward (TopCat.ofHom collapse) 3 (cyclesThree i)) := by
  obtain ⟨h1, h2, hrank⟩ := rank_three
  obtain ⟨σ, b, hσ, hpush, hb⟩ := unit_pairing_section (TopCat.ofHom collapse) 3 2 hrank
    testThree cyclesThree (pairing_three hCF2)
  refine ⟨b, ?_, hb⟩
  have heq : cupHomologySectionThree = σ := by
    apply LinearMap.ext
    intro x
    rw [cupHomologySectionThree_apply]
    refine Eq.trans ?_ (hσ x).symm
    rw [Fin.sum_univ_two]
    show _ = evaluation (TopCat.of W) 3 (coefficientNormalization (TopCat.of W) 3 cupAC) x •
        cyclesThree 0 +
      evaluation (TopCat.of W) 3 (-coefficientNormalization (TopCat.of W) 3 cupBD) x • cyclesThree 1
    rw [map_neg, evaluation_normalization_W 2]
    show _ = _ + (-(evaluation (TopCat.of W) 3 (coefficientNormalization (TopCat.of W) 3 cupBD) x)) •
      cyclesThree 1
    rw [evaluation_normalization_W 2, neg_zsmul, ← sub_eq_add_neg]
    rfl
  rw [heq]
  exact hpush

/-- The unit-pairing data in degree four. -/
private theorem section_four [ModelHypotheses] (hCF2 : CollapseFormula) :
    ∃ (b : Module.Basis (Fin 1) ℤ (Hom (TopCat.of W) 4)),
      (Hmap collapse 4).comp cupHomologySectionFour = LinearMap.id ∧
      (∀ i, b i = pushforward (TopCat.ofHom collapse) 4 (cyclesFour i)) := by
  obtain ⟨h1, h2, hrank⟩ := rank_four
  obtain ⟨σ, b, hσ, hpush, hb⟩ := unit_pairing_section (TopCat.ofHom collapse) 4 1 hrank
    testFour cyclesFour (pairing_four hCF2)
  refine ⟨b, ?_, hb⟩
  have heq : cupHomologySectionFour = σ := by
    apply LinearMap.ext
    intro x
    rw [cupHomologySectionFour_apply]
    refine Eq.trans ?_ (hσ x).symm
    rw [Fin.sum_univ_one]
    show _ = evaluation (TopCat.of W) 4 (coefficientNormalization (TopCat.of W) 4 cupDC) x •
        cyclesFour 0
    rw [evaluation_normalization_W 3]
    rfl
  rw [heq]
  exact hpush

/-- Under the collapse formula the degree-three section is a right inverse of the collapse. -/
theorem cupHomologySectionThree_rightInverse [ModelHypotheses] (hCF2 : CollapseFormula) :
    (Hmap collapse 3).comp cupHomologySectionThree=LinearMap.id :=
  (section_three hCF2).choose_spec.1

/-- Under the collapse formula the degree-four section is a right inverse of the collapse. -/
theorem cupHomologySectionFour_rightInverse [ModelHypotheses] (hCF2 : CollapseFormula) :
    (Hmap collapse 4).comp cupHomologySectionFour=LinearMap.id :=
  (section_four hCF2).choose_spec.1

/-- Under the collapse formula the images of `g∧u∧w` and `g∧u∧d` form a basis of `H₃(W)`. -/
theorem cupHomologyThree_basis [ModelHypotheses] (hCF2 : CollapseFormula) :
    Function.Bijective (fun z : Fin 2 → ℤ => Hmap collapse 3
      (z 0 • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0] +
       z 1 • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0])) := by
  obtain ⟨b, -, hb⟩ := section_three hCF2
  have hfun : (fun z : Fin 2 → ℤ => Hmap collapse 3
      (z 0 • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![1,0,0,0] +
       z 1 • PeriodTorusHigherHomology.coordinateTorusH3Coordinates.symm ![0,1,0,0])) =
      b.equivFun.symm := by
    funext z
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, hb, hb, map_add, map_zsmul, map_zsmul]
    congr 1 <;> exact (int_smul_eq_zsmul _ _ _).symm
  rw [hfun]
  exact b.equivFun.symm.bijective

/-- Under the collapse formula the image of the top class is a basis of `H₄(W)`. -/
theorem cupHomologyFour_basis [ModelHypotheses] (hCF2 : CollapseFormula) :
    Function.Bijective (fun z : ℤ => Hmap collapse 4 (z • PeriodTorusHigherHomology.productTorusTopClass 4)) := by
  obtain ⟨b, -, hb⟩ := section_four hCF2
  have hfun : (fun z : ℤ => Hmap collapse 4 (z • PeriodTorusHigherHomology.productTorusTopClass 4)) =
      b.equivFun.symm ∘ (Equiv.funUnique (Fin 1) ℤ).symm := by
    funext z
    rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, Fin.sum_univ_one, hb, map_zsmul]
    exact (int_smul_eq_zsmul _ _ _).symm
  rw [hfun]
  exact b.equivFun.symm.bijective.comp (Equiv.funUnique (Fin 1) ℤ).symm.bijective

/-! ### The all-degree section -/

/-- The homology section of the collapse in all degrees: the inverse in degree zero, the base
section in degree one, the collapse section matrix in degree two and the coordinate-subtorus
sections in degrees three and four. -/
def cupCollapseHomologySection [ModelHypotheses] (b : Fin 5) : H W b.val →ₗ[ℤ] H F b.val :=
  match b with
  | ⟨0,_⟩ => (LinearEquiv.ofBijective (Hmap collapse 0) collapse_degree_zero).symm.toLinearMap
  | ⟨1,_⟩ => (Hmap baseIncl 1).comp (Hmap baseProjection 1)
  | ⟨2,_⟩ => PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm.toLinearMap.comp
      (collapseSection.comp (fibreHomologyCoordinates 2).toLinearMap)
  | ⟨3,_⟩ => cupHomologySectionThree
  | ⟨4,_⟩ => cupHomologySectionFour
  | ⟨n+5,h⟩ => absurd h (by omega)

/-- The section in degree zero. -/
theorem cupCollapseHomologySection_zero [ModelHypotheses] :
    cupCollapseHomologySection 0=(LinearEquiv.ofBijective (Hmap collapse 0) collapse_degree_zero).symm.toLinearMap :=
  rfl

/-- The section in degree one. -/
theorem cupCollapseHomologySection_one [ModelHypotheses] :
    cupCollapseHomologySection 1=(Hmap baseIncl 1).comp (Hmap baseProjection 1) :=
  rfl

/-- The section in degree two. -/
theorem cupCollapseHomologySection_two [ModelHypotheses] (x : H W 2) :
    cupCollapseHomologySection 2 x=PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm
      (collapseSection (fibreHomologyCoordinates 2 x)) :=
  rfl

/-- The section in degree three. -/
theorem cupCollapseHomologySection_three [ModelHypotheses] : cupCollapseHomologySection 3=cupHomologySectionThree :=
  rfl

/-- The section in degree four. -/
theorem cupCollapseHomologySection_four [ModelHypotheses] : cupCollapseHomologySection 4=cupHomologySectionFour :=
  rfl

/-- Under the collapse formula the section is a right inverse of the collapse in every degree. -/
theorem cupCollapseHomologySection_rightInverse [ModelHypotheses] (hCF2 : CollapseFormula) (b : Fin 5) :
    (Hmap collapse b.val).comp (cupCollapseHomologySection b)=LinearMap.id := by
  fin_cases b
  · apply LinearMap.ext
    intro x
    exact (LinearEquiv.ofBijective (Hmap collapse 0) collapse_degree_zero).apply_symm_apply x
  · show (Hmap collapse 1).comp ((Hmap baseIncl 1).comp (Hmap baseProjection 1)) = LinearMap.id
    rw [← LinearMap.comp_assoc, ← SingularHomology.singularHomologyMap_comp]
    exact baseSection_baseProjection_one
  · apply LinearMap.ext
    intro x
    apply (fibreHomologyCoordinates 2).injective
    show fibreHomologyCoordinates 2 (Hmap collapse 2
      (PeriodTorusHigherHomology.coordinateTorusH2Coordinates.symm
        (collapseSection (fibreHomologyCoordinates 2 x)))) = fibreHomologyCoordinates 2 x
    rw [hCF2, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun collapseMatrix_section (fibreHomologyCoordinates 2 x)
  · exact cupHomologySectionThree_rightInverse hCF2
  · exact cupHomologySectionFour_rightInverse hCF2

end Geometry.Toric.A2
