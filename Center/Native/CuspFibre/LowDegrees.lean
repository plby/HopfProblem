/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.IntegralRing.CoefficientComparison
import Lib.AlgebraicTopology.SingularCochains.TorusExterior
import Lib.Geometry.Toric.A2.IntegralSpecialization
import Center.Native.CuspFibre.BoundaryLift
import Center.Native.CuspFibre.PositiveGeometry
import Lib.LinearAlgebra.FreeModule.SplitSurjection

/-!
# The collapse in degrees zero and one

The base projection `p : W → T_B` has the base section `s` as a right inverse, and both
`H₁(W)` and `H₁(T_B)` are free of rank two; so `p_*` is an isomorphism in degree one and
`s_* p_* = 1`. The classes `a = p^*γ_B`, `b = p^*u_B` pulled back from the coordinate classes of
the base torus form an integral basis of `H¹(W)`, and the collapse pulls them back to the first two
coordinate classes `γ, u` of the nearby torus, since `p ∘ c` is the projection onto the base.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2
open _root_.SingularIntegralCohomology

/-- The class `a = p^*γ_B` pulled back from the first coordinate class of the base torus. -/
def baseCohomologyA [ModelHypotheses] : Hco W 1 :=
  Hpull baseProjection 1 ((coefficientNormalization (TopCat.of TB) 1).symm (characterClass 2 ![1,0]))

/-- The class `b = p^*u_B` pulled back from the second coordinate class of the base torus. -/
def baseCohomologyB [ModelHypotheses] : Hco W 1 :=
  Hpull baseProjection 1 ((coefficientNormalization (TopCat.of TB) 1).symm (characterClass 2 ![0,1]))

/-! ### Homology in degree one -/

private theorem baseProjection_comp_baseSection [ModelHypotheses] :
    baseProjection.comp baseSection = ContinuousMap.id TB :=
  collapse_strata.2.1

private theorem hmap_baseProjection_baseSection [ModelHypotheses] :
    (Hmap baseProjection 1).comp (Hmap baseSection 1) = LinearMap.id := by
  rw [← SingularHomology.singularHomologyMap_comp, baseProjection_comp_baseSection,
    SingularHomology.singularHomologyMap_id]

private theorem free_W_one [ModelHypotheses] : Module.Free ℤ (H W 1) :=
  Module.Free.of_equiv (fibreHomologyCoordinates 1).symm

private theorem finite_W_one [ModelHypotheses] : Module.Finite ℤ (H W 1) :=
  Module.Finite.equiv (fibreHomologyCoordinates 1).symm

private theorem free_TB_one : Module.Free ℤ (H TB 1) :=
  Module.Free.of_equiv (PeriodTorusHigherHomology.coordinateH1Equiv 2)

private theorem finite_TB_one : Module.Finite ℤ (H TB 1) :=
  Module.Finite.equiv (PeriodTorusHigherHomology.coordinateH1Equiv 2)

private theorem finrank_W_TB_one [ModelHypotheses] :
    Module.finrank ℤ (H W 1) = Module.finrank ℤ (H TB 1) := by
  rw [(fibreHomologyCoordinates 1).finrank_eq,
    ← (PeriodTorusHigherHomology.coordinateH1Equiv 2).finrank_eq, Module.finrank_fin_fun,
    Module.finrank_fin_fun]
  rfl

/-- The base projection is an isomorphism in degree-one homology. -/
theorem baseProjection_homology_one_bijective [ModelHypotheses] :
    Function.Bijective (Hmap baseProjection 1) := by
  have := free_W_one; have := finite_W_one; have := free_TB_one; have := finite_TB_one
  exact LinearMap.bijective_of_surjective_of_equal_free_rank _ finrank_W_TB_one
    fun x => ⟨Hmap baseSection 1 x, LinearMap.congr_fun hmap_baseProjection_baseSection x⟩

/-- In degree one the base section inverts the base projection. -/
theorem baseSection_baseProjection_one [ModelHypotheses] :
    (Hmap baseSection 1).comp (Hmap baseProjection 1)=LinearMap.id := by
  have := free_W_one; have := finite_W_one; have := free_TB_one; have := finite_TB_one
  exact LinearMap.leftInverse_of_rightInverse_of_equal_free_rank _ _ finrank_W_TB_one
    hmap_baseProjection_baseSection

/-- The base projection of the collapse is the projection onto the base coordinates. -/
theorem baseProjection_collapse [ModelHypotheses] (x : F) : baseProjection (collapse x)=![x 0,x 1] := by
  have h := collapse_strata.2.2.1 ![x 0,x 1] ![x 2,x 3]
  have hx : productF (![x 0,x 1], ![x 2,x 3]) = x := by
    funext i; fin_cases i <;> rfl
  rw [hx] at h
  exact h

/-! ### Cohomology in degree one -/

/-- Pullback in cohomology is contravariantly functorial. -/
private theorem hpull_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) :
    Hpull (g.comp f) n = (Hpull f n).comp (Hpull g n) := by
  unfold Hpull
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- The pullback commutes with the normalization of the coefficients. -/
private theorem hpull_normalization {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (r : ℕ) (a : Coh (TopCat.of Y) r) :
    Hpull f r ((coefficientNormalization (TopCat.of Y) r).symm a) =
      (coefficientNormalization (TopCat.of X) r).symm (pullback (TopCat.ofHom f) r a) := by
  apply (coefficientNormalization (TopCat.of X) r).injective
  rw [LinearEquiv.apply_symm_apply]
  have := coefficientEquiv_pullback ULift.ringEquiv (TopCat.ofHom f) r
    ((coefficientNormalization (TopCat.of Y) r).symm a)
  rw [show coefficientEquiv ULift.ringEquiv (TopCat.of Y) r
      ((coefficientNormalization (TopCat.of Y) r).symm a) = a from
    (coefficientNormalization (TopCat.of Y) r).apply_symm_apply a] at this
  exact this

/-- The projection of the nearby torus onto the base coordinates. -/
private def baseMatrixT : Matrix (Fin 2) (Fin 4) ℤ := !![1,0,0,0;0,1,0,0]

private theorem baseProjection_comp_collapse [ModelHypotheses] :
    baseProjection.comp collapse = (torusMap baseMatrixT).hom := by
  ext1 x
  rw [ContinuousMap.comp_apply, baseProjection_collapse]
  funext i
  show _ = torusMap baseMatrixT x i
  rw [torusMap_apply]
  fin_cases i <;> simp [baseMatrixT, Fin.sum_univ_four]

private theorem collapse_pullback_base [ModelHypotheses] (v : Fin 2 → ℤ) :
    Hpull collapse 1 (Hpull baseProjection 1
      ((coefficientNormalization (TopCat.of TB) 1).symm (characterClass 2 v))) =
      (coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 (baseMatrixT.transpose *ᵥ v)) := by
  rw [← AddMonoidHom.comp_apply, ← hpull_comp, baseProjection_comp_collapse, hpull_normalization]
  congr 1
  exact characterClass_natural baseMatrixT v

/-- The collapse pulls back `a` to the first coordinate class of the nearby torus. -/
theorem baseCohomologyA_pullback [ModelHypotheses] :
    Hpull collapse 1 baseCohomologyA=(coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 ![1,0,0,0]) := by
  rw [baseCohomologyA, collapse_pullback_base]
  congr 2

/-- The collapse pulls back `b` to the second coordinate class of the nearby torus. -/
theorem baseCohomologyB_pullback [ModelHypotheses] :
    Hpull collapse 1 baseCohomologyB=(coefficientNormalization (TopCat.of F) 1).symm (characterClass 4 ![0,1,0,0]) := by
  rw [baseCohomologyB, collapse_pullback_base]
  congr 2

/-- The classes `a, b` form an integral basis of `H¹(W)`. -/
theorem baseCohomology_basis [ModelHypotheses] :
    Function.Bijective (fun z : Fin 2 → ℤ => z 0 • baseCohomologyA+z 1 • baseCohomologyB) := by
  -- the pullback along the base projection is an isomorphism in degree one
  let pB : Hco TB 1 →ₗ[ℤ] Hco W 1 := (Hpull baseProjection 1).toIntLinearMap
  let sB : Hco W 1 →ₗ[ℤ] Hco TB 1 := (Hpull baseSection 1).toIntLinearMap
  have hsp : sB.comp pB = LinearMap.id := by
    ext a
    show (Hpull baseSection 1) (Hpull baseProjection 1 a) = a
    rw [← AddMonoidHom.comp_apply, ← hpull_comp, baseProjection_comp_baseSection]
    unfold Hpull
    rw [AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
    rfl
  let eW : Hco W 1 ≃ₗ[ℤ] (Fin 2 → ℤ) := (fibreCohomologyCoordinates 1).toIntLinearEquiv
  let eT : Hco TB 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    (coefficientNormalization (TopCat.of TB) 1).trans (characterClassEquiv 2).symm
  have : Module.Free ℤ (Hco W 1) := Module.Free.of_equiv eW.symm
  have : Module.Finite ℤ (Hco W 1) := Module.Finite.equiv eW.symm
  have : Module.Free ℤ (Hco TB 1) := Module.Free.of_equiv eT.symm
  have : Module.Finite ℤ (Hco TB 1) := Module.Finite.equiv eT.symm
  have hrank : Module.finrank ℤ (Hco W 1) = Module.finrank ℤ (Hco TB 1) := by
    rw [eW.finrank_eq, eT.finrank_eq]
  have hps : pB.comp sB = LinearMap.id :=
    LinearMap.leftInverse_of_rightInverse_of_equal_free_rank sB pB hrank hsp
  have hpB : Function.Bijective pB :=
    ⟨fun a b h => by
      have := congrArg sB h
      rwa [← LinearMap.comp_apply, hsp, ← LinearMap.comp_apply, hsp] at this,
     fun a => ⟨sB a, LinearMap.congr_fun hps a⟩⟩
  have heq : (fun z : Fin 2 → ℤ => z 0 • baseCohomologyA+z 1 • baseCohomologyB) =
      pB ∘ (coefficientNormalization (TopCat.of TB) 1).symm ∘ characterClass 2 := by
    funext z
    have hz : z = z 0 • ![1,0] + z 1 • ![0,1] := by
      funext i; fin_cases i <;> simp
    simp only [Function.comp_apply]
    conv_rhs => rw [hz]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl
  rw [heq]
  exact hpB.comp ((coefficientNormalization (TopCat.of TB) 1).symm.bijective.comp
    (characterClass_bijective 2))

end Geometry.Toric.A2
