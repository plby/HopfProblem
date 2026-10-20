/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Lib.AlgebraicTopology.SingularCochains.Generators
import Lib.AlgebraicTopology.SingularCochains.CapProduct.Cup

/-!
# The integral cohomology ring of the torus

The unit torus `Tⁿ = (ℝ/ℤ)ⁿ` as an object of `TopCat`, and the integral singular cohomology ring
of a space with its marking on the torus: the degree-one classes dual to the coordinate circles
and their cup products.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open AlgebraicTopology
open scoped DirectSum TensorProduct
open Topology
open scoped ContinuousMap

namespace SingularIntegralCohomology

/-- The unit torus `Tⁿ = (ℝ/ℤ)ⁿ` as a topological space. -/
abbrev torus (n : ℕ) : TopCat.{0} :=
  TopCat.of (Fin n → AddCircle (1 : ℝ))

/-- The map `Tⁿ → Tᵐ` induced by an integer matrix. -/
def torusMap {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) : torus n ⟶ torus m :=
  TopCat.ofHom (PeriodTorusHigherHomology.torusMatrixMap L)

theorem torusMap_apply {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → AddCircle (1 : ℝ))
    (i : Fin m) : torusMap L x i = ∑ j, L i j • x j :=
  rfl

theorem torusMap_coe {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) :
    (⇑(torusMap L) : (Fin n → AddCircle (1 : ℝ)) → (Fin m → AddCircle (1 : ℝ))) =
      PeriodTorusHigherHomology.torusMatrixMap L :=
  rfl

theorem torusMap_add {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n → AddCircle (1 : ℝ)) :
    torusMap L (x + y) = torusMap L x + torusMap L y :=
  map_add (PeriodTorusHigherHomology.torusMatrixLinearMap L) x y

theorem torusMap_sub {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (x y : Fin n → AddCircle (1 : ℝ)) :
    torusMap L (x - y) = torusMap L x - torusMap L y :=
  map_sub (PeriodTorusHigherHomology.torusMatrixLinearMap L) x y

/-- The affine map `x ↦ L x + a` of tori, for a real translation vector `a`. -/
def affineTorusMap {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ) : torus n ⟶ torus m :=
  TopCat.ofHom ⟨fun x => torusMap L x + fun j => (a j : AddCircle (1 : ℝ)),
    (torusMap L).hom.continuous.add continuous_const⟩

theorem affineTorusMap_apply {m n : ℕ} (L : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℝ)
    (x : Fin n → AddCircle (1 : ℝ)) (i : Fin m) :
    affineTorusMap L a x i = torusMap L x i + (a i : AddCircle (1 : ℝ)) :=
  rfl

end SingularIntegralCohomology

end
