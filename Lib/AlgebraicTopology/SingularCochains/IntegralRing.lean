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

end SingularIntegralCohomology

end
