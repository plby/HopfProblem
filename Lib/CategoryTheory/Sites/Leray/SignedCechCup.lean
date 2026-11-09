/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularCechCup
public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The signed Čech–singular cup product into a prescribed bidegree

The signed Čech–singular cup product of bidegrees `(a, b)` and `(c, d)`, read in a bidegree
`(e, g)` given together with equalities `a + c = e` and `b + d = g`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The signed Čech–singular cup product with values in bidegree `(e, g)`, where
`a + c = e` and `b + d = g`. -/
def cechCupTo {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g) :
    _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a) →ₗ[ℤ] _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c) →ₗ[ℤ] _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (g)) (e) := by
  subst e
  subst g
  exact cechCup f U a b c d

end CategoryTheory.Sheaf.Leray.SingularComparison
