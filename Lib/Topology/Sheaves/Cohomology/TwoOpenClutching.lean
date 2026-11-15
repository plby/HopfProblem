/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.ClutchingBoundary
public import Lib.Topology.Sheaves.OpenRestriction.Cohomology

/-!
# The global transgression of a two-open cover

For an abelian sheaf `F` on `X` and two opens `U`, `V` with `U ∪ V = X`, the transgression
`H¹(U ∩ V, F) → H²(X, F)`: the negative of the Mayer–Vietoris connecting map, followed by the
identification of the cohomology presheaf at the top open with the sheaf cohomology of `X`.

## Main definitions

* `CategoryTheory.CochainComplex.MappingFibre.globalTransgressionBoundary`.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v w

namespace CategoryTheory.CochainComplex.MappingFibre

/-- The transgression `H¹(U ∩ V, F) → H²(X, F)` of two opens covering `X`: the negative of the
Mayer–Vietoris connecting map, followed by `H²(⊤, F) ≃ H²(X, F)`. -/
def globalTransgressionBoundary {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (U V : Opens X) (hUV : U ⊔ V = ⊤) :
    CategoryTheory.Sheaf.H'.{0} F 1 (U ⊓ V) →+ CategoryTheory.Sheaf.H.{0} F 2 :=
  TopCat.Sheaf.OpenRestriction.terminalCohomologyEquiv F 2 |>.toAddMonoidHom.comp
    (sheafTransgressionBoundary F U V hUV)

end CategoryTheory.CochainComplex.MappingFibre
