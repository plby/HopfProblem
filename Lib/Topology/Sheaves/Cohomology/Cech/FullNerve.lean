/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lean.Elab.Tactic.Omega
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# Functoriality of the total Čech complex in the cover

The morphisms of total Čech complexes induced by refinements compose, the identity refinement
induces the identity, and the homotopy between the morphisms induced by two refinements with the
same source and target is the negative of the prism operator on each summand
(Godement, *Topologie algébrique et théorie des faisceaux*, II.5.3).

## Main statements

* `refinementMap_id`, `refinementMap_comp`: functoriality of the refinement maps.
* `refinementHomotopy_totalPrism`: the refinement homotopy is the negative of the total prism.
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

open CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

universe u v w

namespace TopologicalSpace.OpenCover.FullCech

variable {X : TopCat.{u}} {ι : Type u}

/-- The prism operator on total terms: on the summand of Čech degree `a + 1` it is the prism
operator of the two refinements, on Čech degree `0` it vanishes. -/
def totalPrism {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    totalTerm U K n →+ totalTerm V K (n - 1) :=
  homotopyPrism r s K n

/-- The refinement homotopy between two refinements is the negative of the total prism. -/
theorem refinementHomotopy_totalPrism {κ : Type u} {U : ι → Opens X} {V : κ → Opens X}
    (r s : TopologicalSpace.OpenCover.Refinement V U)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) (n : ℤ) :
    (refinementHomotopy r K s).hom n (n - 1) = AddCommGrpCat.ofHom (-(totalPrism r s K n)) := by
  change prismHom r s K n (n - 1) = _
  rw [prismHom]
  exact (dif_pos (show n - 1 + 1 = n by omega)).trans rfl

/-- The identity refinement induces the identity of the total complex. -/
theorem refinementMap_id (U : ι → Opens X)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) :
    refinementMap (TopologicalSpace.OpenCover.Refinement.refl U) K = 𝟙 (totalComplex U K) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  change (refinementMap (TopologicalSpace.OpenCover.Refinement.refl U) K).f n
      (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z) =
    (𝟙 (totalComplex U K) : totalComplex U K ⟶ totalComplex U K).f n
      (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z)
  rw [refinementMap_component, refine_id]
  rfl

/-- The refinement maps of total complexes compose. -/
theorem refinementMap_comp {κ ν : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {W : ν → Opens X}
    (r : TopologicalSpace.OpenCover.Refinement V U) (s : TopologicalSpace.OpenCover.Refinement W V)
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{u} X) ℤ) :
    refinementMap r K ≫ refinementMap s K = refinementMap (r.comp s) K := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext'
  intro a
  refine AddMonoidHom.ext fun z => ?_
  change (refinementMap s K).f n ((refinementMap r K).f n
      (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z)) =
    (refinementMap (r.comp s) K).f n (DirectSum.of (fun i : ℕ => cochains U (K.X (n - i)) i) a z)
  rw [refinementMap_component, refinementMap_component, refinementMap_component, ← refine_comp]
  rfl

end TopologicalSpace.OpenCover.FullCech
