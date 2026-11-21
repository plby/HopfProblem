/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Topology.Sheaves.Cohomology.CutIncidence

/-!
# Unused lemmas from the cut-incidence file

Values of constant-sheaf sections do not see the transport along equal maps
(`sectionValue_pushTransport`), and the reassociation of four composites (`comp_assoc₄`), moved
verbatim from `Lib.Topology.Sheaves.Cohomology.CutIncidence`: nothing uses them.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] TopCat.Sheaf.OrientedSurface.sheafHasFiniteBiproducts

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-- Values of constant-sheaf sections do not see the transport along equal maps. -/
theorem sectionValue_pushTransport {A B : TopCat.{0}} {k k' : A ⟶ B} (h : k = k')
    (N : AddCommGrpCat.{0}) (W : Opens B)
    (s : ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} k).obj (cellConstant A N)).obj.obj (op W))
    (t : A) (ht : k t ∈ W) (ht' : k' t ∈ W) :
    TopCat.ConstantSheaf.sectionValue ((Opens.map k').obj W)
      (((pushTransport h).hom.app (cellConstant A N)).hom.app (op W) s) ⟨t, ht'⟩ =
      TopCat.ConstantSheaf.sectionValue ((Opens.map k).obj W) s ⟨t, ht⟩ := by
  subst h
  rfl

#check @sectionValue_pushTransport
#print axioms sectionValue_pushTransport

/-- Reassociation of four composites. -/
theorem comp_assoc₄ {C : Type*} [Category C] {a b c d e f : C} (A : a ⟶ b) (B : b ⟶ c) (C' : c ⟶ d)
    (D' : d ⟶ e) (E' : e ⟶ f) : (A ≫ B ≫ C' ≫ D') ≫ E' = A ≫ B ≫ C' ≫ D' ≫ E' := by
  simp only [Category.assoc]

#check @comp_assoc₄
#print axioms comp_assoc₄

end TopCat.Sheaf.OrientedSurface

end
