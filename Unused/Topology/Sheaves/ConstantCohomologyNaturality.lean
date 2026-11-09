/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.ConstantCohomologyNaturality

/-!
# An unused sectionwise bijectivity of the identity pushforward of a constant sheaf

The canonical map `A_X ⟶ (𝟙 X)_* A_X` is bijective on the sections over every open set
(`pushforwardHom_id_app_bijective`).  It was the helper of the former proof of
`ConstantCohomologyNaturality.pushforwardHom_id_isIso`, which now uses the universal property of
sheafification.  Moved verbatim from `Lib.Topology.Sheaves.ConstantCohomologyNaturality`.
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory
open TopologicalSpace Opposite

namespace ConstantCohomologyNaturality

/-! ## The identity pushforward of a constant sheaf -/

section IdentityPushforward

/-- The canonical map `A_X ⟶ (𝟙 X)_* A_X` is bijective on the sections over every open set: it
preserves the values of sections, which determine them. -/
private theorem pushforwardHom_id_app_bijective (X : TopCat.{0}) (A : AddCommGrpCat.{0})
    (U : (Opens X)ᵒᵖ) :
    Function.Bijective ((TopCat.ConstantSheaf.pushforwardHom A (𝟙 X)).hom.app U) := by
  constructor
  · intro s t hst
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) U.unop s t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    have h₁ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop s ⟨x, hx⟩
    have h₂ := ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩
    change TopCat.ConstantSheaf.sectionValue U.unop s ⟨x, hx⟩ =
      TopCat.ConstantSheaf.sectionValue U.unop t ⟨x, hx⟩
    exact h₁.symm.trans ((congrArg (fun r => TopCat.ConstantSheaf.sectionValue _ r ⟨x, hx⟩) hst).trans h₂)
  · intro t
    refine ⟨t, ?_⟩
    apply TopCat.Presheaf.section_ext (TopCat.ConstantSheaf.sheaf X A) _ _ t
    intro x hx
    apply (TopCat.ConstantSheaf.stalkEquiv X A x).injective
    exact ConstantCohomologyNaturality.sectionValue_pushforwardHom (𝟙 X) A U.unop t ⟨x, hx⟩

#print axioms pushforwardHom_id_app_bijective

end IdentityPushforward

end ConstantCohomologyNaturality

end

end
