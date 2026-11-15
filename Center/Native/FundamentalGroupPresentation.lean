/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterFundamentalGroup
import Center.Native.ForwardFundamentalGroup

/-!
# The reduced presentation mapped into `π₁(X_ℓ)`

The generators `c, x, y` of `G_p = ⟨c, x, y | c central, x³ = c, y⁴ = c⁻¹, xy = c^ℓ⟩` go to the
loops of `X_ℓ` coming from the surviving translation `t_{γ̃}` and the two affine lifts `ã₁`, `ã₂` of
the open center.  The relations hold because the inclusion of the open center factors through the
van Kampen quotient `Γ̃ᵐᵒᵖ / relationSubgroup ℓ`, where they hold; the resulting map
`G_p → π₁(X_ℓ)` is that quotient identification composed with the comparison of the reduced
presentation, hence bijective once the open presentation is.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Center.Native
universe u v w

namespace Center.Native.ForwardFundamentalGroup

/-- The inverse van Kampen identification sends the class of a deck transformation to its loop. -/
private theorem fundamentalGroupDeckQuotientEquiv_symm_mk (C : CuspData) (ℓ : ℤ)
    (g : DeckGroupᵐᵒᵖ) :
    (fundamentalGroupDeckQuotientEquiv C ℓ).symm (QuotientGroup.mk g) = deckInclusion C ℓ g := by
  rw [MulEquiv.symm_apply_eq, fundamentalGroupDeckQuotientEquiv, MulEquiv.trans_apply]
  have : (QuotientGroup.quotientKerEquivOfSurjective (deckInclusion C ℓ)
      (deckInclusion_surjective C ℓ)).symm (deckInclusion C ℓ g) = QuotientGroup.mk g := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [this]; rfl

/-- The loops of the generators, read through the inclusion of the open center. -/
private abbrev generatorLoops (C : CuspData) (ℓ : ℤ) (i : Fin 3) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) :=
  deckInclusion C ℓ (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i))

/-- The loop map is the inverse van Kampen identification after the comparison. -/
private theorem lift_generatorLoops (C : CuspData) (ℓ : ℤ) :
    FreeGroup.lift (generatorLoops C ℓ) =
    ((fundamentalGroupDeckQuotientEquiv C ℓ).symm.toMonoidHom.comp
      (reducedPresentationToDeckQuotient ℓ)).comp (PresentedGroup.mk (reducedRelations ℓ)) := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  have hmk : PresentedGroup.mk (reducedRelations ℓ) (FreeGroup.of i) = PresentedGroup.of i := rfl
  have hR : reducedPresentationToDeckQuotient ℓ (PresentedGroup.of i) =
      QuotientGroup.mk (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i)) :=
    PresentedGroup.toGroup.of _
  rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, MonoidHom.comp_apply, hmk, hR,
    MulEquiv.coe_toMonoidHom, fundamentalGroupDeckQuotientEquiv_symm_mk]

private theorem generatorLoops_relations (C : CuspData) (ℓ : ℤ) :
    ∀ r ∈ reducedRelations ℓ, FreeGroup.lift (generatorLoops C ℓ) r = 1 := by
  intro r hr
  rw [lift_generatorLoops, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]

/-- The map `G_p → π₁(X_ℓ)`: `c ↦ t_{γ̃}`, `x ↦ ã₁`, `y ↦ ã₂`. -/
def reducedPresentationToFundamentalGroup (C : CuspData) (ℓ : ℤ) :
    ReducedGroup ℓ →* FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) :=
  PresentedGroup.toGroup (f := fun i : Fin 3 =>
    (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm
      (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i))))
    (generatorLoops_relations C ℓ)

private theorem reducedPresentationToFundamentalGroup_eq (C : CuspData) (ℓ : ℤ) :
    reducedPresentationToFundamentalGroup C ℓ =
      (fundamentalGroupDeckQuotientEquiv C ℓ).symm.toMonoidHom.comp
        (reducedPresentationToDeckQuotient ℓ) := by
  refine PresentedGroup.ext fun i => ?_
  have h := DFunLike.congr_fun (lift_generatorLoops C ℓ) (FreeGroup.of i)
  have hmk : PresentedGroup.mk (reducedRelations ℓ) (FreeGroup.of i) = PresentedGroup.of i := rfl
  rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, hmk] at h
  exact (PresentedGroup.toGroup.of _).trans h

theorem reducedPresentationToFundamentalGroup_bijective (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    Function.Bijective (reducedPresentationToFundamentalGroup C ℓ) := by
  rw [reducedPresentationToFundamentalGroup_eq, MonoidHom.coe_comp]
  exact (fundamentalGroupDeckQuotientEquiv C ℓ).symm.bijective.comp
    (reducedPresentationToDeckQuotient_bijective ℓ hOpen)

end Center.Native.ForwardFundamentalGroup
