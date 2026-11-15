/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterFundamentalGroup

/-!
# The fundamental group of the closed center as a presented group

The open center `X°` has the deck group `Γ̃ = ⟨Λ, ã₁, ã₂⟩` as fundamental group.  Its marked
presentation is

  `⟨Λ, g₁, g₂ | t_0 = 1, t_l t_m = t_{l+m}, g_i t_l g_i⁻¹ = t_{A_i l}, g₁³ = t_{v₁}, g₂⁴ = t_{v₂}⟩`

(`openRelations`); `openPresentationMap` sends the generators to the translations and the two
affine lifts, and its bijectivity is the presentation statement for `π₁(X°)`.

Van Kampen for the two-open cover `X_ℓ = X° ∪ N₀` with an onto cap map identifies `π₁(X_ℓ)` with
the quotient of `Γ̃ᵐᵒᵖ = π₁(X°)` by the image of the cap kernel, which is the normal closure
`relationSubgroup ℓ` of `t_w`, `t_δ` and the sheared meridian `t_{ℓγ̃} ã₀`
(`deckInclusion_surjective`, `deckInclusion_kernel`, `fundamentalGroupDeckQuotientEquiv`).  The
relations kill every translation of charge zero, so that the quotient is the group

  `G_p = ⟨c, x, y | c central, x³ = c, y⁴ = c⁻¹, xy = c^ℓ⟩`

with `c = t_{γ̃}`, `x = ã₁`, `y = ã₂` (`reducedRelations`, `ReducedGroup`).  The comparison
`G_p → Γ̃ᵐᵒᵖ / relationSubgroup ℓ` is bijective once the open presentation is
(`reducedPresentationToDeckQuotient_bijective`): its inverse is read off the open presentation,
sending `t_l ↦ c^{γ(l)}`, `g₁ ↦ x`, `g₂ ↦ y`.  Composing gives the isomorphism
`Ω : π₁(X_ℓ) ≃* G_p` (`fundamentalGroupPresentation`), which sends the surviving translation to `c`
and the two finite meridians to `x` and `y`.

Finally `G_p` is cyclic of order `|p|`, `p = 12ℓ - 1`: the additive character `x ↦ 1`, `c ↦ 3`,
`y ↦ 3ℓ - 1` is well defined because `4(3ℓ - 1) + 3 = p`, and bijective onto `ℤ/|p|`
(`cyclicCharacter_bijective`) because `c = x³`, `y = x^{3ℓ-1}` and `x^p = 1`.  Composing with `Ω`
gives the cyclic coordinate `ψ Ω : π₁(X_ℓ) ≃* ℤ/|p|` sending `[1]` back to the loop of `ã₁`
(`fundamentalGroupCyclicCoordinate`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Center.Native
universe u v w

namespace Center.Native.ForwardFundamentalGroup

/-! ## The open presentation -/

/-- The relators of the marked presentation of the deck group of the open center: the
translations form the lattice `Λ`, the two affine lifts act on it by `A₁`, `A₂`, and
`g₁³ = t_{v₁}`, `g₂⁴ = t_{v₂}`. -/
def openRelations : Set (FreeGroup ((Fin 4 → ℤ) ⊕ Fin 2)) :=
  { r | r = FreeGroup.of (Sum.inl 0) ∨
    (∃ l m : Fin 4 → ℤ, r = FreeGroup.of (Sum.inl l) * FreeGroup.of (Sum.inl m) *
      (FreeGroup.of (Sum.inl (l + m)))⁻¹) ∨
    (∃ l : Fin 4 → ℤ, r = FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inl l) *
      (FreeGroup.of (Sum.inr 0))⁻¹ * (FreeGroup.of (Sum.inl (Center.Native.A₁.mulVec l)))⁻¹) ∨
    (∃ l : Fin 4 → ℤ, r = FreeGroup.of (Sum.inr 1) * FreeGroup.of (Sum.inl l) *
      (FreeGroup.of (Sum.inr 1))⁻¹ * (FreeGroup.of (Sum.inl (Center.Native.A₂.mulVec l)))⁻¹) ∨
    r = (FreeGroup.of (Sum.inr 0)) ^ 3 * (FreeGroup.of (Sum.inl Center.Native.v₁))⁻¹ ∨
    r = (FreeGroup.of (Sum.inr 1)) ^ 4 * (FreeGroup.of (Sum.inl Center.Native.v₂))⁻¹ }

private theorem dLift₂_conj (l : Λ) : dLift₂ * dTrans l * dLift₂⁻¹ = dTrans (A₂.mulVec l) :=
  Subtype.ext (liftHomeo₂_mul_translation l)

/-- The marked map from the open presentation to the deck group: `t_l ↦ t_l`, `g₁ ↦ ã₁`,
`g₂ ↦ ã₂`. -/
def openPresentationMap : PresentedGroup openRelations →* DeckGroup :=
  PresentedGroup.toGroup (f := fun g => match g with
    | Sum.inl l => dTrans l
    | Sum.inr i => if i = 0 then dLift₁ else dLift₂) (by
    rintro r (rfl | ⟨l, m, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl | rfl)
    · simp only [FreeGroup.lift_apply_of]
      exact dTrans_zero
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [dTrans_add, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte]
      rw [dLift₁_conj, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      rw [dLift₂_conj, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
      rw [dLift₁_pow_three, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ↓reduceIte]
      rw [dLift₂_pow_four, mul_inv_cancel])

theorem openPresentationMap_translation (l : Fin 4 → ℤ) :
    openPresentationMap (PresentedGroup.of (Sum.inl l)) = dTrans l :=
  PresentedGroup.toGroup.of _

theorem openPresentationMap_lifts :
    openPresentationMap (PresentedGroup.of (Sum.inr 0)) = dLift₁ ∧
    openPresentationMap (PresentedGroup.of (Sum.inr 1)) = dLift₂ :=
  ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩

/-! ## The reduced presentation -/

/-- The relators of `G_p = ⟨c, x, y | c central, x³ = c, y⁴ = c⁻¹, xy = c^ℓ⟩`, with `c, x, y` the
generators `0, 1, 2`. -/
def reducedRelations (ℓ : ℤ) : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹,
    FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 2)⁻¹,
    (FreeGroup.of 1) ^ 3 * (FreeGroup.of 0)⁻¹,
    (FreeGroup.of 2) ^ 4 * FreeGroup.of 0,
    FreeGroup.of 1 * FreeGroup.of 2 * ((FreeGroup.of 0) ^ ℓ)⁻¹}

/-- The group `G_p = ⟨c, x, y | c central, x³ = c, y⁴ = c⁻¹, xy = c^ℓ⟩`. -/
abbrev ReducedGroup (ℓ : ℤ) : Type := PresentedGroup (reducedRelations ℓ)

/-! ## Van Kampen: `π₁(X_ℓ)` is a quotient of the deck group -/

/-- The inclusion of the open center on fundamental groups, read on `π₁(X°) = Γ̃ᵐᵒᵖ`. -/
def deckInclusion (C : CuspData) (ℓ : ℤ) :
    DeckGroupᵐᵒᵖ →* FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) :=
  ((C.cover ℓ).inclusionHomU).comp (C.equivU ℓ).symm.toMonoidHom

theorem deckInclusion_surjective (C : CuspData) (ℓ : ℤ) :
    Function.Surjective (deckInclusion C ℓ) := by
  intro g
  obtain ⟨u, rfl⟩ := (C.cover ℓ).inclusionHomU_surjective_of_overlapHomV_surjective
    (C.overlapHomV_surjective ℓ) g
  refine ⟨C.equivU ℓ u, ?_⟩
  show (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (C.equivU ℓ u)) = _
  rw [MulEquiv.symm_apply_apply]

/-- The relation quotient `Γ̃ᵐᵒᵖ / relationSubgroup ℓ`. -/
private abbrev DeckQuotient (ℓ : ℤ) : Type := DeckGroupᵐᵒᵖ ⧸ (relationSubgroup ℓ).op

/-- The cusp relations hold after the sheared cusp inclusion: the torus–meridian closure maps
into `relationSubgroup ℓ`. -/
private theorem torusMeridianClosure_le_comap (ℓ : ℤ) :
    torusMeridianClosure ≤ (relationSubgroup ℓ).comap (cuspInclusion.comp (shearConj ℓ)) := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, Subgroup.mem_comap, MonoidHom.comp_apply]
  · rw [CuspData.cuspInclusion_shearConj_cTrans]; exact dTrans_ew_mem ℓ
  · rw [CuspData.cuspInclusion_shearConj_cTrans]; exact dTrans_eδ_mem ℓ
  · rw [CuspData.cuspInclusion_shearConj_cLift₀]; exact meridianRelator_mem ℓ

/-- The quotient map on `π₁(U) = Γ̃ᵐᵒᵖ`. -/
private def quotU (C : CuspData) (ℓ : ℤ) : (C.cover ℓ).UGroup →* DeckQuotient ℓ :=
  (QuotientGroup.mk' _).comp (C.equivU ℓ).toMonoidHom

/-- The quotient map on the collar group, through the sheared cusp inclusion. -/
private def quotO (ℓ : ℤ) (C : CuspData) :
    FundamentalGroup (MappingTorus × Collar) cuspBase →* DeckQuotient ℓ :=
  (QuotientGroup.mk' _).comp
    ((MonoidHom.op (cuspInclusion.comp (shearConj ℓ))).comp (collarGroupEquiv C.R C.R_pos).toMonoidHom)

private theorem collarHom_ker_le_quotO_ker (C : CuspData) (ℓ : ℤ) :
    C.collarHom.ker ≤ (quotO ℓ C).ker := by
  intro b hb
  rw [MonoidHom.mem_ker] at hb ⊢
  have h := torusMeridianClosure_le_comap ℓ ((C.collar_ker b).mp hb)
  simp only [quotO, MonoidHom.comp_apply, QuotientGroup.mk'_apply, MulEquiv.coe_toMonoidHom]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_op.mpr h)

/-- The quotient map on `π₁(N₀)`, lifted through the surjective collar inclusion. -/
private def quotCap (C : CuspData) (ℓ : ℤ) :
    FundamentalGroup C.Cap (C.collar cuspBase) →* DeckQuotient ℓ :=
  C.collarHom.liftOfSurjective C.collar_surjective ⟨quotO ℓ C, collarHom_ker_le_quotO_ker C ℓ⟩

private theorem quotCap_collarHom (C : CuspData) (ℓ : ℤ)
    (b : FundamentalGroup (MappingTorus × Collar) cuspBase) :
    quotCap C ℓ (C.collarHom b) = quotO ℓ C b :=
  C.collarHom.liftOfRightInverse_comp_apply _ _ _ b

/-- The quotient map on `π₁(V)`. -/
private def quotV (C : CuspData) (ℓ : ℤ) : (C.cover ℓ).VGroup →* DeckQuotient ℓ :=
  (quotCap C ℓ).comp (C.equivV ℓ).toMonoidHom

/-- The van Kampen cocone condition for the quotient maps. -/
private theorem quot_compatible (C : CuspData) (ℓ : ℤ) :
    (C.cover ℓ).Compatible (quotU C ℓ) (quotV C ℓ) := by
  ext a
  obtain ⟨b, rfl⟩ :=
    FundamentalGroup.mapOfEq_homeomorph_surjective (C.homeoO ℓ) (C.homeoO_cuspBase ℓ) a
  simp only [MonoidHom.comp_apply, quotU, quotV, MulEquiv.coe_toMonoidHom]
  rw [C.equivU_overlapHomU, C.equivV_overlapHomV, quotCap_collarHom, C.equivO_mapOfEq_homeoO]
  simp only [quotO, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.op_apply_apply,
    Function.comp_apply]
  rw [collarGroupEquiv_map_shear, MulOpposite.unop_op, CuspData.shearConj_shearConj_neg]

/-- The lift of the quotient maps to `π₁(X_ℓ)`. -/
private def quotLift (C : CuspData) (ℓ : ℤ) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) →* DeckQuotient ℓ :=
  (C.cover ℓ).characterLift (quotU C ℓ) (quotV C ℓ) (quot_compatible C ℓ)

theorem deckInclusion_kernel (C : CuspData) (ℓ : ℤ) :
    (deckInclusion C ℓ).ker = (relationSubgroup ℓ).op := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_op]
  constructor
  · intro h
    have hL := DFunLike.congr_fun ((C.cover ℓ).characterLift_comp_inclusionHomU (quotU C ℓ)
      (quotV C ℓ) (quot_compatible C ℓ)) ((C.equivU ℓ).symm g)
    simp only [MonoidHom.comp_apply] at hL
    have h' : (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm g) = 1 := h
    rw [h', map_one] at hL
    simp only [quotU, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      QuotientGroup.mk'_apply] at hL
    exact Subgroup.mem_op.mp ((QuotientGroup.eq_one_iff _).mp hL.symm)
  · intro h
    exact (C.mem_inclusionKernel ℓ g.unop).mp (C.relationSubgroup_le_inclusionKernel ℓ h)

/-- **Van Kampen**: `π₁(X_ℓ) ≃* Γ̃ᵐᵒᵖ / relationSubgroup ℓ`. -/
def fundamentalGroupDeckQuotientEquiv (C : CuspData) (ℓ : ℤ) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) ≃* DeckGroupᵐᵒᵖ ⧸ (relationSubgroup ℓ).op :=
  (QuotientGroup.quotientKerEquivOfSurjective (deckInclusion C ℓ)
    (deckInclusion_surjective C ℓ)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (deckInclusion_kernel C ℓ))

private theorem fundamentalGroupDeckQuotientEquiv_deckInclusion (C : CuspData) (ℓ : ℤ)
    (g : DeckGroupᵐᵒᵖ) :
    fundamentalGroupDeckQuotientEquiv C ℓ (deckInclusion C ℓ g) = QuotientGroup.mk g := by
  rw [fundamentalGroupDeckQuotientEquiv, MulEquiv.trans_apply]
  have : (QuotientGroup.quotientKerEquivOfSurjective (deckInclusion C ℓ)
      (deckInclusion_surjective C ℓ)).symm (deckInclusion C ℓ g) = QuotientGroup.mk g := by
    rw [MulEquiv.symm_apply_eq]; rfl
  rw [this]; rfl

/-! ## The relation quotient as the reduced group -/

/-- The image of a deck transformation in the relation quotient. -/
private abbrev deckMk (ℓ : ℤ) (d : DeckGroup) : DeckQuotient ℓ := QuotientGroup.mk (MulOpposite.op d)

private theorem deckMk_mul (ℓ : ℤ) (a b : DeckGroup) : deckMk ℓ (a * b) = deckMk ℓ b * deckMk ℓ a := by
  rw [deckMk, MulOpposite.op_mul, QuotientGroup.mk_mul]

private theorem deckMk_zpow (ℓ : ℤ) (a : DeckGroup) (n : ℤ) : deckMk ℓ (a ^ n) = deckMk ℓ a ^ n := by
  rw [deckMk, MulOpposite.op_zpow, QuotientGroup.mk_zpow]

private theorem deckMk_pow (ℓ : ℤ) (a : DeckGroup) (n : ℕ) : deckMk ℓ (a ^ n) = deckMk ℓ a ^ n := by
  rw [deckMk, MulOpposite.op_pow, QuotientGroup.mk_pow]

private theorem deckMk_inv (ℓ : ℤ) (a : DeckGroup) : deckMk ℓ a⁻¹ = (deckMk ℓ a)⁻¹ := by
  rw [deckMk, MulOpposite.op_inv, QuotientGroup.mk_inv]

private theorem deckMk_eq (ℓ : ℤ) {a b : DeckGroup} (h : b * a⁻¹ ∈ relationSubgroup ℓ) :
    deckMk ℓ a = deckMk ℓ b := by
  refine QuotientGroup.eq.mpr (Subgroup.mem_op.mpr ?_)
  simpa only [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op] using h

private theorem deckMk_eq_one (ℓ : ℤ) {a : DeckGroup} (h : a ∈ relationSubgroup ℓ) : deckMk ℓ a = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_op.mpr h)

private theorem A₁_mulVec_zero (l : Λ) : (A₁.mulVec l) 0 = l 0 := by
  simp [A₁, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem A₂_mulVec_zero (l : Λ) : (A₂.mulVec l) 0 = l 0 := by
  simp [A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem v₁_zero : v₁ 0 = 1 := by decide

private theorem v₂_zero : v₂ 0 = -1 := by decide

private theorem eγ_zero : eγ 0 = 1 := by decide

/-- Modulo the relations a translation is the power `c^{γ(l)}` of the surviving translation. -/
private theorem deckMk_dTrans (ℓ : ℤ) (l : Λ) : deckMk ℓ (dTrans l) = deckMk ℓ (dTrans eγ) ^ (l 0) := by
  rw [← deckMk_zpow, ← dTrans_zsmul]
  refine deckMk_eq ℓ ?_
  rw [← dTrans_neg, ← dTrans_add]
  exact dTrans_mem_of_charge_zero ℓ _ (by simp [eγ])

private theorem deckMk_commute₁ (ℓ : ℤ) :
    deckMk ℓ (dTrans eγ) * deckMk ℓ dLift₁ = deckMk ℓ dLift₁ * deckMk ℓ (dTrans eγ) := by
  have h : dLift₁ * dTrans eγ = dTrans (A₁.mulVec eγ) * dLift₁ := by
    rw [← dLift₁_conj]; group
  rw [← deckMk_mul, h, deckMk_mul, deckMk_dTrans ℓ (A₁.mulVec eγ), A₁_mulVec_zero, eγ_zero, zpow_one]

private theorem deckMk_commute₂ (ℓ : ℤ) :
    deckMk ℓ (dTrans eγ) * deckMk ℓ dLift₂ = deckMk ℓ dLift₂ * deckMk ℓ (dTrans eγ) := by
  have h : dLift₂ * dTrans eγ = dTrans (A₂.mulVec eγ) * dLift₂ := by
    rw [← dLift₂_conj]; group
  rw [← deckMk_mul, h, deckMk_mul, deckMk_dTrans ℓ (A₂.mulVec eγ), A₂_mulVec_zero, eγ_zero, zpow_one]

private theorem deckMk_pow_three (ℓ : ℤ) : deckMk ℓ dLift₁ ^ 3 = deckMk ℓ (dTrans eγ) := by
  rw [← deckMk_pow, dLift₁_pow_three, deckMk_dTrans, v₁_zero, zpow_one]

private theorem deckMk_pow_four (ℓ : ℤ) : deckMk ℓ dLift₂ ^ 4 = (deckMk ℓ (dTrans eγ))⁻¹ := by
  rw [← deckMk_pow, dLift₂_pow_four, deckMk_dTrans, v₂_zero, zpow_neg_one]

private theorem deckMk_lift₂_mul_lift₁ (ℓ : ℤ) : deckMk ℓ dLift₂ * deckMk ℓ dLift₁ = deckMk ℓ (dTrans eγ) ^ ℓ := by
  rw [← deckMk_mul]
  have h : deckMk ℓ (dTrans (ℓ • eγ)) = deckMk ℓ (dLift₁ * dLift₂) := by
    refine deckMk_eq ℓ ?_
    have := meridianRelator_mem ℓ
    rw [meridianRelator, dLift₀_eq] at this
    have h' := (relationSubgroup ℓ).inv_mem this
    simpa only [mul_inv_rev, inv_inv] using h'
  rw [← h, deckMk_dTrans]
  simp [eγ]

private theorem deckMk_lift₁_mul_lift₂ (ℓ : ℤ) : deckMk ℓ dLift₁ * deckMk ℓ dLift₂ = deckMk ℓ (dTrans eγ) ^ ℓ := by
  have hc : Commute (deckMk ℓ (dTrans eγ) ^ ℓ) (deckMk ℓ dLift₁) :=
    Commute.zpow_left (deckMk_commute₁ ℓ) ℓ
  rw [← deckMk_lift₂_mul_lift₁] at hc ⊢
  have h := hc.eq
  rw [← mul_assoc] at h
  exact (mul_right_cancel h).symm

/-- The generators `c, x, y` in the relation quotient. -/
private def deckQuotientGenerators (ℓ : ℤ) : Fin 3 → DeckGroupᵐᵒᵖ ⧸ (relationSubgroup ℓ).op :=
  fun i : Fin 3 =>
    QuotientGroup.mk (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i))

private theorem deckQuotientGenerators_relations (ℓ : ℤ) :
    ∀ r ∈ reducedRelations ℓ, FreeGroup.lift (deckQuotientGenerators ℓ) r = 1 := by
  have h0 : deckQuotientGenerators ℓ 0 = deckMk ℓ (dTrans eγ) := rfl
  have h1 : deckQuotientGenerators ℓ 1 = deckMk ℓ dLift₁ := rfl
  have h2 : deckQuotientGenerators ℓ 2 = deckMk ℓ dLift₂ := rfl
  rintro r (rfl | rfl | rfl | rfl | rfl) <;>
    simp only [map_mul, map_inv, map_pow, map_zpow, FreeGroup.lift_apply_of, h0, h1, h2]
  · rw [deckMk_commute₁]; group
  · rw [deckMk_commute₂]; group
  · rw [deckMk_pow_three]; group
  · rw [deckMk_pow_four]; group
  · rw [deckMk_lift₁_mul_lift₂]; group

/-- The comparison `G_p → Γ̃ᵐᵒᵖ / relationSubgroup ℓ`: `c ↦ t_{γ̃}`, `x ↦ ã₁`, `y ↦ ã₂`. -/
def reducedPresentationToDeckQuotient (ℓ : ℤ) :
    ReducedGroup ℓ →* DeckGroupᵐᵒᵖ ⧸ (relationSubgroup ℓ).op :=
  PresentedGroup.toGroup (f := fun i : Fin 3 =>
    QuotientGroup.mk (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i)))
    (deckQuotientGenerators_relations ℓ)

/-! ### Surjectivity of the comparison -/

private theorem reducedPresentationToDeckQuotient_of (ℓ : ℤ) (i : Fin 3) :
    reducedPresentationToDeckQuotient ℓ (PresentedGroup.of i) = deckQuotientGenerators ℓ i :=
  PresentedGroup.toGroup.of _

private theorem reducedPresentationToDeckQuotient_surjective (ℓ : ℤ) :
    Function.Surjective (reducedPresentationToDeckQuotient ℓ) := by
  set R := reducedPresentationToDeckQuotient ℓ
  have hc : deckMk ℓ (dTrans eγ) ∈ R.range := ⟨PresentedGroup.of 0, reducedPresentationToDeckQuotient_of ℓ 0⟩
  have hx : deckMk ℓ dLift₁ ∈ R.range := ⟨PresentedGroup.of 1, reducedPresentationToDeckQuotient_of ℓ 1⟩
  have hy : deckMk ℓ dLift₂ ∈ R.range := ⟨PresentedGroup.of 2, reducedPresentationToDeckQuotient_of ℓ 2⟩
  have key : ∀ d : DeckGroup, deckMk ℓ d ∈ R.range := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | hz
      · have : deckMk ℓ ⟨translationHomeo l, _⟩ = deckMk ℓ (dTrans l) := rfl
        rw [this, deckMk_dTrans]
        exact zpow_mem hc _
      · rcases hz with rfl | rfl
        · exact hx
        · exact hy
    | one => exact R.range.one_mem
    | mul a b ha hb iha ihb =>
      have : deckMk ℓ ⟨a * b, mul_mem ha hb⟩ = deckMk ℓ ⟨b, hb⟩ * deckMk ℓ ⟨a, ha⟩ := deckMk_mul ℓ ⟨a, ha⟩ ⟨b, hb⟩
      rw [this]
      exact mul_mem ihb iha
    | inv a ha ih =>
      have : deckMk ℓ ⟨a⁻¹, inv_mem ha⟩ = (deckMk ℓ ⟨a, ha⟩)⁻¹ := deckMk_inv ℓ ⟨a, ha⟩
      rw [this]
      exact inv_mem ih
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact key g.unop

/-! ### Injectivity of the comparison from the open presentation -/

section Reduced

variable (ℓ : ℤ)

private theorem reduced_rel (r : FreeGroup (Fin 3)) (hr : r ∈ reducedRelations ℓ) :
    (PresentedGroup.mk (reducedRelations ℓ) r) = 1 :=
  PresentedGroup.one_of_mem hr

private theorem reduced_commute₁ :
    (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * PresentedGroup.of 0 := by
  have h := reduced_rel ℓ _ (Set.mem_insert _ _)
  simp only [map_mul, map_inv] at h
  have h' : (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 1 *
      (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹ = 1 := h
  calc _ = (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹ * (PresentedGroup.of 1 * PresentedGroup.of 0) := by
          group
    _ = _ := by rw [h', one_mul]

private theorem reduced_commute₂ :
    (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 2 =
      PresentedGroup.of 2 * PresentedGroup.of 0 := by
  have h := reduced_rel ℓ _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  simp only [map_mul, map_inv] at h
  have h' : (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 2 *
      (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 2)⁻¹ = 1 := h
  calc _ = (PresentedGroup.of 0 : ReducedGroup ℓ) * PresentedGroup.of 2 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 2)⁻¹ * (PresentedGroup.of 2 * PresentedGroup.of 0) := by
          group
    _ = _ := by rw [h', one_mul]

private theorem reduced_pow_three :
    (PresentedGroup.of 1 : ReducedGroup ℓ) ^ 3 = PresentedGroup.of 0 := by
  have h := reduced_rel ℓ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  simp only [map_mul, map_inv, map_pow] at h
  have h' : (PresentedGroup.of 1 : ReducedGroup ℓ) ^ 3 * (PresentedGroup.of 0)⁻¹ = 1 := h
  exact mul_inv_eq_one.mp h'

private theorem reduced_pow_four :
    (PresentedGroup.of 2 : ReducedGroup ℓ) ^ 4 = (PresentedGroup.of 0)⁻¹ := by
  have h := reduced_rel ℓ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  simp only [map_mul, map_pow] at h
  have h' : (PresentedGroup.of 2 : ReducedGroup ℓ) ^ 4 * PresentedGroup.of 0 = 1 := h
  exact eq_inv_of_mul_eq_one_left h'

private theorem reduced_mul :
    (PresentedGroup.of 1 : ReducedGroup ℓ) * PresentedGroup.of 2 = PresentedGroup.of 0 ^ ℓ := by
  have h := reduced_rel ℓ _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  simp only [map_mul, map_inv, map_zpow] at h
  have h' : (PresentedGroup.of 1 : ReducedGroup ℓ) * PresentedGroup.of 2 *
      (PresentedGroup.of 0 ^ ℓ)⁻¹ = 1 := h
  exact mul_inv_eq_one.mp h'

private theorem reduced_mul_comm :
    (PresentedGroup.of 2 : ReducedGroup ℓ) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * PresentedGroup.of 2 := by
  have hc : Commute ((PresentedGroup.of 1 : ReducedGroup ℓ) * PresentedGroup.of 2)
      (PresentedGroup.of 1) := by
    rw [reduced_mul]; exact Commute.zpow_left (reduced_commute₁ ℓ) ℓ
  have h := hc.eq
  rw [mul_assoc] at h
  exact mul_left_cancel h

/-- The values of the inverse comparison on the open generators: `t_l ↦ c^{γ(l)}`, `g₁ ↦ x`,
`g₂ ↦ y`, in the opposite group. -/
private def openToReducedGenerators : (Fin 4 → ℤ) ⊕ Fin 2 → (ReducedGroup ℓ)ᵐᵒᵖ
  | Sum.inl l => MulOpposite.op (PresentedGroup.of 0 ^ (l 0))
  | Sum.inr i => MulOpposite.op (if i = 0 then PresentedGroup.of 1 else PresentedGroup.of 2)

private theorem openToReducedGenerators_relations :
    ∀ r ∈ openRelations, FreeGroup.lift (openToReducedGenerators ℓ) r = 1 := by
  have hc₁ (n : ℤ) : Commute ((PresentedGroup.of 0 : ReducedGroup ℓ) ^ n) (PresentedGroup.of 1) :=
    (Commute.zpow_left (reduced_commute₁ ℓ) n)
  have hc₂ (n : ℤ) : Commute ((PresentedGroup.of 0 : ReducedGroup ℓ) ^ n) (PresentedGroup.of 2) :=
    (Commute.zpow_left (reduced_commute₂ ℓ) n)
  rintro r (rfl | ⟨l, m, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl | rfl) <;>
    apply MulOpposite.unop_injective <;>
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, openToReducedGenerators,
      MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_pow, MulOpposite.unop_op,
      MulOpposite.unop_one, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
  · simp
  · rw [Pi.add_apply, zpow_add]; group
  · rw [A₁_mulVec_zero, (hc₁ (l 0)).eq]; group
  · rw [A₂_mulVec_zero, (hc₂ (l 0)).eq]; group
  · rw [v₁_zero, zpow_one, reduced_pow_three]; group
  · rw [v₂_zero, reduced_pow_four]; group

/-- The inverse comparison on the open presentation. -/
private def openToReduced : PresentedGroup openRelations →* (ReducedGroup ℓ)ᵐᵒᵖ :=
  PresentedGroup.toGroup (openToReducedGenerators_relations ℓ)

end Reduced

theorem reducedPresentationToDeckQuotient_bijective (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    Function.Bijective (reducedPresentationToDeckQuotient ℓ) := by
  refine ⟨?_, reducedPresentationToDeckQuotient_surjective ℓ⟩
  set E := MulEquiv.ofBijective openPresentationMap hOpen
  -- the inverse comparison on the deck group
  set Φ : DeckGroup →* (ReducedGroup ℓ)ᵐᵒᵖ := (openToReduced ℓ).comp E.symm.toMonoidHom
  have hΦT (l : Λ) : Φ (dTrans l) = MulOpposite.op (PresentedGroup.of 0 ^ (l 0)) := by
    have : E.symm (dTrans l) = PresentedGroup.of (Sum.inl l) := by
      rw [MulEquiv.symm_apply_eq]; exact (openPresentationMap_translation l).symm
    simp only [Φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, openToReduced,
      PresentedGroup.toGroup.of, openToReducedGenerators]
  have hΦ₁ : Φ dLift₁ = MulOpposite.op (PresentedGroup.of 1) := by
    have : E.symm dLift₁ = PresentedGroup.of (Sum.inr 0) := by
      rw [MulEquiv.symm_apply_eq]; exact openPresentationMap_lifts.1.symm
    simp only [Φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, openToReduced,
      PresentedGroup.toGroup.of, openToReducedGenerators, ↓reduceIte]
  have hΦ₂ : Φ dLift₂ = MulOpposite.op (PresentedGroup.of 2) := by
    have : E.symm dLift₂ = PresentedGroup.of (Sum.inr 1) := by
      rw [MulEquiv.symm_apply_eq]; exact openPresentationMap_lifts.2.symm
    simp only [Φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, openToReduced,
      PresentedGroup.toGroup.of, openToReducedGenerators, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
  -- `Φ` kills the cusp relations
  have hN : relationSubgroup ℓ ≤ Φ.ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro x (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, MonoidHom.mem_ker]
    · rw [hΦT]; simp [ew]
    · rw [hΦT]; simp [eδ]
    · have hℓ : (ℓ • eγ) 0 = ℓ := by simp [eγ]
      rw [meridianRelator, dLift₀_eq, map_mul, map_inv, map_mul, hΦT, hΦ₁, hΦ₂,
        ← MulOpposite.op_mul, reduced_mul_comm, reduced_mul, hℓ, mul_inv_cancel]
  -- the inverse on the relation quotient
  set Ψ : DeckGroupᵐᵒᵖ ⧸ (relationSubgroup ℓ).op →* ReducedGroup ℓ :=
    QuotientGroup.lift (relationSubgroup ℓ).op
      ((MulEquiv.opOp (ReducedGroup ℓ)).symm.toMonoidHom.comp (MonoidHom.op Φ))
      (fun g hg => by
        have := hN (Subgroup.mem_op.mp hg)
        rw [MonoidHom.mem_ker] at this
        simp [this])
  have hΨ (d : DeckGroup) : Ψ (QuotientGroup.mk (MulOpposite.op d)) = (Φ d).unop := rfl
  have hleft : Ψ.comp (reducedPresentationToDeckQuotient ℓ) = MonoidHom.id _ := by
    refine PresentedGroup.ext fun i => ?_
    rw [MonoidHom.comp_apply, reducedPresentationToDeckQuotient_of, MonoidHom.id_apply]
    fin_cases i
    · show Ψ (QuotientGroup.mk (MulOpposite.op (dTrans eγ))) = _
      rw [hΨ, hΦT, MulOpposite.unop_op, eγ_zero, zpow_one]; rfl
    · show Ψ (QuotientGroup.mk (MulOpposite.op dLift₁)) = _
      rw [hΨ, hΦ₁, MulOpposite.unop_op]; rfl
    · show Ψ (QuotientGroup.mk (MulOpposite.op dLift₂)) = _
      rw [hΨ, hΦ₂, MulOpposite.unop_op]; rfl
  intro a b hab
  have := congrArg Ψ hab
  rwa [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hleft, MonoidHom.id_apply,
    MonoidHom.id_apply] at this

/-! ## The presentation isomorphism -/

/-- **The presentation of `π₁(X_ℓ)`**: `Ω : π₁(X_ℓ) ≃* G_p`. -/
def fundamentalGroupPresentation (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) ≃* ReducedGroup ℓ :=
  (fundamentalGroupDeckQuotientEquiv C ℓ).trans
    (MulEquiv.ofBijective (reducedPresentationToDeckQuotient ℓ)
      (reducedPresentationToDeckQuotient_bijective ℓ hOpen)).symm

private theorem fundamentalGroupPresentation_generator (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) (i : Fin 3) :
    fundamentalGroupPresentation C ℓ hOpen
      (deckInclusion C ℓ (MulOpposite.op ((![dTrans eγ, dLift₁, dLift₂] : Fin 3 → DeckGroup) i))) =
    (PresentedGroup.of i : ReducedGroup ℓ) := by
  rw [fundamentalGroupPresentation, MulEquiv.trans_apply,
    fundamentalGroupDeckQuotientEquiv_deckInclusion, MulEquiv.symm_apply_eq,
    MulEquiv.ofBijective_apply, reducedPresentationToDeckQuotient_of]
  rfl

theorem fundamentalGroupPresentation_translation (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    fundamentalGroupPresentation C ℓ hOpen
      ((C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op (dTrans eγ)))) =
    (PresentedGroup.of 0 : ReducedGroup ℓ) :=
  fundamentalGroupPresentation_generator C ℓ hOpen 0

theorem fundamentalGroupPresentation_firstLift (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    fundamentalGroupPresentation C ℓ hOpen
      ((C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op (dLift₁)))) =
    (PresentedGroup.of 1 : ReducedGroup ℓ) :=
  fundamentalGroupPresentation_generator C ℓ hOpen 1

theorem fundamentalGroupPresentation_secondLift (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) :
    fundamentalGroupPresentation C ℓ hOpen
      ((C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op (dLift₂)))) =
    (PresentedGroup.of 2 : ReducedGroup ℓ) :=
  fundamentalGroupPresentation_generator C ℓ hOpen 2

theorem fundamentalGroupPresentation_deckInclusion (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) (g : DeckGroupᵐᵒᵖ) :
    reducedPresentationToDeckQuotient ℓ (fundamentalGroupPresentation C ℓ hOpen (deckInclusion C ℓ g)) =
    QuotientGroup.mk g := by
  rw [fundamentalGroupPresentation, MulEquiv.trans_apply,
    fundamentalGroupDeckQuotientEquiv_deckInclusion]
  exact (MulEquiv.ofBijective (reducedPresentationToDeckQuotient ℓ)
    (reducedPresentationToDeckQuotient_bijective ℓ hOpen)).apply_symm_apply _

/-! ## The cyclic coordinate of `G_p` -/

section Cyclic

variable (ℓ : ℤ)

private theorem p_cast_eq_zero : ((p ℓ : ℤ) : ZMod (p ℓ).natAbs) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)

private theorem cyclicGenerators_relations :
    ∀ r ∈ reducedRelations ℓ, FreeGroup.lift (fun i : Fin 3 =>
      Multiplicative.ofAdd ((![3, 1, 3 * ℓ - 1] : Fin 3 → ℤ) i : ZMod (p ℓ).natAbs)) r = 1 := by
  rintro r (rfl | rfl | rfl | rfl | rfl) <;>
    apply Multiplicative.toAdd.injective <;>
    simp only [map_mul, map_inv, map_pow, map_zpow, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv,
      toAdd_pow, toAdd_zpow, toAdd_ofAdd, toAdd_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, nsmul_eq_mul, zsmul_eq_mul] <;>
    push_cast
  · ring
  · ring
  · ring
  · rw [← p_cast_eq_zero ℓ, p_eq]; push_cast; ring
  · ring

/-- **The cyclic character** `ψ : G_p → ℤ/|p|`: `c ↦ 3`, `x ↦ 1`, `y ↦ 3ℓ - 1`. -/
def cyclicCharacter (ℓ : ℤ) : ReducedGroup ℓ →* Multiplicative (ZMod (p ℓ).natAbs) :=
  PresentedGroup.toGroup (f := fun i : Fin 3 =>
    Multiplicative.ofAdd ((![3, 1, 3 * ℓ - 1] : Fin 3 → ℤ) i : ZMod (p ℓ).natAbs))
    (cyclicGenerators_relations ℓ)

theorem cyclicCharacter_generators (ℓ : ℤ) (i : Fin 3) :
    cyclicCharacter ℓ (PresentedGroup.of i) =
    Multiplicative.ofAdd ((![3, 1, 3 * ℓ - 1] : Fin 3 → ℤ) i : ZMod (p ℓ).natAbs) :=
  PresentedGroup.toGroup.of _

/-- `y = x^{3ℓ-1}` in `G_p`. -/
private theorem reduced_y_eq :
    (PresentedGroup.of 2 : ReducedGroup ℓ) = PresentedGroup.of 1 ^ (3 * ℓ - 1) := by
  have h := reduced_mul ℓ
  rw [← reduced_pow_three ℓ, ← zpow_natCast, ← zpow_mul] at h
  calc (PresentedGroup.of 2 : ReducedGroup ℓ)
      = (PresentedGroup.of 1)⁻¹ * (PresentedGroup.of 1 * PresentedGroup.of 2) := by group
    _ = PresentedGroup.of 1 ^ (3 * ℓ - 1) := by
      rw [h, ← zpow_neg_one, ← zpow_add]; congr 1; push_cast; ring

/-- `x^p = 1` in `G_p`. -/
private theorem reduced_x_pow_p : (PresentedGroup.of 1 : ReducedGroup ℓ) ^ p ℓ = 1 := by
  have h := reduced_pow_four ℓ
  rw [reduced_y_eq, ← reduced_pow_three ℓ, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
    ← zpow_neg] at h
  push_cast at h
  rw [show p ℓ = (3 * ℓ - 1) * 4 - -3 by rw [p_eq]; ring, zpow_sub, h, mul_inv_cancel]

/-- `G_p` is generated by `x`. -/
private theorem reduced_mem_zpowers (g : ReducedGroup ℓ) :
    g ∈ Subgroup.zpowers (PresentedGroup.of 1 : ReducedGroup ℓ) := by
  have hle : Subgroup.closure (Set.range (PresentedGroup.of (rels := reducedRelations ℓ))) ≤
      Subgroup.zpowers (PresentedGroup.of 1 : ReducedGroup ℓ) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨3, ?_⟩
      show (PresentedGroup.of 1 : ReducedGroup ℓ) ^ (3 : ℤ) = PresentedGroup.of 0
      exact_mod_cast reduced_pow_three ℓ
    · exact Subgroup.mem_zpowers _
    · refine ⟨3 * ℓ - 1, ?_⟩
      show (PresentedGroup.of 1 : ReducedGroup ℓ) ^ (3 * ℓ - 1) = PresentedGroup.of 2
      exact (reduced_y_eq ℓ).symm
  rw [PresentedGroup.closure_range_of] at hle
  exact hle (Subgroup.mem_top g)

private theorem cyclicCharacter_x_zpow (n : ℤ) :
    cyclicCharacter ℓ ((PresentedGroup.of 1 : ReducedGroup ℓ) ^ n) =
      Multiplicative.ofAdd (n : ZMod (p ℓ).natAbs) := by
  rw [map_zpow, cyclicCharacter_generators, ← ofAdd_zsmul]
  simp

end Cyclic

set_option linter.unusedVariables false in
theorem cyclicCharacter_bijective (ℓ : ℤ) (hp : p ℓ ≠ 0) :
    Function.Bijective (cyclicCharacter ℓ) := by
  refine ⟨(injective_iff_map_eq_one _).mpr fun g hg => ?_, fun m => ?_⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (reduced_mem_zpowers ℓ g)
    rw [cyclicCharacter_x_zpow, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natAbs_dvd] at hg
    obtain ⟨k, rfl⟩ := hg
    rw [zpow_mul, reduced_x_pow_p, one_zpow]
  · obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd m)
    exact ⟨PresentedGroup.of 1 ^ k, by rw [cyclicCharacter_x_zpow, hk]; rfl⟩

/-- The cyclic coordinate `G_p ≃* ℤ/|p|`. -/
def cyclicCoordinate (ℓ : ℤ) (hp : p ℓ ≠ 0) :
    ReducedGroup ℓ ≃* Multiplicative (ZMod (p ℓ).natAbs) :=
  MulEquiv.ofBijective (cyclicCharacter ℓ) (cyclicCharacter_bijective ℓ hp)

theorem cyclicCoordinate_symm_one (ℓ : ℤ) (hp : p ℓ ≠ 0) :
    (cyclicCoordinate ℓ hp).symm (Multiplicative.ofAdd (1 : ZMod (p ℓ).natAbs)) =
    (PresentedGroup.of 1 : ReducedGroup ℓ) := by
  rw [MulEquiv.symm_apply_eq, cyclicCoordinate, MulEquiv.ofBijective_apply,
    cyclicCharacter_generators]
  simp

/-- **The cyclic coordinate of `π₁(X_ℓ)`**: `ψ Ω : π₁(X_ℓ) ≃* ℤ/|p|`. -/
def fundamentalGroupCyclicCoordinate (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) (hp : p ℓ ≠ 0) :
    FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) ≃* Multiplicative (ZMod (p ℓ).natAbs) :=
  (fundamentalGroupPresentation C ℓ hOpen).trans (cyclicCoordinate ℓ hp)

theorem fundamentalGroupCyclicCoordinate_symm_one (C : CuspData) (ℓ : ℤ)
    (hOpen : Function.Bijective openPresentationMap) (hp : p ℓ ≠ 0) :
    (fundamentalGroupCyclicCoordinate C ℓ hOpen hp).symm
      (Multiplicative.ofAdd (1 : ZMod (p ℓ).natAbs)) =
    (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op dLift₁)) := by
  rw [fundamentalGroupCyclicCoordinate, MulEquiv.symm_trans_apply, cyclicCoordinate_symm_one]
  exact (MulEquiv.symm_apply_eq _).mpr (fundamentalGroupPresentation_firstLift C ℓ hOpen).symm

end Center.Native.ForwardFundamentalGroup
