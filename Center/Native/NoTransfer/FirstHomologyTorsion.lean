/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.FirstHomologyTorsion
import Center.Native.ClosedCenterFundamentalGroup

/-!
# Torsion in `H₁(X_ℓ; ℤ)` for `ℓ ≠ 0`, and `H²(X_ℓ; ℤ) ≠ 0`

`π₁(X_ℓ)` is a quotient of the deck group `Γ̃` by a normal subgroup containing the cusp relations
`relationSubgroup ℓ` (`Center/Native/ClosedCenterFundamentalGroup.lean`).  In `Γ̃` the lifts
`x = ã₁`, `y = ã₂` and the translation `c = t_{γ̃}` satisfy `x³ = c`, `y⁴ = c⁻¹` modulo the
translations of charge zero (`dLift₁_pow_three`, `dLift₂_pow_four`), and the meridian relation
`t_{ℓγ̃} ã₀ = 1` with `ã₀ = (xy)⁻¹` says `xy = c^ℓ`.  In any abelian quotient this gives
`c = (xy)^{12} = c^{12ℓ}`, i.e. `c^p = 1` with `p = 12ℓ - 1`: the image of `t_{γ̃}` in `H₁(X_ℓ)`
is `p`-torsion.  It is nonzero because the charge character `π₁(X_ℓ) ↠ ℤ/|p|` sends `t_{γ̃}` to
`12 ≢ 0 (mod |p|)` for `ℓ ≠ 0`.  By the `Ext` half of the universal coefficient theorem
(`Lib/AlgebraicTopology/SingularHomology/FirstHomologyTorsion.lean`), `H²(X_ℓ; ℤ) ≠ 0`.

This is the input the backward route of P10 needs (`Center/Native/NoTransfer.lean`).  It
replaces the sketch of `ITEM-23.md` (f), which read torsion off `π₁(X_ℓ) ↠ ℤ/|p|` together with
finite generation and `H¹ = 0`: a surjection onto `ℤ/|p|` alone gives no torsion (`π₁(S¹) = ℤ`),
and `H¹(X_ℓ) = 0` is not available from the packaging of the page; the torsion element has to be
exhibited, and the group relations do that.

Everything in this module is proved.
-/

noncomputable section

namespace Center.Native

/-! ## The charge-one translation is `p`-torsion in every abelian quotient of `Γ̃/relations` -/

/-- **The relation `c^p = 1`**: a homomorphism from the deck group to a commutative group that
kills the cusp relations of framing `ℓ` sends `t_{γ̃}` to an element of order dividing
`p = 12ℓ - 1`. -/
theorem deckHom_dTrans_eγ_zpow_p_eq_one (ℓ : ℤ) {M : Type*} [CommGroup M] (φ : DeckGroup →* M)
    (hφ : relationSubgroup ℓ ≤ φ.ker) : φ (dTrans eγ) ^ (p ℓ) = 1 := by
  have hK : ∀ l : Λ, l 0 = 0 → φ (dTrans l) = 1 := fun l hl =>
    hφ (dTrans_mem_of_charge_zero ℓ l hl)
  set x := φ dLift₁ with hx
  set y := φ dLift₂ with hy
  set c := φ (dTrans eγ) with hc
  have hx3 : x ^ 3 = c := by
    rw [hx, ← map_pow, dLift₁_pow_three, hc, show v₁ = eγ + (v₁ - eγ) by abel, dTrans_add,
      map_mul, hK _ v₁_sub_eγ_zero, mul_one]
  have hy4 : y ^ 4 = c⁻¹ := by
    rw [hy, ← map_pow, dLift₂_pow_four, hc, ← map_inv, ← dTrans_neg,
      show v₂ = -eγ + (v₂ + eγ) by abel, dTrans_add, map_mul, hK _ v₂_add_eγ_zero, mul_one]
  have hmer : φ (meridianRelator ℓ) = 1 := hφ (meridianRelator_mem ℓ)
  have hxy : x * y = c ^ ℓ := by
    rw [meridianRelator, map_mul, dLift₀_eq, map_inv, map_mul, dTrans_zsmul, map_zpow,
      ← hc, ← hx, ← hy] at hmer
    exact (mul_inv_eq_one.mp hmer).symm
  have h12 : (x * y) ^ (12 : ℕ) = c := by
    calc (x * y) ^ (12 : ℕ) = (x ^ 3) ^ 4 * (y ^ 4) ^ 3 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = c ^ 4 * (c⁻¹) ^ 3 := by rw [hx3, hy4]
      _ = c := by group
  have hc12 : c ^ (ℓ * 12) = c := by
    rw [zpow_mul, ← hxy, zpow_ofNat, h12]
  rw [p_eq, show 12 * ℓ - 1 = ℓ * 12 - 1 by ring, zpow_sub_one, hc12, mul_inv_cancel]

/-- For `ℓ ≠ 0` the charge character modulo `|p|` does not kill `t_{γ̃}` (its charge is `12`,
and `|12ℓ - 1| ∤ 12` unless `ℓ = 0`). -/
theorem deckCharacterMod_dTrans_eγ_ne_one (ℓ : ℤ) (hℓ : ℓ ≠ 0) :
    deckCharacterMod ℓ (dTrans eγ) ≠ 1 := by
  intro h
  rw [deckCharacterMod_apply, deckCharacter_dTrans, toAdd_ofAdd] at h
  have h12 : ((12 * eγ 0 : ℤ) : ZMod (p ℓ).natAbs) = 0 := by
    have := congrArg Multiplicative.toAdd h
    simpa using this
  have heγ : eγ 0 = 1 := by simp [eγ]
  rw [heγ, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h12
  have hdvd : (p ℓ).natAbs ∣ 12 := by
    have := h12
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) by norm_num, Int.natCast_dvd_natCast] at this
    exact this
  have hle : (p ℓ).natAbs ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
  rw [p_eq] at hle hdvd
  have hℓ1 : ℓ = 1 := by omega
  subst hℓ1
  norm_num at hdvd

/-! ## The torsion element of `π₁(X_ℓ)` -/

namespace CuspData

variable (C : CuspData) (ℓ : ℤ)

/-- The deck group mapped to `π₁(X_ℓ)` through `π₁(X°) ≃ Γ̃ᵐᵒᵖ` and the inclusion of the chart
`U = X°` (an anti-homomorphism, because of the opposite). -/
def deckToClosed (d : DeckGroup) : FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) :=
  (C.cover ℓ).inclusionHomU ((C.equivU ℓ).symm (MulOpposite.op d))

theorem deckToClosed_mul (d₁ d₂ : DeckGroup) :
    C.deckToClosed ℓ (d₁ * d₂) = C.deckToClosed ℓ d₂ * C.deckToClosed ℓ d₁ := by
  unfold deckToClosed
  rw [MulOpposite.op_mul, map_mul, map_mul]
  rfl

theorem deckToClosed_one : C.deckToClosed ℓ 1 = 1 := by
  unfold deckToClosed
  rw [MulOpposite.op_one, map_one, map_one]
  rfl

theorem deckToClosed_eq_one_of_mem (d : DeckGroup) (hd : d ∈ relationSubgroup ℓ) :
    C.deckToClosed ℓ d = 1 :=
  (C.mem_inclusionKernel ℓ d).mp (C.relationSubgroup_le_inclusionKernel ℓ hd)

/-- A homomorphism from `π₁(X_ℓ)` to a commutative group, pulled back to the deck group (a
homomorphism, the target being commutative). -/
def deckHomOfComm {M : Type*} [CommGroup M]
    (φ : FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) →* M) : DeckGroup →* M where
  toFun d := φ (C.deckToClosed ℓ d)
  map_one' := by rw [deckToClosed_one, map_one]
  map_mul' d₁ d₂ := by rw [deckToClosed_mul, map_mul, mul_comm]

theorem deckHomOfComm_apply {M : Type*} [CommGroup M]
    (φ : FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) →* M) (d : DeckGroup) :
    C.deckHomOfComm ℓ φ d = φ (C.deckToClosed ℓ d) := rfl

theorem relationSubgroup_le_ker_deckHomOfComm {M : Type*} [CommGroup M]
    (φ : FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) →* M) :
    relationSubgroup ℓ ≤ (C.deckHomOfComm ℓ φ).ker := by
  intro d hd
  rw [MonoidHom.mem_ker, deckHomOfComm_apply, C.deckToClosed_eq_one_of_mem ℓ d hd, map_one]

/-- The image of the translation `t_{γ̃}` in `π₁(X_ℓ)`: the torsion element. -/
def torsionLoop : FundamentalGroup (C.cap.Glued ℓ) (C.basePoint ℓ) :=
  C.deckToClosed ℓ (dTrans eγ)

/-- **`t_{γ̃}^p` dies in the abelianization of `π₁(X_ℓ)`.** -/
theorem abelianization_torsionLoop_zpow :
    Abelianization.of (C.torsionLoop ℓ ^ (p ℓ)) = 1 := by
  rw [map_zpow]
  exact deckHom_dTrans_eγ_zpow_p_eq_one ℓ (C.deckHomOfComm ℓ Abelianization.of)
    (C.relationSubgroup_le_ker_deckHomOfComm ℓ Abelianization.of)

/-- The character of `π₁(X_ℓ)` restricted along the deck group is the charge character. -/
theorem fundamentalGroupCharacter_deckToClosed (d : DeckGroup) :
    C.fundamentalGroupCharacter ℓ (C.deckToClosed ℓ d) = deckCharacterMod ℓ d := by
  have h := DFunLike.congr_fun ((C.cover ℓ).characterLift_comp_inclusionHomU (C.charU ℓ)
    (C.charV ℓ) (C.compatible ℓ)) ((C.equivU ℓ).symm (MulOpposite.op d))
  calc C.fundamentalGroupCharacter ℓ (C.deckToClosed ℓ d)
      = C.charU ℓ ((C.equivU ℓ).symm (MulOpposite.op d)) := h
    _ = deckCharacterMod ℓ d := by simp [charU]

/-- **The torsion loop is not killed by the character** for `ℓ ≠ 0`. -/
theorem fundamentalGroupCharacter_torsionLoop_ne_one (hℓ : ℓ ≠ 0) :
    C.fundamentalGroupCharacter ℓ (C.torsionLoop ℓ) ≠ 1 := by
  rw [torsionLoop, fundamentalGroupCharacter_deckToClosed]
  exact deckCharacterMod_dTrans_eγ_ne_one ℓ hℓ

/-- **`H₁(X_ℓ; ℤ)` has a nonzero element of order dividing `p`** for `ℓ ≠ 0` (Hurewicz). -/
theorem hurewiczFunction_torsionLoop (hℓ : ℓ ≠ 0) :
    SingularChains.hurewiczFunction (C.basePoint ℓ) (C.torsionLoop ℓ) ≠ 0 ∧
      p ℓ • SingularChains.hurewiczFunction (C.basePoint ℓ) (C.torsionLoop ℓ) = 0 :=
  SingularChains.hurewiczFunction_torsion (C.basePoint ℓ) (C.torsionLoop ℓ) (p ℓ)
    (C.abelianization_torsionLoop_zpow ℓ) (C.fundamentalGroupCharacter ℓ)
    (C.fundamentalGroupCharacter_torsionLoop_ne_one ℓ hℓ)

/-- **`H²(X_ℓ; ℤ) ≠ 0` for `ℓ ≠ 0`** (singular cohomology with coefficients in `ULift ℤ`): the
`Ext` half of the universal coefficient theorem applied to the torsion in `H₁(X_ℓ)`. -/
theorem singularCohomology_two_nontrivial (hℓ : ℓ ≠ 0) :
    Nontrivial ((AlgebraicTopology.SingularCochains.complex (C.cap.Glued ℓ)
      (AddCommGrpCat.of (ULift.{0} ℤ))).homology 2) :=
  SingularChains.singularCohomology_two_nontrivial_of_torsion (C.basePoint ℓ) (C.torsionLoop ℓ)
    (p ℓ) (by rw [p_eq]; omega)
    (C.abelianization_torsionLoop_zpow ℓ) (C.fundamentalGroupCharacter ℓ)
    (C.fundamentalGroupCharacter_torsionLoop_ne_one ℓ hℓ)

end CuspData

end Center.Native

end
