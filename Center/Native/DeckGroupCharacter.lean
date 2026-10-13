/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Center.Native.CuspEnd
import Center.Native.EulerClass

/-!
# The charge character of the deck group and the cusp relations

The deck group `Γ̃ = ⟨Λ, ã₁, ã₂⟩` of the open center consists of affine lifts `(z, v) ↦ (g z, A_g v + c)`
(`Center/Native/DeckGroupStructure.lean`).  The charge `γ` of the affine part is additive, because
`γ` is invariant under the monodromy, and takes values in `(1/12) ℤ` on the generators (`t_λ ↦ γ(λ)`,
`ã₁ ↦ 1/3`, `ã₂ ↦ -1/4`), hence on the whole deck group.  This gives the **charge character**

  `deckCharacter : DeckGroup →* Multiplicative ℤ`,   `e ↦ 12 γ(c(e))`,

with `t_λ ↦ 12 γ(λ)`, `ã₁ ↦ 4`, `ã₂ ↦ -3`, `ã₀ ↦ -1` (the fractional Euler number `-1/12` of
`Center/Native/CuspLift.lean`), onto `ℤ` (`ã₁ ã₂ ↦ 1`).

The cusp cap of framing `ℓ` imposes on `π₁(X_ℓ) = Γ̃ *_{⟨ã₀,Λ⟩} π₁(N₀)` the relations
`t_w = t_δ = 1` (the torus `Λ_tor` of the cap) and `t_{ℓγ̃} ã₀ = 1` (the meridian of the sheared
collar, `Center/Native/CuspEndFundamentalGroup.lean`); `relationSubgroup ℓ` is their normal closure
in `Γ̃`.  Two facts about it drive the paper's Proposition 4.2:

* `deckCharacter_relator`: the character takes the value `p = 12ℓ - 1` on the meridian relator, so
  it descends to `Γ̃/relationSubgroup ℓ ↠ ℤ/|p|` (`W2 → W3`, placeholder P6 after van Kampen);
* `relationSubgroup_zero_eq_top`: for `ℓ = 0` the relations kill everything — the hidden-kernel
  closure (`t_u = t_{A₁ w} t_w`, so all of `ker γ` dies), then `x = ã₁`, `y = ã₂` satisfy `xy = 1`,
  `x³ = c`, `y⁴ = c⁻¹` with `c = t_{γ̃}`, forcing `x⁴ = x³`, so `x = y = c = 1`: this is the paper's
  `R₀ ∈ GL₂(ℤ)` read in the group (`W3 → W2`, placeholder P5 after van Kampen).

Everything in this module is proved.
-/

open Matrix

noncomputable section

namespace Center.Native

/-! ## The affine part and the charge -/

/-- The affine part of a homeomorphism of `ℍ × ℝ⁴`, read off at the fibre origin over `i`. -/
def affinePart (e : Total 4 ≃ₜ Total 4) : E 4 := (e (UpperHalfPlane.I, 0)).2

theorem affinePart_of_isAffineLift {e : Total 4 ≃ₜ Total 4} {g : Γ} {c : E 4}
    (h : paperData.IsAffineLift e g c) : affinePart e = c := by
  simp [affinePart, h.1]

/-- The charge `12 γ(c(e))` of the affine part. -/
def deckChargeReal (e : Total 4 ≃ₜ Total 4) : ℝ := 12 * affinePart e 0

theorem deckChargeReal_mul {e₁ e₂ : Total 4 ≃ₜ Total 4} (h₁ : e₁ ∈ paperData.AffineLift)
    (h₂ : e₂ ∈ paperData.AffineLift) :
    deckChargeReal (e₁ * e₂) = deckChargeReal e₁ + deckChargeReal e₂ := by
  obtain ⟨g₁, c₁, h₁⟩ := h₁
  obtain ⟨g₂, c₂, h₂⟩ := h₂
  rw [deckChargeReal, deckChargeReal, deckChargeReal,
    affinePart_of_isAffineLift (paperData.isAffineLift_mul h₁ h₂), affinePart_of_isAffineLift h₁,
    affinePart_of_isAffineLift h₂]
  have := chargeReal_linRepReal g₁ c₂
  rw [chargeReal_γ, chargeReal_γ] at this
  simp only [Pi.add_apply]
  rw [this]; ring

theorem deckChargeReal_one : deckChargeReal 1 = 0 := by
  simp [deckChargeReal, affinePart]

theorem deckChargeReal_translationHomeo (l : Λ) : deckChargeReal (translationHomeo l) = 12 * l 0 := by
  rw [deckChargeReal, affinePart_of_isAffineLift (paperData.translationHomeo_isAffineLift l)]
  rfl

theorem deckChargeReal_liftHomeo₁ : deckChargeReal liftHomeo₁ = 4 := by
  rw [deckChargeReal, affinePart_of_isAffineLift paperData.liftHomeo₁_isAffineLift,
    LatticeData.shift₁, Pi.smul_apply, paperData_v₁]
  simp [realVec, v₁, ε]; norm_num

theorem deckChargeReal_liftHomeo₂ : deckChargeReal liftHomeo₂ = -3 := by
  rw [deckChargeReal, affinePart_of_isAffineLift paperData.liftHomeo₂_isAffineLift,
    LatticeData.shift₂, Pi.smul_apply, paperData_v₂]
  simp [realVec, v₂, ε']; norm_num

theorem deckChargeReal_liftHomeo₀ : deckChargeReal liftHomeo₀ = -1 := by
  rw [deckChargeReal, affinePart_of_isAffineLift paperData.liftHomeo₀_isAffineLift]
  have := chargeReal_cuspShift
  rw [chargeReal_γ] at this
  rw [this]; norm_num

theorem deckChargeReal_inv {e : Total 4 ≃ₜ Total 4} (h : e ∈ paperData.AffineLift) :
    deckChargeReal e⁻¹ = -deckChargeReal e := by
  have := deckChargeReal_mul h (paperData.AffineLift.inv_mem h)
  rw [mul_inv_cancel, deckChargeReal_one] at this
  linarith

/-- The charge of every element of the deck group is an integer. -/
theorem deckChargeReal_int {e : Total 4 ≃ₜ Total 4} (he : e ∈ DeckGroup) :
    ∃ n : ℤ, deckChargeReal e = n := by
  induction he using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, rfl⟩ | hx
    · exact ⟨12 * l 0, by rw [deckChargeReal_translationHomeo]; push_cast; ring⟩
    · rcases hx with rfl | rfl
      · exact ⟨4, by rw [deckChargeReal_liftHomeo₁]; norm_num⟩
      · exact ⟨-3, by rw [deckChargeReal_liftHomeo₂]; norm_num⟩
  | one => exact ⟨0, by rw [deckChargeReal_one]; simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    exact ⟨n + m, by
      rw [deckChargeReal_mul (paperData.deckGroup_le_affineLift hx)
        (paperData.deckGroup_le_affineLift hy), hn, hm]; push_cast; ring⟩
  | inv x hx ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨-n, by rw [deckChargeReal_inv (paperData.deckGroup_le_affineLift hx), hn]; push_cast; ring⟩

/-- **The charge character** `Γ̃ → ℤ`, `e ↦ 12 γ(c(e))`. -/
def deckCharacter : DeckGroup →* Multiplicative ℤ where
  toFun e := Multiplicative.ofAdd ⌊deckChargeReal e⌋
  map_one' := by
    show Multiplicative.ofAdd ⌊deckChargeReal 1⌋ = 1
    rw [deckChargeReal_one]; simp
  map_mul' e₁ e₂ := by
    obtain ⟨n₁, hn₁⟩ := deckChargeReal_int e₁.2
    obtain ⟨n₂, hn₂⟩ := deckChargeReal_int e₂.2
    show Multiplicative.ofAdd ⌊deckChargeReal (e₁ * e₂)⌋ = _
    rw [deckChargeReal_mul (paperData.deckGroup_le_affineLift e₁.2)
      (paperData.deckGroup_le_affineLift e₂.2), hn₁, hn₂, ← Int.cast_add, Int.floor_intCast,
      Int.floor_intCast, Int.floor_intCast, ofAdd_add]

theorem deckCharacter_apply (e : DeckGroup) :
    deckCharacter e = Multiplicative.ofAdd ⌊deckChargeReal e⌋ := rfl

/-! ## The generators as elements of the deck group -/

/-- A lattice translation as an element of the deck group. -/
def dTrans (l : Λ) : DeckGroup := ⟨translationHomeo l, paperData.translationHomeo_mem l⟩

/-- The lift `ã₁` as an element of the deck group. -/
def dLift₁ : DeckGroup := ⟨liftHomeo₁, paperData.liftHomeo₁_mem⟩

/-- The lift `ã₂` as an element of the deck group. -/
def dLift₂ : DeckGroup := ⟨liftHomeo₂, paperData.liftHomeo₂_mem⟩

/-- The cusp lift `ã₀ = (ã₁ ã₂)⁻¹` as an element of the deck group. -/
def dLift₀ : DeckGroup := ⟨liftHomeo₀, paperData.liftHomeo₀_mem⟩

@[simp] theorem dTrans_coe (l : Λ) : (dTrans l : Total 4 ≃ₜ Total 4) = translationHomeo l := rfl
@[simp] theorem dLift₁_coe : (dLift₁ : Total 4 ≃ₜ Total 4) = liftHomeo₁ := rfl
@[simp] theorem dLift₂_coe : (dLift₂ : Total 4 ≃ₜ Total 4) = liftHomeo₂ := rfl
@[simp] theorem dLift₀_coe : (dLift₀ : Total 4 ≃ₜ Total 4) = liftHomeo₀ := rfl

theorem translationHomeo_zero : translationHomeo (0 : Λ) = 1 := by
  refine Homeomorph.ext fun p => ?_
  have h0 : realVec (0 : Λ) = 0 := funext fun i => by simp [realVec]
  show (p.1, p.2 + realVec 0) = p
  rw [h0, add_zero]

/-- The translations as a homomorphism `Λ → Γ̃`. -/
def dTransHom : Multiplicative Λ →* DeckGroup where
  toFun l := dTrans l.toAdd
  map_one' := Subtype.ext translationHomeo_zero
  map_mul' _ _ := Subtype.ext (translationHomeo_add _ _)

theorem dTransHom_apply (l : Λ) : dTransHom (Multiplicative.ofAdd l) = dTrans l := rfl

theorem dTrans_add (l m : Λ) : dTrans (l + m) = dTrans l * dTrans m :=
  Subtype.ext (translationHomeo_add l m)

theorem dTrans_zero : dTrans 0 = 1 := Subtype.ext translationHomeo_zero

theorem dTrans_zsmul (n : ℤ) (l : Λ) : dTrans (n • l) = dTrans l ^ n := by
  rw [← dTransHom_apply, ← dTransHom_apply, ← map_zpow, ofAdd_zsmul]

theorem dTrans_neg (l : Λ) : dTrans (-l) = (dTrans l)⁻¹ := by
  rw [← dTransHom_apply, ← dTransHom_apply, ← map_inv, ofAdd_neg]

theorem dLift₁_pow_three : dLift₁ ^ 3 = dTrans v₁ := Subtype.ext liftHomeo₁_pow_three

theorem dLift₂_pow_four : dLift₂ ^ 4 = dTrans v₂ := Subtype.ext liftHomeo₂_pow_four

theorem dLift₀_eq : dLift₀ = (dLift₁ * dLift₂)⁻¹ := rfl

theorem dLift₁_conj (l : Λ) : dLift₁ * dTrans l * dLift₁⁻¹ = dTrans (A₁.mulVec l) :=
  Subtype.ext (liftHomeo₁_mul_translation l)

/-- The values of the charge character on the generators. -/
theorem deckCharacter_dTrans (l : Λ) : deckCharacter (dTrans l) = Multiplicative.ofAdd (12 * l 0) := by
  have : ⌊deckChargeReal (translationHomeo l)⌋ = 12 * l 0 := by
    rw [deckChargeReal_translationHomeo]
    exact_mod_cast Int.floor_intCast (12 * l 0)
  rw [deckCharacter_apply, dTrans_coe, this]

theorem deckCharacter_dLift₁ : deckCharacter dLift₁ = Multiplicative.ofAdd 4 := by
  rw [deckCharacter_apply, dLift₁_coe, deckChargeReal_liftHomeo₁]; norm_num

theorem deckCharacter_dLift₂ : deckCharacter dLift₂ = Multiplicative.ofAdd (-3) := by
  rw [deckCharacter_apply, dLift₂_coe, deckChargeReal_liftHomeo₂]; norm_num

theorem deckCharacter_dLift₀ : deckCharacter dLift₀ = Multiplicative.ofAdd (-1) := by
  rw [deckCharacter_apply, dLift₀_coe, deckChargeReal_liftHomeo₀]; norm_num

/-- The character is onto `ℤ`: `ã₁ ã₂ ↦ 1`. -/
theorem deckCharacter_dLift₁_mul_dLift₂ :
    deckCharacter (dLift₁ * dLift₂) = Multiplicative.ofAdd 1 := by
  rw [map_mul, deckCharacter_dLift₁, deckCharacter_dLift₂, ← ofAdd_add]; norm_num

theorem deckCharacter_surjective : Function.Surjective deckCharacter := by
  intro n
  refine ⟨(dLift₁ * dLift₂) ^ n.toAdd, ?_⟩
  rw [map_zpow, deckCharacter_dLift₁_mul_dLift₂, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-! ## The cusp relations -/

/-- The meridian relator of the cusp cap with framing `ℓ`: `t_{ℓγ̃} ã₀`. -/
def meridianRelator (ℓ : ℤ) : DeckGroup := dTrans (ℓ • eγ) * dLift₀

/-- The relators imposed by the cusp cap: the torus `Λ_tor = ⟨w̃, δ̃⟩` and the meridian. -/
def cuspRelators (ℓ : ℤ) : Set DeckGroup := {dTrans ew, dTrans eδ, meridianRelator ℓ}

/-- The normal closure of the cusp relations in the deck group. -/
def relationSubgroup (ℓ : ℤ) : Subgroup DeckGroup := Subgroup.normalClosure (cuspRelators ℓ)

instance (ℓ : ℤ) : (relationSubgroup ℓ).Normal := Subgroup.normalClosure_normal

theorem dTrans_ew_mem (ℓ : ℤ) : dTrans ew ∈ relationSubgroup ℓ :=
  Subgroup.subset_normalClosure (by simp [cuspRelators])

theorem dTrans_eδ_mem (ℓ : ℤ) : dTrans eδ ∈ relationSubgroup ℓ :=
  Subgroup.subset_normalClosure (by simp [cuspRelators])

theorem meridianRelator_mem (ℓ : ℤ) : meridianRelator ℓ ∈ relationSubgroup ℓ :=
  Subgroup.subset_normalClosure (by simp [cuspRelators])

/-- **The charge of the meridian relator is `p = 12ℓ - 1`** (eq. (2.18) of the paper). -/
theorem deckCharacter_meridianRelator (ℓ : ℤ) :
    deckCharacter (meridianRelator ℓ) = Multiplicative.ofAdd (p ℓ) := by
  rw [meridianRelator, map_mul, deckCharacter_dTrans, deckCharacter_dLift₀, ← ofAdd_add, p_eq]
  congr 1
  simp [eγ]; ring

/-- The charge character kills the torus relators. -/
theorem deckCharacter_dTrans_ew : deckCharacter (dTrans ew) = 1 := by
  rw [deckCharacter_dTrans]; simp [ew]

theorem deckCharacter_dTrans_eδ : deckCharacter (dTrans eδ) = 1 := by
  rw [deckCharacter_dTrans]; simp [eδ]

/-- The charge character modulo `|p|`, `Γ̃ → ℤ/|p|`. -/
def deckCharacterMod (ℓ : ℤ) : DeckGroup →* Multiplicative (ZMod (p ℓ).natAbs) :=
  (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod (p ℓ).natAbs))).comp deckCharacter

theorem deckCharacterMod_apply (ℓ : ℤ) (e : DeckGroup) :
    deckCharacterMod ℓ e = Multiplicative.ofAdd ((deckCharacter e).toAdd : ZMod (p ℓ).natAbs) := rfl

theorem deckCharacterMod_surjective (ℓ : ℤ) : Function.Surjective (deckCharacterMod ℓ) :=
  fun n => by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective n.toAdd
    obtain ⟨e, he⟩ := deckCharacter_surjective (Multiplicative.ofAdd m)
    exact ⟨e, by rw [deckCharacterMod_apply, he, toAdd_ofAdd, hm]; rfl⟩

/-- **The relators die modulo `|p|`**: the character descends to `Γ̃/relationSubgroup ℓ ↠ ℤ/|p|`. -/
theorem relationSubgroup_le_ker_deckCharacterMod (ℓ : ℤ) :
    relationSubgroup ℓ ≤ (deckCharacterMod ℓ).ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro x (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker]
  · rw [deckCharacterMod_apply, deckCharacter_dTrans_ew, toAdd_one, Int.cast_zero, ofAdd_zero]
  · rw [deckCharacterMod_apply, deckCharacter_dTrans_eδ, toAdd_one, Int.cast_zero, ofAdd_zero]
  · rw [deckCharacterMod_apply, deckCharacter_meridianRelator, toAdd_ofAdd,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)]
    rfl

/-! ## The source framing: the relations kill the deck group -/

theorem A₁_mulVec_ew_add_ew : A₁.mulVec ew + ew = eu := by decide

theorem dTrans_eu_mem (ℓ : ℤ) : dTrans eu ∈ relationSubgroup ℓ := by
  rw [← A₁_mulVec_ew_add_ew, dTrans_add, ← dLift₁_conj]
  exact mul_mem ((inferInstance : (relationSubgroup ℓ).Normal).conj_mem _ (dTrans_ew_mem ℓ) _)
    (dTrans_ew_mem ℓ)

/-- Every lattice vector of charge zero is decomposed on `ũ, w̃, δ̃`. -/
theorem eq_smul_of_charge_zero (l : Λ) (hl : l 0 = 0) :
    l = l 1 • eu + l 2 • ew + l 3 • eδ := by
  funext i
  fin_cases i <;> simp [eu, ew, eδ, hl]

/-- **The hidden-kernel closure** (Lemma 4.1 in the group): every translation by a vector of
charge zero lies in the relation subgroup. -/
theorem dTrans_mem_of_charge_zero (ℓ : ℤ) (l : Λ) (hl : l 0 = 0) :
    dTrans l ∈ relationSubgroup ℓ := by
  rw [eq_smul_of_charge_zero l hl, dTrans_add, dTrans_add, dTrans_zsmul, dTrans_zsmul, dTrans_zsmul]
  exact mul_mem (mul_mem (zpow_mem (dTrans_eu_mem ℓ) _) (zpow_mem (dTrans_ew_mem ℓ) _))
    (zpow_mem (dTrans_eδ_mem ℓ) _)

theorem meridianRelator_zero : meridianRelator 0 = dLift₀ := by
  rw [meridianRelator, zero_smul, dTrans_zero, one_mul]

theorem v₁_sub_eγ_zero : (v₁ - eγ) 0 = 0 := by decide

theorem v₂_add_eγ_zero : (v₂ + eγ) 0 = 0 := by decide

/-- **For the source framing the relations kill the deck group**: `Γ̃/relationSubgroup 0 = 1`
(the paper's `R₀ ∈ GL₂(ℤ)`, Prop. 4.2 at `ℓ₀ = 0`). -/
theorem relationSubgroup_zero_eq_top : relationSubgroup 0 = ⊤ := by
  set N := relationSubgroup 0 with hN
  let π := QuotientGroup.mk' N
  have hmem : ∀ g : DeckGroup, π g = 1 → g ∈ N := fun g hg => (QuotientGroup.eq_one_iff g).mp hg
  have h0 : π dLift₀ = 1 := (QuotientGroup.eq_one_iff _).mpr (meridianRelator_zero ▸ meridianRelator_mem 0)
  have hK : ∀ l : Λ, l 0 = 0 → π (dTrans l) = 1 := fun l hl =>
    (QuotientGroup.eq_one_iff _).mpr (dTrans_mem_of_charge_zero 0 l hl)
  -- the three generators in the quotient
  set x := π dLift₁ with hx
  set y := π dLift₂ with hy
  set c := π (dTrans eγ) with hc
  have hxy : x * y = 1 := by
    rw [hx, hy, ← map_mul, ← inv_inv (dLift₁ * dLift₂), ← dLift₀_eq, map_inv, h0, inv_one]
  have hx3 : x ^ 3 = c := by
    rw [hx, ← map_pow, dLift₁_pow_three, hc,
      show v₁ = eγ + (v₁ - eγ) by abel, dTrans_add, map_mul, hK _ v₁_sub_eγ_zero, mul_one]
  have hy4 : y ^ 4 = c⁻¹ := by
    rw [hy, ← map_pow, dLift₂_pow_four, hc, ← map_inv, ← dTrans_neg,
      show v₂ = -eγ + (v₂ + eγ) by abel, dTrans_add, map_mul, hK _ v₂_add_eγ_zero, mul_one]
  have hyx : y = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  have hx4 : x ^ 4 = c := by
    rw [hyx, inv_pow, _root_.inv_inj] at hy4; exact hy4
  have hx1 : x = 1 := by
    have : x ^ 3 * x = x ^ 3 * 1 := by rw [mul_one, ← pow_succ, hx4, hx3]
    exact mul_left_cancel this
  have hc1 : c = 1 := by rw [← hx3, hx1, one_pow]
  have hy1 : y = 1 := by rw [hyx, hx1, inv_one]
  have hT : ∀ l : Λ, dTrans l ∈ N := fun l => by
    apply hmem
    rw [show l = l 0 • eγ + (l - l 0 • eγ) by abel, dTrans_add, map_mul, dTrans_zsmul, map_zpow,
      ← hc, hc1, one_zpow, one_mul]
    exact hK _ (by simp [eγ])
  -- every generator lies in `N`
  refine top_le_iff.mp fun g hg' => ?_
  clear hg'
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨l, rfl⟩ | hz
    · exact hT l
    · rcases hz with rfl | rfl
      · exact hmem _ hx1
      · exact hmem _ hy1
  | one => exact N.one_mem
  | mul a b ha hb iha ihb => exact N.mul_mem iha ihb
  | inv a ha ih => exact N.inv_mem ih

end Center.Native
