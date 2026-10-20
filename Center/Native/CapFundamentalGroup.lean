/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterFundamentalGroup

/-!
# `π₁(N₀) = Λ̄`: the Lemma 2.6 fields produce the paper's statement

The cap fields `collar_surjective` and `collar_ker` of `CuspData` say that `π₁(N₀)` is the quotient
of `π₁(MT(g₀) × (0,1)) ≅ ⟨ã₀, Λ⟩` by the normal closure of `Λ_tor = ⟨w̃, δ̃⟩` and the meridian `ã₀`.
This module identifies that quotient with `Λ̄ = Λ/Λ_tor ≅ ℤ²` in the basis `(γ̄, ū)` — the first
clause of Lemma 2.6, "`π₁(N₀) = Λ̄`" — so that the two fields are exactly the paper's condition and
are consistent with it:

* every element of `⟨ã₀, Λ⟩` is an affine lift over a power `a₀^k` of the cusp loop, and is
  `ã₀^k t_m` for a unique lattice vector `m` (`exists_eq_liftHomeo₀_zpow_mul_translation`);
* the **bar character** `barCharacter : ⟨ã₀, Λ⟩ →* ℤ²`, `ã₀^k t_m ↦ (m₀, m₁)`, is defined without
  choosing the decomposition — from the affine part and the horocyclic shift `k` — and is additive
  because `M₀` and its powers fix the `γ̃`- and `ũ`-coordinates (`M₀ - I` lands in `Λ_tor`);
* its kernel is the torus–meridian closure and it is onto (`ker_barCharacter`,
  `barCharacter_surjective`), so `⟨ã₀, Λ⟩/⟨⟨Λ_tor, ã₀⟩⟩ ≃* ℤ²` and, through the cap fields,
  **`π₁(N₀, collar ([0,0], 1/2)) ≃* ℤ²`** (`CuspData.capFundamentalGroupEquiv`).

Everything in this module is proved.
-/

open Matrix UpperHalfPlane

noncomputable section

namespace Center.Native

/-! ## Matrices fixing the `Λ̄`-coordinates -/

/-- A real matrix fixes the `Λ̄`-coordinates if it does not change the first two coordinates. -/
def FixesBar (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ x : E 4, (A.mulVec x) 0 = x 0 ∧ (A.mulVec x) 1 = x 1

theorem fixesBar_one : FixesBar 1 := fun x => by simp

theorem FixesBar.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : FixesBar A) (hB : FixesBar B) :
    FixesBar (A * B) := fun x => by
  rw [← Matrix.mulVec_mulVec]
  exact ⟨(hA _).1.trans (hB x).1, (hA _).2.trans (hB x).2⟩

theorem FixesBar.of_mul_eq_one {A B : Matrix (Fin 4) (Fin 4) ℝ} (hA : FixesBar A) (hAB : A * B = 1) :
    FixesBar B := fun x => by
  have h := hA (B.mulVec x)
  rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem fixesBar_M₀ℝ : FixesBar M₀ℝ := fun x => by rw [M₀ℝ_mulVec]; simp

/-- The real monodromy of every element of `⟨a₀⟩` fixes the `Λ̄`-coordinates. -/
theorem fixesBar_linRepReal_of_mem {g : Γ} (hg : g ∈ Subgroup.zpowers a₀) :
    FixesBar (paperData.linRepReal g) := by
  rw [Subgroup.zpowers_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx, paperData_linRepReal_a₀]
    exact fixesBar_M₀ℝ
  | one => rw [paperData.linRepReal_one]; exact fixesBar_one
  | mul x y _ _ hx hy => rw [paperData.linRepReal_mul]; exact hx.mul hy
  | inv x _ hx => exact hx.of_mul_eq_one (paperData.linRepReal_mul_inv x)

/-! ## The structure of the cusp subgroup -/

/-- Every element of the cusp subgroup is an affine lift over a power of the cusp loop. -/
theorem exists_isAffineLift_of_mem_cuspSubgroup {e : Total 4 ≃ₜ Total 4} (he : e ∈ cuspSubgroup) :
    ∃ (g : Γ) (c : E 4), g ∈ Subgroup.zpowers a₀ ∧ paperData.IsAffineLift e g c := by
  induction he using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨l, rfl⟩
    · exact ⟨a₀, _, Subgroup.mem_zpowers a₀, paperData.liftHomeo₀_isAffineLift⟩
    · exact ⟨1, _, one_mem _, paperData.translationHomeo_isAffineLift l⟩
  | one => exact ⟨1, 0, one_mem _, paperData.isAffineLift_one⟩
  | mul x y _ _ hx hy =>
    obtain ⟨g₁, c₁, hg₁, h₁⟩ := hx
    obtain ⟨g₂, c₂, hg₂, h₂⟩ := hy
    exact ⟨g₁ * g₂, _, mul_mem hg₁ hg₂, paperData.isAffineLift_mul h₁ h₂⟩
  | inv x _ hx =>
    obtain ⟨g, c, hg, h⟩ := hx
    exact ⟨g⁻¹, _, inv_mem hg, paperData.isAffineLift_inv h⟩

/-- An affine lift over `a₀^k` in the cusp subgroup is `ã₀^k t_m` for a lattice vector `m`. -/
theorem exists_eq_liftHomeo₀_zpow_mul_translation {e : Total 4 ≃ₜ Total 4} {k : ℤ} {c : E 4}
    (h : paperData.IsAffineLift e (a₀ ^ k) c) : ∃ m : Λ, e = liftHomeo₀ ^ k * translationHomeo m := by
  obtain ⟨c', hc'⟩ := paperData.isAffineLift_zpow paperData.liftHomeo₀_isAffineLift k
  have h1 := paperData.isAffineLift_mul (paperData.isAffineLift_inv hc') h
  rw [inv_mul_cancel] at h1
  obtain ⟨l, hl⟩ := paperData.eq_translationHomeo_of_isAffineLift_one h1
  exact ⟨l, by rw [← hl, mul_inv_cancel_left]⟩

/-! ## The horocyclic shift and the bar character -/

/-- The horocyclic shift of a homeomorphism: `2 (re w(e(i, 0)) - re w(i))`, equal to `k` for an
affine lift over `a₀^k`. -/
def cuspK (e : Total 4 ≃ₜ Total 4) : ℝ :=
  2 * ((cuspCoord (e (UpperHalfPlane.I, 0)).1).re - (cuspCoord UpperHalfPlane.I).re)

theorem cuspK_of_isAffineLift {e : Total 4 ≃ₜ Total 4} {k : ℤ} {c : E 4}
    (h : paperData.IsAffineLift e (a₀ ^ k) c) : cuspK e = k := by
  rw [cuspK, h.1]
  have := congrArg Complex.re (cuspCoord_a₀_zpow k UpperHalfPlane.I)
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re] at this
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_re] at *
  rw [this]; ring

/-- The real bar coordinates: the `γ̃`- and `ũ`-coordinates of the affine part, corrected by the
horocyclic shift times the affine part of `ã₀`. -/
def barReal (e : Total 4 ≃ₜ Total 4) : ℝ × ℝ :=
  (affinePart e 0 - cuspK e * paperData.cuspShift 0, affinePart e 1 - cuspK e * paperData.cuspShift 1)

theorem barReal_mul {e₁ e₂ : Total 4 ≃ₜ Total 4} (h₁ : e₁ ∈ cuspSubgroup) (h₂ : e₂ ∈ cuspSubgroup) :
    barReal (e₁ * e₂) = barReal e₁ + barReal e₂ := by
  obtain ⟨g₁, c₁, hg₁, hl₁⟩ := exists_isAffineLift_of_mem_cuspSubgroup h₁
  obtain ⟨g₂, c₂, hg₂, hl₂⟩ := exists_isAffineLift_of_mem_cuspSubgroup h₂
  obtain ⟨k₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg₁
  obtain ⟨k₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg₂
  have hl := paperData.isAffineLift_mul hl₁ hl₂
  rw [← _root_.zpow_add] at hl
  have hfix := fixesBar_linRepReal_of_mem hg₁ c₂
  simp only [barReal, affinePart_of_isAffineLift hl, affinePart_of_isAffineLift hl₁,
    affinePart_of_isAffineLift hl₂, cuspK_of_isAffineLift hl, cuspK_of_isAffineLift hl₁,
    cuspK_of_isAffineLift hl₂, Pi.add_apply, hfix.1, hfix.2, Prod.mk_add_mk, Int.cast_add]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem barReal_one : barReal 1 = (0, 0) := by
  have h := cuspK_of_isAffineLift (k := 0) (by simpa using paperData.isAffineLift_one)
  simp [barReal, affinePart, h]

theorem barReal_translationHomeo (l : Λ) :
    barReal (translationHomeo l) = ((l 0 : ℝ), (l 1 : ℝ)) := by
  have hk := cuspK_of_isAffineLift (k := 0) (by simpa using paperData.translationHomeo_isAffineLift l)
  rw [barReal, affinePart_of_isAffineLift (paperData.translationHomeo_isAffineLift l), hk]
  simp [realVec]

theorem barReal_liftHomeo₀ : barReal liftHomeo₀ = (0, 0) := by
  have hk := cuspK_of_isAffineLift (k := 1) (by simpa using paperData.liftHomeo₀_isAffineLift)
  rw [barReal, affinePart_of_isAffineLift paperData.liftHomeo₀_isAffineLift, hk]
  simp

theorem barReal_inv {e : Total 4 ≃ₜ Total 4} (h : e ∈ cuspSubgroup) : barReal e⁻¹ = -barReal e := by
  have : barReal e + barReal e⁻¹ = 0 := by
    rw [← barReal_mul h (inv_mem h), mul_inv_cancel, barReal_one]; rfl
  rw [eq_neg_iff_add_eq_zero, add_comm, this]

theorem barReal_int {e : Total 4 ≃ₜ Total 4} (he : e ∈ cuspSubgroup) :
    ∃ n : ℤ × ℤ, barReal e = ((n.1 : ℝ), (n.2 : ℝ)) := by
  induction he using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨l, rfl⟩
    · exact ⟨(0, 0), by rw [barReal_liftHomeo₀]; simp⟩
    · exact ⟨(l 0, l 1), barReal_translationHomeo l⟩
  | one => exact ⟨(0, 0), by rw [barReal_one]; simp⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨n, hn⟩ := ihx
    obtain ⟨m, hm⟩ := ihy
    exact ⟨n + m, by rw [barReal_mul hx hy, hn, hm]; simp⟩
  | inv x hx ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨-n, by rw [barReal_inv hx, hn]; simp⟩

/-- The integer bar coordinates. -/
def barInt (e : Total 4 ≃ₜ Total 4) : ℤ × ℤ := (⌊(barReal e).1⌋, ⌊(barReal e).2⌋)

theorem barInt_eq {e : Total 4 ≃ₜ Total 4} {n : ℤ × ℤ} (h : barReal e = ((n.1 : ℝ), (n.2 : ℝ))) :
    barInt e = n := by
  rw [barInt, h]; simp

/-- **The bar character** `⟨ã₀, Λ⟩ → Λ̄ = ℤ²`, `ã₀^k t_m ↦ (m₀, m₁)`. -/
def barCharacter : cuspSubgroup →* Multiplicative (ℤ × ℤ) where
  toFun e := Multiplicative.ofAdd (barInt e)
  map_one' := by
    show Multiplicative.ofAdd (barInt 1) = 1
    rw [barInt_eq (n := (0, 0)) (by rw [barReal_one]; simp)]; rfl
  map_mul' e₁ e₂ := by
    obtain ⟨n, hn⟩ := barReal_int e₁.2
    obtain ⟨m, hm⟩ := barReal_int e₂.2
    show Multiplicative.ofAdd (barInt (e₁ * e₂)) =
      Multiplicative.ofAdd (barInt e₁) * Multiplicative.ofAdd (barInt e₂)
    rw [barInt_eq hn, barInt_eq hm, barInt_eq (n := n + m) (by rw [barReal_mul e₁.2 e₂.2, hn, hm]; simp),
      ofAdd_add]

theorem barCharacter_cTrans (l : Λ) : barCharacter (cTrans l) = Multiplicative.ofAdd (l 0, l 1) := by
  show Multiplicative.ofAdd (barInt (translationHomeo l)) = _
  rw [barInt_eq (n := (l 0, l 1)) (barReal_translationHomeo l)]

theorem barCharacter_cLift₀ : barCharacter cLift₀ = 1 := by
  show Multiplicative.ofAdd (barInt liftHomeo₀) = 1
  rw [barInt_eq (n := (0, 0)) (by rw [barReal_liftHomeo₀]; simp)]; rfl

theorem barCharacter_surjective : Function.Surjective barCharacter := fun n =>
  ⟨cTrans ![n.toAdd.1, n.toAdd.2, 0, 0], by rw [barCharacter_cTrans]; rfl⟩

/-- **The kernel of the bar character is the torus–meridian closure.** -/
theorem ker_barCharacter : barCharacter.ker = torusMeridianClosure := by
  apply le_antisymm
  · intro e he
    rw [MonoidHom.mem_ker] at he
    obtain ⟨g, c, hg, hl⟩ := exists_isAffineLift_of_mem_cuspSubgroup e.2
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    obtain ⟨m, hm⟩ := exists_eq_liftHomeo₀_zpow_mul_translation hl
    have he' : e = cLift₀ ^ k * cTrans m := Subtype.ext (by rw [hm]; rfl)
    rw [he', map_mul, map_zpow, barCharacter_cLift₀, _root_.one_zpow, one_mul, barCharacter_cTrans] at he
    have h0 : m 0 = 0 := congrArg Prod.fst (ofAdd_eq_one.mp he)
    have h1 : m 1 = 0 := congrArg Prod.snd (ofAdd_eq_one.mp he)
    have hm' : m = m 2 • ew + m 3 • eδ := by
      funext i; fin_cases i <;> simp [ew, eδ, h0, h1]
    have hT : cTrans m = cTrans ew ^ (m 2) * cTrans eδ ^ (m 3) := by
      apply Subtype.ext
      show translationHomeo m = (translationHomeo ew) ^ (m 2) * (translationHomeo eδ) ^ (m 3)
      have := congrArg Subtype.val (dTrans_add (m 2 • ew) (m 3 • eδ))
      rw [dTrans_zsmul, dTrans_zsmul] at this
      rw [← hm'] at this
      exact this
    rw [he', hT]
    exact mul_mem (zpow_mem cLift₀_mem_torusMeridianClosure k)
      (mul_mem (zpow_mem cTrans_ew_mem_torusMeridianClosure _)
        (zpow_mem cTrans_eδ_mem_torusMeridianClosure _))
  · refine Subgroup.normalClosure_le_normal ?_
    rintro x (rfl | rfl | rfl) <;> simp only [SetLike.mem_coe, MonoidHom.mem_ker]
    · rw [barCharacter_cTrans]; rfl
    · rw [barCharacter_cTrans]; rfl
    · exact barCharacter_cLift₀

/-- `⟨ã₀, Λ⟩/⟨⟨Λ_tor, ã₀⟩⟩ ≅ Λ̄ = ℤ²`. -/
def cuspQuotientEquiv : cuspSubgroup ⧸ torusMeridianClosure ≃* Multiplicative (ℤ × ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_barCharacter.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective barCharacter barCharacter_surjective)

/-! ## `π₁(N₀) = Λ̄` from the cap fields -/

namespace CuspData

variable (C : CuspData)

/-- The bar character on the collar group. -/
def barCollar : FundamentalGroup (MappingTorus × Collar) cuspBase →* Multiplicative (ℤ × ℤ) :=
  barCharacter.ofOp.comp (collarGroupEquiv C.R C.R_pos).toMonoidHom

theorem barCollar_surjective : Function.Surjective C.barCollar := fun n => by
  obtain ⟨g, hg⟩ := barCharacter_surjective n
  exact ⟨(collarGroupEquiv C.R C.R_pos).symm (MulOpposite.op g), by simp [barCollar, hg]⟩

/-- The collar inclusion and the bar character have the same kernel: Lemma 2.6's second clause. -/
theorem ker_collarHom : C.collarHom.ker = C.barCollar.ker := by
  ext γ
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, C.collar_ker, barCollar, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MonoidHom.ofOp_apply, ← MonoidHom.mem_ker, ker_barCharacter]

/-- **`π₁(N₀) = Λ̄`**: from the two Lemma 2.6 fields, the fundamental group of the cap at the collar
base point is `ℤ²` (the basis `(γ̄, ū)` of `Λ/Λ_tor`). -/
def capFundamentalGroupEquiv : FundamentalGroup C.Cap (C.collar cuspBase) ≃* Multiplicative (ℤ × ℤ) :=
  (QuotientGroup.quotientKerEquivOfSurjective C.collarHom C.collar_surjective).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq C.ker_collarHom).trans
      (QuotientGroup.quotientKerEquivOfSurjective C.barCollar C.barCollar_surjective))

end CuspData

end Center.Native
