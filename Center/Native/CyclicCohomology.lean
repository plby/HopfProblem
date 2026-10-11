/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Center.Native.EulerClass

/-!
# The cyclic-group cohomology of the lattice and the clutching arithmetic

For the cyclic group `⟨A_i⟩ ≅ ℤ/m_i` acting on `Λ`, the Tate cohomology in even degrees is
`Λ^{A_i} / N_i Λ` with the norm `N₁ = 1 + A₁ + A₁²`, `N₂ = 1 + A₂ + A₂² + A₂³`.  The extension
class of the deck group `DeckGroup` (`Center/Native/OpenCenter.lean`) restricted to the two cyclic
subgroups is the pair of classes `[v₁] ∈ Λ^{A₁}/N₁Λ`, `[v₂] ∈ Λ^{A₂}/N₂Λ` (the relations
`ã_i^{m_i} = t_{v_i}`).  This module proves:

* `[v₁]` has order exactly `3` and `[v₂]` has order exactly `4`: `m_i v_i ∈ N_i Λ`
  (the cyclic averages of `Lattice.lean`) while `k v_i ∉ N_i Λ` for `0 < k < m_i`, because the
  character `γ` takes the value `m_i γ(λ)` on `N_i λ` and `± k` on `k v_i`.  In particular the
  extension `1 → Λ → DeckGroup → Γ → 1` does not split over either cyclic factor.
* the degree-one ledger arithmetic of Lemma 4.5 / Lemma 4.7 on the `γ`-line: a multiple `n γ`
  extends over the order-`m_i` cap iff `m_i ∣ n γ(v_i)`, i.e. iff `m_i ∣ n`; over both caps iff
  `12 ∣ n`.  This is where `E₂^{0,1} = ℤ (12 γ)` gets its `12 = lcm(3, 4)`;
* the clutching sum of Prop. 4.8: the three annular discrepancies add up to `-p`.

What is **not** here (Stage 4, open): the identification of these finite computations with the
stalks and global sections of `R^b f_* ℤ` on the native base, i.e. the Leray page itself (P9), and
the value `d₂^{0,1}(12γ) = p ω` on it (P10).
-/

namespace Center.Native

open Matrix

/-- The norm element of `⟨A₁⟩ ≅ ℤ/3`. -/
def N₁ : M4 := 1 + A₁ + A₁ ^ 2

/-- The norm element of `⟨A₂⟩ ≅ ℤ/4`. -/
def N₂ : M4 := 1 + A₂ + A₂ ^ 2 + A₂ ^ 3

/-- `γ(N₁ λ) = 3 γ(λ)`. -/
theorem γ_N₁ (l : Λ) : γ (N₁.mulVec l) = 3 * γ l := by
  simp only [N₁, Matrix.add_mulVec, map_add, Matrix.one_mulVec, γ_A₁, γ_A₁_pow]
  ring

/-- `γ(N₂ λ) = 4 γ(λ)`. -/
theorem γ_N₂ (l : Λ) : γ (N₂.mulVec l) = 4 * γ l := by
  simp only [N₂, Matrix.add_mulVec, map_add, Matrix.one_mulVec, γ_A₂, γ_A₂_pow]
  ring

/-- `3 v₁ = N₁ γ̃ ∈ N₁ Λ`. -/
theorem three_smul_v₁_mem_range_N₁ : ∃ l : Λ, N₁.mulVec l = (3 : ℤ) • v₁ :=
  ⟨eγ, A₁_norm_eγ⟩

/-- `4 v₂ = -N₂ γ̃ ∈ N₂ Λ`. -/
theorem four_smul_v₂_mem_range_N₂ : ∃ l : Λ, N₂.mulVec l = (4 : ℤ) • v₂ :=
  ⟨-eγ, by rw [Matrix.mulVec_neg, v₂, smul_neg, ← A₂_norm_eγ]; rfl⟩

/-- `k v₁ ∉ N₁ Λ` for `0 < k < 3`: the class `[v₁] ∈ Λ^{A₁}/N₁Λ` has order exactly `3`. -/
theorem smul_v₁_not_mem_range_N₁ (k : ℤ) (hk0 : 0 < k) (hk : k < 3) :
    ¬ ∃ l : Λ, N₁.mulVec l = k • v₁ := by
  rintro ⟨l, hl⟩
  have h := congrArg γ hl
  rw [γ_N₁, map_zsmul, γ_v₁, smul_eq_mul, mul_one] at h
  omega

/-- `k v₂ ∉ N₂ Λ` for `0 < k < 4`: the class `[v₂] ∈ Λ^{A₂}/N₂Λ` has order exactly `4`. -/
theorem smul_v₂_not_mem_range_N₂ (k : ℤ) (hk0 : 0 < k) (hk : k < 4) :
    ¬ ∃ l : Λ, N₂.mulVec l = k • v₂ := by
  rintro ⟨l, hl⟩
  have h := congrArg γ hl
  rw [γ_N₂, map_zsmul, γ_v₂, smul_eq_mul] at h
  omega

/-- In particular `v₁ ∉ N₁ Λ`: the extension does not split over `ℤ/3`. -/
theorem v₁_not_mem_range_N₁ : ¬ ∃ l : Λ, N₁.mulVec l = v₁ := by
  have := smul_v₁_not_mem_range_N₁ 1 (by norm_num) (by norm_num)
  simpa using this

/-- `v₂ ∉ N₂ Λ`: the extension does not split over `ℤ/4`. -/
theorem v₂_not_mem_range_N₂ : ¬ ∃ l : Λ, N₂.mulVec l = v₂ := by
  have := smul_v₂_not_mem_range_N₂ 1 (by norm_num) (by norm_num)
  simpa using this

/-! ## The degree-one ledger on the `γ`-line -/

/-- The degree-one extension condition of Lemma 4.5 for the multiple `n γ` of the invariant
class over the order-`m` cap with affine part `v`: `m ∣ (n γ)(v)`. -/
def ExtendsOverCap (m : ℕ) (v : Λ) (n : ℤ) : Prop := (m : ℤ) ∣ n * γ v

theorem extendsOverCap₁_iff (n : ℤ) : ExtendsOverCap 3 v₁ n ↔ (3 : ℤ) ∣ n := by
  simp [ExtendsOverCap]

theorem extendsOverCap₂_iff (n : ℤ) : ExtendsOverCap 4 v₂ n ↔ (4 : ℤ) ∣ n := by
  simp [ExtendsOverCap]

/-- `E₂^{0,1}`-ledger on the `γ`-line (Lemma 4.7, column zero, degree one): `n γ` extends over
both finite caps iff `12 ∣ n`. -/
theorem extendsOverBothCaps_iff (n : ℤ) :
    (ExtendsOverCap 3 v₁ n ∧ ExtendsOverCap 4 v₂ n) ↔ (12 : ℤ) ∣ n := by
  rw [extendsOverCap₁_iff, extendsOverCap₂_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a - b * 3 + a * 3 - b * 2, by omega⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨4 * c, by ring⟩, ⟨3 * c, by ring⟩⟩

/-! ## The clutching sum (paper Prop. 4.8) -/

/-- The three annular discrepancies of the Mayer–Vietoris computation of `d₂^{0,1}(12γ)` add up
to `-p`: `(4ℓ₁ - α₁) + (3ℓ₂ - α₂) - (12ℓ₀ - α₁ - α₂) = -p`, whatever the lift values `α₁, α₂` on
the pair of pants.  Absorbing the sign in the generator `ω` gives `d₂^{0,1}(12γ) = p ω`. -/
theorem clutching_sum (ℓ₀ α₁ α₂ : ℤ) :
    (4 * ℓ₁ - α₁) + (3 * ℓ₂ - α₂) - (12 * ℓ₀ - α₁ - α₂) = -p ℓ₀ := by
  simp [p]; ring

end Center.Native
