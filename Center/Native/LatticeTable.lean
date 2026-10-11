/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Center.Native.Lattice

/-!
# The exterior-power lattice table in degree one (paper Lemma 4.3, degree `b = 1`)

For the monodromy group `G = ⟨T₁, T₂⟩` acting on `V = H¹(T⁴; ℤ)`:

* the invariants are `V^G = ℤ γ` (`invariant_iff`);
* the coinvariants are `V_G = V / ((T₁ - I) V + (T₂ - I) V) = ℤ δ̄`: the sum of images is
  exactly the kernel of the `δ`-coordinate (`mem_coinvariantRelations_iff`), so the
  `δ`-coordinate induces `V_G ≅ ℤ`.

Both are finite integer linear algebra.  The invariants are a kernel computation solved by
`omega`; the coinvariant relations are exhibited by explicit integer witnesses, as in the
paper's column reduction `(T₁ - I) V + (T₂ - I) V = ⟨γ, u, w⟩`.

The same table for the lattice `Λ` (`A₁`, `A₂`) is in `Lambda_invariant_iff`: `Λ^G = ℤ γ̃`
is false — `Λ^{A₁} ∩ Λ^{A₂}` is the kernel of the hidden-kernel relation — so the paper's
`V`-side table is the one recorded; the `Λ`-side statement proved here is the hidden-kernel
closure of Lemma 4.1: `Λ_tor + (A₁ - I) Λ + (A₂ - I) Λ = ker γ`.
-/

namespace Center.Native

/-- The cohomology generator `γ`. -/
def vγ : V := ![1, 0, 0, 0]

/-- The cohomology generator `δ`. -/
def vδ : V := ![0, 0, 0, 1]

/-! ## Explicit matrix actions -/

theorem T₁_mulVec (y : V) :
    T₁.mulVec y = ![y 0 - 6 * y 2 + 2 * y 3, -y 1 + y 2 + y 3, -y 1 + y 3, y 3] := by
  ext i
  fin_cases i <;> simp [T₁, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem T₂_mulVec (y : V) :
    T₂.mulVec y = ![y 0 + 6 * y 1 - 3 * y 3, -y 2 + y 3, y 1, y 3] := by
  ext i
  fin_cases i <;> simp [T₂, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

theorem T₁_sub_one_mulVec (y : V) :
    (T₁ - 1).mulVec y = ![-6 * y 2 + 2 * y 3, -2 * y 1 + y 2 + y 3, -y 1 - y 2 + y 3, 0] := by
  rw [Matrix.sub_mulVec, T₁_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

theorem T₂_sub_one_mulVec (y : V) :
    (T₂ - 1).mulVec y = ![6 * y 1 - 3 * y 3, -y 1 - y 2 + y 3, y 1 - y 2, 0] := by
  rw [Matrix.sub_mulVec, T₂_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

theorem A₁_sub_one_mulVec (y : Λ) :
    (A₁ - 1).mulVec y =
      ![0, 6 * y 0 - y 1 + y 2, -6 * y 0 - y 1 - 2 * y 2, -2 * y 0 + y 1] := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [A₁, dotProduct, Fin.sum_univ_succ] <;> ring

theorem A₂_sub_one_mulVec (y : Λ) :
    (A₂ - 1).mulVec y = ![0, -y 1 - y 2, -6 * y 0 + y 1 - y 2, 3 * y 0 + y 2] := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [A₂, dotProduct, Fin.sum_univ_succ] <;> ring

/-! ## Invariants -/

/-- `V^{⟨T₁, T₂⟩} = ℤ γ`. -/
theorem invariant_iff (x : V) :
    (T₁.mulVec x = x ∧ T₂.mulVec x = x) ↔ ∃ a : ℤ, x = a • vγ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [T₁_mulVec] at h₁
    rw [T₂_mulVec] at h₂
    have h1 := congrFun h₁ 1; have h2 := congrFun h₁ 2
    have k1 := congrFun h₂ 1; have k2 := congrFun h₂ 2
    simp at h1 h2 k1 k2
    refine ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp [vγ] <;> omega
  · rintro ⟨a, rfl⟩
    constructor
    · rw [T₁_mulVec]; funext i; fin_cases i <;> simp [vγ]
    · rw [T₂_mulVec]; funext i; fin_cases i <;> simp [vγ]

/-! ## Coinvariants -/

/-- The sum of the images of `T₁ - I` and `T₂ - I`: the relations defining `V_G`. -/
def CoinvariantRelation (x : V) : Prop :=
  ∃ y₁ y₂ : V, (T₁ - 1).mulVec y₁ + (T₂ - 1).mulVec y₂ = x

/-- The `δ`-coordinate kills every relation. -/
theorem CoinvariantRelation.apply_three {x : V} (h : CoinvariantRelation x) : x 3 = 0 := by
  obtain ⟨y₁, y₂, rfl⟩ := h
  rw [T₁_sub_one_mulVec, T₂_sub_one_mulVec]
  simp

/-- `(T₁ - I) V + (T₂ - I) V = ⟨γ, u, w⟩ = ker δ` (paper Lemma 4.3, coinvariants in degree
one).  The witnesses solve the paper's column reduction explicitly:
`x = (T₁ - I) (0, x₀ - x₁ + x₂, 0, 2 x₀) + (T₂ - I) (0, 0, x₀ + x₁ - 2 x₂, x₀)`. -/
theorem mem_coinvariantRelations_iff (x : V) : CoinvariantRelation x ↔ x 3 = 0 := by
  refine ⟨CoinvariantRelation.apply_three, fun h => ?_⟩
  refine ⟨![0, x 0 - x 1 + x 2, 0, 2 * x 0], ![0, 0, x 0 + x 1 - 2 * x 2, x 0], ?_⟩
  rw [T₁_sub_one_mulVec, T₂_sub_one_mulVec]
  funext i
  fin_cases i <;> simp <;> omega

/-! ## The hidden-kernel closure on `Λ` (paper Lemma 4.1) -/

/-- The relations of the hidden-kernel closure: `Λ_tor + (A₁ - I) Λ + (A₂ - I) Λ`. -/
def HiddenKernelRelation (x : Λ) : Prop :=
  ∃ (c d : ℤ) (y₁ y₂ : Λ), c • ew + d • eδ + (A₁ - 1).mulVec y₁ + (A₂ - 1).mulVec y₂ = x

/-- `Λ_tor + (A₁ - I) Λ + (A₂ - I) Λ = ker γ` (paper Lemma 4.1): the normal closure of the
cusp torus under the monodromy is exactly the kernel of the primitive character. -/
theorem hiddenKernelRelation_iff (x : Λ) : HiddenKernelRelation x ↔ γ x = 0 := by
  constructor
  · rintro ⟨c, d, y₁, y₂, rfl⟩
    rw [A₁_sub_one_mulVec, A₂_sub_one_mulVec]
    simp [γ, ew, eδ]
  · intro h
    simp only [γ, LinearMap.proj_apply] at h
    -- (A₁ - I) ũ = -ũ - w̃ + δ̃  (paper), so ũ ≡ -w̃ + δ̃ ≡ 0 modulo Λ_tor
    refine ⟨x 2 - x 1, x 3 + x 1, ![0, -x 1, 0, 0], 0, ?_⟩
    rw [A₁_sub_one_mulVec, A₂_sub_one_mulVec]
    funext i
    fin_cases i <;> simp [ew, eδ] <;> omega

end Center.Native
