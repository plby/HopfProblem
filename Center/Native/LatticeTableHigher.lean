/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Center.Native.LatticeTable

/-!
# The exterior-power lattice table in degrees two and three (paper Lemma 4.3, `b = 2, 3`)

The fibre cohomology `H^b(T⁴; ℤ) = ∧^b V` carries the exterior powers of the monodromies.  In
the ordered bases

  `(γu, γw, γδ, uw, uδ, wδ)` of `∧² V`,   `(γuw, γuδ, γwδ, uwδ)` of `∧³ V`,

the induced matrices `∧² T_i` (`wedge2 T_i`, the `2 × 2` minors) and `∧³ T_i` (`wedge3 T_i`,
the `3 × 3` minors) are computed by `decide`, and the paper's table follows by integer linear
algebra:

* invariants: `(∧² V)^G = ℤ q` with `q = uw + 6 γδ`, `(∧³ V)^G = ℤ (γuw)`;
* coinvariants in degree two: the functional `φ(z) = z_{γδ} + 6 z_{uw}` kills
  `(∧²T₁ - I)∧²V + (∧²T₂ - I)∧²V`, and its kernel is exactly that sum (explicit witnesses), so
  `(∧² V)_G = ℤ [γδ]` with `[uw] = 6 [γδ]` and `[q] = 12 [γδ]` (paper (4.6)–(4.7)).

The cusp monodromy `∧² T₀` is recorded as well (`wedge2_T₀`), with the rank statement
`(∧²V)^{T₀}` of rank 4 left to Stage 4's cusp specialization.
-/

namespace Center.Native

/-- The index pairs of the basis of `∧² V`. -/
def pairIndex : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The second exterior power of a `4 × 4` matrix in the basis `(γu, γw, γδ, uw, uδ, wδ)`. -/
def wedge2 (T : M4) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun a b =>
    T (pairIndex a).1 (pairIndex b).1 * T (pairIndex a).2 (pairIndex b).2 -
      T (pairIndex a).1 (pairIndex b).2 * T (pairIndex a).2 (pairIndex b).1

/-- The index triples of the basis of `∧³ V`. -/
def tripleIndex : Fin 4 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]

/-- The third exterior power of a `4 × 4` matrix in the basis `(γuw, γuδ, γwδ, uwδ)`. -/
def wedge3 (T : M4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun a b =>
    let (i, j, k) := tripleIndex a
    let (l, m, n) := tripleIndex b
    T i l * (T j m * T k n - T j n * T k m) - T i m * (T j l * T k n - T j n * T k l) +
      T i n * (T j l * T k m - T j m * T k l)

/-! ## The explicit matrices -/

theorem wedge2_T₁ : wedge2 T₁ =
    !![-1,  1,  1, -6,  2, -8;
       -1,  0,  1, -6,  2, -6;
        0,  0,  1,  0,  0, -6;
        0,  0,  0,  1,  0,  1;
        0,  0,  0,  0, -1,  1;
        0,  0,  0,  0, -1,  0] := by decide

theorem wedge2_T₂ : wedge2 T₂ =
    !![ 0, -1,  1, -6,  6, -3;
        1,  0,  0,  0,  3,  0;
        0,  0,  1,  0,  6,  0;
        0,  0,  0,  1, -1,  0;
        0,  0,  0,  0,  0, -1;
        0,  0,  0,  0,  1,  0] := by decide

theorem wedge2_T₀ : wedge2 T₀ =
    !![ 1, -1,  0,  0, -1,  1;
        0,  1,  0,  0,  0, -1;
        0,  0,  1,  0,  0,  0;
        0,  0,  0,  1,  0,  0;
        0,  0,  0,  0,  1, -1;
        0,  0,  0,  0,  0,  1] := by decide

theorem wedge3_T₁ : wedge3 T₁ =
    !![1,  0, 1,  2;
       0, -1, 1, -6;
       0, -1, 0, -6;
       0,  0, 0,  1] := by decide

theorem wedge3_T₂ : wedge3 T₂ =
    !![1, -1,  0, -3;
       0,  0, -1, -6;
       0,  1,  0,  0;
       0,  0,  0,  1] := by decide

/-- The exterior powers of the generators are multiplicative on the group they generate
(a special case of Cauchy–Binet, checked on the generators). -/
theorem wedge2_T₁_mul_T₂ : wedge2 (T₁ * T₂) = wedge2 T₁ * wedge2 T₂ := by decide

theorem wedge2_T₁_pow_three : wedge2 T₁ ^ 3 = 1 := by rw [wedge2_T₁]; decide

theorem wedge2_T₂_pow_four : wedge2 T₂ ^ 4 = 1 := by rw [wedge2_T₂]; decide

/-! ## Explicit actions -/

/-- The class `q = uw + 6 γδ` (paper (2.8)). -/
def q : Fin 6 → ℤ := ![0, 0, 6, 1, 0, 0]

/-- The class `γ ∧ u ∧ w`. -/
def γuw : Fin 4 → ℤ := ![1, 0, 0, 0]

theorem wedge2_T₁_sub_one_mulVec (y : Fin 6 → ℤ) :
    (wedge2 T₁ - 1).mulVec y =
      ![-2 * y 0 + y 1 + y 2 - 6 * y 3 + 2 * y 4 - 8 * y 5,
        -y 0 - y 1 + y 2 - 6 * y 3 + 2 * y 4 - 6 * y 5,
        -6 * y 5, y 5, -2 * y 4 + y 5, -y 4 - y 5] := by
  rw [wedge2_T₁, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge2_T₂_sub_one_mulVec (y : Fin 6 → ℤ) :
    (wedge2 T₂ - 1).mulVec y =
      ![-y 0 - y 1 + y 2 - 6 * y 3 + 6 * y 4 - 3 * y 5,
        y 0 - y 1 + 3 * y 4, 6 * y 4, -y 4, -y 4 - y 5, y 4 - y 5] := by
  rw [wedge2_T₂, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge3_T₁_sub_one_mulVec (y : Fin 4 → ℤ) :
    (wedge3 T₁ - 1).mulVec y =
      ![y 2 + 2 * y 3, -2 * y 1 + y 2 - 6 * y 3, -y 1 - y 2 - 6 * y 3, 0] := by
  rw [wedge3_T₁, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

theorem wedge3_T₂_sub_one_mulVec (y : Fin 4 → ℤ) :
    (wedge3 T₂ - 1).mulVec y =
      ![-y 1 - 3 * y 3, -y 1 - y 2 - 6 * y 3, y 1 - y 2, 0] := by
  rw [wedge3_T₂, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ] <;> ring

/-! ## Invariants -/

/-- `(∧² V)^{⟨T₁, T₂⟩} = ℤ q` (Lemma 4.3, `b = 2`). -/
theorem wedge2_invariant_iff (z : Fin 6 → ℤ) :
    ((wedge2 T₁ - 1).mulVec z = 0 ∧ (wedge2 T₂ - 1).mulVec z = 0) ↔ ∃ a : ℤ, z = a • q := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [wedge2_T₁_sub_one_mulVec] at h₁
    rw [wedge2_T₂_sub_one_mulVec] at h₂
    have a0 := congrFun h₁ 0; have a1 := congrFun h₁ 1; have a3 := congrFun h₁ 3
    have a4 := congrFun h₁ 4
    have b1 := congrFun h₂ 1; have b3 := congrFun h₂ 3
    simp at a0 a1 a3 a4 b1 b3
    refine ⟨z 3, ?_⟩
    funext i
    fin_cases i <;> simp [q] <;> omega
  · rintro ⟨a, rfl⟩
    constructor
    · rw [wedge2_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp [q] <;> ring
    · rw [wedge2_T₂_sub_one_mulVec]; funext i; fin_cases i <;> simp [q] <;> ring

/-- `(∧³ V)^{⟨T₁, T₂⟩} = ℤ (γ ∧ u ∧ w)` (Lemma 4.3, `b = 3`). -/
theorem wedge3_invariant_iff (z : Fin 4 → ℤ) :
    ((wedge3 T₁ - 1).mulVec z = 0 ∧ (wedge3 T₂ - 1).mulVec z = 0) ↔ ∃ a : ℤ, z = a • γuw := by
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [wedge3_T₁_sub_one_mulVec] at h₁
    rw [wedge3_T₂_sub_one_mulVec] at h₂
    have a0 := congrFun h₁ 0
    have b0 := congrFun h₂ 0; have b2 := congrFun h₂ 2
    simp at a0 b0 b2
    refine ⟨z 0, ?_⟩
    funext i
    fin_cases i <;> simp [γuw] <;> omega
  · rintro ⟨a, rfl⟩
    constructor
    · rw [wedge3_T₁_sub_one_mulVec]; funext i; fin_cases i <;> simp [γuw]
    · rw [wedge3_T₂_sub_one_mulVec]; funext i; fin_cases i <;> simp [γuw]

/-! ## Coinvariants in degree two -/

/-- The coinvariant functional `φ(z) = z_{γδ} + 6 z_{uw}` on `∧² V`. -/
def coinvariantFunctional (z : Fin 6 → ℤ) : ℤ := z 2 + 6 * z 3

/-- The relations defining `(∧² V)_G`. -/
def Wedge2CoinvariantRelation (z : Fin 6 → ℤ) : Prop :=
  ∃ y₁ y₂ : Fin 6 → ℤ, (wedge2 T₁ - 1).mulVec y₁ + (wedge2 T₂ - 1).mulVec y₂ = z

/-- `φ` kills every relation. -/
theorem Wedge2CoinvariantRelation.functional_eq_zero {z : Fin 6 → ℤ}
    (h : Wedge2CoinvariantRelation z) : coinvariantFunctional z = 0 := by
  obtain ⟨y₁, y₂, rfl⟩ := h
  rw [wedge2_T₁_sub_one_mulVec, wedge2_T₂_sub_one_mulVec]
  simp [coinvariantFunctional]
  ring

/-- The relations are exactly the kernel of `φ` (Lemma 4.3, coinvariants in degree two):
`(∧²T₁ - I)∧²V + (∧²T₂ - I)∧²V = ⟨γu, γw, uδ, wδ, uw - 6γδ⟩`.  The witnesses are explicit
integer combinations of the columns of `∧²T₁ - I` and `∧²T₂ - I`. -/
theorem mem_wedge2CoinvariantRelations_iff (z : Fin 6 → ℤ) :
    Wedge2CoinvariantRelation z ↔ coinvariantFunctional z = 0 := by
  refine ⟨Wedge2CoinvariantRelation.functional_eq_zero, fun h => ?_⟩
  simp only [coinvariantFunctional] at h
  refine ⟨![z 1 - 3 * z 4 + z 3, -3 * z 3, 2 * z 1 - z 4 - 2 * z 5, 0, -z 4 + z 5 + 2 * z 3, z 3],
    ![0, 0, z 0, z 5, 0, z 4 - 2 * z 5 - 3 * z 3], ?_⟩
  rw [wedge2_T₁_sub_one_mulVec, wedge2_T₂_sub_one_mulVec]
  funext i
  fin_cases i <;> simp <;> omega

/-- `[q] = 12 [γδ]`: the functional takes the value `12` on `q` (paper (4.7)). -/
theorem coinvariantFunctional_q : coinvariantFunctional q = 12 := by decide

/-- `[uw] = 6 [γδ]` (paper (4.7)). -/
theorem coinvariantFunctional_uw : coinvariantFunctional ![0, 0, 0, 1, 0, 0] = 6 := by decide

/-- `[γδ]` is the generator: the functional takes the value `1` on it. -/
theorem coinvariantFunctional_γδ : coinvariantFunctional ![0, 0, 1, 0, 0, 0] = 1 := by decide

end Center.Native
