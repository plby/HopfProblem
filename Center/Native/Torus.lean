/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Compactness.Compact
import Center.Native.LatticeData

/-!
# The fibre torus and the affine cap maps, in any rank

The fibre of a center of rank `n` is `Tⁿ = Λ ⊗ ℝ / Λ`, realised here as `Fin n → AddCircle 1`.
An integer matrix `A` acts on it by `x ↦ (i ↦ ∑ j, A i j • x j)` (`intAct`), and the finite caps
of the paper's §2.5 are the affine maps

  `g_i : x ↦ A_i x + v_i / m_i`   (`LatticeData.capMap₁`, `capMap₂`),

with `(m₁, m₂) = (3, 4)` and the data of a `LatticeData n`.

The main statement is the arithmetic core of the paper's Lemma 2.4 (freeness of the finite
caps): for `0 < k < m_i` the `k`-th iterate `g_i^k`, which is `x ↦ A_i^k x + (k/m_i) v_i`, has
no fixed point on `Tⁿ`.  The proof is the paper's: apply the invariant character (`charge`),
which kills `A_i^k x - x` and leaves `k · charge(v_i)/m_i = ±k/m_i ∉ ℤ`.

The paper's fibre `T⁴` is `Torus 4` with `paperData`; the rank-four names of the first version of
this module (`capMap₁`, `capMap₁_iterate_ne`, …) are kept as the `paperData` instances.
-/

namespace Center.Native

open scoped BigOperators

/-- The fibre torus `Tⁿ = ℝⁿ / ℤⁿ`. -/
abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

variable {n : ℕ}

/-- The quotient map `ℝⁿ → Tⁿ`. -/
def toTorus (x : Fin n → ℝ) : Torus n := fun i => (x i : AddCircle (1 : ℝ))

/-- The action of an integer matrix on the torus by integer combinations of coordinates. -/
def intAct (A : Matrix (Fin n) (Fin n) ℤ) (x : Torus n) : Torus n := fun i => ∑ j, A i j • x j

theorem intAct_one (x : Torus n) : intAct 1 x = x := by
  funext i
  simp [intAct, Matrix.one_apply]

theorem intAct_mul (A B : Matrix (Fin n) (Fin n) ℤ) (x : Torus n) :
    intAct (A * B) x = intAct A (intAct B x) := by
  funext i
  simp only [intAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem intAct_pow_succ (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (x : Torus n) :
    intAct (A ^ (k + 1)) x = intAct A (intAct (A ^ k) x) := by
  rw [pow_succ', intAct_mul]

theorem intAct_add (A : Matrix (Fin n) (Fin n) ℤ) (x y : Torus n) :
    intAct A (x + y) = intAct A x + intAct A y := by
  funext i
  simp [intAct, smul_add, Finset.sum_add_distrib]

theorem intAct_toTorus (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) :
    intAct A (toTorus x) = toTorus ((A.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  funext i
  simp only [intAct, toTorus, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- Translation by the image of an integer vector is trivial on the torus. -/
theorem toTorus_intCast (l : Fin n → ℤ) : toTorus (fun i => (l i : ℝ)) = 0 := by
  funext i
  simp only [toTorus, Pi.zero_apply]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨l i, by simp⟩

theorem toTorus_sub (x y : Fin n → ℝ) : toTorus (x - y) = toTorus x - toTorus y := by
  funext i; simp [toTorus]

/-! ## The character on the torus -/

/-- The real extension of an integer character: `chargeReal c x = ∑ i, c(e_i) x_i`. -/
def chargeReal (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (c (Pi.single i 1) : ℝ) * x i

/-- The character on the torus, `Tⁿ → ℝ/ℤ`. -/
def chargeTorus (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Torus n) : AddCircle (1 : ℝ) :=
  ∑ i, c (Pi.single i 1) • x i

theorem chargeTorus_toTorus (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x : Fin n → ℝ) :
    chargeTorus c (toTorus x) = (chargeReal c x : AddCircle (1 : ℝ)) := by
  simp only [chargeTorus, toTorus, chargeReal]
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem chargeTorus_add (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (x y : Torus n) :
    chargeTorus c (x + y) = chargeTorus c x + chargeTorus c y := by
  simp [chargeTorus, smul_add, Finset.sum_add_distrib]

/-- An integer character as the sum of its values on the basis. -/
theorem charge_eq_sum (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (l : Fin n → ℤ) :
    c l = ∑ i, c (Pi.single i 1) * l i := by
  conv_lhs => rw [← Finset.univ_sum_single l]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Pi.single i (l i) = (l i) • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_zsmul, smul_eq_mul, mul_comm]

/-- The real extension agrees with the character on integer vectors. -/
theorem chargeReal_intCast (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (l : Fin n → ℤ) :
    chargeReal c (fun i => (l i : ℝ)) = (c l : ℝ) := by
  rw [charge_eq_sum c l, chargeReal]
  push_cast
  rfl

/-- An invariant character is invariant on the torus: if `c ∘ A = c` on `Λ` then
`chargeTorus c ∘ intAct A = chargeTorus c`. -/
theorem chargeTorus_intAct (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ x, c (A.mulVec x) = c x) (x : Torus n) :
    chargeTorus c (intAct A x) = chargeTorus c x := by
  simp only [chargeTorus, intAct, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  -- `∑ i, c(e_i) A i j = c (A e_j) = c e_j`
  have h := hA (Pi.single j 1)
  rw [charge_eq_sum c (A.mulVec (Pi.single j 1))] at h
  simp only [Matrix.mulVec_single_one] at h
  rw [← h]
  rfl

/-! ## The affine cap maps -/

/-- The translation part `v / m` of a cap, as a point of the torus. -/
noncomputable def capTranslation (v : Fin n → ℤ) (m : ℕ) : Torus n :=
  toTorus fun i => (v i : ℝ) / m

/-- The affine cap map `g : x ↦ A x + v/m`. -/
noncomputable def affineCap (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) (m : ℕ)
    (x : Torus n) : Torus n :=
  intAct A x + capTranslation v m

/-- For `A v = v`, the `k`-th iterate of `x ↦ A x + v/m` is `x ↦ A^k x + (k/m) v`. -/
theorem affineCap_iterate (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) (m : ℕ)
    (hv : A.mulVec v = v) (k : ℕ) (x : Torus n) :
    (affineCap A v m)^[k] x =
      intAct (A ^ k) x + toTorus fun i => (k : ℝ) * ((v i : ℝ) / m) := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, intAct_one, Nat.cast_zero, zero_mul]
    rw [show (toTorus fun _ : Fin n => (0 : ℝ)) = 0 from funext fun i => by simp [toTorus],
      add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, affineCap, intAct_add, ← intAct_pow_succ,
      add_assoc, capTranslation, intAct_toTorus]
    congr 1
    have hAv : (A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (k : ℝ) * ((v i : ℝ) / m)) =
        fun i => (k : ℝ) * ((v i : ℝ) / m) := by
      have h1 : (fun i => (k : ℝ) * ((v i : ℝ) / m)) =
          ((k : ℝ) / m) • fun i => (v i : ℝ) := by
        funext i; simp [div_mul_eq_mul_div, mul_div_assoc, mul_comm]
      have h2 : (A.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (v i : ℝ)) =
          fun i => (v i : ℝ) := by
        funext i
        have := congrFun hv i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at this ⊢
        exact_mod_cast this
      rw [h1, Matrix.mulVec_smul, h2]
    rw [hAv]
    funext i
    simp only [toTorus, Pi.add_apply, Nat.cast_succ, ← AddCircle.coe_add]
    congr 1
    ring

/-- The arithmetic core of Lemma 2.4 in any rank: for an invariant character `c` with
`c v = s`, `s = ±1`, the `k`-th iterate of `x ↦ A x + v/m` has no fixed point for `0 < k < m`. -/
theorem affineCap_iterate_ne (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) (m : ℕ)
    (hv : A.mulVec v = v) (c : (Fin n → ℤ) →ₗ[ℤ] ℤ) (hA : ∀ x, c (A.mulVec x) = c x)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hcv : c v = s)
    (k : ℕ) (hk0 : 0 < k) (hk : k < m) (x : Torus n) :
    (affineCap A v m)^[k] x ≠ x := by
  intro hfix
  rw [affineCap_iterate A v m hv] at hfix
  have hAk : ∀ y, c ((A ^ k).mulVec y) = c y := by
    intro y
    clear hfix hk hk0
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, hA, ih]
  have h := congrArg (chargeTorus c) hfix
  rw [chargeTorus_add, chargeTorus_intAct c (A ^ k) hAk, chargeTorus_toTorus] at h
  have hz : ((chargeReal c fun i => (k : ℝ) * ((v i : ℝ) / m) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := congrArg (fun y => y - chargeTorus c x) h
    simpa using this
  have hval : chargeReal c (fun i => (k : ℝ) * ((v i : ℝ) / m)) = (k : ℝ) / m * s := by
    have h1 : (fun i => (k : ℝ) * ((v i : ℝ) / m)) = fun i => ((k : ℝ) / m) * (v i : ℝ) := by
      funext i; ring
    rw [h1]
    simp only [chargeReal]
    have e : ∀ i, (c (Pi.single i 1) : ℝ) * ((k : ℝ) / m * (v i : ℝ)) =
        (k : ℝ) / m * ((c (Pi.single i 1) : ℝ) * (v i : ℝ)) := fun i => by ring
    simp only [e, ← Finset.mul_sum]
    congr 1
    have := chargeReal_intCast c v
    simp only [chargeReal] at this
    rw [this, hcv]
  rw [hval] at hz
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hm : (0 : ℝ) < m := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hk)
  have hzz : (z : ℝ) = (k : ℝ) / m * s := by simpa using hz
  have hmz : (m : ℝ) * z = k * s := by rw [hzz]; field_simp
  have hmz' : (m : ℤ) * z = k * s := by exact_mod_cast hmz
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  have hk' : (k : ℤ) < m := by exact_mod_cast hk
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  rcases hs with rfl | rfl
  · -- `m z = k` with `0 < k < m`
    have hz : 0 < z := by
      by_contra hz; push Not at hz
      nlinarith
    have hz1 : 1 ≤ z := by omega
    nlinarith
  · -- `m z = -k` with `0 < k < m`
    have hz : z < 0 := by
      by_contra hz; push Not at hz
      nlinarith
    have hz1 : z ≤ -1 := by omega
    nlinarith

/-! ## Continuity -/

theorem continuous_intAct (A : Matrix (Fin n) (Fin n) ℤ) : Continuous (intAct A) := by
  unfold intAct
  fun_prop

theorem continuous_affineCap (A : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) (m : ℕ) :
    Continuous (affineCap A v m) := by
  unfold affineCap
  exact (continuous_intAct A).add continuous_const

/-! ## The cap maps of a lattice datum -/

namespace LatticeData

variable (D : LatticeData n)

/-- The order-three cap map `g₁ : x ↦ A₁ x + v₁/3`. -/
noncomputable def capMap₁ : Torus n → Torus n := affineCap D.A₁ D.v₁ 3

/-- The order-four cap map `g₂ : x ↦ A₂ x + v₂/4`. -/
noncomputable def capMap₂ : Torus n → Torus n := affineCap D.A₂ D.v₂ 4

/-- Lemma 2.4 for the order-three cap: `g₁^k` has no fixed point for `0 < k < 3`. -/
theorem capMap₁_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 3) (x : Torus n) :
    D.capMap₁^[k] x ≠ x :=
  affineCap_iterate_ne D.A₁ D.v₁ 3 D.A₁_mulVec_v₁ D.charge D.charge_A₁ 1 (Or.inl rfl)
    D.charge_v₁ k hk0 hk x

/-- Lemma 2.4 for the order-four cap: `g₂^k` has no fixed point for `0 < k < 4`. -/
theorem capMap₂_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 4) (x : Torus n) :
    D.capMap₂^[k] x ≠ x :=
  affineCap_iterate_ne D.A₂ D.v₂ 4 D.A₂_mulVec_v₂ D.charge D.charge_A₂ (-1) (Or.inr rfl)
    D.charge_v₂ k hk0 hk x

/-- `g₁³ = id`: the third iterate is translation by `v₁`, trivial on the torus. -/
theorem capMap₁_iterate_three (x : Torus n) : D.capMap₁^[3] x = x := by
  rw [capMap₁, affineCap_iterate D.A₁ D.v₁ 3 D.A₁_mulVec_v₁, D.A₁_pow_three, intAct_one]
  have : (toTorus fun i => ((3 : ℕ) : ℝ) * ((D.v₁ i : ℝ) / (3 : ℕ))) = 0 := by
    rw [← toTorus_intCast D.v₁]
    congr 1
    funext i
    push_cast
    ring
  rw [this, add_zero]

/-- `g₂⁴ = id`. -/
theorem capMap₂_iterate_four (x : Torus n) : D.capMap₂^[4] x = x := by
  rw [capMap₂, affineCap_iterate D.A₂ D.v₂ 4 D.A₂_mulVec_v₂, D.A₂_pow_four, intAct_one]
  have : (toTorus fun i => ((4 : ℕ) : ℝ) * ((D.v₂ i : ℝ) / (4 : ℕ))) = 0 := by
    rw [← toTorus_intCast D.v₂]
    congr 1
    funext i
    push_cast
    ring
  rw [this, add_zero]

theorem continuous_capMap₁ : Continuous D.capMap₁ := continuous_affineCap _ _ _

theorem continuous_capMap₂ : Continuous D.capMap₂ := continuous_affineCap _ _ _

end LatticeData

/-! ## The paper's rank-four instance -/

/-- The order-three cap map of the paper's center. -/
noncomputable abbrev capMap₁ : Torus 4 → Torus 4 := paperData.capMap₁

/-- The order-four cap map of the paper's center. -/
noncomputable abbrev capMap₂ : Torus 4 → Torus 4 := paperData.capMap₂

theorem capMap₁_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 3) (x : Torus 4) :
    capMap₁^[k] x ≠ x := paperData.capMap₁_iterate_ne k hk0 hk x

theorem capMap₂_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 4) (x : Torus 4) :
    capMap₂^[k] x ≠ x := paperData.capMap₂_iterate_ne k hk0 hk x

theorem capMap₁_iterate_three (x : Torus 4) : capMap₁^[3] x = x :=
  paperData.capMap₁_iterate_three x

theorem capMap₂_iterate_four (x : Torus 4) : capMap₂^[4] x = x :=
  paperData.capMap₂_iterate_four x

theorem continuous_capMap₁ : Continuous capMap₁ := paperData.continuous_capMap₁

theorem continuous_capMap₂ : Continuous capMap₂ := paperData.continuous_capMap₂

/-! ## The rank-one instance: rotations of the circle -/

theorem rankOne_capMap₁_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 3) (x : Torus 1) :
    rankOneData.capMap₁^[k] x ≠ x := rankOneData.capMap₁_iterate_ne k hk0 hk x

theorem rankOne_capMap₂_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 4) (x : Torus 1) :
    rankOneData.capMap₂^[k] x ≠ x := rankOneData.capMap₂_iterate_ne k hk0 hk x

end Center.Native
