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
import Center.Native.Lattice

/-!
# The fibre torus and the affine cap maps

The fibre of the center is `T⁴ = Λ ⊗ ℝ / Λ`, realised here as `Fin 4 → AddCircle 1`.  An
integer matrix `A` acts on it by `x ↦ (i ↦ ∑ j, A i j • x j)` (`intAct`), and the finite caps of
the paper's §2.5 are the affine maps

  `g_i : x ↦ A_i x + v_i / m_i`   (`capMap i`),

with `(m₁, v₁) = (3, ε)` and `(m₂, v₂) = (4, -ε')`.

The main statement is the arithmetic core of the paper's Lemma 2.4 (freeness of the finite
caps): for `0 < k < m_i` the `k`-th iterate `g_i^k`, which is `x ↦ A_i^k x + (k/m_i) v_i`, has
no fixed point on `T⁴`.  The proof is the paper's: apply the invariant character `γ` (the first
coordinate), which kills `A_i^k x - x` and leaves `k γ(v_i)/m_i = ±k/m_i ∉ ℤ`.
-/

namespace Center.Native

open scoped BigOperators

/-- The fibre torus `T⁴ = ℝ⁴ / ℤ⁴`. -/
abbrev Torus := Fin 4 → AddCircle (1 : ℝ)

/-- The quotient map `ℝ⁴ → T⁴`. -/
def toTorus (x : Fin 4 → ℝ) : Torus := fun i => (x i : AddCircle (1 : ℝ))

/-- The action of an integer matrix on the torus by integer combinations of coordinates. -/
def intAct (A : M4) (x : Torus) : Torus := fun i => ∑ j, A i j • x j

theorem intAct_one (x : Torus) : intAct 1 x = x := by
  funext i
  simp [intAct, Matrix.one_apply]

theorem intAct_mul (A B : M4) (x : Torus) : intAct (A * B) x = intAct A (intAct B x) := by
  funext i
  simp only [intAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem intAct_pow_succ (A : M4) (k : ℕ) (x : Torus) :
    intAct (A ^ (k + 1)) x = intAct A (intAct (A ^ k) x) := by
  rw [pow_succ', intAct_mul]

theorem intAct_add (A : M4) (x y : Torus) : intAct A (x + y) = intAct A x + intAct A y := by
  funext i
  simp [intAct, smul_add, Finset.sum_add_distrib]

theorem intAct_toTorus (A : M4) (x : Fin 4 → ℝ) :
    intAct A (toTorus x) = toTorus ((A.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  funext i
  simp only [intAct, toTorus, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- Translation by the image of an integer vector is trivial on the torus. -/
theorem toTorus_intCast (l : Λ) : toTorus (fun i => (l i : ℝ)) = 0 := by
  funext i
  simp only [toTorus, Pi.zero_apply]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨l i, by simp⟩

/-! ## The first coordinate is `γ` -/

/-- The first coordinate of `A₁^k x` is the first coordinate of `x`: the character `γ` is
invariant.  Stated for the torus action. -/
theorem intAct_A₁_pow_apply_zero (k : ℕ) (x : Torus) : intAct (A₁ ^ k) x 0 = x 0 := by
  have hrow : ∀ j, (A₁ ^ k) 0 j = if 0 = j then 1 else 0 := by
    intro j
    have h := γ_A₁_pow k (Pi.single j 1)
    simp only [γ, LinearMap.proj_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simpa using h
  simp [intAct, hrow]

theorem intAct_A₂_pow_apply_zero (k : ℕ) (x : Torus) : intAct (A₂ ^ k) x 0 = x 0 := by
  have hrow : ∀ j, (A₂ ^ k) 0 j = if 0 = j then 1 else 0 := by
    intro j
    have h := γ_A₂_pow k (Pi.single j 1)
    simp only [γ, LinearMap.proj_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simpa using h
  simp [intAct, hrow]

/-! ## The affine cap maps -/

/-- The translation part `v / m` of a cap, as a point of the torus. -/
noncomputable def capTranslation (v : Λ) (m : ℕ) : Torus := toTorus fun i => (v i : ℝ) / m

/-- The affine cap map `g : x ↦ A x + v/m`. -/
noncomputable def affineCap (A : M4) (v : Λ) (m : ℕ) (x : Torus) : Torus :=
  intAct A x + capTranslation v m

/-- The order-three cap map `g₁ : x ↦ A₁ x + ε/3`. -/
noncomputable def capMap₁ : Torus → Torus := affineCap A₁ v₁ 3

/-- The order-four cap map `g₂ : x ↦ A₂ x - ε'/4`. -/
noncomputable def capMap₂ : Torus → Torus := affineCap A₂ v₂ 4

/-- For `A v = v`, the `k`-th iterate of `x ↦ A x + v/m` is `x ↦ A^k x + (k/m) v`. -/
theorem affineCap_iterate (A : M4) (v : Λ) (m : ℕ) (hv : A.mulVec v = v) (k : ℕ) (x : Torus) :
    (affineCap A v m)^[k] x =
      intAct (A ^ k) x + toTorus fun i => (k : ℝ) * ((v i : ℝ) / m) := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, intAct_one, Nat.cast_zero, zero_mul]
    rw [show (toTorus fun _ => (0 : ℝ)) = 0 from funext fun i => by simp [toTorus], add_zero]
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

/-- The arithmetic core of Lemma 2.4: the `k`-th iterate of `g₁` has no fixed point for
`0 < k < 3`. -/
theorem capMap₁_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 3) (x : Torus) :
    capMap₁^[k] x ≠ x := by
  intro hfix
  rw [capMap₁, affineCap_iterate A₁ v₁ 3 A₁_mulVec_v₁] at hfix
  have h0 := congrFun hfix 0
  rw [Pi.add_apply, intAct_A₁_pow_apply_zero] at h0
  have hv : (v₁ 0 : ℝ) = 1 := by
    have : v₁ 0 = 1 := by decide
    rw [this]; simp
  simp only [toTorus, hv] at h0
  have hz : ((((k : ℝ) * (1 / (3 : ℕ))) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := congrArg (fun y => y - x 0) h0
    simpa using this
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hn' : (n : ℝ) = (k : ℝ) / 3 := by
    simp only [zsmul_eq_mul, mul_one, Nat.cast_ofNat] at hn
    rw [hn]; ring
  have h3 : (3 : ℝ) * n = k := by rw [hn']; ring
  have h3' : (3 : ℤ) * n = k := by exact_mod_cast h3
  omega

/-- The arithmetic core of Lemma 2.4: the `k`-th iterate of `g₂` has no fixed point for
`0 < k < 4`. -/
theorem capMap₂_iterate_ne (k : ℕ) (hk0 : 0 < k) (hk : k < 4) (x : Torus) :
    capMap₂^[k] x ≠ x := by
  intro hfix
  rw [capMap₂, affineCap_iterate A₂ v₂ 4 A₂_mulVec_v₂] at hfix
  have h0 := congrFun hfix 0
  rw [Pi.add_apply, intAct_A₂_pow_apply_zero] at h0
  have hv : (v₂ 0 : ℝ) = -1 := by
    have : v₂ 0 = -1 := by decide
    rw [this]; simp
  simp only [toTorus, hv] at h0
  have hz : ((((k : ℝ) * (-1 / (4 : ℕ))) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := congrArg (fun y => y - x 0) h0
    simpa using this
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  have hn' : (n : ℝ) = -(k : ℝ) / 4 := by
    simp only [zsmul_eq_mul, mul_one, Nat.cast_ofNat] at hn
    rw [hn]; ring
  have h4 : (4 : ℝ) * n = -k := by rw [hn']; ring
  have h4' : (4 : ℤ) * n = -k := by exact_mod_cast h4
  omega

/-- The third iterate of `g₁` is translation by `v₁`, which is trivial on the torus:
`g₁³ = id`. -/
theorem capMap₁_iterate_three (x : Torus) : capMap₁^[3] x = x := by
  rw [capMap₁, affineCap_iterate A₁ v₁ 3 A₁_mulVec_v₁, A₁_pow_three, intAct_one]
  have : (toTorus fun i => ((3 : ℕ) : ℝ) * ((v₁ i : ℝ) / (3 : ℕ))) = 0 := by
    rw [← toTorus_intCast v₁]
    congr 1
    funext i
    push_cast
    ring
  rw [this, add_zero]

/-- `g₂⁴ = id`. -/
theorem capMap₂_iterate_four (x : Torus) : capMap₂^[4] x = x := by
  rw [capMap₂, affineCap_iterate A₂ v₂ 4 A₂_mulVec_v₂, A₂_pow_four, intAct_one]
  have : (toTorus fun i => ((4 : ℕ) : ℝ) * ((v₂ i : ℝ) / (4 : ℕ))) = 0 := by
    rw [← toTorus_intCast v₂]
    congr 1
    funext i
    push_cast
    ring
  rw [this, add_zero]

/-! ## Continuity -/

theorem continuous_intAct (A : M4) : Continuous (intAct A) := by
  unfold intAct
  fun_prop

theorem continuous_affineCap (A : M4) (v : Λ) (m : ℕ) : Continuous (affineCap A v m) := by
  unfold affineCap
  exact (continuous_intAct A).add continuous_const

theorem continuous_capMap₁ : Continuous capMap₁ := continuous_affineCap _ _ _

theorem continuous_capMap₂ : Continuous capMap₂ := continuous_affineCap _ _ _

end Center.Native
