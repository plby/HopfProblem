/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Freeness of a cyclic affine action with primitive charge

Let a linear automorphism `M` of finite order `m` preserve a lattice `L` and a vector `v ∈ L`, and
let `γ` be an `M`-invariant linear form whose values on `L` are integers `χ`.  If `χ(v)` is prime to
`m`, then for `0 < j < m` the affine map `x ↦ M^j x + (j/m) v` has no fixed point modulo `L`:
applying `γ` to a lattice vector `M^j x + (j/m) v - x` would give the integer `j χ(v) / m`.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped BigOperators

namespace AffineCyclicAction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option linter.unusedVariables false in
/-- A cyclic affine action whose translation part has charge prime to the order has no fixed
point modulo the lattice for the nontrivial powers. -/
theorem coprime_charge_no_fixed_point
    (L : Submodule ℤ E) (M : E ≃L[ℝ] E) (A : L ≃ₗ[ℤ] L)
    (hA : ∀ l : L, (A l : E) = M l) (m : ℕ) (hm : 0 < m)
    (hM : M ^ m = 1) (v : L) (hv : M v = v)
    (gamma : E →L[ℝ] ℝ) (hgamma : ∀ x, gamma (M x) = gamma x)
    (chi : L →+ ℤ) (hchi : ∀ l : L, gamma l = (chi l : ℝ))
    (hcop : Int.gcd (chi v) m = 1) (j : ℕ) (hj : 0 < j) (hjm : j < m) (x : E) :
  (M ^ j) x + ((j:ℝ) / m) • (v:E) - x ∉ L := by
  intro hmem
  have hpow : ∀ k : ℕ, ∀ y, gamma ((M ^ k) y) = gamma y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ]
      exact (ih (M y)).trans (hgamma y)
  have hval : (chi ⟨_, hmem⟩ : ℝ) * m = j * chi v := by
    rw [← hchi ⟨_, hmem⟩, ← hchi v]
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hpow]
    field_simp
    ring
  have hdvd : (m : ℤ) ∣ (j : ℤ) * chi v := by
    refine ⟨chi ⟨_, hmem⟩, ?_⟩
    have : ((j : ℤ) * chi v : ℝ) = ((m : ℤ) * chi ⟨_, hmem⟩ : ℤ) := by push_cast; linarith [hval]
    exact_mod_cast this
  have hgcd : Int.gcd (m : ℤ) (chi v) = 1 := by rw [Int.gcd_comm]; exact hcop
  have hmj : (m : ℤ) ∣ (j : ℤ) := Int.dvd_of_dvd_mul_left_of_gcd_one hdvd hgcd
  have := Nat.le_of_dvd hj (Int.natCast_dvd_natCast.mp hmj)
  omega

end AffineCyclicAction
