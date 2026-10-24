/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect
import Lib.Topology.MappingTorus.SquareZeroWinding

/-!
# Square-zero polynomials and affine untwisting

For a monodromy with `(M - 1)² = 0` the polynomial `p_v(s) = s v + (s (s - 1) / 2) (M - 1) v`
satisfies `p_v(s + 1) = M p_v(s) + v`, and more generally
`p_v(s + j) - M^j p_v(s) = j v + (j (j - 1) / 2) (M - 1) v` for every integer `j`, the second
coefficient being an integer.  Reducing `p_d` for a lattice vector `d` gives a smooth translation
section of class `[d]`.  A path `k` with `k (s + 1) = M k s + c` untwists the affine mapping torus:
`[x, s] ↦ [x - k s, s]` is a smooth isomorphism `A_{M,c} → A_{M,0}` over the circle commuting with
every translation.  Such a `k` exists smoothly for every `M`; the constant conjugacy question is a
different one.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-! ### The square-zero polynomial -/

/-- The polynomial `p_v(s) = s v + (s (s - 1) / 2) (M v - v)`. -/
def polynomial (M : E ≃L[ℝ] E) (v : E) (s : ℝ) : E :=
  s • v + (s * (s - 1) / 2) • (M v - v)

/-- Under `(M - 1)² = 0` the operator `M` fixes `M v - v`. -/
theorem monodromy_nilpotent (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    M (M v - v) = M v - v := by
  have h := congrArg (fun T : E →L[ℝ] E => T v) hM
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

/-- The square-zero polynomial vanishes at `0`, equals `v` at `1`, and satisfies
`p_v(s + 1) = M p_v(s) + v`. -/
theorem polynomial_recurrence (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    polynomial M v 0 = 0 ∧ polynomial M v 1 = v ∧
      ∀ s, polynomial M v (s + 1) = M (polynomial M v s) + v := by
  refine ⟨by simp [polynomial], by simp [polynomial], fun s => ?_⟩
  have hN := monodromy_nilpotent M hM v
  simp only [polynomial, map_add, map_smul, hN]
  have hMv : M v = v + (M v - v) := by abel
  rw [hMv]
  simp only [add_sub_cancel_left, smul_add]
  rw [show (s + 1) * (s + 1 - 1) / 2 = s + s * (s - 1) / 2 by ring, add_smul, add_smul, one_smul]
  abel

/-- The square-zero polynomial is smooth. -/
theorem polynomial_smooth (M : E ≃L[ℝ] E) (v : E) : ContDiff ℝ ∞ (polynomial M v) :=
  (contDiff_id.smul contDiff_const).add
    (((contDiff_id.mul (contDiff_id.sub contDiff_const)).div_const 2).smul contDiff_const)

/-- Under `(M - 1)² = 0`: `M^j = 1 + j (M - 1)` for every integer `j`, the polynomial satisfies
`p_v(s + j) - M^j p_v(s) = j v + (j (j - 1) / 2) (M v - v)`, and `j (j - 1) / 2` is an integer. -/
theorem polynomial_integer (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) (j : ℤ) (s : ℝ) :
    (∀ x, (M ^ j) x = x + (j : ℝ) • (M x - x)) ∧
      polynomial M v (s + j) - (M ^ j) (polynomial M v s) =
        j • v + (j * (j - 1) / 2 : ℤ) • (M v - v) ∧
      ((j * (j - 1) / 2 : ℤ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  have hN := monodromy_nilpotent M hM
  have hpow : ∀ x, (M ^ j) x = x + (j : ℝ) • (M x - x) := by
    induction j using Int.induction_on with
    | zero => intro x; simp; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one]
      change (M ^ (n : ℤ)) (M x) = _
      rw [ih, ← map_sub, hN]
      push_cast
      have : M x = x + (M x - x) := by abel
      rw [add_smul, one_smul]
      nth_rewrite 1 [this]
      abel
    | pred n ih =>
      intro x
      rw [zpow_sub_one]
      change (M ^ (-(n : ℤ))) (M.symm x) = _
      have hinv : M.symm x = x - (M x - x) := by
        apply M.injective
        rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, hN]
        abel
      have hinv' : M (M.symm x) - M.symm x = M x - x := by
        rw [ContinuousLinearEquiv.apply_symm_apply, hinv]
        abel
      rw [ih, hinv', hinv]
      push_cast
      rw [sub_smul, one_smul]
      abel
  have hdiv : (2 : ℤ) ∣ j * (j - 1) := by
    rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (j - 1), by rw [hk]; ring⟩
    · exact ⟨j * k, by rw [hk]; ring⟩
  have hcast : ((j * (j - 1) / 2 : ℤ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    rw [Int.cast_div hdiv (by norm_num)]
    push_cast
    ring
  refine ⟨hpow, ?_, hcast⟩
  have hMP : M (polynomial M v s) - polynomial M v s = s • (M v - v) := by
    rw [polynomial, map_add, map_smul, map_smul, hN]
    module
  rw [hpow, hMP, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hcast]
  simp only [polynomial]
  module

/-- For `(M - 1)² = 0` and a lattice vector `d`, the reduction of `p_d` is a smooth translation
section of class `[d]`, and its integer multiples have the multiple classes. -/
theorem polynomial_section (D : Data E) [DiscreteTopology D.lattice]
    (hM : (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (d : D.lattice) :
    ∃ f : D.Section, (∀ s, f.1 s = D.lattice.mkQ (polynomial D.monodromy d s)) ∧
      ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ f.1 ∧
      ∀ l : ℤ, D.defect (l • f) = l • D.image.mkQ d := by
  obtain ⟨-, -, hrec⟩ := polynomial_recurrence D.monodromy hM (d : E)
  have hd0 : D.lattice.mkQ (d : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr d.2
  let f : D.Section := ⟨⟨fun s => D.lattice.mkQ (polynomial D.monodromy d s),
    D.lattice.continuous_mkQ.comp (polynomial_smooth D.monodromy d).continuous⟩, fun s => by
      change D.lattice.mkQ (polynomial D.monodromy d (s + 1)) =
        D.fibreMonodromy (D.lattice.mkQ (polynomial D.monodromy d s))
      rw [hrec, map_add, hd0, add_zero]
      rfl⟩
  have hdef : D.defect f = D.image.mkQ d :=
    D.defect_lift f ⟨polynomial D.monodromy d, (polynomial_smooth D.monodromy d).continuous⟩
      (fun s => rfl) d (fun s => by
        change polynomial D.monodromy d (s + 1) - D.monodromy (polynomial D.monodromy d s) = d
        rw [hrec, add_sub_cancel_left])
  refine ⟨f, fun s => rfl, (D.lattice_smooth).2.1.comp (polynomial_smooth D.monodromy d).contMDiff,
    fun l => ?_⟩
  rw [← defectHom_apply, map_zsmul, defectHom_apply, hdef]

end Data

end MappingTorus.LatticeModel

end
