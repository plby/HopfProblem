/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.SpectralObject.StableEndpoint
public import Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence

/-!
# Vanishing of the total group of a first-quadrant spectral object

For a spectral object `X` indexed by the extended integers, the total filtration of
`Lib/Algebra/Homology/SpectralObject/TotalFiltration.lean` on the total group `H^n(⊥ → ⊤)` has
successive quotients the stable endpoints `X.stableE n q`
(`Lib/Algebra/Homology/SpectralObject/StableEndpoint.lean`).  When the spectral object is
first-quadrant, the filtration starts at `⊥` in levels `q ≤ 0` and reaches the whole group in
levels `q > n`, so finitely many stable endpoints control the total group: if
`X.stableE n q = 0` for every `0 ≤ q ≤ n`, then `H^n(⊥ → ⊤) = 0`.

This is the converse direction of the abutment argument of
`Lib/Algebra/Homology/SpectralObject/FinitePageStabilization.lean` (there a vanishing total
group kills its stable endpoints; here vanishing stable endpoints kill the total group).

## Main results

* `CategoryTheory.Abelian.SpectralObject.totalFiltration_succ_eq_of_isZero_stableE` : a vanishing
  stable endpoint identifies two consecutive filtration levels.
* `CategoryTheory.Abelian.SpectralObject.totalFiltration_eq_bot_of_le_zero`,
  `.totalFiltration_eq_top_of_lt` : the filtration of a first-quadrant spectral object is
  trivial in levels `≤ 0` and everything in levels `> n`.
* `CategoryTheory.Abelian.SpectralObject.isZero_total_of_isZero_stableE` : the total group of a
  first-quadrant spectral object vanishes when its stable endpoints in that degree do.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §5.2 (bounded filtrations
  and convergence of first-quadrant spectral sequences).
-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable (X : SpectralObject AddCommGrpCat EInt)

/-- A vanishing stable endpoint identifies the two filtration levels around it. -/
lemma totalFiltration_succ_eq_of_isZero_stableE (n q : ℤ) (h : IsZero (X.stableE n q)) :
    X.totalFiltration n ((q + 1 : ℤ) : EInt) = X.totalFiltration n (q : EInt) := by
  refine le_antisymm ?_ (X.totalFiltration_mono n (by simp))
  intro x hx
  have hsub : Subsingleton (X.stableE n q) := AddCommGrpCat.subsingleton_of_isZero h
  have hzero : X.totalFiltrationToStableE n q ⟨x, hx⟩ = 0 := Subsingleton.elim _ _
  have hker : (⟨x, hx⟩ : X.totalFiltration n ((q + 1 : ℤ) : EInt)) ∈
      (X.totalFiltrationToStableE n q).ker := AddMonoidHom.mem_ker.mpr hzero
  rw [X.totalFiltrationToStableE_ker] at hker
  exact AddSubgroup.mem_addSubgroupOf.mp hker

variable [X.IsFirstQuadrant]

/-- In a first-quadrant spectral object the total filtration is trivial in nonpositive
levels. -/
lemma totalFiltration_eq_bot_of_le_zero (n : ℤ) (q : EInt) (hq : q ≤ ((0 : ℤ) : EInt)) :
    X.totalFiltration n q = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro x ⟨y, rfl⟩
  have hy : y = 0 :=
    (AddCommGrpCat.subsingleton_of_isZero
      (X.isZero₁_of_isFirstQuadrant ⊥ q bot_le hq n)).elim _ _
  simp [hy]

/-- In a first-quadrant spectral object the total filtration in total degree `n` is everything
from level `n + 1` on. -/
lemma totalFiltration_eq_top_of_lt (n : ℤ) (q : EInt) (hq : (n : EInt) < q) :
    X.totalFiltration n q = ⊤ := by
  rw [totalFiltration, AddMonoidHom.range_eq_top]
  intro x
  have hex := (ShortComplex.ab_exact_iff_function_exact
    (X.sc₂ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : q ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _) n)).mp
    (X.exact₂ (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : q ≤ ⊤))
      (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) (Subsingleton.elim _ _) n)
  have hzero : IsZero ((X.H n).obj (mk₁ (homOfLE (le_top : q ≤ ⊤)))) :=
    X.isZero₂_of_isFirstQuadrant q ⊤ le_top n hq
  obtain ⟨y, hy⟩ := (hex x).mp ((AddCommGrpCat.subsingleton_of_isZero hzero).elim _ _)
  exact ⟨y, hy⟩

/-- The total filtration of a first-quadrant spectral object stays trivial through every level
whose stable endpoints vanish. -/
lemma totalFiltration_eq_bot_of_isZero_stableE (n : ℕ) (k : ℕ) (hk : k ≤ n + 1)
    (h : ∀ q : ℕ, q ≤ n → IsZero (X.stableE n q)) :
    X.totalFiltration n ((k : ℤ) : EInt) = ⊥ := by
  induction k with
  | zero => exact X.totalFiltration_eq_bot_of_le_zero n _ le_rfl
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
      X.totalFiltration_succ_eq_of_isZero_stableE n k (h k (by omega))]
    exact ih (by omega)

/-- **Vanishing of the total group**: a first-quadrant spectral object whose stable endpoints
in total degree `n` all vanish has vanishing total group `H^n(⊥ → ⊤)`. -/
theorem subsingleton_total_of_isZero_stableE (n : ℕ)
    (h : ∀ q : ℕ, q ≤ n → IsZero (X.stableE n q)) :
    Subsingleton ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  have hbot := X.totalFiltration_eq_bot_of_isZero_stableE n (n + 1) le_rfl h
  have htop : X.totalFiltration n (((n + 1 : ℕ) : ℤ) : EInt) = ⊤ :=
    X.totalFiltration_eq_top_of_lt n _ (by
      rw [WithBotTop.coe_lt_coe]; push_cast; omega)
  refine ⟨fun x y => ?_⟩
  have hx : x ∈ X.totalFiltration n (((n + 1 : ℕ) : ℤ) : EInt) := by rw [htop]; trivial
  have hy : y ∈ X.totalFiltration n (((n + 1 : ℕ) : ℤ) : EInt) := by rw [htop]; trivial
  rw [hbot] at hx hy
  rw [AddSubgroup.mem_bot] at hx hy
  rw [hx, hy]

/-- Categorical form of `subsingleton_total_of_isZero_stableE`. -/
theorem isZero_total_of_isZero_stableE (n : ℕ)
    (h : ∀ q : ℕ, q ≤ n → IsZero (X.stableE n q)) :
    IsZero ((X.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  have := X.subsingleton_total_of_isZero_stableE n h
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- The bottom stable endpoint of a first-quadrant spectral object is the first level of the
total filtration: since the level `0` vanishes, the projection of the level `1` onto
`X.stableE n 0` is injective. -/
def finalGradedPieceAddEquivSubgroup (n : ℕ) :
    X.stableE n 0 ≃+ X.totalFiltration n (1 : EInt) :=
  (AddEquiv.ofBijective (X.totalFiltrationToStableE n 0)
    ⟨by
      rw [← AddMonoidHom.ker_eq_bot_iff, X.totalFiltrationToStableE_ker,
        X.totalFiltration_eq_bot_of_le_zero n _ le_rfl]
      exact AddSubgroup.bot_addSubgroupOf _,
     X.totalFiltrationToStableE_surjective n 0⟩).symm

/-- `finalGradedPieceAddEquivSubgroup` inverts the projection of the first filtration level
onto the bottom stable endpoint. -/
theorem finalGradedPieceAddEquivSubgroup_apply (n : ℕ) (x : X.totalFiltration n (1 : EInt)) :
    finalGradedPieceAddEquivSubgroup X n (X.totalFiltrationToStableE n 0 x) = x :=
  AddEquiv.symm_apply_apply _ x

end CategoryTheory.Abelian.SpectralObject
