/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.FirstHurewicz
import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.ExtTerm

/-!
# Torsion in the first homology and the second cohomology

By the first Hurewicz theorem (`Lib/AlgebraicTopology/SingularHomology/FirstHurewicz.lean`)
`H₁(X; ℤ) ≅ π₁(X, b)^{ab}` for a path-connected `X`.  An element `g` of the fundamental group
whose `m`-th power lies in the commutator subgroup, but which is detected by a character to an
abelian group, therefore gives a nonzero element of `H₁(X; ℤ)` killed by `m`.  By the `Ext` half
of the universal coefficient theorem
(`Lib/AlgebraicTopology/SingularCochains/DualEvaluation/ExtTerm.lean`), `H²(X; ℤ) ≠ 0`.

This replaces the inference "`π₁(X) ↠ ℤ/m` with `m ≥ 2`, hence `H²(X; ℤ) ≠ 0`", which is false
as stated (`π₁(S¹) = ℤ ↠ ℤ/m` and `H²(S¹) = 0`): a surjection onto a cyclic group does not
produce torsion in the abelianization.  Torsion has to be exhibited, which is what the
hypothesis `Abelianization.of (g ^ m) = 1` does.

## Main results

* `SingularChains.hurewiczFunction_torsion` : `g^m ∈ [π₁, π₁]` and `χ g ≠ 1` for a character
  `χ` to an abelian group give `hurewiczFunction b g ≠ 0` with `m • hurewiczFunction b g = 0`.
* `SingularChains.singularCohomology_two_nontrivial_of_torsion` : under the same hypotheses,
  `H²(X; ULift ℤ) ≠ 0`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], Theorem 2A.1 and Theorem 3.2.
-/

noncomputable section

namespace SingularChains

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X)

/-- The Hurewicz image of a fundamental-group element is the first Hurewicz equivalence at its
abelianization class. -/
theorem hurewiczFunction_eq_firstHurewiczEquiv (g : FundamentalGroup X b) :
    hurewiczFunction b g = firstHurewiczEquiv b (Additive.ofMul (Abelianization.of g)) := rfl

/-- **Torsion in `H₁` from the fundamental group**: if `g ^ m` lies in the commutator subgroup
of `π₁(X, b)` while a character `χ` to an abelian group does not kill `g`, then the Hurewicz
image of `g` is a nonzero element of `H₁(X; ℤ)` killed by `m`. -/
theorem hurewiczFunction_torsion (g : FundamentalGroup X b) (m : ℤ)
    (hm : Abelianization.of (g ^ m) = 1) {M : Type*} [CommGroup M]
    (χ : FundamentalGroup X b →* M) (hχ : χ g ≠ 1) :
    hurewiczFunction b g ≠ 0 ∧ m • hurewiczFunction b g = 0 := by
  constructor
  · intro h0
    apply hχ
    rw [hurewiczFunction_eq_firstHurewiczEquiv] at h0
    have h1 : Additive.ofMul (Abelianization.of g) = 0 :=
      (firstHurewiczEquiv b).injective (by rw [h0, map_zero])
    have h2 : Abelianization.of g = 1 := h1
    have h3 := congrArg (Abelianization.lift χ) h2
    rwa [Abelianization.lift_apply_of, map_one] at h3
  · rw [hurewiczFunction_eq_firstHurewiczEquiv, ← map_zsmul]
    have h1 : m • Additive.ofMul (Abelianization.of g) = 0 := by
      change Additive.ofMul (Abelianization.of g ^ m) = Additive.ofMul 1
      rw [← map_zpow, hm]
    rw [h1, map_zero]

/-- **Torsion in `π₁` forces `H² ≠ 0`**: under the hypotheses of `hurewiczFunction_torsion`
with `m ≠ 0`, the second singular cohomology of `X` with coefficients in `ULift ℤ` is
nontrivial (the `Ext` half of the universal coefficient theorem). -/
theorem singularCohomology_two_nontrivial_of_torsion (g : FundamentalGroup X b) (m : ℤ)
    (hm0 : m ≠ 0) (hm : Abelianization.of (g ^ m) = 1) {M : Type*} [CommGroup M]
    (χ : FundamentalGroup X b →* M) (hχ : χ g ≠ 1) :
    Nontrivial ((AlgebraicTopology.SingularCochains.complex X
      (AddCommGrpCat.of (ULift.{0} ℤ))).homology 2) := by
  obtain ⟨hne, hzero⟩ := hurewiczFunction_torsion b g m hm χ hχ
  exact AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.singular_nontrivial_cohomology_of_torsion
    X 1 m hm0 (hurewiczFunction b g) hne hzero

end SingularChains

end
