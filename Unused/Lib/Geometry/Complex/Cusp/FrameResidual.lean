/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

/-!
# The negative gauge polynomial and covariant frame residuals

For a square-zero endomorphism `D` of a complex vector space and a vector `c`, the polynomial
`k(z) = -z c - (z(z-1)/2) D c` satisfies the affine recursion `k(ζ+1) = k(ζ) + D k(ζ) - c`.

For a continuous family of frames `P(s, z) : V ≃ W` between finite-dimensional real spaces which is
covariant, `P(s+1, z) ∘ M = P(s, z)`, a curve `k` with `k(s+1) = M k(s) - c` and a family `a` with
`a(s+1, z) = a(s, z) - P(s+1, z) c`, the residual `E = P⁻¹ a - k` and its negative are continuous
and `M`-covariant.
-/

@[expose] public section

noncomputable section

open Set Function Topology

universe u v w

namespace ComplexManifold

/-- The negative gauge polynomial of a square-zero endomorphism satisfies the affine
recursion `k(ζ+1) = k(ζ) + D k(ζ) - c`. -/
theorem squareZero_negativePolynomial {W : Type u} [AddCommGroup W] [Module ℂ W]
    (D : W →ₗ[ℂ] W) (hD : D.comp D = 0) (c : W) (ζ : ℂ) :
    let k := fun z : ℂ => -z • c - (z*(z-1)/2) • D c
    k (ζ+1) = k ζ + D (k ζ) - c := by
  intro k
  have hDD : D (D c) = 0 := LinearMap.congr_fun hD c
  simp only [k, map_sub, map_smul, hDD, smul_zero, sub_zero]
  module

/-- The residual of a covariant frame family against an affine curve is continuous and covariant,
and so is its negative. -/
theorem covariantFrameResidual {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {Z : Type w} [TopologicalSpace Z]
    (M : V ≃L[ℝ] V) (c : V) (P : ℝ → Z → V ≃L[ℝ] W)
    (k : ℝ → V) (a : ℝ × Z → W)
    (hP : Continuous (fun p : ℝ × Z => (P p.1 p.2).toContinuousLinearMap))
    (hk : Continuous k) (ha : Continuous a)
    (hPM : ∀ s z x, P (s+1) z (M x) = P s z x)
    (hks : ∀ s, k (s+1) = M (k s) - c)
    (has : ∀ s z, a (s+1,z) = a (s,z) - P (s+1) z c) :
    let E := fun p : ℝ × Z => (P p.1 p.2).symm (a p) - k p.1
    Continuous E ∧ (∀ s z, E (s+1,z) = M (E (s,z))) ∧
    Continuous (fun p => -E p) ∧ ∀ s z, -E (s+1,z) = M (-E (s,z)) := by
  intro E
  have hinv : Continuous (fun p : ℝ × Z => ((P p.1 p.2).symm : W →L[ℝ] V)) := by
    have h : (fun p : ℝ × Z => ((P p.1 p.2).symm : W →L[ℝ] V)) =
        ContinuousLinearMap.inverse ∘ (fun p : ℝ × Z => (P p.1 p.2).toContinuousLinearMap) := by
      funext p
      simp only [Function.comp_apply]
      exact (ContinuousLinearMap.inverse_equiv (P p.1 p.2)).symm
    rw [h]
    exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun p : ℝ × Z => (P p.1 p.2).toContinuousLinearMap) (x := p)
        (contDiffAt_map_inverse (n := 0) (P p.1 p.2)).continuousAt hP.continuousAt
  have hE : Continuous E := (hinv.clm_apply ha).sub (hk.comp continuous_fst)
  have hsymm : ∀ s z y, (P (s+1) z).symm y = M ((P s z).symm y) := by
    intro s z y
    rw [ContinuousLinearEquiv.symm_apply_eq, hPM, ContinuousLinearEquiv.apply_symm_apply]
  have hcov : ∀ s z, E (s+1,z) = M (E (s,z)) := by
    intro s z
    show (P (s+1) z).symm (a (s+1,z)) - k (s+1) = M ((P s z).symm (a (s,z)) - k s)
    rw [has, hks, map_sub, ContinuousLinearEquiv.symm_apply_apply, hsymm, map_sub]
    abel
  exact ⟨hE, hcov, hE.neg, fun s z => by rw [hcov, map_neg]⟩

end ComplexManifold
