/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The logarithmic shear has no continuous extension

In a toric chart with coordinates `(ξ₀, ξ₁, ξ₂)` the paths `r ↦ (1, r^a, r^(1-a))`, `0 < a < 1`,
all tend to `(1, 0, 0)` as `r → 0⁺`.  The logarithmic shear multiplies the first coordinate by the
phase `exp (2π i z (1 - a))`, which depends on the path.  When the limit points `(c, 0, 0)`, `c ≠ 0`,
stay distinct in a Hausdorff quotient, two paths with different phases show that the shear has no
continuous extension to the central fibre.

A translation of a torsion-free abelian group which preserves a nonempty finite set is zero; this
is the reason distinct limit points on one torus orbit are not identified by translating deck
transformations.
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped BigOperators Matrix

namespace ToricLogarithmicShear

/-- The test path `r ↦ (1, r^a, r^(1-a))` in a toric chart. -/
def path (a r : ℝ) : Fin 3 → ℂ := ![1, (r ^ a : ℝ), (r ^ (1-a) : ℝ)]

/-- The phase `exp (2π i z (1 - a))` acquired along the path of exponent `a`. -/
def phase (z : ℤ) (a : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z * (1-a))

/-- The image of the test path under the logarithmic shear. -/
def imagePath (z : ℤ) (a r : ℝ) : Fin 3 → ℂ :=
  ![phase z a, (r ^ a : ℝ), (r ^ (1-a) : ℝ) / phase z a]

private theorem tendsto_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => ((r ^ a : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h : Tendsto (fun r : ℝ => r ^ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    simpa [Real.zero_rpow ha.ne'] using this.mono_left nhdsWithin_le_nhds
  have h' := (Complex.continuous_ofReal.tendsto 0).comp h
  simpa [Function.comp_def] using h'

/-- Both test paths tend to the corresponding points of the central fibre. -/
theorem path_limits (z : ℤ) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
  Filter.Tendsto (path a) (nhdsWithin 0 (Set.Ioi 0)) (nhds ![1,0,0]) ∧
  Filter.Tendsto (imagePath z a) (nhdsWithin 0 (Set.Ioi 0)) (nhds ![phase z a,0,0]) := by
  have h1 := tendsto_rpow_zero ha
  have h2 := tendsto_rpow_zero (a := 1 - a) (by linarith)
  constructor
  · refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · simp [path]
    · simpa [path] using h1
    · simpa [path] using h2
  · refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · simp [imagePath]
    · simpa [imagePath] using h1
    · simpa [imagePath] using h2.div_const (phase z a)

/-- For `z ≠ 0` two exponents in `(0, 1)` give different phases. -/
theorem distinct_phases (z : ℤ) (hz : z ≠ 0) :
  ∃ a b : ℝ, a ∈ Set.Ioo 0 1 ∧ b ∈ Set.Ioo 0 1 ∧ phase z a ≠ phase z b := by
  have hzabs : (0 : ℝ) < |(z : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hz)
  have hzone : (1 : ℝ) ≤ |(z : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  refine ⟨1/2, 1/2 + 1/(4*|(z:ℝ)|), ⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ?_⟩
  · positivity
  · have : 1/(4*|(z:ℝ)|) ≤ 1/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · intro h
    rw [phase, phase, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have key : ((z : ℂ) * (1/(4*|(z:ℝ)|) : ℝ)) = (n : ℂ) := by
      have : (2 * Real.pi * Complex.I : ℂ) * ((z : ℂ) * (1/(4*|(z:ℝ)|) : ℝ)) =
          (2 * Real.pi * Complex.I) * n := by
        push_cast at hn ⊢; linear_combination hn
      exact mul_left_cancel₀ hpi this
    have key' : (z : ℝ) * (1/(4*|(z:ℝ)|)) = n := by exact_mod_cast key
    rcases lt_trichotomy (z : ℝ) 0 with h | h | h
    · rw [abs_of_neg h] at key'
      have : (n : ℝ) * 4 = -1 := by
        rw [← key']; field_simp
      have : n * 4 = -1 := by exact_mod_cast this
      omega
    · exact Int.cast_ne_zero.2 hz h
    · rw [abs_of_pos h] at key'
      have : (n : ℝ) * 4 = 1 := by
        rw [← key']; field_simp
      have : n * 4 = 1 := by exact_mod_cast this
      omega

/-- The logarithmic shear of nonzero integer slope admits no continuous extension to the central
fibre of a Hausdorff quotient in which the central points `(c, 0, 0)`, `c ≠ 0`, stay distinct. -/
theorem no_continuous_extension {Q : Type u} [TopologicalSpace Q] [T2Space Q]
    (q : (Fin 3 → ℂ) → Q) (hq : ∀ c : ℂ, c ≠ 0 → ContinuousAt q ![c,0,0])
    (hsep : ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → q ![c,0,0] = q ![d,0,0] → c = d)
    (z : ℤ) (hz : z ≠ 0) :
  ¬ ∃ F : Q → Q, Continuous F ∧
    ∀ a ∈ Set.Ioo (0:ℝ) 1, ∀ r ∈ Set.Ioo (0:ℝ) 1,
      F (q (path a r)) = q (imagePath z a r) := by
  rintro ⟨F, hF, hFeq⟩
  have hphase : ∀ a, phase z a ≠ 0 := fun a => Complex.exp_ne_zero _
  have hlim : ∀ a ∈ Set.Ioo (0:ℝ) 1, F (q ![1,0,0]) = q ![phase z a,0,0] := by
    intro a ha
    obtain ⟨hp, hi⟩ := path_limits z a ha.1 ha.2
    have hl : Tendsto (fun r => F (q (path a r))) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (F (q ![1,0,0]))) :=
      (hF.tendsto _).comp ((hq 1 one_ne_zero).tendsto.comp hp)
    have hr : Tendsto (fun r => q (imagePath z a r)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (q ![phase z a,0,0])) :=
      (hq _ (hphase a)).tendsto.comp hi
    have hev : (fun r => F (q (path a r))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun r => q (imagePath z a r)) := by
      have : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := Ioo_mem_nhdsGT one_pos
      filter_upwards [this] with r hr using hFeq a ha r hr
    exact tendsto_nhds_unique (hl.congr' hev) hr
  obtain ⟨a, b, ha, hb, hab⟩ := distinct_phases z hz
  exact hab (hsep _ _ (hphase a) (hphase b) ((hlim a ha).symm.trans (hlim b hb)))

/-- A translation of a torsion-free abelian group preserving a nonempty finite set is zero. -/
theorem finite_translation_stabilizer {V : Type u} [AddCommGroup V] [IsAddTorsionFree V]
    (s : Finset V) (hs : s.Nonempty) (v : V)
    (hv : ∀ x, x ∈ s ↔ v + x ∈ s) : v = 0 := by
  have himage : s.map (addLeftEmbedding v) = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact (hv x).1 hx
    · simp
  have hsum : ∑ x ∈ s, (v + x) = ∑ x ∈ s, x := by
    conv_rhs => rw [← himage]
    simp
  rw [Finset.sum_add_distrib, Finset.sum_const, add_eq_right] at hsum
  have hcard : s.card ≠ 0 := (Finset.card_pos.2 hs).ne'
  exact (IsAddTorsionFree.nsmul_right_injective hcard) (by simpa using hsum)

end ToricLogarithmicShear
