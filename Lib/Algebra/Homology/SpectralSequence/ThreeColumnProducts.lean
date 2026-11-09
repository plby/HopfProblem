/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.SpectralObject.FinitePageStabilization
public import Lib.Algebra.Homology.SpectralSequence.NatLowerEdgeConverse
public import Lib.Algebra.Homology.SpectralSequence.UnitFirstDifferential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Three-column spectral sequences with two product identities

Let `X` be a first-quadrant spectral object of abelian groups with spectral sequence
`E₂^{a,b} ⇒ Aᵃ⁺ᵇ`, supported in the columns `a ≤ 2`, with `E₂^{1,1} = E₂^{1,2} = 0`, free cyclic
groups `E₂^{0,i} = ℤ aᵢ` (`i = 1, 2, 3`), `E₂^{2,j} = ℤ tⱼ` (`j = 0, 1, 2`), an element `t₄` of
infinite order in `E₂^{2,4}`, and biadditive page products with
`a₁a₂ = R a₃`, `a₂a₃ = 0`, `t₀a₂ = (R+S) t₂`, `a₁t₁ = S t₂`, `t₁a₃ = -T t₄`, `a₂t₂ = T t₄`,
for integers with `R + S ≠ 0`, `T ≠ 0`, satisfying the two derivation equations
`d₂(a₁a₂) = (d₂a₁)a₂ - a₁(d₂a₂)` and `d₂(a₂a₃) = (d₂a₂)a₃ + a₂(d₂a₃)`. If moreover `A¹ = 0` and
`A²` is torsion-free, then the three differentials `d₂ : E₂^{0,i} → E₂^{2,i-1}` are
multiplication by one and the same unit `m = ±1`, and `A² = A³ = 0`.

Proof. Write `d₂a₁ = m t₀`, `d₂a₂ = n t₁`, `d₂a₃ = r t₂`. The unit first differential
(`firstDifferential_bijective_of_lowTotal`) gives `m = ±1`. The first derivation equation gives
`R r = (R+S) m - S n`, the second gives `T (r - n) = 0` since `t₄` has infinite order, so `r = n`
and then `(R+S)(r - m) = 0`, so `r = m`. With three columns, the terms `E∞^{a,b}` in total degrees
two and three are the kernels of the column-zero differentials, the column-one groups and the
cokernels of the differentials into column two; all vanish, so the finite filtrations give
`A² = A³ = 0`.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §5.2
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

/-- An additive map between free cyclic groups sending a generator to a unit multiple of a
generator is bijective. -/
private theorem bijective_of_generator_unit {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (eA : A ≃+ ℤ) (eB : B ≃+ ℤ) (m : ℤ) (hm : m = -1 ∨ m = 1)
    (hf : f (eA.symm 1) = m • eB.symm 1) : Function.Bijective f := by
  have hx : ∀ x : A, x = eA x • eA.symm 1 := fun x => by
    apply eA.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hfx : ∀ x : A, eB (f x) = eA x * m := fun x => by
    have h : f x = (eA x * m) • eB.symm 1 := by
      conv_lhs => rw [hx x]
      rw [map_zsmul, hf, smul_smul]
    rw [h, map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hm2 : m * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · have h := congrArg eB hxy
    rw [hfx, hfx] at h
    have h' := congrArg (· * m) h
    simp only [mul_assoc, hm2, mul_one] at h'
    exact eA.injective h'
  · refine ⟨eA.symm (eB z * m), eB.injective ?_⟩
    rw [hfx, AddEquiv.apply_symm_apply, mul_assoc, hm2, mul_one]

/-- An integer multiple of a generator of a free cyclic group. -/
private theorem eq_smul_generator {B : Type*} [AddCommGroup B] (eB : B ≃+ ℤ) (y : B) :
    y = eB y • eB.symm 1 := by
  apply eB.injective
  rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- Page-four vanishing at `(2,1)`: the cokernel of a surjective `d₂ : E₂^{0,2} → E₂^{2,1}`
when `E₂^{4,0} = 0`. -/
private theorem isZero_pageFour_twoOne_of_epi
    (P : CategoryTheory.E₂CohomologicalSpectralSequenceNat AddCommGrpCat.{u})
    (h : Epi ((P.page 2).d (0, 2) (2, 1))) (h40 : IsZero ((P.page 2).X (4, 0))) :
    IsZero ((P.page 4).X (2, 1)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, 2) (2, 1) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hrel' : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (2, 1) (4, 0) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hTo : Epi ((P.page 2).dTo (2, 1)) := epi_of_epi_fac ((P.page 2 le_rfl).xPrevIso_comp_dTo hrel)
  have hFrom : (P.page 2).dFrom (2, 1) = 0 :=
    (IsZero.of_iso h40 ((P.page 2 le_rfl).xNextIso hrel')).eq_of_tgt _ _
  have hexact : (P.page 2).ExactAt (2, 1) :=
    (((P.page 2).sc (2, 1)).exact_iff_epi hFrom).mpr hTo
  have h3 : IsZero ((P.page 3).X (2, 1)) :=
    IsZero.of_iso (((P.page 2).exactAt_iff_isZero_homology (2, 1)).mp hexact)
      (P.iso 2 3 (2, 1)).symm
  exact SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero P 3 (by omega) (2, 1) h3

/-- Page-five vanishing at `(0,3)`: the kernel of an injective `d₂ : E₂^{0,3} → E₂^{2,2}`. -/
private theorem isZero_pageFive_zeroThree_of_mono
    (P : CategoryTheory.E₂CohomologicalSpectralSequenceNat AddCommGrpCat.{u})
    (h : Mono ((P.page 2).d (0, 3) (2, 2))) : IsZero ((P.page 5).X (0, 3)) := by
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, 3) (2, 2) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  have hFrom : Mono ((P.page 2).dFrom (0, 3)) :=
    mono_of_mono_fac ((P.page 2 le_rfl).dFrom_comp_xNextIso hrel)
  have hTo : (P.page 2).dTo (0, 3) = 0 := by
    apply (P.page 2).dTo_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  have hexact : (P.page 2).ExactAt (0, 3) :=
    (((P.page 2).sc (0, 3)).exact_iff_mono hTo).mpr hFrom
  have h3 : IsZero ((P.page 3).X (0, 3)) :=
    IsZero.of_iso (((P.page 2).exactAt_iff_isZero_homology (0, 3)).mp hexact)
      (P.iso 2 3 (0, 3)).symm
  exact SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero P 4 (by omega) (0, 3)
    (SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero P 3 (by omega) (0, 3) h3)

/-- In a three-column first-quadrant spectral object with free cyclic edge groups, two product
identities and their derivation equations, together with `A¹ = 0` and torsion-free `A²`, all
three edge differentials are multiplication by one unit and `A² = A³ = 0`. -/
theorem lowerDifferentials_bijective_and_lowTotal_subsingleton
    (X : Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (hcolumns : ∀ a b : ℕ, 3 ≤ a → IsZero ((X.E₂SpectralSequenceNat.page 2).X (a, b)))
    (hm11 : IsZero ((X.E₂SpectralSequenceNat.page 2).X (1, 1))) (hm12 : IsZero ((X.E₂SpectralSequenceNat.page 2).X (1, 2)))
    (e01 : ((X.E₂SpectralSequenceNat.page 2).X (0, 1)) ≃+ ℤ)
    (e02 : ((X.E₂SpectralSequenceNat.page 2).X (0, 2)) ≃+ ℤ)
    (e03 : ((X.E₂SpectralSequenceNat.page 2).X (0, 3)) ≃+ ℤ)
    (e20 : ((X.E₂SpectralSequenceNat.page 2).X (2, 0)) ≃+ ℤ)
    (e21 : ((X.E₂SpectralSequenceNat.page 2).X (2, 1)) ≃+ ℤ)
    (e22 : ((X.E₂SpectralSequenceNat.page 2).X (2, 2)) ≃+ ℤ)
    (t4 : ((X.E₂SpectralSequenceNat.page 2).X (2, 4))) (ht4 : Function.Injective (fun z : ℤ => z • t4))
    (p12 : ((X.E₂SpectralSequenceNat.page 2).X (0, 1)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 2)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 3)))
    (p23 : ((X.E₂SpectralSequenceNat.page 2).X (0, 2)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 3)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 5)))
    (p02 : ((X.E₂SpectralSequenceNat.page 2).X (2, 0)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 2)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 2)))
    (p11 : ((X.E₂SpectralSequenceNat.page 2).X (0, 1)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 1)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 2)))
    (p13 : ((X.E₂SpectralSequenceNat.page 2).X (2, 1)) →+ ((X.E₂SpectralSequenceNat.page 2).X (0, 3)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 4)))
    (p22 : ((X.E₂SpectralSequenceNat.page 2).X (0, 2)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 2)) →+ ((X.E₂SpectralSequenceNat.page 2).X (2, 4)))
    (R S T : ℤ) (hRS : R + S ≠ 0) (hT : T ≠ 0)
    (h12 : p12 (e01.symm 1) (e02.symm 1) = R • e03.symm 1)
    (h23 : p23 (e02.symm 1) (e03.symm 1) = 0)
    (h02 : p02 (e20.symm 1) (e02.symm 1) = (R + S) • e22.symm 1)
    (h11 : p11 (e01.symm 1) (e21.symm 1) = S • e22.symm 1)
    (h13 : p13 (e21.symm 1) (e03.symm 1) = (-T) • t4)
    (h22 : p22 (e02.symm 1) (e22.symm 1) = T • t4)
    (hleib12 : ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) (p12 (e01.symm 1) (e02.symm 1)) =
      p02 (((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) (e01.symm 1)) (e02.symm 1) -
      p11 (e01.symm 1) (((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) (e02.symm 1)))
    (hleib23 : ((X.E₂SpectralSequenceNat.page 2).d (0, 5) (2, 4))
      (p23 (e02.symm 1) (e03.symm 1)) =
      p13 (((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) (e02.symm 1)) (e03.symm 1) +
      p22 (e02.symm 1) (((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) (e03.symm 1)))
    (h1 : Subsingleton ((X.H 1).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) (h2 : Module.IsTorsionFree ℤ ((X.H 2).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) :
    ∃ m : ℤ, (m = -1 ∨ m = 1) ∧
      ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) (e01.symm 1) = m • e20.symm 1 ∧
      ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) (e02.symm 1) = m • e21.symm 1 ∧
      ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) (e03.symm 1) = m • e22.symm 1 ∧
      Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) ∧ Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) ∧ Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) ∧
      Subsingleton ((X.H 2).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) ∧ Subsingleton ((X.H 3).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) := by
  -- the integers `m, n, r` of the three edge differentials
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ,
      m = e20 (((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) (e01.symm 1)) := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℤ,
      n = e21 (((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) (e02.symm 1)) := ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℤ,
      r = e22 (((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) (e03.symm 1)) := ⟨_, rfl⟩
  have hd₁ : ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) (e01.symm 1) = m • e20.symm 1 :=
    hm_def ▸ eq_smul_generator e20 _
  have hd₂ : ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) (e02.symm 1) = n • e21.symm 1 :=
    hn_def ▸ eq_smul_generator e21 _
  have hd₃ : ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) (e03.symm 1) = r • e22.symm 1 :=
    hr_def ▸ eq_smul_generator e22 _
  -- `m = ±1` from the unit first differential
  have hbij₁ := firstDifferential_bijective_of_lowTotal X e01 e20 h1 h2
  have hm : m = -1 ∨ m = 1 := by
    obtain ⟨y, hy⟩ := hbij₁.2 (e20.symm 1)
    rw [eq_smul_generator e01 y, map_zsmul, hd₁, smul_smul] at hy
    have h := congrArg e20 hy
    rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with h' | h'
    · exact Or.inr h'.2
    · exact Or.inl h'.2
  -- the generator `t₂` has infinite order
  have ht₂ : Function.Injective (fun z : ℤ => z • e22.symm 1) := fun a b hab => by
    have h := congrArg e22 hab
    simpa only [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one] using h
  -- the first derivation equation: `R r = (R + S) m - S n`
  have hfirst : R * r = (R + S) * m - S * n := by
    apply ht₂
    have h := hleib12
    rw [h12, map_zsmul, hd₃, hd₁, hd₂, map_zsmul, AddMonoidHom.zsmul_apply, h02, map_zsmul,
      h11, smul_smul, smul_smul, smul_smul, ← sub_smul] at h
    simp only
    rw [mul_comm (R + S) m, mul_comm S n]
    exact h
  -- the second derivation equation: `T (r - n) = 0`, so `r = n`
  have hsecond : r = n := by
    have h := hleib23
    rw [h23, map_zero, hd₂, hd₃, map_zsmul, AddMonoidHom.zsmul_apply, h13, map_zsmul, h22,
      smul_smul, smul_smul, ← add_smul] at h
    have h' : (n * -T + r * T) • t4 = (0 : ℤ) • t4 := by rw [← h, zero_smul]
    have h'' := ht4 h'
    have hT' : T * (r - n) = 0 := by linarith
    rcases mul_eq_zero.mp hT' with h0 | h0
    · exact absurd h0 hT
    · linarith
  have hrm : r = m := by
    have h0 : (R + S) * (r - m) = 0 := by
      rw [hsecond] at hfirst ⊢
      linarith
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 hRS
    · linarith
  have hnm : n = m := hsecond ▸ hrm
  have hd₂' := hd₂
  rw [hnm] at hd₂'
  have hd₃' := hd₃
  rw [hrm] at hd₃'
  have hbij₂ : Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 2) (2, 1)) :=
    bijective_of_generator_unit _ e02 e21 m hm hd₂'
  have hbij₃ : Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 3) (2, 2)) :=
    bijective_of_generator_unit _ e03 e22 m hm hd₃'
  refine ⟨m, hm, hd₁, hd₂', hd₃', hbij₁, hbij₂, hbij₃, ?_, ?_⟩
  -- total degree two: `E∞^{2,0} = coker d₂`, `E∞^{1,1} = E₂^{1,1}`, `E∞^{0,2} = ker d₂`
  · have z20 := SpectralSequence.NatLowerEdge.isZero_pageFour_twoZero_of_epi _
      ((AddCommGrpCat.epi_iff_surjective _).mpr hbij₁.2)
    have z11 := SpectralSequence.NatLowerEdge.isZero_pageFour_oneOne_of_isZero_pageTwo _ hm11
    have z02 := SpectralSequence.NatLowerEdge.isZero_pageFour_zeroTwo_of_mono _
      ((AddCommGrpCat.mono_iff_injective _).mpr hbij₂.1)
    refine X.subsingleton_total_of_isZero_stableE 2 (fun q hq => ?_)
    interval_cases q
    · exact IsZero.of_iso z20 (X.firstQuadrantPageIsoStableE 4 2 0 (by omega)).symm
    · exact IsZero.of_iso z11 (X.firstQuadrantPageIsoStableE 4 1 1 (by omega)).symm
    · exact IsZero.of_iso z02 (X.firstQuadrantPageIsoStableE 4 0 2 (by omega)).symm
  -- total degree three: the zero column, `E₂^{1,2} = 0`, `coker d₂` and `ker d₂`
  · have z30 : IsZero ((X.E₂SpectralSequenceNat.page 5).X (3, 0)) :=
      SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero _ 4 (by omega) (3, 0)
        (SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero _ 3 (by omega) (3, 0)
          (SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero _ 2 le_rfl (3, 0)
            (hcolumns 3 0 le_rfl)))
    have z12 : IsZero ((X.E₂SpectralSequenceNat.page 4).X (1, 2)) :=
      SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero _ 3 (by omega) (1, 2)
        (SpectralSequence.NatLowerEdge.isZero_page_succ_of_isZero _ 2 le_rfl (1, 2) hm12)
    have z21 := isZero_pageFour_twoOne_of_epi _
      ((AddCommGrpCat.epi_iff_surjective _).mpr hbij₂.2) (hcolumns 4 0 (by omega))
    have z03 := isZero_pageFive_zeroThree_of_mono _
      ((AddCommGrpCat.mono_iff_injective _).mpr hbij₃.1)
    refine X.subsingleton_total_of_isZero_stableE 3 (fun q hq => ?_)
    interval_cases q
    · exact IsZero.of_iso z30 (X.firstQuadrantPageIsoStableE 5 3 0 (by omega)).symm
    · exact IsZero.of_iso z21 (X.firstQuadrantPageIsoStableE 4 2 1 (by omega)).symm
    · exact IsZero.of_iso z12 (X.firstQuadrantPageIsoStableE 4 1 2 (by omega)).symm
    · exact IsZero.of_iso z03 (X.firstQuadrantPageIsoStableE 5 0 3 (by omega)).symm

end CategoryTheory.Abelian.SpectralObject
