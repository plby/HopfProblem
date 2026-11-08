/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.SpectralObject.FinitePageStabilization
public import Lib.Algebra.Homology.SpectralSequence.NatLowerEdgeConverse
public import Lib.Algebra.Homology.SpectralObject.FirstQuadrantTotal

/-!
# A unit first differential

Let `X` be a first-quadrant spectral object of abelian groups with spectral sequence
`E₂^{p,q} ⇒ Aᵖ⁺ᑫ`. Suppose `E₂^{0,1} ≅ ℤ`, `E₂^{2,0} ≅ ℤ`, `A¹ = 0` and `A²` is torsion-free.
Then `d₂ : E₂^{0,1} → E₂^{2,0}` is an isomorphism.

Proof. The groups `E₂^{0,1}` and `E₂^{2,0}` receive and emit no differential other than `d₂`,
so `E∞^{0,1} = ker d₂` and `E∞^{2,0} = coker d₂`. The first is a graded piece of `A¹ = 0`, so
`d₂` is injective. The second is the bottom filtration piece `F²A² ⊆ A²` (since `F³A² = 0`),
a subgroup of a torsion-free group. If `d₂(a₀) = m b₀` for generators `a₀, b₀`, then `m ≠ 0` and
`m [b₀] = 0` in `coker d₂`, so `[b₀] = 0` and `d₂` is surjective. No quotient of a torsion-free
group is asserted to be torsion-free: torsion-freeness is used only for the subgroup `F²A²`.

## References

* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §5.2
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u v w uF uG
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Abelian.SpectralObject

/-- On page three, the bidegree `(2,0)` is already page four: no differential of page three
starts or ends there. -/
private def pageThreeTwoZeroIsoPageFour
    (P : CategoryTheory.E₂CohomologicalSpectralSequenceNat AddCommGrpCat.{u}) :
    (P.page 3).X (2, 0) ≅ (P.page 4).X (2, 0) := by
  have hTo : (P.page 3).dTo (2, 0) = 0 := by
    apply (P.page 3).dTo_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  have hFrom : (P.page 3).dFrom (2, 0) = 0 := by
    apply (P.page 3).dFrom_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  exact
    ((ShortComplex.HomologyData.ofZeros ((P.page 3).sc (2, 0)) hTo hFrom).left.homologyIso).symm ≪≫
      P.iso 3 4 (2, 0) (by omega)

/-- In a first-quadrant spectral object with `E₂^{0,1} ≅ ℤ`, `E₂^{2,0} ≅ ℤ`, `A¹ = 0` and
torsion-free `A²`, the differential `d₂ : E₂^{0,1} → E₂^{2,0}` is bijective. -/
theorem firstDifferential_bijective_of_lowTotal
    (X : Abelian.SpectralObject AddCommGrpCat EInt) [X.IsFirstQuadrant]
    (e01 : ((X.E₂SpectralSequenceNat.page 2).X (0, 1)) ≃+ ℤ) (e20 : ((X.E₂SpectralSequenceNat.page 2).X (2, 0)) ≃+ ℤ)
    (h1 : Subsingleton ((X.H 1).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) (h2 : Module.IsTorsionFree ℤ ((X.H 2).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))))) :
    Function.Bijective ((X.E₂SpectralSequenceNat.page 2).d (0, 1) (2, 0)) := by
  set P := X.E₂SpectralSequenceNat
  set d := (P.page 2).d (0, 1) (2, 0)
  have hrel : (ComplexShape.spectralSequenceNat ⟨2, 1 - 2⟩).Rel (0, 1) (2, 0) := by
    rw [ComplexShape.spectralSequenceNat_rel_iff]
    omega
  -- injectivity: `E∞^{0,1}` is a graded piece of `A¹ = 0`
  have hE11 : Subsingleton (X.stableE ((0 : ℕ) + (1 : ℕ) : ℤ) (1 : ℕ)) := by
    have : Subsingleton (X.totalFiltration ((0 : ℕ) + (1 : ℕ) : ℤ)
        ((((1 : ℕ) : ℤ) + 1 : ℤ) : EInt)) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      exact h1.elim _ _
    exact (X.totalFiltrationToStableE_surjective _ _).subsingleton
  have hmono : Mono d := SpectralSequence.NatLowerEdge.mono_d₂_zeroOne_twoZero_of_isZero_pageFour P
    (IsZero.of_iso (AddCommGrpCat.isZero_of_subsingleton _)
      (X.firstQuadrantPageIsoStableE 4 0 1 (by omega)))
  have hinj : Function.Injective d := (AddCommGrpCat.mono_iff_injective d).mp hmono
  refine ⟨hinj, ?_⟩
  -- surjectivity: `coker d₂ = E∞^{2,0}` embeds in the torsion-free group `A²`
  let S := (P.page 2).sc (2, 0)
  have hg : S.g = 0 := by
    apply (P.page 2).dFrom_eq_zero
    intro h
    rw [ComplexShape.spectralSequenceNat_rel_iff] at h
    omega
  -- the class map `E₂^{2,0} → coker d₂`
  have hgx : ∀ x : S.X₂, x ∈ AddMonoidHom.ker S.g.hom := fun x => by
    show S.g x = 0
    rw [hg]; rfl
  let φ₀ : (P.page 2).X (2, 0) →+
      (AddMonoidHom.ker S.g.hom ⧸ AddMonoidHom.range S.abToCycles) :=
    (QuotientAddGroup.mk' _).comp (AddMonoidHom.codRestrict (AddMonoidHom.id _) _ hgx)
  have hφ : ∀ x, φ₀ x = (QuotientAddGroup.mk (⟨x, hgx x⟩ : AddMonoidHom.ker S.g.hom) :
      AddMonoidHom.ker S.g.hom ⧸ AddMonoidHom.range S.abToCycles) := fun _ => rfl
  -- the embedding of `coker d₂ = E∞^{2,0} = F²A²` in `A²`
  let ι : (AddMonoidHom.ker S.g.hom ⧸ AddMonoidHom.range S.abToCycles) →+
      ((X.H 2).obj (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) :=
    (X.totalFiltration 2 (1 : EInt)).subtype.comp
      ((finalGradedPieceAddEquivSubgroup X 2).toAddMonoidHom.comp
        (S.abHomologyIso.symm ≪≫ P.iso 2 3 (2, 0) (by omega) ≪≫
          pageThreeTwoZeroIsoPageFour P ≪≫
            X.firstQuadrantPageIsoStableE 4 2 0 (by omega)).hom.hom)
  have hι : Function.Injective ι := by
    refine Subtype.val_injective.comp ((finalGradedPieceAddEquivSubgroup X 2).injective.comp ?_)
    exact (ConcreteCategory.bijective_of_isIso
      (S.abHomologyIso.symm ≪≫ P.iso 2 3 (2, 0) (by omega) ≪≫
        pageThreeTwoZeroIsoPageFour P ≪≫ X.firstQuadrantPageIsoStableE 4 2 0 (by omega)).hom).1
  -- an element in the kernel of the class map is in the image of `d₂`
  have hker : ∀ x, φ₀ x = 0 → ∃ y, d y = x := by
    intro x hx
    rw [hφ, QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨z, hz⟩ := hx
    refine ⟨((P.page 2).xPrevIso hrel).hom z, ?_⟩
    have h := congrArg Subtype.val hz
    change S.f z = x at h
    rw [← h]
    show ((P.page 2).d (0, 1) (2, 0)) _ = _
    rw [← (P.page 2).xPrevIso_comp_dTo hrel, ConcreteCategory.comp_apply]
    erw [Iso.hom_inv_id_apply]
    rfl
  -- the class of an image vanishes
  have himg : ∀ y, φ₀ (d y) = 0 := by
    intro y
    rw [hφ, QuotientAddGroup.eq_zero_iff]
    refine ⟨((P.page 2).xPrevIso hrel).inv y, Subtype.ext ?_⟩
    change ((P.page 2).dTo (2, 0)) (((P.page 2).xPrevIso hrel).inv y) = d y
    rw [← ConcreteCategory.comp_apply, (P.page 2).xPrevIso_comp_dTo hrel]
  -- the generator of `E₂^{2,0}` is a multiple-free class
  set a₀ := e01.symm 1
  set b₀ := e20.symm 1
  set m : ℤ := e20 (d a₀)
  have hda : d a₀ = m • b₀ := by
    apply e20.injective
    rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hm : m ≠ 0 := by
    intro h0
    have : d a₀ = d 0 := by rw [hda, h0, zero_smul, map_zero]
    have := congrArg e01 (hinj this)
    simp [a₀] at this
  have hb : φ₀ b₀ = 0 := by
    apply hι
    rw [map_zero]
    have hreg : IsSMulRegular ((X.H 2).obj
        (CategoryTheory.ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)))) m :=
      h2.isSMulRegular (isRegular_iff_ne_zero.mpr hm)
    apply hreg
    show m • _ = m • 0
    rw [smul_zero, ← map_zsmul, ← map_zsmul, ← hda, himg, map_zero]
  obtain ⟨y₀, hy₀⟩ := hker b₀ hb
  intro z
  refine ⟨e20 z • y₀, ?_⟩
  rw [map_zsmul, hy₀]
  apply e20.injective
  rw [map_zsmul, AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]

end CategoryTheory.Abelian.SpectralObject
