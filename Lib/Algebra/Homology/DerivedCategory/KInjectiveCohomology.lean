/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Cohomology computed by a K-injective complex

For a K-injective integer-graded cochain complex `K`, this file identifies morphisms in the
derived category from a single object `X[0]` to a shift of `Q(K)` with the homology of the
explicit representable complex `Hom(X, K•)`.

The equivalence is assembled from Mathlib's plain equivalences `CohomologyClass.equivOfIsKInjective`
and `SmallShiftedHom.equiv`; it is additive (`homEquivCoyonedaHomologyOfIsKInjective_add`), because
its inverse sends the class of a cocycle to the image under `Q` of the morphism it represents, and
it is promoted to an additive equivalence `homAddEquivCoyonedaHomologyOfIsKInjective`.

## References

* [N. Spaltenstein, *Resolutions of unbounded complexes*][spaltenstein88].
* [C. A. Weibel, *An introduction to homological algebra*][weibel94], §§10.4–10.7 (K-injective
  complexes compute derived Hom).

-/

@[expose] public section

set_option warningAsError true
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Morphisms from `X[0]` to the shift `Q(K)[n]` are computed by degree-`n` cohomology of the
explicit complex `Hom(X, K•)` whenever `K` is K-injective. -/
def homEquivCoyonedaHomologyOfIsKInjective (X : C) (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsKInjective]
    [HasSmallLocalizedShiftedHom.{w} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj X) K] :
    ((singleFunctor C 0).obj X ⟶ (Q.obj K)⟦n⟧) ≃
      (CochainComplex.HomComplex.coyonedaComplex X K).homology n := by
  let e₁ := (SmallShiftedHom.equiv
    (HomologicalComplex.quasiIso C (.up ℤ)) Q
      (X := (CochainComplex.singleFunctor C 0).obj X) (Y := K) (m := n)).symm
  let e₂ :=
    CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective
      (K := (CochainComplex.singleFunctor C 0).obj X) (L := K) (n := n) |>.symm
  let e₃ := (CochainComplex.HomComplex.homologyAddEquiv
    ((CochainComplex.singleFunctor C 0).obj X) K n).symm.toEquiv
  let e₄ := (CochainComplex.HomComplex.fromSingleHomologyIso X K n)
    |>.addCommGroupIsoToAddEquiv.toEquiv
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end DerivedCategory

namespace DerivedCategory

universe u v w

open CategoryTheory.Localization

/-- The comparison `homEquivCoyonedaHomologyOfIsKInjective` is additive: its inverse sends the
class of a cocycle `x` to the image under `Q` of the morphism `X[0] ⟶ K[n]` that `x`
represents, and both `Q` and the cocycle–morphism correspondence are additive. -/
theorem homEquivCoyonedaHomologyOfIsKInjective_add {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ) [K.IsKInjective]
    [CategoryTheory.Localization.HasSmallLocalizedShiftedHom.{w}
      (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj Z) K]
    (x y : ((DerivedCategory.singleFunctor C 0).obj Z ⟶ (DerivedCategory.Q.obj K)⟦n⟧)) :
    DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective Z K n (x + y) = DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective Z K n x + DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective Z K n y := by
  let G : CochainComplex.HomComplex.CohomologyClass
      ((CochainComplex.singleFunctor C 0).obj Z) K n →
      ShiftedHom (Q.obj ((CochainComplex.singleFunctor C 0).obj Z)) (Q.obj K) n :=
    fun c => SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ)) Q
      (X := (CochainComplex.singleFunctor C 0).obj Z) (Y := K) (m := n) c.toSmallShiftedHom
  have hG : ∀ c d, G (c + d) = G c + G d := by
    intro c d
    obtain ⟨a, rfl⟩ := c.mk_surjective
    obtain ⟨b, rfl⟩ := d.mk_surjective
    rw [← CochainComplex.HomComplex.CohomologyClass.mk_add]
    simp only [G, CochainComplex.HomComplex.CohomologyClass.equiv_toSmallShiftedHom_mk, map_add]
    exact ShiftedHom.map_add _ _ _
  have hE : ∀ c, homEquivCoyonedaHomologyOfIsKInjective Z K n (G c) =
      (CochainComplex.HomComplex.fromSingleHomologyIso Z K n).addCommGroupIsoToAddEquiv
        ((CochainComplex.HomComplex.homologyAddEquiv
          ((CochainComplex.singleFunctor C 0).obj Z) K n).symm c) := by
    intro c
    unfold homEquivCoyonedaHomologyOfIsKInjective
    dsimp only [G]
    erw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
    erw [(CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective).symm_apply_apply c]
    rfl
  have hGs : Function.Surjective G := fun z => by
    let E := SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ)) Q
      (X := (CochainComplex.singleFunctor C 0).obj Z) (Y := K) (m := n)
    refine ⟨(CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective).symm (E.symm z), ?_⟩
    show E _ = z
    rw [show ((CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective).symm
      (E.symm z)).toSmallShiftedHom = E.symm z from
      (CochainComplex.HomComplex.CohomologyClass.equivOfIsKInjective).apply_symm_apply _]
    exact E.apply_symm_apply z
  obtain ⟨c, rfl⟩ := hGs x
  obtain ⟨d, rfl⟩ := hGs y
  refine (congrArg (homEquivCoyonedaHomologyOfIsKInjective Z K n) (hG c d).symm).trans ?_
  rw [hE, hE, hE, map_add, map_add]
/-- `homEquivCoyonedaHomologyOfIsKInjective` as an additive equivalence. -/
def homAddEquivCoyonedaHomologyOfIsKInjective {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (Z : C) (K : CochainComplex C ℤ) (n : ℤ) [K.IsKInjective]
    [CategoryTheory.Localization.HasSmallLocalizedShiftedHom.{w}
      (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
      ((CochainComplex.singleFunctor C 0).obj Z) K] :
    ((DerivedCategory.singleFunctor C 0).obj Z ⟶ (DerivedCategory.Q.obj K)⟦n⟧) ≃+ (CochainComplex.HomComplex.coyonedaComplex Z K).homology n :=
  { DerivedCategory.homEquivCoyonedaHomologyOfIsKInjective Z K n with
    map_add' := homEquivCoyonedaHomologyOfIsKInjective_add Z K n }

end DerivedCategory
