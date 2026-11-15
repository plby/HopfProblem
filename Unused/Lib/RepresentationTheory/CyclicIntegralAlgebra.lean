/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.RepresentationTheory.CyclicIntegralAlgebra

/-!
# Unused statements of the integral linear algebra of a cyclic action

For an automorphism `C` of an abelian group `A` with `C^m = 1`, `m` times an invariant vector lies
in the image of the norm on coinvariants (`norm_multiple_in_range`); the two components of the
splitting `H ≅ Q × K` of a short exact sequence `0 → Q → H → K → 0` with `K` free
(`freeExtensionEquiv_left`, `freeExtensionEquiv_right`); and the isomorphism
`(U × V)/I ≅ V/(I ∩ V)` for a subgroup `I` projecting onto `U` (`imageIndexEquiv`), with its value
on vertical classes (`imageIndexEquiv_vertical`).  Moved verbatim from
`Lib.RepresentationTheory.CyclicIntegralAlgebra`.
-/

@[expose] public section

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix

namespace CyclicIntegralAlgebra

/-! ## Norm on coinvariants -/

section Norm

variable {A : Type u} [AddCommGroup A]

theorem norm_multiple_in_range {A : Type u} [AddCommGroup A] (C : A ≃ₗ[ℤ] A)
    (m : ℕ) (hm : 0 < m) (hC : C^m=1) (x : LinearMap.ker (C.toLinearMap - LinearMap.id)) :
    m • x ∈ LinearMap.range (normOnCoinvariants C m hm hC) := by
  refine ⟨Submodule.Quotient.mk x.1, Subtype.ext ?_⟩
  rw [normOnCoinvariants_mk, powerNorm, LinearMap.sum_apply]
  have hx : C x.1 = x.1 := by
    have := x.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have hpow : ∀ j : ℕ, (C.toLinearMap ^ j) x.1 = x.1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hx
  simp_rw [hpow]
  rw [Finset.sum_const, Finset.card_range]
  rfl

end Norm

/-! ## Extensions by a free group -/

section Extension

theorem freeExtensionEquiv_left {Q H K : Type u} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup K]
    [Module.Free ℤ K] (j : Q →ₗ[ℤ] H) (r : H →ₗ[ℤ] K)
    (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker r) (hr : Function.Surjective r) (q : Q) :
    freeExtensionEquiv j r hj he hr (j q) = (q,0) := by
  apply (freeExtensionEquiv j r hj he hr).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change j q = j q + _
  simp

theorem freeExtensionEquiv_right {Q H K : Type u} [AddCommGroup Q] [AddCommGroup H] [AddCommGroup K]
    [Module.Free ℤ K] (j : Q →ₗ[ℤ] H) (r : H →ₗ[ℤ] K)
    (hj : Function.Injective j) (he : LinearMap.range j = LinearMap.ker r) (hr : Function.Surjective r) (x : H) :
    (freeExtensionEquiv j r hj he hr x).2 = r x :=
  rfl

end Extension

/-! ## The image quotient -/

section ImageQuotient

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V]

/-- `(U × V)/I ≅ V/(I ∩ V)` when `I` projects onto `U`. -/
def imageIndexEquiv {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    (I : Submodule ℤ (U × V)) (hs : I.map (LinearMap.fst ℤ U V) = ⊤) :
    ((U × V) ⧸ I) ≃ₗ[ℤ] (V ⧸ I.comap (LinearMap.inr ℤ U V)) :=
  (LinearEquiv.ofBijective _ (inr_quotient_bijective I hs)).symm

theorem imageIndexEquiv_vertical {U V : Type u} [AddCommGroup U] [AddCommGroup V]
    (I : Submodule ℤ (U × V)) (hs : I.map (LinearMap.fst ℤ U V) = ⊤) (v : V) :
    imageIndexEquiv I hs (Submodule.Quotient.mk (0,v)) = Submodule.Quotient.mk v := by
  rw [imageIndexEquiv, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, Submodule.mapQ_apply]
  rfl

end ImageQuotient

end CyclicIntegralAlgebra

end

end

#print axioms CyclicIntegralAlgebra.norm_multiple_in_range
#print axioms CyclicIntegralAlgebra.freeExtensionEquiv_left
#print axioms CyclicIntegralAlgebra.freeExtensionEquiv_right
#print axioms CyclicIntegralAlgebra.imageIndexEquiv
#print axioms CyclicIntegralAlgebra.imageIndexEquiv_vertical
