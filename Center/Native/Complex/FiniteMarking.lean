/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.FinitePointCharts
import Center.Native.Complex.Geometry

/-!
# The marking of the native finite cone-point neighbourhoods

The deck group `Γ` acts on the torus `T⁴ = ℝ⁴/ℤ⁴` through the native lattice action
(`nativeTorusAction`). At the two finite cone points the stabilizer orders are `3` and `4`, and the
toric projection of a chart point `[z, x]` of the closed neighbourhood is the class of `z` in the
compact base (`marking`). The quotient of `ℝ⁴` by the native full lattice is the torus `T⁴`
through `toTorus` (`nativeTorusHomeomorph`, `nativeTorusHomeomorph_mk`), and the native finite
affine data have the recorded orders, fixed translations, invariant character and signs
(`native_affine_data`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts

/-- The action of the deck group on the torus `T⁴` through the native lattice action. -/
instance nativeTorusAction : MulAction Center.Native.Γ (Center.Native.Torus 4) :=
  MulAction.compHom (Center.Native.Torus 4) Center.Native.paperData.torusAction

/-- The deck-group action on `T⁴` is the native lattice action. -/
theorem nativeTorusAction_formula (g : Center.Native.Γ) (x : Center.Native.Torus 4) :
    g • x=Center.Native.paperData.torusAction g x := rfl

/-- The finite cone points have stabilizer orders `3` and `4`, and the toric projection of the
chart point `[z, x]` is the class of `z` in the compact base. -/
theorem marking (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Center.Native.FinitePoint.order 0 = 3 ∧ Center.Native.FinitePoint.order 1 = 4 ∧
    ∀ z : Center.Native.FinitePoint.Charts.disc i r, ∀ x : Center.Native.Torus 4,
      Center.Native.toricProjection 0 (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r (z,x))).val =
        (Center.Native.baseMk z.val : Center.Native.CompactBase) :=
  ⟨rfl, rfl, fun z x => Center.Native.FinitePoint.Charts.chart_projection 0 i r z x⟩

end Center.Native.Complex.Finite
end

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open Center.Native.FinitePoint
private def nativeTorusMap : (Center.Native.E 4 ⧸ nativeFullLattice) → Center.Native.Torus 4 :=
  Quotient.lift Center.Native.toTorus (by
    intro x y h
    have hm : x-y ∈ nativeFullLattice := (nativeFullLattice.quotientRel_def).mp h
    obtain ⟨v,hv⟩ := (nativeFullLattice_mem _).mp hm
    apply sub_eq_zero.mp
    rw [← Center.Native.toTorus_sub,← hv]
    exact Center.Native.toTorus_intCast v)

/-- The quotient of `ℝ⁴` by the native full lattice is the torus `T⁴`. -/
def nativeTorusHomeomorph : (Center.Native.E 4 ⧸ nativeFullLattice) ≃ₜ Center.Native.Torus 4 :=
  (Equiv.ofBijective nativeTorusMap ⟨by
    intro x y h
    obtain ⟨x,rfl⟩ := nativeFullLattice.mkQ_surjective x
    obtain ⟨y,rfl⟩ := nativeFullLattice.mkQ_surjective y
    obtain ⟨v,hv⟩ := Center.Native.exists_int_of_toTorus_eq h
    apply (Submodule.Quotient.eq nativeFullLattice).mpr
    apply (nativeFullLattice_mem _).mpr
    exact ⟨v,by rw [hv]; exact (add_sub_cancel_left _ _).symm⟩,by
    intro x
    obtain ⟨v,rfl⟩ := Center.Native.toTorus_surjective x
    exact ⟨nativeFullLattice.mkQ v,rfl⟩⟩)
    |>.toHomeomorphOfContinuousOpen
    (Center.Native.continuous_toTorus.quotient_lift _) (by
      intro U hU
      have he : nativeTorusMap '' U=Center.Native.toTorus '' (nativeFullLattice.mkQ ⁻¹' U) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          obtain ⟨x,rfl⟩ := nativeFullLattice.mkQ_surjective x
          exact ⟨x,hx,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨nativeFullLattice.mkQ x,hx,rfl⟩
      change IsOpen (nativeTorusMap '' U)
      rw [he]
      exact Center.Native.isOpenMap_toTorus _ (hU.preimage nativeFullLattice.continuous_mkQ))

/-- The identification sends the class of `x` to `toTorus x`. -/
theorem nativeTorusHomeomorph_mk (x : Center.Native.E 4) :
    nativeTorusHomeomorph (nativeFullLattice.mkQ x)=Center.Native.toTorus x := rfl

/-- The inverse of the identification sends `toTorus x` to the class of `x`. -/
theorem nativeTorusHomeomorph_symm_toTorus (x : Center.Native.E 4) :
    nativeTorusHomeomorph.symm (Center.Native.toTorus x) = nativeFullLattice.mkQ x := by
  rw [Homeomorph.symm_apply_eq, nativeTorusHomeomorph_mk]

/-- The native finite affine data: the matrix `Aᵢ` has order `mᵢ` and fixes the translation `vᵢ`,
the character `γ` is `Aᵢ`-invariant with value the sign `σᵢ = ±1` on `vᵢ`, and `v₂` is the second
translation. -/
theorem native_affine_data (i : Fin 2) :
    Center.Native.FinitePoint.matrix i ^ Center.Native.FinitePoint.order i=1 ∧ (Center.Native.FinitePoint.matrix i).mulVec (Center.Native.FinitePoint.translation i)=Center.Native.FinitePoint.translation i ∧
    (∀ x : Center.Native.Λ, Center.Native.γ ((Center.Native.FinitePoint.matrix i).mulVec x)=Center.Native.γ x) ∧
    Center.Native.γ (Center.Native.FinitePoint.translation i)=Center.Native.FinitePoint.sign i ∧ (Center.Native.FinitePoint.sign i=1 ∨ Center.Native.FinitePoint.sign i = -1) ∧
    Center.Native.FinitePoint.translation 1=Center.Native.v₂ :=
  ⟨matrix_order i, matrix_translation i, invariant_character i, translation_character i, sign_eq i,
    rfl⟩
end Center.Native.Complex.Finite
end
