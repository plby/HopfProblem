/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Lib.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-!
# Transport of fundamental groups along maps with a base-point equation

Bookkeeping for Mathlib's `FundamentalGroup.mapOfEq f h : π₁(X, x) →* π₁(Y, y)` (`f x = y`):
functoriality (`mapOfEq_comp`), congruence in the map (`mapOfEq_congr`), the identity
(`mapOfEq_id`, `Path.Homotopic.Quotient.map_id'`), the comparison with `FundamentalGroup.map`
(`map_eq_mapOfEq`), commuting squares (`mapOfEq_mapOfEq_eq`), and the isomorphism induced by a
homeomorphism at corresponding base points (`mulEquivOfHomeomorph`, `mapOfEq_symm_mapOfEq`,
`mapOfEq_homeomorph_surjective`).

(Promoted verbatim from `Center/Native/CuspEndFundamentalGroup.lean` and
`Center/Native/ClosedCenterFundamentalGroup.lean`, 2026-10-14; the declarations were already
`_root_`-named, so the names are unchanged.)
-/

open Topology

noncomputable section

/-- A homeomorphism induces an isomorphism of fundamental groups at corresponding base points. -/
def FundamentalGroup.mulEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y := by
  subst hxy
  exact FundamentalGroup.mulEquivOfHomotopyEquiv h.toHomotopyEquiv x

theorem FundamentalGroup.mulEquivOfHomeomorph_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) (γ : FundamentalGroup X x) :
    FundamentalGroup.mulEquivOfHomeomorph h hxy γ =
      FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy γ := by
  subst hxy
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- Functoriality of `mapOfEq`. -/
theorem FundamentalGroup.mapOfEq_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf γ) =
      FundamentalGroup.mapOfEq (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) γ := by
  subst hf; subst hg
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

theorem FundamentalGroup.mapOfEq_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (hff' : f = f') {x : X} {y : Y} (hf : f x = y) (hf' : f' x = y)
    (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf γ = FundamentalGroup.mapOfEq f' hf' γ := by
  subst hff'; rfl

/-- A square of continuous maps commuting on the nose gives equal fundamental-group maps. -/
theorem FundamentalGroup.mapOfEq_mapOfEq_eq {A B B' C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace C] {f : C(A, B)} {g : C(B, C)}
    {f' : C(A, B')} {g' : C(B', C)} (h : g.comp f = g'.comp f') {a : A} {b : B} {b' : B'} {c : C}
    (hf : f a = b) (hg : g b = c) (hf' : f' a = b') (hg' : g' b' = c) (γ : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf γ) =
      FundamentalGroup.mapOfEq g' hg' (FundamentalGroup.mapOfEq f' hf' γ) := by
  rw [FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  exact FundamentalGroup.mapOfEq_congr h _ _ γ

theorem FundamentalGroup.map_eq_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (γ : FundamentalGroup X x) :
    FundamentalGroup.map f x γ = FundamentalGroup.mapOfEq f rfl γ := by
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]; rfl

theorem Path.Homotopic.Quotient.map_id' {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path.Homotopic.Quotient x y) : γ.map (ContinuousMap.id X) = γ := by
  induction γ using Quotient.inductionOn with
  | _ p => exact congrArg Path.Homotopic.Quotient.mk (Path.map_id p)

theorem FundamentalGroup.mapOfEq_id {X : Type*} [TopologicalSpace X] (x : X)
    (h : ContinuousMap.id X x = x) (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) h γ = γ := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).trans (Path.Homotopic.Quotient.map_id' _)

/-- Transport along a homeomorphism and back. -/
theorem FundamentalGroup.mapOfEq_symm_mapOfEq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) (hyx : h.symm y = x)
    (γ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (⟨h.symm, h.symm.continuous⟩ : C(Y, X)) hyx
      (FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy γ) = γ := by
  rw [FundamentalGroup.mapOfEq_comp]
  have hid : (⟨h.symm, h.symm.continuous⟩ : C(Y, X)).comp ⟨h, h.continuous⟩ = ContinuousMap.id X := by
    ext z; exact h.symm_apply_apply z
  exact (FundamentalGroup.mapOfEq_congr hid (x := x) (y := x) _ rfl γ).trans
    (FundamentalGroup.mapOfEq_id x rfl γ)

/-- `mapOfEq` of a homeomorphism is surjective. -/
theorem FundamentalGroup.mapOfEq_homeomorph_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) {x : X} {y : Y} (hxy : h x = y) :
    Function.Surjective (FundamentalGroup.mapOfEq (⟨h, h.continuous⟩ : C(X, Y)) hxy) := by
  intro γ
  obtain ⟨γ', hγ'⟩ := (FundamentalGroup.mulEquivOfHomeomorph h hxy).surjective γ
  exact ⟨γ', by rw [← FundamentalGroup.mulEquivOfHomeomorph_apply]; exact hγ'⟩

end
