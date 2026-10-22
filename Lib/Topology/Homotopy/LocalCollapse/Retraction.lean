/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Homotopy.LocalCollapse

/-!
# Compatible retractions onto a zero set from local collapses

Let `ρ ≥ 0` be continuous with compact sublevel `{ρ ≤ a}`, and suppose every point of the zero
set `Z = ρ⁻¹(0)` lies in the collapsed set of a homotopy fixing `Z`, nonincreasing in `ρ`, which
collapses an open neighbourhood of the point at time one.  Finitely many collapsed sets cover
`Z`; composing their homotopies with a common parameter gives a homotopy that starts at the
identity, fixes `Z`, is nonincreasing in `ρ`, and whose endpoint collapses an open neighbourhood
`O ⊇ Z`; some sublevel `{ρ ≤ η}`, `η < a`, lies in `O` (`compatibleRetraction_of_local`).  Its
restriction to any tube `{ρ < ε}`, `0 < ε ≤ η`, is a strong deformation retraction onto `Z`
(`CompatibleRetraction.homotopyEquiv`), whose homotopy inverse is the literal inclusion
(`CompatibleRetraction.inverse_is_inclusion`); all these restrictions are restrictions of one
homotopy.

## Main definitions

* `Geometry.Toric.A2.CompatibleRetraction`: one homotopy collapsing all small tubes onto the
  zero set, compatibly.
* `Geometry.Toric.A2.CompatibleRetraction.homotopyEquiv`: the induced homotopy equivalence of
  a tube with the zero set.
* `Geometry.Toric.A2.StrongRetraction`: a strong deformation retraction onto a subspace.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- A homotopy starting at the identity, fixing the zero set of `ρ`, nonincreasing in `ρ`, whose
endpoint collapses the tube `{ρ < bound}` onto the zero set. -/
structure CompatibleRetraction {X : Type} [TopologicalSpace X] (ρ : C(X,ℝ)) where
  bound : ℝ
  bound_pos : 0 < bound
  homotopy : C(unitInterval × X,X)
  start : ∀ x, homotopy (0,x)=x
  fixes : ∀ s x, ρ x=0 → homotopy (s,x)=x
  decreases : ∀ s x, ρ (homotopy (s,x)) ≤ ρ x
  endpoint : ∀ x, ρ x < bound → ρ (homotopy (1,x))=0

/-- The retraction of a small tube onto the zero set: the endpoint of the homotopy. -/
def CompatibleRetraction.retraction {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
  (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) : C({x : X // ρ x<ε},{x : X // ρ x=0}) :=
  ⟨fun x => ⟨R.homotopy (1,x.1),R.endpoint x.1 (lt_of_lt_of_le x.2 hε.2)⟩,by fun_prop⟩

/-- The inclusion of the zero set into a tube. -/
def CompatibleRetraction.inclusion {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
    (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) :
    C({x : X // ρ x=0},{x : X // ρ x<ε}) :=
  ⟨fun w => ⟨w.1, by
    have := R.bound_pos
    rw [w.2]
    exact hε.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The retraction fixes the points of the zero set. -/
theorem CompatibleRetraction.retraction_of_zero {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
    (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) (x : {x : X // ρ x<ε})
    (hx : ρ x.1 = 0) : (R.retraction ε hε x).1 = x.1 :=
  R.fixes 1 x.1 hx

/-- The retraction composed with the inclusion of the zero set is the identity. -/
theorem CompatibleRetraction.retraction_comp_inclusion {X : Type} [TopologicalSpace X]
    {ρ : C(X,ℝ)} (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) :
    (R.retraction ε hε).comp (R.inclusion ε hε) = ContinuousMap.id _ :=
  ContinuousMap.ext fun w => Subtype.ext (R.retraction_of_zero ε hε _ w.2)

/-- The homotopy of the tube from the identity to the retraction, through the tube. -/
def CompatibleRetraction.tubeHomotopy {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
    (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) :
    ContinuousMap.Homotopy ((R.inclusion ε hε).comp (R.retraction ε hε))
      (ContinuousMap.id {x : X // ρ x<ε}) where
  toFun p := ⟨R.homotopy (unitInterval.symm p.1, p.2.1), lt_of_le_of_lt (R.decreases _ _) p.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (R.homotopy.continuous.comp ?_) _
    exact (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  map_zero_left x := by
    refine Subtype.ext ?_
    show R.homotopy (unitInterval.symm 0, x.1) = R.homotopy (1, x.1)
    rw [unitInterval.symm_zero]
  map_one_left x := by
    refine Subtype.ext ?_
    show R.homotopy (unitInterval.symm 1, x.1) = x.1
    rw [unitInterval.symm_one]
    exact R.start x.1

/-- A small tube is homotopy equivalent to the zero set, by the retraction and the inclusion. -/
def CompatibleRetraction.homotopyEquiv {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
  (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) :
  {x : X // ρ x<ε} ≃ₕ {x : X // ρ x=0} where
  toFun := R.retraction ε hε
  invFun := R.inclusion ε hε
  left_inv := ⟨R.tubeHomotopy ε hε⟩
  right_inv := by rw [R.retraction_comp_inclusion ε hε]

theorem CompatibleRetraction.inverse_is_inclusion {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
  (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) (w : {x : X // ρ x=0}) :
  ((R.homotopyEquiv ε hε).symm w).1 = w.1 := rfl

theorem compatibleRetraction_of_local {X : Type} [TopologicalSpace X] (ρ : C(X,ℝ))
  (hρ : ∀ x, 0≤ρ x) (a : ℝ) (ha : 0<a) (hK : IsCompact {x | ρ x≤a})
  (hlocal : ∀ x, ρ x=0 → ∃ A : LocalCollapse.Collapse ρ, x∈A.collapseSet) :
  ∃ R : CompatibleRetraction ρ, R.bound<a := by
  obtain ⟨η, hη, hηa, A, hA⟩ :=
    LocalCollapse.exists_small_sublevel_localCollapse ρ hρ ha hK hlocal
  refine ⟨{ bound := η / 2
            bound_pos := half_pos hη
            homotopy := A.homotopy
            start := A.map_zero
            fixes := A.fixes_zero
            decreases := A.nonincreasing
            endpoint := fun x hx => A.map_one_zero x (hA ?_) }, ?_⟩
  · exact (hx.trans (half_lt_self hη)).le
  · exact (half_lt_self hη).trans_le hηa

theorem CompatibleRetraction.homotopyEquiv_map {X : Type} [TopologicalSpace X] {ρ : C(X,ℝ)}
  (R : CompatibleRetraction ρ) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ R.bound) :
  (R.homotopyEquiv ε hε).toFun = R.retraction ε hε := rfl

/-- A compatible retraction transported along a homeomorphism matching the functions. -/
def CompatibleRetraction.transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {ρ : C(X,ℝ)} (R : CompatibleRetraction ρ) (h : X ≃ₜ Y) (ρ' : C(Y,ℝ))
    (hρ : ∀ x, ρ' (h x) = ρ x) : CompatibleRetraction ρ' where
  bound := R.bound
  bound_pos := R.bound_pos
  homotopy := ⟨fun p => h (R.homotopy (p.1, h.symm p.2)),
    h.continuous.comp (R.homotopy.continuous.comp
      (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))⟩
  start y := by
    show h (R.homotopy (0, h.symm y)) = y
    rw [R.start, h.apply_symm_apply]
  fixes s y hy := by
    show h (R.homotopy (s, h.symm y)) = y
    rw [R.fixes s _ (by rw [← hρ, h.apply_symm_apply]; exact hy), h.apply_symm_apply]
  decreases s y := by
    show ρ' (h (R.homotopy (s, h.symm y))) ≤ ρ' y
    rw [hρ]
    conv_rhs => rw [← h.apply_symm_apply y, hρ]
    exact R.decreases s _
  endpoint y hy := by
    show ρ' (h (R.homotopy (1, h.symm y))) = 0
    rw [hρ]
    refine R.endpoint _ ?_
    rw [← hρ, h.apply_symm_apply]
    exact hy

theorem CompatibleRetraction.transport_homotopy {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {ρ : C(X,ℝ)} (R : CompatibleRetraction ρ) (h : X ≃ₜ Y) (ρ' : C(Y,ℝ))
    (hρ : ∀ x, ρ' (h x) = ρ x) (s : unitInterval) (x : X) :
    (R.transport h ρ' hρ).homotopy (s, h x) = h (R.homotopy (s, x)) := by
  show h (R.homotopy (s, h.symm (h x))) = h (R.homotopy (s, x))
  rw [h.symm_apply_apply]

/-- A strong deformation retraction of `X` onto the subspace `i : A → X`: a retraction `map` and
a homotopy from `i ∘ map` to the identity fixing `A` pointwise. -/
structure StrongRetraction {A X : Type} [TopologicalSpace A] [TopologicalSpace X] (i : C(A,X)) where
  map : C(X,A)
  retract : map.comp i = ContinuousMap.id A
  homotopy : ContinuousMap.Homotopy (i.comp map) (ContinuousMap.id X)
  fixed : ∀ t a, homotopy (t,i a)=i a

end Geometry.Toric.A2
