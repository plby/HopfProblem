/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricClosed

/-!
# The projection `X_ℓ → ℍ/Γ ∪ {cusp}`: topology, pieces and the degree-zero direct image

The forward Leray page of the projection `f = toricProjection ℓ : X_ℓ → B` rests on a list of
topological properties of `f` (textbook P004, input C1): `f` is continuous, proper and surjective
with connected fibres, and `X_ℓ` is locally contractible and Hausdorff with every open subspace
paracompact.  This list is recorded as the proposition `ProjectionTopology ℓ`; the statements
below that need it take it as an explicit argument.

* `directImage ℓ b` is the higher direct image `Rᵇ f_* ℤ` on the compactified base.
* `piece ℓ U` is the inverse image `f⁻¹ U` of an open set of the base, with its inclusions
  `pieceInclusion` and its projection `pieceProjection` to `U` (textbook P007: the open center
  `O = f⁻¹ A`, the cusp neighbourhood `N = f⁻¹ D` and the collar `M = f⁻¹ (A ∩ D)`).
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Center.Native
open scoped ContinuousMap

universe u v w

namespace Center.Native.ForwardPage

/-- The topological input C1 for the projection `f : X_ℓ → B`: `f` is continuous, proper and
surjective with connected fibres, and `X_ℓ` is locally contractible, hereditarily paracompact and
Hausdorff. -/
def ProjectionTopology (ℓ : ℤ) : Prop :=
  Continuous (toricProjection ℓ) ∧ IsProperMap (toricProjection ℓ) ∧
    Function.Surjective (toricProjection ℓ) ∧
    (∀ y : CompactBase, IsConnected ((toricProjection ℓ) ⁻¹' {y})) ∧
    LocallyContractibleSpace (ToricClosed ℓ) ∧
    (∀ U : Opens (ToricClosed ℓ), ParacompactSpace U) ∧ T2Space (ToricClosed ℓ)

/-- The topological input C1, read off at the framing `ℓ` from its statement for every framing. -/
theorem projection_topology (C1 : ∀ ℓ : ℤ, ProjectionTopology ℓ) (ℓ : ℤ) :
    ProjectionTopology ℓ :=
  C1 ℓ

/-- The higher direct image `Rᵇ f_* ℤ` of the integral sheaf along `f : X_ℓ → B`. -/
abbrev directImage (ℓ : ℤ) (b : ℕ) : TopCat.Sheaf AddCommGrpCat.{0} CompactBaseCat :=
  CategoryTheory.Sheaf.Leray.higherDirectImageSheaf (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Coefficients ℓ) b

/-! ## Pieces over open sets of the base -/

/-- The inverse image `f⁻¹ U ⊆ X_ℓ` of an open set `U` of the base. -/
abbrev piece (ℓ : ℤ) (U : Opens CompactBase) : Type :=
  {x : ToricClosed ℓ // toricProjection ℓ x ∈ U}

/-- The inclusion `f⁻¹ U ⊆ f⁻¹ V` for `U ≤ V`. -/
def pieceInclusion (ℓ : ℤ) {U V : Opens CompactBase} (h : U ≤ V) :
    C(piece ℓ U, piece ℓ V) :=
  { toFun := fun x => ⟨x.val, h x.property⟩
    continuous_toFun := continuous_subtype_val.subtype_mk _ }

/-- The inclusion squares of the pieces `O = f⁻¹ A`, `N = f⁻¹ D` and `M = f⁻¹ (A ∩ D)`: spaces
identified with the pieces, whose maps agree with the piece inclusions and with the projection
under these identifications, satisfy the three square equations. -/
theorem literalInclusionSquares (ℓ : ℤ) (A D : Opens CompactBase)
    (O N M : Type) [TopologicalSpace O] [TopologicalSpace N] [TopologicalSpace M]
    (hO : O ≃ₜ piece ℓ A) (hN : N ≃ₜ piece ℓ D) (hM : M ≃ₜ piece ℓ (A ⊓ D))
    (a : C(M, O)) (b : C(M, N)) (pr : C(M, (A ⊓ D : Opens CompactBase)))
    (RB_left : ∀ x, hO (a x) = pieceInclusion ℓ inf_le_left (hM x))
    (RB_right : ∀ x, hN (b x) = pieceInclusion ℓ inf_le_right (hM x))
    (RB_projection : ∀ x, toricProjection ℓ (hM x).val = (pr x).val) :
    (∀ x, hO (a x) = pieceInclusion ℓ inf_le_left (hM x)) ∧
    (∀ x, hN (b x) = pieceInclusion ℓ inf_le_right (hM x)) ∧
    (∀ x, toricProjection ℓ (hM x).val = (pr x).val) :=
  ⟨RB_left, RB_right, RB_projection⟩

/-- The projection `f⁻¹ U → U`. -/
def pieceProjection (ℓ : ℤ) (U : Opens CompactBase) : C(piece ℓ U, U) :=
  { toFun := fun x => ⟨toricProjection ℓ x.val, x.property⟩
    continuous_toFun := ((continuous_toricProjection ℓ).comp continuous_subtype_val).subtype_mk _ }

end Center.Native.ForwardPage
