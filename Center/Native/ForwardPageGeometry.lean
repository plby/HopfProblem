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

end Center.Native.ForwardPage
