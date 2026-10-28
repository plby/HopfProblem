/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MappingTorusTranslations
import Lib.Topology.Equivariant.AffineSections

/-!
# The base data of the Noether complement

The action of `Γ = ℤ/3 * ℤ/4` on the upper half-plane is faithful and properly discontinuous.
Hence every point has a finite stabilizer and an open slice: a stabilizer-invariant neighbourhood
disjoint from its translates by the other elements, and the orbit space is Hausdorff and
paracompact (`base_geometry`). The finite cap data are `A₁³ = 1`, `A₂⁴ = 1`, `A₁ v₁ = v₁`,
`A₂ v₂ = v₂` (`finite_input`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The base action is faithful, has precise slices, and has a Hausdorff paracompact orbit
space. -/
theorem base_geometry : Function.Injective baseAction ∧
    EquivariantAffine.PreciseSlices Γ UpperHalfPlane ∧
    T2Space (MulAction.orbitRel.Quotient Γ UpperHalfPlane) ∧
    ParacompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) := by
  have hq := MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := UpperHalfPlane)
  have : LocallyCompactSpace (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    hq.locallyCompactSpace
  have : SecondCountableTopology (MulAction.orbitRel.Quotient Γ UpperHalfPlane) :=
    hq.isQuotientMap.secondCountableTopology hq.isOpenMap
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  haveI : ProperSMul Γ UpperHalfPlane := properlyDiscontinuousSMul_iff_properSMul.mp inferInstance
  exact ⟨baseAction_injective, EquivariantAffine.preciseSlices_of_proper, inferInstance,
    paracompact_of_locallyCompact_sigmaCompact⟩

/-- The orders and invariant vectors of the two finite caps. -/
theorem finite_input : (0 < (3 : ℕ)) ∧ (0 < (4 : ℕ)) ∧
    A₁ ^ 3 = 1 ∧ A₂ ^ 4 = 1 ∧ A₁.mulVec v₁ = v₁ ∧ A₂.mulVec v₂ = v₂ :=
  ⟨by norm_num, by norm_num, A₁_pow_three, A₂_pow_four, A₁_mulVec_v₁, A₂_mulVec_v₂⟩

end
end Center.Native.Algebra.NoetherComplement
