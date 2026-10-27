/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.AffineDeckComparison
import Center.Native.BaseProjection
import Center.Native.Algebra.NoetherComplement.BaseData
import Lib.GroupTheory.AffineLatticeExtension.PositiveRealization
import Lib.Topology.Covering.OrbitComparison

/-!
# The open piece in split coordinates

For a charge-one vector `s`, the splitting `Λ ≅ ker γ × ℤ` identifies the deck quotient of
`ℍ × (ℝ ⊗ (ker γ × ℤ))` with the open center (`SplitOpen`), and the torus of `ker γ × ℤ` with the
standard torus `ℝ⁴ / ℤ⁴` (`splitTorusEquiv`); the identification lies over the base orbifold
(`split_open_over_base`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

/-- The deck quotient in the splitting along `s`. -/
abbrev SplitOpen (s : Λ) (hs : γ s = 1) :=
    Quotient (orbitRelation (deckRealization (nativeSplitAffineData s hs) nativeBasePerm))

/-- The torus of the split lattice `ker γ × ℤ`. -/
abbrev SplitTorus := LatticeTorus (LinearMap.ker γ × ℤ)

/-- The realified splitting `ℝ ⊗ (ker γ × ℤ) ≃ ℝ⁴`. -/
private def splitReal (s : Λ) (hs : γ s = 1) : RealSpace (LinearMap.ker γ × ℤ) ≃ₗ[ℝ] E 4 :=
  (realEquiv (nativeReconstruction s hs).totalEquiv).trans nativeRealEquiv

private theorem continuous_splitReal (s : Λ) (hs : γ s = 1) :
    Continuous (splitReal s hs) ∧ Continuous (splitReal s hs).symm := by
  let Ψ := (realHomeomorph (nativeReconstruction s hs).totalEquiv).trans nativeRealHomeomorph
  have hΨ : ∀ x, Ψ x = splitReal s hs x := fun x => by
    change nativeRealHomeomorph (realHomeomorph _ x) = _
    rw [native_input_comparisons.2.2.2.2.1, realHomeomorph_apply]
    rfl
  have hΨ' : ∀ y, Ψ.symm y = (splitReal s hs).symm y := fun y => by
    rw [Homeomorph.symm_apply_eq, hΨ, LinearEquiv.apply_symm_apply]
  exact ⟨(funext hΨ ▸ Ψ.continuous :), (funext hΨ' ▸ Ψ.symm.continuous :)⟩

private theorem splitReal_lattice (s : Λ) (hs : γ s = 1) (k : LinearMap.ker γ × ℤ) :
    splitReal s hs (latticeInclusion k) = realVec ((nativeReconstruction s hs).totalEquiv k) := by
  change nativeRealEquiv (realEquiv _ (latticeInclusion k)) = _
  rw [realEquiv_latticeInclusion, latticeInclusion_apply, nativeRealEquiv_tmul, one_smul]

/-- The torus map `x ↦ [ψ x]` as an additive map. -/
private def splitTorusHom (s : Λ) (hs : γ s = 1) : RealSpace (LinearMap.ker γ × ℤ) →+ Torus 4 where
  toFun x := toTorus (splitReal s hs x)
  map_zero' := by
    rw [map_zero]
    funext i
    simp [toTorus]
  map_add' x y := by rw [map_add, toTorus_add]

private theorem toTorus_eq_iff_lattice (s : Λ) (hs : γ s = 1) (a b : E 4)
    (h : toTorus a = toTorus b) :
    torusMk ((splitReal s hs).symm a) = torusMk ((splitReal s hs).symm b) := by
  obtain ⟨m, rfl⟩ := exists_int_of_toTorus_eq h
  rw [map_add, map_add, add_eq_left]
  change ((((splitReal s hs).symm fun i => (m i : ℝ)) : RealSpace (LinearMap.ker γ × ℤ)) :
    LatticeTorus (LinearMap.ker γ × ℤ)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨(nativeReconstruction s hs).totalEquiv.symm m, ?_⟩
  rw [LinearEquiv.eq_symm_apply, splitReal_lattice, AddEquiv.apply_symm_apply]
  rfl

/-- The identification of the split torus with the standard torus. -/
def splitTorusEquiv (s : Λ) (hs : γ s = 1) : SplitTorus ≃ₜ+ Torus 4 := by
  classical
  let F : SplitTorus →+ Torus 4 := QuotientAddGroup.lift _ (splitTorusHom s hs) (by
    rintro _ ⟨k, rfl⟩
    change toTorus (splitReal s hs (latticeInclusion k)) = 0
    rw [splitReal_lattice]
    exact toTorus_intCast _)
  let G : Torus 4 → SplitTorus := fun t =>
    torusMk ((splitReal s hs).symm (Function.surjInv toTorus_surjective t))
  have hG : ∀ a, G (toTorus a) = torusMk ((splitReal s hs).symm a) := fun a =>
    toTorus_eq_iff_lattice s hs _ _ (Function.surjInv_eq toTorus_surjective _)
  have hq : Topology.IsQuotientMap (toTorus : E 4 → Torus 4) :=
    (IsOpenQuotientMap.isQuotientMap ⟨toTorus_surjective, continuous_toTorus, isOpenMap_toTorus⟩)
  exact
  { toFun := F
    invFun := G
    left_inv := fun z => by
      obtain ⟨x, rfl⟩ := torusMk_surjective z
      change G (toTorus (splitReal s hs x)) = _
      rw [hG, LinearEquiv.symm_apply_apply]
    right_inv := fun t => by
      obtain ⟨a, rfl⟩ := toTorus_surjective t
      rw [hG]
      change toTorus (splitReal s hs ((splitReal s hs).symm a)) = _
      rw [LinearEquiv.apply_symm_apply]
    map_add' := map_add F
    continuous_toFun := by
      apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      exact continuous_toTorus.comp (continuous_splitReal s hs).1
    continuous_invFun := by
      apply hq.continuous_iff.mpr
      have : G ∘ toTorus = fun a => torusMk ((splitReal s hs).symm a) := funext hG
      rw [this]
      exact (continuous_quot_mk.comp (continuous_splitReal s hs).2) }

theorem splitTorusEquiv_mk (s : Λ) (hs : γ s = 1) (x : RealSpace (LinearMap.ker γ × ℤ)) :
    splitTorusEquiv s hs (MarkedLatticeExtension.torusMk x) =
      toTorus (nativeRealEquiv (realEquiv (nativeReconstruction s hs).totalEquiv x)) :=
  rfl

/-- The split open piece lies over the base orbifold. -/
theorem split_open_over_base (s : Λ) (hs : γ s = 1) (z : UpperHalfPlane)
    (x : RealSpace (LinearMap.ker γ × ℤ)) :
    baseProjection (nativeSplitOrbitHomeomorph s hs (Quotient.mk _ (z,x))) = baseMk z := by
  rw [nativeSplitOrbitHomeomorph_mk]
  exact baseProjection_openCenterMk _

end
end Center.Native.Algebra.NoetherComplement
