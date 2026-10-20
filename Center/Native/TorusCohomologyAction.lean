/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains
import Center.Native.RegularStalk

/-!
# The action of `Γ` on the cohomology of the fibre torus

The torus action `torusAction : Γ →* Perm (T⁴)` of `Center/Native/DeckGroupStructure.lean`
(the paper's `x ↦ A_g x + c_g` on `T⁴ = ℝ⁴/ℤ⁴`) is by homeomorphisms (`continuous_torusAction`:
every element is an affine lift, `Center/Native/CompactCore.lean`), so it acts on the integral
singular cohomology `Hᵇ(T⁴; ℤ)` by pullback.  The action used for the higher-direct-image
local system is the **contragredient** one, `g • m := (torusAction g⁻¹)^* m` (`torusCohomologyAction`): the fibre
identifications `fibreAt z : T⁴ → f⁻¹[z]` at `z` and at `g • z` differ by `torusAction g`
(`fibreAt_smul`, `Center/Native/RegularFibre.lean`), so the comparison of the stalk of `Rᵇ f_* ℤ`
with `Hᵇ(T⁴)` through `fibreAt (g • z)` is `g •` the comparison through `fibreAt z`.

Everything in this module is proved.
-/

open CategoryTheory Topology

noncomputable section

namespace Center.Native

/-! ## The torus action is continuous -/

theorem isQuotientMap_toTorus : IsQuotientMap (toTorus : E 4 → Torus 4) :=
  isOpenMap_toTorus.isQuotientMap continuous_toTorus toTorus_surjective

/-- Every element of `Γ` acts continuously on the torus: it is the descent of the affine map
`x ↦ A_g x + c_g`. -/
theorem continuous_torusAction (g : Γ) : Continuous (paperData.torusAction g) := by
  obtain ⟨e, c, he⟩ := exists_deck_lift g
  rw [isQuotientMap_toTorus.continuous_iff]
  have : paperData.torusAction g ∘ toTorus =
      toTorus ∘ fun x : E 4 => (paperData.linRepReal g).mulVec x + c := by
    funext x
    exact (he.2 x).symm
  rw [this]
  exact continuous_toTorus.comp ((continuous_const.matrix_mulVec continuous_id).add continuous_const)

/-- The torus action of `g` as a continuous map. -/
def torusActionMap (g : Γ) : C(Torus 4, Torus 4) :=
  ⟨paperData.torusAction g, continuous_torusAction g⟩

@[simp] theorem torusActionMap_apply (g : Γ) (x : Torus 4) :
    torusActionMap g x = paperData.torusAction g x := rfl

theorem torusActionMap_one : torusActionMap 1 = ContinuousMap.id (Torus 4) := by
  ext x; simp [torusActionMap]

theorem torusActionMap_mul (g h : Γ) :
    torusActionMap (g * h) = (torusActionMap g).comp (torusActionMap h) := by
  ext x; simp [torusActionMap, map_mul]

/-! ## The contragredient action on singular cohomology -/

/-- The integral singular cohomology of the fibre torus in degree `n`. -/
abbrev TorusCohomology (n : ℕ) : Type :=
  (AlgebraicTopology.SingularCochains.complex (Torus 4) IntCoeff).homology n

/-- The pullback along the torus action of `g⁻¹` on `Hⁿ(T⁴; ℤ)`. -/
def torusCohomologyPullback (n : ℕ) (g : Γ) : TorusCohomology n →+ TorusCohomology n :=
  (HomologicalComplex.homologyMap
    (AlgebraicTopology.SingularCochains.pullback IntCoeff (torusActionMap g⁻¹)) n).hom

theorem torusCohomologyPullback_one (n : ℕ) : torusCohomologyPullback n 1 = AddMonoidHom.id _ := by
  unfold torusCohomologyPullback
  rw [inv_one, torusActionMap_one, AlgebraicTopology.SingularCochains.pullback_id,
    HomologicalComplex.homologyMap_id]
  rfl

theorem torusCohomologyPullback_mul (n : ℕ) (g h : Γ) :
    torusCohomologyPullback n (g * h) =
      (torusCohomologyPullback n g).comp (torusCohomologyPullback n h) := by
  unfold torusCohomologyPullback
  rw [mul_inv_rev, torusActionMap_mul, AlgebraicTopology.SingularCochains.pullback_comp,
    HomologicalComplex.homologyMap_comp]
  rfl

/-- `Γ` acts on `Hⁿ(T⁴; ℤ)` by the contragredient pullback `g • m = (torusAction g⁻¹)^* m`. -/
instance torusCohomologyAction (n : ℕ) : DistribMulAction Γ (TorusCohomology n) where
  smul g m := torusCohomologyPullback n g m
  one_smul m := by
    change torusCohomologyPullback n 1 m = m
    rw [torusCohomologyPullback_one]; rfl
  mul_smul g h m := by
    change torusCohomologyPullback n (g * h) m =
      torusCohomologyPullback n g (torusCohomologyPullback n h m)
    rw [torusCohomologyPullback_mul]; rfl
  smul_zero g := by
    change torusCohomologyPullback n g 0 = 0
    exact map_zero _
  smul_add g m m' := by
    change torusCohomologyPullback n g (m + m') = _ + _
    exact map_add _ _ _

theorem torusCohomology_smul_def (n : ℕ) (g : Γ) (m : TorusCohomology n) :
    g • m = torusCohomologyPullback n g m := rfl

end Center.Native

end
