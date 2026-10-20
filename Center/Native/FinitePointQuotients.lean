/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Torus
import Center.Native.HomeomorphAction
import Lib.Topology.Covering.Quotient
import Lib.Topology.Covering.FiniteQuotientGeometry

/-!
# The two finite cone-point quotients `Sᵢ = T⁴ / Cᵢ`

The fixed data of the two finite cone points: the orders `m₁ = 3`, `m₂ = 4`, the homology
monodromies `A₁`, `A₂`, the fixed translations `v₁`, `v₂` and the signs `σ₁ = 1`, `σ₂ = -1`
with `γ(vᵢ) = σᵢ`.  The cyclic group `Cᵢ = ℤ/mᵢ` acts on the literal torus `T = ℝ⁴/ℤ⁴` by
`ρᵢ([k])([x]) = [Aᵢᵏ x + (k/mᵢ) vᵢ]`, and `Sᵢ` is the orbit space of this action with the quotient
topology, `πᵢ : T → Sᵢ` the orbit map.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Topology
open scoped ContinuousMap

namespace Center.Native.FinitePoint

/-! ## The fixed data -/

/-- The orders `m₁ = 3`, `m₂ = 4` of the two finite cone points. -/
def order (i : Fin 2) : ℕ :=
  if i = 0 then 3 else 4

/-- The homology monodromies `A₁`, `A₂` of the two finite cone points. -/
def matrix (i : Fin 2) : Center.Native.M4 :=
  if i = 0 then Center.Native.A₁ else Center.Native.A₂

/-- The fixed translations `v₁ = (1, 2, -4, 0)`, `v₂ = (-1, -3, 3, 0)`. -/
def translation (i : Fin 2) : Center.Native.Λ :=
  if i = 0 then Center.Native.v₁ else Center.Native.v₂

/-- The signs `σ₁ = 1`, `σ₂ = -1`. -/
def sign (i : Fin 2) : ℤ :=
  if i = 0 then 1 else -1

/-- `Aᵢ^{mᵢ} = I`. -/
theorem matrix_order (i : Fin 2) : matrix i ^ order i = 1 := by
  fin_cases i
  · simpa [matrix, order] using Center.Native.A₁_pow_three
  · simpa [matrix, order] using Center.Native.A₂_pow_four

/-- `Aᵢ vᵢ = vᵢ`. -/
theorem matrix_translation (i : Fin 2) : (matrix i).mulVec (translation i) = translation i := by
  fin_cases i
  · simpa [matrix, translation] using Center.Native.A₁_mulVec_v₁
  · simpa [matrix, translation] using Center.Native.A₂_mulVec_v₂

/-- `det Aᵢ = 1`. -/
theorem matrix_det (i : Fin 2) : (matrix i).det = 1 := by
  fin_cases i
  · simp only [matrix, Fin.zero_eta, if_true]
    decide
  · simp only [matrix, Fin.mk_one, one_ne_zero, if_false]
    decide

/-- `γ ∘ Aᵢ = γ`: the primitive character is invariant. -/
theorem invariant_character (i : Fin 2) (x : Center.Native.Λ) :
    Center.Native.γ ((matrix i).mulVec x) = Center.Native.γ x := by
  fin_cases i
  · simpa [matrix] using Center.Native.γ_A₁ x
  · simpa [matrix] using Center.Native.γ_A₂ x

/-! ## The cyclic action -/

/-- `mᵢ > 0`. -/
theorem order_pos (i : Fin 2) : 0 < order i := by
  fin_cases i <;> simp [order]

/-- The affine generator `gᵢ : [x] ↦ [Aᵢ x + vᵢ/mᵢ]` as a map of the torus. -/
def generatorMap (i : Fin 2) : Center.Native.Torus 4 → Center.Native.Torus 4 :=
  Center.Native.affineCap (matrix i) (translation i) (order i)

/-- The iterate `gᵢᵏ [x] = [Aᵢᵏ x + (k/mᵢ) vᵢ]`. -/
theorem generatorMap_iterate (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    (generatorMap i)^[k] x =
      Center.Native.intAct (matrix i ^ k) x +
        Center.Native.toTorus (fun j => (k : ℝ) * ((translation i j : ℝ) / order i)) :=
  Center.Native.affineCap_iterate (matrix i) (translation i) (order i)
    (matrix_translation i) k x

/-- `gᵢ^{mᵢ} = id`: `Aᵢ^{mᵢ} = I` and the translation by `vᵢ` is a lattice translation. -/
theorem generatorMap_iterate_order (i : Fin 2) (x : Center.Native.Torus 4) :
    (generatorMap i)^[order i] x = x := by
  rw [generatorMap_iterate, matrix_order, Center.Native.intAct_one]
  have h : (fun j => ((order i : ℕ) : ℝ) * ((translation i j : ℝ) / order i)) =
      fun j => ((translation i j : ℤ) : ℝ) := by
    funext j
    have : ((order i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (order_pos i).ne'
    field_simp
  rw [h, Center.Native.toTorus_intCast, add_zero]

theorem continuous_generatorMap (i : Fin 2) : Continuous (generatorMap i) :=
  Center.Native.continuous_affineCap _ _ _

/-- The affine generator `gᵢ` as a homeomorphism of the torus; its inverse is `gᵢ^{mᵢ - 1}`. -/
def generator (i : Fin 2) : Center.Native.Torus 4 ≃ₜ Center.Native.Torus 4 where
  toFun := generatorMap i
  invFun := (generatorMap i)^[order i - 1]
  left_inv x := by
    rw [← Function.iterate_succ_apply (generatorMap i), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (order_pos i), generatorMap_iterate_order]
  right_inv x := by
    rw [← Function.iterate_succ_apply' (generatorMap i), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (order_pos i), generatorMap_iterate_order]
  continuous_toFun := continuous_generatorMap i
  continuous_invFun := (continuous_generatorMap i).iterate _

@[simp] theorem generator_apply (i : Fin 2) (x : Center.Native.Torus 4) :
    generator i x = generatorMap i x := rfl

/-- Powers of the generator in the homeomorphism group are the iterates. -/
theorem generator_pow_apply (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    (generator i ^ k) x = (generatorMap i)^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Homeomorph.mul_apply, Function.iterate_succ_apply, generator_apply, ih]

/-- `gᵢ^{mᵢ} = 1` in the homeomorphism group. -/
theorem generator_pow_order (i : Fin 2) : generator i ^ order i = 1 := by
  ext x
  rw [generator_pow_apply, generatorMap_iterate_order, Homeomorph.one_apply]

/-- The cyclic action `ρᵢ : Cᵢ → Homeo(T)`, `ρᵢ([k]) = gᵢᵏ`, as a group homomorphism from
`ℤ/mᵢ` (written multiplicatively); it is well defined because `gᵢ^{mᵢ} = 1`. -/
def cyclicAction (i : Fin 2) :
    Multiplicative (ZMod (order i)) →* (Center.Native.Torus 4 ≃ₜ Center.Native.Torus 4) :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift (order i)
      ⟨zmultiplesHom (Additive (Center.Native.Torus 4 ≃ₜ Center.Native.Torus 4))
        (Additive.ofMul (generator i)), by
          rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, generator_pow_order]
          rfl⟩)

/-- `ρᵢ([k])([x]) = [Aᵢᵏ x + (k/mᵢ) vᵢ]`. -/
theorem cyclicAction_nat (i : Fin 2) (k : ℕ) (x : Center.Native.Torus 4) :
    cyclicAction i (Multiplicative.ofAdd (k : ZMod (order i))) x =
      Center.Native.intAct (matrix i ^ k) x +
        Center.Native.toTorus (fun j => (k : ℝ) / order i * (translation i j : ℝ)) := by
  have h : cyclicAction i (Multiplicative.ofAdd (k : ZMod (order i))) = generator i ^ k := by
    have hk : (k : ZMod (order i)) = ((k : ℤ) : ZMod (order i)) := (Int.cast_natCast k).symm
    simp only [cyclicAction, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
    rw [hk, ZMod.lift_coe, zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast]
    rfl
  rw [h, generator_pow_apply, generatorMap_iterate]
  congr 2
  funext j
  ring

/-- The torus as a `Cᵢ`-space through `ρᵢ`. -/
instance cyclicMulAction (i : Fin 2) :
    MulAction (Multiplicative (ZMod (order i))) (Center.Native.Torus 4) :=
  MulAction.compHom (Center.Native.Torus 4) (cyclicAction i)

/-- The action of `Cᵢ` on the torus is by homeomorphisms, hence continuous. -/
instance cyclicContinuous (i : Fin 2) :
    ContinuousConstSMul (Multiplicative (ZMod (order i))) (Center.Native.Torus 4) :=
  ⟨fun c => show Continuous fun x => (cyclicAction i c) x from (cyclicAction i c).continuous⟩

/-! ## The orbit space -/

/-- The orbit space `Sᵢ = T / ρᵢ(Cᵢ)` with the quotient topology. -/
abbrev Space (i : Fin 2) : Type :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod (order i))) (Center.Native.Torus 4)

/-- The orbit map `πᵢ : T → Sᵢ`, `πᵢ(x) = [x]`, as a continuous map. -/
def orbitMap (i : Fin 2) : C(Center.Native.Torus 4, Space i) :=
  ⟨Quotient.mk' (s := MulAction.orbitRel (Multiplicative (ZMod (order i))) (Center.Native.Torus 4)),
    continuous_quotient_mk'⟩

theorem orbitMap_apply (i : Fin 2) (x : Center.Native.Torus 4) :
    orbitMap i x =
      Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) (Center.Native.Torus 4)) x :=
  rfl

/-- `γ(vᵢ) = σᵢ`. -/
theorem translation_character (i : Fin 2) : Center.Native.γ (translation i) = sign i := by
  fin_cases i
  · simp [translation, sign]
  · simp [translation, sign]

/-! ## Freeness and the covering -/

instance order_neZero (i : Fin 2) : NeZero (order i) := ⟨(order_pos i).ne'⟩

/-- `σᵢ = ±1`. -/
theorem sign_eq (i : Fin 2) : sign i = 1 ∨ sign i = -1 := by
  fin_cases i <;> simp [sign]

/-- The action of `Cᵢ` on the torus is free: `ρᵢ(c) x = x` forces `c = 0` (P003: applying `γ`
modulo `ℤ` to `Aᵢᵏ x + (k/mᵢ) vᵢ = x` gives `k σᵢ / mᵢ ∈ ℤ`, impossible for `0 < k < mᵢ`). -/
theorem cyclicAction_free (i : Fin 2) (c : Multiplicative (ZMod (order i)))
    (x : Center.Native.Torus 4) (h : cyclicAction i c x = x) : c = 1 := by
  set k := (Multiplicative.toAdd c).val with hk
  have hc : c = Multiplicative.ofAdd (k : ZMod (order i)) := by
    rw [hk, ZMod.natCast_zmod_val]; rfl
  by_cases hk0 : k = 0
  · rw [hc, hk0, Nat.cast_zero]; rfl
  · exfalso
    have hkm : k < order i := ZMod.val_lt _
    rw [hc, cyclicAction_nat] at h
    refine Center.Native.affineCap_iterate_ne (matrix i) (translation i) (order i)
      (matrix_translation i) Center.Native.γ (invariant_character i) (sign i) (sign_eq i)
      (translation_character i) k (Nat.pos_of_ne_zero hk0) hkm x ?_
    rw [Center.Native.affineCap_iterate _ _ _ (matrix_translation i), ← h]
    congr 2
    funext j
    ring

/-- The orbit map `πᵢ : T → Sᵢ` is a principal `Cᵢ`-covering. -/
theorem orbitMap_cover (i : Fin 2) :
    IsQuotientCoveringMap (orbitMap i) (Multiplicative (ZMod (order i))) :=
  EquivariantQuotientGeometry.finiteFreeCover _ (cyclicAction_free i)

/-- The orbit map has `mᵢ` points in each fibre. -/
theorem orbitMap_degree (i : Fin 2) (y : Space i) :
    Nat.card {x : Center.Native.Torus 4 // orbitMap i x = y} = order i := by
  have h := EquivariantQuotientGeometry.finiteFreeCover_degree _ (cyclicAction_free i) y
  have hG : Nat.card (Multiplicative (ZMod (order i))) = order i := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact h.trans hG

/-- `Sᵢ` is compact. -/
instance space_compact (i : Fin 2) : CompactSpace (Space i) :=
  Quotient.compactSpace

/-- `Sᵢ` is connected. -/
instance space_connected (i : Fin 2) : ConnectedSpace (Space i) :=
  Quotient.mk_surjective.connectedSpace continuous_quotient_mk'

end Center.Native.FinitePoint

end
