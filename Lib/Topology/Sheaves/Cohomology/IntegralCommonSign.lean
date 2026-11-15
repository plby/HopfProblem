/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.SurfaceCoefficients
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# One common sign for integral generators

If `α : H ≃+ ℤ` and `e : ℤ ≃+ H`, then `α (e 1)` is a unit `u = ±1` of `ℤ`, and there is exactly
one unit `ε` with `ε u = 1`.  Multiplication by a unit `ε` of `ℤ` is an additive automorphism of
every abelian group; it commutes with every additive map, and a biadditive pairing with one
input multiplied by `ε` has its value multiplied by `ε`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

namespace TopCat.Sheaf.OrientedSurface

/-- For integral identifications `α : H ≃+ ℤ` and `e : ℤ ≃+ H`, there is exactly one unit `ε` of
`ℤ` with `ε · α (e 1) = 1`. -/
theorem existsUnique_positiveSign {H : Type u} [AddCommGroup H]
    (α : H ≃+ ℤ) (e : ℤ ≃+ H) : ∃! ε : ℤˣ, (ε : ℤ) * α (e 1) = 1 := by
  obtain ⟨n, hn⟩ := (e.trans α).surjective 1
  have hmul : n * α (e 1) = 1 := by
    have h : (e.trans α) (n • (1 : ℤ)) = n • (e.trans α) 1 := map_zsmul _ n 1
    rw [smul_eq_mul, mul_one] at h
    rw [← smul_eq_mul, ← AddEquiv.trans_apply, ← h, hn]
  have hu : α (e 1) ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  refine ⟨Units.mkOfMulEqOne n (α (e 1)) hmul, hmul, fun ε hε => Units.ext ?_⟩
  exact mul_right_cancel₀ hu (hε.trans hmul.symm)

/-- Multiplication by a unit `ε` of `ℤ` as an additive automorphism of an abelian group. -/
def unitSignEquiv {A : Type u} [AddCommGroup A] (ε : ℤˣ) : A ≃+ A :=
  { toFun := fun a => (ε : ℤ) • a
    invFun := fun a => ((ε⁻¹ : ℤˣ) : ℤ) • a
    left_inv := fun a => by
      change ((ε⁻¹ : ℤˣ) : ℤ) • (ε : ℤ) • a = a
      rw [smul_smul, Units.inv_mul, one_smul]
    right_inv := fun a => by
      change (ε : ℤ) • ((ε⁻¹ : ℤˣ) : ℤ) • a = a
      rw [smul_smul, Units.mul_inv, one_smul]
    map_add' := by intros; exact smul_add _ _ _ }

/-- Multiplication by a unit of `ℤ` commutes with every additive map. -/
theorem unitSignEquiv_natural {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (ε : ℤˣ) (f : A →+ B) (a : A) :
    unitSignEquiv ε (f a) = f (unitSignEquiv ε a) :=
  (map_zsmul f (ε : ℤ) a).symm

/-- A biadditive pairing with its left input multiplied by a unit `ε` of `ℤ` has its value
multiplied by `ε`. -/
theorem unitSignEquiv_leftPairing {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ε : ℤˣ) (μ : A →+ B →+ C) (a : A) (b : B) :
    μ (unitSignEquiv ε a) b = unitSignEquiv ε (μ a b) := by
  change μ ((ε : ℤ) • a) b = (ε : ℤ) • μ a b
  rw [map_zsmul, AddMonoidHom.smul_apply]

/-- A biadditive pairing with its right input multiplied by a unit `ε` of `ℤ` has its value
multiplied by `ε`. -/
theorem unitSignEquiv_rightPairing {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (ε : ℤˣ) (μ : A →+ B →+ C) (a : A) (b : B) :
    μ a (unitSignEquiv ε b) = unitSignEquiv ε (μ a b) :=
  map_zsmul (μ a) (ε : ℤ) b

end TopCat.Sheaf.OrientedSurface
