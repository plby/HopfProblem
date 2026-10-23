/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics

/-! # Constant affine actions over complex manifolds -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uV uG
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (a : Atlas E B) (V : Type uV) [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (G : Type uG) [Group G] [MulAction G B]

/-- An affine cocycle with a holomorphic action on the base. -/
structure ConstantAffineAction where
  linear : G →* (V ≃L[ℝ] V)
  shift : G → V
  shift_mul : ∀ g h, shift (g*h) = linear g (shift h) + shift g
  base_holomorphic : ∀ g : G, Hol a.charts a.charts (fun b : B => g • b)
variable {a V G}

theorem ConstantAffineAction.shift_one (D : ConstantAffineAction a V G) : D.shift 1 = 0 := by
  have h : D.shift 1 = D.shift 1 + D.shift 1 := by simpa using D.shift_mul 1 1
  exact add_left_cancel (show D.shift 1 + D.shift 1 = D.shift 1 + 0 by simpa using h.symm)

def ConstantAffineAction.action (D : ConstantAffineAction a V G) : MulAction G (B × V) where
  smul g p := (g • p.1,D.linear g p.2 + D.shift g)
  one_smul := by
    intro p
    change (1 • p.1, D.linear 1 p.2 + D.shift 1) = p
    simp [D.shift_one]
    rfl
  mul_smul := by
    intro g h p
    change ((g * h) • p.1, D.linear (g * h) p.2 + D.shift (g * h)) =
      (g • h • p.1, D.linear g (D.linear h p.2 + D.shift h) + D.shift g)
    simp [D.shift_mul, mul_smul, map_mul, map_add, add_assoc]
    rfl

theorem ConstantAffineAction.shift_inv (D : ConstantAffineAction a V G) (g : G) :
    D.shift g⁻¹ = -(D.linear g).symm (D.shift g) := by
  have h : D.linear g (D.shift g⁻¹) + D.shift g = 0 := by
    rw [← D.shift_mul, mul_inv_cancel, D.shift_one]
  apply (D.linear g).injective
  rw [map_neg, ContinuousLinearEquiv.apply_symm_apply]
  exact eq_neg_of_add_eq_zero_left h

def ConstantAffineAction.baseHomeomorph (D : ConstantAffineAction a V G) (g : G) : B ≃ₜ B where
  toFun b := g • b
  invFun b := g⁻¹ • b
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  continuous_toFun := by
    let _i := a.charts
    exact (D.base_holomorphic g).continuous
  continuous_invFun := by
    let _i := a.charts
    exact (D.base_holomorphic g⁻¹).continuous

theorem ConstantAffineAction.base_biholomorphic (D : ConstantAffineAction a V G) (g : G) :
    Bihol a.charts a.charts (D.baseHomeomorph g) :=
  ⟨D.base_holomorphic g, D.base_holomorphic g⁻¹⟩

theorem ConstantAffineAction.action_apply (D : ConstantAffineAction a V G) (g : G) (b : B) (x : V) :
    letI := D.action
    g • (b,x) = (g • b,D.linear g x + D.shift g) := rfl
end
section
variable {G : Type uG} [Group G] {X : Type uB} [TopologicalSpace X] [MulAction G X]
def CompactTransporterFinite : Prop :=
  ∀ K L : Set X, IsCompact K → IsCompact L →
    {g : G | ((fun x => g • x) '' K ∩ L).Nonempty}.Finite
theorem compactTransporterFinite_iff : CompactTransporterFinite (G := G) (X := X) ↔
    ProperlyDiscontinuousSMul G X := by
  constructor
  · intro h
    exact ⟨fun {K L} hK hL => h K L hK hL⟩
  · intro h K L hK hL
    exact h.finite_disjoint_inter_image hK hL
end
end ComplexGeometry
end
