/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.MarkedExtension
import Center.Native.Algebra.NoetherComplement.Gauge
import Center.Native.Algebra.NoetherComplement.BaseData
import Lib.RepresentationTheory.CyclicFreeProductPositive

/-!
# The gauge generator

The vector `c₁ = (0, 1, -2, 0) ∈ ker γ` has vanishing norm `c₁ + A₁ c₁ + A₁² c₁ = 0`, so the
triangular automorphisms `(k, n) ↦ (A₁ k + n c₁, n)` and `(k, n) ↦ (A₂ k, n)` of `ker γ × ℤ`
define an action of `Γ`; its translation parts form the cocycle `c` with `c(a₁) = c₁`,
`c(a₂) = 0` and `c(a₀) = (0, -1, 1, 0)` (`gaugeCocycle_values`). Precise slices give a continuous
equivariant affine section `h(g z) = A_g h(z) + c(g)` with values in the hyperplane `x₀ = 0`
(`gaugeSection`), whose class in the torus is an equivariant translation section with cusp class
`(0, -1)` (`gaugeTranslation_values`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.Algebra.MappingTorusTranslations

private theorem kernelAction_val (g : Γ) (k : LinearMap.ker γ) :
    ((nativeExtension.R g k : LinearMap.ker γ) : Λ) = (homologyRep g : M4).mulVec k := by
  rw [← nativeAction_apply]
  rfl

/-- The gauge vector `c₁ = (0, 1, -2, 0)`. -/
private def gaugeVector : LinearMap.ker γ := ⟨![0,1,-2,0], by rw [LinearMap.mem_ker]; rfl⟩

private theorem gaugeVector_norm : norm (nativeExtension.R a₁) 3 gaugeVector = 0 := by
  apply Subtype.ext
  rw [norm_apply]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    LinearEquiv.coe_one, id_eq, pow_two, LinearEquiv.mul_apply, Submodule.coe_add,
    kernelAction_val, homologyRep_a₁, A₁gl_val, ZeroMemClass.coe_zero]
  decide

/-- The triangular action of `Γ` on `ker γ × ℤ` with translation parts `c₁` and `0`. -/
private def gaugeAction : Γ →* Aut (LinearMap.ker γ × ℤ) :=
  Γ.lift (triangular (nativeExtension.R a₁) gaugeVector) (triangular (nativeExtension.R a₂) 0)
    ((triangular_pow_eq_one_iff _ _ _).mpr
      ⟨by rw [← map_pow, a₁_pow_three, map_one], gaugeVector_norm⟩)
    ((triangular_pow_eq_one_iff _ _ _).mpr
      ⟨by rw [← map_pow, a₂_pow_four, map_one], by simp [norm_apply]⟩)

private theorem gaugeAction_parts (g : Γ) :
    (∀ k : LinearMap.ker γ, gaugeAction g (k, 0) = (nativeExtension.R g k, 0)) ∧
    (∀ p : LinearMap.ker γ × ℤ, (gaugeAction g p).2 = p.2) := by
  induction g using gamma_induction with
  | h1 => exact ⟨fun k => by simp, fun p => by simp⟩
  | ha₁ =>
    refine ⟨fun k => ?_, fun p => ?_⟩
    · rw [gaugeAction, Γ.lift_a₁]
      change (nativeExtension.R a₁ k + (0 : ℤ) • gaugeVector, (0 : ℤ)) = _
      rw [zero_smul, add_zero]
    · rw [gaugeAction, Γ.lift_a₁]
      rfl
  | ha₂ =>
    refine ⟨fun k => ?_, fun p => ?_⟩
    · rw [gaugeAction, Γ.lift_a₂]
      change (nativeExtension.R a₂ k + (0 : ℤ) • (0 : LinearMap.ker γ), (0 : ℤ)) = _
      rw [zero_smul, add_zero]
    · rw [gaugeAction, Γ.lift_a₂]
      rfl
  | hmul x y hx hy =>
    refine ⟨fun k => ?_, fun p => ?_⟩
    · rw [map_mul, LinearEquiv.mul_apply, hy.1, hx.1, map_mul, LinearEquiv.mul_apply]
    · rw [map_mul, LinearEquiv.mul_apply, hx.2, hy.2]

/-- The gauge cocycle: the translation parts of the triangular action. -/
def gaugeCocycle : Γ → LinearMap.ker γ := fun g => (gaugeAction g (0, 1)).1

private theorem gaugeAction_unit (g : Γ) : gaugeAction g (0, 1) = (gaugeCocycle g, 1) :=
  Prod.ext rfl ((gaugeAction_parts g).2 _)

private theorem gaugeCocycle_mul (g h : Γ) :
    gaugeCocycle (g*h) = gaugeCocycle g + nativeExtension.R g (gaugeCocycle h) := by
  have : gaugeAction (g * h) (0, 1) = gaugeAction g ((gaugeCocycle h, 0) + (0, 1)) := by
    rw [map_mul, LinearEquiv.mul_apply, gaugeAction_unit, Prod.mk_add_mk, add_zero, zero_add]
  rw [map_add, (gaugeAction_parts g).1, gaugeAction_unit, gaugeAction_unit, Prod.mk_add_mk] at this
  exact (congrArg Prod.fst this).trans (add_comm _ _)

/-- The gauge cocycle on the generators, and the cocycle identity. -/
theorem gaugeCocycle_values :
    (gaugeCocycle a₁ : Λ) = ![0,1,-2,0] ∧ gaugeCocycle a₂ = 0 ∧
    (gaugeCocycle a₀ : Λ) = ![0,-1,1,0] ∧
    (∀ g h, gaugeCocycle (g*h) = gaugeCocycle g + nativeExtension.R g (gaugeCocycle h)) := by
  have h1 : gaugeCocycle a₁ = gaugeVector := by
    change (gaugeAction a₁ (0, 1)).1 = _
    rw [gaugeAction, Γ.lift_a₁]
    change nativeExtension.R a₁ 0 + (1 : ℤ) • gaugeVector = _
    rw [map_zero, one_smul, zero_add]
  have h2 : gaugeCocycle a₂ = 0 := by
    change (gaugeAction a₂ (0, 1)).1 = _
    rw [gaugeAction, Γ.lift_a₂]
    change nativeExtension.R a₂ 0 + (1 : ℤ) • (0 : LinearMap.ker γ) = _
    rw [map_zero, smul_zero, zero_add]
  have h1' : gaugeCocycle 1 = 0 := by
    have := gaugeCocycle_mul 1 1
    rw [mul_one, map_one, LinearEquiv.coe_one, id_eq, left_eq_add] at this
    exact this
  refine ⟨by rw [h1]; rfl, h2, ?_, gaugeCocycle_mul⟩
  have h0 := gaugeCocycle_mul a₀ (a₁ * a₂)
  rw [a₀_mul_a₁_mul_a₂, h1', gaugeCocycle_mul, h1, h2, map_zero, add_zero] at h0
  have h0' : (gaugeCocycle a₀ : Λ) = -((nativeExtension.R a₀ gaugeVector : LinearMap.ker γ) : Λ) := by
    rw [eq_neg_iff_add_eq_zero, ← Submodule.coe_add, ← h0]
    rfl
  rw [h0', kernelAction_val, homologyRep_a₀]
  decide

/-- The hyperplane `x₀ = 0` of `ℝ⁴`. -/
private abbrev hyper : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (LinearMap.proj 0)

/-- The first row of every homology matrix is `e₀`. -/
private theorem homologyRep_first (g : Γ) (x : Fin 4 → ℝ) :
    (realMat (homologyRep g : M4)).mulVec x 0 = x 0 := by
  have hrow : ∀ j, (homologyRep g : M4) 0 j = if j = 0 then 1 else 0 := by
    intro j
    have := γ_homologyRep g (Pi.single j 1)
    simp only [γ, LinearMap.proj_apply] at this
    rw [Matrix.mulVec_single_one] at this
    rw [show (homologyRep g : M4) 0 j = ((homologyRep g : M4).col j) 0 from rfl, this]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  simp [Matrix.mulVec, dotProduct, realMat, hrow]

private theorem globalRealAction_hyper (g : Γ) {x : Fin 4 → ℝ} (hx : x ∈ hyper) :
    globalRealAction g x ∈ hyper := by
  change (globalRealAction g x) 0 = 0
  rw [(global_action_values g x 0).1, homologyRep_first]
  exact hx

/-- The homology representation on the hyperplane. -/
private def hyperAction : Γ →* (hyper ≃L[ℝ] hyper) where
  toFun g :=
    { toFun := fun x => ⟨globalRealAction g x, globalRealAction_hyper g x.2⟩
      invFun := fun x => ⟨globalRealAction g⁻¹ x, globalRealAction_hyper g⁻¹ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (globalRealAction g) (x : Fin 4 → ℝ) y)
      map_smul' := fun c x => Subtype.ext (map_smul (globalRealAction g) c (x : Fin 4 → ℝ))
      left_inv := fun x => Subtype.ext (by
        change globalRealAction g⁻¹ (globalRealAction g x) = x
        have h := DFunLike.congr_fun (map_mul globalRealAction g⁻¹ g) (x : Fin 4 → ℝ)
        rw [inv_mul_cancel, map_one] at h
        exact h.symm)
      right_inv := fun x => Subtype.ext (by
        change globalRealAction g (globalRealAction g⁻¹ x) = x
        have h := DFunLike.congr_fun (map_mul globalRealAction g g⁻¹) (x : Fin 4 → ℝ)
        rw [mul_inv_cancel, map_one] at h
        exact h.symm)
      continuous_toFun :=
        ((globalRealAction g).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((globalRealAction g⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := ContinuousLinearEquiv.ext <| funext fun x => Subtype.ext (by
    change globalRealAction 1 x = x
    rw [map_one]
    rfl)
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun x => Subtype.ext (by
    change globalRealAction (g * h) x = globalRealAction g (globalRealAction h x)
    rw [map_mul]
    rfl)

/-- The gauge cocycle as a cocycle with values in the hyperplane. -/
private def hyperCocycle (g : Γ) : hyper :=
  ⟨realVec (gaugeCocycle g : Λ), by
    change ((gaugeCocycle g : Λ) 0 : ℝ) = 0
    have : (gaugeCocycle g : Λ) 0 = 0 := (gaugeCocycle g).2
    rw [this, Int.cast_zero]⟩

private theorem hyperCocycle_mul (g h : Γ) :
    hyperCocycle (g * h) = hyperCocycle g + hyperAction g (hyperCocycle h) := by
  apply Subtype.ext
  change realVec (gaugeCocycle (g * h) : Λ) = realVec (gaugeCocycle g : Λ) +
    globalRealAction g (realVec (gaugeCocycle h : Λ))
  rw [gaugeCocycle_mul, Submodule.coe_add, kernelAction_val, (global_action_values g _ 0).1,
    realMat_mulVec_realVec]
  funext i
  simp [realVec]

private theorem exists_hyperSection :
    ∃ h : C(UpperHalfPlane, hyper), ∀ g x, h (g • x) = hyperAction g (h x) + hyperCocycle g := by
  obtain ⟨-, hs, ht, hp⟩ := base_geometry
  exact EquivariantAffine.continuous_section hs hyperAction hyperCocycle hyperCocycle_mul

/-- A continuous equivariant affine section with translation parts the gauge cocycle. -/
def gaugeSection : C(UpperHalfPlane,Fin 4 → ℝ) :=
  ⟨fun z => (exists_hyperSection.choose z : Fin 4 → ℝ),
    continuous_subtype_val.comp exists_hyperSection.choose.continuous⟩

theorem gaugeSection_equivariant (g : Γ) (z : UpperHalfPlane) :
    gaugeSection (g • z) = globalRealAction g (gaugeSection z) + realVec (gaugeCocycle g : Λ) := by
  change ((exists_hyperSection.choose (g • z) : hyper) : Fin 4 → ℝ) = _
  rw [exists_hyperSection.choose_spec g z]
  rfl

theorem gaugeSection_charge (z : UpperHalfPlane) : gaugeSection z 0 = 0 :=
  (exists_hyperSection.choose z).2

/-- The equivariant translation section defined by the gauge section. -/
def gaugeTranslation : GlobalTranslations :=
  ⟨⟨fun z => integerLattice.mkQ (gaugeSection z),
    (Submodule.continuous_mkQ integerLattice).comp gaugeSection.continuous⟩, fun g z => by
      change integerLattice.mkQ (gaugeSection (g • z)) =
        integerLattice.mkQ (globalRealAction g (gaugeSection z))
      have hl : integerLattice.mkQ (realVec (gaugeCocycle g : Λ)) = 0 :=
        (Submodule.Quotient.mk_eq_zero integerLattice).mpr
          ((mem_integerLattice _).mpr ⟨_, fun _ => rfl⟩)
      rw [gaugeSection_equivariant, map_add, hl, add_zero]⟩

theorem gaugeTranslation_values :
    (∀ z, gaugeTranslation.1 z = integerLattice.mkQ (gaugeSection z)) ∧
    (∀ r, boundaryClass gaugeTranslation r = (0,-1)) := by
  refine ⟨fun z => rfl, fun r => ?_⟩
  have hsucc : ∀ s, horoPoint (1/2) (by norm_num) (s + 1) r =
      a₀ • horoPoint (1/2) (by norm_num) s r := fun s => by
    have h := horoPoint_add_int (1/2) (by norm_num) s 1 r
    rw [Int.cast_one, zpow_one] at h
    exact h
  have hmon : ∀ x, globalRealAction a₀ x = realMonodromy x := fun x => by
    rw [(global_action_values a₀ x 0).1, homologyRep_a₀, realMonodromy_apply]
    rfl
  have key : nativeData.defect (cuspRestriction gaugeTranslation r) =
      nativeData.image.mkQ (latticeCoordinates (gaugeCocycle a₀ : Λ)) := by
    refine nativeData.defect_lift (cuspRestriction gaugeTranslation r)
      ⟨fun s => gaugeSection (horoPoint (1/2) (by norm_num) s r),
        gaugeSection.continuous.comp
          (Continuous.horoPoint (1/2) (by norm_num) continuous_id continuous_const)⟩
      (fun s => rfl) _ (fun s => ?_)
    change gaugeSection (horoPoint (1/2) _ (s + 1) r) -
      realMonodromy (gaugeSection (horoPoint (1/2) _ s r)) = realVec (gaugeCocycle a₀ : Λ)
    rw [hsucc, gaugeSection_equivariant, hmon, add_sub_cancel_left]
  rw [boundaryClass, key, coinvariantCoordinates_mk, gaugeCocycle_values.2.2.1]
  rfl

end
end Center.Native.Algebra.NoetherComplement
