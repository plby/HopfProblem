/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.CellularCohomology.FreeAction
import Lib.Geometry.Convex.PolytopeRadial
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Extreme

/-!
# Distinguished-vertex regions of a simplex

In the standard `n`-simplex `{λ ≥ 0, Σ λⱼ = 1}` the region where the barycentric coordinate at a
vertex `v` is maximal is a combinatorial `n`-cube: `x ↦ λ` with `λ_v = 1 / (1 + Σ xⱼ)` and
`λ_{v.succAbove j} = xⱼ / (1 + Σ xₖ)` is a homeomorphism from `[0, 1]ⁿ` onto it, with inverse
`xⱼ = λ_{v.succAbove j} / λ_v`.
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open IntegralCellularCohomology SingularIntegralCohomology AlgebraicTopology
open scoped ContinuousMap

namespace PolyhedralCellSubdivision

/-- The region of the standard simplex where the coordinate at `v` is maximal. -/
def Region (n : ℕ) (v : Fin (n+1)) : Set (Fin (n+1) → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j=1 ∧ ∀ j, x j ≤ x v}

/-- The barycentric point of the cube coordinates `x`. -/
def cubePoint (n : ℕ) (v : Fin (n+1)) (x : Fin n → unitInterval) : Fin (n+1) → ℝ :=
  Fin.insertNth v (1 + ∑ j, (x j : ℝ))⁻¹ (fun j => (x j : ℝ) / (1 + ∑ k, (x k : ℝ)))

theorem cube_sum_pos (n : ℕ) (x : Fin n → unitInterval) : 0 < 1 + ∑ j, (x j : ℝ) := by
  have : 0 ≤ ∑ j, (x j : ℝ) := Finset.sum_nonneg fun j _ => (x j).2.1
  linarith

theorem cubePoint_mem (n : ℕ) (v : Fin (n+1)) (x : Fin n → unitInterval) :
    cubePoint n v x ∈ Region n v := by
  have hS := cube_sum_pos n x
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · rcases Fin.eq_self_or_eq_succAbove v i with rfl | ⟨j, rfl⟩
    · rw [cubePoint, Fin.insertNth_apply_same]
      exact (inv_pos.mpr hS).le
    · rw [cubePoint, Fin.insertNth_apply_succAbove]
      exact div_nonneg (x j).2.1 hS.le
  · rw [Fin.sum_univ_succAbove _ v, cubePoint, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    rw [← Finset.sum_div, inv_eq_one_div, ← add_div]
    exact div_self hS.ne'
  · rcases Fin.eq_self_or_eq_succAbove v i with rfl | ⟨j, rfl⟩
    · exact le_refl _
    · rw [cubePoint, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (x j).2.2 hS.le

theorem region_pos (n : ℕ) (v : Fin (n+1)) (y : Region n v) : 0 < y.val v := by
  obtain ⟨h0, h1, h2⟩ := y.property
  by_contra hneg
  have hv : y.val v = 0 := le_antisymm (not_lt.mp hneg) (h0 v)
  have : ∑ j, y.val j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (hv ▸ h2 j) (h0 j)
  rw [h1] at this
  exact one_ne_zero this

/-- The cube coordinates `xⱼ = λ_{v.succAbove j} / λ_v` of a point of the region. -/
def cubeCoordinates (n : ℕ) (v : Fin (n+1)) (y : Region n v) : Fin n → unitInterval :=
  fun j => ⟨y.val (v.succAbove j) / y.val v,
    div_nonneg (y.property.1 _) (region_pos n v y).le,
    (div_le_one (region_pos n v y)).mpr (y.property.2.2 _)⟩

theorem cubeCoordinates_sum (n : ℕ) (v : Fin (n+1)) (y : Region n v) :
    1 + ∑ j, ((cubeCoordinates n v y j : unitInterval) : ℝ) = (y.val v)⁻¹ := by
  have hv := region_pos n v y
  have h1 := y.property.2.1
  rw [Fin.sum_univ_succAbove _ v] at h1
  simp only [cubeCoordinates]
  rw [← Finset.sum_div]
  field_simp
  linarith

/-- The cube parametrization of the distinguished-vertex region. -/
def regionCube (n : ℕ) (v : Fin (n+1)) : (Fin n → unitInterval) ≃ₜ Region n v where
  toFun x := ⟨cubePoint n v x, cubePoint_mem n v x⟩
  invFun y := cubeCoordinates n v y
  left_inv x := by
    funext j
    apply Subtype.ext
    have hS := cube_sum_pos n x
    simp only [cubeCoordinates, cubePoint, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    field_simp
  right_inv y := by
    apply Subtype.ext
    have hv := region_pos n v y
    have hs := cubeCoordinates_sum n v y
    funext i
    rcases Fin.eq_self_or_eq_succAbove v i with rfl | ⟨j, rfl⟩
    · show cubePoint n i (cubeCoordinates n i y) i = y.val i
      rw [cubePoint, Fin.insertNth_apply_same, hs, inv_inv]
    · show cubePoint n v (cubeCoordinates n v y) (v.succAbove j) = y.val (v.succAbove j)
      rw [cubePoint, Fin.insertNth_apply_succAbove, hs]
      simp only [cubeCoordinates]
      field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hsum : Continuous fun x : Fin n → unitInterval => 1 + ∑ j, (x j : ℝ) :=
      continuous_const.add (continuous_finsetSum _ fun j _ =>
        continuous_subtype_val.comp (continuous_apply j))
    rcases Fin.eq_self_or_eq_succAbove v i with rfl | ⟨j, rfl⟩
    · simp only [cubePoint, Fin.insertNth_apply_same]
      exact hsum.inv₀ fun x => (cube_sum_pos n x).ne'
    · simp only [cubePoint, Fin.insertNth_apply_succAbove]
      exact (continuous_subtype_val.comp (continuous_apply j)).div hsum
        fun x => (cube_sum_pos n x).ne'
  continuous_invFun := by
    refine continuous_pi fun j => Continuous.subtype_mk ?_ _
    exact ((continuous_apply _).comp continuous_subtype_val).div
      ((continuous_apply v).comp continuous_subtype_val) fun y => (region_pos n v y).ne'

theorem regionCube_distinguished (n : ℕ) (v : Fin (n+1)) (x : Fin n → unitInterval) :
    (regionCube n v x).val v = (1+∑ j, (x j : ℝ))⁻¹ := by
  show cubePoint n v x v = _
  rw [cubePoint, Fin.insertNth_apply_same]

theorem regionCube_other (n : ℕ) (v : Fin (n+1)) (x : Fin n → unitInterval) (j : Fin n) :
    (regionCube n v x).val (v.succAbove j) = (x j : ℝ)/(1+∑ k, (x k : ℝ)) := by
  show cubePoint n v x (v.succAbove j) = _
  rw [cubePoint, Fin.insertNth_apply_succAbove]

end PolyhedralCellSubdivision

end
