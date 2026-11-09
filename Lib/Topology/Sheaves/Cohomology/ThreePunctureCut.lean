/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.SurfaceTop
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Lib.Topology.Sheaves.Cohomology.CutCellModels

/-!
# The cut of a three-punctured sphere

A three-puncture cut of a space `X` with open subset `U` consists of two closed triangular faces
and a closed perimeter circle in `X`: the faces cover `X`, meet exactly along the circle, have
open interiors, and restrict on their perimeters to the circle (the first face through the
reflection of the perimeter, the second directly).  The three deleted points of `X ∖ U` are the
images of the three vertices.  The three edges of the circle are its arcs, and each arc has a
crossing path from the centre of the first face through the midpoint of the arc to the centre of
the second face.

Three distinct points `q₀, q₁, q₂` of the round sphere `S² ⊂ ℝ³` are not collinear, because a
line meets the sphere in at most two points.  So `n = (q₁ - q₀) × (q₂ - q₀)` is nonzero and the
centroid `g` of the three points lies strictly inside the ball.  The two pyramids over the flat
triangle `q₀q₁q₂` with apexes `g ± n`, parametrized by
`x ↦ ∑ xᵢ qᵢ ± (minᵢ xᵢ) n` on the barycentric triangle, form the boundary of a convex body with
`g` in its interior; the radial projection from `g` carries it homeomorphically onto the sphere.
It sends the perimeter of the flat triangle onto the circle cut out by the plane of the three
points, and the two pyramids onto the two closed caps.  Transporting along a homeomorphism
`X ≃ S²` gives the cut of `X` with the three given points deleted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-! ## The smallest barycentric coordinate -/

/-- The smallest of three real coordinates. -/
def cutMin (x : Fin 3 → ℝ) : ℝ :=
  min (min (x 0) (x 1)) (x 2)

theorem cutMin_le (x : Fin 3 → ℝ) (i : Fin 3) : cutMin x ≤ x i := by
  fin_cases i
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem le_cutMin {x : Fin 3 → ℝ} {a : ℝ} (h : ∀ i, a ≤ x i) : a ≤ cutMin x :=
  le_min (le_min (h 0) (h 1)) (h 2)

theorem exists_cutMin_eq (x : Fin 3 → ℝ) : ∃ i, cutMin x = x i := by
  unfold cutMin
  rcases min_choice (min (x 0) (x 1)) (x 2) with h | h <;> rw [h]
  · rcases min_choice (x 0) (x 1) with h' | h' <;> rw [h']
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem continuous_cutMin : Continuous cutMin := by
  unfold cutMin
  fun_prop

/-- The smallest coordinate commutes with a nonnegative affine change of all coordinates. -/
theorem cutMin_affine (a l : ℝ) (hl : 0 ≤ l) (y : Fin 3 → ℝ) :
    cutMin (fun i => a + l * y i) = a + l * cutMin y := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_cutMin_eq y
    rw [hi]
    exact cutMin_le _ i
  · apply le_cutMin
    intro i
    have := mul_le_mul_of_nonneg_left (cutMin_le y i) hl
    linarith

theorem cutMin_comp_neg (x : Fin 3 → ℝ) : cutMin (fun i => x (-i)) = cutMin x := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := exists_cutMin_eq x
    rw [hi]
    simpa using cutMin_le (fun i => x (-i)) (-i)
  · exact le_cutMin fun i => cutMin_le x (-i)

theorem cutMin_nonneg (x : CutDisc) : 0 ≤ cutMin x.val :=
  le_cutMin x.property.1

theorem cutMin_eq_zero_of_circle (z : CutCircle) : cutMin z.val.val = 0 := by
  obtain ⟨i, hi⟩ := z.property
  exact le_antisymm ((cutMin_le _ i).trans_eq hi) (cutMin_nonneg _)

theorem cutMin_pos_iff (x : Fin 3 → ℝ) : 0 < cutMin x ↔ ∀ i, 0 < x i := by
  constructor
  · intro h i
    exact h.trans_le (cutMin_le x i)
  · intro h
    obtain ⟨i, hi⟩ := exists_cutMin_eq x
    rw [hi]
    exact h i

/-! ## Rays from an interior point of the round sphere -/

/-- The positive parameter at which the ray `t ↦ g + t • w` meets the unit sphere. -/
def cutRayParam (g w : Fin 3 → ℝ) : ℝ :=
  (-(g ⬝ᵥ w) + √((g ⬝ᵥ w) ^ 2 + (w ⬝ᵥ w) * (1 - g ⬝ᵥ g))) / (w ⬝ᵥ w)

/-- The radial projection from `g` onto the unit sphere. -/
def cutRay (g y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  g + cutRayParam g (y - g) • (y - g)

theorem dotProduct_self_nonneg' (w : Fin 3 → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem dotProduct_self_pos {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
  lt_of_le_of_ne (dotProduct_self_nonneg' w) (Ne.symm ((dotProduct_self_eq_zero).not.mpr hw))

theorem dot_add_smul_self (g w : Fin 3 → ℝ) (t : ℝ) :
    (g + t • w) ⬝ᵥ (g + t • w) = g ⬝ᵥ g + 2 * t * (g ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm w g]
  ring

/-- The ray from a point inside the ball meets the sphere at the positive parameter
`cutRayParam`. -/
theorem cutRayParam_spec {g w : Fin 3 → ℝ} (hg : g ⬝ᵥ g < 1) (hw : w ≠ 0) :
    0 < cutRayParam g w ∧
      (g + cutRayParam g w • w) ⬝ᵥ (g + cutRayParam g w • w) = 1 := by
  have hA := dotProduct_self_pos hw
  set b := g ⬝ᵥ w
  set A := w ⬝ᵥ w
  have hrad : 0 ≤ b ^ 2 + A * (1 - g ⬝ᵥ g) := by nlinarith
  set D := √(b ^ 2 + A * (1 - g ⬝ᵥ g)) with hD
  have hD2 : D ^ 2 = b ^ 2 + A * (1 - g ⬝ᵥ g) := Real.sq_sqrt hrad
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hbD : b < D := by
    by_cases hb : b < 0
    · linarith
    · have hb' : 0 ≤ b := not_lt.mp hb
      nlinarith
  have hsA : cutRayParam g w * A = -b + D := div_mul_cancel₀ _ hA.ne'
  refine ⟨div_pos (by linarith) hA, ?_⟩
  rw [dot_add_smul_self]
  set s := cutRayParam g w
  have key : A * (g ⬝ᵥ g + 2 * s * b + s ^ 2 * A - 1) = 0 := by
    linear_combination (s * A + 2 * b + D - b) * hsA + hD2
  have := (mul_eq_zero.mp key).resolve_left hA.ne'
  linarith

/-- A positive parameter at which the ray from a point inside the ball meets the sphere is
`cutRayParam`. -/
theorem cutRayParam_unique {g w : Fin 3 → ℝ} (hg : g ⬝ᵥ g < 1) (hw : w ≠ 0) {t : ℝ}
    (ht : 0 < t) (h : (g + t • w) ⬝ᵥ (g + t • w) = 1) : t = cutRayParam g w := by
  obtain ⟨hs, hs1⟩ := cutRayParam_spec hg hw
  have hA := dotProduct_self_pos hw
  set s := cutRayParam g w
  rw [dot_add_smul_self] at h hs1
  have h1 : 0 < t * (w ⬝ᵥ w) + 2 * (g ⬝ᵥ w) := by
    have : t * (t * (w ⬝ᵥ w) + 2 * (g ⬝ᵥ w)) = 1 - g ⬝ᵥ g := by linarith
    have hpos : 0 < t * (t * (w ⬝ᵥ w) + 2 * (g ⬝ᵥ w)) := by linarith
    exact pos_of_mul_pos_right hpos ht.le
  have hprod : (t - s) * ((t * (w ⬝ᵥ w) + 2 * (g ⬝ᵥ w)) + s * (w ⬝ᵥ w)) = 0 := by
    linear_combination h - hs1
  have hne : (t * (w ⬝ᵥ w) + 2 * (g ⬝ᵥ w)) + s * (w ⬝ᵥ w) ≠ 0 := by
    have := mul_pos hs hA
    linarith
  linarith [(mul_eq_zero.mp hprod).resolve_right hne]

/-- A point of the sphere on the ray from `g` through `y` is the radial projection of `y`. -/
theorem cutRay_eq {g y z : Fin 3 → ℝ} (hg : g ⬝ᵥ g < 1) (hy : y ≠ g) (hz : z ⬝ᵥ z = 1)
    {t : ℝ} (ht : 0 < t) (h : z = g + t • (y - g)) : cutRay g y = z := by
  have hw : y - g ≠ 0 := sub_ne_zero.mpr hy
  have := cutRayParam_unique hg hw ht (h ▸ hz)
  rw [h, cutRay, ← this]

theorem cutRay_sphere {g y : Fin 3 → ℝ} (hg : g ⬝ᵥ g < 1) (hy : y ≠ g) :
    cutRay g y ⬝ᵥ cutRay g y = 1 :=
  (cutRayParam_spec hg (sub_ne_zero.mpr hy)).2

theorem cutRay_sub {g y : Fin 3 → ℝ} : cutRay g y - g = cutRayParam g (y - g) • (y - g) := by
  simp [cutRay]

/-! ## Three distinct points of the round sphere -/

section ThreePoints

variable (q : Fin 3 → Fin 3 → ℝ)

/-- The centroid of three points. -/
def cutCentroid : Fin 3 → ℝ :=
  (1 / 3 : ℝ) • (q 0 + q 1 + q 2)

/-- The normal `(q₁ - q₀) × (q₂ - q₀)` of the plane through three points. -/
def cutNormal : Fin 3 → ℝ :=
  (q 1 - q 0) ⨯₃ (q 2 - q 0)

/-- The point `∑ xᵢ qᵢ + σ (minᵢ xᵢ) n` over the barycentric point `x` of the flat triangle, on
the pyramid with apex direction `σ n`. -/
def cutLift (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x 0 • q 0 + x 1 • q 1 + x 2 • q 2 + (σ * cutMin x) • cutNormal q

/-- The radial projection from the centroid of the pyramid point over `x`. -/
def cutSphereMap (σ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  cutRay (cutCentroid q) (cutLift q σ x)

variable {q}

/-- Cramer's identity for three vectors of `ℝ³`. -/
theorem cut_cramer (u v n w : Fin 3 → ℝ) :
    (u ⬝ᵥ v ⨯₃ n) • w = (w ⬝ᵥ v ⨯₃ n) • u + (w ⬝ᵥ n ⨯₃ u) • v + (w ⬝ᵥ u ⨯₃ v) • n := by
  funext k
  fin_cases k <;>
    simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The coordinates of a combination of `u`, `v` and `n = u × v`, read off by triple products. -/
theorem cut_coeff (u v : Fin 3 → ℝ) (a₁ a₂ b : ℝ) :
    (a₁ • u + a₂ • v + b • (u ⨯₃ v)) ⬝ᵥ v ⨯₃ (u ⨯₃ v) = a₁ * ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) ∧
    (a₁ • u + a₂ • v + b • (u ⨯₃ v)) ⬝ᵥ (u ⨯₃ v) ⨯₃ u = a₂ * ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) ∧
    (a₁ • u + a₂ • v + b • (u ⨯₃ v)) ⬝ᵥ (u ⨯₃ v) = b * ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) := by
  have t₁ : u ⬝ᵥ v ⨯₃ (u ⨯₃ v) = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
    rw [triple_product_permutation, triple_product_permutation]
  have t₂ : v ⬝ᵥ (u ⨯₃ v) ⨯₃ u = (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
    rw [triple_product_permutation]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dot_self_cross, dot_cross_self,
      t₁, t₂] <;> ring

theorem cut_coeff_eq {u v : Fin 3 → ℝ} (hn : u ⨯₃ v ≠ 0) {a₁ a₂ b a₁' a₂' b' : ℝ}
    (h : a₁ • u + a₂ • v + b • (u ⨯₃ v) = a₁' • u + a₂' • v + b' • (u ⨯₃ v)) :
    a₁ = a₁' ∧ a₂ = a₂' ∧ b = b' := by
  have hT := (dotProduct_self_pos hn).ne'
  obtain ⟨h₁, h₂, h₃⟩ := cut_coeff u v a₁ a₂ b
  obtain ⟨h₁', h₂', h₃'⟩ := cut_coeff u v a₁' a₂' b'
  rw [h] at h₁ h₂ h₃
  exact ⟨mul_right_cancel₀ hT (h₁.symm.trans h₁'), mul_right_cancel₀ hT (h₂.symm.trans h₂'),
    mul_right_cancel₀ hT (h₃.symm.trans h₃')⟩

theorem dot_sub_self_pos {a b : Fin 3 → ℝ} (h : a ≠ b) : 0 < (a - b) ⬝ᵥ (a - b) :=
  dotProduct_self_pos (sub_ne_zero.mpr h)

theorem dot_sub_sub_eq {a b : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    (a - b) ⬝ᵥ (a - b) = 2 - 2 * (a ⬝ᵥ b) := by
  simp only [sub_dotProduct, dotProduct_sub, ha, hb, dotProduct_comm b a]
  ring

variable (hq : ∀ e, q e ⬝ᵥ q e = 1) (hinj : Function.Injective q)
include hq hinj

/-- The centroid of three distinct points of the sphere lies inside the ball. -/
theorem cutCentroid_lt : cutCentroid q ⬝ᵥ cutCentroid q < 1 := by
  have h01 := dot_sub_self_pos (hinj.ne (show (0 : Fin 3) ≠ 1 by decide))
  have h02 := dot_sub_self_pos (hinj.ne (show (0 : Fin 3) ≠ 2 by decide))
  have h12 := dot_sub_self_pos (hinj.ne (show (1 : Fin 3) ≠ 2 by decide))
  rw [dot_sub_sub_eq (hq 0) (hq 1)] at h01
  rw [dot_sub_sub_eq (hq 0) (hq 2)] at h02
  rw [dot_sub_sub_eq (hq 1) (hq 2)] at h12
  have e : cutCentroid q ⬝ᵥ cutCentroid q =
      (1 / 9) * (3 + 2 * (q 0 ⬝ᵥ q 1 + q 0 ⬝ᵥ q 2 + q 1 ⬝ᵥ q 2)) := by
    simp only [cutCentroid, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add,
      smul_eq_mul, hq, dotProduct_comm (q 1) (q 0), dotProduct_comm (q 2) (q 0),
      dotProduct_comm (q 2) (q 1)]
    ring
  rw [e]
  linarith

/-- Three distinct points of the sphere are not collinear. -/
theorem cutNormal_ne_zero : cutNormal q ≠ 0 := by
  rw [cutNormal, Ne, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff]
  intro s t hst
  have hA := dot_sub_self_pos (hinj.ne (show (1 : Fin 3) ≠ 0 by decide))
  have hB := dot_sub_self_pos (hinj.ne (show (2 : Fin 3) ≠ 0 by decide))
  have hC := dot_sub_self_pos (hinj.ne (show (1 : Fin 3) ≠ 2 by decide))
  have h0 := congrArg (fun w => q 0 ⬝ᵥ w) hst
  have h1 := congrArg (fun w => (q 1 - q 0) ⬝ᵥ w) hst
  have h2 := congrArg (fun w => (q 2 - q 0) ⬝ᵥ w) hst
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h0 h1 h2
  have hu : q 0 ⬝ᵥ (q 1 - q 0) = -((q 1 - q 0) ⬝ᵥ (q 1 - q 0)) / 2 := by
    rw [dot_sub_sub_eq (hq 1) (hq 0)]
    simp only [dotProduct_sub, hq, dotProduct_comm (q 1) (q 0)]
    ring
  have hv : q 0 ⬝ᵥ (q 2 - q 0) = -((q 2 - q 0) ⬝ᵥ (q 2 - q 0)) / 2 := by
    rw [dot_sub_sub_eq (hq 2) (hq 0)]
    simp only [dotProduct_sub, hq, dotProduct_comm (q 2) (q 0)]
    ring
  have hC' : (q 1 - q 2) ⬝ᵥ (q 1 - q 2) = (q 1 - q 0) ⬝ᵥ (q 1 - q 0) -
      2 * ((q 1 - q 0) ⬝ᵥ (q 2 - q 0)) + (q 2 - q 0) ⬝ᵥ (q 2 - q 0) := by
    have : q 1 - q 2 = (q 1 - q 0) - (q 2 - q 0) := by abel
    rw [this]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (q 2) (q 1),
      dotProduct_comm (q 1) (q 0), dotProduct_comm (q 2) (q 0)]
    ring
  rw [hu, hv] at h0
  set A := (q 1 - q 0) ⬝ᵥ (q 1 - q 0)
  set B := (q 2 - q 0) ⬝ᵥ (q 2 - q 0)
  set c := (q 1 - q 0) ⬝ᵥ (q 2 - q 0)
  rw [dotProduct_comm (q 2 - q 0) (q 1 - q 0)] at h2
  have e₁ : s * A + t * B = 0 := by linarith
  by_cases ht : t = 0
  · subst ht
    have : s * A = 0 := by linarith
    exact ⟨(mul_eq_zero.mp this).resolve_right hA.ne', rfl⟩
  · exfalso
    have hBc : B = c := by
      have : t * (B - c) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left ht]
    have hs : s = 0 := by
      have : s * (A - c) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right (by linarith)
    subst hs
    have : t * B = 0 := by linarith
    exact ht ((mul_eq_zero.mp this).resolve_right hB.ne')

omit hq hinj in
/-- The pyramid point over `x`, seen from the centroid. -/
theorem cutLift_sub (σ : ℝ) {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    cutLift q σ x - cutCentroid q = (x 1 - 1 / 3) • (q 1 - q 0) + (x 2 - 1 / 3) • (q 2 - q 0) +
      (σ * cutMin x) • ((q 1 - q 0) ⨯₃ (q 2 - q 0)) := by
  funext k
  simp only [cutLift, cutCentroid, cutNormal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (q 0 k) * hx

/-- No pyramid point is the centroid. -/
theorem cutLift_ne {σ : ℝ} (hσ : σ ≠ 0) {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    cutLift q σ x ≠ cutCentroid q := by
  intro h
  have h' := cutLift_sub (q := q) σ hx
  rw [h, sub_self] at h'
  have := cut_coeff_eq (cutNormal_ne_zero hq hinj)
    (a₁ := 0) (a₂ := 0) (b := 0) (a₁' := x 1 - 1 / 3) (a₂' := x 2 - 1 / 3)
    (b' := σ * cutMin x) (by rw [← h']; simp)
  obtain ⟨e₁, e₂, e₃⟩ := this
  have hm : cutMin x = 0 := by
    rcases mul_eq_zero.mp e₃.symm with h | h
    · exact absurd h hσ
    · exact h
  have h0 : x 0 = 1 / 3 := by linarith
  have h1 : x 1 = 1 / 3 := by linarith
  have h2 : x 2 = 1 / 3 := by linarith
  have : cutMin x = 1 / 3 := by simp [cutMin, h0, h1, h2]
  linarith

/-- Two pyramid points with the same radial projection agree; they lie on the same pyramid unless
they lie on the common perimeter. -/
theorem cutSphereMap_eq {σ σ' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1)
    {x x' : Fin 3 → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx : x 0 + x 1 + x 2 = 1)
    (hx0' : ∀ i, 0 ≤ x' i) (hx' : x' 0 + x' 1 + x' 2 = 1)
    (h : cutSphereMap q σ x = cutSphereMap q σ' x') :
    x = x' ∧ (σ = σ' ∨ cutMin x = 0) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0' : σ' ≠ 0 := by rcases hσ' with rfl | rfl <;> norm_num
  have hg := cutCentroid_lt hq hinj
  have hw := sub_ne_zero.mpr (cutLift_ne hq hinj hσ0 hx)
  have hw' := sub_ne_zero.mpr (cutLift_ne hq hinj hσ0' hx')
  obtain ⟨hs, -⟩ := cutRayParam_spec hg hw
  obtain ⟨hs', -⟩ := cutRayParam_spec hg hw'
  set s := cutRayParam (cutCentroid q) (cutLift q σ x - cutCentroid q)
  set s' := cutRayParam (cutCentroid q) (cutLift q σ' x' - cutCentroid q)
  have hsw : s • (cutLift q σ x - cutCentroid q) = s' • (cutLift q σ' x' - cutCentroid q) := by
    have := congrArg (· - cutCentroid q) h
    simpa only [cutSphereMap, cutRay, add_sub_cancel_left] using this
  set l := s' / s with hl
  have hl0 : 0 < l := div_pos hs' hs
  have hww : cutLift q σ x - cutCentroid q = l • (cutLift q σ' x' - cutCentroid q) := by
    rw [hl, div_eq_mul_inv, mul_comm, mul_smul, ← hsw, smul_smul, inv_mul_cancel₀ hs.ne',
      one_smul]
  rw [cutLift_sub σ hx, cutLift_sub σ' hx'] at hww
  have hww' : (x 1 - 1 / 3) • (q 1 - q 0) + (x 2 - 1 / 3) • (q 2 - q 0) +
      (σ * cutMin x) • ((q 1 - q 0) ⨯₃ (q 2 - q 0)) =
      (l * (x' 1 - 1 / 3)) • (q 1 - q 0) + (l * (x' 2 - 1 / 3)) • (q 2 - q 0) +
      (l * (σ' * cutMin x')) • ((q 1 - q 0) ⨯₃ (q 2 - q 0)) := by
    rw [hww]
    simp only [smul_add, smul_smul]
  obtain ⟨e₁, e₂, e₃⟩ := cut_coeff_eq (cutNormal_ne_zero hq hinj) hww'
  have hxl : x = fun i => (1 / 3 - l / 3) + l * x' i := by
    funext i
    fin_cases i
    · show x 0 = 1 / 3 - l / 3 + l * x' 0
      linear_combination hx - e₁ - e₂ - l * hx'
    · show x 1 = 1 / 3 - l / 3 + l * x' 1
      linear_combination e₁
    · show x 2 = 1 / 3 - l / 3 + l * x' 2
      linear_combination e₂
  have hm : cutMin x = (1 / 3 - l / 3) + l * cutMin x' := by
    rw [hxl]
    exact cutMin_affine _ _ hl0.le _
  have hm0 := le_cutMin hx0
  have hm0' := le_cutMin hx0'
  have hl1 : l = 1 ∧ (σ = σ' ∨ cutMin x = 0) := by
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · exact ⟨by nlinarith, Or.inl rfl⟩
    · have h0 : cutMin x = 0 := by nlinarith
      exact ⟨by nlinarith, Or.inr h0⟩
    · have h0 : cutMin x = 0 := by nlinarith
      exact ⟨by nlinarith, Or.inr h0⟩
    · exact ⟨by nlinarith, Or.inl rfl⟩
  refine ⟨?_, hl1.2⟩
  rw [hxl, hl1.1]
  funext i
  ring

omit hq hinj in
/-- The height of a projected pyramid point above the plane of the three points. -/
theorem cutSphereMap_normal (σ : ℝ) {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    (cutSphereMap q σ x - cutCentroid q) ⬝ᵥ cutNormal q =
      cutRayParam (cutCentroid q) (cutLift q σ x - cutCentroid q) * (σ * cutMin x) *
        (cutNormal q ⬝ᵥ cutNormal q) := by
  rw [cutSphereMap, cutRay_sub, smul_dotProduct, cutLift_sub σ hx, cutNormal,
    (cut_coeff _ _ _ _ _).2.2, smul_eq_mul]
  ring

/-- Every point of the sphere is the radial projection of a pyramid point. -/
theorem exists_cutSphereMap {z : Fin 3 → ℝ} (hz : z ⬝ᵥ z = 1) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 = 1 ∧
      cutSphereMap q σ x = z := by
  have hg := cutCentroid_lt hq hinj
  set g := cutCentroid q
  set u := q 1 - q 0
  set v := q 2 - q 0
  set n := u ⨯₃ v with hn_def
  have hn : n ≠ 0 := cutNormal_ne_zero hq hinj
  have hT := dotProduct_self_pos hn
  set T := n ⬝ᵥ n
  set w := z - g
  have hzg : z ≠ g := by
    rintro rfl
    linarith
  have hw : w ≠ 0 := sub_ne_zero.mpr hzg
  set a₁ := w ⬝ᵥ v ⨯₃ n / T
  set a₂ := w ⬝ᵥ n ⨯₃ u / T
  set b := w ⬝ᵥ n / T
  have hdec : w = a₁ • u + a₂ • v + b • n := by
    have hc := cut_cramer u v n w
    have hTu : u ⬝ᵥ v ⨯₃ n = T := by
      rw [triple_product_permutation, triple_product_permutation]
    rw [hTu] at hc
    have : w = T⁻¹ • (T • w) := by rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    rw [this, hc]
    simp only [smul_add, smul_smul, a₁, a₂, b, div_eq_inv_mul]
    rfl
  set a : Fin 3 → ℝ := ![-(a₁ + a₂), a₁, a₂]
  have ha_sum : a 0 + a 1 + a 2 = 0 := by simp [a]
  have hma : cutMin a ≤ 0 := by
    have := cutMin_le a 0
    have := cutMin_le a 1
    have := cutMin_le a 2
    linarith
  have hpos : 0 < |b| - cutMin a := by
    by_contra hle'
    have hle : |b| - cutMin a ≤ 0 := not_lt.mp hle'
    have hb : |b| = 0 := le_antisymm (by linarith) (abs_nonneg b)
    have hm : cutMin a = 0 := le_antisymm hma (by linarith [abs_nonneg b])
    have h0 := cutMin_le a 0
    have h1 := cutMin_le a 1
    have h2 := cutMin_le a 2
    rw [hm] at h0 h1 h2
    have ha0 : a 0 = -(a₁ + a₂) := rfl
    have ha1 : a 1 = a₁ := rfl
    have ha2 : a 2 = a₂ := rfl
    rw [ha0] at h0
    rw [ha1] at h1
    rw [ha2] at h2
    have e1 : a₁ = 0 := by linarith
    have e2 : a₂ = 0 := by linarith
    apply hw
    rw [hdec, e1, e2, abs_eq_zero.mp hb]
    simp
  set μ := (1 / 3) / (|b| - cutMin a)
  have hμ : 0 < μ := div_pos (by norm_num) hpos
  have hμ' : μ * (|b| - cutMin a) = 1 / 3 := div_mul_cancel₀ _ hpos.ne'
  set x : Fin 3 → ℝ := fun i => 1 / 3 + μ * a i
  have hxm : cutMin x = μ * |b| := by
    rw [show x = fun i => 1 / 3 + μ * a i from rfl, cutMin_affine _ _ hμ.le]
    linarith
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i
    have := cutMin_le x i
    rw [hxm] at this
    have := mul_nonneg hμ.le (abs_nonneg b)
    linarith
  have hx1 : x 0 + x 1 + x 2 = 1 := by
    simp only [x]
    linear_combination μ * ha_sum
  set σ : ℝ := if 0 ≤ b then 1 else -1
  have hσb : σ * |b| = b := by
    by_cases hb : 0 ≤ b
    · simp [σ, hb, abs_of_nonneg hb]
    · simp [σ, hb, abs_of_neg (not_le.mp hb)]
  refine ⟨σ, by by_cases hb : 0 ≤ b <;> simp [σ, hb], x, hx0, hx1, ?_⟩
  have hσ0 : σ ≠ 0 := by by_cases hb : 0 ≤ b <;> simp [σ, hb]
  have hx1' : x 1 - 1 / 3 = μ * a₁ := by
    show 1 / 3 + μ * a 1 - 1 / 3 = μ * a₁
    rw [show a 1 = a₁ from rfl]
    ring
  have hx2' : x 2 - 1 / 3 = μ * a₂ := by
    show 1 / 3 + μ * a 2 - 1 / 3 = μ * a₂
    rw [show a 2 = a₂ from rfl]
    ring
  have hlift : cutLift q σ x - g = μ • w := by
    rw [cutLift_sub σ hx1, hxm, hx1', hx2', show σ * (μ * |b|) = μ * b by
      rw [mul_left_comm, hσb], hdec]
    simp only [smul_add, smul_smul]
    rfl
  apply cutRay_eq hg (cutLift_ne hq hinj hσ0 hx1) hz (inv_pos.mpr hμ)
  rw [hlift, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul, add_sub_cancel]

end ThreePoints

/-! ## The cut -/

/-- A cut of `X` along a circle through the three points of `X ∖ U`: two closed triangular faces
covering `X` and meeting exactly in the perimeter circle `seam`, with open interiors; the first
face restricts on its perimeter to the circle through the reflection of the perimeter, the
second directly, and the three deleted points are the images of the vertices. -/
structure ThreePunctureCut (X : TopCat.{0}) (U : Opens X) where
  puncture : Fin 3 → X
  puncture_injective : Function.Injective puncture
  complement : ∀ x : X, x ∉ U ↔ ∃ e : Fin 3, x = puncture e
  face : Fin 2 → C(CutDisc, X)
  seam : C(CutCircle, X)
  face_closedEmbedding : ∀ i, Topology.IsClosedEmbedding (face i)
  seam_closedEmbedding : Topology.IsClosedEmbedding seam
  face_boundary : ∀ (i : Fin 2) (z : CutCircle),
    face i (cutBoundaryInclusion z) = seam (if i = 0 then cutReflection z else z)
  face_cover : ∀ x : X, ∃ (i : Fin 2) (z : CutDisc), face i z = x
  face_intersection : Set.range (face 0) ∩ Set.range (face 1) = Set.range seam
  face_interior_open : ∀ i, IsOpen ((face i) '' (cutDiscInterior : Set CutDisc))
  puncture_eq : ∀ e, puncture e = seam (cutVertex e)

/-! ### Elementary facts on the triangle -/

/-- The reflection of the perimeter is an involution. -/
theorem cutReflection_cutReflection (z : CutCircle) : cutReflection (cutReflection z) = z := by
  apply Subtype.ext; apply Subtype.ext; funext i
  simp [cutReflection_value]

theorem cutRadial_zero (z : CutCircle) : cutRadial z 0 = cutDiscCentre := by
  apply Subtype.ext; funext i
  simp [cutRadial, cutDiscCentre]

theorem cutRadial_one (z : CutCircle) : cutRadial z 1 = cutBoundaryInclusion z := by
  apply Subtype.ext; funext i
  simp [cutRadial, cutBoundaryInclusion]

theorem cutRadial_value (z : CutCircle) (t : unitInterval) (k : Fin 3) :
    (cutRadial z t).val k = (1 - (t : ℝ)) / 3 + (t : ℝ) * z.val.val k :=
  rfl

theorem cutBoundaryInclusion_value (z : CutCircle) : cutBoundaryInclusion z = z.val :=
  rfl

/-- A point of the triangle with a coordinate at least one is a vertex. -/
theorem cutDisc_eq_vertex {x : CutDisc} {k : Fin 3} (h : 1 ≤ x.val k) :
    x = cutBoundaryInclusion (cutVertex k) := by
  have hs := x.property.2
  rw [Fin.sum_univ_three] at hs
  have h0 := x.property.1
  apply Subtype.ext; funext j
  change x.val j = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) j
  fin_cases k <;> simp at h <;> fin_cases j <;> simp <;>
    linarith [h0 0, h0 1, h0 2]

theorem cutDisc_coord_le_one (x : CutDisc) (k : Fin 3) : x.val k ≤ 1 := by
  have hs := x.property.2
  rw [Fin.sum_univ_three] at hs
  have h0 := x.property.1
  fin_cases k <;> simp <;> linarith [h0 0, h0 1, h0 2]

theorem cutVertex_coord (e : Fin 3) : (cutVertex e).val.val e = 1 := by
  simp [cutVertex]

theorem cutReflection_vertex_coord (e : Fin 3) : (cutReflection (cutVertex e)).val.val (-e) = 1 := by
  rw [cutReflection_value, neg_neg, cutVertex_coord]

/-- A radial point towards a perimeter point with all coordinates below one has all coordinates
below one. -/
theorem cutRadial_lt_one {z : CutCircle} (hz : ∀ k, z.val.val k < 1) (t : unitInterval)
    (k : Fin 3) : (cutRadial z t).val k < 1 := by
  rw [cutRadial_value]
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  have hk := hz k
  by_cases ht : (t : ℝ) < 1
  · have : (t : ℝ) * z.val.val k ≤ t := by nlinarith
    linarith
  · have ht1 : (t : ℝ) = 1 := le_antisymm h1 (not_lt.mp ht)
    rw [ht1]
    linarith

/-- The radial points before the perimeter lie in the open triangle. -/
theorem cutRadial_pos (z : CutCircle) {t : unitInterval} (ht : (t : ℝ) < 1) (k : Fin 3) :
    0 < (cutRadial z t).val k := by
  rw [cutRadial_value]
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have := z.val.property.1 k
  have : 0 < (1 - (t : ℝ)) / 3 := by linarith
  positivity

/-- The midpoint of the edge from vertex `e` to vertex `e + 1`. -/
theorem cutArc_half_value (e k : Fin 3) :
    (cutArc e ⟨1 / 2, by norm_num⟩).val.val k =
      (if k = e then 1 / 2 else 0) + (if k = e + 1 then 1 / 2 else 0) := by
  by_cases h1 : k = e <;> by_cases h2 : k = e + 1 <;> simp [cutArc, h1, h2] <;> norm_num

theorem cutArc_half_lt_one (e k : Fin 3) : (cutArc e ⟨1 / 2, by norm_num⟩).val.val k < 1 := by
  rw [cutArc_half_value]
  have : k = e → k ≠ e + 1 := by
    rintro rfl; fin_cases k <;> decide
  split_ifs <;> simp_all <;> norm_num

theorem cutReflection_lt_one {z : CutCircle} (hz : ∀ k, z.val.val k < 1) (k : Fin 3) :
    (cutReflection z).val.val k < 1 := by
  rw [cutReflection_value]
  exact hz _

namespace ThreePunctureCut

variable {X : TopCat.{0}} {U : Opens X} (D : ThreePunctureCut X U)

theorem face_injective (i : Fin 2) : Function.Injective (D.face i) :=
  (D.face_closedEmbedding i).injective

theorem seam_injective : Function.Injective D.seam :=
  D.seam_closedEmbedding.injective

/-- Each point of the circle is the image of a perimeter point of each face. -/
theorem seam_eq_face (i : Fin 2) (z : CutCircle) :
    D.seam z = D.face i (cutBoundaryInclusion (if i = 0 then cutReflection z else z)) := by
  rw [D.face_boundary]
  split_ifs <;> simp [cutReflection_cutReflection]

/-- A point of the circle lies in `U` exactly when it is not a vertex. -/
theorem seam_mem_iff (z : CutCircle) : D.seam z ∈ U ↔ ∀ e, z ≠ cutVertex e := by
  constructor
  · rintro h e rfl
    exact (D.complement _).mpr ⟨e, (D.puncture_eq e).symm⟩ h
  · intro h
    by_contra hn
    obtain ⟨e, he⟩ := (D.complement _).mp hn
    exact h e (D.seam_injective (he.trans (D.puncture_eq e)))

/-- A point of a face lies in `U` exactly when all its barycentric coordinates are below one,
that is, when it is not a vertex. -/
theorem face_mem_iff (i : Fin 2) (x : CutDisc) : D.face i x ∈ U ↔ ∀ k, x.val k < 1 := by
  constructor
  · intro h k
    by_contra hk
    have hx := cutDisc_eq_vertex (not_lt.mp hk)
    rw [hx, D.face_boundary] at h
    refine (D.complement _).mpr ?_ h
    split_ifs
    · refine ⟨-k, ?_⟩
      rw [D.puncture_eq]
      congr 1
      apply Subtype.ext; apply Subtype.ext; funext j
      simp [cutReflection_value, cutVertex, Pi.single_apply, neg_eq_iff_eq_neg]
    · exact ⟨k, (D.puncture_eq k).symm⟩
  · intro h
    by_contra hn
    obtain ⟨e, he⟩ := (D.complement _).mp hn
    rw [D.puncture_eq, D.seam_eq_face i] at he
    have hx := D.face_injective i he
    split_ifs at hx
    · have := h (-e)
      rw [hx, cutBoundaryInclusion_value, cutReflection_vertex_coord] at this
      exact lt_irrefl _ this
    · have := h e
      rw [hx, cutBoundaryInclusion_value, cutVertex_coord] at this
      exact lt_irrefl _ this

/-- The centre of a face, a point of `U`. -/
def faceCentre (U : Opens X) (D : ThreePunctureCut X U) (i : Fin 2) : U :=
  ⟨D.face i cutDiscCentre, (D.face_mem_iff i _).mpr fun k => by norm_num [cutDiscCentre]⟩

/-- The arc of the circle from vertex `e` to vertex `e + 1`. -/
def arc (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) : C(CutInterval, X) :=
  D.seam.comp (cutArc e)

/-- The deleted points. -/
def punctureFinset (U : Opens X) (D : ThreePunctureCut X U) : Finset X := by
  classical
  exact Finset.univ.image D.puncture

theorem mem_open_iff (U : Opens X) (D : ThreePunctureCut X U) (x : X) :
    x ∈ U ↔ x ∉ D.punctureFinset U := by
  classical
  rw [punctureFinset]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  constructor
  · rintro hx e rfl
    exact (D.complement _).mpr ⟨e, rfl⟩ hx
  · intro h
    by_contra hn
    obtain ⟨e, he⟩ := (D.complement _).mp hn
    exact h e he.symm

/-- The midpoint of arc `e`, a point of `U`. -/
def arcMid (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) : U :=
  ⟨D.arc U e ⟨1 / 2, by norm_num⟩, (D.seam_mem_iff _).mpr fun f h => by
    have := cutArc_half_lt_one e f
    rw [h, cutVertex_coord] at this
    exact lt_irrefl _ this⟩

/-- The radial segment in the first face from its centre to the midpoint of arc `e`. -/
def halfCrossing₀ (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) :
    Path (D.faceCentre U 0) (D.arcMid U e) where
  toFun t := ⟨D.face 0 (cutRadial (cutReflection (cutArc e ⟨1 / 2, by norm_num⟩)) t),
    (D.face_mem_iff 0 _).mpr (cutRadial_lt_one (cutReflection_lt_one (cutArc_half_lt_one e)) t)⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    simp only [cutRadial_zero]
    rfl
  target' := by
    apply Subtype.ext
    simp only [cutRadial_one]
    rw [D.face_boundary]
    simp only [cutReflection_cutReflection]
    rfl

/-- The radial segment in the second face from the midpoint of arc `e` to its centre. -/
def halfCrossing₁ (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) :
    Path (D.arcMid U e) (D.faceCentre U 1) where
  toFun t := ⟨D.face 1 (cutRadial (cutArc e ⟨1 / 2, by norm_num⟩) (unitInterval.symm t)),
    (D.face_mem_iff 1 _).mpr (cutRadial_lt_one (cutArc_half_lt_one e) _)⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    simp only [unitInterval.symm_zero,
      cutRadial_one]
    rw [D.face_boundary]
    simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
    rfl
  target' := by
    apply Subtype.ext
    simp only [unitInterval.symm_one,
      cutRadial_zero]
    rfl

end ThreePunctureCut

/-- The arcs cover the circle. -/
theorem cutArc_union {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) :
    (⋃ e : Fin 3, Set.range (D.arc U e)) = Set.range D.seam := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨e, rfl⟩, t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := z.property
    have hs := z.val.property.2
    rw [Fin.sum_univ_three] at hs
    have h0 := z.val.property.1
    refine Set.mem_iUnion.mpr ⟨k + 1, ⟨z.val.val (k + 2), h0 _, ?_⟩, ?_⟩
    · fin_cases k <;> simp at hk ⊢ <;> linarith [h0 0, h0 1, h0 2]
    · change D.seam (cutArc (k + 1) _) = D.seam z
      congr 1
      apply Subtype.ext; apply Subtype.ext; funext j
      simp only [cutArc]
      fin_cases k <;> fin_cases j <;> simp at hk ⊢ <;> linarith [h0 0, h0 1, h0 2]

/-- The open arcs are disjoint. -/
theorem cutArc_interior_disjoint {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (e f : Fin 3) (h : e ≠ f) :
    Disjoint ((D.arc U e) '' (cutIntervalInterior : Set CutInterval))
      ((D.arc U f) '' (cutIntervalInterior : Set CutInterval)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', heq⟩
  have heq' := congrArg (fun z : CutCircle => z.val.val) (D.seam_injective heq)
  obtain ⟨ht0, ht1⟩ := ht'
  obtain ⟨hs0, hs1⟩ := ht
  have hc := fun k => congrFun heq' k
  simp only [cutArc] at hc
  fin_cases e <;> fin_cases f <;> simp at h <;>
    first
    | (have := hc 0; simp at this; linarith)
    | (have := hc 1; simp at this; linarith)
    | (have := hc 2; simp at this; linarith)

/-- The crossing of arc `e`: the radial segment from the centre of the first face to the midpoint
of the arc, followed by the radial segment from there to the centre of the second face. -/
def cutCrossing {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3) :
    Path (D.faceCentre U 0) (D.faceCentre U 1) :=
  (D.halfCrossing₀ U e).trans (D.halfCrossing₁ U e)

/-- The crossing of an arc passes through its midpoint. -/
theorem cutCrossing_midpoint {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U)
    (e : Fin 3) :
    ((cutCrossing U D e ⟨1/2, by norm_num⟩ : U) : X) =
      D.arc U e ⟨1/2, by norm_num⟩ := by
  rw [cutCrossing, Path.trans_apply, dif_pos (by norm_num)]
  have : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := by
    apply Subtype.ext; norm_num
  simp only [this, Path.target]
  rfl

/-- The two halves of a crossing. -/
theorem cutCrossing_halves {X : TopCat.{0}} (U : Opens X) (D : ThreePunctureCut X U) (e : Fin 3)
    (t : unitInterval) :
    ((cutCrossing U D e ⟨(t : ℝ) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ : U) : X) =
      D.face 0 (cutRadial (cutReflection (cutArc e ⟨1/2, by norm_num⟩)) t) ∧
    ((cutCrossing U D e ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ : U) : X) =
      D.face 1 (cutRadial (cutArc e ⟨1/2, by norm_num⟩)
        ⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩) := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  constructor
  · rw [cutCrossing, Path.trans_apply, dif_pos (by change (t : ℝ) / 2 ≤ 1 / 2; linarith)]
    have : (⟨2 * ((t : ℝ) / 2), by constructor <;> linarith⟩ : unitInterval) = t := by
      apply Subtype.ext; change 2 * ((t : ℝ) / 2) = t; ring
    simp only [this]
    rfl
  · rw [cutCrossing, Path.trans_apply]
    split_ifs with h
    · have ht : (t : ℝ) = 0 := by
        have : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := h
        linarith
      have : (⟨2 * (((t : ℝ) + 1) / 2), by constructor <;> linarith⟩ : unitInterval) = 1 := by
        apply Subtype.ext; change 2 * (((t : ℝ) + 1) / 2) = 1; rw [ht]; ring
      simp only [this, Path.target]
      have h1' : (⟨1 - (t : ℝ), by constructor <;> linarith⟩ : unitInterval) = 1 := by
        apply Subtype.ext; change 1 - (t : ℝ) = 1; rw [ht]; ring
      rw [h1', cutRadial_one, D.face_boundary]
      simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
      rfl
    · have : (⟨2 * (((t : ℝ) + 1) / 2) - 1, by constructor <;> linarith⟩ : unitInterval) = t := by
        apply Subtype.ext; change 2 * (((t : ℝ) + 1) / 2) - 1 = t; ring
      simp only [this]
      rfl

/-! ## The cut of a round sphere through three of its points -/

/-- The closed barycentric triangle is compact. -/
instance cutDisc_compactSpace : CompactSpace CutDisc :=
  stdSimplex.instCompactSpace_coe (𝕜 := ℝ) (ι := Fin 3)

theorem toLp_mem_sphere_iff (v : Fin 3 → ℝ) :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v ⬝ᵥ v = 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
    simp
  constructor
  · intro h1
    rw [← h, h1, one_pow]
  · intro h1
    rw [h1] at h
    have := norm_nonneg (WithLp.toLp 2 v)
    nlinarith

theorem continuous_dotProduct' {Z : Type*} [TopologicalSpace Z] {f g : Z → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z => f z ⬝ᵥ g z := by
  simp only [dotProduct]
  fun_prop

/-- The radial projection from an interior point is continuous along a map avoiding it. -/
theorem continuous_cutRay {Z : Type*} [TopologicalSpace Z] {g : Fin 3 → ℝ} {f : Z → Fin 3 → ℝ}
    (hf : Continuous f) (hfg : ∀ z, f z ≠ g) : Continuous fun z => cutRay g (f z) := by
  have hw : Continuous fun z => f z - g := hf.sub continuous_const
  have hd : Continuous fun z => (f z - g) ⬝ᵥ (f z - g) := continuous_dotProduct' hw hw
  have hb : Continuous fun z => g ⬝ᵥ (f z - g) := continuous_dotProduct' continuous_const hw
  have hpar : Continuous fun z => cutRayParam g (f z - g) := by
    unfold cutRayParam
    refine Continuous.div ?_ hd fun z => (dotProduct_self_pos (sub_ne_zero.mpr (hfg z))).ne'
    exact hb.neg.add (Real.continuous_sqrt.comp ((hb.pow 2).add (hd.mul continuous_const)))
  exact continuous_const.add (hpar.smul hw)

section SphereCut

variable {q : Fin 3 → Fin 3 → ℝ} (hq : ∀ e, q e ⬝ᵥ q e = 1) (hinj : Function.Injective q)

omit hinj in
theorem continuous_cutLift (σ : ℝ) : Continuous (cutLift q σ) := by
  unfold cutLift
  have := continuous_cutMin
  fun_prop

/-- The vector of the point of face `i` over `x`: the first face is the lower pyramid, read
through the reflection `x ↦ x ∘ (k ↦ -k)` of the triangle, and the second face the upper
pyramid. -/
def cutFaceVector (q : Fin 3 → Fin 3 → ℝ) (i : Fin 2) (x : CutDisc) : Fin 3 → ℝ :=
  if i = 0 then cutSphereMap q (-1) (fun k => x.val (-k)) else cutSphereMap q 1 x.val

theorem cutDisc_sum (x : CutDisc) : x.val 0 + x.val 1 + x.val 2 = 1 := by
  rw [← Fin.sum_univ_three]; exact x.property.2

theorem cutDisc_neg_sum (x : CutDisc) : x.val (-0) + x.val (-1) + x.val (-2) = 1 := by
  have := cutDisc_sum x
  simp only [neg_zero]
  have h1 : (-1 : Fin 3) = 2 := by decide
  have h2 : (-2 : Fin 3) = 1 := by decide
  rw [h1, h2]
  linarith

include hq hinj in
theorem cutFaceVector_sphere (i : Fin 2) (x : CutDisc) :
    cutFaceVector q i x ⬝ᵥ cutFaceVector q i x = 1 := by
  unfold cutFaceVector cutSphereMap
  split_ifs
  · exact cutRay_sphere (cutCentroid_lt hq hinj)
      (cutLift_ne hq hinj (by norm_num) (cutDisc_neg_sum x))
  · exact cutRay_sphere (cutCentroid_lt hq hinj) (cutLift_ne hq hinj (by norm_num) (cutDisc_sum x))

include hq hinj in
theorem continuous_cutFaceVector (i : Fin 2) : Continuous (cutFaceVector q i) := by
  unfold cutFaceVector cutSphereMap
  split_ifs
  · refine continuous_cutRay ?_ fun x => cutLift_ne hq hinj (by norm_num) (cutDisc_neg_sum x)
    exact (continuous_cutLift (-1)).comp (continuous_pi fun k =>
      (continuous_apply (-k)).comp continuous_subtype_val)
  · exact continuous_cutRay ((continuous_cutLift 1).comp continuous_subtype_val)
      fun x => cutLift_ne hq hinj (by norm_num) (cutDisc_sum x)

/-- Face `i` of the cut of the round sphere through the three points `q`. -/
def cutSphereFace (i : Fin 2) : C(CutDisc, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun x => ⟨WithLp.toLp 2 (cutFaceVector q i x),
      (toLp_mem_sphere_iff _).mpr (cutFaceVector_sphere hq hinj i x)⟩,
    ((PiLp.continuous_toLp 2 _).comp (continuous_cutFaceVector hq hinj i)).subtype_mk _⟩

theorem cutSphereFace_eq_iff (i : Fin 2) (x : CutDisc)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    cutSphereFace hq hinj i x = z ↔ cutFaceVector q i x = WithLp.ofLp z.val := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Subtype.ext
    change WithLp.toLp 2 (cutFaceVector q i x) = z.val
    rw [h, WithLp.toLp_ofLp]

theorem cutSphereFace_injective (i : Fin 2) : Function.Injective (cutSphereFace hq hinj i) := by
  intro x y hxy
  have hv : cutFaceVector q i x = cutFaceVector q i y := by
    have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp z.val) hxy
    simpa [cutSphereFace] using this
  unfold cutFaceVector at hv
  split_ifs at hv
  · obtain ⟨h, -⟩ := cutSphereMap_eq hq hinj (Or.inr rfl) (Or.inr rfl)
      (fun k => x.property.1 _) (cutDisc_neg_sum x) (fun k => y.property.1 _) (cutDisc_neg_sum y) hv
    apply Subtype.ext; funext k
    simpa using congrFun h (-k)
  · obtain ⟨h, -⟩ := cutSphereMap_eq hq hinj (Or.inl rfl) (Or.inl rfl)
      x.property.1 (cutDisc_sum x) y.property.1 (cutDisc_sum y) hv
    exact Subtype.ext h

/-- The point of the triangle with reflected coordinates. -/
def cutDiscReflect (x : CutDisc) : CutDisc :=
  ⟨fun k => x.val (-k), fun _ => x.property.1 _,
    (Fintype.sum_equiv (Equiv.neg (Fin 3)) _ _ (fun _ => rfl)).trans x.property.2⟩

theorem cutDiscReflect_cutDiscReflect (x : CutDisc) : cutDiscReflect (cutDiscReflect x) = x := by
  apply Subtype.ext; funext k; simp [cutDiscReflect]

omit hinj in
theorem cutLift_of_min_zero (σ σ' : ℝ) {x : Fin 3 → ℝ} (hx : cutMin x = 0) :
    cutLift q σ x = cutLift q σ' x := by
  simp [cutLift, hx]

/-- The two faces agree along the perimeter, the first through the reflection. -/
theorem cutFaceVector_boundary (z : CutCircle) :
    cutFaceVector q 0 (cutBoundaryInclusion z) =
      cutFaceVector q 1 (cutBoundaryInclusion (cutReflection z)) := by
  rw [cutFaceVector, cutFaceVector, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
  unfold cutSphereMap
  congr 1
  exact cutLift_of_min_zero _ _ (by rw [cutMin_comp_neg]; exact cutMin_eq_zero_of_circle z)

/-- Every point of the sphere lies on a face. -/
theorem exists_cutSphereFace (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (i : Fin 2) (x : CutDisc), cutSphereFace hq hinj i x = z := by
  have hz : WithLp.ofLp z.val ⬝ᵥ WithLp.ofLp z.val = 1 := by
    rw [← toLp_mem_sphere_iff, WithLp.toLp_ofLp]; exact z.property
  obtain ⟨σ, hσ, x, hx0, hx1, hxz⟩ := exists_cutSphereMap hq hinj hz
  have hxD : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := ⟨hx0, by rw [Fin.sum_univ_three]; exact hx1⟩
  rcases hσ with rfl | rfl
  · refine ⟨1, ⟨x, hxD⟩, (cutSphereFace_eq_iff hq hinj _ _ _).mpr ?_⟩
    simpa [cutFaceVector] using hxz
  · refine ⟨0, cutDiscReflect ⟨x, hxD⟩, (cutSphereFace_eq_iff hq hinj _ _ _).mpr ?_⟩
    simp only [cutFaceVector, cutDiscReflect, neg_neg]
    exact hxz

/-- The faces of the sphere meet exactly along the perimeter. -/
theorem cutSphereFace_inter {x y : CutDisc} (h : cutSphereFace hq hinj 0 x = cutSphereFace hq hinj 1 y) :
    ∃ z : CutCircle, cutBoundaryInclusion z = y := by
  have hv : cutFaceVector q 0 x = cutFaceVector q 1 y := by
    have := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      WithLp.ofLp z.val) h
    simpa [cutSphereFace] using this
  rw [cutFaceVector, cutFaceVector, if_pos rfl, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at hv
  obtain ⟨hxy, hm⟩ := cutSphereMap_eq hq hinj (Or.inr rfl) (Or.inl rfl)
    (fun k => x.property.1 _) (cutDisc_neg_sum x) y.property.1 (cutDisc_sum y) hv
  have hm0 : cutMin y.val = 0 := by
    rcases hm with h | h
    · norm_num at h
    · rw [← hxy]; exact h
  obtain ⟨k, hk⟩ := exists_cutMin_eq y.val
  exact ⟨⟨y, k, hk ▸ hm0⟩, rfl⟩

/-- The interior of a face of the sphere is an open half of the sphere. -/
theorem cutSphereFace_interior (i : Fin 2) :
    (cutSphereFace hq hinj i) '' (cutDiscInterior : Set CutDisc) =
      {z | 0 < (if i = 0 then -1 else 1) *
        ((WithLp.ofLp z.val - cutCentroid q) ⬝ᵥ cutNormal q)} := by
  have hg := cutCentroid_lt hq hinj
  have hT := dotProduct_self_pos (cutNormal_ne_zero hq hinj)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hpos : 0 < cutMin x.val := (cutMin_pos_iff _).mpr hx
    change 0 < _ * ((cutFaceVector q i x - cutCentroid q) ⬝ᵥ cutNormal q)
    unfold cutFaceVector
    split_ifs with hi
    · rw [cutSphereMap_normal (-1) (cutDisc_neg_sum x), cutMin_comp_neg]
      obtain ⟨hs, -⟩ := cutRayParam_spec hg (sub_ne_zero.mpr
        (cutLift_ne (σ := -1) (x := fun k => x.val (-k)) hq hinj (by norm_num) (cutDisc_neg_sum x)))
      have := mul_pos (mul_pos hs hpos) hT
      nlinarith
    · rw [cutSphereMap_normal 1 (cutDisc_sum x)]
      obtain ⟨hs, -⟩ := cutRayParam_spec hg (sub_ne_zero.mpr
        (cutLift_ne (σ := 1) hq hinj (by norm_num) (cutDisc_sum x)))
      have := mul_pos (mul_pos hs hpos) hT
      nlinarith
  · intro hz
    obtain ⟨j, x, rfl⟩ := exists_cutSphereFace hq hinj z
    change 0 < _ * ((cutFaceVector q j x - cutCentroid q) ⬝ᵥ cutNormal q) at hz
    have hm0 := cutMin_nonneg x
    have hint : 0 < cutMin x.val → x ∈ (cutDiscInterior : Set CutDisc) := fun h =>
      (cutMin_pos_iff _).mp h
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hj with rfl | rfl
    · rw [cutFaceVector, if_pos rfl, cutSphereMap_normal (-1) (cutDisc_neg_sum x),
        cutMin_comp_neg] at hz
      obtain ⟨hs, -⟩ := cutRayParam_spec hg (sub_ne_zero.mpr
        (cutLift_ne (σ := -1) (x := fun k => x.val (-k)) hq hinj (by norm_num) (cutDisc_neg_sum x)))
      rcases hi with rfl | rfl
      · rw [if_pos rfl] at hz
        refine ⟨x, hint ?_, rfl⟩
        by_contra hle
        have : cutMin x.val = 0 := le_antisymm (not_lt.mp hle) hm0
        rw [this] at hz
        simp at hz
      · exfalso
        rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)] at hz
        have := mul_nonneg (mul_nonneg hs.le hm0) hT.le
        nlinarith
    · rw [cutFaceVector, if_neg (show (1 : Fin 2) ≠ 0 by decide), cutSphereMap_normal 1 (cutDisc_sum x)] at hz
      obtain ⟨hs, -⟩ := cutRayParam_spec hg (sub_ne_zero.mpr
        (cutLift_ne (σ := 1) hq hinj (by norm_num) (cutDisc_sum x)))
      rcases hi with rfl | rfl
      · exfalso
        rw [if_pos rfl] at hz
        have := mul_nonneg (mul_nonneg hs.le hm0) hT.le
        nlinarith
      · rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)] at hz
        refine ⟨x, hint ?_, rfl⟩
        by_contra hle
        have : cutMin x.val = 0 := le_antisymm (not_lt.mp hle) hm0
        rw [this] at hz
        simp at hz

omit hinj in
theorem cutLift_vertex (σ : ℝ) (e : Fin 3) : cutLift q σ (Pi.single e 1) = q e := by
  have hm : cutMin (Pi.single e (1 : ℝ)) = 0 := by
    fin_cases e <;> simp [cutMin]
  rw [cutLift, hm]
  fin_cases e <;> simp

include hq hinj in
/-- The vertices of the faces are the three points. -/
theorem cutSphereFace_vertex (e : Fin 3) :
    cutFaceVector q 1 (cutBoundaryInclusion (cutVertex e)) = q e := by
  rw [cutFaceVector, if_neg (show (1 : Fin 2) ≠ 0 by decide), cutSphereMap]
  change cutRay (cutCentroid q) (cutLift q 1 (Pi.single e 1)) = q e
  rw [cutLift_vertex]
  have hg := cutCentroid_lt hq hinj
  have hne : q e ≠ cutCentroid q := by
    intro h
    have := hq e
    rw [h] at this
    linarith
  exact cutRay_eq hg hne (hq e) one_pos (by simp)

/-- The two faces of the sphere agree along the perimeter, the first through the reflection. -/
theorem cutSphereFace_boundary (z : CutCircle) :
    cutSphereFace hq hinj 0 (cutBoundaryInclusion z) =
      cutSphereFace hq hinj 1 (cutBoundaryInclusion (cutReflection z)) := by
  apply Subtype.ext
  change WithLp.toLp 2 (cutFaceVector q 0 _) = WithLp.toLp 2 (cutFaceVector q 1 _)
  rw [cutFaceVector_boundary]

end SphereCut

/-- The coordinate vectors of the images on the round sphere of three points of `X`. -/
def cutSpherePoints {X : TopCat.{0}}
    (s : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : Fin 3 → X) :
    Fin 3 → Fin 3 → ℝ :=
  fun e => WithLp.ofLp (s (p e)).val

theorem cutSpherePoints_sphere {X : TopCat.{0}}
    (s : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (p : Fin 3 → X) (e : Fin 3) :
    cutSpherePoints s p e ⬝ᵥ cutSpherePoints s p e = 1 := by
  rw [← toLp_mem_sphere_iff, cutSpherePoints, WithLp.toLp_ofLp]
  exact (s (p e)).property

theorem cutSpherePoints_injective {X : TopCat.{0}}
    (s : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {p : Fin 3 → X}
    (hinj : Function.Injective p) : Function.Injective (cutSpherePoints s p) := by
  intro e f h
  apply hinj
  apply s.injective
  apply Subtype.ext
  have := congrArg (WithLp.toLp 2) h
  simpa [cutSpherePoints] using this

/-- The cut of a space homeomorphic to the round sphere through three distinct points: the
transport of the cut of the sphere along the plane through the images of the points. -/
def puncturedSphereCut (X : TopCat.{0})
    (s : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : Fin 3 → X) (hinj : Function.Injective p)
    (U : Opens X) (hcomp : ∀ x : X, x ∉ U ↔ ∃ i, x = p i) :
    ThreePunctureCut X U where
  puncture := p
  puncture_injective := hinj
  complement := hcomp
  face i := (s.symm : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)).comp
    (cutSphereFace (cutSpherePoints_sphere s p) (cutSpherePoints_injective s hinj) i)
  seam := ((s.symm : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X)).comp
    (cutSphereFace (cutSpherePoints_sphere s p) (cutSpherePoints_injective s hinj) 1)).comp
      cutBoundaryInclusion.hom
  face_closedEmbedding i := s.symm.isClosedEmbedding.comp
    ((cutSphereFace _ _ i).continuous.isClosedEmbedding (cutSphereFace_injective _ _ i))
  seam_closedEmbedding := (s.symm.isClosedEmbedding.comp
    ((cutSphereFace _ _ 1).continuous.isClosedEmbedding (cutSphereFace_injective _ _ 1))).comp
      cutBoundaryInclusion_closedEmbedding
  face_boundary i z := by
    by_cases hi : i = 0
    · subst hi
      simp only [ContinuousMap.comp_apply]
      rw [cutSphereFace_boundary]
      rfl
    · simp only [if_neg hi]
      have : i = 1 := by fin_cases i <;> simp_all
      subst this
      rfl
  face_cover x := by
    obtain ⟨i, y, hy⟩ := exists_cutSphereFace (cutSpherePoints_sphere s p)
      (cutSpherePoints_injective s hinj) (s x)
    refine ⟨i, y, ?_⟩
    simp only [ContinuousMap.comp_apply, hy]
    exact s.symm_apply_apply x
  face_intersection := by
    ext w
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      have h := s.symm.injective (hx.trans hy.symm)
      obtain ⟨z, rfl⟩ := cutSphereFace_inter _ _ h
      exact ⟨z, hy⟩
    · rintro ⟨z, rfl⟩
      refine ⟨⟨cutBoundaryInclusion (cutReflection z), ?_⟩, ⟨cutBoundaryInclusion z, rfl⟩⟩
      simp only [ContinuousMap.comp_apply]
      rw [cutSphereFace_boundary, cutReflection_cutReflection]
  face_interior_open i := by
    rw [ContinuousMap.coe_comp, Set.image_comp, cutSphereFace_interior]
    change IsOpen (s.symm '' _)
    rw [Homeomorph.image_symm]
    refine IsOpen.preimage s.continuous (isOpen_lt continuous_const ?_)
    refine continuous_const.mul (continuous_dotProduct' ?_ continuous_const)
    exact ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).sub continuous_const
  puncture_eq e := by
    change p e = s.symm (cutSphereFace _ _ 1 (cutBoundaryInclusion (cutVertex e)))
    have : cutSphereFace (cutSpherePoints_sphere s p) (cutSpherePoints_injective s hinj) 1
        (cutBoundaryInclusion (cutVertex e)) = s (p e) :=
      (cutSphereFace_eq_iff _ _ _ _ _).mpr
        (cutSphereFace_vertex (cutSpherePoints_sphere s p) (cutSpherePoints_injective s hinj) e)
    rw [this, s.symm_apply_apply]

/-- The deleted points of the cut of the sphere are the given points. -/
theorem puncturedSphereCut_puncture (X : TopCat.{0})
    (s : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (p : Fin 3 → X) (hinj : Function.Injective p)
    (U : Opens X) (hcomp : ∀ x : X, x ∉ U ↔ ∃ i, x = p i) :
    (puncturedSphereCut X s p hinj U hcomp).puncture = p :=
  rfl

end TopCat.Sheaf.OrientedSurface
