/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.TorusExterior
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Surface
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Exceptional normal lines, boundary classes and degree

The numerical data of the divisor `S = Bl₃ℙ²`: the coordinates of the six boundary classes in
the basis `H, E₁, E₂, E₃`, the diagonal intersection matrix `diag(1,-1,-1,-1)`, the canonical class
`-3H + E₁ + E₂ + E₃` with square `6`, the transition function of the exceptional normal line and the
clutching map of degree `-1`, the Jacobians of the blowup chart and of the chart at infinity.

The normal fibres of a holomorphic embedding of `ℙ¹`, line bundles over `ℙ¹` given by their two
affine trivializations (`CPLineClutching`), the clutching loop and its degree, transversality of
curves, the defining properties of the geometric intersection pairing, the fibres of the canonical
bundle and holomorphic divisors of canonical forms are defined here.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

def boundaryClass : Fin 6 → Fin 4 → ℤ :=
  ![![0,1,0,0],![1,-1,-1,0],![0,0,1,0],![1,0,-1,-1],![0,0,0,1],![1,-1,0,-1]]
def intersectionMatrix : Matrix (Fin 4) (Fin 4) ℤ := Matrix.diagonal ![1,-1,-1,-1]
def canonicalClass : Fin 4 → ℤ := ![-3,1,1,1]

theorem canonicalClass_square : canonicalClass ⬝ᵥ (intersectionMatrix *ᵥ canonicalClass) = 6 := by
  simp [canonicalClass, intersectionMatrix, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]

set_option linter.unusedVariables false in
theorem exceptional_normal_transition (a b : ℂ) (hb : b ≠ 0) :
  (blowupTransition (a,b)).1 = b⁻¹ ∧ (blowupTransition (a,b)).2 = b*a := by
  refine ⟨rfl, ?_⟩
  show a * b = b * a
  ring

theorem boundary_intersections (i j : Fin 6) :
  boundaryClass i ⬝ᵥ (intersectionMatrix *ᵥ boundaryClass j) =
  if i=j then -1 else if j=i+1 ∨ i=j+1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

def normalClutching : C(Torus 1,Torus 1) := PeriodTorusHigherHomology.torusMatrixMap ( !![-1])

theorem normalClutching_degree :
  (PeriodTorusHigherHomology.coordinateH1Equiv 1).symm
    (Hmap normalClutching 1 (PeriodTorusHigherHomology.coordinateH1 1 ![1])) = ![-1] := by
  have h : Hmap normalClutching 1 (PeriodTorusHigherHomology.coordinateH1 1 ![1]) =
      PeriodTorusHigherHomology.coordinateH1 1 ![-1] := by
    have := PeriodTorusHigherHomology.coordinateH1_matrix_natural (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) ![1]
    rw [show (!![-1] : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ ![1] = ![-1] by
      ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]] at this
    exact this
  rw [h]
  exact (PeriodTorusHigherHomology.coordinateH1Equiv 1).symm_apply_apply ![-1]

def canonicalDivisorCycle [ModelHypotheses] : H S 2 := -∑ k : Fin 6, boundaryFundamentalClass k

def blowupJacobian (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;b,a]
def infinityJacobian (s q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![-s⁻¹^2,0;-q*s⁻¹^2,s⁻¹]

theorem blowup_canonical_transition (a b : ℂ) : (blowupJacobian a b).det=a := by
  simp [blowupJacobian, Matrix.det_fin_two]

theorem infinity_canonical_transition (s q : ℂ) : (infinityJacobian s q).det= -s⁻¹^3 := by
  simp [infinityJacobian, Matrix.det_fin_two]
  ring

open scoped Manifold ContDiff
abbrev NormalFibre [ModelHypotheses] (c : C(CP 1,S)) (p : CP 1) :=
  TangentSpace 𝓘(ℂ,C2) (c p) ⧸ LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) c p).toLinearMap
instance normalTangentTopology [ModelHypotheses] (c : C(CP 1,S)) :
  TopologicalSpace (Bundle.TotalSpace C2 (fun p : CP 1 => TangentSpace 𝓘(ℂ,C2) (c p))) :=
  TopologicalSpace.induced (fun v => (v.proj,(⟨c v.proj,v.snd⟩ : TangentBundle 𝓘(ℂ,C2) S))) inferInstance
instance normalBundleTopology [ModelHypotheses] (c : C(CP 1,S)) : TopologicalSpace (Bundle.TotalSpace ℂ (NormalFibre c)) :=
  TopologicalSpace.coinduced
    (fun v : Bundle.TotalSpace C2 (fun p : CP 1 => TangentSpace 𝓘(ℂ,C2) (c p)) =>
      (⟨v.proj,Submodule.Quotient.mk v.snd⟩ : Bundle.TotalSpace ℂ (NormalFibre c))) inferInstance
structure CPLineClutching (E : CP 1 → Type) [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] where
  north : ∀ z : ℂ, E (projectiveNorth z) ≃ₗ[ℂ] ℂ
  south : ∀ z : ℂ, E (projectiveSouth z) ≃ₗ[ℂ] ℂ
  continuous_north : Continuous (fun z : ℂ × ℂ => (⟨projectiveNorth z.1,(north z.1).symm z.2⟩ : Bundle.TotalSpace ℂ E))
  continuous_south : Continuous (fun z : ℂ × ℂ => (⟨projectiveSouth z.1,(south z.1).symm z.2⟩ : Bundle.TotalSpace ℂ E))
  continuous_transition : Continuous (fun z : {z : ℂ // z≠0} =>
    south z.1⁻¹ (Eq.mp (congrArg E (projectiveNorthSouth z.1 z.2)) ((north z.1).symm 1)))
def CPLineClutching.transition {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) (z : ℂ) (hz : z≠0) : ℂ :=
  L.south z⁻¹ (Eq.mp (congrArg E (projectiveNorthSouth z hz)) ((L.north z).symm 1))

/-- A cast between equal fibres preserves nonvanishing. -/
theorem eq_mp_ne_zero {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] {p q : CP 1} (h : p = q)
    {x : E p} (hx : x ≠ 0) : Eq.mp (congrArg E h) x ≠ 0 := by
  subst h
  exact hx

/-- The transition function of a clutching does not vanish. -/
theorem CPLineClutching.transition_ne_zero {E : CP 1 → Type} [∀ p, AddCommGroup (E p)]
    [∀ p, Module ℂ (E p)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E)
    (z : ℂ) (hz : z ≠ 0) : L.transition z hz ≠ 0 := by
  unfold CPLineClutching.transition
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  refine eq_mp_ne_zero (projectiveNorthSouth z hz) ?_
  rw [Ne, LinearEquiv.map_eq_zero_iff]
  exact one_ne_zero

/-- The unit circle `{z : ‖z‖ = 1}` as the circle of the sphere. -/
def unitCircleSphere : Circle ≃ₜ {z : ℂ // ‖z‖=1} where
  toFun z := ⟨(z : ℂ), Circle.norm_coe z⟩
  invFun z := ⟨z.1, mem_sphere_zero_iff_norm.2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val (p := fun z : ℂ => z ∈ Metric.sphere 0 1)) _
  continuous_invFun :=
    Continuous.subtype_mk (p := fun z : ℂ => z ∈ Metric.sphere 0 1) continuous_subtype_val _

def unitCircleCoordinates : Torus 1 ≃ₜ {z : ℂ // ‖z‖=1} :=
  (Homeomorph.funUnique (Fin 1) (AddCircle (1:ℝ))).trans
    ((AddCircle.homeomorphCircle one_ne_zero).trans unitCircleSphere)

theorem unitCircleCoordinates_value (t : ℝ) :
  (unitCircleCoordinates (PeriodTorusHigherHomology.coordinateProjection 1 ![t])).1 = Complex.exp (2*Real.pi*t*Complex.I) := by
  simp only [unitCircleCoordinates, Homeomorph.trans_apply, Homeomorph.funUnique_apply]
  show ((AddCircle.homeomorphCircle one_ne_zero
      ((PeriodTorusHigherHomology.coordinateProjection 1 ![t]) default) : Circle) : ℂ) = _
  rw [AddCircle.homeomorphCircle_apply]
  have : (PeriodTorusHigherHomology.coordinateProjection 1 ![t]) default = (t : AddCircle (1:ℝ)) := rfl
  rw [this, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The normalized inverse transition of a clutching on the unit circle. -/
def CPLineClutching.loopValue {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) (t : Torus 1) :
    {z : ℂ // ‖z‖=1} :=
  have hz : (unitCircleCoordinates t).1 ≠ 0 := by
    intro h; have := (unitCircleCoordinates t).2; rw [h, norm_zero] at this; exact zero_ne_one this
  ⟨(L.transition (unitCircleCoordinates t).1 hz)⁻¹ /
      (‖(L.transition (unitCircleCoordinates t).1 hz)⁻¹‖ : ℂ), by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr (inv_ne_zero (L.transition_ne_zero _ hz)))⟩

theorem CPLineClutching.continuous_loopValue {E : CP 1 → Type} [∀ p, AddCommGroup (E p)]
    [∀ p, Module ℂ (E p)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) :
    Continuous L.loopValue := by
  have hz : ∀ t : Torus 1, (unitCircleCoordinates t).1 ≠ 0 := by
    intro t h; have := (unitCircleCoordinates t).2; rw [h, norm_zero] at this; exact zero_ne_one this
  have hT : Continuous fun t : Torus 1 => L.transition (unitCircleCoordinates t).1 (hz t) :=
    L.continuous_transition.comp
      ((continuous_subtype_val.comp unitCircleCoordinates.continuous).subtype_mk hz)
  have hTi : Continuous fun t : Torus 1 => (L.transition (unitCircleCoordinates t).1 (hz t))⁻¹ :=
    hT.inv₀ fun t => L.transition_ne_zero _ (hz t)
  refine Continuous.subtype_mk ?_ _
  refine hTi.div (Complex.continuous_ofReal.comp hTi.norm) fun t => ?_
  rw [Ne, Complex.ofReal_eq_zero, norm_eq_zero]
  exact inv_ne_zero (L.transition_ne_zero _ (hz t))

def CPLineClutching.loop {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) : C(Torus 1,Torus 1) :=
  ⟨fun t => unitCircleCoordinates.symm (L.loopValue t),
    unitCircleCoordinates.symm.continuous.comp L.continuous_loopValue⟩

theorem CPLineClutching.loop_value {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) (t : Torus 1) :
  ∃ hz : (unitCircleCoordinates t).1≠0,
    (unitCircleCoordinates (L.loop t)).1 = (L.transition (unitCircleCoordinates t).1 hz)⁻¹ /
      (‖(L.transition (unitCircleCoordinates t).1 hz)⁻¹‖ : ℂ) := by
  refine ⟨?_, ?_⟩
  · intro h; have := (unitCircleCoordinates t).2; rw [h, norm_zero] at this; exact zero_ne_one this
  · show (unitCircleCoordinates (unitCircleCoordinates.symm (L.loopValue t))).1 = _
    rw [Homeomorph.apply_symm_apply]
    rfl

def CPLineClutching.degree {E : CP 1 → Type} [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] (L : CPLineClutching E) : ℤ :=
  (PeriodTorusHigherHomology.coordinateH1Equiv 1).symm
    (Hmap L.loop 1 (PeriodTorusHigherHomology.coordinateH1 1 ![1])) 0

def CurvesTransverse [ModelHypotheses] (c d : C(CP 1,S)) : Prop :=
  ∀ p q, c p=d q → LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) c p).toLinearMap ⊔
    LinearMap.range (mfderiv 𝓘(ℂ,ℂ) 𝓘(ℂ,C2) d q).toLinearMap = ⊤

abbrev CanonicalFibre [ModelHypotheses] (p : S) := AlternatingMap ℂ (TangentSpace 𝓘(ℂ,C2) p) ℂ (Fin 2)
def surfaceCharacterDifferential [ModelHypotheses] (m : N) (p : S) : TangentSpace 𝓘(ℂ,C2) p →ₗ[ℂ] ℂ :=
  (mfderiv 𝓘(ℂ,C2) 𝓘(ℂ,ℂ) (fun s : S => surfaceCharacter m s.1) p).toLinearMap

def HasCanonicalDivisor [ModelHypotheses] (form : (p : S) → CanonicalFibre p) (D : Fin 6 → ℤ) : Prop :=
  ∀ p : S, ∃ e : OpenPartialHomeomorph S C2, p∈e.source ∧ e∈atlas C2 S ∧
    ∃ (f : C2 → ℂ) (d : Fin 6 → C2 → ℂ), AnalyticOnNhd ℂ f e.target ∧
      (∀ z∈e.target, f z≠0) ∧ (∀ k, AnalyticOnNhd ℂ (d k) e.target) ∧
      (∀ k z, z∈e.target → (d k z=0 ↔ e.symm z∈boundaryCurve k)) ∧
      (∀ k z, z∈e.target → d k z=0 → fderiv ℂ (d k) z≠0) ∧
      (∀ z, z∈e.target → (∀ k, d k z≠0) →
        form (e.symm z) (fun i => mfderiv 𝓘(ℂ,C2) 𝓘(ℂ,C2) e.symm z (Pi.single i 1)) = f z * ∏ k, d k z ^ D k)

end Geometry.Toric.A2
