/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder

/-!
# Unused lemmas of the projective line as a collapsed cylinder

Lemmas of `Lib.AlgebraicTopology.SingularHomology.ProjectiveLineCylinder` that nothing uses, moved
here verbatim (receipt: `Center/reports/native/CF2-STAGE6.md`, "Integration review fixes"):

* `circleToTorusOne_comp_torusOneToCircle`: the coordinate of the one-dimensional product torus
  followed by its inclusion is the identity;
* `circleSupNorm_le_one`: the sup norm of a point of the unit circle is at most one;
* `boundaryCircleHomeo_apply`: the radial projection `S¹ ≅ ∂I²` is the boundary circle map;
* `toCircle_surjective`: `ℝ/ℤ → S¹` is surjective.

The second section restores verbatim the declarations of the file as it stood when the
collapse-formula packet was completed, which were later deleted: the Hermitian-coordinate proof
that `ℙ¹` is Hausdorff (`hermitianCoordinates` … `t2Space_line`; the landed instance comes from
`Lib.Geometry.Toric.A2.ProjectiveLineHomology`), the square map as a based square
(`continuous_squareVector`, `squareGenLoop`, `squareMap_chain_eq_squareChain`), and lemmas that
duplicate landed ones (`continuous_mk`, `singularHomologyMap_comp_apply'`,
`contractibleSpace_unitInterval`, `pairConnecting_relativeHomologyClass'`, `abs_two_mul_sub_one`,
`contractibleSpace_square`, `relativeHomologyClass_congr'`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace SingularHomology.ProjectiveLineCylinder
open _root_.SingularChains _root_.SingularMayerVietoris _root_.RelativeSingularHomology

theorem circleToTorusOne_comp_torusOneToCircle :
    circleToTorusOne.comp torusOneToCircle =
      ContinuousMap.id (_root_.PeriodTorusHigherHomology.ProductTorus 1) := by
  ext y i
  rw [Fin.eq_zero i]
  change (1 : ℤ) • y 0 = y 0
  rw [one_zsmul]

theorem circleSupNorm_le_one (s : Circle) : circleSupNorm s ≤ 1 := by
  have hn : Complex.normSq (AddCircle.toCircle s : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  rw [Complex.normSq_apply] at hn
  refine max_le ?_ ?_ <;> rw [abs_le] <;> constructor <;> nlinarith

theorem boundaryCircleHomeo_apply (s : Circle) : boundaryCircleHomeo s = boundaryCircleMap s := rfl

theorem toCircle_surjective : Function.Surjective (AddCircle.toCircle : Circle → _root_.Circle) := by
  intro z
  refine ⟨((z : ℂ).arg / (2 * Real.pi) : ℝ), ?_⟩
  rw [AddCircle.toCircle_apply_mk]
  have : 2 * Real.pi / 1 * ((z : ℂ).arg / (2 * Real.pi)) = (z : ℂ).arg := by
    field_simp
  rw [this]
  exact Circle.exp_arg z

/-! ### Declarations of the projective-line cylinder that were deleted, restored verbatim -/

/-- The continuity of the class of a continuous nonvanishing vector. -/
theorem continuous_mk {X : Type} [TopologicalSpace X] {v : X → Fin 2 → ℂ}
    (hv : Continuous v) (h : ∀ x, v x ≠ 0) :
    Continuous (fun x => Projectivization.mk ℂ (v x) (h x) : X → Line) :=
  (continuous_coinduced_rng (f := Projectivization.mk' ℂ)).comp (hv.subtype_mk h)

theorem continuous_squareVector : Continuous squareVector := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simp only [squareVector, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    fun_prop
  · simp only [squareVector, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop

/-- The square map as a based square at `[1 : 0]`. -/
def squareGenLoop : GenLoop (Fin 2) Line infinityPole :=
  ⟨squareMap, fun x hx => squareMap_boundary x hx⟩

theorem squareMap_chain_eq_squareChain :
    inducedChain squareMap 2 _root_.Hurewicz.DegreeTwo.fundamentalSquareChain =
      _root_.Hurewicz.DegreeTwo.squareChain squareGenLoop := by
  rw [_root_.Hurewicz.DegreeTwo.squareChain, _root_.Hurewicz.DegreeTwo.suspensionOne_toLoop,
    _root_.Hurewicz.DegreeTwo.fundamentalSquareChain, ← LinearMap.comp_apply,
    ← SingularChains.inducedChain_comp]
  rfl

theorem singularHomologyMap_comp_apply' {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) (x : SingularHomology X n) :
    singularHomologyMap g n (singularHomologyMap f n x) = singularHomologyMap (g.comp f) n x := by
  rw [_root_.SingularHomology.singularHomologyMap_comp]
  rfl

instance contractibleSpace_unitInterval : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The connecting map of a pair on the class of a relative cycle. -/
theorem pairConnecting_relativeHomologyClass' {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains X (n + 1)) (hc)
    (z : ModuleHomology.Cycle (singularComplex A) n)
    (hz : inducedChain (subtypeInclusion A) n z.1 = ((singularComplex X).d (n + 1) n).hom c) :
    pairConnecting X A n (relativeHomologyClass A (n + 1) c hc) =
      ModuleHomology.cycleClass (singularComplex A) n z :=
  _root_.SingularHomology.connectingMap_cycleClass (pairSequence_shortExact A) n
    (relativeCycle A (n + 1) c hc) c rfl z hz

theorem abs_two_mul_sub_one (u : unitInterval) : |2 * (u : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [u.2.1, u.2.2]

instance contractibleSpace_square : ContractibleSpace (Fin 2 → unitInterval) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - p.1.1) * (p.2 i).1 + p.1.1 * (1 / 2), ?_⟩
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => by funext i; apply Subtype.ext; simp
      map_one_left := fun x => by funext i; apply Subtype.ext; simp }
  have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := (p.2 i).2.1; have h4 := (p.2 i).2.2
  constructor <;> nlinarith

/-- Two relative cycles differing by a chain of `A` have the same class. -/
theorem relativeHomologyClass_congr' {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c c' : Chains X n} (hc) (hc') (h : c - c' ∈ supportedChainSubmodule A n) :
    relativeHomologyClass A n c hc = relativeHomologyClass A n c' hc' := by
  unfold relativeHomologyClass
  congr 1
  apply Subtype.ext
  show relativeClass A n c = relativeClass A n c'
  exact (Submodule.Quotient.eq _).mpr h

/-- The Hermitian coordinates `(|v₀|², v₀ v̄₁) / ‖v‖²` of a nonzero vector. -/
def hermitianCoordinates (v : Fin 2 → ℂ) : ℝ × ℂ :=
  (Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)),
    v 0 * (starRingEnd ℂ) (v 1) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ))

theorem normSq_add_pos {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < Complex.normSq (v 0) + Complex.normSq (v 1) := by
  by_contra h
  push Not at h
  have h0 := Complex.normSq_nonneg (v 0)
  have h1 := Complex.normSq_nonneg (v 1)
  have a : v 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  have b : v 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
  apply hv
  funext i
  fin_cases i
  · exact a
  · exact b

theorem hermitianCoordinates_smul (v : Fin 2 → ℂ) (c : ℂ) (hc : c ≠ 0) :
    hermitianCoordinates (c • v) = hermitianCoordinates v := by
  have hcn : Complex.normSq c ≠ 0 := by simpa using hc
  simp only [hermitianCoordinates, Pi.smul_apply, smul_eq_mul, map_mul]
  ext
  · simp only
    rw [← mul_add, mul_div_mul_left _ _ hcn]
  · simp only
    rw [← mul_add]
    push_cast
    rw [show c * v 0 * ((starRingEnd ℂ) c * (starRingEnd ℂ) (v 1)) =
      (c * (starRingEnd ℂ) c) * (v 0 * (starRingEnd ℂ) (v 1)) by ring, Complex.mul_conj]
    have : (Complex.normSq c : ℂ) ≠ 0 := by exact_mod_cast hcn
    rw [mul_div_mul_left _ _ this]

/-- The Hermitian coordinates of a point of `ℙ¹`. -/
def lineCoordinates : Line → ℝ × ℂ :=
  Projectivization.lift (fun v => hermitianCoordinates v.1) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
    exact hermitianCoordinates_smul b t (by rintro rfl; exact ha (by simp)))

theorem lineCoordinates_mk (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    lineCoordinates (Projectivization.mk ℂ v hv) = hermitianCoordinates v := rfl

theorem continuous_lineCoordinates : Continuous lineCoordinates := by
  refine continuous_coinduced_dom.mpr ?_
  change Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => hermitianCoordinates v.1
  have c0 : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have c1 : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => v.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have n0 := Complex.continuous_normSq.comp c0
  have n1 := Complex.continuous_normSq.comp c1
  have hN : Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} =>
      Complex.normSq (v.1 0) + Complex.normSq (v.1 1) := n0.add n1
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.div n0 hN fun v => (normSq_add_pos v.2).ne'
  · refine Continuous.div (c0.mul (Complex.continuous_conj.comp c1))
      (Complex.continuous_ofReal.comp hN) fun v => ?_
    exact_mod_cast (normSq_add_pos v.2).ne'

theorem lineCoordinates_injective : Function.Injective lineCoordinates := by
  intro x y e
  induction x using Projectivization.ind with | h v hv => ?_
  induction y using Projectivization.ind with | h w hw => ?_
  rw [lineCoordinates_mk, lineCoordinates_mk] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [hermitianCoordinates] at e1 e2
  have hNv := normSq_add_pos hv
  have hNw := normSq_add_pos hw
  rw [mk_eq_mk_iff_minor]
  by_cases hv1 : v 1 = 0
  · -- then `|v₀|² / ‖v‖² = 1`, forcing `w₁ = 0`
    have hv0 : v 0 ≠ 0 := by
      intro h; apply hv; funext i; fin_cases i <;> simp [h, hv1]
    have h1 : Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)) = 1 := by
      rw [hv1, map_zero, add_zero, div_self (by simpa using hv0)]
    rw [h1, eq_div_iff hNw.ne', one_mul] at e1
    have hw1 : w 1 = 0 := by
      have : Complex.normSq (w 1) = 0 := by linarith
      exact Complex.normSq_eq_zero.mp this
    rw [hv1, hw1, mul_zero, zero_mul]
  · have hw1 : w 1 ≠ 0 := by
      intro hw1
      have hw0 : w 0 ≠ 0 := by
        intro h; apply hw; funext i; fin_cases i <;> simp [h, hw1]
      have h1 : Complex.normSq (w 0) / (Complex.normSq (w 0) + Complex.normSq (w 1)) = 1 := by
        rw [hw1, map_zero, add_zero, div_self (by simpa using hw0)]
      rw [h1, div_eq_iff hNv.ne', one_mul] at e1
      have : Complex.normSq (v 1) = 0 := by linarith
      exact hv1 (Complex.normSq_eq_zero.mp this)
    -- the second coordinates divided by `|v₁|² / ‖v‖²` give `v₀ / v₁`
    have hs1 : Complex.normSq (v 1) / (Complex.normSq (v 0) + Complex.normSq (v 1)) =
        Complex.normSq (w 1) / (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
      have a : Complex.normSq (v 1) / (Complex.normSq (v 0) + Complex.normSq (v 1)) =
          1 - Complex.normSq (v 0) / (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
        field_simp; ring
      have b : Complex.normSq (w 1) / (Complex.normSq (w 0) + Complex.normSq (w 1)) =
          1 - Complex.normSq (w 0) / (Complex.normSq (w 0) + Complex.normSq (w 1)) := by
        field_simp; ring
      rw [a, b, e1]
    have hv1n : Complex.normSq (v 1) ≠ 0 := by simpa using hv1
    have hw1n : Complex.normSq (w 1) ≠ 0 := by simpa using hw1
    have hNv' : ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hNv.ne'
    have hNw' : ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hNw.ne'
    have hs1' : ((Complex.normSq (v 1) : ℝ) : ℂ) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ) =
        ((Complex.normSq (w 1) : ℝ) : ℂ) / ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, ← Complex.ofReal_div, hs1]
    have hc1 : ((Complex.normSq (v 1) : ℝ) : ℂ) = v 1 * (starRingEnd ℂ) (v 1) :=
      (Complex.mul_conj (v 1)).symm
    have hc2 : ((Complex.normSq (w 1) : ℝ) : ℂ) = w 1 * (starRingEnd ℂ) (w 1) :=
      (Complex.mul_conj (w 1)).symm
    rw [hc1, hc2] at hs1'
    have hcv : (starRingEnd ℂ) (v 1) ≠ 0 := by simpa using hv1
    have hcw : (starRingEnd ℂ) (w 1) ≠ 0 := by simpa using hw1
    -- `v₀ / v₁ = (second coordinate) / (|v₁|² / ‖v‖²)`
    have key : v 0 / v 1 = w 0 / w 1 := by
      have hv' : v 0 / v 1 = (v 0 * (starRingEnd ℂ) (v 1) /
          ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ)) /
          (v 1 * (starRingEnd ℂ) (v 1) / ((Complex.normSq (v 0) + Complex.normSq (v 1) : ℝ) : ℂ)) := by
        field_simp
      have hw' : w 0 / w 1 = (w 0 * (starRingEnd ℂ) (w 1) /
          ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ)) /
          (w 1 * (starRingEnd ℂ) (w 1) / ((Complex.normSq (w 0) + Complex.normSq (w 1) : ℝ) : ℂ)) := by
        field_simp
      rw [hv', hw', e2, hs1']
    field_simp at key
    linear_combination key

instance t2Space_line : T2Space Line :=
  T2Space.of_injective_continuous lineCoordinates_injective continuous_lineCoordinates

end SingularHomology.ProjectiveLineCylinder

end

#print axioms SingularHomology.ProjectiveLineCylinder.circleToTorusOne_comp_torusOneToCircle
#print axioms SingularHomology.ProjectiveLineCylinder.circleSupNorm_le_one
#print axioms SingularHomology.ProjectiveLineCylinder.boundaryCircleHomeo_apply
#print axioms SingularHomology.ProjectiveLineCylinder.toCircle_surjective
#print axioms SingularHomology.ProjectiveLineCylinder.continuous_mk
#print axioms SingularHomology.ProjectiveLineCylinder.continuous_squareVector
#print axioms SingularHomology.ProjectiveLineCylinder.squareGenLoop
#print axioms SingularHomology.ProjectiveLineCylinder.squareMap_chain_eq_squareChain
#print axioms SingularHomology.ProjectiveLineCylinder.singularHomologyMap_comp_apply'
#print axioms SingularHomology.ProjectiveLineCylinder.contractibleSpace_unitInterval
#print axioms SingularHomology.ProjectiveLineCylinder.pairConnecting_relativeHomologyClass'
#print axioms SingularHomology.ProjectiveLineCylinder.abs_two_mul_sub_one
#print axioms SingularHomology.ProjectiveLineCylinder.contractibleSpace_square
#print axioms SingularHomology.ProjectiveLineCylinder.relativeHomologyClass_congr'
#print axioms SingularHomology.ProjectiveLineCylinder.hermitianCoordinates
#print axioms SingularHomology.ProjectiveLineCylinder.normSq_add_pos
#print axioms SingularHomology.ProjectiveLineCylinder.hermitianCoordinates_smul
#print axioms SingularHomology.ProjectiveLineCylinder.lineCoordinates
#print axioms SingularHomology.ProjectiveLineCylinder.lineCoordinates_mk
#print axioms SingularHomology.ProjectiveLineCylinder.continuous_lineCoordinates
#print axioms SingularHomology.ProjectiveLineCylinder.lineCoordinates_injective
#print axioms SingularHomology.ProjectiveLineCylinder.t2Space_line
