/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph
import Lib.Geometry.Complex.Affine.ConstantAction

/-! # Constant affine maps of period families -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uV uW uF uG
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W}
variable {G : Type uG} [Group G] [MulAction G B]
variable (D : ConstantAffineAction a V G)

def constantAffineHomeomorph (g : G) : (B × V) ≃ₜ (B × V) where
  toFun p := (g • p.1,D.linear g p.2 + D.shift g)
  invFun p := (g⁻¹ • p.1,(D.linear g).symm (p.2-D.shift g))
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  continuous_toFun := ((D.baseHomeomorph g).continuous.comp continuous_fst).prodMk
    (((D.linear g).continuous.comp continuous_snd).add continuous_const)
  continuous_invFun := ((D.baseHomeomorph g).symm.continuous.comp continuous_fst).prodMk
    ((D.linear g).symm.continuous.comp (continuous_snd.sub continuous_const))

variable (P : HolomorphicPeriodFamily F a R)
variable (hP : ∀ g : G, Covariant P P (fun b => g • b) (D.linear g).toContinuousLinearMap)
theorem constantAffine_constant_section (g : G) :
    HolomorphicAffineSection (a := a) P (fun b => g • b) (fun _ => D.shift g) :=
  affineSection_constant (V := V) (W := W) (F := F) P (fun b => g • b) (D.base_holomorphic g) (D.shift g)
include hP

theorem constantAffine_biholomorphic (g : G) :
    Bihol (vectorAtlas P).charts (vectorAtlas P).charts (constantAffineHomeomorph D g) := by
  obtain ⟨f, hf, he, _⟩ := affine_biholomorphic P P (D.baseHomeomorph g)
    (D.base_biholomorphic g) (D.linear g) (hP g) (fun _ => D.shift g)
    (constantAffine_constant_section D P g)
  have h : f = constantAffineHomeomorph D g := Homeomorph.ext fun p => he p.1 p.2
  simpa only [h] using hf

theorem constantAffine_holomorphic (g : G) :
    letI := D.action
    Hol (vectorAtlas P).charts (vectorAtlas P).charts (fun p : B × V => g • p) :=
  (constantAffine_biholomorphic D P hP g).1

theorem constantAffine_frame_equation (g : G) (Q Q' : QuotientFrame P) :
    ∃ C : B → F →L[ℂ] F,
      HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] F) (F →L[ℂ] F)) C
        ((Q.domain : Set B) ∩ (fun b => g • b) ⁻¹' Q'.domain) ∧
      ∀ b ∈ (Q.domain : Set B) ∩ (fun b => g • b) ⁻¹' Q'.domain,
        Function.Bijective (C b) ∧
        (∀ w : W, Q'.matrix (g • b) (complexify R R (D.linear g).toContinuousLinearMap w) =
          C b (Q.matrix b w)) ∧
        (∀ x : V, Q'.matrix (g • b) (R.embed (D.linear g x + D.shift g)) =
          C b (Q.matrix b (R.embed x)) + Q'.matrix (g • b) (R.embed (D.shift g))) := by
  obtain ⟨C, hhol, hC⟩ := linear_covariance P P (fun b => g • b)
    (D.base_holomorphic g) (D.linear g).toContinuousLinearMap (hP g) Q Q'
  refine ⟨C, hhol, fun b hb => ⟨?_, hC b hb, ?_⟩⟩
  · let e := frameRealEquiv P Q b hb.1
    let e' := frameRealEquiv P Q' (g • b) hb.2
    have he : (C b : F → F) = fun v => e' (D.linear g (e.symm v)) := by
      funext v
      obtain ⟨x, rfl⟩ := e.surjective v
      rw [ContinuousLinearEquiv.symm_apply_apply]
      change C b (frameRealEquiv P Q b hb.1 x) = frameRealEquiv P Q' (g • b) hb.2 (D.linear g x)
      rw [frameRealEquiv_apply, frameRealEquiv_apply]
      simpa only [complexify_embed, ContinuousLinearEquiv.coe_coe] using (hC b hb (R.embed x)).symm
    rw [he]
    exact e'.bijective.comp ((D.linear g).bijective.comp e.symm.bijective)
  · intro x
    rw [map_add, map_add]
    have hx := hC b hb (R.embed x)
    rw [complexify_embed] at hx
    exact congrArg (fun v => v + Q'.matrix (g • b) (R.embed (D.shift g))) hx
end
end ComplexGeometry
end
