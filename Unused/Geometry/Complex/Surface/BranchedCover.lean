/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.BranchedCover

/-!
# Unused declarations of `Lib.Geometry.Complex.Surface.BranchedCover`

Moved here verbatim from `Lib/Geometry/Complex/Surface/BranchedCover.lean`: the projection and
evaluation of the canonical local sections of the completed pullback, the identification of a
basic germ set with its base domain, and continuity of evaluation.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX uY uZ uI
section
variable {X : Type uX} [TopologicalSpace X] {Y : Type uY} [TopologicalSpace Y]
variable {Z : Type uZ} [TopologicalSpace Z]
variable (a : Atlas ℂ X) (b : Atlas ℂ Y) (c : Atlas ℂ Z)
variable (p : CurveBranchedCover.{uY,uZ,uI} b c) (f : X → Z)

/-- A section of represented germs projects to its parameter. -/
theorem completedPullbackSection_projection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackProjection a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = x.val := rfl

/-- A section of represented germs evaluates to its representing lift. -/
theorem completedPullbackSection_evaluation (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    completedPullbackEvaluation a b c p f (completedPullbackSection a b c p f V hV φ hφ hpf x) = φ x.val := rfl

/-- The projection identifies a basic germ set with its open base domain. -/
def completedPullbackBasicHomeomorph (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    completedPullbackBasic a b c p f V φ ≃ₜ V where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun x := ⟨completedPullbackSection a b c p f V hV φ hφ hpf x,x.property,rfl⟩
  left_inv z := by
    rcases z with ⟨⟨x,g⟩,hx,hg⟩
    apply Subtype.ext
    dsimp only [completedPullbackSection]
    congr 1
    exact Subtype.ext hg.symm
  right_inv _ := rfl
  continuous_toFun := ((completedPullbackProjection_continuous a b c p f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (completedPullbackSection_continuous a b c p f V hV φ hφ hpf).subtype_mk _

/-- Evaluation of local holomorphic lift germs is continuous. -/
theorem completedPullbackEvaluation_continuous : Continuous (completedPullbackEvaluation a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have hB := completedPullbackBasic_isOpen a b c p f V hV φ hφ hpf
  have hzB : z ∈ completedPullbackBasic a b c p f V φ := ⟨hx,hg⟩
  have hproj : Tendsto (completedPullbackProjection a b c p f) (𝓝 z) (𝓝[V] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(completedPullbackProjection_continuous a b c p f).continuousAt.tendsto,?_⟩
    filter_upwards [hB.mem_nhds hzB] with w hw
    exact hw.1
  have hlim := (hφ.continuousOn z.1 hx).tendsto.comp hproj
  have heval : completedPullbackEvaluation a b c p f z = φ z.1 :=
    completedPullbackEvaluation_germ a b c p f z.1 z.2 φ hg
  change Tendsto (completedPullbackEvaluation a b c p f) (𝓝 z)
    (𝓝 (completedPullbackEvaluation a b c p f z))
  rw [heval]
  apply hlim.congr'
  filter_upwards [hB.mem_nhds hzB] with w hw
  exact (completedPullbackEvaluation_germ a b c p f w.1 w.2 φ hw.2).symm

end
end ComplexGeometry
end
