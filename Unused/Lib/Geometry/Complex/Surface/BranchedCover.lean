/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Surface.BranchedCover
import Unused.Lib.Topology.GermSpace

/-!
# Unused declarations of `Lib.Geometry.Complex.Surface.BranchedCover`

Moved here verbatim from `Lib/Geometry/Complex/Surface/BranchedCover.lean`: the basic germ sets,
continuity of the projection and the canonical local sections of the completed pullback (their
generic versions for an arbitrary germ space are `germBasic`, `germProjection_continuous`,
`germSection`), the projection and evaluation of those sections, the identification of a basic
germ set with its base domain, and continuity of evaluation.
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

/-- The open set of germs represented by a fixed local holomorphic lift. -/
def completedPullbackBasic (V : Set X) (φ : X → Y) : Set (CompletedPullback a b c p f) :=
  {z | z.1 ∈ V ∧ z.2.val = Filter.Germ.ofFun φ}

/-- A holomorphic lift defines an open set of represented germs. -/
theorem completedPullbackBasic_isOpen (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    IsOpen (completedPullbackBasic a b c p f V φ) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨V,hV,φ,hφ,hpf,rfl⟩

/-- The projection of a space of local lift germs is continuous. -/
theorem completedPullbackProjection_continuous : Continuous (completedPullbackProjection a b c p f) := by
  letI := a.charts
  letI := b.charts
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  have ho := completedPullbackBasic_isOpen a b c p f (V ∩ U) (hV.inter hU) φ
    (hφ.mono Set.inter_subset_left) (hpf.mono Set.inter_subset_left)
  have hm : z ∈ completedPullbackBasic a b c p f (V ∩ U) φ := ⟨⟨hx,hz⟩,hg⟩
  exact mem_of_superset (ho.mem_nhds hm) fun w hw => hw.1.2

/-- The germ of a local holomorphic lift defines a section over its open domain. -/
def completedPullbackSection (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) (x : V) :
    CompletedPullback a b c p f :=
  ⟨x.val,⟨Filter.Germ.ofFun φ,V,hV,x.property,φ,rfl,hφ,hpf⟩⟩

/-- Sections of represented germs are continuous for the germ topology. -/
theorem completedPullbackSection_continuous (V : Set X) (hV : IsOpen V) (φ : X → Y)
    (hφ : HolOn a.charts b.charts φ V) (hpf : EqOn (p.map ∘ φ) f V) :
    Continuous (completedPullbackSection a b c p f V hV φ hφ hpf) := by
  apply continuous_generateFrom_iff.mpr
  rintro U ⟨W,hW,ψ,hψ,hpψ,rfl⟩
  exact (hW.inter (liftGerm_equal_isOpen φ ψ)).preimage continuous_subtype_val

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

variable [T2Space X] [T2Space Y] [T2Space Z]
variable [SecondCountableTopology X] [SecondCountableTopology Y] [SecondCountableTopology Z]
variable [ConnectedSpace X] [ConnectedSpace Y] [ConnectedSpace Z]
variable (hf : Hol a.charts c.charts f)
variable (hD : IsClosed (f ⁻¹' p.branchValues)) (hDd : DiscreteTopology (f ⁻¹' p.branchValues))
variable (divides : ∀ x, f x ∈ p.branchValues → ∀ y, p.map y = f x →
  ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ curveMultiplicity a c f x = m ∧
    curveMultiplicity b c p.map y = r ∧ r ∣ m)
include hf hD hDd divides

/-- Distinct lift germs remain distinct points in the completed pullback. -/
theorem completedPullback_distinct_branches (x : X) (g h : LiftGerm a b c p f x)
    (hgh : g.val ≠ h.val) : (⟨x,g⟩ : CompletedPullback a b c p f) ≠ ⟨x,h⟩ := by
  intro he
  exact hgh (congrArg Subtype.val ((Sigma.mk.inj_iff.mp he).2.eq))


end
end ComplexGeometry
end

#print axioms ComplexGeometry.completedPullback_distinct_branches
