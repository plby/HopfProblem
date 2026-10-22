/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Interpolating lattice-equivariant maps

Let `Λ ⊆ E` and `L ⊆ F` be full discrete lattices in finite-dimensional real vector spaces and
`d : Λ →+ L`.  A continuous map `f : E → F` with `f (x + l) = f x + d l` descends to the tori,
`equivariantDescend : E ⧸ Λ → F ⧸ L`.  Two such maps with the *same* displacement `d` are joined
by the straight-line homotopy `(1 - s) f₀ + s f₁`, which has displacement `d` at every time and
therefore descends to a homotopy of the induced torus maps (`equalDisplacementHomotopy`); the
same holds after taking the product with the identity of a standard torus
(`equalDisplacementHomotopic_prod`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Set Topology
open scoped BigOperators Matrix ContinuousMap

namespace ContinuousMap
universe u v w
variable {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

set_option linter.unusedVariables false in
/-- A continuous map with lattice displacement `d` induces a continuous map of the tori. -/
def equivariantDescend (Λ : AddSubgroup E) (L : AddSubgroup F)
    [DiscreteTopology Λ] [DiscreteTopology L]
    (hΛ : Submodule.span ℝ (Λ : Set E)=⊤) (hL : Submodule.span ℝ (L : Set F)=⊤) (d : Λ →+ L)
    (f : C(E,F)) (hf : ∀ x (l : Λ), f (x+l.val)=f x+(d l).val) : C(E ⧸ Λ,F ⧸ L) where
  toFun := Quotient.lift (fun x => (QuotientAddGroup.mk (f x) : F ⧸ L)) (by
    intro x y hxy
    obtain ⟨l, rfl⟩ : ∃ l : Λ, y = x + l.val :=
      ⟨⟨-x + y, QuotientAddGroup.leftRel_apply.1 hxy⟩, by simp⟩
    rw [hf]
    exact (QuotientAddGroup.eq_iff_sub_mem.2 (by simp)).symm)
  continuous_toFun :=
    (QuotientAddGroup.continuous_mk.comp f.continuous).quotient_lift _

set_option linter.unusedSectionVars false in
theorem equivariantDescend_mk (Λ : AddSubgroup E) (L : AddSubgroup F)
    [DiscreteTopology Λ] [DiscreteTopology L]
    (hΛ : Submodule.span ℝ (Λ : Set E)=⊤) (hL : Submodule.span ℝ (L : Set F)=⊤) (d : Λ →+ L)
    (f : C(E,F)) (hf : ∀ x (l : Λ), f (x+l.val)=f x+(d l).val) (x : E) :
    equivariantDescend Λ L hΛ hL d f hf (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) :=
  rfl

/-- The straight-line interpolation of two maps with the same lattice displacement descends to a
homotopy of the induced torus maps. -/
def equalDisplacementHomotopy (Λ : AddSubgroup E) (L : AddSubgroup F)
    [DiscreteTopology Λ] [DiscreteTopology L]
    (hΛ : Submodule.span ℝ (Λ : Set E)=⊤) (hL : Submodule.span ℝ (L : Set F)=⊤) (d : Λ →+ L)
    (f₀ f₁ : C(E,F))
    (h₀ : ∀ x (l : Λ), f₀ (x+l.val)=f₀ x+(d l).val)
    (h₁ : ∀ x (l : Λ), f₁ (x+l.val)=f₁ x+(d l).val) :
    (equivariantDescend Λ L hΛ hL d f₀ h₀).Homotopy (equivariantDescend Λ L hΛ hL d f₁ h₁) :=
  let g : unitInterval × E → F := fun sx => (1 - (sx.1:ℝ)) • f₀ sx.2 + (sx.1:ℝ) • f₁ sx.2
  have hg : ∀ (s : unitInterval) x (l : Λ), g (s, x + l.val) = g (s, x) + (d l).val := by
    intro s x l
    simp only [g, h₀, h₁]
    module
  let G : unitInterval × (E ⧸ Λ) → F ⧸ L := fun sq =>
    Quotient.liftOn sq.2 (fun x => (QuotientAddGroup.mk (g (sq.1, x)) : F ⧸ L)) (by
      intro x y hxy
      obtain ⟨l, rfl⟩ : ∃ l : Λ, y = x + l.val :=
        ⟨⟨-x + y, QuotientAddGroup.leftRel_apply.1 hxy⟩, by simp⟩
      rw [hg]
      exact (QuotientAddGroup.eq_iff_sub_mem.2 (by simp)).symm)
  have hgc : Continuous g := by
    simp only [g]
    fun_prop
  { toFun := G
    continuous_toFun := by
      rw [← (IsOpenQuotientMap.id.prodMap
        (QuotientAddGroup.isOpenQuotientMap_mk (N := Λ))).continuous_comp_iff]
      exact QuotientAddGroup.continuous_mk.comp hgc
    map_zero_left := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x => simp [G, g, equivariantDescend_mk]
    map_one_left := by
      intro q
      induction q using QuotientAddGroup.induction_on with
      | H x => simp [G, g, equivariantDescend_mk] }

set_option linter.unusedSectionVars false in
theorem equalDisplacementHomotopy_mk (Λ : AddSubgroup E) (L : AddSubgroup F)
    [DiscreteTopology Λ] [DiscreteTopology L]
    (hΛ : Submodule.span ℝ (Λ : Set E)=⊤) (hL : Submodule.span ℝ (L : Set F)=⊤) (d : Λ →+ L)
    (f₀ f₁ : C(E,F))
    (h₀ : ∀ x (l : Λ), f₀ (x+l.val)=f₀ x+(d l).val)
    (h₁ : ∀ x (l : Λ), f₁ (x+l.val)=f₁ x+(d l).val) (s : unitInterval) (x : E) :
    equalDisplacementHomotopy Λ L hΛ hL d f₀ f₁ h₀ h₁ (s,QuotientAddGroup.mk x) =
      QuotientAddGroup.mk ((1-(s:ℝ)) • f₀ x+(s:ℝ) • f₁ x) :=
  rfl

set_option linter.unusedSectionVars false in
/-- The product of the descended maps with the identity of a standard torus are homotopic. -/
theorem equalDisplacementHomotopic_prod (k : ℕ)
    (Λ : AddSubgroup E) (L : AddSubgroup F)
    [DiscreteTopology Λ] [DiscreteTopology L]
    (hΛ : Submodule.span ℝ (Λ : Set E)=⊤) (hL : Submodule.span ℝ (L : Set F)=⊤) (d : Λ →+ L)
    (f₀ f₁ : C(E,F))
    (h₀ : ∀ x (l : Λ), f₀ (x+l.val)=f₀ x+(d l).val)
    (h₁ : ∀ x (l : Λ), f₁ (x+l.val)=f₁ x+(d l).val) :
    ((equivariantDescend Λ L hΛ hL d f₀ h₀).prodMap
        (ContinuousMap.id (Fin k → AddCircle (1:ℝ)))).Homotopic
      ((equivariantDescend Λ L hΛ hL d f₁ h₁).prodMap
        (ContinuousMap.id (Fin k → AddCircle (1:ℝ)))) := by
  let H := equalDisplacementHomotopy Λ L hΛ hL d f₀ f₁ h₀ h₁
  exact ⟨{ toFun := fun st => (H (st.1, st.2.1), st.2.2)
           continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
             (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
           map_zero_left := fun x => by simp [H]; rfl
           map_one_left := fun x => by simp [H]; rfl }⟩

end ContinuousMap
