/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.Gluing.OpenEmbedding

/-!
# Truncated annular gluing over a Hausdorff base

Two spaces `O`, `C` over a Hausdorff base `B` are glued along open embeddings `e`, `f` of an
overlap compatible with the projections.  When the overlap is the full preimage of open sets
`V_C ⊇ p(O) ∩ …` and `V_O`, with `p(O) ⊆ V_O`, `q(C) ⊆ V_C`, `range e = p⁻¹ V_C` and
`range f = q⁻¹ V_O`, a point of `O` outside the overlap and a point of `C` outside the overlap lie
over different base points; their base images are separated in `B`, and the preimages of disjoint
base neighbourhoods have disjoint traces on the overlap.  The gluing is then Hausdorff and, for
second-countable pieces, second countable.
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace Glue.Annular

variable {B : Type u} [TopologicalSpace B] [T2Space B]
variable {O C U : Type v} [TopologicalSpace O] [TopologicalSpace C] [TopologicalSpace U]

set_option linter.unusedVariables false in
/-- Points outside the overlap are separated by preimages of disjoint base neighbourhoods. -/
theorem separated_by_full_base_fibres (p : O → B) (q : C → B)
    (hp : Continuous p) (hq : Continuous q) (e : U → O) (f : U → C)
    (hmatch : ∀ x, p (e x)=q (f x))
    (VO VC : Set B) (hVO : IsOpen VO) (hVC : IsOpen VC)
    (hrO : Set.range p ⊆ VO) (hrC : Set.range q ⊆ VC)
    (he : Set.range e=p ⁻¹' VC) (hf : Set.range f=q ⁻¹' VO) :
  _root_.Glue.Separated e f := by
  intro x hx y hy
  have hpx : p x ∉ VC := fun h => hx (he ▸ h)
  have hqy : q y ∉ VO := fun h => hy (hf ▸ h)
  have hne : p x ≠ q y := fun h => hqy (h ▸ hrO ⟨x, rfl⟩)
  obtain ⟨W₁, W₂, hW₁, hW₂, hxW, hyW, hW⟩ := t2_separation hne
  refine ⟨p ⁻¹' W₁, hW₁.preimage hp, hxW, q ⁻¹' W₂, hW₂.preimage hq, hyW, fun a ha hb => ?_⟩
  exact Set.disjoint_left.1 hW ha (by rw [hmatch]; exact hb)

/-- The truncated annular gluing is Hausdorff and second countable. -/
theorem separated_truncation_topology [T2Space O] [T2Space C]
    [SecondCountableTopology O] [SecondCountableTopology C]
    (p : O → B) (q : C → B) (hp : Continuous p) (hq : Continuous q)
    (e : U → O) (f : U → C) (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hmatch : ∀ x, p (e x)=q (f x))
    (VO VC : Set B) (hVO : IsOpen VO) (hVC : IsOpen VC)
    (hrO : Set.range p ⊆ VO) (hrC : Set.range q ⊆ VC)
    (heq : Set.range e=p ⁻¹' VC) (hfq : Set.range f=q ⁻¹' VO) :
  T2Space (_root_.Glue e f) ∧ SecondCountableTopology (_root_.Glue e f) :=
  ⟨_root_.Glue.t2Space he hf (separated_by_full_base_fibres p q hp hq e f hmatch VO VC hVO hVC
      hrO hrC heq hfq),
    _root_.Glue.secondCountableTopology he hf⟩

end Glue.Annular
