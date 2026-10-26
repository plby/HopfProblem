/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.MeromorphicRoot

/-!
# Unused declarations of `Lib.Geometry.Complex.Surface.MeromorphicRoot`

Moved here verbatim from `Lib/Geometry/Complex/Surface/MeromorphicRoot.lean`: the projection and
evaluation of the canonical local sections of the space of root germs, the identification of a
basic germ set with its base domain, and the local-homeomorphism property of the projection.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uX
section
variable {X : Type uX} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] (a : Atlas ℂ X)
variable (r : ℕ) (f : X → ℂ)

/-- A section of represented germs projects to its parameter. -/
theorem curveRootSection_projection (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) (x : V) :
    curveRootProjection a r f (curveRootSection a r f V hV φ hφ hpf x) = x.val := rfl

/-- A section of represented germs evaluates to its representing lift. -/
theorem curveRootSection_evaluation (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) (x : V) :
    curveRootEvaluation a r f (curveRootSection a r f V hV φ hφ hpf x) = φ x.val := rfl

/-- The projection identifies a basic germ set with its open base domain. -/
def curveRootBasicHomeomorph (V : Set X) (hV : IsOpen V) (φ : X → ℂ)
    (hφ : curveRootNFOn a φ V) (hpf : EqOn (fun x => φ x ^ r) f V) :
    curveRootBasic a r f V φ ≃ₜ V where
  toFun z := ⟨z.val.1,z.property.1⟩
  invFun x := ⟨curveRootSection a r f V hV φ hφ hpf x,x.property,rfl⟩
  left_inv z := by
    rcases z with ⟨⟨x,g⟩,hx,hg⟩
    apply Subtype.ext
    dsimp only [curveRootSection]
    congr 1
    exact Subtype.ext hg.symm
  right_inv _ := rfl
  continuous_toFun := ((curveRootProjection_continuous a r f).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (curveRootSection_continuous a r f V hV φ hφ hpf).subtype_mk _

/-- The projection of the root-germ space is a local homeomorphism. -/
theorem curveRootProjection_isLocalHomeomorph :
    IsLocalHomeomorph (curveRootProjection a r f) := by
  intro z
  letI : Nonempty (CurveRootSpace a r f) := ⟨z⟩
  obtain ⟨V,hV,hx,φ,hg,hφ,hpf⟩ := z.2.property
  let S := curveRootBasic a r f V φ
  have hS := curveRootBasic_isOpen a r f V hV φ hφ hpf
  have hinj := curveRootProjection_injOn_basic a r f V φ
  let e := OpenPartialHomeomorph.ofContinuousOpen
    (hinj.toPartialEquiv (curveRootProjection a r f) S)
    (curveRootProjection_continuous a r f).continuousOn
    (curveRootProjection_isOpenMap a r f) hS
  exact ⟨e,⟨hx,hg⟩,rfl⟩

end
end ComplexGeometry
end
