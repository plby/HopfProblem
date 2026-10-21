/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Topology.Compactness.Paracompact
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.PositivePart

/-!
# The level-preserving corner collar

A level collar of a depth function `ρ` is a homeomorphism `{ρ = 0} × [0, ε) ≅ {ρ < ε}` whose
second coordinate is the depth and which is the identity at depth zero. A first-hit collar of an
inward field on a manifold with corners is the flow of the field from the boundary for a uniform
time, injective, with continuous hit point and hit time on a boundary neighbourhood and a level
collar whose hit point is the boundary point.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-- A level collar of the depth `ρ` of radius `ε`: a homeomorphism of `{ρ = 0} × [0, ε)` with the
sublevel `{ρ < ε}` preserving the depth and restricting to the identity at depth zero. -/
def LevelCollar {X : Type} [TopologicalSpace X] (ρ : C(X,ℝ)) (ε : ℝ) :=
  {e : ({x : X // ρ x=0} × Set.Ico (0:ℝ) ε) ≃ₜ {x : X // ρ x<ε} //
    (∀ w r, ρ (e (w,r)).1 = r.1) ∧ (∀ w (h : (0:ℝ)<ε), (e (w,⟨0,le_rfl,h⟩)).1 = w.1)}
open scoped Manifold ContDiff
set_option linter.unusedVariables false in
/-- The flow of an inward field `V` on the open set `U` from the boundary `{ρ = 0}` of a manifold
with corners for a uniform time, injective and staying in `U`, which is an integral curve of `V`
near every positive time; the hit point and hit time of a point of the sublevel `{ρ < radius}`
reconstruct it, and a level collar of that radius whose hit point is the boundary point. -/
structure FirstHitCollar {n : ℕ} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanQuadrant n) P] [IsManifold (QuadrantModel n) ∞ P]
  (ρ : C(P,ℝ)) (U : Opens P) (V : (p : U) → TangentSpace (QuadrantModel n) p.1) where
  radius : ℝ
  radius_pos : 0<radius
  timeBound : ℝ
  timeBound_pos : 0<timeBound
  flow : C({p : P // ρ p=0} × Set.Icc (0:ℝ) timeBound,P)
  start : ∀ b, flow (b,⟨0,le_rfl,timeBound_pos.le⟩)=b.1
  injective : Function.Injective flow
  stays : ∀ b t, flow (b,t)∈U
  curves : ∀ b t, t∈Set.Ioo 0 timeBound → ∃ (J : Set ℝ) (hJ : IsOpen J), t∈J ∧ J⊆Set.Ioo 0 timeBound ∧
    ∃ (γ : ℝ → P) (V' : (p : P) → TangentSpace (QuadrantModel n) p),
      (∀ s∈J, ∃ hs, γ s=flow (b,⟨s,hs⟩)) ∧
      (∀ s∈J, ∃ hs : γ s∈U, V' (γ s)=V ⟨γ s,hs⟩) ∧ IsMIntegralCurveOn γ V' J
  hitPoint : C({p : P // ρ p<radius},{p : P // ρ p=0})
  hitTime : C({p : P // ρ p<radius},Set.Icc (0:ℝ) timeBound)
  reconstruct : ∀ p, flow (hitPoint p,hitTime p)=p.1
  levelCollar : LevelCollar ρ radius
  level_hit : ∀ b r, hitPoint ((levelCollar.1) (b,r))=b

end Geometry.Toric.A2
