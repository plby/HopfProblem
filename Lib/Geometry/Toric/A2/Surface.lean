/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.Hurewicz.PrismOperator.HurewiczMap
import Lib.Geometry.Toric.A2.Model

/-!
# The marked divisor and its fan

The divisor `S` of the ray `(0,0,1)` in the toric model `Y` is the blowup of `ℙ²` at its three
coordinate points.  This module is the part of the node proved so far: the projective spaces
and the blowup as a subset of `ℙ² × (ℙ¹)³`, the blowup transition functions and their inversion,
the six boundary rays and curves, the characters of the surface, the two affine charts of `ℙ¹`
and their transition.  The
homeomorphism of `S` with the blowup, the boundary parametrizations, the complex-analytic
structures and the holomorphic embeddings are not yet proved.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n+1) → ℂ)
instance topologyCP (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
abbrev BlowupThree := {p : CP 2 × (Fin 3 → CP 1) // ∀ i : Fin 3,
  p.1.rep (i+1) * (p.2 i).rep 1 = p.1.rep (i+2) * (p.2 i).rep 0}
def blowupTransition (p : ℂ × ℂ) : ℂ × ℂ := (p.2⁻¹,p.1*p.2)
def blowupTransitionInv (p : ℂ × ℂ) : ℂ × ℂ := (p.1*p.2,p.1⁻¹)

theorem blowupTransition_inverse (a b : ℂ) (hb : b ≠ 0) :
    blowupTransitionInv (blowupTransition (a,b)) = (a,b) := by
  simp only [blowupTransition, blowupTransitionInv, inv_inv]
  refine Prod.ext ?_ rfl
  show b⁻¹ * (a * b) = a
  field_simp

def boundaryRay : Fin 6 → L := ![![1,0],![1,-1],![0,-1],![-1,0],![-1,1],![0,1]]
def boundaryCurve (k : Fin 6) : Set S := {s | ![boundaryRay k 0,boundaryRay k 1,1] ∈ zeroRaySet s.1}
def surfaceCharacter (m : N) : Y → ℂ :=
  Quotient.lift (fun p : Tri × C3 => charValue p m)
    (by intro a b h; exact congrFun (congrArg Prod.snd h) m)

def boundaryCharacter : Fin 6 → N := ![![0,1,0],![-1,-1,0],![1,0,0],![0,1,0],![-1,-1,0],![1,0,0]]

open scoped Manifold ContDiff
abbrev C2 := Fin 2 → ℂ

/-- The affine chart `z ↦ [z : 1]` of `ℙ¹`. -/
def projectiveNorth (z : ℂ) : CP 1 := Projectivization.mk ℂ ![z,1] (by
  intro h
  have := congrFun h 1
  simp at this)

/-- The affine chart `z ↦ [1 : z]` of `ℙ¹`. -/
def projectiveSouth (z : ℂ) : CP 1 := Projectivization.mk ℂ ![1,z] (by
  intro h
  have := congrFun h 0
  simp at this)

theorem projectiveNorthSouth (z : ℂ) (hz : z≠0) : projectiveNorth z=projectiveSouth z⁻¹ := by
  unfold projectiveNorth projectiveSouth
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨Units.mk0 z hz, ?_⟩
  funext i
  fin_cases i
  · show z * 1 = z
    ring
  · show z * z⁻¹ = 1
    exact mul_inv_cancel₀ hz

end Geometry.Toric.A2
