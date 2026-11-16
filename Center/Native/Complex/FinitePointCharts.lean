/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.FiniteQuotient
import Center.Native.FinitePointCharts

/-!
# The native finite-point neighbourhoods as holomorphic quotients

The cyclic actions of the two finite cone points on the torus and on the total family over a
precisely invariant disc are free (`finitePoint_torus_free`, `finitePoint_family_free`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N24
open _root_.Center.Native _root_.Center.Native.FinitePoint

/-- The cyclic action of a finite cone point on the torus is free: a residue with a fixed
point is the identity. -/
theorem finitePoint_torus_free (i : Fin 2)
    (g : Multiplicative (ZMod (order i))) (x : Torus 4) :
    g • x = x → g = 1 :=
  fun h => cyclicAction_free i g x h

/-- The cyclic action of a finite cone point on the total family over a precisely invariant
disc is free: a fixed point of a residue is a fixed point on the torus factor. -/
theorem finitePoint_family_free (i : Fin 2) (r : Charts.Radius i)
    (g : Multiplicative (ZMod (order i))) (p : Charts.disc i r × Torus 4) :
    g • p = p → g = 1 :=
  fun h => Charts.source_free i r g p h
end N24

section N25
open _root_.Center.Native _root_.Center.Native.FinitePoint
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The complex structure of the chart source `(D × T⁴)/C`: the covering-quotient structure of
a complex structure on the total family, for the free cyclic action. -/
@[instance_reducible]
def finiteQuotientAtlas (i : Fin 2) (r : Charts.Radius i)
    (cFam : ChartedSpace E₃ (Charts.disc i r × Torus 4)) :
    ChartedSpace E₃ (Charts.ChartSource i r) :=
  letI := cFam
  CoveringQuotient.chartedSpace (E := E₃)
    (EquivariantQuotientGeometry.finiteFreeCover (Multiplicative (ZMod (order i)))
      (Charts.source_free i r))

/-- The complex structure of the native neighbourhood `f_ℓ⁻¹(j(D))`: the quotient structure
transported along the native chart. -/
@[instance_reducible]
def finiteNeighborhoodAtlas (ℓ : ℤ) (i : Fin 2) (r : Charts.Radius i)
    (cFam : ChartedSpace E₃ (Charts.disc i r × Torus 4)) :
    ChartedSpace E₃ (Charts.Neighborhood ℓ i r) :=
  letI := finiteQuotientAtlas i r cFam
  ManifoldAtlasTransport.chartedSpace (H := E₃) (Charts.chart ℓ i r)

/-- The chart source is a complex manifold with holomorphic local-diffeomorphic quotient map
when the total family is a complex manifold on which the cyclic action is holomorphic. -/
theorem finiteFamily_quotient (i : Fin 2) (r : Charts.Radius i)
    (cFam : ChartedSpace E₃ (Charts.disc i r × Torus 4))
    (hFam : letI := cFam; IsManifold 𝓘(ℂ, E₃) 1 (Charts.disc i r × Torus 4))
    (hG : letI := cFam; ∀ g : Multiplicative (ZMod (order i)),
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (fun p : Charts.disc i r × Torus 4 => g • p)) :
    letI := cFam
    letI := finiteQuotientAtlas i r cFam
    IsManifold 𝓘(ℂ, E₃) 1 (Charts.ChartSource i r) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (Charts.sourceMk i r) := by
  let _ := cFam
  have _ : IsManifold 𝓘(ℂ, E₃) 1 (Charts.disc i r × Torus 4) := hFam
  exact ComplexManifold.quotient_isManifold
    (EquivariantQuotientGeometry.finiteFreeCover (Multiplicative (ZMod (order i)))
      (Charts.source_free i r)) hG

/-- The native neighbourhood is a complex manifold for the transported structure, and the
native chart is a biholomorphism onto it. -/
theorem finiteNeighborhood_isManifold (ℓ : ℤ) (i : Fin 2) (r : Charts.Radius i)
    (cFam : ChartedSpace E₃ (Charts.disc i r × Torus 4))
    (hFam : letI := cFam; IsManifold 𝓘(ℂ, E₃) 1 (Charts.disc i r × Torus 4))
    (hG : letI := cFam; ∀ g : Multiplicative (ZMod (order i)),
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (fun p : Charts.disc i r × Torus 4 => g • p)) :
    letI := finiteQuotientAtlas i r cFam
    letI := finiteNeighborhoodAtlas ℓ i r cFam
    IsManifold 𝓘(ℂ, E₃) 1 (Charts.Neighborhood ℓ i r) ∧
      ∃ d : Diffeomorph 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) (Charts.ChartSource i r) (Charts.Neighborhood ℓ i r) 1,
        d.toHomeomorph = Charts.chart ℓ i r := by
  let _ := finiteQuotientAtlas i r cFam
  have _ : IsManifold 𝓘(ℂ, E₃) 1 (Charts.ChartSource i r) :=
    (finiteFamily_quotient i r cFam hFam hG).1
  exact ⟨ManifoldAtlasTransport.isManifold 𝓘(ℂ, E₃) 1 (Charts.chart ℓ i r),
    ComplexManifold.transport_biholomorph (E := E₃) (Charts.chart ℓ i r)⟩
end N25

section N26
open _root_.Center.Native _root_.Center.Native.FinitePoint
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- A prescribed complex structure on the native neighbourhood for which the composite of the
orbit map with the native chart is a holomorphic local diffeomorphism has the maximal atlas of
the transported structure. -/
theorem finiteNeighborhood_atlas_unique (ℓ : ℤ) (i : Fin 2) (r : Charts.Radius i)
    (cFam : ChartedSpace E₃ (Charts.disc i r × Torus 4))
    (hFam : letI := cFam; IsManifold 𝓘(ℂ, E₃) 1 (Charts.disc i r × Torus 4))
    (hG : letI := cFam; ∀ g : Multiplicative (ZMod (order i)),
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (fun p : Charts.disc i r × Torus 4 => g • p))
    (cGiven : ChartedSpace E₃ (Charts.Neighborhood ℓ i r))
    (hGiven : letI := cGiven; IsManifold 𝓘(ℂ, E₃) 1 (Charts.Neighborhood ℓ i r))
    (hlocal : letI := cFam; letI := cGiven
      IsLocalDiffeomorph 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1
        (fun p : Charts.disc i r × Torus 4 => Charts.chart ℓ i r (Charts.sourceMk i r p))) :
    ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E₃)) (finiteNeighborhoodAtlas ℓ i r cFam) =
      ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E₃)) cGiven := by
  let _ := cFam
  have _ : IsManifold 𝓘(ℂ, E₃) 1 (Charts.disc i r × Torus 4) := hFam
  obtain ⟨-, hmk⟩ := finiteFamily_quotient i r cFam hFam hG
  obtain ⟨hN, d, hd⟩ := finiteNeighborhood_isManifold ℓ i r cFam hFam hG
  have hsurj : Function.Surjective
      (fun p : Charts.disc i r × Torus 4 => Charts.chart ℓ i r (Charts.sourceMk i r p)) :=
    (Charts.chart ℓ i r).surjective.comp Quotient.mk_surjective
  have hd' : ∀ a, d a = Charts.chart ℓ i r a := fun a =>
    congrArg (fun φ : Charts.ChartSource i r ≃ₜ Charts.Neighborhood ℓ i r => φ a) hd
  have hfun : (fun p : Charts.disc i r × Torus 4 => Charts.chart ℓ i r (Charts.sourceMk i r p)) =
      d ∘ Charts.sourceMk i r := by
    funext p
    exact (hd' _).symm
  have h₁ : letI := finiteNeighborhoodAtlas ℓ i r cFam
      IsLocalDiffeomorph 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1
        (fun p : Charts.disc i r × Torus 4 => Charts.chart ℓ i r (Charts.sourceMk i r p)) := by
    let _ := finiteQuotientAtlas i r cFam
    let _ := finiteNeighborhoodAtlas ℓ i r cFam
    rw [hfun]
    intro p
    exact IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E₃)) (P := Charts.Neighborhood ℓ i r) (hmk p)
      (d.isLocalDiffeomorph _)
  exact ComplexManifold.quotient_atlas_unique (finiteNeighborhoodAtlas ℓ i r cFam) cGiven hsurj
    h₁ hlocal hN hGiven
end N26

end Center.Native.Complex

end
