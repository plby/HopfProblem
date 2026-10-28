/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FiniteOverlap
import Center.Native.Complex.FiniteSmooth
import Center.Native.Complex.PeriodOpenCenter

/-!
# The holomorphic finite fillings of the native center

The projection of a finite cone-point neighbourhood reads, on representatives and in the coarse
disc coordinate, as the `mᵢ`-th power of the disc coordinate (`finite_projection_equation`). The
complex structures of the neighbourhoods are compatible with shrinking the radius
(`finite_shrink_holomorphic`) and depend only on the planes of the period input
(`finite_frames_compatible`). For the constructed native period input the projection is
holomorphic, the neighbourhood is a holomorphically embedded open subset of the constructed open
center, and the complex structure induces the native smooth structure (`finite_local_conclusion`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- On representatives, the coarse disc coordinate of the projection is the `mᵢ`-th power of the
disc coordinate. -/
theorem finite_projection_equation (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (z : Center.Native.FinitePoint.Charts.disc i r) (x : Center.Native.Torus 4) :
    (coarseDiscCoordinate i r (finiteProjection i r (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r (z,x))))).val =
      (nativeDiscCoordinate i r z).val^(Center.Native.FinitePoint.order i) := by
  have hproj : finiteProjection i r (Center.Native.FinitePoint.Charts.chart 0 i r
      (Center.Native.FinitePoint.Charts.sourceMk i r (z, x))) =
      ⟨(Center.Native.baseMk z.val : Center.Native.CompactBase),
        Center.Native.FinitePoint.Charts.mem_baseDisc i r z.property⟩ :=
    Subtype.ext (Center.Native.FinitePoint.Charts.chart_projection 0 i r z x)
  rw [hproj, coarseDiscCoordinate_formula]

/-- Shrinking the radius is holomorphic for the neighbourhood structures. -/
theorem finite_shrink_holomorphic (P : PeriodInput) (i : Fin 2) (r s : Center.Native.FinitePoint.Charts.Radius i) (hs : s.val ≤ r.val) :
    Hol (finiteNeighborhoodAtlas P i s).charts (finiteNeighborhoodAtlas P i r).charts (Center.Native.FinitePoint.Charts.shrink 0 i r s hs) := by
  have hr := finiteToOpen_localBiholomorphic P i r
  have hs' := finiteToOpen_localBiholomorphic P i s
  have hfun : finiteToOpen i r ∘ Center.Native.FinitePoint.Charts.shrink 0 i r s hs =
      finiteToOpen i s := by
    funext q
    apply (Center.Native.toricCuspCap.inclusion_isOpenEmbedding 0).injective
    rw [Function.comp_apply, finiteToOpen_inclusion, finiteToOpen_inclusion]
    rfl
  let _s := (finiteNeighborhoodAtlas P i s).charts
  let _r := (finiteNeighborhoodAtlas P i r).charts
  let _o := (periodOpenAtlas P).charts
  have hcomp : ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
      (finiteToOpen i r ∘ Center.Native.FinitePoint.Charts.shrink 0 i r s hs) := by
    rw [hfun]
    exact hs'.contMDiff
  exact ComplexManifold.contMDiff_of_isLocalDiffeomorph_comp hr
    (Center.Native.FinitePoint.Charts.shrink 0 i r s hs).continuous hcomp

/-- Period inputs with the same planes give the same neighbourhood structures. -/
theorem finite_frames_compatible (P Q : PeriodInput)
    (heq : ∀ z : UpperHalfPlane, P.periods.plane z=Q.periods.plane z)
    (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Hol (finiteNeighborhoodAtlas P i r).charts (finiteNeighborhoodAtlas Q i r).charts id ∧
    Hol (finiteNeighborhoodAtlas Q i r).charts (finiteNeighborhoodAtlas P i r).charts id := by
  have hPQ : P = Q := by
    obtain ⟨⟨plane, t, k, l⟩, c⟩ := P
    obtain ⟨⟨plane', t', k', l'⟩, c'⟩ := Q
    have hp : plane = plane' := funext heq
    subst hp
    rfl
  subst hPQ
  let _n := (finiteNeighborhoodAtlas P i r).charts
  exact ⟨contMDiff_id, contMDiff_id⟩

/-- For the constructed native period input: the projection is holomorphic, the neighbourhood is
a holomorphically embedded open subset of the constructed open center, and the complex structure
induces the native smooth structure. -/
theorem finite_local_conclusion (c : ℂ) (hc : AdmissibleConstant c) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Hol (finiteNeighborhoodAtlas (constructedPeriodInput c hc) i r).charts
      (finiteBaseAtlas i r).charts (finiteProjection i r) ∧
    (letI := (finiteNeighborhoodAtlas (constructedPeriodInput c hc) i r).charts
     letI := (constructedOpenAtlas c hc).charts
     IsLocalDiffeomorph 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1
       (finiteToOpen i r)) ∧
    Smooth (finiteNeighborhoodAtlas (constructedPeriodInput c hc) i r).charts
      (nativeNeighborhoodSmoothCharts i r) id ∧
    Smooth (nativeNeighborhoodSmoothCharts i r)
      (finiteNeighborhoodAtlas (constructedPeriodInput c hc) i r).charts id :=
  ⟨finite_projection_holomorphic _ i r, finiteToOpen_localBiholomorphic _ i r,
    (finite_smooth_compatible _ i r).1, (finite_smooth_compatible _ i r).2⟩

end Center.Native.Complex.Finite
end
