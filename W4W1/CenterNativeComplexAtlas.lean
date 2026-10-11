/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import W4W1.CenterTopology
import W4W1.CenterBaseCohomologicalDimension
import Lib.Geometry.Manifold.ChartedSpace.Transport

/-!
# Native complex atlas on the six-sphere from the zero center

This module proves that the existing native zero-framing atlas `CenterFamily.chartedSpace 0` on
the literal `CenterFamily.CenterSpace 0` is complex analytic, and transports it along the W1
homeomorphism supplied by the native W4--W1 circuit to obtain a complex-analytic (hence `C^1`)
atlas modelled on `EuclideanSpace ℂ (Fin 3)` on the standard six-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1`.

The endpoint statement is syntactically the one of the official `Solution.lean` /
`Hopf.Proof.Final`, but the atlas comes from the native center carrier and the native circuit's
homeomorphism, not from `SpecialPeriods.Threefold.Space` and the linked threefold homeomorphism.

Nothing beyond that existence statement is claimed: no diffeomorphism, no smooth compatibility of
the transported atlas with the standard smooth structure of the sphere, no uniqueness, and no
nonzero-framing conclusion.
-/

open Set Function Topology
open scoped ContDiff Manifold

open W4W1.CenterFamily (twistedStar zeroTransition_eqOnSource)
open W4W1.CenterBaseCohomologicalDimension (fullCircuit)

noncomputable section

namespace W4W1.CenterNativeComplexAtlas

section ZeroComplex

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.localPieceChartedSpace

/-- The existing native zero-framing atlas is complex analytic.

The shared local pieces are complex-analytic manifolds and the original local transitions are
holomorphic. Every native zero transition has the same source and agrees there with its original
local transition, so it is holomorphic on exactly the needed domain. The generic gluing theorem
over `ℂ` therefore proves complex compatibility of the existing native atlas. This is the
complex-analytic refinement of `CenterFamily.centerSpace_zero_isSmoothRealManifold`; no
completed original global atlas is transported. -/
theorem centerSpace_zero_isComplexManifold :
    letI := CenterFamily.chartedSpace 0
    IsManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω (CenterFamily.CenterSpace 0) := by
  letI : ∀ i : (twistedStar 0).toData.J,
      IsManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω ((twistedStar 0).toData.piece i) := fun i => by
    change IsManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω (SpecialPeriods.Threefold.localPiece i)
    exact SpecialPeriods.Threefold.localPiece_isManifold i
  have htr : ∀ i j : (twistedStar 0).toData.J,
      ContMDiffOn 𝓘(ℂ, ℂ × ComplexPlane₂) 𝓘(ℂ, ℂ × ComplexPlane₂) ω
        ((twistedStar 0).toData.transition i j)
        ((twistedStar 0).toData.transition i j).source := by
    intro i j
    have h : ContMDiffOn 𝓘(ℂ, ℂ × ComplexPlane₂) 𝓘(ℂ, ℂ × ComplexPlane₂) ω
        (SpecialPeriods.Threefold.gluingData.transition i j)
        (SpecialPeriods.Threefold.gluingData.transition i j).source :=
      SpecialPeriods.Threefold.gluingData_transition_holomorphic i j
    have he := zeroTransition_eqOnSource i j
    rw [← he.1] at h
    exact (contMDiffOn_congr he.2).mpr h
  exact (twistedStar 0).toData.isManifold_of_contMDiffOn_transition htr

end ZeroComplex

/-- The source framing has unit absolute charge: `p 0 = -1`. -/
theorem w4_zero : W4 0 := by
  rw [W4, CenterBoundary.p_zero]
  rfl

/-- The topological `W1` endpoint at the source framing, obtained by running the three forward
arrows of the native circuit from `W4 0`. -/
theorem w1_zero : W1 (CenterFamily.CenterSpace 0) :=
  (fullCircuit 0).2.2.1 ((fullCircuit 0).2.1 ((fullCircuit 0).1 w4_zero))

/-- A chosen homeomorphism from the native zero center to the standard six-sphere. -/
def homeomorph : CenterFamily.CenterSpace 0 ≃ₜ SixSphere :=
  Classical.choice w1_zero

/-- The complex-linear identification of the native model `ℂ × ComplexPlane₂` with
`EuclideanSpace ℂ (Fin 3)`. -/
def modelEquiv : (ℂ × ComplexPlane₂) ≃L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  SpecialPeriods.Threefold.cuspModelEquiv.symm.trans (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-- The six-sphere carries a complex-analytic atlas modelled on `EuclideanSpace ℂ (Fin 3)`,
transported from the native zero center along the native circuit's homeomorphism. -/
theorem exists_complex_analytic_atlas :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) SixSphere,
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) ω SixSphere := by
  let := CenterFamily.chartedSpace 0
  let := centerSpace_zero_isComplexManifold
  let := ManifoldAtlasTransport.chartedSpace (H := ℂ × ComplexPlane₂) homeomorph
  let := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω homeomorph
  exact
    ⟨SpecialPeriods.Threefold.ModelChange.chartedSpace modelEquiv SixSphere,
      SpecialPeriods.Threefold.ModelChange.isManifold modelEquiv SixSphere ω⟩

/-- The six-sphere carries a `C^1` complex atlas modelled on `EuclideanSpace ℂ (Fin 3)`. -/
theorem exists_complex_atlas :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3)) SixSphere,
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 SixSphere := by
  obtain ⟨atlas, h⟩ := exists_complex_analytic_atlas
  refine ⟨atlas, ?_⟩
  let := atlas
  let := h
  infer_instance

example : SixSphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 := rfl

/-- The native endpoint, stated on the literal standard six-sphere exactly as the official
`Mathoverflow1973.mathoverflow_1973`: there is a complex atlas on `S⁶` modelled on
`EuclideanSpace ℂ (Fin 3)` whose change of charts is `C^1` over `ℂ`. -/
theorem mathoverflow_1973_native :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  exists_complex_atlas

end W4W1.CenterNativeComplexAtlas

end
