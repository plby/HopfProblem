/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import W4W1.LegacyAnalyticRealization

/-!
# The native zero center against the old zero threefold, piece by piece

The native zero center `X₀ = X° ∪_{φ₀} N₀` (`toricCuspCap.Glued 0`, the gluing of the open center
`(ℍ × ℝ⁴)/Γ̃` with the toric cusp cap `Y_{<1}/Λ̄` along the cusp end) and the old zero threefold
`CenterFamily.CenterSpace 0` (the gluing of the period family over the regular locus, the two
elliptic fillings and the analytic cusp filling over the compactified triangle orbit space) are
the same manifold.  `ZeroIdentification` states this as two open embeddings, of the open center
and of the cap into the old threefold, that agree along the cusp end, cover the old threefold,
and meet only along it; `ZeroIdentification.homeomorph` assembles them into the homeomorphism
`X₀ ≃ₜ CenterFamily.CenterSpace 0` by the universal property of the gluing.

With such an identification the complex atlas of the old threefold transports to `X₀` directly
(`analyticRealization`), without the detour through the six-sphere of
`W4W1/LegacyAnalyticRealization.lean`.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace W4W1.LegacyZeroIdentification

open Center.Native

/-- The old zero threefold, as a type. -/
abbrev LegacyZero : Type := CenterFamily.CenterSpace 0

/-- An identification of the native zero center with the old zero threefold: open embeddings
of the open center and of the toric cusp cap into the old threefold which agree along the cusp
end (through the collar of the cap, the zero shear being the identity), together cover the old
threefold, and meet exactly along the cusp end. -/
structure ZeroIdentification where
  /-- The open center inside the old threefold. -/
  openCenter : OpenCenter → LegacyZero
  openCenter_isOpenEmbedding : IsOpenEmbedding openCenter
  /-- The toric cusp cap inside the old threefold. -/
  cap : toricCuspCap.Cap → LegacyZero
  cap_isOpenEmbedding : IsOpenEmbedding cap
  /-- The two embeddings agree along the cusp end. -/
  openCenter_cuspEnd : ∀ q, openCenter (toricCuspCap.cuspEnd q) = cap (toricCuspCap.shearedCollar 0 q)
  /-- The two images cover the old threefold. -/
  range_union : range openCenter ∪ range cap = univ
  /-- The two images meet only along the cusp end. -/
  meet : ∀ x y, openCenter x = cap y →
    ∃ q, x = toricCuspCap.cuspEnd q ∧ y = toricCuspCap.shearedCollar 0 q

namespace ZeroIdentification

variable (I : ZeroIdentification)

/-- The map `X₀ → CenterFamily.CenterSpace 0` assembled from the two embeddings. -/
def toFun : toricCuspCap.Glued 0 → LegacyZero :=
  Glue.lift I.openCenter I.cap I.openCenter_cuspEnd

theorem toFun_injective : Function.Injective I.toFun :=
  Glue.lift_injective _ _ _ I.openCenter_isOpenEmbedding.injective I.cap_isOpenEmbedding.injective
    I.meet

theorem toFun_surjective : Function.Surjective I.toFun :=
  Glue.lift_surjective _ _ _ I.range_union

/-- The homeomorphism `X₀ ≃ₜ CenterFamily.CenterSpace 0` of an identification. -/
def homeomorph : toricCuspCap.Glued 0 ≃ₜ LegacyZero :=
  Glue.homeomorphOfLift I.openCenter I.cap I.openCenter_cuspEnd
    I.openCenter_isOpenEmbedding.continuous I.cap_isOpenEmbedding.continuous
    I.toFun_injective I.toFun_surjective

@[simp] theorem homeomorph_inl (x : OpenCenter) :
    I.homeomorph (Glue.inl _ _ x) = I.openCenter x := rfl

@[simp] theorem homeomorph_inr (y : toricCuspCap.Cap) :
    I.homeomorph (Glue.inr _ _ y) = I.cap y := rfl

/-- The homeomorphism of an identification, read on the zero member of the closed family. -/
def homeomorphClosed (P : Placeholders) : LegacyZero ≃ₜ P.closed.Space 0 := I.homeomorph.symm

/-- The complex atlas of the old threefold transported along the identification: an analytic
realization of the native zero center. -/
def analyticRealization (P : Placeholders) : AnalyticRealization P.closed :=
  letI := CenterFamily.chartedSpace 0
  letI := CenterNativeComplexAtlas.centerSpace_zero_isComplexManifold
  letI := ManifoldAtlasTransport.chartedSpace (H := ℂ × ComplexPlane₂) (I.homeomorphClosed P)
  letI := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω (I.homeomorphClosed P)
  letI := SpecialPeriods.Threefold.ModelChange.chartedSpace CenterNativeComplexAtlas.modelEquiv
    (P.closed.Space 0)
  letI := SpecialPeriods.Threefold.ModelChange.isManifold CenterNativeComplexAtlas.modelEquiv
    (P.closed.Space 0) ω
  { chartedSpace := inferInstance, isManifold := inferInstance }

/-- The statement of `Challenge.lean` from the native circuit, the old complex atlas and an
identification of the zero members. -/
theorem mathoverflow_1973 (I : ZeroIdentification) (P : Placeholders) :
    ∃ atlas : ChartedSpace (EuclideanSpace ℂ (Fin 3))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1),
      letI := atlas
      IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1) :=
  mathoverflow_1973_of_native P (I.analyticRealization P)

end ZeroIdentification

end W4W1.LegacyZeroIdentification

end
