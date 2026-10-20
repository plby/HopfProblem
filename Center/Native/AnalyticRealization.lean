/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/

import Shared.Proof.LCP.GlobalAssembly
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Center.Native.Placeholders

/-!
# The analytic realization of the native zero center from the old threefold

The old threefold `X = SpecialPeriods.Threefold.gluingData.Space` (`Shared/Proof/LCP/`) is the
gluing over the compactified triangle orbit space of the period family over the regular locus,
the two elliptic fillings and the analytic cusp filling; its local pieces are complex manifolds
and its transitions are holomorphic, so it carries a complex atlas modelled on `ℂ × ComplexPlane₂`
(`legacyThreefold_isManifold`).

The native zero center `X₀ = X° ∪_{φ₀} N₀` (`closedCenter.Space 0`) is the same manifold.
`ZeroIdentification` states this as two open embeddings, of the open center and of the toric
cusp cap into `X`, that agree along the cusp end, cover `X`, and meet only along it;
`ZeroIdentification.homeomorph` assembles them into `X₀ ≃ₜ X` by the universal property of the
gluing, and `analyticRealization` transports the complex atlas of `X` to `X₀`, rewritten on
`EuclideanSpace ℂ (Fin 3)`: an `AnalyticRealization closedCenter`, the last hypothesis of
`mathoverflow_1973_of_native` (`W4W1/NativeCircuit.lean`).
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Center.Native

/-- The closed toric family `X_ℓ = X° ∪_{φ₀ ∘ s_ℓ} N₀` with the smooth structure of its zero
member; no hypothesis enters. -/
def closedCenter : ClosedCenter :=
  toricCuspCap.toClosedCenter
    (LatticeData.openCenterHypotheses_of_baseDiscreteness paperData baseDiscreteness)
    toricSmoothZero

theorem Placeholders.closed_eq (P : Placeholders) : P.closed = closedCenter := rfl

@[simp] theorem closedCenter_Space (ℓ : ℤ) : closedCenter.Space ℓ = toricCuspCap.Glued ℓ := rfl

/-! ### The old threefold and its complex atlas -/

attribute [local instance] SpecialPeriods.triangleCompactifiedChartedSpace
  SpecialPeriods.Threefold.localPieceChartedSpace SpecialPeriods.Threefold.localPiece_nonempty
  SpecialPeriods.Threefold.localPiece_t2Space SpecialPeriods.Threefold.localPiece_isManifold

/-- The old threefold: the gluing of the local pieces over the compactified triangle orbit
space. -/
abbrev LegacyThreefold : Type := SpecialPeriods.Threefold.gluingData.Space

instance : T2Space LegacyThreefold := SpecialPeriods.Threefold.gluingData.spaceT2

/-- The complex atlas of the old threefold, modelled on `ℂ × ComplexPlane₂`. -/
@[instance_reducible]
def legacyThreefoldChartedSpace : ChartedSpace (ℂ × ComplexPlane₂) LegacyThreefold :=
  SpecialPeriods.Threefold.gluingData.chartedSpace

/-- The transitions of the old threefold are holomorphic, so its atlas is complex analytic. -/
theorem legacyThreefold_isManifold :
    letI := legacyThreefoldChartedSpace
    IsManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω LegacyThreefold :=
  SpecialPeriods.Threefold.gluingData.isManifold_of_contMDiffOn_transition
    SpecialPeriods.Threefold.gluingData_transition_holomorphic

/-- The complex-linear identification of the model `ℂ × ComplexPlane₂` with
`EuclideanSpace ℂ (Fin 3)`. -/
def modelEquiv : (ℂ × ComplexPlane₂) ≃L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  SpecialPeriods.Threefold.cuspModelEquiv.symm.trans (EuclideanSpace.equiv (Fin 3) ℂ).symm

/-! ### The identification of the native zero center with the old threefold -/

/-- An identification of the native zero center with the old threefold: open embeddings of the
open center and of the toric cusp cap into the old threefold which agree along the cusp end
(through the collar of the cap, the zero shear being the identity), together cover the old
threefold, and meet exactly along the cusp end. -/
structure ZeroIdentification where
  /-- The open center inside the old threefold. -/
  openCenter : OpenCenter → LegacyThreefold
  openCenter_isOpenEmbedding : IsOpenEmbedding openCenter
  /-- The toric cusp cap inside the old threefold. -/
  cap : toricCuspCap.Cap → LegacyThreefold
  cap_isOpenEmbedding : IsOpenEmbedding cap
  /-- The two embeddings agree along the cusp end. -/
  openCenter_cuspEnd :
    ∀ q, openCenter (toricCuspCap.cuspEnd q) = cap (toricCuspCap.shearedCollar 0 q)
  /-- The two images cover the old threefold. -/
  range_union : range openCenter ∪ range cap = univ
  /-- The two images meet only along the cusp end. -/
  meet : ∀ x y, openCenter x = cap y →
    ∃ q, x = toricCuspCap.cuspEnd q ∧ y = toricCuspCap.shearedCollar 0 q

namespace ZeroIdentification

variable (I : ZeroIdentification)

/-- The map `X₀ → X` assembled from the two embeddings. -/
def toFun : toricCuspCap.Glued 0 → LegacyThreefold :=
  Glue.lift I.openCenter I.cap I.openCenter_cuspEnd

theorem toFun_injective : Function.Injective I.toFun :=
  Glue.lift_injective _ _ _ I.openCenter_isOpenEmbedding.injective I.cap_isOpenEmbedding.injective
    I.meet

theorem toFun_surjective : Function.Surjective I.toFun :=
  Glue.lift_surjective _ _ _ I.range_union

/-- The homeomorphism `X₀ ≃ₜ X` of an identification. -/
def homeomorph : closedCenter.Space 0 ≃ₜ LegacyThreefold :=
  Glue.homeomorphOfLift I.openCenter I.cap I.openCenter_cuspEnd
    I.openCenter_isOpenEmbedding.continuous I.cap_isOpenEmbedding.continuous
    I.toFun_injective I.toFun_surjective

@[simp] theorem homeomorph_inl (x : OpenCenter) :
    I.homeomorph (Glue.inl _ _ x) = I.openCenter x := rfl

@[simp] theorem homeomorph_inr (y : toricCuspCap.Cap) :
    I.homeomorph (Glue.inr _ _ y) = I.cap y := rfl

/-- The complex atlas of the old threefold transported along the identification: an analytic
realization of the native zero center. -/
def analyticRealization : AnalyticRealization closedCenter :=
  letI := legacyThreefoldChartedSpace
  letI := legacyThreefold_isManifold
  letI := ManifoldAtlasTransport.chartedSpace (H := ℂ × ComplexPlane₂) I.homeomorph.symm
  letI := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × ComplexPlane₂) ω I.homeomorph.symm
  letI := SpecialPeriods.Threefold.ModelChange.chartedSpace modelEquiv (closedCenter.Space 0)
  letI := SpecialPeriods.Threefold.ModelChange.isManifold modelEquiv (closedCenter.Space 0) ω
  { chartedSpace := inferInstance, isManifold := inferInstance }

end ZeroIdentification

end Center.Native

end
