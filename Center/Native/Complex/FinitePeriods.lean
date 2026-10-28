/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FiniteCoordinates
import Center.Native.Complex.PeriodPlane
import Lib.Geometry.Complex.BaseChange

/-!
# The period family on the native finite cone-point discs

A covariant period family over the upper half-plane restricts to the disc of radius `r` about a
finite cone point (`finitePeriods`, `finitePeriods_plane`), where it is covariant for the
stabilizer acting through the native monodromy (`finitePeriods_covariance`). This applies to the
constructed native period input (`supplied_periods`). Every `g ∈ Γ` acts on `ℝ⁴` through its
monodromy equivalence, which preserves the native lattice (`native_lattice_iff`), covers the torus
action up to a translation (`native_torus_shift`) and is covariant for every period input
(`native_covariance`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- The period family restricted to the disc of radius `r` about the cone point `pᵢ`. -/
def finitePeriods (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    HolomorphicPeriodFamily (Fin 2 → ℂ) (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)) realForm :=
  pullbackFamily P.periods (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)) Subtype.val
    (restriction_holomorphic baseAtlas (Center.Native.FinitePoint.Charts.disc i r))
/-- The restricted plane at `z` is the plane at `z`. -/
theorem finitePeriods_plane (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r) :
    (finitePeriods P i r).plane z=P.periods.plane z.val := rfl
/-- The restricted family is covariant for the stabilizer of the cone point, through the native
monodromy. -/
theorem finitePeriods_covariance (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    Covariant (finitePeriods P i r) (finitePeriods P i r) (fun z => c • z)
      (monodromy (Center.Native.FinitePoint.Charts.factor i c)) :=
  fun z => P.covariance (Center.Native.FinitePoint.Charts.factor i c) z.val
/-- The restriction of the constructed native period input. -/
theorem supplied_periods (c : ℂ) (hc : AdmissibleConstant c) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r) :
    (finitePeriods (constructedPeriodInput c hc) i r).plane z =
      (constructedPeriodInput c hc).periods.plane z.val := rfl

/-- The monodromy equivalence of `g ∈ Γ` preserves the native full lattice. -/
theorem native_lattice_iff (g : Center.Native.Γ) (x : Center.Native.E 4) :
    x ∈ nativeFullLattice ↔ nativeLinearEquiv g x ∈ nativeFullLattice := by
  have hmem : ∀ (g : Center.Native.Γ) {v : Center.Native.E 4}, v ∈ nativeFullLattice →
      nativeLinearEquiv g v ∈ nativeFullLattice := by
    intro g v hv
    obtain ⟨d, rfl⟩ := nativeDeckProjection_surjective g
    exact extension_linear_mem nativeDeckAffine nativeFullLattice nativeExactExtension d hv
  refine ⟨hmem g, fun h => ?_⟩
  have h' := hmem g⁻¹ h
  rwa [nativeLinearEquiv_apply, nativeLinearEquiv_apply, Matrix.mulVec_mulVec,
    Center.Native.paperData.linRepReal_inv_mul, Matrix.one_mulVec] at h'

/-- The torus action of `g ∈ Γ` is covered by an affine map of `ℝ⁴` with linear part the
monodromy equivalence. -/
theorem native_torus_shift (g : Center.Native.Γ) : ∃ c : Center.Native.E 4,
    ∀ x : Center.Native.E 4, Center.Native.toTorus (nativeLinearEquiv g x + c) =
      Center.Native.paperData.torusAction g (Center.Native.toTorus x) := by
  obtain ⟨d, rfl⟩ := nativeDeckProjection_surjective g
  exact ⟨nativeDeckShift d, (nativeDeck_isAffineLift d).2⟩

/-- A period input is covariant for the monodromy equivalence of every `g ∈ Γ`. -/
theorem native_covariance (P : PeriodInput) (g : Center.Native.Γ) :
    Covariant P.periods P.periods (fun z => g • z) (nativeLinearEquiv g).toContinuousLinearMap :=
  P.covariance g

end Center.Native.Complex.Finite
end
