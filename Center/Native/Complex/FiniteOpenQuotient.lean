/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FinitePeriods
import Center.Native.Complex.PeriodFamily
import Lib.Geometry.Complex.ProperQuotient
import Lib.Topology.Covering.DiagonalQuotient
import Center.Native.BaseFixedPoint

/-!
# The native diagonal quotient of the marked torus family

The torus family of a native period input, marked as `ℍ × T⁴` (`nativeTorusFamilyAtlas`,
`nativeTorusFamilyAtlas_marking`), carries the diagonal action of `Γ` by holomorphic maps
(`native_diagonal_holomorphic`). The action is free, by the native fixed-point theorem, and properly
discontinuous through the projection to `ℍ` (`native_diagonal_free_proper`), so the orbit space
carries the quotient complex structure (`nativeDiagonalAtlas`, `nativeDiagonalAtlas_cover`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- The torus family of the period input, marked as `ℍ × T⁴`. -/
def nativeTorusFamilyAtlas (P : PeriodInput) :
    Atlas (ℂ × (Fin 2 → ℂ)) (UpperHalfPlane × Center.Native.Torus 4) :=
  letI := (torusAtlas P.periods nativeFullLattice).charts
  haveI := (torusAtlas P.periods nativeFullLattice).manifold
  { charts := ManifoldAtlasTransport.chartedSpace
      ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph)
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 _ }

/-- The native marking is a biholomorphism of the torus family onto the marked family. -/
theorem nativeTorusFamilyAtlas_marking (P : PeriodInput) :
    Bihol (torusAtlas P.periods nativeFullLattice).charts (nativeTorusFamilyAtlas P).charts
      ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph) := by
  let _t := (torusAtlas P.periods nativeFullLattice).charts
  have _tm := (torusAtlas P.periods nativeFullLattice).manifold
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := ℂ × (Fin 2 → ℂ))
    ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph)
  let _p := (nativeTorusFamilyAtlas P).charts
  refine ⟨?_, ?_⟩
  · have h := e.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, he] at h
    exact h
  · have h := e.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, he] at h
    exact h

private theorem base_biholomorphic (g : Center.Native.Γ) :
    Bihol baseAtlas.charts baseAtlas.charts (Homeomorph.smul g : UpperHalfPlane ≃ₜ UpperHalfPlane) :=
  ⟨gamma_holomorphic g, gamma_holomorphic g⁻¹⟩

private theorem toTorus_symm (x : Center.Native.E 4) :
    nativeTorusHomeomorph.symm (Center.Native.toTorus x) = nativeFullLattice.mkQ x := by
  rw [Homeomorph.symm_apply_eq, nativeTorusHomeomorph_mk]

/-- The diagonal action of `Γ` is by holomorphic maps of the marked family. -/
theorem native_diagonal_holomorphic (P : PeriodInput) (g : Center.Native.Γ) :
    Hol (nativeTorusFamilyAtlas P).charts (nativeTorusFamilyAtlas P).charts
      (fun p : UpperHalfPlane × Center.Native.Torus 4 => g • p) := by
  obtain ⟨c, hc⟩ := native_torus_shift g
  obtain ⟨e, he, hmk, -⟩ := ComplexGeometry.Finite.constant_affine P.periods nativeFullLattice
    (Homeomorph.smul g) (base_biholomorphic g) (nativeLinearEquiv g) (native_lattice_iff g)
    (native_covariance P g) c
  have hm := nativeTorusFamilyAtlas_marking P
  set h := (Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph
  have heq : (fun p : UpperHalfPlane × Center.Native.Torus 4 => g • p) = h ∘ e ∘ h.symm := by
    funext p
    obtain ⟨z, t⟩ := p
    obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective t
    have h₁ : h.symm (z, Center.Native.toTorus x) = (z, nativeFullLattice.mkQ x) := by
      show (z, nativeTorusHomeomorph.symm (Center.Native.toTorus x)) = _
      rw [toTorus_symm]
    rw [Function.comp_apply, Function.comp_apply, h₁, hmk]
    show (g • z, g • Center.Native.toTorus x) = (g • z, nativeTorusHomeomorph (nativeFullLattice.mkQ _))
    rw [nativeTorusHomeomorph_mk, hc, nativeTorusAction_formula]
  rw [heq]
  exact hol_comp_explicit _ _ _ hm.1 (hol_comp_explicit _ _ _ he.1 hm.2)

/-- The torus action of `Γ` is by homeomorphisms. -/
private theorem torus_continuousConstSMul : ContinuousConstSMul Center.Native.Γ (Center.Native.Torus 4) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨c, hc⟩ := native_torus_shift g
  have hq : Topology.IsQuotientMap (Center.Native.toTorus : Center.Native.E 4 → Center.Native.Torus 4) :=
    Center.Native.isOpenMap_toTorus.isQuotientMap Center.Native.continuous_toTorus
      Center.Native.toTorus_surjective
  refine hq.continuous_iff.2 ?_
  have hfun : (fun t : Center.Native.Torus 4 => g • t) ∘ Center.Native.toTorus =
      Center.Native.toTorus ∘ fun x => nativeLinearEquiv g x + c := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, hc, nativeTorusAction_formula]
  rw [hfun]
  exact Center.Native.continuous_toTorus.comp ((nativeLinearEquiv g).continuous.add continuous_const)

/-- The diagonal action is free and properly discontinuous. -/
theorem native_diagonal_free_proper :
    IsCancelSMul Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4) ∧
    ProperlyDiscontinuousSMul Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4) := by
  have _c := torus_continuousConstSMul
  have hp := ComplexGeometry.Finite.proper_through_projection (G := Center.Native.Γ)
    (M := UpperHalfPlane × Center.Native.Torus 4) (B := UpperHalfPlane) Prod.fst continuous_fst
    fun g p => rfl
  refine ⟨(isCancelSMul_iff_eq_one_of_smul_eq (α := Center.Native.Γ)
    (β := UpperHalfPlane × Center.Native.Torus 4)).2 fun g p hp => ?_, hp⟩
  by_contra hg
  have hz : Center.Native.baseAction g p.1 = p.1 := congrArg Prod.fst hp
  have ht : Center.Native.paperData.torusAction g p.2 = p.2 := congrArg Prod.snd hp
  exact Center.Native.paperData.torusAction_ne_of_baseFixedPoint
    (Center.Native.baseFixedPointConjugate_of_properlyDiscontinuous inferInstance) g hg
    ⟨p.1, hz⟩ p.2 ht

/-- The quotient complex structure on the orbit space of the diagonal action. -/
private def diagonalQuotientAtlas (P : PeriodInput) :
    Atlas (ℂ × (Fin 2 → ℂ))
      (MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4)) :=
  haveI := torus_continuousConstSMul
  haveI := native_diagonal_free_proper.1
  haveI := native_diagonal_free_proper.2
  ComplexGeometry.Finite.properAtlas (nativeTorusFamilyAtlas P) Center.Native.Γ
    (native_diagonal_holomorphic P)

/-- The complex structure on the orbit space of the diagonal action, with model `ℂ³`. -/
def nativeDiagonalAtlas (P : PeriodInput) :
    Atlas (EuclideanSpace ℂ (Fin 3))
      (MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4)) :=
  letI := (diagonalQuotientAtlas P).charts
  haveI := (diagonalQuotientAtlas P).manifold
  { charts := ComplexManifold.modelChange tripleModelEquiv
    manifold := ComplexManifold.modelChange_isManifold tripleModelEquiv }

/-- The orbit projection of the diagonal action is a holomorphic local diffeomorphism. -/
theorem nativeDiagonalAtlas_cover (P : PeriodInput) :
    letI := (nativeTorusFamilyAtlas P).charts
    letI := (nativeDiagonalAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1
      (Quotient.mk (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))) := by
  have _c := torus_continuousConstSMul
  have _f := native_diagonal_free_proper.1
  have _pd := native_diagonal_free_proper.2
  have hc := (ComplexGeometry.Finite.properAtlas_cover (nativeTorusFamilyAtlas P) Center.Native.Γ
    (native_diagonal_holomorphic P)).1
  let _p := (nativeTorusFamilyAtlas P).charts
  let _q := (diagonalQuotientAtlas P).charts
  have _qm := (diagonalQuotientAtlas P).manifold
  obtain ⟨e, he⟩ := ComplexManifold.modelChange_identity
    (M := MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
    tripleModelEquiv
  let _s := (nativeDiagonalAtlas P).charts
  have hfun : ⇑e ∘ Quotient.mk (MulAction.orbitRel Center.Native.Γ
      (UpperHalfPlane × Center.Native.Torus 4)) =
      Quotient.mk (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4)) := by
    funext x
    rw [Function.comp_apply, ← Diffeomorph.coe_toHomeomorph, he]
    rfl
  intro x
  have h := IsLocalDiffeomorphAt.comp (hf := hc x) (hg := e.isLocalDiffeomorph _)
  rwa [hfun] at h

end Center.Native.Complex.Finite
end
