/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FiniteNeighborhoods
import Center.Native.Complex.FiniteOpenQuotient

/-!
# The overlap of the finite neighbourhoods with the open center

The closed neighbourhood `Nᵢ` of a finite cone point lies in the open center: the same-orbit map
`[(z, [x])] ↦ [(z, x)]` (`finiteToOpen`, `finiteToOpen_inclusion`, `finiteToOpen_projection`,
`finiteToOpen_mk`) is an open embedding (`finiteToOpen_openEmbedding`) and a holomorphic local
diffeomorphism for the period structure of the open center (`finiteToOpen_localBiholomorphic`).
Away from the cone point it is the identity on representatives of the regular locus
(`finite_punctured_identity`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts

private theorem chart_sourceMk_val (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4) :
    (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r p)).val =
      Center.Native.toricCuspCap.inclusion 0 (Center.Native.localTriv (Center.Native.FinitePoint.Charts.disc i r) p) :=
  rfl

private theorem mem_range_inclusion (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    q.val ∈ range (Center.Native.toricCuspCap.inclusion 0) := by
  obtain ⟨s, rfl⟩ := (Center.Native.FinitePoint.Charts.chart 0 i r).surjective q
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective (s := MulAction.orbitRel
    (Multiplicative (ZMod (Center.Native.FinitePoint.order i)))
    (Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4)) s
  exact ⟨_, (chart_sourceMk_val i r p).symm⟩

/-- The point of the open center under a point of the neighbourhood. -/
def finiteToOpen (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : Center.Native.FinitePoint.Charts.Neighborhood 0 i r → Center.Native.OpenCenter :=
  fun q => (mem_range_inclusion i r q).choose

/-- The point of the open center is included as the point of the neighbourhood. -/
theorem finiteToOpen_inclusion (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    Center.Native.toricCuspCap.inclusion 0 (finiteToOpen i r q)=q.val :=
  (mem_range_inclusion i r q).choose_spec

private theorem finiteToOpen_eq (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) (o : Center.Native.OpenCenter)
    (ho : Center.Native.toricCuspCap.inclusion 0 o = q.val) : finiteToOpen i r q = o :=
  (Center.Native.toricCuspCap.inclusion_isOpenEmbedding 0).injective
    ((finiteToOpen_inclusion i r q).trans ho.symm)

/-- The projections of the neighbourhood and of the open center agree. -/
theorem finiteToOpen_projection (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    Center.Native.baseProjection (finiteToOpen i r q)=finiteBaseToOpen i r (finiteProjection i r q) := by
  apply OnePoint.coe_injective
  rw [finiteBaseToOpen_val, ← Center.Native.toricCuspCap.projection_inclusion,
    finiteToOpen_inclusion]
  rfl

/-- On representatives the map is `[(z, [x])] ↦ [(z, x)]`. -/
theorem finiteToOpen_mk (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r) (x : Center.Native.E 4) :
    finiteToOpen i r (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r (z,Center.Native.toTorus x))) =
      Center.Native.openCenterMk (z.val,x) := by
  apply finiteToOpen_eq
  rw [chart_sourceMk_val, Center.Native.localTriv_toTorus]
  rfl

/-- The neighbourhood is an open subset of the open center. -/
theorem finiteToOpen_openEmbedding (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : IsOpenEmbedding (finiteToOpen i r) := by
  have hinc := Center.Native.toricCuspCap.inclusion_isOpenEmbedding 0
  have hval : ∀ q, Center.Native.toricCuspCap.inclusion 0 (finiteToOpen i r q) = q.val :=
    finiteToOpen_inclusion i r
  have hopen : IsOpen (Center.Native.toricProjection 0 ⁻¹'
      (Center.Native.FinitePoint.Charts.baseDisc i r : Set Center.Native.CompactBase)) :=
    (Center.Native.FinitePoint.Charts.baseDisc i r).isOpen.preimage (Center.Native.continuous_toricProjection 0)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine hinc.isEmbedding.continuous_iff.2 ?_
    have : Center.Native.toricCuspCap.inclusion 0 ∘ finiteToOpen i r = Subtype.val := funext hval
    rw [this]
    exact continuous_subtype_val
  · intro q q' h
    apply Subtype.ext
    rw [← hval q, ← hval q', h]
  · intro V hV
    have heq : finiteToOpen i r '' V = Center.Native.toricCuspCap.inclusion 0 ⁻¹' (Subtype.val '' V) := by
      ext o
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, (hval q).symm⟩
      · rintro ⟨q, hq, hqo⟩
        exact ⟨q, hq, finiteToOpen_eq i r q o hqo.symm⟩
    rw [heq]
    exact (hopen.isOpenMap_subtype_val V hV).preimage hinc.continuous

/-- The inclusion of the disc family in the marked family over `ℍ` is a holomorphic local
diffeomorphism. -/
private theorem disc_family_localDiffeo (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i) :
    letI := (finiteProductAtlas P i r).charts
    letI := (nativeTorusFamilyAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
      (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 => (p.1.val, p.2)) := by
  obtain ⟨e, he, hev⟩ := torus_restriction P.periods nativeFullLattice
    (Center.Native.FinitePoint.Charts.disc i r)
  let O : Opens (UpperHalfPlane × (Center.Native.E 4 ⧸ nativeFullLattice)) :=
    ⟨{p | p.1 ∈ Center.Native.FinitePoint.Charts.disc i r},
      (Center.Native.FinitePoint.Charts.disc i r).isOpen.preimage continuous_fst⟩
  let _td := (torusAtlas (finitePeriods P i r) nativeFullLattice).charts
  have _tdm := (torusAtlas (finitePeriods P i r) nativeFullLattice).manifold
  let _t := (torusAtlas P.periods nativeFullLattice).charts
  have _tm := (torusAtlas P.periods nativeFullLattice).manifold
  let _o := (restrictedAtlas (torusAtlas P.periods nativeFullLattice) O).charts
  have hinc := ComplexManifold.open_inclusion (E := ℂ × (Fin 2 → ℂ)) O
  let ed : Diffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ))
      (Center.Native.FinitePoint.Charts.disc i r × (Center.Native.E 4 ⧸ nativeFullLattice)) O 1 :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := he.1
      contMDiff_invFun := he.2 }
  obtain ⟨m₁, hm₁⟩ := ComplexManifold.transport_biholomorph (E := ℂ × (Fin 2 → ℂ))
    ((Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr nativeTorusHomeomorph)
  let _p := (finiteProductAtlas P i r).charts
  obtain ⟨m₂, hm₂⟩ := ComplexManifold.transport_biholomorph (E := ℂ × (Fin 2 → ℂ))
    ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph)
  let _n := (nativeTorusFamilyAtlas P).charts
  have hfun : (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 => (p.1.val, p.2)) =
      ⇑m₂ ∘ ((Subtype.val : O → UpperHalfPlane × (Center.Native.E 4 ⧸ nativeFullLattice)) ∘
        (⇑ed ∘ ⇑m₁.symm)) := by
    funext p
    obtain ⟨z, t⟩ := p
    simp only [Function.comp_apply]
    rw [← Diffeomorph.coe_toHomeomorph_symm, hm₁, ← Diffeomorph.coe_toHomeomorph, hm₂]
    show (z.val, t) = ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph) (e (z, nativeTorusHomeomorph.symm t)).val
    rw [hev]
    show (z.val, t) = (z.val, nativeTorusHomeomorph (nativeTorusHomeomorph.symm t))
    rw [Homeomorph.apply_symm_apply]
  intro p
  rw [hfun]
  exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp
    (hf := IsLocalDiffeomorphAt.comp (hf := m₁.symm.isLocalDiffeomorph _) (hg := ed.isLocalDiffeomorph _))
    (hg := hinc _)) (hg := m₂.isLocalDiffeomorph _)

/-- The map from the neighbourhood to the open center is a holomorphic local diffeomorphism. -/
theorem finiteToOpen_localBiholomorphic (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    letI := (finiteNeighborhoodAtlas P i r).charts
    letI := (periodOpenAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1
      (finiteToOpen i r) := by
  have hcov := finiteSourceAtlas_cover P i r
  have hdisc := disc_family_localDiffeo P i r
  have hdiag := nativeDiagonalAtlas_cover P
  have hΨ := nativeDiagonalHomeomorph_biholomorphic P
  let _s := (finiteSourceAtlas P i r).charts
  have _sm := (finiteSourceAtlas P i r).manifold
  obtain ⟨ch, hch⟩ := ComplexManifold.transport_biholomorph (E := EuclideanSpace ℂ (Fin 3))
    (Center.Native.FinitePoint.Charts.chart 0 i r)
  let _p := (finiteProductAtlas P i r).charts
  let _n := (finiteNeighborhoodAtlas P i r).charts
  let _f := (nativeTorusFamilyAtlas P).charts
  let _q := (nativeDiagonalAtlas P).charts
  let _o := (periodOpenAtlas P).charts
  let Ψ : Diffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3))
      (MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
      Center.Native.OpenCenter 1 :=
    { toEquiv := nativeDiagonalHomeomorph.toEquiv
      contMDiff_toFun := hΨ.1
      contMDiff_invFun := hΨ.2 }
  have hψ : ∀ p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4,
      IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (⇑ch ∘ Center.Native.FinitePoint.Charts.sourceMk i r) p :=
    fun p => IsLocalDiffeomorphAt.comp (hf := hcov p) (hg := ch.isLocalDiffeomorph _)
  have hcomp : ∀ p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4,
      IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (finiteToOpen i r ∘ (⇑ch ∘ Center.Native.FinitePoint.Charts.sourceMk i r)) p := by
    intro p
    have hfun : finiteToOpen i r ∘ (⇑ch ∘ Center.Native.FinitePoint.Charts.sourceMk i r) =
        ⇑Ψ ∘ ((Quotient.mk (MulAction.orbitRel Center.Native.Γ
          (UpperHalfPlane × Center.Native.Torus 4))) ∘
          (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 =>
            (p.1.val, p.2))) := by
      funext p
      obtain ⟨z, t⟩ := p
      obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective t
      simp only [Function.comp_apply]
      rw [← Diffeomorph.coe_toHomeomorph, hch, finiteToOpen_mk]
      exact (nativeDiagonalHomeomorph_mk z.val x).symm
    rw [hfun]
    exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hdisc p)
      (hg := hdiag _)) (hg := Ψ.isLocalDiffeomorph _)
  intro q
  obtain ⟨s, rfl⟩ := (Center.Native.FinitePoint.Charts.chart 0 i r).surjective q
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective (s := MulAction.orbitRel
    (Multiplicative (ZMod (Center.Native.FinitePoint.order i)))
    (Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4)) s
  have h := ComplexManifold.isLocalDiffeomorphAt_of_comp (hψ p) (hcomp p)
  rwa [Function.comp_apply, ← Diffeomorph.coe_toHomeomorph, hch] at h

/-- Off the cone point the representatives lie in the regular locus, and the map is the identity
on them. -/
theorem finite_punctured_identity (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r)
    (hz : z.val ≠ Center.Native.FinitePoint.Charts.point i) (x : Center.Native.E 4) :
    z.val ∈ Center.Native.regularLocus ∧
    finiteToOpen i r (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r (z,Center.Native.toTorus x))) =
      Center.Native.openCenterMk (z.val,x) :=
  ⟨Center.Native.FinitePoint.Charts.punctured_regular i r z hz, finiteToOpen_mk i r z x⟩

end Center.Native.Complex.Finite
end
