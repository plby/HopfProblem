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

Dividing `ℍ × ℝ⁴` first by the lattice translations and then by `Γ` gives the open center: the
orbit space of the diagonal action is the open center by `[(z, [x])] ↦ [(z, x)]`
(`nativeDiagonalHomeomorph`, `nativeDiagonalHomeomorph_mk`), biholomorphically for the period
structures (`nativeDiagonalHomeomorph_biholomorphic`).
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

/-- Points of `ℍ × ℝ⁴` with the same image in `ℍ × T⁴` have the same image in the open center. -/
private theorem openCenterMk_toTorus {z : UpperHalfPlane} {x x' : Center.Native.E 4}
    (h : Center.Native.toTorus x = Center.Native.toTorus x') :
    Center.Native.openCenterMk (z, x) = Center.Native.openCenterMk (z, x') := by
  obtain ⟨l, hl⟩ := Center.Native.exists_int_of_toTorus_eq h
  apply Quotient.sound
  refine MulAction.orbitRel_apply.2 ⟨⟨Center.Native.translationHomeo l,
    Center.Native.paperData.translationHomeo_mem l⟩, ?_⟩
  show Center.Native.translationHomeo l (z, x') = (z, x)
  rw [Center.Native.translationHomeo_apply, hl]
  rfl

/-- A deck transformation over `g ∈ Γ` relates the point `(z, x)` to a point over
`g • (z, [x])`. -/
private theorem openCenterMk_deck (g : Center.Native.Γ) (z : UpperHalfPlane) (x : Center.Native.E 4) :
    ∃ x' : Center.Native.E 4,
      Center.Native.toTorus x' = Center.Native.paperData.torusAction g (Center.Native.toTorus x) ∧
      Center.Native.openCenterMk (g • z, x') = Center.Native.openCenterMk (z, x) := by
  obtain ⟨d, rfl⟩ := nativeDeckProjection_surjective g
  have hd := nativeDeck_isAffineLift d
  refine ⟨(Center.Native.paperData.linRepReal (nativeDeckBase d)).mulVec x + nativeDeckShift d,
    hd.2 x, ?_⟩
  apply Quotient.sound
  refine MulAction.orbitRel_apply.2 ⟨d, ?_⟩
  have hdz : d.val (z, x) = (nativeDeckProjection d • z,
      (Center.Native.paperData.linRepReal (nativeDeckBase d)).mulVec x + nativeDeckShift d) :=
    hd.1 (z, x)
  show d.val (z, x) = _
  rw [hdz]

private def diagonalLift : Center.Native.Torus 4 → Center.Native.E 4 :=
  fun t => (Center.Native.toTorus_surjective t).choose

private theorem diagonalLift_spec (t : Center.Native.Torus 4) :
    Center.Native.toTorus (diagonalLift t) = t :=
  (Center.Native.toTorus_surjective t).choose_spec

/-- The map from the diagonal orbit space to the open center. -/
private def diagonalToOpen :
    MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4) →
      Center.Native.OpenCenter :=
  Quotient.lift (fun p : UpperHalfPlane × Center.Native.Torus 4 =>
      Center.Native.openCenterMk (p.1, diagonalLift p.2)) (fun p q h => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    obtain ⟨x', hx', he⟩ := openCenterMk_deck g q.1 (diagonalLift q.2)
    show Center.Native.openCenterMk (g • q.1, diagonalLift (g • q.2)) = _
    rw [← he]
    apply openCenterMk_toTorus
    rw [hx', diagonalLift_spec, diagonalLift_spec, nativeTorusAction_formula])

/-- The map from the open center to the diagonal orbit space. -/
private def openToDiagonal : Center.Native.OpenCenter →
    MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4) :=
  Quotient.lift (fun p : Center.Native.Total 4 => Quotient.mk _ (p.1, Center.Native.toTorus p.2))
    (fun p q h => by
      obtain ⟨d, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      have hd := nativeDeck_isAffineLift d
      apply Quotient.sound
      refine MulAction.orbitRel_apply.2 ⟨nativeDeckProjection d, ?_⟩
      show (nativeDeckProjection d • q.1, nativeDeckProjection d • Center.Native.toTorus q.2) =
        ((d.val q).1, Center.Native.toTorus (d.val q).2)
      rw [hd.1 q, nativeTorusAction_formula]
      exact Prod.ext rfl (hd.2 q.2).symm)

/-- The orbit space of the diagonal action is the open center. -/
def nativeDiagonalHomeomorph :
    MulAction.orbitRel.Quotient Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4) ≃ₜ
      Center.Native.OpenCenter :=
  have hq : Topology.IsQuotientMap (fun p : Center.Native.Total 4 =>
      (Quotient.mk (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
        (p.1, Center.Native.toTorus p.2))) := by
    have hp : IsOpenMap (fun p : Center.Native.Total 4 => (p.1, Center.Native.toTorus p.2)) :=
      IsOpenMap.id.prodMap Center.Native.isOpenMap_toTorus
    have hpq : Topology.IsQuotientMap (fun p : Center.Native.Total 4 => (p.1, Center.Native.toTorus p.2)) :=
      hp.isQuotientMap (continuous_fst.prodMk (Center.Native.continuous_toTorus.comp continuous_snd))
        (fun y => ⟨(y.1, diagonalLift y.2), Prod.ext rfl (diagonalLift_spec y.2)⟩)
    exact (isQuotientMap_quotient_mk').comp hpq
  { toFun := diagonalToOpen
    invFun := openToDiagonal
    left_inv := fun y => by
      induction y using Quotient.inductionOn with
      | h p =>
      show Quotient.mk _ (p.1, Center.Native.toTorus (diagonalLift p.2)) = Quotient.mk _ p
      rw [diagonalLift_spec]
    right_inv := fun y => by
      induction y using Quotient.inductionOn with
      | h p =>
      show Center.Native.openCenterMk (p.1, diagonalLift (Center.Native.toTorus p.2)) =
        Center.Native.openCenterMk p
      exact openCenterMk_toTorus (diagonalLift_spec _)
    continuous_toFun := by
      refine hq.continuous_iff.2 ?_
      have hfun : diagonalToOpen ∘ (fun p : Center.Native.Total 4 =>
          (Quotient.mk (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
            (p.1, Center.Native.toTorus p.2))) = Center.Native.openCenterMk := by
        funext p
        exact openCenterMk_toTorus (diagonalLift_spec _)
      rw [hfun]
      exact Center.Native.paperData.continuous_openCenterMk
    continuous_invFun := Continuous.quotient_lift
      (continuous_quotient_mk'.comp (continuous_fst.prodMk
        (Center.Native.continuous_toTorus.comp continuous_snd))) _ }

/-- The identification on representatives: `[(z, [x])] ↦ [(z, x)]`. -/
theorem nativeDiagonalHomeomorph_mk (z : UpperHalfPlane) (x : Center.Native.E 4) :
    nativeDiagonalHomeomorph (Quotient.mk _ (z,Center.Native.toTorus x)) =
      Center.Native.openCenterMk (z,x) :=
  openCenterMk_toTorus (diagonalLift_spec _)

/-- The deck transformations are holomorphic for the period structure on `ℍ × ℝ⁴` with model
`ℂ³`. -/
private theorem deck_total_holomorphic (P : PeriodInput) (g : Center.Native.DeckGroup) :
    Hol (periodTotalAtlas P).charts (periodTotalAtlas P).charts
      (fun p : Center.Native.Total 4 => g • p) := by
  have h := deck_holomorphic P g
  have h₁ := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).1
  have h₂ := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).2
  show Hol (periodTotalAtlas P).charts (periodTotalAtlas P).charts
    (id ∘ ((fun p : Center.Native.Total 4 => g • p) ∘ id))
  exact holComp _ _ _ h₁ (holComp _ _ _ h h₂)

/-- The projection to the open center is a holomorphic local diffeomorphism. -/
private theorem openCenterMk_localDiffeo (P : PeriodInput) :
    letI := (periodTotalAtlas P).charts
    letI := (periodOpenAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
      Center.Native.openCenterMk := by
  let _t := (periodTotalAtlas P).charts
  have _tm := (periodTotalAtlas P).manifold
  exact (ComplexManifold.quotient_isManifold Center.Native.isQuotientCoveringMap_openCenterMk
    (deck_total_holomorphic P)).2

/-- The composite `ℍ × ℝ⁴ → ℍ × T⁴ →` diagonal orbit space is a holomorphic local
diffeomorphism. -/
private theorem diagonalMk_localDiffeo (P : PeriodInput) :
    letI := (vectorAtlas P.periods).charts
    letI := (nativeDiagonalAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
      (fun p : Center.Native.Total 4 => (Quotient.mk (MulAction.orbitRel Center.Native.Γ
        (UpperHalfPlane × Center.Native.Torus 4)) (p.1, Center.Native.toTorus p.2))) := by
  have hcov := nativeDiagonalAtlas_cover P
  let _v := (vectorAtlas P.periods).charts
  have _vm := (vectorAtlas P.periods).manifold
  let _t := (torusAtlas P.periods nativeFullLattice).charts
  have _tm := (torusAtlas P.periods nativeFullLattice).manifold
  have htor : IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
      (fun p : UpperHalfPlane × Center.Native.E 4 => (p.1, nativeFullLattice.mkQ p.2)) := by
    let _f := fibreTranslation (B := UpperHalfPlane) nativeFullLattice.toAddSubgroup
    exact (ComplexManifold.quotient_isManifold (lattice_isQuotientCoveringMap nativeFullLattice)
      (fun g => (constant_translation P.periods _).1)).2
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := ℂ × (Fin 2 → ℂ))
    ((Homeomorph.refl UpperHalfPlane).prodCongr nativeTorusHomeomorph)
  let _p := (nativeTorusFamilyAtlas P).charts
  let _q := (nativeDiagonalAtlas P).charts
  have hfun : ((Quotient.mk (MulAction.orbitRel Center.Native.Γ
      (UpperHalfPlane × Center.Native.Torus 4))) ∘ ⇑e) ∘
        (fun p : UpperHalfPlane × Center.Native.E 4 => (p.1, nativeFullLattice.mkQ p.2)) =
      (fun p : Center.Native.Total 4 => (Quotient.mk (MulAction.orbitRel Center.Native.Γ
        (UpperHalfPlane × Center.Native.Torus 4)) (p.1, Center.Native.toTorus p.2))) := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, ← Diffeomorph.coe_toHomeomorph, he]
    rfl
  intro p
  have h := IsLocalDiffeomorphAt.comp (hf := htor p)
    (hg := IsLocalDiffeomorphAt.comp (hf := e.isLocalDiffeomorph _) (hg := hcov _))
  rwa [hfun] at h

/-- The identification of the diagonal orbit space with the open center is biholomorphic for the
period structures. -/
theorem nativeDiagonalHomeomorph_biholomorphic (P : PeriodInput) :
    Bihol (nativeDiagonalAtlas P).charts (periodOpenAtlas P).charts nativeDiagonalHomeomorph := by
  have hφ := diagonalMk_localDiffeo P
  have hmk := openCenterMk_localDiffeo P
  have hv := openCenterMk_holomorphic P
  have hid := (hol_modelChange (vectorAtlas P.periods) tripleModelEquiv).2
  let _v := (vectorAtlas P.periods).charts
  let _t := (periodTotalAtlas P).charts
  let _q := (nativeDiagonalAtlas P).charts
  let _o := (periodOpenAtlas P).charts
  constructor
  · show ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
      nativeDiagonalHomeomorph
    intro y
    induction y using Quotient.inductionOn with
    | h q =>
    obtain ⟨z, t⟩ := q
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (nativeDiagonalHomeomorph ∘ (fun p : Center.Native.Total 4 => (Quotient.mk
          (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
            (p.1, Center.Native.toTorus p.2)))) (z, diagonalLift t) := by
      have hfun : nativeDiagonalHomeomorph ∘ (fun p : Center.Native.Total 4 => (Quotient.mk
          (MulAction.orbitRel Center.Native.Γ (UpperHalfPlane × Center.Native.Torus 4))
            (p.1, Center.Native.toTorus p.2))) = Center.Native.openCenterMk := by
        funext p
        exact nativeDiagonalHomeomorph_mk p.1 p.2
      rw [hfun]
      exact hv _
    have h := ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hφ _) hcomp
    rwa [show (z, Center.Native.toTorus (diagonalLift t)) = (z, t) from
      Prod.ext rfl (diagonalLift_spec t)] at h
  · show ContMDiff 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
      nativeDiagonalHomeomorph.symm
    intro w
    induction w using Quotient.inductionOn with
    | h p =>
    have hcomp : ContMDiffAt 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1
        (nativeDiagonalHomeomorph.symm ∘ Center.Native.openCenterMk) p := by
      have hfun : nativeDiagonalHomeomorph.symm ∘ Center.Native.openCenterMk =
          (fun p : Center.Native.Total 4 => (Quotient.mk (MulAction.orbitRel Center.Native.Γ
            (UpperHalfPlane × Center.Native.Torus 4)) (p.1, Center.Native.toTorus p.2))) ∘ id := by
        funext p
        rfl
      rw [hfun]
      exact hφ.contMDiff.contMDiffAt.comp p (hid p)
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hmk p) hcomp

end Center.Native.Complex.Finite
end
