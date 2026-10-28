/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.FinitePeriods
import Lib.Geometry.Complex.DiscQuotient
import Center.Native.Complex.PeriodFamily

/-!
# Complex structures on the native finite cone-point neighbourhoods

Over the disc `Dᵢ` of radius `r` about the cone point `pᵢ` the restricted period family gives the
torus family `Dᵢ × (ℝ⁴ ⧸ Λ)`, marked as `Dᵢ × T⁴` (`finiteProductAtlas`,
`finiteProductAtlas_marking`). The stabilizer `Cᵢ` of `pᵢ` acts on it freely by the native affine
biholomorphisms, so the chart source `(Dᵢ × T⁴)/Cᵢ` and, through the native chart, the closed
neighbourhood `Nᵢ` carry complex structures (`finiteSourceAtlas`, `finiteSourceAtlas_cover`,
`finiteNeighborhoodAtlas`, `finite_chart_biholomorphic`).

The Cayley coordinate at `pᵢ` is a rotation chart of `ℍ` for the stabilizer, so `[z] ↦ C(z)^{mᵢ}`
is a holomorphic coordinate of the coarse base `ℍ/Γ` on the base disc (`finiteBaseAtlas`,
`finiteBaseToOpen`, `finiteBaseToOpen_val`, `finiteBaseToOpen_localBiholomorphic`,
`coarseDiscCoordinate`, `coarseDiscCoordinate_formula`, `coarseDiscCoordinate_biholomorphic`), in
which the native projection is holomorphic (`finiteProjection`, `finite_projection_holomorphic`).
In charts whose first coordinate is the Cayley coordinate of a representative the projection is the
`mᵢ`-th power of that coordinate (`native_finite_multiplicity`), so the reduced central fibre is a
complex surface with holomorphic inclusion (`native_reduced_fibre`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace Center.Native.Complex.Finite
open ComplexGeometry
open Center.Native.FinitePoint Center.Native.FinitePoint.Charts
/-- The product complex structure on `Dᵢ × T⁴`, transported from the torus family of the
restricted period family through the native marking `ℝ⁴ ⧸ Λ ≅ T⁴`. -/
def finiteProductAtlas (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Atlas (ℂ × (Fin 2 → ℂ)) (Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4) :=
  letI := (torusAtlas (finitePeriods P i r) nativeFullLattice).charts
  haveI := (torusAtlas (finitePeriods P i r) nativeFullLattice).manifold
  { charts := ManifoldAtlasTransport.chartedSpace
      ((Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr nativeTorusHomeomorph)
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1 _ }

/-- The native marking is a biholomorphism of the torus family onto the product structure. -/
theorem finiteProductAtlas_marking (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Bihol (torusAtlas (finitePeriods P i r) nativeFullLattice).charts
      (finiteProductAtlas P i r).charts ((Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr nativeTorusHomeomorph) := by
  let _t := (torusAtlas (finitePeriods P i r) nativeFullLattice).charts
  have _tm := (torusAtlas (finitePeriods P i r) nativeFullLattice).manifold
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := ℂ × (Fin 2 → ℂ))
    ((Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr nativeTorusHomeomorph)
  let _p := (finiteProductAtlas P i r).charts
  refine ⟨?_, ?_⟩
  · have h := e.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, he] at h
    exact h
  · have h := e.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, he] at h
    exact h

/-- The stabilizer acts on the disc by biholomorphisms. -/
private theorem disc_biholomorphic (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    Bihol (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)).charts
      (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)).charts
      (Homeomorph.smul c) := by
  have hv := restriction_holomorphic baseAtlas (Center.Native.FinitePoint.Charts.disc i r)
  have hd : ∀ c : Multiplicative (ZMod (Center.Native.FinitePoint.order i)),
      Hol (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)).charts
        (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)).charts
        (fun z : Center.Native.FinitePoint.Charts.disc i r => c • z) := by
    intro c
    refine (hol_restricted_iff baseAtlas (Center.Native.FinitePoint.Charts.disc i r)
      (restrictedAtlas baseAtlas (Center.Native.FinitePoint.Charts.disc i r)) _).2 ?_
    show Hol _ _ ((fun z : UpperHalfPlane => factor i c • z) ∘
      (Subtype.val : Center.Native.FinitePoint.Charts.disc i r → UpperHalfPlane))
    exact hol_comp_explicit _ _ _ (gamma_holomorphic (factor i c)) hv
  exact ⟨hd c, hd c⁻¹⟩

/-- A translation covering the torus action of the generator power `factor i c`. -/
private def sourceShift (i : Fin 2) (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    Center.Native.E 4 :=
  (native_torus_shift (factor i c)).choose

private theorem sourceShift_spec (i : Fin 2)
    (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) (x : Center.Native.E 4) :
    Center.Native.toTorus (nativeLinearEquiv (factor i c) x + sourceShift i c) =
      Center.Native.paperData.torusAction (factor i c) (Center.Native.toTorus x) :=
  (native_torus_shift (factor i c)).choose_spec x

private theorem nativeTorusHomeomorph_symm_toTorus (x : Center.Native.E 4) :
    nativeTorusHomeomorph.symm (Center.Native.toTorus x) = nativeFullLattice.mkQ x := by
  rw [Homeomorph.symm_apply_eq, nativeTorusHomeomorph_mk]

/-- The stabilizer acts holomorphically on the product structure. -/
private theorem source_action_holomorphic (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    Hol (finiteProductAtlas P i r).charts (finiteProductAtlas P i r).charts
      (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 => c • p) := by
  obtain ⟨e, he, hmk, -⟩ := ComplexGeometry.Finite.constant_affine (finitePeriods P i r) nativeFullLattice
    (Homeomorph.smul c) (disc_biholomorphic i r c) (nativeLinearEquiv (factor i c))
    (native_lattice_iff (factor i c)) (finitePeriods_covariance P i r c) (sourceShift i c)
  have hm := finiteProductAtlas_marking P i r
  set h := (Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr
    nativeTorusHomeomorph
  have heq : (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 => c • p) =
      h ∘ e ∘ h.symm := by
    funext p
    obtain ⟨z, t⟩ := p
    obtain ⟨x, rfl⟩ := Center.Native.toTorus_surjective t
    have h₁ : h.symm (z, Center.Native.toTorus x) = (z, nativeFullLattice.mkQ x) := by
      show (z, nativeTorusHomeomorph.symm (Center.Native.toTorus x)) = _
      rw [nativeTorusHomeomorph_symm_toTorus]
    rw [Function.comp_apply, Function.comp_apply, h₁, hmk]
    show (c • z, cyclicAction i c (Center.Native.toTorus x)) =
      (c • z, nativeTorusHomeomorph (nativeFullLattice.mkQ _))
    rw [nativeTorusHomeomorph_mk, sourceShift_spec, torusAction_factor]
  rw [heq]
  exact hol_comp_explicit _ _ _ hm.1 (hol_comp_explicit _ _ _ he.1 hm.2)

/-- The finite quotient structure on the chart source, before the change of model. -/
private def sourceQuotientAtlas (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i) :
    Atlas (ℂ × (Fin 2 → ℂ)) (Center.Native.FinitePoint.Charts.ChartSource i r) :=
  ComplexGeometry.Finite.finiteAtlas (finiteProductAtlas P i r)
    (Multiplicative (ZMod (Center.Native.FinitePoint.order i))) (source_action_holomorphic P i r)
    (source_free i r)

/-- The complex structure on the chart source `(Dᵢ × T⁴)/Cᵢ`, the quotient of the product structure
by the free holomorphic action of the stabilizer. -/
def finiteSourceAtlas (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Atlas (EuclideanSpace ℂ (Fin 3)) (Center.Native.FinitePoint.Charts.ChartSource i r) :=
  letI := (sourceQuotientAtlas P i r).charts
  haveI := (sourceQuotientAtlas P i r).manifold
  { charts := ComplexManifold.modelChange tripleModelEquiv
    manifold := ComplexManifold.modelChange_isManifold tripleModelEquiv }

/-- The quotient map of the chart source is a holomorphic local diffeomorphism. -/
theorem finiteSourceAtlas_cover (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    letI := (finiteProductAtlas P i r).charts
    letI := (finiteSourceAtlas P i r).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,EuclideanSpace ℂ (Fin 3)) 1 (Center.Native.FinitePoint.Charts.sourceMk i r) := by
  have hc := (ComplexGeometry.Finite.finiteAtlas_cover (finiteProductAtlas P i r)
    (Multiplicative (ZMod (Center.Native.FinitePoint.order i))) (source_action_holomorphic P i r)
    (source_free i r)).1
  let _p := (finiteProductAtlas P i r).charts
  let _q := (sourceQuotientAtlas P i r).charts
  have _qm := (sourceQuotientAtlas P i r).manifold
  obtain ⟨e, he⟩ := ComplexManifold.modelChange_identity
    (M := Center.Native.FinitePoint.Charts.ChartSource i r) tripleModelEquiv
  let _s := (finiteSourceAtlas P i r).charts
  have hfun : ⇑e ∘ Center.Native.FinitePoint.Charts.sourceMk i r =
      Center.Native.FinitePoint.Charts.sourceMk i r := by
    funext x
    rw [Function.comp_apply, ← Diffeomorph.coe_toHomeomorph, he]
    rfl
  intro x
  have h := IsLocalDiffeomorphAt.comp (hf := hc x) (hg := e.isLocalDiffeomorph _)
  rwa [hfun] at h

/-- The complex structure on the closed neighbourhood `Nᵢ`, transported from the chart source
through the native chart. -/
def finiteNeighborhoodAtlas (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Atlas (EuclideanSpace ℂ (Fin 3)) (Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :=
  letI := (finiteSourceAtlas P i r).charts
  haveI := (finiteSourceAtlas P i r).manifold
  { charts := ManifoldAtlasTransport.chartedSpace (Center.Native.FinitePoint.Charts.chart 0 i r)
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 3)) 1 _ }

/-- The native chart is a biholomorphism of the chart source onto the neighbourhood. -/
theorem finite_chart_biholomorphic (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Bihol (finiteSourceAtlas P i r).charts (finiteNeighborhoodAtlas P i r).charts (Center.Native.FinitePoint.Charts.chart 0 i r) := by
  let _s := (finiteSourceAtlas P i r).charts
  have _sm := (finiteSourceAtlas P i r).manifold
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := EuclideanSpace ℂ (Fin 3))
    (Center.Native.FinitePoint.Charts.chart 0 i r)
  let _n := (finiteNeighborhoodAtlas P i r).charts
  refine ⟨?_, ?_⟩
  · have h := e.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, he] at h
    exact h
  · have h := e.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, he] at h
    exact h

/-! ### The Cayley rotation chart of the coarse base -/

private theorem norm_lt_one_of_mem {i : Fin 2} {r : Center.Native.FinitePoint.Charts.Radius i}
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (cayleyRadius i r)) : w ∈ ComplexGeometry.Finite.discOpen 1 :=
  (mem_discOpen_iff _ _).2 ((mem_discOpen_iff _ _).1 hw |>.trans (cayleyRadius_lt_one i r))

attribute [local instance 100] Classical.propDecidable in
/-- The Cayley coordinate of the disc `Dᵢ`, as a partial homeomorphism of `ℍ` onto the disc of
radius `tanh(r/2)`. -/
private def cayleyCoordinate (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    OpenPartialHomeomorph UpperHalfPlane ℂ where
  toFun z := (ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val
  invFun w := if hw : w ∈ Metric.ball (0 : ℂ) (cayleyRadius i r) then
    (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm ⟨w, norm_lt_one_of_mem hw⟩
    else point i
  source := (Center.Native.FinitePoint.Charts.disc i r : Set UpperHalfPlane)
  target := Metric.ball (0 : ℂ) (cayleyRadius i r)
  map_source' z hz := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_disc_iff_cayley i r z).1 hz
  map_target' w hw := by
    simp only [dif_pos hw]
    rw [SetLike.mem_coe, mem_disc_iff_cayley, Homeomorph.apply_symm_apply]
    rwa [Metric.mem_ball, dist_zero_right] at hw
  left_inv' z hz := by
    have hw : (ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val ∈
        Metric.ball (0 : ℂ) (cayleyRadius i r) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_disc_iff_cayley i r z).1 hz
    simp only [dif_pos hw, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  right_inv' w hw := by
    simp only [dif_pos hw, Homeomorph.apply_symm_apply]
  open_source := (Center.Native.FinitePoint.Charts.disc i r).isOpen
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (continuous_subtype_val.comp
    (ComplexGeometry.Finite.cayleyHomeomorph (point i)).continuous).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Metric.ball (0 : ℂ) (cayleyRadius i r)).domRestrict (fun w => if hw : w ∈ Metric.ball (0 : ℂ) (cayleyRadius i r) then
        (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm ⟨w, norm_lt_one_of_mem hw⟩
        else point i) = fun w => (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm
          ⟨w.val, norm_lt_one_of_mem w.property⟩ := by
      funext w
      simp only [Set.domRestrict_apply, dif_pos w.property]
    rw [this]
    exact (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _)

attribute [local instance 100] Classical.propDecidable in
private theorem cayleyCoordinate_symm_apply (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (cayleyRadius i r)) :
    (cayleyCoordinate i r).symm w =
      (ComplexGeometry.Finite.cayleyHomeomorph (point i)).symm ⟨w, norm_lt_one_of_mem hw⟩ := by
  show (if hw : w ∈ Metric.ball (0 : ℂ) (cayleyRadius i r) then _ else point i) = _
  rw [dif_pos hw]

/-- The positive multiplier as a unit. -/
private def multiplierUnit (i : Fin 2) : ℂˣ :=
  ((native_multiplier_primitive i).isUnit (Center.Native.FinitePoint.order_pos i).ne').unit

/-- The character `c ↦ ζᵢ^c` of the cyclic group of order `mᵢ`. -/
private def rootCharacter (i : Fin 2) : Multiplicative (ZMod (Center.Native.FinitePoint.order i)) →* ℂˣ :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift (Center.Native.FinitePoint.order i)
      ⟨zmultiplesHom (Additive ℂˣ) (Additive.ofMul (multiplierUnit i)), by
        rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow]
        apply congrArg Additive.ofMul
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, multiplierUnit, IsUnit.unit_spec,
          (native_multiplier_primitive i).pow_eq_one, Units.val_one]⟩)

private theorem rootCharacter_apply (i : Fin 2) (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    (rootCharacter i c : ℂ) = nativeMultiplier i ^ (Multiplicative.toAdd c).val := by
  have hc : c = Multiplicative.ofAdd (((Multiplicative.toAdd c).val : ℤ) : ZMod (Center.Native.FinitePoint.order i)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  conv_lhs => rw [hc]
  simp only [rootCharacter, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, toMul_ofMul,
    Units.val_pow_eq_pow_val, multiplierUnit, IsUnit.unit_spec]

/-- The character of the stabilizer: the generator acts by the positive multiplier. -/
private def cayleyCharacter (i : Fin 2) : MulAction.stabilizer Center.Native.Γ (point i) →* ℂˣ :=
  (rootCharacter i).comp (stabilizerEquiv i).symm.toMonoidHom

private theorem cayleyCharacter_equiv (i : Fin 2)
    (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i))) :
    (cayleyCharacter i (stabilizerEquiv i c) : ℂ) = nativeMultiplier i ^ (Multiplicative.toAdd c).val := by
  simp only [cayleyCharacter, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  exact rootCharacter_apply i c

/-- The generator powers act in the Cayley coordinate by the powers of the multiplier. -/
private theorem cayley_factor (i : Fin 2) (c : Multiplicative (ZMod (Center.Native.FinitePoint.order i)))
    (z : UpperHalfPlane) :
    (ComplexGeometry.Finite.cayleyHomeomorph (point i) (factor i c • z)).val =
      nativeMultiplier i ^ (Multiplicative.toAdd c).val *
        (ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val := by
  rw [factor_apply]
  generalize (Multiplicative.toAdd c).val = k
  induction k generalizing z with
  | zero => rw [pow_zero, pow_zero, one_smul, one_mul]
  | succ k ih => rw [pow_succ, mul_smul, ih, native_positive_rotation, pow_succ, mul_assoc]

private theorem cayleyCoordinate_apply (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (z : UpperHalfPlane) :
    cayleyCoordinate i r z = (ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val := rfl

private theorem cayleyCoordinate_equivariant (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (h : MulAction.stabilizer Center.Native.Γ (point i)) (p : UpperHalfPlane) :
    cayleyCoordinate i r (h.val • p) = (cayleyCharacter i h : ℂ) * cayleyCoordinate i r p := by
  obtain ⟨c, rfl⟩ := (stabilizerEquiv i).surjective h
  rw [cayleyCharacter_equiv, cayleyCoordinate_apply, cayleyCoordinate_apply, stabilizerEquiv_val,
    cayley_factor]

private theorem multiplier_pow_mod (i : Fin 2) (k : ℕ) :
    nativeMultiplier i ^ (k % Center.Native.FinitePoint.order i) = nativeMultiplier i ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k (Center.Native.FinitePoint.order i), pow_add, pow_mul,
    (native_multiplier_primitive i).pow_eq_one, one_pow, mul_one]

private theorem cayleyRadius_pos (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    0 < cayleyRadius i r := by
  have h := Real.strictMono_tanh (half_pos r.property.1)
  rwa [Real.tanh_zero] at h

/-- The Cayley coordinate at `pᵢ` is a rotation chart of `ℍ` for the stabilizer of `pᵢ`. -/
private def cayleyRotationChart (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    RotationChart (G := Center.Native.Γ) baseAtlas (point i) (cayleyCoordinate i r) where
  coordinate := cayleyCoordinate i r
  center := point_mem_disc i r
  value_center := by
    rw [cayleyCoordinate_apply, ComplexGeometry.Finite.cayleyHomeomorph_formula, sub_self, zero_div]
  radius := cayleyRadius i r
  radius_pos := cayleyRadius_pos i r
  target := rfl
  source_in_chart := subset_refl _
  invariant h p hp := by
    obtain ⟨c, hc⟩ := factor_surjective_stabilizer i h
    rw [← hc]
    exact factor_smul_mem_disc i r c hp
  precise g hg := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hgp⟩ := hg
    exact mem_stabilizer_of_smul_mem_disc i r hp hgp
  holomorphic := by
    have hc := ComplexGeometry.Finite.cayleyHomeomorph_biholomorphic (point i)
    have hv := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
      (ComplexGeometry.Finite.discOpen 1)
    have h := hol_comp_explicit _ _ _ hv hc.1
    exact (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 _).contMDiffOn
  inverse_holomorphic := by
    have hc := ComplexGeometry.Finite.cayleyHomeomorph_biholomorphic (point i)
    have hvρ := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
      (ComplexGeometry.Finite.discOpen (cayleyRadius i r))
    have hincl : Hol (ComplexGeometry.Finite.discAtlas (cayleyRadius i r)).charts
        (ComplexGeometry.Finite.discAtlas 1).charts
        (fun w : ComplexGeometry.Finite.discOpen (cayleyRadius i r) =>
          (⟨w.val, norm_lt_one_of_mem w.property⟩ : ComplexGeometry.Finite.discOpen 1)) :=
      (hol_restricted_iff (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
        (ComplexGeometry.Finite.discOpen 1) (ComplexGeometry.Finite.discAtlas (cayleyRadius i r))
        _).2 hvρ
    have h := hol_comp_explicit _ _ _ hc.2 hincl
    let _b := baseAtlas.charts
    show ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) 1 (cayleyCoordinate i r).symm
      (ComplexGeometry.Finite.discOpen (cayleyRadius i r))
    refine (ComplexManifold.holomorphic_on_open_iff (ComplexGeometry.Finite.discOpen (cayleyRadius i r))
      (cayleyCoordinate i r).symm).2 ?_
    refine (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 _).congr fun w => ?_
    exact cayleyCoordinate_symm_apply i r w.property
  normalized := by
    refine (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (cayleyRadius_pos i r))]
      with w hw
    exact (cayleyCoordinate i r).right_inv hw
  character := cayleyCharacter i
  character_deriv h := by
    have hev : (fun z => cayleyCoordinate i r (h.val • (cayleyCoordinate i r).symm z)) =ᶠ[𝓝 0]
        fun z => (cayleyCharacter i h : ℂ) * z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (cayleyRadius_pos i r))]
        with w hw
      rw [cayleyCoordinate_equivariant, (cayleyCoordinate i r).right_inv hw]
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id (0 : ℂ)).const_mul _).deriv.trans (mul_one _)).symm
  equivariant h p _ := cayleyCoordinate_equivariant i r h p
  order := Center.Native.FinitePoint.order i
  order_pos := Center.Native.FinitePoint.order_pos i
  effective_image z := by
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨c, rfl⟩ := (stabilizerEquiv i).surjective h
      rw [cayleyCharacter_equiv, ← pow_mul, mul_comm, pow_mul,
        (native_multiplier_primitive i).pow_eq_one, one_pow]
    · intro hz
      obtain ⟨k, -, hk⟩ := (native_multiplier_primitive i).eq_pow_of_pow_eq_one hz
      refine ⟨stabilizerEquiv i (Multiplicative.ofAdd (k : ZMod (Center.Native.FinitePoint.order i))), ?_⟩
      rw [cayleyCharacter_equiv, toAdd_ofAdd, ZMod.val_natCast, multiplier_pow_mod, hk]
  finite_stabilizer := Finite.of_equiv _ (stabilizerEquiv i).toEquiv
  average := by
    intro p _
    have _f : Finite (MulAction.stabilizer Center.Native.Γ (point i)) :=
      Finite.of_equiv _ (stabilizerEquiv i).toEquiv
    let _t := Fintype.ofFinite (MulAction.stabilizer Center.Native.Γ (point i))
    have hne : ∀ h : MulAction.stabilizer Center.Native.Γ (point i), (cayleyCharacter i h : ℂ) ≠ 0 :=
      fun h => Units.ne_zero _
    simp only [cayleyCoordinate_equivariant]
    rw [Finset.sum_congr rfl (fun h _ => inv_mul_cancel_left₀ (hne h) (cayleyCoordinate i r p)),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The chart of the coarse base `ℍ/Γ` at `[pᵢ]` given by the Cayley rotation chart:
`[z] ↦ C(z)^{mᵢ}`. -/
private def coarseChart (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    OpenPartialHomeomorph Center.Native.BaseOrbifold ℂ :=
  surfaceOrbitChart baseAtlas (cayleyRotationChart i r)

private theorem coarseChart_source (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    (coarseChart i r).source = Center.Native.baseMk '' (Center.Native.FinitePoint.Charts.disc i r : Set UpperHalfPlane) :=
  surfaceOrbitChart_source baseAtlas (cayleyRotationChart i r)

private theorem coarseChart_apply (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    {z : UpperHalfPlane} (hz : z ∈ Center.Native.FinitePoint.Charts.disc i r) :
    coarseChart i r (Center.Native.baseMk z) =
      (ComplexGeometry.Finite.cayleyHomeomorph (point i) z).val ^ Center.Native.FinitePoint.order i :=
  surfaceOrbitChart_apply baseAtlas (cayleyRotationChart i r) hz

private theorem coarseChart_holomorphic (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    HolOn coarseBaseAtlas.charts (inferInstance : ChartedSpace ℂ ℂ) (coarseChart i r)
      (coarseChart i r).source ∧
    HolOn (inferInstance : ChartedSpace ℂ ℂ) coarseBaseAtlas.charts (coarseChart i r).symm
      (coarseChart i r).target :=
  surfaceOrbitChart_holomorphic baseAtlas gamma_holomorphic (cayleyRotationChart i r)

/-- Every point of the disc of radius `ρ^m` is the `m`-th power of a point of the disc of
radius `ρ`. -/
private theorem exists_root (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) {w : ℂ}
    (hw : w ∈ ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i)) :
    ∃ z ∈ Metric.ball (0 : ℂ) (cayleyRadius i r), z ^ Center.Native.FinitePoint.order i = w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (Center.Native.FinitePoint.order_pos i)
  refine ⟨z, ?_, hz⟩
  rw [mem_discOpen_iff, ← hz, norm_pow] at hw
  rw [Metric.mem_ball, dist_zero_right]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (cayleyRadius_pos i r).le
    (Center.Native.FinitePoint.order_pos i).ne').1 hw

private theorem coarseChart_target_mem (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) {w : ℂ}
    (hw : w ∈ ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i)) :
    w ∈ (coarseChart i r).target ∧ (coarseChart i r).symm w ∈ (coarseChart i r).source := by
  obtain ⟨z, hz, rfl⟩ := exists_root i r hw
  have hzt : z ∈ (cayleyCoordinate i r).target := hz
  have hsrc : (cayleyCoordinate i r).symm z ∈ Center.Native.FinitePoint.Charts.disc i r :=
    (cayleyCoordinate i r).map_target hzt
  have hsym : (coarseChart i r).symm (z ^ Center.Native.FinitePoint.order i) =
      Center.Native.baseMk ((cayleyCoordinate i r).symm z) :=
    surfaceOrbitChart_symm_pow baseAtlas (cayleyRotationChart i r) hz
  have hmem : Center.Native.baseMk ((cayleyCoordinate i r).symm z) ∈ (coarseChart i r).source := by
    rw [coarseChart_source]
    exact ⟨_, hsrc, rfl⟩
  refine ⟨?_, hsym ▸ hmem⟩
  have h := (coarseChart i r).map_source hmem
  rwa [coarseChart_apply i r hsrc, ← cayleyCoordinate_apply, (cayleyCoordinate i r).right_inv hzt] at h

private theorem coarseChart_source_mem (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    {y : Center.Native.BaseOrbifold} (hy : y ∈ (coarseChart i r).source) :
    coarseChart i r y ∈ ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i) := by
  rw [coarseChart_source] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [coarseChart_apply i r hz, mem_discOpen_iff, norm_pow]
  exact pow_lt_pow_left₀ ((mem_disc_iff_cayley i r z).1 hz) (norm_nonneg _)
    (Center.Native.FinitePoint.order_pos i).ne'

private theorem baseDisc_spec (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (b : Center.Native.FinitePoint.Charts.baseDisc i r) :
    ∃ y : Center.Native.BaseOrbifold, y ∈ (coarseChart i r).source ∧ (y : Center.Native.CompactBase) = b.val := by
  obtain ⟨y, hy, hyb⟩ := b.property
  exact ⟨y, (coarseChart_source i r).symm ▸ hy, hyb⟩

private theorem coe_mem_baseDisc (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    {y : Center.Native.BaseOrbifold} (hy : y ∈ (coarseChart i r).source) :
    (y : Center.Native.CompactBase) ∈ Center.Native.FinitePoint.Charts.baseDisc i r :=
  ⟨y, (coarseChart_source i r) ▸ hy, rfl⟩

/-- The point of `ℍ/Γ` under a point of the base disc. -/
private def baseDiscPoint (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (b : Center.Native.FinitePoint.Charts.baseDisc i r) : Center.Native.BaseOrbifold :=
  (baseDisc_spec i r b).choose

private theorem baseDiscPoint_spec (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (b : Center.Native.FinitePoint.Charts.baseDisc i r) :
    baseDiscPoint i r b ∈ (coarseChart i r).source ∧
      (baseDiscPoint i r b : Center.Native.CompactBase) = b.val :=
  (baseDisc_spec i r b).choose_spec

private theorem baseDiscPoint_eq (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (b : Center.Native.FinitePoint.Charts.baseDisc i r) (y : Center.Native.BaseOrbifold)
    (hy : (y : Center.Native.CompactBase) = b.val) : baseDiscPoint i r b = y :=
  OnePoint.coe_injective ((baseDiscPoint_spec i r b).2.trans hy.symm)

private theorem continuous_baseDiscPoint (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Continuous (baseDiscPoint i r) := by
  refine (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff).2 ?_
  have h : ((↑) : Center.Native.BaseOrbifold → Center.Native.CompactBase) ∘ baseDiscPoint i r =
      Subtype.val := funext fun b => (baseDiscPoint_spec i r b).2
  rw [h]
  exact continuous_subtype_val

/-- The coarse disc coordinate `[z] ↦ C(z)^{mᵢ}` of the base disc. -/
private def coarseDisc (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Center.Native.FinitePoint.Charts.baseDisc i r ≃ₜ
      ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i) where
  toFun b := ⟨coarseChart i r (baseDiscPoint i r b),
    coarseChart_source_mem i r (baseDiscPoint_spec i r b).1⟩
  invFun w := ⟨((coarseChart i r).symm w.val : Center.Native.CompactBase),
    coe_mem_baseDisc i r (coarseChart_target_mem i r w.property).2⟩
  left_inv b := by
    apply Subtype.ext
    show (((coarseChart i r).symm (coarseChart i r (baseDiscPoint i r b))) : Center.Native.CompactBase) = b.val
    rw [(coarseChart i r).left_inv (baseDiscPoint_spec i r b).1, (baseDiscPoint_spec i r b).2]
  right_inv w := by
    apply Subtype.ext
    show coarseChart i r (baseDiscPoint i r ⟨_, _⟩) = w.val
    rw [baseDiscPoint_eq i r _ _ rfl, (coarseChart i r).right_inv (coarseChart_target_mem i r w.property).1]
  continuous_toFun := ((coarseChart i r).continuousOn.comp_continuous (continuous_baseDiscPoint i r)
    fun b => (baseDiscPoint_spec i r b).1).subtype_mk _
  continuous_invFun := ((OnePoint.continuous_coe.comp_continuousOn
    (coarseChart i r).continuousOn_symm).comp_continuous continuous_subtype_val
      fun w => (coarseChart_target_mem i r w.property).1).subtype_mk _

/-- The complex structure on the base disc, through the coarse disc coordinate. -/
def finiteBaseAtlas (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : Atlas ℂ (Center.Native.FinitePoint.Charts.baseDisc i r) :=
  letI := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).charts
  haveI := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).manifold
  { charts := ManifoldAtlasTransport.chartedSpace (coarseDisc i r).symm
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ) 1 _ }

/-- The point of `ℍ/Γ` under a point of the base disc. -/
def finiteBaseToOpen (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : Center.Native.FinitePoint.Charts.baseDisc i r → Center.Native.BaseOrbifold :=
  baseDiscPoint i r

/-- The base disc lies in `ℍ/Γ` through the inclusion of the compactified base. -/
theorem finiteBaseToOpen_val (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (b : Center.Native.FinitePoint.Charts.baseDisc i r) :
    (finiteBaseToOpen i r b : Center.Native.CompactBase)=b.val :=
  (baseDiscPoint_spec i r b).2

/-- The diffeomorphism of the base disc structure with the disc of radius `ρ^m`. -/
private theorem coarseDisc_diffeo (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    letI := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).charts
    letI := (finiteBaseAtlas i r).charts
    ∃ e : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i))
      (Center.Native.FinitePoint.Charts.baseDisc i r) 1, e.toHomeomorph = (coarseDisc i r).symm := by
  let _d := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).charts
  have _dm := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).manifold
  exact ComplexManifold.transport_biholomorph (E := ℂ) (coarseDisc i r).symm

attribute [local instance 100] Classical.propDecidable in
/-- The inclusion of the base disc into `ℍ/Γ` is a holomorphic local diffeomorphism. -/
theorem finiteBaseToOpen_localBiholomorphic (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    letI := (finiteBaseAtlas i r).charts
    letI := coarseBaseAtlas.charts
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 (finiteBaseToOpen i r) := by
  obtain ⟨e, he⟩ := coarseDisc_diffeo i r
  let _d := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).charts
  let _b := (finiteBaseAtlas i r).charts
  let _c := coarseBaseAtlas.charts
  set Φ := coarseChart i r
  have hρ : (0 : ℂ) ∈ ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i) := by
    rw [mem_discOpen_iff, norm_zero]
    exact pow_pos (cayleyRadius_pos i r) _
  have hval := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
    (ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i))
  have hΦ := coarseChart_holomorphic i r
  let Θ : PartialDiffeomorph 𝓘(ℂ) 𝓘(ℂ)
      (ComplexGeometry.Finite.discOpen (cayleyRadius i r ^ Center.Native.FinitePoint.order i))
      Center.Native.BaseOrbifold 1 :=
    { toFun := fun w => Φ.symm w.val
      invFun := fun y => if hy : y ∈ Φ.source then ⟨Φ y, coarseChart_source_mem i r hy⟩ else ⟨0, hρ⟩
      source := univ
      target := Φ.source
      map_source' := fun w _ => Φ.map_target (coarseChart_target_mem i r w.property).1
      map_target' := fun _ _ => trivial
      left_inv' := fun w _ => by
        have hw := (coarseChart_target_mem i r w.property).1
        simp only [dif_pos (Φ.map_target hw)]
        exact Subtype.ext (Φ.right_inv hw)
      right_inv' := fun y hy => by
        simp only [dif_pos hy]
        exact Φ.left_inv hy
      open_source := isOpen_univ
      open_target := Φ.open_source
      contMDiffOn_toFun := by
        intro w _
        exact ((hΦ.2 _ (coarseChart_target_mem i r w.property).1).comp w
          (hval w).contMDiffWithinAt fun w' _ => (coarseChart_target_mem i r w'.property).1)
      contMDiffOn_invFun := by
        intro y hy
        refine (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
          (P := ContDiffWithinAtProp 𝓘(ℂ) 𝓘(ℂ) 1) _ Φ.source y).1 ?_
        refine (hΦ.1 y hy).congr (fun y' hy' => ?_) ?_
        · simp only [Function.comp_apply]
          rw [dif_pos (show y' ∈ Φ.source from hy')]
        · simp only [Function.comp_apply, dif_pos hy]
          rfl }
  have hθ : ∀ w, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) 1 (finiteBaseToOpen i r ∘ ⇑e) w := by
    intro w
    refine ⟨Θ, trivial, fun w' _ => ?_⟩
    show finiteBaseToOpen i r (e w') = Φ.symm w'.val
    rw [← Diffeomorph.coe_toHomeomorph, he]
    exact baseDiscPoint_eq i r _ _ rfl
  intro b
  have hb : e ((coarseDisc i r) b) = b := by
    rw [← Diffeomorph.coe_toHomeomorph, he, Homeomorph.symm_apply_apply]
  have h := ComplexManifold.isLocalDiffeomorphAt_of_comp (e.isLocalDiffeomorph _) (hθ ((coarseDisc i r) b))
  rwa [hb] at h

/-- The native projection of the neighbourhood to the base disc. -/
def finiteProjection (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) : Center.Native.FinitePoint.Charts.Neighborhood 0 i r → Center.Native.FinitePoint.Charts.baseDisc i r :=
  fun x => ⟨Center.Native.toricProjection 0 x.val,x.property⟩

/-- The coarse disc coordinate `[z] ↦ C(z)^{mᵢ}` of the base disc, onto the disc of radius
`tanh(r/2)^{mᵢ}`. -/
def coarseDiscCoordinate (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Center.Native.FinitePoint.Charts.baseDisc i r ≃ₜ ComplexGeometry.Finite.discOpen ((cayleyRadius i r)^(Center.Native.FinitePoint.order i)) :=
  coarseDisc i r

/-- The coarse disc coordinate of the class of `z` is the `mᵢ`-th power of its disc coordinate. -/
theorem coarseDiscCoordinate_formula (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) (z : Center.Native.FinitePoint.Charts.disc i r) :
    (coarseDiscCoordinate i r ⟨(Center.Native.baseMk z.val : Center.Native.CompactBase),
      Center.Native.FinitePoint.Charts.mem_baseDisc i r z.property⟩).val=(nativeDiscCoordinate i r z).val^(Center.Native.FinitePoint.order i) := by
  show coarseChart i r (baseDiscPoint i r _) = _
  rw [baseDiscPoint_eq i r _ _ rfl, coarseChart_apply i r z.property, nativeDiscCoordinate_formula]

/-- The coarse disc coordinate is a biholomorphism of the base disc onto the disc of radius
`tanh(r/2)^{mᵢ}`. -/
theorem coarseDiscCoordinate_biholomorphic (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Bihol (finiteBaseAtlas i r).charts
      (ComplexGeometry.Finite.discAtlas ((cayleyRadius i r)^(Center.Native.FinitePoint.order i))).charts
      (coarseDiscCoordinate i r) := by
  obtain ⟨e, he⟩ := coarseDisc_diffeo i r
  let _d := (ComplexGeometry.Finite.discAtlas (cayleyRadius i r ^ Center.Native.FinitePoint.order i)).charts
  let _b := (finiteBaseAtlas i r).charts
  refine ⟨?_, ?_⟩
  · have h := e.symm.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm] at h
    exact h
  · have h := e.contMDiff
    rw [← Diffeomorph.coe_toHomeomorph, he] at h
    exact h

/-- The disc coordinate `z ↦ C(z)` is holomorphic on the product structure, through the first
factor. -/
private theorem product_cayley_holomorphic (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i) :
    Hol (finiteProductAtlas P i r).charts (inferInstance : ChartedSpace ℂ ℂ)
      (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 =>
        (ComplexGeometry.Finite.cayleyHomeomorph (point i) p.1.val).val) := by
  have hm := finiteProductAtlas_marking P i r
  have hfst := (torus_projection (finitePeriods P i r) nativeFullLattice).1
  have hv := restriction_holomorphic baseAtlas (Center.Native.FinitePoint.Charts.disc i r)
  have hc := ComplexGeometry.Finite.cayleyHomeomorph_biholomorphic (point i)
  have hv₁ := restriction_holomorphic (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
    (ComplexGeometry.Finite.discOpen 1)
  have h₁ := hol_comp_explicit _ _ _ hfst hm.2
  have h₂ := hol_comp_explicit _ _ _ hv h₁
  have h₃ := hol_comp_explicit _ _ _ hc.1 h₂
  exact hol_comp_explicit _ _ _ hv₁ h₃

private theorem coarse_projection_mk (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4) :
    ((coarseDiscCoordinate i r) (finiteProjection i r (Center.Native.FinitePoint.Charts.chart 0 i r
        (Center.Native.FinitePoint.Charts.sourceMk i r p)))).val =
      ((ComplexGeometry.Finite.cayleyHomeomorph (point i) p.1.val).val) ^
        Center.Native.FinitePoint.order i := by
  have hproj : finiteProjection i r (Center.Native.FinitePoint.Charts.chart 0 i r
      (Center.Native.FinitePoint.Charts.sourceMk i r p)) =
      ⟨(Center.Native.baseMk p.1.val : Center.Native.CompactBase),
        Center.Native.FinitePoint.Charts.mem_baseDisc i r p.1.property⟩ :=
    Subtype.ext (Center.Native.FinitePoint.Charts.chart_projection 0 i r p.1 p.2)
  rw [hproj, coarseDiscCoordinate_formula, nativeDiscCoordinate_formula]

/-- The coarse disc coordinate of the projection is holomorphic on the neighbourhood. -/
private theorem coarse_projection_holomorphic (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i) :
    Hol (finiteNeighborhoodAtlas P i r).charts (inferInstance : ChartedSpace ℂ ℂ)
      (fun x => ((coarseDiscCoordinate i r) (finiteProjection i r x)).val) := by
  have hch := finite_chart_biholomorphic P i r
  have hcov := finiteSourceAtlas_cover P i r
  have hC := product_cayley_holomorphic P i r
  have hpow : Hol (inferInstance : ChartedSpace ℂ ℂ) (inferInstance : ChartedSpace ℂ ℂ)
      (fun w : ℂ => w ^ Center.Native.FinitePoint.order i) :=
    (contDiff_id.pow (Center.Native.FinitePoint.order i)).contMDiff
  have hF := hol_comp_explicit _ _ _ hpow hC
  have hfun : (fun w : ℂ => w ^ Center.Native.FinitePoint.order i) ∘
      (fun p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4 =>
        (ComplexGeometry.Finite.cayleyHomeomorph (point i) p.1.val).val) =
      (fun s => ((coarseDiscCoordinate i r) (finiteProjection i r
        (Center.Native.FinitePoint.Charts.chart 0 i r s))).val) ∘
        Center.Native.FinitePoint.Charts.sourceMk i r := by
    funext p
    exact (coarse_projection_mk i r p).symm
  rw [hfun] at hF
  have hg : Hol (finiteSourceAtlas P i r).charts (inferInstance : ChartedSpace ℂ ℂ)
      (fun s => ((coarseDiscCoordinate i r) (finiteProjection i r
        (Center.Native.FinitePoint.Charts.chart 0 i r s))).val) := by
    let _p := (finiteProductAtlas P i r).charts
    let _s := (finiteSourceAtlas P i r).charts
    intro s
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective (s := MulAction.orbitRel
      (Multiplicative (ZMod (Center.Native.FinitePoint.order i)))
      (Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4)) s
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hcov p) (hF p)
  have hf := hol_comp_explicit _ _ _ hg hch.2
  have hfun' : (fun s => ((coarseDiscCoordinate i r) (finiteProjection i r
        (Center.Native.FinitePoint.Charts.chart 0 i r s))).val) ∘
        (Center.Native.FinitePoint.Charts.chart 0 i r).symm =
      (fun x => ((coarseDiscCoordinate i r) (finiteProjection i r x)).val) := by
    funext x
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  rwa [hfun'] at hf

/-- The projection of the neighbourhood to the base disc is holomorphic. -/
theorem finite_projection_holomorphic (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    Hol (finiteNeighborhoodAtlas P i r).charts (finiteBaseAtlas i r).charts (finiteProjection i r) := by
  have hcd := coarseDiscCoordinate_biholomorphic i r
  have hf' : Hol (finiteNeighborhoodAtlas P i r).charts
      (ComplexGeometry.Finite.discAtlas ((cayleyRadius i r)^(Center.Native.FinitePoint.order i))).charts
      (coarseDiscCoordinate i r ∘ finiteProjection i r) :=
    (hol_restricted_iff (⟨inferInstance, inferInstance⟩ : Atlas ℂ ℂ)
      (ComplexGeometry.Finite.discOpen _) (finiteNeighborhoodAtlas P i r) _).2
      (coarse_projection_holomorphic P i r)
  have h := hol_comp_explicit _ _ _ hcd.2 hf'
  have hfun : ⇑(coarseDiscCoordinate i r).symm ∘ (coarseDiscCoordinate i r ∘ finiteProjection i r) =
      finiteProjection i r := by
    funext x
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
  rwa [hfun] at h

/-! ### Adapted charts at the central fibre -/

/-- The first coordinate of a chart of the product structure is the coordinate of the base point
in `ℍ`. -/
private theorem productChart_fst (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (y y' : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4)
    (hy' : y' ∈ (@chartAt (ℂ × (Fin 2 → ℂ)) _ _ _ (finiteProductAtlas P i r).charts y).source) :
    ((@chartAt (ℂ × (Fin 2 → ℂ)) _ _ _ (finiteProductAtlas P i r).charts y) y').1 =
      ((y'.1 : UpperHalfPlane) : ℂ) := by
  let _t := (torusAtlas (finitePeriods P i r) nativeFullLattice).charts
  set hT := (Homeomorph.refl (Center.Native.FinitePoint.Charts.disc i r)).prodCongr
    nativeTorusHomeomorph
  change ((chartAt (ℂ × (Fin 2 → ℂ)) (hT.symm y)).lift_openEmbedding hT.isOpenEmbedding y').1 = _
  change y' ∈ ((chartAt (ℂ × (Fin 2 → ℂ)) (hT.symm y)).lift_openEmbedding hT.isOpenEmbedding).source
    at hy'
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hy'
  obtain ⟨w, hw, rfl⟩ := hy'
  rw [ComplexManifold.lift_homeomorph_apply, Homeomorph.symm_apply_apply]
  let _f := fibreTranslation (B := Center.Native.FinitePoint.Charts.disc i r)
    nativeFullLattice.toAddSubgroup
  let _v := (vectorAtlas (finitePeriods P i r)).charts
  have hlat := lattice_isQuotientCoveringMap (B := Center.Native.FinitePoint.Charts.disc i r)
    nativeFullLattice
  change w ∈ (CoveringQuotient.chart (E := ℂ × (Fin 2 → ℂ)) hlat (hT.symm y)).source at hw
  have hu := CoveringQuotient.project_localInverse hlat
    (CoveringQuotient.representative hlat (hT.symm y)) hw.1
  have hfst : (CoveringQuotient.chart (E := ℂ × (Fin 2 → ℂ)) hlat (hT.symm y) w).1 =
      (((CoveringQuotient.localInverse hlat (CoveringQuotient.representative hlat
        (hT.symm y)) w).1 : UpperHalfPlane) : ℂ) := rfl
  change (CoveringQuotient.chart (E := ℂ × (Fin 2 → ℂ)) hlat (hT.symm y) w).1 = _
  rw [hfst, show (CoveringQuotient.localInverse hlat (CoveringQuotient.representative hlat
    (hT.symm y)) w).1 = w.1 from congrArg Prod.fst hu]
  rfl

/-- The first coordinate of a chart of the neighbourhood, read in `ℂ × ℂ²`, is the coordinate in
`ℍ` of a representative of the point. -/
private theorem neighborhoodChart_fst (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (x₀ x : Center.Native.FinitePoint.Charts.Neighborhood 0 i r)
    (hx : x ∈ (@chartAt (EuclideanSpace ℂ (Fin 3)) _ _ _ (finiteNeighborhoodAtlas P i r).charts x₀).source) :
    ∃ p : Center.Native.FinitePoint.Charts.disc i r × Center.Native.Torus 4,
      Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r p) = x ∧
      (tripleModelEquiv.symm
        ((@chartAt (EuclideanSpace ℂ (Fin 3)) _ _ _ (finiteNeighborhoodAtlas P i r).charts x₀) x)).1 =
        ((p.1 : UpperHalfPlane) : ℂ) := by
  let _s := (finiteSourceAtlas P i r).charts
  set ch := Center.Native.FinitePoint.Charts.chart 0 i r
  change x ∈ ((chartAt (EuclideanSpace ℂ (Fin 3)) (ch.symm x₀)).lift_openEmbedding
    ch.isOpenEmbedding).source at hx
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  let _p := (finiteProductAtlas P i r).charts
  have hfin := EquivariantQuotientGeometry.finiteFreeCover
    (Multiplicative (ZMod (Center.Native.FinitePoint.order i))) (source_free i r)
  change s ∈ ((CoveringQuotient.chart (E := ℂ × (Fin 2 → ℂ)) hfin (ch.symm x₀)).trans
    tripleModelEquiv.toHomeomorph.toOpenPartialHomeomorph).source at hs
  have hs₁ := hs.1
  have hu := CoveringQuotient.project_localInverse hfin
    (CoveringQuotient.representative hfin (ch.symm x₀)) hs₁.1
  refine ⟨CoveringQuotient.localInverse hfin (CoveringQuotient.representative hfin (ch.symm x₀)) s,
    congrArg ch hu, ?_⟩
  change (tripleModelEquiv.symm ((chartAt (EuclideanSpace ℂ (Fin 3)) (ch.symm x₀)).lift_openEmbedding
    ch.isOpenEmbedding (ch s))).1 = _
  rw [ComplexManifold.lift_homeomorph_apply, Homeomorph.symm_apply_apply]
  change (tripleModelEquiv.symm (tripleModelEquiv
    (CoveringQuotient.chart (E := ℂ × (Fin 2 → ℂ)) hfin (ch.symm x₀) s))).1 = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact productChart_fst P i r _ _ hs₁.2

private theorem cayleyInv_contDiffOn (p : UpperHalfPlane) :
    ContDiffOn ℂ 1 (StabilizerNeighborhood.cayleyInv p) {w : ℂ | 0 < w.im} := by
  intro w hw
  unfold StabilizerNeighborhood.cayleyInv
  exact (((contDiffAt_id.sub contDiffAt_const).sub contDiffAt_const).div
    ((contDiffAt_id.sub contDiffAt_const).add contDiffAt_const)
    (StabilizerNeighborhood.cayleyInv_denom_ne_zero p hw)).contDiffWithinAt

private theorem cayley_contDiffOn (p : UpperHalfPlane) :
    ContDiffOn ℂ 1 (StabilizerNeighborhood.cayley p) (Metric.ball (0 : ℂ) 1) := by
  intro w hw
  have hw' : ‖w‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw
  unfold StabilizerNeighborhood.cayley
  exact (contDiffAt_const.add ((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
    (contDiffAt_const.sub contDiffAt_id)
    (StabilizerNeighborhood.one_sub_ne_zero_of_norm_lt_one hw'))).contDiffWithinAt

/-- The Cayley map `w ↦ (w - p)/(w - p̄)` of the open upper half-plane of `ℂ` onto the unit disc. -/
private def cayleyPartial (p : UpperHalfPlane) : OpenPartialHomeomorph ℂ ℂ where
  toFun := StabilizerNeighborhood.cayleyInv p
  invFun := StabilizerNeighborhood.cayley p
  source := {w : ℂ | 0 < w.im}
  target := Metric.ball (0 : ℂ) 1
  map_source' w hw := by
    rw [Metric.mem_ball, dist_zero_right]
    exact StabilizerNeighborhood.norm_cayleyInv_lt_one p hw
  map_target' w hw := StabilizerNeighborhood.cayley_im_pos p (by rwa [Metric.mem_ball, dist_zero_right] at hw)
  left_inv' w hw := StabilizerNeighborhood.cayley_cayleyInv p hw
  right_inv' w hw := StabilizerNeighborhood.cayleyInv_cayley p (by rwa [Metric.mem_ball, dist_zero_right] at hw)
  open_source := isOpen_lt continuous_const Complex.continuous_im
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (cayleyInv_contDiffOn p).continuousOn
  continuousOn_invFun := (cayley_contDiffOn p).continuousOn

/-- The model change followed by the Cayley map in the first coordinate. -/
private def cayleyModel (p : UpperHalfPlane) : OpenPartialHomeomorph (EuclideanSpace ℂ (Fin 3)) (ℂ × (Fin 2 → ℂ)) :=
  tripleModelEquiv.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    ((cayleyPartial p).prod (OpenPartialHomeomorph.refl (Fin 2 → ℂ)))

private theorem cayleyModel_contDiffOn (p : UpperHalfPlane) :
    ContDiffOn ℂ 1 (cayleyModel p) (cayleyModel p).source ∧
      ContDiffOn ℂ 1 (cayleyModel p).symm (cayleyModel p).target := by
  have hκ : ContDiffOn ℂ 1 (fun q : ℂ × (Fin 2 → ℂ) => (StabilizerNeighborhood.cayleyInv p q.1, q.2))
      ({w : ℂ | 0 < w.im} ×ˢ univ) :=
    ((cayleyInv_contDiffOn p).comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd
  have hκ' : ContDiffOn ℂ 1 (fun q : ℂ × (Fin 2 → ℂ) => (StabilizerNeighborhood.cayley p q.1, q.2))
      (Metric.ball (0 : ℂ) 1 ×ˢ univ) :=
    ((cayley_contDiffOn p).comp contDiffOn_fst fun q hq => hq.1).prodMk contDiffOn_snd
  constructor
  · refine (hκ.comp tripleModelEquiv.symm.contDiff.contDiffOn fun w hw => ?_)
    exact hw.2
  · refine (tripleModelEquiv.contDiff.comp_contDiffOn hκ').mono fun w hw => ?_
    exact hw.1

/-- A chart followed by a holomorphic partial homeomorphism of the model spaces is holomorphic in
both directions. -/
private theorem holOn_chart_trans {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {N : Type*} [TopologicalSpace N]
    (c : ChartedSpace E N) (e : OpenPartialHomeomorph N E)
    (he : HolOn c (inferInstance : ChartedSpace E E) e e.source)
    (he' : HolOn (inferInstance : ChartedSpace E E) c e.symm e.target)
    (g : OpenPartialHomeomorph E X) (hg : ContDiffOn ℂ 1 g g.source)
    (hg' : ContDiffOn ℂ 1 g.symm g.target) :
    HolOn c (inferInstance : ChartedSpace X X) (e.trans g) (e.trans g).source ∧
      HolOn (inferInstance : ChartedSpace X X) c (e.trans g).symm (e.trans g).target := by
  let _c := c
  constructor
  · exact (hg.contMDiffOn.comp (he.mono fun x hx => hx.1) fun x hx => hx.2)
  · exact (he'.comp (hg'.contMDiffOn.mono fun x hx => hx.1) fun x hx => hx.2)

/-- The adapted chart at a point of the neighbourhood: a chart of the neighbourhood structure whose
first coordinate is the Cayley coordinate of a representative. -/
private def adaptedChart (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (x₀ : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    OpenPartialHomeomorph (Center.Native.FinitePoint.Charts.Neighborhood 0 i r) (ℂ × (Fin 2 → ℂ)) :=
  (@chartAt (EuclideanSpace ℂ (Fin 3)) _ _ _ (finiteNeighborhoodAtlas P i r).charts x₀).trans
    (cayleyModel (point i))

private theorem adaptedChart_holomorphic (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (x₀ : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    HolOn (finiteNeighborhoodAtlas P i r).charts
        (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ)))
        (adaptedChart P i r x₀) (adaptedChart P i r x₀).source ∧
      HolOn (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ)))
        (finiteNeighborhoodAtlas P i r).charts
        (adaptedChart P i r x₀).symm (adaptedChart P i r x₀).target := by
  let _n := (finiteNeighborhoodAtlas P i r).charts
  have _nm := (finiteNeighborhoodAtlas P i r).manifold
  exact holOn_chart_trans _ _ contMDiffOn_chart contMDiffOn_chart_symm _
    (cayleyModel_contDiffOn (point i)).1 (cayleyModel_contDiffOn (point i)).2

private theorem adaptedChart_equation (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (x₀ x : Center.Native.FinitePoint.Charts.Neighborhood 0 i r)
    (hx : x ∈ (adaptedChart P i r x₀).source) :
    (coarseDiscCoordinate i r (finiteProjection i r x)).val =
      ((adaptedChart P i r x₀) x).1 ^ Center.Native.FinitePoint.order i := by
  obtain ⟨p, rfl, hp⟩ := neighborhoodChart_fst P i r x₀ x hx.1
  rw [coarse_projection_mk]
  congr 1
  show _ = StabilizerNeighborhood.cayleyInv (point i) (tripleModelEquiv.symm
    ((@chartAt (EuclideanSpace ℂ (Fin 3)) _ _ _ (finiteNeighborhoodAtlas P i r).charts x₀)
      (Center.Native.FinitePoint.Charts.chart 0 i r (Center.Native.FinitePoint.Charts.sourceMk i r p)))).1
  rw [hp]
  rfl

private theorem mem_adaptedChart_source (P : PeriodInput) (i : Fin 2)
    (r : Center.Native.FinitePoint.Charts.Radius i)
    (x₀ : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    x₀ ∈ (adaptedChart P i r x₀).source := by
  have h₀ := @mem_chart_source (EuclideanSpace ℂ (Fin 3)) _ _ _ (finiteNeighborhoodAtlas P i r).charts x₀
  refine ⟨h₀, ?_⟩
  obtain ⟨p, -, hp⟩ := neighborhoodChart_fst P i r x₀ x₀ h₀
  refine ⟨trivial, ?_, trivial⟩
  show 0 < (tripleModelEquiv.symm ((@chartAt (EuclideanSpace ℂ (Fin 3)) _ _ _
    (finiteNeighborhoodAtlas P i r).charts x₀) x₀)).1.im
  rw [hp]
  exact p.1.val.im_pos

/-- At a point of the central fibre the projection, in the coarse disc coordinate, is the
`mᵢ`-th power of the first coordinate of a holomorphic chart vanishing there: the central fibre has
multiplicity `mᵢ`. -/
theorem native_finite_multiplicity (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (q : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) (hq : Center.Native.toricProjection 0 q.val=Center.Native.FinitePoint.Charts.basePoint i) :
    ∃ φ : OpenPartialHomeomorph (Center.Native.FinitePoint.Charts.Neighborhood 0 i r) (ℂ × (Fin 2 → ℂ)),
      q ∈ φ.source ∧ (φ q).1=0 ∧
      HolOn (finiteNeighborhoodAtlas P i r).charts
        (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ))) φ φ.source ∧
      HolOn (inferInstance : ChartedSpace (ℂ × (Fin 2 → ℂ)) (ℂ × (Fin 2 → ℂ)))
        (finiteNeighborhoodAtlas P i r).charts φ.symm φ.target ∧
      ∀ x ∈ φ.source, (coarseDiscCoordinate i r (finiteProjection i r x)).val=(φ x).1^(Center.Native.FinitePoint.order i) := by
  refine ⟨adaptedChart P i r q, mem_adaptedChart_source P i r q, ?_,
    (adaptedChart_holomorphic P i r q).1, (adaptedChart_holomorphic P i r q).2,
    fun x hx => adaptedChart_equation P i r q x hx⟩
  have h := adaptedChart_equation P i r q q (mem_adaptedChart_source P i r q)
  have hzero : (coarseDiscCoordinate i r (finiteProjection i r q)).val = 0 := by
    have hpq : finiteProjection i r q = ⟨(Center.Native.baseMk (point i) : Center.Native.CompactBase),
        Center.Native.FinitePoint.Charts.mem_baseDisc i r (point_mem_disc i r)⟩ := Subtype.ext hq
    rw [hpq]
    have hf := coarseDiscCoordinate_formula i r ⟨point i, point_mem_disc i r⟩
    rw [hf, nativeDiscCoordinate_formula, ComplexGeometry.Finite.cayleyHomeomorph_formula, sub_self,
      zero_div, zero_pow (Center.Native.FinitePoint.order_pos i).ne']
  rw [hzero] at h
  exact (pow_eq_zero_iff (Center.Native.FinitePoint.order_pos i).ne').1 h.symm

private theorem coarse_zero_iff (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i)
    (x : Center.Native.FinitePoint.Charts.Neighborhood 0 i r) :
    (coarseDiscCoordinate i r (finiteProjection i r x)).val = 0 ↔
      Center.Native.toricProjection 0 x.val = Center.Native.FinitePoint.Charts.basePoint i := by
  have hb : Center.Native.FinitePoint.Charts.basePoint i ∈ Center.Native.FinitePoint.Charts.baseDisc i r :=
    Center.Native.FinitePoint.Charts.mem_baseDisc i r (point_mem_disc i r)
  have hzero : (coarseDiscCoordinate i r ⟨Center.Native.FinitePoint.Charts.basePoint i, hb⟩).val = 0 := by
    have hf := coarseDiscCoordinate_formula i r ⟨point i, point_mem_disc i r⟩
    rw [nativeDiscCoordinate_formula, ComplexGeometry.Finite.cayleyHomeomorph_formula, sub_self,
      zero_div, zero_pow (Center.Native.FinitePoint.order_pos i).ne'] at hf
    exact hf
  constructor
  · intro h
    have h' : coarseDiscCoordinate i r (finiteProjection i r x) =
        coarseDiscCoordinate i r ⟨Center.Native.FinitePoint.Charts.basePoint i, hb⟩ :=
      Subtype.ext (h.trans hzero.symm)
    exact congrArg Subtype.val ((coarseDiscCoordinate i r).injective h')
  · intro h
    have hpq : finiteProjection i r x = ⟨Center.Native.FinitePoint.Charts.basePoint i, hb⟩ :=
      Subtype.ext h
    rw [hpq, hzero]

/-- The reduced central fibre is a complex surface on which the inclusion into the neighbourhood is
holomorphic. -/
theorem native_reduced_fibre (P : PeriodInput) (i : Fin 2) (r : Center.Native.FinitePoint.Charts.Radius i) :
    ∃ a : Atlas (Fin 2 → ℂ) (Center.Native.FinitePoint.Charts.Fibre 0 i),
      Hol a.charts (finiteNeighborhoodAtlas P i r).charts (Center.Native.FinitePoint.Charts.fibreInclusion 0 i r) := by
  obtain ⟨a, ha⟩ := ComplexGeometry.Finite.zero_slice_atlas (finiteNeighborhoodAtlas P i r)
    (fun x => (coarseDiscCoordinate i r (finiteProjection i r x)).val)
    (Center.Native.FinitePoint.order_pos i) fun q _ =>
      ⟨adaptedChart P i r q, mem_adaptedChart_source P i r q,
        (adaptedChart_holomorphic P i r q).1, (adaptedChart_holomorphic P i r q).2,
        fun x hx => adaptedChart_equation P i r q x hx⟩
  let e : Center.Native.FinitePoint.Charts.Fibre 0 i ≃ₜ
      {x : Center.Native.FinitePoint.Charts.Neighborhood 0 i r //
        (coarseDiscCoordinate i r (finiteProjection i r x)).val = 0} :=
    { toFun := fun y => ⟨Center.Native.FinitePoint.Charts.fibreInclusion 0 i r y,
        (coarse_zero_iff i r _).2 y.property⟩
      invFun := fun x => ⟨x.val.val, (coarse_zero_iff i r _).1 x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Center.Native.FinitePoint.Charts.fibreInclusion 0 i r).continuous.subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let _a := a.charts
  have _am := a.manifold
  obtain ⟨d, hd⟩ := ComplexManifold.transport_biholomorph (E := Fin 2 → ℂ) e.symm
  refine ⟨⟨ManifoldAtlasTransport.chartedSpace e.symm,
    ManifoldAtlasTransport.isManifold 𝓘(ℂ, Fin 2 → ℂ) 1 e.symm⟩, ?_⟩
  let _f := ManifoldAtlasTransport.chartedSpace (H := Fin 2 → ℂ) e.symm
  have hfun : ⇑(Center.Native.FinitePoint.Charts.fibreInclusion 0 i r) = Subtype.val ∘ ⇑d.symm := by
    funext y
    rw [Function.comp_apply, ← Diffeomorph.coe_toHomeomorph_symm, hd, Homeomorph.symm_symm]
    rfl
  rw [hfun]
  exact hol_comp_explicit _ _ _ ha d.symm.contMDiff

end Center.Native.Complex.Finite
end
