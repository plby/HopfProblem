/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.NearbyChart
import Center.Native.CuspFibre.IntegralSpecialization
import Lib.Geometry.Toric.A2.NearbyUnit

/-!
# Sections of the native higher direct images over the punctured cusp disc

Through the chart of the native family over the punctured disc of radius `1/2` by the model
family (`cuspChart`), every sector `O` of that disc has a native image over which the native
family is the product of the sector with the four-torus.  The stalk of `Rᵇf_{ℓ*}ℤ` at the image
of a point of the sector is evaluated on the fibre torus through the sector marking
(`nativeSectorEvaluation`), an isomorphism; the pullback of a class of the torus along the
projection of the trivialization is a section over the image of the sector whose germs all
evaluate to the class (`nativeSectorSection`).  Hence the values of a section on a connected
sector are constant, and on overlaps of sectors whose arguments differ by `k` they differ by the
circuit matrix.  Covering the punctured disc by the two slit discs identifies the sections of
`Rᵇf_{ℓ*}ℤ` over the image of the punctured disc of radius `ε < 1/2` with the fixed lattice
`(∧ᵇV)^{T₀}` by evaluation at any positive real point (`nativePuncturedCoordinates`,
`nativePuncturedCoordinates_evaluation`), compatibly with restriction.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open _root_.Geometry.Toric.A2 (Sector Hco Hpull Zcoeff sectorFibreHomeo sectorProjection
  sectorCap sectorCofinalRetractions cap_open_locallyContractible canonicalFibreEvaluation
  canonicalFibreEvaluation_isIso singularSection canonicalFibreEvaluation_singularSection
  circuitMatrix Hpull_comp_apply sectorProjection_fibre)
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] nativeModelHypotheses HasDerivedCategory.standard

/-! ### Native sectors -/

/-- The point of the punctured disc of a point of a sector inside it. -/
abbrev sectorPoint (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) : cuspDomain :=
  ⟨t, hO t.2⟩

/-- The point of the compactified base over a point of a sector. -/
abbrev sectorBase (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    CompactBaseCat :=
  (cuspChart ℓ).base (sectorPoint O hO t)

/-- The fibre of the native family over the image of a point of a sector, marked by the sector
marking. -/
def nativeSectorFibreHomeo (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    _root_.Geometry.Toric.A2.F ≃ₜ Fibre (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t) :=
  (sectorFibreHomeo O t).trans ((cuspChart ℓ).fibreHomeo (sectorPoint O hO t))

theorem nativeSectorCofinal (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    _root_.Geometry.Toric.A2.CofinalRetractions (toricCuspCap.projectionHom ℓ)
      (sectorBase ℓ O hO t) :=
  (cuspChart ℓ).cofinalRetractions (sectorPoint O hO t) (sectorCofinalRetractions O t)

/-- The stalk of `Rⁿf_{ℓ*}ℤ` at the image of a point of a sector evaluated on the fibre torus. -/
def nativeSectorEvaluation (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain)
    (n : ℕ) :
    TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj (sectorBase ℓ O hO t) ⟶ Hco _root_.Geometry.Toric.A2.F n :=
  canonicalFibreEvaluation (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t)
    (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
      (nativeSectorFibreHomeo ℓ O hO t).toHomotopyEquiv n).hom

instance nativeSectorEvaluation_isIso (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) (n : ℕ) : IsIso (nativeSectorEvaluation ℓ O hO t n) := by
  have := canonicalFibreEvaluation_isIso (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t)
    (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n
  unfold nativeSectorEvaluation
  infer_instance

theorem nativeSectorEvaluation_injective (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) (n : ℕ) : Function.Injective (nativeSectorEvaluation ℓ O hO t n).hom :=
  (ConcreteCategory.bijective_of_isIso (nativeSectorEvaluation ℓ O hO t n)).1

/-- The image of a sector in the compactified base. -/
abbrev nativeSectorOpen (ℓ : ℤ) (O : Sector) : Opens CompactBaseCat := (cuspChart ℓ).image O.domain

theorem sectorBase_mem (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (t : O.domain) :
    sectorBase ℓ O hO t ∈ nativeSectorOpen ℓ O :=
  (cuspChart ℓ).base_mem_image (sectorPoint O hO t) t.2

instance nativeImage_metric (ℓ : ℤ) (V : Opens (TopCat.of ℂ)) :
    MetrizableSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj ((cuspChart ℓ).image V)) :=
  (cuspChart ℓ).image_metrizable V

theorem nativeSectorPreimage_lc (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) :
    LocallyContractibleSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O)) :=
  _root_.Geometry.Toric.A2.locallyContractibleSpace_of_homeomorph
    ((cuspChart ℓ).preimageHomeo O.domain hO) (cap_open_locallyContractible _ (sectorCap O).isOpen)

/-- The class on the native preimage of a sector of a class of the fibre torus, pulled back along
the projection of the trivialization. -/
def nativeSectorClass (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ) :
    Hco _root_.Geometry.Toric.A2.F n →+
      Hco ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O)) n :=
  Hpull ((sectorProjection O).comp
    ⟨((cuspChart ℓ).preimageHomeo O.domain hO).symm, ((cuspChart ℓ).preimageHomeo O.domain hO).symm.continuous⟩) n

/-- The section of `Rⁿf_{ℓ*}ℤ` over the image of a sector represented by a class of the fibre
torus. -/
def nativeSectorSection (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    (v : Hco _root_.Geometry.Toric.A2.F n) :
    (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeSectorOpen ℓ O)) :=
  singularSection (toricCuspCap.projectionHom ℓ) (toricCuspCap.Resolution ℓ) n
    (nativeSectorOpen ℓ O) (nativeSectorPreimage_lc ℓ O hO) (nativeSectorClass ℓ O hO n v)

/-- The projection of the trivialization restricted to the marked fibre is the marking. -/
theorem nativeSectorProjection_fibre (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (t : O.domain) :
    ((sectorProjection O).comp ⟨((cuspChart ℓ).preimageHomeo O.domain hO).symm, ((cuspChart ℓ).preimageHomeo O.domain hO).symm.continuous⟩).comp
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t))
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (sectorBase_mem ℓ O hO t))).hom.comp
        (nativeSectorFibreHomeo ℓ O hO t).toHomotopyEquiv.toFun) =
      ContinuousMap.id _root_.Geometry.Toric.A2.F := by
  refine ContinuousMap.ext fun x => ?_
  have h := (cuspChart ℓ).preimageHomeo_induced O.domain hO (sectorPoint O hO t) t.2
    (sectorFibreHomeo O t x)
  have h' : ((cuspChart ℓ).preimageHomeo O.domain hO).symm
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ) (sectorBase ℓ O hO t))
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeSectorOpen ℓ O))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (sectorBase_mem ℓ O hO t))).hom
          (nativeSectorFibreHomeo ℓ O hO t x)) =
      (induced (fibreInclusion (TopCat.ofHom _root_.Geometry.Toric.A2.q) (t : ℂ))
        ((Opens.map (TopCat.ofHom _root_.Geometry.Toric.A2.q)).obj O.domain)
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ t.2)).hom (sectorFibreHomeo O t x) := by
    rw [Homeomorph.symm_apply_eq]
    exact h.symm
  have hp := congrArg (fun g => g x) (sectorProjection_fibre O t)
  exact (congrArg (sectorProjection O) h').trans hp

/-- The evaluation of the germ of `nativeSectorSection` at the image of every point of the sector
is the class. -/
theorem nativeSectorEvaluation_section (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    (v : Hco _root_.Geometry.Toric.A2.F n) (t : O.domain) :
    (nativeSectorEvaluation ℓ O hO t n).hom
      ((nativeDirectImage ℓ n).presheaf.germ (nativeSectorOpen ℓ O) (sectorBase ℓ O hO t)
        (sectorBase_mem ℓ O hO t) (nativeSectorSection ℓ O hO n v)) = v := by
  unfold nativeSectorEvaluation nativeSectorSection
  rw [CategoryTheory.comp_apply]
  erw [canonicalFibreEvaluation_singularSection (toricCuspCap.projectionHom ℓ)
    (sectorBase ℓ O hO t) (toricCuspCap.Resolution ℓ) (nativeSectorCofinal ℓ O hO t) n
    (nativeSectorOpen ℓ O) (sectorBase_mem ℓ O hO t) (nativeSectorPreimage_lc ℓ O hO)]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change Hpull _ n (Hpull _ n (nativeSectorClass ℓ O hO n v)) = v
  unfold nativeSectorClass
  rw [Hpull_comp_apply, Hpull_comp_apply]
  refine (congrArg (fun g => Hpull g n v) (nativeSectorProjection_fibre ℓ O hO t)).trans ?_
  change (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff
    (ContinuousMap.id _)) n).hom v = v
  rw [AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
  rfl

/-! ### Values of sections on sectors -/

/-- The value at a point of a sector of a section of `Rⁿf_{ℓ*}ℤ` over an open containing the
image of the point. -/
def nativeSectorValue (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    {U : Opens CompactBaseCat} (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U))
    (t : O.domain) (ht : sectorBase ℓ O hO t ∈ U) : Hco _root_.Geometry.Toric.A2.F n :=
  (nativeSectorEvaluation ℓ O hO t n).hom ((nativeDirectImage ℓ n).presheaf.germ U _ ht s)

theorem continuous_sectorBase (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) :
    Continuous (sectorBase ℓ O hO) :=
  (cuspChart ℓ).base_isOpenEmbedding.continuous.comp (continuous_subtype_val.subtype_mk _)

/-- The values of a section over the image of a sector are locally constant. -/
theorem nativeSectorValue_isLocallyConstant (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    (n : ℕ) (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeSectorOpen ℓ O))) :
    IsLocallyConstant (fun t : O.domain => nativeSectorValue ℓ O hO n s t (sectorBase_mem ℓ O hO t)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  set v := nativeSectorValue ℓ O hO n s t₀ (sectorBase_mem ℓ O hO t₀)
  have hg : (nativeDirectImage ℓ n).presheaf.germ (nativeSectorOpen ℓ O) (sectorBase ℓ O hO t₀)
      (sectorBase_mem ℓ O hO t₀) s =
      (nativeDirectImage ℓ n).presheaf.germ (nativeSectorOpen ℓ O) (sectorBase ℓ O hO t₀)
        (sectorBase_mem ℓ O hO t₀) (nativeSectorSection ℓ O hO n v) :=
    nativeSectorEvaluation_injective ℓ O hO t₀ n (by rw [nativeSectorEvaluation_section]; rfl)
  obtain ⟨W, hW, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq (nativeDirectImage ℓ n).presheaf
    (sectorBase ℓ O hO t₀) (sectorBase_mem ℓ O hO t₀) (sectorBase_mem ℓ O hO t₀) s
    (nativeSectorSection ℓ O hO n v) hg
  have hmem : {t : O.domain | sectorBase ℓ O hO t ∈ W} ∈ 𝓝 t₀ :=
    (W.isOpen.preimage (continuous_sectorBase ℓ O hO)).mem_nhds hW
  filter_upwards [hmem] with t ht
  show nativeSectorValue ℓ O hO n s t (sectorBase_mem ℓ O hO t) = v
  unfold nativeSectorValue
  rw [← TopCat.Presheaf.germ_res_apply (nativeDirectImage ℓ n).presheaf iU _ ht, hres,
    TopCat.Presheaf.germ_res_apply]
  exact nativeSectorEvaluation_section ℓ O hO n v t

/-- On a connected sector the values of a section are constant. -/
theorem nativeSectorValue_eq (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    [PreconnectedSpace O.domain] (n : ℕ)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeSectorOpen ℓ O))) (t t' : O.domain) :
    nativeSectorValue ℓ O hO n s t (sectorBase_mem ℓ O hO t) =
      nativeSectorValue ℓ O hO n s t' (sectorBase_mem ℓ O hO t') :=
  (nativeSectorValue_isLocallyConstant ℓ O hO n s).apply_eq_of_preconnectedSpace t t'

/-- The value of a restricted section is the value of the section. -/
theorem nativeSectorValue_restrict (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain) (n : ℕ)
    {U V : Opens CompactBaseCat} (h : V ≤ U) (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U))
    (t : O.domain) (ht : sectorBase ℓ O hO t ∈ V) :
    nativeSectorValue ℓ O hO n ((nativeDirectImage ℓ n).obj.map (homOfLE h).op s) t ht =
      nativeSectorValue ℓ O hO n s t (h ht) := by
  unfold nativeSectorValue
  rw [TopCat.Presheaf.germ_res_apply]

/-- On a connected sector the values of a section over a larger open are constant. -/
theorem nativeSectorValue_eq_of_le (ℓ : ℤ) (O : Sector) (hO : O.domain ≤ cuspDomain)
    [PreconnectedSpace O.domain] (n : ℕ) {U : Opens CompactBaseCat} (hOU : nativeSectorOpen ℓ O ≤ U)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U)) (t t' : O.domain) :
    nativeSectorValue ℓ O hO n s t (hOU (sectorBase_mem ℓ O hO t)) =
      nativeSectorValue ℓ O hO n s t' (hOU (sectorBase_mem ℓ O hO t')) := by
  have h := nativeSectorValue_eq ℓ O hO n ((nativeDirectImage ℓ n).obj.map (homOfLE hOU).op s) t t'
  unfold nativeSectorValue at h ⊢
  rwa [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at h

/-- On overlaps of sectors whose arguments differ by `k` the native stalk evaluations differ by
the circuit matrix. -/
theorem nativeSectorEvaluation_overlap (ℓ : ℤ) (O O' : Sector) (hO : O.domain ≤ cuspDomain)
    (hO' : O'.domain ≤ cuspDomain) (t : ℂ) (ht : t ∈ O.domain) (ht' : t ∈ O'.domain) (k : ℤ)
    (hk : O'.argument ⟨t, ht'⟩ = O.argument ⟨t, ht⟩ + k) (n : ℕ)
    (a : (TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj (sectorBase ℓ O hO ⟨t, ht⟩) : AddCommGrpCat)) :
    (nativeSectorEvaluation ℓ O' hO' ⟨t, ht'⟩ n).hom a =
      Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n
        ((nativeSectorEvaluation ℓ O hO ⟨t, ht⟩ n).hom a) := by
  have hF : ∀ x, sectorFibreHomeo O' ⟨t, ht'⟩ x =
      sectorFibreHomeo O ⟨t, ht⟩ (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k) x) := by
    intro x
    refine Subtype.ext ?_
    show _root_.Geometry.Toric.A2.sectorMark ‖t‖ (O'.radius t ht') (O'.argument ⟨t, ht'⟩) x =
      _root_.Geometry.Toric.A2.sectorMark ‖t‖ (O.radius t ht) (O.argument ⟨t, ht⟩)
        (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k) x)
    rw [hk, _root_.Geometry.Toric.A2.sectorMark_add_int]
  have hmap : (nativeSectorFibreHomeo ℓ O' hO' ⟨t, ht'⟩).toHomotopyEquiv.toFun =
      (nativeSectorFibreHomeo ℓ O hO ⟨t, ht⟩).toHomotopyEquiv.toFun.comp
        (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) := by
    refine ContinuousMap.ext fun x => ?_
    show (cuspChart ℓ).fibreHomeo ⟨t, hO' ht'⟩ (sectorFibreHomeo O' ⟨t, ht'⟩ x) =
      (cuspChart ℓ).fibreHomeo ⟨t, hO ht⟩ (sectorFibreHomeo O ⟨t, ht⟩
        (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k) x))
    rw [hF]
  unfold nativeSectorEvaluation
  simp only [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff
      (nativeSectorFibreHomeo ℓ O' hO' ⟨t, ht'⟩).toHomotopyEquiv.toFun) n _ = _
  rw [hmap, AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- On the overlap of two sectors whose arguments differ by `k`, the values differ by the circuit
matrix. -/
theorem nativeSectorValue_overlap (ℓ : ℤ) (O O' : Sector) (hO : O.domain ≤ cuspDomain)
    (hO' : O'.domain ≤ cuspDomain) (n : ℕ) {U : Opens CompactBaseCat}
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U)) (t : ℂ) (ht : t ∈ O.domain)
    (ht' : t ∈ O'.domain) (htU : sectorBase ℓ O hO ⟨t, ht⟩ ∈ U) (k : ℤ)
    (hk : O'.argument ⟨t, ht'⟩ = O.argument ⟨t, ht⟩ + k) :
    nativeSectorValue ℓ O' hO' n s ⟨t, ht'⟩ htU =
      Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n
        (nativeSectorValue ℓ O hO n s ⟨t, ht⟩ htU) :=
  nativeSectorEvaluation_overlap ℓ O O' hO hO' t ht ht' k hk n _

/-! ### The punctured disc -/

open _root_.Geometry.Toric.A2 (slitDisc oppositeSlitDisc slitSector oppositeSlitSector puncturedDisc
  slitDisc_le oppositeSlitDisc_le puncturedDisc_le half_mem_slitDisc upperPoint
  upperPoint_mem_slitDisc upperPoint_mem_oppositeSlitDisc lowerPoint_mem_slitDisc
  lowerPoint_mem_oppositeSlitDisc upperPoint_im oppositeSlitSector_argument_upper
  oppositeSlitSector_argument_lower Hpull_circuitMatrix_zero circuitMatrix_one im_ne_zero_of_mem_both
  slitDisc_preconnected oppositeSlitDisc_preconnected real_mem_slitDisc torusExteriorCoordinates
  torusExteriorCoordinates_monodromy invariant_of_mem M0inv)

theorem le_one_of_cusp {ε : ℝ} (hε : 0 < ε ∧ ε < 1/2) : ε ≤ 1 := by linarith [hε.2]

theorem puncturedDisc_le_cusp {ε : ℝ} (hε : 0 < ε ∧ ε < 1/2) : puncturedDisc ε ≤ cuspDomain :=
  fun _ ht => ⟨lt_trans ht.1 hε.2, ht.2⟩

theorem slit_le_cusp {ε : ℝ} (hε : 0 < ε ∧ ε < 1/2) :
    (slitSector ε (le_one_of_cusp hε)).domain ≤ cuspDomain :=
  (slitDisc_le ε).trans (puncturedDisc_le_cusp hε)

theorem oppositeSlit_le_cusp {ε : ℝ} (hε : 0 < ε ∧ ε < 1/2) :
    (oppositeSlitSector ε (le_one_of_cusp hε)).domain ≤ cuspDomain :=
  (oppositeSlitDisc_le ε).trans (puncturedDisc_le_cusp hε)

/-- The image of the punctured disc of radius `ε` in the compactified base. -/
abbrev nativePuncturedDisc (ℓ : ℤ) (ε : ℝ) : Opens CompactBaseCat := (cuspChart ℓ).image (puncturedDisc ε)

theorem slitOpen_le (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) :
    nativeSectorOpen ℓ (slitSector ε (le_one_of_cusp hε)) ≤ nativePuncturedDisc ℓ ε :=
  (cuspChart ℓ).image_mono (slitDisc_le ε)

theorem oppositeSlitOpen_le (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) :
    nativeSectorOpen ℓ (oppositeSlitSector ε (le_one_of_cusp hε)) ≤ nativePuncturedDisc ℓ ε :=
  (cuspChart ℓ).image_mono (oppositeSlitDisc_le ε)

/-- The value of a section over the image of the punctured disc at the positive real point
`ε/2`. -/
def nativePuncturedValue (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    Hco _root_.Geometry.Toric.A2.F n :=
  nativeSectorValue ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n s
    ⟨_, half_mem_slitDisc ε hε.1⟩
    (slitOpen_le ℓ ε hε (sectorBase_mem ℓ _ (slit_le_cusp hε) ⟨_, half_mem_slitDisc ε hε.1⟩))

theorem nativeSectorValue_slit (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε)))
    (t : ℂ) (ht : t ∈ slitDisc ε) :
    nativeSectorValue ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n s ⟨t, ht⟩
      (slitOpen_le ℓ ε hε (sectorBase_mem ℓ _ (slit_le_cusp hε) ⟨t, ht⟩)) =
      nativePuncturedValue ℓ n ε hε s := by
  have : Fact (0 < ε) := ⟨hε.1⟩
  have : PreconnectedSpace (slitSector ε (le_one_of_cusp hε)).domain := slitDisc_preconnected ε
  exact nativeSectorValue_eq_of_le ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n
    (slitOpen_le ℓ ε hε) s ⟨t, ht⟩ ⟨_, half_mem_slitDisc ε hε.1⟩

theorem nativeSectorValue_oppositeSlit (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε)))
    (t : ℂ) (ht : t ∈ oppositeSlitDisc ε) :
    nativeSectorValue ℓ (oppositeSlitSector ε (le_one_of_cusp hε)) (oppositeSlit_le_cusp hε) n s
      ⟨t, ht⟩ (oppositeSlitOpen_le ℓ ε hε (sectorBase_mem ℓ _ (oppositeSlit_le_cusp hε) ⟨t, ht⟩)) =
      nativePuncturedValue ℓ n ε hε s := by
  have : Fact (0 < ε) := ⟨hε.1⟩
  have : PreconnectedSpace (oppositeSlitSector ε (le_one_of_cusp hε)).domain :=
    oppositeSlitDisc_preconnected ε
  have h := nativeSectorValue_eq_of_le ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
    (oppositeSlit_le_cusp hε) n (oppositeSlitOpen_le ℓ ε hε) s
    ⟨t, ht⟩ ⟨_, upperPoint_mem_oppositeSlitDisc ε hε.1⟩
  rw [h, nativeSectorValue_overlap ℓ (slitSector ε (le_one_of_cusp hε))
    (oppositeSlitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) (oppositeSlit_le_cusp hε) n s
    (upperPoint ε) (upperPoint_mem_slitDisc ε hε.1) (upperPoint_mem_oppositeSlitDisc ε hε.1) _ 0
    (oppositeSlitSector_argument_upper ε (le_one_of_cusp hε) _ _ _
      (by rw [upperPoint_im]; linarith [hε.1])),
    Hpull_circuitMatrix_zero]
  exact nativeSectorValue_slit ℓ n ε hε s _ _

/-- The value of a section over the image of the punctured disc is invariant under the circuit. -/
theorem nativePuncturedValue_invariant (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n (nativePuncturedValue ℓ n ε hε s) =
      nativePuncturedValue ℓ n ε hε s := by
  have h := nativeSectorValue_overlap ℓ (slitSector ε (le_one_of_cusp hε))
    (oppositeSlitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) (oppositeSlit_le_cusp hε) n s
    (-upperPoint ε) (lowerPoint_mem_slitDisc ε hε.1) (lowerPoint_mem_oppositeSlitDisc ε hε.1)
    (slitOpen_le ℓ ε hε (sectorBase_mem ℓ _ (slit_le_cusp hε) ⟨_, lowerPoint_mem_slitDisc ε hε.1⟩)) 1
    (oppositeSlitSector_argument_lower ε (le_one_of_cusp hε) _ _ _ (by
      rw [Complex.neg_im, upperPoint_im]; linarith [hε.1]))
  rw [nativeSectorValue_oppositeSlit, nativeSectorValue_slit, circuitMatrix_one] at h
  exact h.symm

/-- The images of the two slit discs. -/
def nativeCover (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) : Bool → Opens CompactBaseCat
  | true => nativeSectorOpen ℓ (slitSector ε (le_one_of_cusp hε))
  | false => nativeSectorOpen ℓ (oppositeSlitSector ε (le_one_of_cusp hε))

theorem nativeCover_le (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) (i : Bool) :
    nativeCover ℓ ε hε i ≤ nativePuncturedDisc ℓ ε := by
  cases i
  · exact oppositeSlitOpen_le ℓ ε hε
  · exact slitOpen_le ℓ ε hε

/-- On the overlap of the images of the slit discs the two sector sections of an invariant class
have the same germs. -/
theorem nativeSectorSection_germ_overlap (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V)
    (x : ℂ) (hx : x ∈ slitDisc ε) (hx' : x ∈ oppositeSlitDisc ε) :
    (nativeDirectImage ℓ n).presheaf.germ (nativeSectorOpen ℓ (slitSector ε (le_one_of_cusp hε)))
        (sectorBase ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) ⟨x, hx⟩)
        (sectorBase_mem ℓ _ _ _)
        (nativeSectorSection ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n V) =
      (nativeDirectImage ℓ n).presheaf.germ
        (nativeSectorOpen ℓ (oppositeSlitSector ε (le_one_of_cusp hε)))
        (sectorBase ℓ (oppositeSlitSector ε (le_one_of_cusp hε)) (oppositeSlit_le_cusp hε) ⟨x, hx'⟩)
        (sectorBase_mem ℓ _ _ _)
        (nativeSectorSection ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
          (oppositeSlit_le_cusp hε) n V) := by
  apply nativeSectorEvaluation_injective ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
    (oppositeSlit_le_cusp hε) ⟨x, hx'⟩ n
  have h2 := nativeSectorEvaluation_section ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
    (oppositeSlit_le_cusp hε) n V ⟨x, hx'⟩
  refine Eq.trans ?_ h2.symm
  have hk : ∃ k : ℤ, (oppositeSlitSector ε (le_one_of_cusp hε)).argument ⟨x, hx'⟩ =
      (slitSector ε (le_one_of_cusp hε)).argument ⟨x, hx⟩ + k ∧
      Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n V = V := by
    rcases lt_or_gt_of_ne (im_ne_zero_of_mem_both hx hx') with him | him
    · exact ⟨1, oppositeSlitSector_argument_lower ε (le_one_of_cusp hε) x hx hx' him, by
        rw [circuitMatrix_one]; exact hV⟩
    · exact ⟨0, oppositeSlitSector_argument_upper ε (le_one_of_cusp hε) x hx hx' him,
        Hpull_circuitMatrix_zero n V⟩
  obtain ⟨k, hk, hkV⟩ := hk
  have h := nativeSectorValue_overlap ℓ (slitSector ε (le_one_of_cusp hε))
    (oppositeSlitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) (oppositeSlit_le_cusp hε) n
    (nativeSectorSection ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n V) x hx hx'
    (sectorBase_mem ℓ _ _ _) k hk
  have h1 := nativeSectorEvaluation_section ℓ (slitSector ε (le_one_of_cusp hε))
    (slit_le_cusp hε) n V ⟨x, hx⟩
  unfold nativeSectorValue at h
  refine h.trans ?_
  refine Eq.trans ?_ hkV
  exact congrArg _ h1

/-- The sector sections of a class over the members of the cover. -/
def nativeCoverSections (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n) :
    (i : Bool) → (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeCover ℓ ε hε i))
  | true => nativeSectorSection ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n V
  | false => nativeSectorSection ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
      (oppositeSlit_le_cusp hε) n V

theorem nativeCoverSections_compatible (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    TopCat.Presheaf.IsCompatible (nativeDirectImage ℓ n).obj (nativeCover ℓ ε hε)
      (nativeCoverSections ℓ n ε hε V) := by
  intro i j
  cases i <;> cases j
  · rw [show Opens.infLELeft (nativeCover ℓ ε hε false) (nativeCover ℓ ε hε false) =
      Opens.infLERight _ _ from Subsingleton.elim _ _]
  · apply TopCat.Presheaf.section_ext (nativeDirectImage ℓ n)
    intro x hx
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    have hx1 : x ∈ nativeCover ℓ ε hε false := hx.1
    obtain ⟨d, hd, rfl⟩ := hx.2
    have hd' : (d : ℂ) ∈ oppositeSlitDisc ε := ((cuspChart ℓ).mem_image_iff d).mp hx1
    exact (nativeSectorSection_germ_overlap ℓ n ε hε V hV d hd hd').symm
  · apply TopCat.Presheaf.section_ext (nativeDirectImage ℓ n)
    intro x hx
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    have hx2 : x ∈ nativeCover ℓ ε hε false := hx.2
    obtain ⟨d, hd, rfl⟩ := hx.1
    have hd' : (d : ℂ) ∈ oppositeSlitDisc ε := ((cuspChart ℓ).mem_image_iff d).mp hx2
    exact nativeSectorSection_germ_overlap ℓ n ε hε V hV d hd hd'
  · rw [show Opens.infLELeft (nativeCover ℓ ε hε true) (nativeCover ℓ ε hε true) =
      Opens.infLERight _ _ from Subsingleton.elim _ _]

theorem nativePuncturedDisc_le_iSup (ℓ : ℤ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) :
    nativePuncturedDisc ℓ ε ≤ iSup (nativeCover ℓ ε hε) := by
  rintro _ ⟨d, hd, rfl⟩
  rcases puncturedDisc_le ε hd with h | h
  · exact Opens.mem_iSup.mpr ⟨true, (cuspChart ℓ).base_mem_image d h⟩
  · exact Opens.mem_iSup.mpr ⟨false, (cuspChart ℓ).base_mem_image d h⟩

/-- The section over the image of the punctured disc glued from the sector sections of an
invariant class. -/
def nativePuncturedSection (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε)) :=
  Classical.choose ((nativeDirectImage ℓ n).existsUnique_gluing' (nativeCover ℓ ε hε)
    (nativePuncturedDisc ℓ ε) (fun i => homOfLE (nativeCover_le ℓ ε hε i))
    (nativePuncturedDisc_le_iSup ℓ ε hε) (nativeCoverSections ℓ n ε hε V)
    (nativeCoverSections_compatible ℓ n ε hε V hV))

theorem nativePuncturedSection_restrict (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) (i : Bool) :
    (nativeDirectImage ℓ n).obj.map (homOfLE (nativeCover_le ℓ ε hε i)).op
        (nativePuncturedSection ℓ n ε hε V hV) = nativeCoverSections ℓ n ε hε V i :=
  (Classical.choose_spec ((nativeDirectImage ℓ n).existsUnique_gluing' (nativeCover ℓ ε hε)
    (nativePuncturedDisc ℓ ε) (fun i => homOfLE (nativeCover_le ℓ ε hε i))
    (nativePuncturedDisc_le_iSup ℓ ε hε) (nativeCoverSections ℓ n ε hε V)
    (nativeCoverSections_compatible ℓ n ε hε V hV))).1 i

theorem nativePuncturedSection_germ (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) (i : Bool)
    (x : CompactBaseCat) (hx : x ∈ nativeCover ℓ ε hε i) :
    (nativeDirectImage ℓ n).presheaf.germ (nativePuncturedDisc ℓ ε) x (nativeCover_le ℓ ε hε i hx)
        (nativePuncturedSection ℓ n ε hε V hV) =
      (nativeDirectImage ℓ n).presheaf.germ (nativeCover ℓ ε hε i) x hx
        (nativeCoverSections ℓ n ε hε V i) := by
  rw [← nativePuncturedSection_restrict ℓ n ε hε V hV i, TopCat.Presheaf.germ_res_apply]

theorem nativePuncturedValue_section (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (V : Hco _root_.Geometry.Toric.A2.F n)
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V) :
    nativePuncturedValue ℓ n ε hε (nativePuncturedSection ℓ n ε hε V hV) = V := by
  unfold nativePuncturedValue nativeSectorValue
  rw [nativePuncturedSection_germ ℓ n ε hε V hV true _
    (sectorBase_mem ℓ _ (slit_le_cusp hε) ⟨_, half_mem_slitDisc ε hε.1⟩)]
  exact nativeSectorEvaluation_section ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε) n V
    ⟨_, half_mem_slitDisc ε hε.1⟩

theorem nativePuncturedSection_value (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    nativePuncturedSection ℓ n ε hε (nativePuncturedValue ℓ n ε hε s)
      (nativePuncturedValue_invariant ℓ n ε hε s) = s := by
  apply TopCat.Presheaf.section_ext (nativeDirectImage ℓ n)
  rintro _ ⟨d, hd, rfl⟩
  rcases puncturedDisc_le ε hd with h | h
  · rw [nativePuncturedSection_germ ℓ n ε hε _ _ true _ ((cuspChart ℓ).base_mem_image d h)]
    apply nativeSectorEvaluation_injective ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε)
      ⟨d, h⟩ n
    refine (nativeSectorEvaluation_section ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε)
      n _ ⟨d, h⟩).trans ?_
    exact (nativeSectorValue_slit ℓ n ε hε s d h).symm
  · rw [nativePuncturedSection_germ ℓ n ε hε _ _ false _ ((cuspChart ℓ).base_mem_image d h)]
    apply nativeSectorEvaluation_injective ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
      (oppositeSlit_le_cusp hε) ⟨d, h⟩ n
    refine (nativeSectorEvaluation_section ℓ (oppositeSlitSector ε (le_one_of_cusp hε))
      (oppositeSlit_le_cusp hε) n _ ⟨d, h⟩).trans ?_
    exact (nativeSectorValue_oppositeSlit ℓ n ε hε s d h).symm

theorem nativePuncturedValue_add (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s s' : (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    nativePuncturedValue ℓ n ε hε (s + s') =
      nativePuncturedValue ℓ n ε hε s + nativePuncturedValue ℓ n ε hε s' := by
  unfold nativePuncturedValue nativeSectorValue
  rw [map_add, map_add]

theorem nativePuncturedSection_congr (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    {V V' : Hco _root_.Geometry.Toric.A2.F n} (h : V = V')
    (hV : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V = V)
    (hV' : Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n V' = V') :
    nativePuncturedSection ℓ n ε hε V hV = nativePuncturedSection ℓ n ε hε V' hV' := by
  subst h
  rfl

/-- The sections of `Rᵇf_{ℓ*}ℤ` over the image of the punctured disc are the fixed lattice, by the
exterior coordinates of the value at `ε/2`. -/
def nativePuncturedCoordinates (ℓ : ℤ) (b : Fin 5) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2) :
    ((nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε)) : AddCommGrpCat) ≃+
      _root_.Center.Native.CuspFibre.Invariants b :=
  (show ((nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε)) : AddCommGrpCat) ≃+
      _root_.Geometry.Toric.A2.Invariants b from
  { toFun := fun s => ⟨torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε s), by
      show _root_.Geometry.Toric.A2.monodromy b *ᵥ _ = _
      rw [← torusExteriorCoordinates_monodromy, nativePuncturedValue_invariant]⟩
    invFun := fun x => nativePuncturedSection ℓ b.1 ε hε ((torusExteriorCoordinates b).symm x.1)
      (invariant_of_mem b x)
    left_inv := fun s => by
      refine Eq.trans ?_ (nativePuncturedSection_value ℓ b.1 ε hε s)
      exact nativePuncturedSection_congr ℓ b.1 ε hε (AddEquiv.symm_apply_apply _ _) _ _
    right_inv := fun x => by
      refine Subtype.ext ?_
      show torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε
        (nativePuncturedSection ℓ b.1 ε hε _ _)) = x.1
      rw [nativePuncturedValue_section, AddEquiv.apply_symm_apply]
    map_add' := fun s s' => by
      refine Subtype.ext ?_
      show torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε (s + s')) =
        torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε s) +
          torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε s')
      rw [nativePuncturedValue_add, map_add] }).trans (invariantsTransfer b)

theorem nativePuncturedCoordinates_val (ℓ : ℤ) (b : Fin 5) (ε : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (s : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    (nativePuncturedCoordinates ℓ b ε hε s).1 =
      torusExteriorCoordinates b (nativePuncturedValue ℓ b.1 ε hε s) :=
  rfl

theorem slitHalf_le : (slitSector (1/2) (by norm_num)).domain ≤ cuspDomain := slitDisc_le (1/2)

/-- The evaluation of the stalk of `Rⁿf_{ℓ*}ℤ` over a positive real point on the fibre torus through
the marking at angle zero. -/
def nativeRealEvaluation (ℓ : ℤ) (r : ℝ) (hr : 0 < r ∧ r < 1/2) (n : ℕ) :
    TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj
        (sectorBase ℓ (slitSector (1/2) (by norm_num)) slitHalf_le ⟨(r:ℂ), real_mem_slitDisc hr⟩) ⟶
      Hco _root_.Geometry.Toric.A2.F n :=
  nativeSectorEvaluation ℓ (slitSector (1/2) (by norm_num)) slitHalf_le ⟨(r:ℂ), real_mem_slitDisc hr⟩ n

/-- At a positive real point the evaluation through any slit disc is the real evaluation. -/
theorem nativeSectorEvaluation_slit_real (ℓ : ℤ) (ε r : ℝ) (hε : 0 < ε ∧ ε < 1/2)
    (hr : 0 < r ∧ r < ε) (n : ℕ) :
    nativeSectorEvaluation ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε)
        ⟨(r:ℂ), real_mem_slitDisc hr⟩ n =
      nativeRealEvaluation ℓ r ⟨hr.1, lt_trans hr.2 hε.2⟩ n := by
  unfold nativeRealEvaluation nativeSectorEvaluation
  have h : (nativeSectorFibreHomeo ℓ (slitSector ε (le_one_of_cusp hε)) (slit_le_cusp hε)
      ⟨(r:ℂ), real_mem_slitDisc hr⟩).toHomotopyEquiv.toFun =
      (nativeSectorFibreHomeo ℓ (slitSector (1/2) (by norm_num)) slitHalf_le
        ⟨(r:ℂ), real_mem_slitDisc ⟨hr.1, lt_trans hr.2 hε.2⟩⟩).toHomotopyEquiv.toFun :=
    ContinuousMap.ext fun x => rfl
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom,
    AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom, h]

/-- The coordinates of a section are the exterior coordinates of its value at any positive real
point. -/
theorem nativePuncturedCoordinates_evaluation (ℓ : ℤ) (b : Fin 5) (ε r : ℝ)
    (hε : 0 < ε ∧ ε < 1/2) (hr : 0 < r ∧ r < ε)
    (s : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    (nativePuncturedCoordinates ℓ b ε hε s).1 = torusExteriorCoordinates b
      ((nativeRealEvaluation ℓ r ⟨hr.1, lt_trans hr.2 hε.2⟩ b.1).hom
        ((nativeDirectImage ℓ b.1).presheaf.germ (nativePuncturedDisc ℓ ε)
          (sectorBase ℓ (slitSector (1/2) (by norm_num)) slitHalf_le
            ⟨(r:ℂ), real_mem_slitDisc ⟨hr.1, lt_trans hr.2 hε.2⟩⟩)
          (slitOpen_le ℓ ε hε (sectorBase_mem ℓ _ (slit_le_cusp hε) ⟨(r:ℂ), real_mem_slitDisc hr⟩))
          s)) := by
  rw [nativePuncturedCoordinates_val, ← nativeSectorValue_slit ℓ b.1 ε hε s (r:ℂ) (real_mem_slitDisc hr)]
  unfold nativeSectorValue
  rw [nativeSectorEvaluation_slit_real ℓ ε r hε hr]

theorem nativePuncturedDisc_mono (ℓ : ℤ) {δ ε : ℝ} (h : δ ≤ ε) :
    nativePuncturedDisc ℓ δ ≤ nativePuncturedDisc ℓ ε :=
  (cuspChart ℓ).image_mono fun _ ht => ⟨lt_of_lt_of_le ht.1 h, ht.2⟩

theorem nativePuncturedCoordinates_restrict (ℓ : ℤ) (b : Fin 5) (ε δ : ℝ)
    (hε : 0 < ε ∧ ε < 1/2) (hδ : 0 < δ ∧ δ < 1/2) (hδε : δ ≤ ε)
    (s : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativePuncturedDisc ℓ ε))) :
    nativePuncturedCoordinates ℓ b δ hδ
      ((nativeDirectImage ℓ b.1).obj.map (homOfLE (nativePuncturedDisc_mono ℓ hδε)).op s) =
    nativePuncturedCoordinates ℓ b ε hε s := by
  have hr : 0 < δ/2 ∧ δ/2 < δ := ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have hr' : 0 < δ/2 ∧ δ/2 < ε := ⟨hr.1, lt_of_lt_of_le hr.2 hδε⟩
  refine Subtype.ext ?_
  refine (nativePuncturedCoordinates_evaluation ℓ b δ (δ/2) hδ hr _).trans ?_
  refine Eq.trans ?_ (nativePuncturedCoordinates_evaluation ℓ b ε (δ/2) hε hr' s).symm
  rw [TopCat.Presheaf.germ_res_apply]

end Center.Native.CuspFibre
