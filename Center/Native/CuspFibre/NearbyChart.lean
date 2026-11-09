/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.Geometry
import Center.Native.CuspFibre.StalkEvaluation
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.BaseChart
import Lib.Geometry.Toric.A2.NearbySections

/-!
# The native family over the punctured cusp disc is the model family

The projection of the native cap to the compactified base factors through the height:
`capProjection p = discBase (capHeight p)`, where `discBase t` is the cusp point for `t = 0` and
the point of angle `arg t / 2π` and depth `|t|` of the cusp end otherwise
(`capProjection_eq_discBase`).  On the punctured disc of radius `1/2` the map `discBase` is an open
embedding: an open `W` is carried to the image under the open cusp end of the open set of polar
coordinates `r e^{2πiθ} ∈ W` (`discBase_image`).  The native cap identification and the literal
preimage of the gluing therefore identify the model family over the punctured disc with the
native family over its image (`cuspChart`), so the native family has cofinal retractions onto
its fibres there, transported from the sectors of the model.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre

open ToricCap
attribute [local instance] nativeModelHypotheses

/-! ### The base point of a height -/

/-- The point `r e^{2πiθ}` of the plane with angle `θ` and modulus `r`. -/
def polarPoint (x : Circle₁ × Collar) : ℂ :=
  ((x.2 : ℝ) : ℂ) * ((AddCircle.homeomorphCircle one_ne_zero x.1 : Circle) : ℂ)

theorem continuous_polarPoint : Continuous polarPoint :=
  (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
    ((continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp
      ((AddCircle.homeomorphCircle one_ne_zero).continuous.comp continuous_fst))

theorem norm_polarPoint (x : Circle₁ × Collar) : ‖polarPoint x‖ = (x.2 : ℝ) := by
  rw [polarPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos x.2.2.1]

theorem polarPoint_ne_zero (x : Circle₁ × Collar) : polarPoint x ≠ 0 := by
  intro h
  have := norm_polarPoint x
  rw [h, norm_zero] at this
  linarith [x.2.2.1]

theorem unitOf_polarPoint (x : Circle₁ × Collar) :
    unitOf (polarPoint x) = AddCircle.homeomorphCircle one_ne_zero x.1 := by
  apply Circle.ext
  rw [coe_unitOf (polarPoint_ne_zero x), norm_polarPoint, polarPoint,
    mul_div_cancel_left₀ _ (by exact_mod_cast x.2.2.1.ne')]

theorem angle_polarPoint (x : Circle₁ × Collar) : angle (polarPoint x) = x.1 := by
  rw [angle, unitOf_polarPoint, Homeomorph.symm_apply_apply]

/-- A nonzero complex number is its modulus times its unit vector. -/
theorem polar_unitOf {t : ℂ} (ht : t ≠ 0) :
    ((‖t‖ : ℝ) : ℂ) * ((AddCircle.homeomorphCircle one_ne_zero (angle t) : Circle) : ℂ) = t := by
  rw [angle, Homeomorph.apply_symm_apply, coe_unitOf ht,
    mul_div_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr ht))]

/-- The collar coordinate `|t|` of a point of the punctured unit disc. -/
def collarOf {t : ℂ} (h : t ≠ 0 ∧ ‖t‖ < 1) : Collar := ⟨‖t‖, norm_pos_iff.mpr h.1, h.2⟩

/-- The point of the compactified base over the height `t`: the cusp point at `0`, the point of
angle `arg t / 2π` and depth `|t|` of the cusp end otherwise. -/
def discBase (t : ℂ) : CompactBase :=
  if h : t ≠ 0 ∧ ‖t‖ < 1 then
    (baseCuspEnd (1/2) (by norm_num) (angle t, collarOf h) : CompactBase)
  else cuspPoint

theorem discBase_of_ne {t : ℂ} (h : t ≠ 0 ∧ ‖t‖ < 1) :
    discBase t = (baseCuspEnd (1/2) (by norm_num) (angle t, collarOf h) : CompactBase) :=
  dif_pos h

theorem discBase_zero : discBase 0 = cuspPoint := dif_neg (fun h => h.1 rfl)

theorem polarPoint_mem (x : Circle₁ × Collar) : polarPoint x ≠ 0 ∧ ‖polarPoint x‖ < 1 :=
  ⟨polarPoint_ne_zero x, by rw [norm_polarPoint]; exact x.2.2.2⟩

theorem discBase_polarPoint (x : Circle₁ × Collar) :
    discBase (polarPoint x) = (baseCuspEnd (1/2) (by norm_num) x : CompactBase) := by
  rw [discBase_of_ne (polarPoint_mem x)]
  congr 2
  refine Prod.ext (angle_polarPoint x) (Subtype.ext ?_)
  exact norm_polarPoint x

/-- The projection of the native cap is `discBase` of the height. -/
theorem capProjection_eq_discBase (p : ToricCap.Cap) :
    capProjection (1/2) (by norm_num) p = discBase (capHeight p) := by
  by_cases h : capHeight p = 0
  · rw [capProjection_of_eq _ h, h, discBase_zero]
  · rw [capProjection_of_ne _ h, discBase_of_ne ⟨h, norm_capHeight_lt_one p⟩]
    congr 3
    exact Subtype.ext (depth_val h)

theorem toricProjection_capInclusion (ℓ : ℤ) (p : ToricCap.Cap) :
    toricCuspCap.projectionHom ℓ (toricCuspCap.capInclusion ℓ p) = discBase (capHeight p) :=
  capProjection_eq_discBase p

theorem baseCuspEnd_half_injective : Function.Injective (baseCuspEnd (1/2) (by norm_num)) :=
  native_base_inputs.2.2.1.injective

/-- `discBase` is injective on the unit disc. -/
theorem discBase_injOn : Set.InjOn discBase {t : ℂ | ‖t‖ < 1} := by
  intro t ht t' ht' h
  by_cases h0 : t = 0
  · by_contra hne
    have h0' : t' ≠ 0 := fun h' => hne (h0.trans h'.symm)
    rw [h0, discBase_zero, discBase_of_ne ⟨h0', ht'⟩] at h
    exact OnePoint.coe_ne_infty _ h.symm
  · by_cases h0' : t' = 0
    · rw [h0', discBase_zero, discBase_of_ne ⟨h0, ht⟩] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · rw [discBase_of_ne ⟨h0, ht⟩, discBase_of_ne ⟨h0', ht'⟩] at h
      have h1 := baseCuspEnd_half_injective (OnePoint.coe_injective h)
      have ha : angle t = angle t' := congrArg Prod.fst h1
      have hn : ‖t‖ = ‖t'‖ := congrArg (fun x : Circle₁ × Collar => (x.2 : ℝ)) h1
      rw [← polar_unitOf h0, ← polar_unitOf h0', ha, hn]

/-- The image under `discBase` of a set in the punctured unit disc is the image under the cusp end
of its polar coordinates. -/
theorem discBase_image {W : Set ℂ} (hW : W ⊆ {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}) :
    discBase '' W = OnePoint.some '' (baseCuspEnd (1/2) (by norm_num) '' (polarPoint ⁻¹' W)) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨baseCuspEnd (1/2) (by norm_num) (angle t, collarOf (hW ht)),
      ⟨(angle t, collarOf (hW ht)), ?_, rfl⟩, (discBase_of_ne (hW ht)).symm⟩
    show polarPoint (angle t, collarOf (hW ht)) ∈ W
    rw [polarPoint]
    exact (polar_unitOf (hW ht).1).symm ▸ ht
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨polarPoint x, hx, discBase_polarPoint x⟩

theorem isOpen_discBase_image {W : Set ℂ} (hW : W ⊆ {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1}) (hWo : IsOpen W) :
    IsOpen (discBase '' W) := by
  rw [discBase_image hW]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (native_base_inputs.2.2.1.isOpenMap _ (hWo.preimage continuous_polarPoint))

theorem continuousOn_discBase : ContinuousOn discBase {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Set.domRestrict {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1} discBase = fun t =>
      ((baseCuspEnd (1/2) (by norm_num) (angle t.1, collarOf t.2) : BaseOrbifold) : CompactBase) := by
    funext t
    exact discBase_of_ne t.2
  rw [this]
  refine OnePoint.continuous_coe.comp (native_base_inputs.2.2.1.continuous.comp ?_)
  refine Continuous.prodMk ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_angle.mono fun t ht => ht.1)
  · exact (continuous_subtype_val.norm).subtype_mk _

/-! ### The chart -/

/-- The punctured disc of radius `1/2`, the domain of the chart. -/
abbrev cuspDomain : Opens (TopCat.of ℂ) := _root_.Geometry.Toric.A2.puncturedDisc (1/2)

theorem cuspDomain_subset : (cuspDomain : Set ℂ) ⊆ {t : ℂ | t ≠ 0 ∧ ‖t‖ < 1} :=
  fun _ ht => ⟨ht.2, lt_trans ht.1 (by norm_num)⟩

theorem discBase_mem_nativeCuspSet {t : ℂ} (ht : t ∈ cuspDomain) {ε : ℝ} (hε : ‖t‖ < ε) :
    discBase t ∈ nativeCuspSet ε := by
  rw [discBase_of_ne (cuspDomain_subset ht)]
  exact Or.inr ⟨_, ⟨(angle t, collarOf (cuspDomain_subset ht)), hε, rfl⟩, rfl⟩

theorem discBase_mem_range_capInclusion (ℓ : ℤ) (x : _root_.Center.Native.ToricClosed ℓ)
    (hx : toricProjection ℓ x ∈ discBase '' (cuspDomain : Set ℂ)) :
    x ∈ Set.range (toricCuspCap.capInclusion ℓ) := by
  obtain ⟨t, ht, hxt⟩ := hx
  have h1 : ‖t‖ < 1/2 := ht.1
  refine (native_gluing_inputs ℓ).2.1 ((‖t‖ + 1/2) / 2) (by positivity) (by linarith) x ?_
  rw [← hxt]
  exact discBase_mem_nativeCuspSet ht (by linarith)

/-- The native cap over the punctured disc as the literal preimage of its image. -/
def cuspPreimageHomeo (ℓ : ℤ) :
    {c : ToricCap.Cap // capHeight c ∈ (cuspDomain : Set ℂ)} ≃ₜ
      ((toricCuspCap.projectionHom ℓ).hom ⁻¹' (discBase '' (cuspDomain : Set ℂ))) :=
  _root_.Geometry.Toric.A2.completePreimageHomeo
    ⟨toricCuspCap.inclusion ℓ, toricCuspCap.continuous_inclusion ℓ⟩
    ⟨toricCuspCap.capInclusion ℓ, toricCuspCap.continuous_capInclusion ℓ⟩
    (toricCuspCap.projectionHom ℓ).hom (discBase '' (cuspDomain : Set ℂ))
    {c | capHeight c ∈ (cuspDomain : Set ℂ)}
    (native_gluing_inputs ℓ).1
    (fun x => by
      rcases Glue.exists_rep x with ⟨o, rfl⟩ | ⟨y, -, rfl⟩
      · exact Or.inl ⟨o, rfl⟩
      · exact Or.inr ⟨y, rfl⟩)
    (fun c => by
      have e : capProjection (1/2) (by norm_num) c = discBase (capHeight c) :=
        capProjection_eq_discBase c
      show capProjection (1/2) (by norm_num) c ∈ discBase '' (cuspDomain : Set ℂ) ↔
        capHeight c ∈ (cuspDomain : Set ℂ)
      rw [e]
      constructor
      · rintro ⟨t, ht, h⟩
        have := discBase_injOn (show ‖t‖ < 1 from lt_trans (show ‖t‖ < 1/2 from ht.1) (by norm_num))
          (norm_capHeight_lt_one c) h
        rw [← this]
        exact ht
      · intro h
        exact ⟨_, h, rfl⟩)
    (fun o ho => discBase_mem_range_capInclusion ℓ _ ho)

theorem cuspPreimageHomeo_val (ℓ : ℤ) (c : {c : ToricCap.Cap // capHeight c ∈ (cuspDomain : Set ℂ)}) :
    (cuspPreimageHomeo ℓ c).1 = toricCuspCap.capInclusion ℓ c.1 :=
  rfl

/-- The base embedding of the chart. -/
def cuspBase (d : cuspDomain) : CompactBaseCat := discBase d

theorem cuspBase_isOpenEmbedding : IsOpenEmbedding cuspBase := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.mp (continuousOn_discBase.mono cuspDomain_subset)
  · intro d d' h
    exact Subtype.ext (discBase_injOn (cuspDomain_subset d.2).2 (cuspDomain_subset d'.2).2 h)
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := hU
    have : cuspBase '' (Subtype.val ⁻¹' W) = discBase '' (W ∩ (cuspDomain : Set ℂ)) := by
      ext y
      constructor
      · rintro ⟨d, hd, rfl⟩
        exact ⟨d, ⟨hd, d.2⟩, rfl⟩
      · rintro ⟨t, ⟨htW, htD⟩, rfl⟩
        exact ⟨⟨t, htD⟩, htW, rfl⟩
    rw [this]
    exact isOpen_discBase_image (fun t ht => cuspDomain_subset ht.2) (hW.inter cuspDomain.isOpen)

theorem range_cuspBase : Set.range cuspBase = discBase '' (cuspDomain : Set ℂ) := by
  ext y
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨d, d.2, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩

/-- The model cap over the punctured disc as the native cap over it. -/
def modelCuspHomeo :
    ((Opens.map (TopCat.ofHom _root_.Geometry.Toric.A2.q)).obj cuspDomain) ≃ₜ
      {c : ToricCap.Cap // capHeight c ∈ (cuspDomain : Set ℂ)} :=
  nativeCapEquiv.subtype fun p => by
    show _root_.Geometry.Toric.A2.q p ∈ (cuspDomain : Set ℂ) ↔
      capHeight (nativeCapEquiv p) ∈ (cuspDomain : Set ℂ)
    rw [nativeCapEquiv_q]

/-- The chart of the native family over the punctured disc of radius `1/2` by the model family. -/
def cuspChart (ℓ : ℤ) : _root_.Geometry.Toric.A2.BaseChart
    (TopCat.ofHom _root_.Geometry.Toric.A2.q) (toricCuspCap.projectionHom ℓ) where
  domain := cuspDomain
  base := cuspBase
  base_isOpenEmbedding := cuspBase_isOpenEmbedding
  total := (modelCuspHomeo.trans (cuspPreimageHomeo ℓ)).trans
    (Homeomorph.setCongr (by rw [range_cuspBase]))
  total_over x := by
    show (toricCuspCap.projectionHom ℓ) (toricCuspCap.capInclusion ℓ (nativeCapEquiv x.1)) =
      discBase (_root_.Geometry.Toric.A2.q x.1)
    rw [toricProjection_capInclusion, nativeCapEquiv_q]

theorem cuspChart_total_val (ℓ : ℤ)
    (x : (Opens.map (TopCat.ofHom _root_.Geometry.Toric.A2.q)).obj cuspDomain) :
    ((cuspChart ℓ).total x).1 = toricCuspCap.capInclusion ℓ (nativeCapEquiv x.1) :=
  rfl

theorem cuspChart_base (ℓ : ℤ) (d : cuspDomain) : (cuspChart ℓ).base d = discBase d := rfl

end Center.Native.CuspFibre
