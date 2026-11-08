/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.CuspFibre.NearbySections
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.InwardSpecialization
import Lib.Topology.Sheaves.FiniteComplementExtension
import Lib.Topology.Sheaves.OpenRestriction.SingletonComplement

/-!
# The native unit `Rᵇf_{ℓ*}ℤ ⟶ j_*j^*Rᵇf_{ℓ*}ℤ` at the cusp

Let `j` be the inclusion of the complement of the cusp point.  For every framing `ℓ`, the
neighbourhoods of the cusp are cofinally the cusp sets of depth `ε < 1/2`, and the trace of such
a set on the complement of the cusp is the image of the punctured disc of radius `ε` under the
chart of the native family by the model family.  The nearby stalk `(j_*j^*Rᵇf_{ℓ*}ℤ)_cusp` is
therefore the fixed lattice `(∧ᵇV)^{T₀}`, by the exterior coordinates of the value of a section
at a nearby fibre `F_r`, marked by the native collar at angle zero
(`nativeNearbyCoordinates`, `nativeNearbyCoordinates_evaluation`).

A class `α` of the central fibre is the germ of its pullback `R_ε^*α` along the Clemens
retraction of the tube; its image under the unit is evaluated at `F_r` by `j_r^*R_ε^*α`, which
is the pullback of `α` along the collapse.  Hence the unit on the stalk at the cusp is the
specialization isomorphism in the stalk and nearby coordinates
(`nativeNearbyUnit_eq_specialization`), and since the complement of the punctured base is the
single cusp point, the unit is an isomorphism of sheaves (`nativeNearbyUnitIso`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Center.Native.CuspFibre
open TopCat.Sheaf.OpenRestriction
attribute [local instance] HasDerivedCategory.standard

def nativePuncturedBase : Opens _root_.Center.Native.CompactBaseCat :=
  ⟨{p | p≠_root_.Center.Native.cuspPoint},isOpen_ne⟩

open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] nativeModelHypotheses

/-! ### The punctured cusp sets -/

/-- The trace of the cusp set of depth `ε` on the complement of the cusp is the image of the
punctured disc of radius `ε`. -/
theorem nativeCuspOpen_inf_eq (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
    nativeCuspOpen ε hε ⊓ nativePuncturedBase = nativePuncturedDisc ℓ ε := by
  ext x
  constructor
  · rintro ⟨hx, hx0⟩
    rcases hx with hx | ⟨b, ⟨θ, hθ, rfl⟩, rfl⟩
    · exact absurd (Set.mem_singleton_iff.mp hx) hx0
    · have hp : polarPoint θ ∈ cuspDomain :=
        ⟨by show ‖polarPoint θ‖ < 1/2; rw [norm_polarPoint]; exact lt_trans hθ hε.2,
          polarPoint_ne_zero θ⟩
      refine ⟨⟨polarPoint θ, hp⟩, ⟨?_, polarPoint_ne_zero θ⟩, discBase_polarPoint θ⟩
      show ‖polarPoint θ‖ < ε
      rw [norm_polarPoint]
      exact hθ
  · rintro ⟨d, hd, rfl⟩
    refine ⟨discBase_mem_nativeCuspSet d.2 hd.1, ?_⟩
    show discBase d ≠ _root_.Center.Native.cuspPoint
    rw [discBase_of_ne (cuspDomain_subset d.2)]
    exact OnePoint.coe_ne_infty _

theorem nativePuncturedDisc_le_inf (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
    nativePuncturedDisc ℓ ε ≤ nativeCuspOpen ε hε ⊓ nativePuncturedBase :=
  (nativeCuspOpen_inf_eq ℓ ε hε).ge

/-! ### Nearby points and fibres -/

def nativeNearbyPoint (r : ℝ) (hr : 0<r ∧ r<1/2) : _root_.Center.Native.CompactBaseCat :=
  OnePoint.some (_root_.Center.Native.baseCuspEnd (1/2) (by norm_num) (0,⟨r,hr.1,by linarith [hr.2]⟩))

theorem angle_real {r : ℝ} (hr : 0 < r) : ToricCap.angle (r : ℂ) = 0 := by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [ToricCap.angle, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero]
  apply Circle.ext
  rw [ToricCap.coe_unitOf h0, Circle.coe_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    div_self h0]

/-- The base point over a positive real height is the nearby point. -/
theorem discBase_real (r : ℝ) (hr : 0<r ∧ r<1/2) :
    discBase (r : ℂ) = nativeNearbyPoint r hr := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  have h : (r : ℂ) ≠ 0 ∧ ‖(r : ℂ)‖ < 1 := ⟨by exact_mod_cast hr.1.ne', by rw [hn]; linarith [hr.2]⟩
  rw [discBase_of_ne h]
  unfold nativeNearbyPoint
  congr 2
  exact Prod.ext (angle_real hr.1) (Subtype.ext hn)

/-- The point `r` of the slit disc of radius `1/2`. -/
abbrev realPoint (r : ℝ) (hr : 0<r ∧ r<1/2) : (_root_.Geometry.Toric.A2.slitSector (1/2) (by norm_num)).domain :=
  ⟨(r:ℂ), _root_.Geometry.Toric.A2.real_mem_slitDisc hr⟩

def nativeNearbyFibreHomeo (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) :
  _root_.Geometry.Toric.A2.F ≃ₜ Fibre (_root_.Center.Native.toricCuspCap.projectionHom ℓ) (nativeNearbyPoint r hr) :=
  (nativeSectorFibreHomeo ℓ _ slitHalf_le (realPoint r hr)).trans
    (Homeomorph.setCongr (by rw [show sectorBase ℓ _ slitHalf_le (realPoint r hr) =
      nativeNearbyPoint r hr from discBase_real r hr]))

/-- The nearby marking is the model marking read in the native cap. -/
theorem nativeNearbyFibreHomeo_model (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) (x : _root_.Geometry.Toric.A2.F) :
    (nativeNearbyFibreHomeo ℓ r hr x).1 = _root_.Center.Native.toricCuspCap.capInclusion ℓ
      (nativeCapEquiv (_root_.Geometry.Toric.A2.marking r ⟨hr.1, by linarith [hr.2]⟩ x)) := by
  show _root_.Center.Native.toricCuspCap.capInclusion ℓ (nativeCapEquiv
    (_root_.Geometry.Toric.A2.sectorMark ‖(r:ℂ)‖ _ (Complex.arg (r:ℂ) / (2 * Real.pi)) x)) = _
  congr 2
  refine _root_.Geometry.Toric.A2.sectorMark_congr ?_ _ _ ?_ x
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  · rw [Complex.arg_ofReal_of_nonneg hr.1.le, zero_div]

theorem nativeNearbyFibreHomeo_val (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) (x : _root_.Geometry.Toric.A2.F) :
  (nativeNearbyFibreHomeo ℓ r hr x).1 = _root_.Center.Native.toricCuspCap.capInclusion ℓ
    (_root_.Center.Native.ToricCap.collarTorus x 0 ⟨r,hr.1,by linarith [hr.2]⟩) := by
  rw [nativeNearbyFibreHomeo_model, nativeCapEquiv_marking]

theorem nativeNearbyCofinalRetractions (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) :
  _root_.Geometry.Toric.A2.CofinalRetractions (_root_.Center.Native.toricCuspCap.projectionHom ℓ) (nativeNearbyPoint r hr) :=
  discBase_real r hr ▸ nativeSectorCofinal ℓ _ slitHalf_le (realPoint r hr)

def nativeNearbyFibreEvaluation (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) (n : ℕ) :
  TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj (nativeNearbyPoint r hr) ⟶ _root_.Geometry.Toric.A2.Hco _root_.Geometry.Toric.A2.F n :=
  _root_.Geometry.Toric.A2.canonicalFibreEvaluation (_root_.Center.Native.toricCuspCap.projectionHom ℓ) (nativeNearbyPoint r hr)
    (_root_.Center.Native.toricCuspCap.Resolution ℓ) (nativeNearbyCofinalRetractions ℓ r hr) n ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso _root_.Geometry.Toric.A2.Zcoeff
      (nativeNearbyFibreHomeo ℓ r hr).toHomotopyEquiv n).hom

/-- The nearby evaluation of a germ is its real evaluation. -/
theorem nativeNearbyFibreEvaluation_germ (ℓ : ℤ) (r : ℝ) (hr : 0<r ∧ r<1/2) (n : ℕ)
    (U : Opens CompactBaseCat) (h : nativeNearbyPoint r hr ∈ U)
    (h' : sectorBase ℓ _ slitHalf_le (realPoint r hr) ∈ U)
    (s : (nativeDirectImage ℓ n).obj.obj (Opposite.op U)) :
    (nativeNearbyFibreEvaluation ℓ r hr n).hom ((nativeDirectImage ℓ n).presheaf.germ U _ h s) =
      (nativeRealEvaluation ℓ r hr n).hom ((nativeDirectImage ℓ n).presheaf.germ U _ h' s) :=
  _root_.Geometry.Toric.A2.canonicalFibreEvaluation_point_congr
    (toricCuspCap.projectionHom ℓ) (toricCuspCap.Resolution ℓ) (discBase_real r hr)
    (nativeSectorCofinal ℓ _ slitHalf_le (realPoint r hr)) (nativeNearbyCofinalRetractions ℓ r hr)
    (nativeSectorFibreHomeo ℓ _ slitHalf_le (realPoint r hr)) n U h' h s

/-! ### The nearby stalk -/

def nativePuncturedSectionGerm (ℓ : ℤ) (n : ℕ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
  (nativeDirectImage ℓ n).obj.obj (Opposite.op (nativeCuspOpen ε hε ⊓ nativePuncturedBase)) ⟶
    nearbySectionsStalk nativePuncturedBase (nativeDirectImage ℓ n) _root_.Center.Native.cuspPoint :=
  (nearbyExtensionObjIso nativePuncturedBase (nativeDirectImage ℓ n) (nativeCuspOpen ε hε)).inv ≫
    TopCat.Presheaf.germ ((nearbyExtension nativePuncturedBase).obj (nativeDirectImage ℓ n)).obj
      (nativeCuspOpen ε hε) _root_.Center.Native.cuspPoint (Or.inl rfl)

/-- Coordinates of restrictions to punctured discs of a section over a common open agree. -/
theorem nativePuncturedCoordinates_restrict_eq (ℓ : ℤ) (b : Fin 5) {W : Opens CompactBaseCat}
    (ε ε' : ℝ) (hε : 0<ε ∧ ε<1/2) (hε' : 0<ε' ∧ ε'<1/2)
    (f : nativePuncturedDisc ℓ ε ⟶ W) (f' : nativePuncturedDisc ℓ ε' ⟶ W)
    (x : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op W)) :
    nativePuncturedCoordinates ℓ b ε hε ((nativeDirectImage ℓ b.1).obj.map f.op x) =
      nativePuncturedCoordinates ℓ b ε' hε' ((nativeDirectImage ℓ b.1).obj.map f'.op x) := by
  set m := min ε ε'
  have hm : 0 < m ∧ m < 1/2 := ⟨lt_min hε.1 hε'.1, lt_of_le_of_lt (min_le_left _ _) hε.2⟩
  rw [← nativePuncturedCoordinates_restrict ℓ b ε m hε hm (min_le_left _ _),
    ← nativePuncturedCoordinates_restrict ℓ b ε' m hε' hm (min_le_right _ _)]
  congr 1
  have e : ∀ (g : nativePuncturedDisc ℓ m ⟶ nativePuncturedDisc ℓ ε)
      (g' : nativePuncturedDisc ℓ m ⟶ nativePuncturedDisc ℓ ε'),
      (nativeDirectImage ℓ b.1).obj.map f.op ≫ (nativeDirectImage ℓ b.1).obj.map g.op =
        (nativeDirectImage ℓ b.1).obj.map f'.op ≫ (nativeDirectImage ℓ b.1).obj.map g'.op := by
    intro g g'
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  exact ConcreteCategory.congr_hom (e _ _) x

/-- Coordinates of restrictions to punctured discs agree through a further restriction. -/
theorem nativePuncturedCoordinates_restrict_eq₂ (ℓ : ℤ) (b : Fin 5)
    {W W' : Opens CompactBaseCat} (g : W' ⟶ W) (ε ε' : ℝ) (hε : 0<ε ∧ ε<1/2)
    (hε' : 0<ε' ∧ ε'<1/2) (f : nativePuncturedDisc ℓ ε ⟶ W') (f' : nativePuncturedDisc ℓ ε' ⟶ W)
    (x : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op W)) :
    nativePuncturedCoordinates ℓ b ε hε
        ((nativeDirectImage ℓ b.1).obj.map f.op ((nativeDirectImage ℓ b.1).obj.map g.op x)) =
      nativePuncturedCoordinates ℓ b ε' hε' ((nativeDirectImage ℓ b.1).obj.map f'.op x) := by
  have e : (nativeDirectImage ℓ b.1).obj.map g.op ≫ (nativeDirectImage ℓ b.1).obj.map f.op =
      (nativeDirectImage ℓ b.1).obj.map (f ≫ g).op := by
    rw [← Functor.map_comp]
    rfl
  rw [← ConcreteCategory.comp_apply, e]
  exact nativePuncturedCoordinates_restrict_eq ℓ b ε ε' hε hε' (f ≫ g) f' x

theorem exists_cuspRadius (U : Opens CompactBaseCat) (h0 : _root_.Center.Native.cuspPoint ∈ U) :
    ∃ ε : ℝ, ∃ hε : 0<ε ∧ ε<1/2, nativeCuspOpen ε hε ≤ U := by
  obtain ⟨ε, hε, hεm, hsub⟩ := nativeCuspSet_cofinal U h0 1 one_pos
  exact ⟨ε, ⟨hε, lt_of_lt_of_le hεm (min_le_left _ _)⟩, hsub⟩

/-- A depth of a cusp set inside a neighbourhood of the cusp. -/
def cuspRadius (U : Opens CompactBaseCat) (h0 : _root_.Center.Native.cuspPoint ∈ U) : ℝ :=
  Classical.choose (exists_cuspRadius U h0)

theorem cuspRadius_spec (U : Opens CompactBaseCat) (h0 : _root_.Center.Native.cuspPoint ∈ U) :
    ∃ hε : 0 < cuspRadius U h0 ∧ cuspRadius U h0 < 1/2, nativeCuspOpen (cuspRadius U h0) hε ≤ U :=
  Classical.choose_spec (exists_cuspRadius U h0)

theorem cuspRadius_mem (U : Opens CompactBaseCat) (h0 : _root_.Center.Native.cuspPoint ∈ U) :
    0 < cuspRadius U h0 ∧ cuspRadius U h0 < 1/2 :=
  (cuspRadius_spec U h0).1

theorem cuspRadius_le (U : Opens CompactBaseCat) (h0 : _root_.Center.Native.cuspPoint ∈ U) :
    nativeCuspOpen (cuspRadius U h0) (cuspRadius_mem U h0) ≤ U :=
  (cuspRadius_spec U h0).2

/-- The trace on the complement of the cusp of an open of the base, as an open of the base. -/
abbrev nativeNearbyOpen (U : Opens CompactBaseCat) : Opens CompactBaseCat :=
  (openImage nativePuncturedBase).obj (preimageOpen nativePuncturedBase U)

theorem nativePuncturedDisc_le_nearbyOpen (ℓ : ℤ) {ε : ℝ} (hε : 0<ε ∧ ε<1/2)
    {U : Opens CompactBaseCat} (h : nativeCuspOpen ε hε ≤ U) :
    nativePuncturedDisc ℓ ε ≤ nativeNearbyOpen U := by
  intro x hx
  have hx' := nativePuncturedDisc_le_inf ℓ ε hε hx
  exact ⟨⟨x, hx'.2⟩, h hx'.1, rfl⟩

theorem nativeNearbyOpen_le (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
    nativeNearbyOpen (nativeCuspOpen ε hε) ≤ nativePuncturedDisc ℓ ε := by
  rintro _ ⟨y, hy, rfl⟩
  rw [← nativeCuspOpen_inf_eq ℓ ε hε]
  exact ⟨hy, y.2⟩

/-- The coordinates of the sections of `j_*j^*Rᵇf_{ℓ*}ℤ` near the cusp, through the punctured disc
of a chosen depth. -/
def nativeNearbyEvaluation (ℓ : ℤ) (b : Fin 5) :
    TopCat.Presheaf.CompatibleNeighborhoodEvaluation
      ((nearbyExtension nativePuncturedBase).obj (nativeDirectImage ℓ b.1)).obj
      _root_.Center.Native.cuspPoint (AddCommGrpCat.of (Invariants b)) where
  app U := AddCommGrpCat.ofHom
    ((nativePuncturedCoordinates ℓ b (cuspRadius U.1 U.2) (cuspRadius_mem U.1 U.2)).toAddMonoidHom.comp
      ((nativeDirectImage ℓ b.1).obj.map
        (homOfLE (nativePuncturedDisc_le_nearbyOpen ℓ (cuspRadius_mem U.1 U.2)
          (cuspRadius_le U.1 U.2))).op).hom)
  naturality {U V} i := by
    refine AddCommGrpCat.ext fun x => ?_
    exact nativePuncturedCoordinates_restrict_eq₂ ℓ b _ _ _ _ _ _ _ x

theorem nativeNearbyEvaluation_bijective (ℓ : ℤ) (b : Fin 5) (ε : ℝ) (hε : 0<ε ∧ ε<1/2)
    (h0 : _root_.Center.Native.cuspPoint ∈ nativeCuspOpen ε hε) :
    Function.Bijective ((nativeNearbyEvaluation ℓ b).app ⟨nativeCuspOpen ε hε, h0⟩) := by
  let ι : nativePuncturedDisc ℓ ε ⟶ nativeNearbyOpen (nativeCuspOpen ε hε) :=
    homOfLE (nativePuncturedDisc_le_nearbyOpen ℓ hε le_rfl)
  have : IsIso ι := ⟨⟨homOfLE (nativeNearbyOpen_le ℓ ε hε), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩⟩
  have hfun : ⇑((nativeNearbyEvaluation ℓ b).app ⟨nativeCuspOpen ε hε, h0⟩) =
      (nativePuncturedCoordinates ℓ b ε hε) ∘ ((nativeDirectImage ℓ b.1).obj.map ι.op) := by
    funext x
    exact nativePuncturedCoordinates_restrict_eq ℓ b _ _ _ _ _ _ x
  rw [hfun]
  exact (nativePuncturedCoordinates ℓ b ε hε).bijective.comp
    (ConcreteCategory.bijective_of_isIso ((nativeDirectImage ℓ b.1).obj.map ι.op))

def nativeNearbyCoordinates (ℓ : ℤ) (b : Fin 5) :
  (nearbySectionsStalk nativePuncturedBase (nativeDirectImage ℓ b.1) _root_.Center.Native.cuspPoint : AddCommGrpCat) ≃+
    _root_.Center.Native.CuspFibre.Invariants b :=
  AddEquiv.ofBijective
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap _ _ _ (nativeNearbyEvaluation ℓ b)).hom
    (TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_bijective_of_cofinal _ _ _
      (nativeNearbyEvaluation ℓ b) fun U h0 =>
        ⟨nativeCuspOpen (cuspRadius U h0) (cuspRadius_mem U h0), cuspRadius_le U h0, Or.inl rfl,
          nativeNearbyEvaluation_bijective ℓ b _ (cuspRadius_mem U h0) _⟩)

theorem nativeNearbyCoordinates_evaluation (ℓ : ℤ) (b : Fin 5) (ε r : ℝ)
  (hε : 0<ε ∧ ε<1/2) (hr : 0<r ∧ r<ε)
  (a : (nativeDirectImage ℓ b.1).obj.obj (Opposite.op (nativeCuspOpen ε hε ⊓ nativePuncturedBase))) :
  (nativeNearbyCoordinates ℓ b ((nativePuncturedSectionGerm ℓ b.1 ε hε).hom a)).1 =
    _root_.Geometry.Toric.A2.torusExteriorCoordinates b ((nativeNearbyFibreEvaluation ℓ r ⟨hr.1,lt_trans hr.2 hε.2⟩ b.1).hom
      ((TopCat.Presheaf.germ (nativeDirectImage ℓ b.1).obj (nativeCuspOpen ε hε ⊓ nativePuncturedBase)
        (nativeNearbyPoint r ⟨hr.1,lt_trans hr.2 hε.2⟩) (by
          rw [← discBase_real r ⟨hr.1, lt_trans hr.2 hε.2⟩]
          exact nativePuncturedDisc_le_inf ℓ ε hε
            ((cuspChart ℓ).base_mem_image ⟨(r:ℂ), (slitHalf_le (realPoint r ⟨hr.1, lt_trans hr.2 hε.2⟩).2)⟩
              (_root_.Geometry.Toric.A2.slitDisc_le ε (_root_.Geometry.Toric.A2.real_mem_slitDisc hr))))).hom a)) := by
  change ((TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap _ _ _ (nativeNearbyEvaluation ℓ b))
    (TopCat.Presheaf.germ ((nearbyExtension nativePuncturedBase).obj (nativeDirectImage ℓ b.1)).obj
      (nativeCuspOpen ε hε) _ _ ((nearbyExtensionObjIso nativePuncturedBase (nativeDirectImage ℓ b.1)
        (nativeCuspOpen ε hε)).inv a))).1 = _
  erw [TopCat.Presheaf.CompatibleNeighborhoodEvaluation.stalkMap_germ]
  rw [TopCat.Sheaf.OpenRestriction.nearbyExtensionObjIso_inv]
  have hc := nativePuncturedCoordinates_restrict_eq₂ ℓ b
    (W := nativeCuspOpen ε hε ⊓ nativePuncturedBase) (W' := nativeNearbyOpen (nativeCuspOpen ε hε))
    (eqToHom (TopologicalSpace.Opens.functor_map_eq_inf nativePuncturedBase (nativeCuspOpen ε hε)))
    (cuspRadius (nativeCuspOpen ε hε) (Or.inl rfl)) ε (cuspRadius_mem _ _) hε
    (homOfLE (nativePuncturedDisc_le_nearbyOpen ℓ (cuspRadius_mem _ _) (cuspRadius_le _ _)))
    (homOfLE (nativePuncturedDisc_le_inf ℓ ε hε)) a
  refine Eq.trans (congrArg Subtype.val hc) ?_
  rw [nativePuncturedCoordinates_evaluation ℓ b ε r hε hr, TopCat.Presheaf.germ_res_apply,
    nativeNearbyFibreEvaluation_germ]

end Center.Native.CuspFibre
