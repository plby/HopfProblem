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

/-! ### The unit at the cusp -/

/-- A depth below the bound of the Clemens retraction. -/
def clemensDepth : ℝ := _root_.Geometry.Toric.A2.clemensRetraction.bound / 2

theorem clemensDepth_mem : 0 < clemensDepth ∧ clemensDepth < 1/2 := by
  have h1 := _root_.Geometry.Toric.A2.clemensRetraction.bound_pos
  have h2 := _root_.Geometry.Toric.A2.clemensRetraction_small
  exact ⟨by unfold clemensDepth; linarith, by unfold clemensDepth; linarith⟩

theorem clemensDepth_le :
    0 < clemensDepth ∧ clemensDepth ≤ _root_.Geometry.Toric.A2.clemensRetraction.bound := by
  have h1 := _root_.Geometry.Toric.A2.clemensRetraction.bound_pos
  exact ⟨clemensDepth_mem.1, by unfold clemensDepth; linarith⟩

/-- A nearby radius inside the Clemens depth. -/
def clemensRadius : ℝ := clemensDepth / 2

theorem clemensRadius_mem : 0 < clemensRadius ∧ clemensRadius < clemensDepth := by
  have := clemensDepth_mem.1
  exact ⟨by unfold clemensRadius; linarith, by unfold clemensRadius; linarith⟩

/-- The model tube of depth `ε` is the native preimage of the cusp set of depth `ε`. -/
def modelTubeHomeo (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
    _root_.Geometry.Toric.A2.TubeAt ε ≃ₜ
      (Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen ε hε) :=
  (nativeCapEquiv.subtype fun p => by
    show ‖_root_.Geometry.Toric.A2.q p‖ < ε ↔ ‖ToricCap.capHeight (nativeCapEquiv p)‖ < ε
    rw [nativeCapEquiv_q]).trans (nativeTubeHomeo ℓ ε hε)

theorem modelTubeHomeo_val (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) (p : _root_.Geometry.Toric.A2.TubeAt ε) :
    (modelTubeHomeo ℓ ε hε p).1 = toricCuspCap.capInclusion ℓ (nativeCapEquiv p.1) :=
  rfl

instance nativeTube_metric (ℓ : ℤ) (ε : ℝ) (hε : 0<ε ∧ ε<1/2) :
    MetrizableSpace ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen ε hε)) :=
  (nativeTubeHomeo_local_topology ℓ ε hε).1

/-- The Clemens retraction of the native tube onto the central fibre. -/
def nativeClemensToW (ℓ : ℤ) :
    C((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen clemensDepth clemensDepth_mem),
      _root_.Center.Native.CuspFibre.W) :=
  (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W, _root_.Center.Native.CuspFibre.W)).comp
    ((_root_.Geometry.Toric.A2.clemensToW clemensDepth clemensDepth_le).comp
      ⟨(modelTubeHomeo ℓ _ clemensDepth_mem).symm, (modelTubeHomeo ℓ _ clemensDepth_mem).symm.continuous⟩)

/-- The germ at the cusp of the pullback of a class of the central fibre along the Clemens
retraction. -/
def cuspClassGerm (ℓ : ℤ) (n : ℕ) (α : _root_.Center.Native.CuspFibre.Cohomology n) :
    (TopCat.Presheaf.stalk (nativeDirectImage ℓ n).obj _root_.Center.Native.cuspPoint : AddCommGrpCat) :=
  _root_.Geometry.Toric.A2.cofinalSingularGerm (toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint
    (toricCuspCap.Resolution ℓ) n (nativeCuspOpen clemensDepth clemensDepth_mem) (Or.inl rfl)
    (nativeTubeHomeo_local_topology ℓ _ clemensDepth_mem).2
    (_root_.Geometry.Toric.A2.Hpull (nativeClemensToW ℓ) n α)

/-- The Clemens retraction restricted to the central fibre is the identity. -/
theorem nativeClemensToW_fibre (ℓ : ℤ) :
    (nativeClemensToW ℓ).comp ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ)
      _root_.Center.Native.cuspPoint)
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen clemensDepth clemensDepth_mem))
      (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (Or.inl rfl))).hom.comp
        (projectionFibreHomeo ℓ).toHomotopyEquiv.toFun) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun w => ?_
  have h1 : (modelTubeHomeo ℓ _ clemensDepth_mem).symm
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ) _root_.Center.Native.cuspPoint)
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen clemensDepth clemensDepth_mem))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (Or.inl rfl))).hom
          (projectionFibreHomeo ℓ w)) =
      _root_.Geometry.Toric.A2.fibreIntoTube clemensDepth clemensDepth_mem.1 (nativeFibreEquiv.symm w) := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    show toricCuspCap.capInclusion ℓ w.1 = toricCuspCap.capInclusion ℓ (nativeCapEquiv (nativeFibreEquiv.symm w).1)
    rw [← nativeFibreEquiv_val, Homeomorph.apply_symm_apply]
  have h2 := congrArg (fun g => g (nativeFibreEquiv.symm w))
    (_root_.Geometry.Toric.A2.clemensToW_comp_fibreIntoTube clemensDepth clemensDepth_le)
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply] at h2
  refine (congrArg (fun z => nativeFibreEquiv
    (_root_.Geometry.Toric.A2.clemensToW clemensDepth clemensDepth_le z)) h1).trans ?_
  show nativeFibreEquiv (_root_.Geometry.Toric.A2.clemensToW clemensDepth clemensDepth_le
    (_root_.Geometry.Toric.A2.fibreIntoTube clemensDepth clemensDepth_mem.1 (nativeFibreEquiv.symm w))) = w
  rw [h2, Homeomorph.apply_symm_apply]

/-- The stalk coordinates of the Clemens germ of a class are the class. -/
theorem nativeStalkEquivAll_cuspClassGerm (ℓ : ℤ) (n : ℕ) (α : _root_.Center.Native.CuspFibre.Cohomology n) :
    nativeStalkEquivAll ℓ n (cuspClassGerm ℓ n α) = α := by
  rw [nativeStalkEquivAll_evaluation]
  unfold nativeStalkEvaluation cuspClassGerm
  rw [CategoryTheory.comp_apply]
  erw [_root_.Geometry.Toric.A2.canonicalFibreEvaluation_singular_germ]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change _root_.Geometry.Toric.A2.Hpull _ n (_root_.Geometry.Toric.A2.Hpull _ n
    (_root_.Geometry.Toric.A2.Hpull (nativeClemensToW ℓ) n α)) = α
  rw [_root_.Geometry.Toric.A2.Hpull_comp_apply, _root_.Geometry.Toric.A2.Hpull_comp_apply]
  refine (congrArg (fun g => _root_.Geometry.Toric.A2.Hpull g n α) (nativeClemensToW_fibre ℓ)).trans ?_
  change (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback
    _root_.Geometry.Toric.A2.Zcoeff (ContinuousMap.id _)) n).hom α = α
  rw [AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
  rfl

theorem clemensRadius_spec :
    0 < clemensRadius ∧ clemensRadius < clemensDepth ∧
      clemensDepth ≤ _root_.Geometry.Toric.A2.clemensRetraction.bound :=
  ⟨clemensRadius_mem.1, clemensRadius_mem.2, clemensDepth_le.2⟩

theorem clemensRadius_one : 0 < clemensRadius ∧ clemensRadius < clemensDepth ∧ clemensDepth ≤ 1 :=
  ⟨clemensRadius_mem.1, clemensRadius_mem.2, by linarith [clemensDepth_mem.2]⟩

theorem nativeNearbyPoint_mem_clemens :
    nativeNearbyPoint clemensRadius ⟨clemensRadius_mem.1, lt_trans clemensRadius_mem.2 clemensDepth_mem.2⟩ ∈
      nativeCuspOpen clemensDepth clemensDepth_mem := by
  have hn : ‖(clemensRadius : ℂ)‖ = clemensRadius := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos clemensRadius_mem.1]
  rw [← discBase_real]
  refine discBase_mem_nativeCuspSet ⟨?_, ?_⟩ (by rw [hn]; exact clemensRadius_mem.2)
  · show ‖(clemensRadius : ℂ)‖ < 1/2
    rw [hn]
    exact lt_trans clemensRadius_mem.2 clemensDepth_mem.2
  · show (clemensRadius : ℂ) ≠ 0
    exact_mod_cast clemensRadius_mem.1.ne'

/-- On the nearby fibre the Clemens retraction is the model specialization. -/
theorem nativeClemensToW_nearby (ℓ : ℤ) :
    (nativeClemensToW ℓ).comp ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ)
      (nativeNearbyPoint clemensRadius ⟨clemensRadius_mem.1, lt_trans clemensRadius_mem.2 clemensDepth_mem.2⟩))
      ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen clemensDepth clemensDepth_mem))
      (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ nativeNearbyPoint_mem_clemens)).hom.comp
        (nativeNearbyFibreHomeo ℓ clemensRadius
          ⟨clemensRadius_mem.1, lt_trans clemensRadius_mem.2 clemensDepth_mem.2⟩).toHomotopyEquiv.toFun) =
      (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W, _root_.Center.Native.CuspFibre.W)).comp
        ((_root_.Geometry.Toric.A2.clemensToW clemensDepth clemensDepth_le).comp
          (_root_.Geometry.Toric.A2.markingInto clemensDepth clemensRadius clemensRadius_one)) := by
  refine ContinuousMap.ext fun x => ?_
  have h1 : (modelTubeHomeo ℓ _ clemensDepth_mem).symm
      ((induced (fibreInclusion (toricCuspCap.projectionHom ℓ)
        (nativeNearbyPoint clemensRadius ⟨clemensRadius_mem.1, lt_trans clemensRadius_mem.2 clemensDepth_mem.2⟩))
        ((Opens.map (toricCuspCap.projectionHom ℓ)).obj (nativeCuspOpen clemensDepth clemensDepth_mem))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ nativeNearbyPoint_mem_clemens)).hom
          (nativeNearbyFibreHomeo ℓ clemensRadius
            ⟨clemensRadius_mem.1, lt_trans clemensRadius_mem.2 clemensDepth_mem.2⟩ x)) =
      _root_.Geometry.Toric.A2.markingInto clemensDepth clemensRadius clemensRadius_one x := by
    rw [Homeomorph.symm_apply_eq]
    refine Subtype.ext ?_
    exact nativeNearbyFibreHomeo_model ℓ clemensRadius _ x
  exact congrArg (fun z => nativeFibreEquiv
    (_root_.Geometry.Toric.A2.clemensToW clemensDepth clemensDepth_le z)) h1

/-- The nearby coordinates of the unit of the Clemens germ of a class are the coordinates of its
pullback along the collapse. -/
theorem nativeNearbyCoordinates_unit_cuspClassGerm (ℓ : ℤ) (b : Fin 5)
    (α : _root_.Center.Native.CuspFibre.Cohomology b.1) :
    (nativeNearbyCoordinates ℓ b ((nearbyStalkUnit nativePuncturedBase (nativeDirectImage ℓ b.1)
      _root_.Center.Native.cuspPoint).hom (cuspClassGerm ℓ b.1 α))).1 =
      _root_.Geometry.Toric.A2.torusExteriorCoordinates b
        (_root_.Geometry.Toric.A2.Hpull nativeCollapse b.1 α) := by
  set V := nativeCuspOpen clemensDepth clemensDepth_mem
  set s := _root_.Geometry.Toric.A2.singularSection (toricCuspCap.projectionHom ℓ)
    (toricCuspCap.Resolution ℓ) b.1 V (nativeTubeHomeo_local_topology ℓ _ clemensDepth_mem).2
    (_root_.Geometry.Toric.A2.Hpull (nativeClemensToW ℓ) b.1 α)
  have hg : cuspClassGerm ℓ b.1 α = (nativeDirectImage ℓ b.1).presheaf.germ V _ (Or.inl rfl) s :=
    (_root_.Geometry.Toric.A2.germ_singularSection _ _ _ _ _ _ _ _).symm
  have hu : (nearbyStalkUnit nativePuncturedBase (nativeDirectImage ℓ b.1)
      _root_.Center.Native.cuspPoint).hom ((nativeDirectImage ℓ b.1).presheaf.germ V _ (Or.inl rfl) s) =
      (nativePuncturedSectionGerm ℓ b.1 clemensDepth clemensDepth_mem).hom
        ((nativeDirectImage ℓ b.1).obj.map (homOfLE inf_le_left).op s) := by
    have h := ConcreteCategory.congr_hom (germ_nearbyStalkUnit nativePuncturedBase
      (nativeDirectImage ℓ b.1) _root_.Center.Native.cuspPoint V (Or.inl rfl)) s
    simp only [ConcreteCategory.comp_apply] at h
    refine Eq.trans h ?_
    unfold nativePuncturedSectionGerm
    rw [ConcreteCategory.comp_apply]
    congr 1
    have h3 := nearbyExtensionObjIso_hom_nearbyRestrictionUnit_app nativePuncturedBase
      (nativeDirectImage ℓ b.1) V s
    exact (Iso.hom_inv_id_apply _ _).symm.trans (congrArg _ h3)
  rw [hg, hu, nativeNearbyCoordinates_evaluation ℓ b clemensDepth clemensRadius clemensDepth_mem
    clemensRadius_mem]
  congr 1
  rw [TopCat.Presheaf.germ_res_apply]
  unfold nativeNearbyFibreEvaluation
  rw [CategoryTheory.comp_apply]
  erw [_root_.Geometry.Toric.A2.canonicalFibreEvaluation_singularSection]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change _root_.Geometry.Toric.A2.Hpull _ b.1 (_root_.Geometry.Toric.A2.Hpull _ b.1
    (_root_.Geometry.Toric.A2.Hpull (nativeClemensToW ℓ) b.1 α)) = _
  rw [_root_.Geometry.Toric.A2.Hpull_comp_apply, _root_.Geometry.Toric.A2.Hpull_comp_apply]
  refine (congrArg (fun g => _root_.Geometry.Toric.A2.Hpull g b.1 α) (nativeClemensToW_nearby ℓ)).trans ?_
  rw [← _root_.Geometry.Toric.A2.Hpull_comp_apply, ← _root_.Geometry.Toric.A2.Hpull_comp_apply]
  have hsp := congrArg (fun G => G (_root_.Geometry.Toric.A2.Hpull
      (nativeFibreEquiv : C(_root_.Geometry.Toric.A2.W, _root_.Center.Native.CuspFibre.W)) b.1 α))
    (_root_.Geometry.Toric.A2.specialization_eq_collapse clemensDepth clemensRadius clemensRadius_spec b.1)
  simp only [AddMonoidHom.comp_apply] at hsp
  refine hsp.trans ?_
  exact _root_.Geometry.Toric.A2.Hpull_comp_apply _ _ _ _

theorem nativeNearbyUnit_eq_specialization (ℓ : ℤ) (b : Fin 5)
  (a : (TopCat.Presheaf.stalk (nativeDirectImage ℓ b.1).obj _root_.Center.Native.cuspPoint : AddCommGrpCat)) :
  nativeNearbyCoordinates ℓ b
    ((nearbyStalkUnit nativePuncturedBase (nativeDirectImage ℓ b.1) _root_.Center.Native.cuspPoint).hom a) =
  nativeSpecialization b (nativeStalkEquivAll ℓ b.1 a) := by
  have ha : cuspClassGerm ℓ b.1 (nativeStalkEquivAll ℓ b.1 a) = a :=
    (nativeStalkEquivAll ℓ b.1).injective (nativeStalkEquivAll_cuspClassGerm ℓ b.1 _)
  generalize nativeStalkEquivAll ℓ b.1 a = α at ha
  subst ha
  refine Subtype.ext ?_
  rw [nativeNearbyCoordinates_unit_cuspClassGerm, nativeSpecialization_pullback]

/-- The complement of the punctured base is the cusp point. -/
theorem nativePuncturedBase_compl :
    ((nativePuncturedBase : Opens _root_.Center.Native.CompactBaseCat) : Set _)ᶜ =
      {_root_.Center.Native.cuspPoint} := by
  ext x
  simp [nativePuncturedBase]

/-- The unit is an isomorphism on the stalk at the cusp. -/
theorem nativeNearbyStalkUnit_isIso (ℓ : ℤ) (b : Fin 5) :
    IsIso (nearbyStalkUnit nativePuncturedBase (nativeDirectImage ℓ b.1) _root_.Center.Native.cuspPoint) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑(ConcreteCategory.hom (nearbyStalkUnit nativePuncturedBase (nativeDirectImage ℓ b.1)
      _root_.Center.Native.cuspPoint)) =
      (nativeNearbyCoordinates ℓ b).symm ∘ (nativeSpecialization b) ∘ (nativeStalkEquivAll ℓ b.1) := by
    funext a
    apply (nativeNearbyCoordinates ℓ b).injective
    rw [Function.comp_apply, Function.comp_apply, AddEquiv.apply_symm_apply]
    exact nativeNearbyUnit_eq_specialization ℓ b a
  rw [h]
  exact (nativeNearbyCoordinates ℓ b).symm.bijective.comp
    ((nativeSpecialization b).bijective.comp (nativeStalkEquivAll ℓ b.1).bijective)

def nativeNearbyUnitIso (ℓ : ℤ) (b : Fin 5) :
  nativeDirectImage ℓ b.1 ≅ (nearbyExtension nativePuncturedBase).obj (nativeDirectImage ℓ b.1) :=
  _root_.Geometry.Toric.A2.nearbyRestrictionIsoOfSingletonComplement nativePuncturedBase
    _root_.Center.Native.cuspPoint nativePuncturedBase_compl (nativeDirectImage ℓ b.1)
    (nativeNearbyStalkUnit_isIso ℓ b)

theorem nativeNearbyUnitIso_hom (ℓ : ℤ) (b : Fin 5) :
  (nativeNearbyUnitIso ℓ b).hom = (nearbyRestrictionUnit nativePuncturedBase).app (nativeDirectImage ℓ b.1) :=
  _root_.Geometry.Toric.A2.nearbyRestrictionIsoOfSingletonComplement_hom _ _ _ _ _

end Center.Native.CuspFibre
