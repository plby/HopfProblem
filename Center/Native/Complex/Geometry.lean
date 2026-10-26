/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.FibreQuotient
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Center.Native.Complex.GraphAlgebra

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace Center.Native.Complex
open ComplexGeometry

/-- The integral lattice in the native real vector space. -/
def nativeFullLattice : Submodule ℤ (Center.Native.E 4) :=
  Submodule.span ℤ (Set.range (Center.Native.realVec : (Fin 4 → ℤ) → Center.Native.E 4))

theorem nativeFullLattice_mem (x : Center.Native.E 4) : x ∈ nativeFullLattice ↔
    ∃ v : Fin 4 → ℤ, Center.Native.realVec v = x := by
  constructor
  · intro hx
    refine Submodule.span_induction (fun y hy => hy) ⟨0,by ext; simp [realVec]⟩ ?_ ?_ hx
    · rintro y z _ _ ⟨v,rfl⟩ ⟨w,rfl⟩
      exact ⟨v+w,realVec_add v w⟩
    · rintro n y _ ⟨v,rfl⟩
      refine ⟨n • v,?_⟩
      ext i
      simp [realVec]
  · rintro ⟨v,rfl⟩
    exact Submodule.subset_span ⟨v,rfl⟩

/-- The integral lattice is the integral span of the coordinate basis. -/
theorem nativeFullLattice_basis : nativeFullLattice =
    Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4))) := by
  ext x
  rw [nativeFullLattice_mem,(Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ x]
  simp only [Pi.basisFun_repr,LinearEquiv.refl_apply]
  constructor
  · rintro ⟨v,rfl⟩ i
    exact ⟨v i,rfl⟩
  · intro h
    choose v hv using h
    exact ⟨v,funext hv⟩

/-- The native lattice is discrete. -/
instance nativeFullLattice_discrete : DiscreteTopology nativeFullLattice := by
  rw [nativeFullLattice_basis]
  infer_instance

/-- The native lattice spans the real vector space. -/
instance nativeFullLattice_full : IsZLattice ℝ nativeFullLattice := by
  constructor
  rw [nativeFullLattice_basis]
  exact ZSpan.span_top (Pi.basisFun ℝ (Fin 4))

/-- The base group element of a native affine deck transformation. -/
def nativeDeckBase (g : Center.Native.paperData.DeckGroup) : Center.Native.Γ :=
  (Center.Native.paperData.deckGroup_le_affineLift g.property).choose

/-- The translation part of a native affine deck transformation. -/
def nativeDeckShift (g : Center.Native.paperData.DeckGroup) : Center.Native.E 4 :=
  (Center.Native.paperData.deckGroup_le_affineLift g.property).choose_spec.choose

theorem nativeDeck_isAffineLift (g : Center.Native.paperData.DeckGroup) :
    Center.Native.paperData.IsAffineLift g.val (nativeDeckBase g) (nativeDeckShift g) :=
  (Center.Native.paperData.deckGroup_le_affineLift g.property).choose_spec.choose_spec

/-- The native deck projection to the base group. -/
def nativeDeckProjection : Center.Native.paperData.DeckGroup →* Center.Native.Γ where
  toFun := nativeDeckBase
  map_one' := Center.Native.paperData.base_eq_of_isAffineLift Center.Native.baseAction_injective
    (nativeDeck_isAffineLift 1) Center.Native.paperData.isAffineLift_one
  map_mul' g h := Center.Native.paperData.base_eq_of_isAffineLift Center.Native.baseAction_injective
    (nativeDeck_isAffineLift (g*h)) (Center.Native.paperData.isAffineLift_mul
      (nativeDeck_isAffineLift g) (nativeDeck_isAffineLift h))

/-- The deck group acts on the upper half-plane through its base projection. -/
instance nativeDeckBaseAction : MulAction Center.Native.paperData.DeckGroup UpperHalfPlane :=
  MulAction.compHom UpperHalfPlane nativeDeckProjection

/-- The linear monodromy equivalence of a base group element. -/
def nativeLinearEquiv (g : Center.Native.Γ) : Center.Native.E 4 ≃L[ℝ] Center.Native.E 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.mulVecLin (Center.Native.paperData.linRepReal g)
      invFun := (Center.Native.paperData.linRepReal g⁻¹).mulVec
      left_inv := fun x => by
        change (Center.Native.paperData.linRepReal g⁻¹).mulVec
          ((Center.Native.paperData.linRepReal g).mulVec x) = x
        simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
          Center.Native.paperData.linRepReal_inv_mul,Matrix.one_mulVec]
      right_inv := fun x => by
        change (Center.Native.paperData.linRepReal g).mulVec
          ((Center.Native.paperData.linRepReal g⁻¹).mulVec x) = x
        simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,
          Center.Native.paperData.linRepReal_mul_inv,Matrix.one_mulVec] }

/-- The linear monodromy equivalence acts by the real monodromy matrix. -/
theorem nativeLinearEquiv_apply (g : Center.Native.Γ) (x : Center.Native.E 4) :
    nativeLinearEquiv g x = (Center.Native.paperData.linRepReal g).mulVec x := rfl

/-- The native deck action written as a constant affine action. -/
def nativeDeckAffine : ConstantAffineAction baseAtlas (Center.Native.E 4) Center.Native.paperData.DeckGroup where
  linear :=
    { toFun := fun g => nativeLinearEquiv (nativeDeckProjection g)
      map_one' := by
        apply ContinuousLinearEquiv.ext
        funext x
        change (Center.Native.paperData.linRepReal (nativeDeckProjection 1)).mulVec x = x
        rw [map_one,Center.Native.paperData.linRepReal_one,Matrix.one_mulVec]
      map_mul' := by
        intro g h
        apply ContinuousLinearEquiv.ext
        funext x
        change (Center.Native.paperData.linRepReal (nativeDeckProjection (g*h))).mulVec x =
          (Center.Native.paperData.linRepReal (nativeDeckProjection g)).mulVec
            ((Center.Native.paperData.linRepReal (nativeDeckProjection h)).mulVec x)
        rw [map_mul,Center.Native.paperData.linRepReal_mul,Matrix.mulVec_mulVec] }
  shift := nativeDeckShift
  shift_mul := by
    intro g h
    have hs := congrArg Prod.snd ((nativeDeck_isAffineLift (g*h)).1 (UpperHalfPlane.I,0))
    have he : (g*h).val (UpperHalfPlane.I,0) = g.val (h.val (UpperHalfPlane.I,0)) := rfl
    rw [he,(nativeDeck_isAffineLift h).1,(nativeDeck_isAffineLift g).1] at hs
    change nativeDeckShift (g*h) =
      (Center.Native.paperData.linRepReal (nativeDeckBase g)).mulVec (nativeDeckShift h) + nativeDeckShift g
    simpa only [Matrix.mulVec_zero,zero_add] using hs.symm
  base_holomorphic := by
    intro g
    obtain ⟨m,hm⟩ := Center.Native.exists_sl_baseAction (nativeDeckProjection g)
    change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 (fun z => nativeDeckProjection g • z)
    have he : (fun z : UpperHalfPlane => nativeDeckProjection g • z) =
        fun z : UpperHalfPlane => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z := by
      funext z
      rw [Center.Native.Γ_smul_def,hm,Center.Native.slToHomeo_apply]
      rfl
    rw [he]
    exact UpperHalfPlane.contMDiff_smul (by simp)

theorem nativeDeckAffine_coordinates (g : Center.Native.paperData.DeckGroup) (z : UpperHalfPlane)
    (x : Center.Native.E 4) :
    g.val (z,x) = (nativeDeckProjection g • z,nativeDeckAffine.linear g x+nativeDeckAffine.shift g) ∧
    (nativeDeckAffine.linear g).toContinuousLinearMap = monodromy (nativeDeckProjection g) := by
  refine ⟨(nativeDeck_isAffineLift g).1 (z,x),ContinuousLinearMap.ext fun y => ?_⟩
  rw [monodromy_apply]
  exact nativeLinearEquiv_apply (nativeDeckProjection g) y


/-- An affine description determines the deck projection. -/
theorem nativeDeckProjection_of_affine (g : Center.Native.paperData.DeckGroup)
    (b : Center.Native.Γ) (c : Center.Native.E 4)
    (h : Center.Native.paperData.IsAffineLift g.val b c) : nativeDeckProjection g = b :=
  Center.Native.paperData.base_eq_of_isAffineLift Center.Native.baseAction_injective (nativeDeck_isAffineLift g) h

/-- The deck projection is onto the base group. -/
theorem nativeDeckProjection_surjective : Function.Surjective nativeDeckProjection := by
  let d₁ : Center.Native.paperData.DeckGroup := ⟨Center.Native.paperData.liftHomeo₁,Center.Native.paperData.liftHomeo₁_mem⟩
  let d₂ : Center.Native.paperData.DeckGroup := ⟨Center.Native.paperData.liftHomeo₂,Center.Native.paperData.liftHomeo₂_mem⟩
  have h₁ : nativeDeckProjection d₁ = Center.Native.a₁ :=
    nativeDeckProjection_of_affine d₁ _ _ Center.Native.paperData.liftHomeo₁_isAffineLift
  have h₂ : nativeDeckProjection d₂ = Center.Native.a₂ :=
    nativeDeckProjection_of_affine d₂ _ _ Center.Native.paperData.liftHomeo₂_isAffineLift
  intro b
  induction b using Monoid.Coprod.induction_on with
  | inl m =>
    rw [Center.Native.Multiplicative.zmod_eq_pow m,map_pow]
    exact ⟨d₁ ^ m.toAdd.val,by rw [map_pow,h₁]; rfl⟩
  | inr m =>
    rw [Center.Native.Multiplicative.zmod_eq_pow m,map_pow]
    exact ⟨d₂ ^ m.toAdd.val,by rw [map_pow,h₂]; rfl⟩
  | mul b c hb hc =>
    obtain ⟨g,rfl⟩ := hb
    obtain ⟨h,rfl⟩ := hc
    exact ⟨g*h,map_mul nativeDeckProjection g h⟩

theorem nativeDeck_exact_kernel :
    Function.Surjective nativeDeckProjection ∧
    ∀ g : Center.Native.paperData.DeckGroup, nativeDeckProjection g = 1 ↔
      ∃ v : Fin 4 → ℤ, g.val = Center.Native.translationHomeo v := by
  refine ⟨nativeDeckProjection_surjective,?_⟩
  intro g
  constructor
  · intro hg
    have ha := nativeDeck_isAffineLift g
    change Center.Native.paperData.IsAffineLift g.val (nativeDeckProjection g) (nativeDeckShift g) at ha
    rw [hg] at ha
    obtain ⟨v,hv⟩ := Center.Native.paperData.exists_int_of_isAffineLift ha Center.Native.paperData.isAffineLift_one
    have hv' : nativeDeckShift g = Center.Native.realVec v := by
      funext i
      have hi := congrFun hv i
      simpa only [Pi.add_apply,Pi.zero_apply,zero_add,Center.Native.realVec] using hi
    refine ⟨v,Center.Native.paperData.eq_of_isAffineLift ha ?_⟩
    rw [hv']
    exact Center.Native.paperData.translationHomeo_isAffineLift v
  · rintro ⟨v,hv⟩
    apply nativeDeckProjection_of_affine g 1 (Center.Native.realVec v)
    rw [hv]
    exact Center.Native.paperData.translationHomeo_isAffineLift v

/-- A lattice vector acts as its translation on the total space. -/
def nativeLatticeTranslation (v : nativeFullLattice) : Center.Native.paperData.DeckGroup :=
  ⟨Center.Native.translationHomeo ((nativeFullLattice_mem v.val).mp v.property).choose,
    Center.Native.paperData.translationHomeo_mem _⟩

theorem nativeLatticeTranslation_apply (v : nativeFullLattice) (p : UpperHalfPlane × Center.Native.E 4) :
    (nativeLatticeTranslation v).val p = (p.1,p.2+v.val) := by
  rw [nativeLatticeTranslation,Center.Native.translationHomeo_apply,
    ((nativeFullLattice_mem v.val).mp v.property).choose_spec]

/-- The additive lattice embeds into the multiplicative deck group by translations. -/
def nativeTranslations : Multiplicative nativeFullLattice →* Center.Native.paperData.DeckGroup where
  toFun v := nativeLatticeTranslation v.toAdd
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro p
    rw [nativeLatticeTranslation_apply]
    exact Prod.ext rfl (add_zero _)
  map_mul' v w := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro p
    change (nativeLatticeTranslation _).val p = (nativeLatticeTranslation _).val ((nativeLatticeTranslation _).val p)
    simp only [nativeLatticeTranslation_apply]
    apply Prod.ext
    · rfl
    change p.2 + (v.toAdd.val+w.toAdd.val) = (p.2+w.toAdd.val)+v.toAdd.val
    abel

theorem nativeTranslations_injective : Function.Injective nativeTranslations := by
  intro v w h
  change v.toAdd = w.toAdd
  apply Subtype.ext
  have he := congrArg (fun g : Center.Native.paperData.DeckGroup => (g.val (UpperHalfPlane.I,0)).2) h
  change ((nativeLatticeTranslation v.toAdd).val _).2 = ((nativeLatticeTranslation w.toAdd).val _).2 at he
  simpa only [nativeLatticeTranslation_apply,zero_add] using he

theorem nativeTranslations_projection (v : nativeFullLattice) :
    nativeDeckProjection (nativeTranslations (Multiplicative.ofAdd v)) = 1 :=
  (nativeDeck_exact_kernel.2 _).mpr ⟨((nativeFullLattice_mem v.val).mp v.property).choose,rfl⟩

theorem nativeTranslations_kernel : nativeDeckProjection.ker = nativeTranslations.range := by
  ext g
  constructor
  · intro hg
    obtain ⟨v,hv⟩ := (nativeDeck_exact_kernel.2 g).mp hg
    let w : nativeFullLattice := ⟨Center.Native.realVec v,(nativeFullLattice_mem _).mpr ⟨v,rfl⟩⟩
    refine ⟨Multiplicative.ofAdd w,?_⟩
    apply Subtype.ext
    apply Homeomorph.ext
    intro p
    change (nativeLatticeTranslation w).val p = g.val p
    rw [nativeLatticeTranslation_apply,hv,Center.Native.translationHomeo_apply]
  · rintro ⟨v,rfl⟩
    exact nativeTranslations_projection v.toAdd

/-- The exact extension of the base group by its integral translation lattice. -/
def nativeExactExtension : ExactLatticeExtension (G := Center.Native.Γ) nativeDeckAffine nativeFullLattice where
  project := nativeDeckProjection
  surjective := nativeDeckProjection_surjective
  translations := nativeTranslations
  injective := nativeTranslations_injective
  kernel := nativeTranslations_kernel
  base _ _ := rfl
  base_kernel := by
    intro g
    rw [← nativeTranslations_kernel,MonoidHom.mem_ker]
    constructor
    · intro h
      apply Center.Native.baseAction_injective
      apply Homeomorph.ext
      intro z
      exact h z
    · intro h z
      change nativeDeckProjection g • z = z
      rw [h,one_smul]
  translation_linear := by
    intro v
    apply ContinuousLinearEquiv.ext
    funext x
    change (Center.Native.paperData.linRepReal (nativeDeckProjection (nativeTranslations (Multiplicative.ofAdd v)))).mulVec x = x
    rw [nativeTranslations_projection,Center.Native.paperData.linRepReal_one,Matrix.one_mulVec]
  translation_shift := by
    intro v
    have he := (nativeDeckAffine_coordinates (nativeTranslations (Multiplicative.ofAdd v)) UpperHalfPlane.I 0).1
    have he' := congrArg Prod.snd he
    change ((nativeLatticeTranslation v).val _).2 = _ at he'
    simpa only [nativeLatticeTranslation_apply,zero_add,map_zero] using he'.symm

theorem nativeExactExtension_project : nativeExactExtension.project = nativeDeckProjection := rfl


/-- The affine formula gives the original native action on the total space. -/
theorem nativeDeckAffine_action : nativeDeckAffine.action =
    (inferInstance : MulAction Center.Native.paperData.DeckGroup (UpperHalfPlane × Center.Native.E 4)) := by
  apply MulAction.ext
  funext g p
  exact (nativeDeckAffine_coordinates g p.1 p.2).1.symm

theorem nativeDeck_free_proper :
    letI := nativeDeckAffine.action
    IsCancelSMul Center.Native.paperData.DeckGroup (UpperHalfPlane × Center.Native.E 4) ∧
    ProperlyDiscontinuousSMul Center.Native.paperData.DeckGroup (UpperHalfPlane × Center.Native.E 4) := by
  have he := congrArg (fun A : MulAction Center.Native.paperData.DeckGroup
    (UpperHalfPlane × Center.Native.E 4) => A.toSMul) nativeDeckAffine_action
  change @IsCancelSMul _ _ nativeDeckAffine.action.toSMul ∧
    @ProperlyDiscontinuousSMul _ _ _ nativeDeckAffine.action.toSMul
  rw [he]
  have H := Center.Native.paperData.openCenterHypotheses_of_baseDiscreteness Center.Native.baseDiscreteness
  exact ⟨H.isCancelSMul,H.properlyDiscontinuous⟩

/-- The two native orbit relations agree on the covering space. -/
theorem nativeDeck_orbitRel (p q : UpperHalfPlane × Center.Native.E 4) :
    (letI := nativeDeckAffine.action; MulAction.orbitRel Center.Native.paperData.DeckGroup _ p q) ↔
      MulAction.orbitRel Center.Native.paperData.DeckGroup _ p q := by
  constructor <;> rintro ⟨g,hg⟩ <;> refine ⟨g,?_⟩
  · exact (nativeDeckAffine_coordinates g q.1 q.2).1.trans hg
  · exact (nativeDeckAffine_coordinates g q.1 q.2).1.symm.trans hg

/-- The quotient of the native affine formulas is the native open center. -/
def nativeAffineQuotientHomeomorph : ConstantAffineQuotient nativeDeckAffine ≃ₜ Center.Native.OpenCenter where
  toFun := Quotient.map' id (fun {p q} h => (nativeDeck_orbitRel p q).mp h)
  invFun := Quotient.map' id (fun {p q} h => (nativeDeck_orbitRel p q).mpr h)
  left_inv q := Quotient.inductionOn q (fun _ => rfl)
  right_inv q := Quotient.inductionOn q (fun _ => rfl)
  continuous_toFun := continuous_id.quotient_map' _
  continuous_invFun := continuous_id.quotient_map' _

theorem nativeAffineQuotientHomeomorph_mk (p : UpperHalfPlane × Center.Native.E 4) :
    nativeAffineQuotientHomeomorph (constantAffineMk nativeDeckAffine p) = Center.Native.openCenterMk p := rfl

/-- The first finite vertex of the native reflection triangle. -/
def nativeFirstPoint : UpperHalfPlane := ⟨Real.sqrt 3*(1+Real.sqrt 2)*Complex.I,by
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  positivity⟩

/-- The second finite vertex of the native reflection triangle. -/
def nativeSecondPoint : UpperHalfPlane := ⟨Complex.I,by simp⟩

theorem native_geometric_inputs : FaithfulSMul Center.Native.Γ UpperHalfPlane ∧
    ProperlyDiscontinuousSMul Center.Native.Γ UpperHalfPlane ∧
    (∀ z : UpperHalfPlane, ∃ g : Center.Native.Γ, g • z ∈ Center.Native.closedTile) ∧
    (∀ R : ℝ, 1/2 ≤ R → Center.Native.HoroballPreciselyInvariant R) := by
  refine ⟨?_,inferInstance,Center.Native.exists_baseAction_mem_closedTile,fun R hR => Center.Native.horoballPreciselyInvariant hR⟩
  constructor
  intro g h he
  apply Center.Native.baseAction_injective
  exact Homeomorph.ext he


/-- The positive half of the interior of the native fundamental quadrilateral. -/
def nativeTriangleChamber : TopologicalSpace.Opens UpperHalfPlane :=
  ⟨Center.Native.pingRegion ∩ {z | 0 < (z : ℂ).re},
    Center.Native.isOpen_pingRegion.inter (isOpen_lt continuous_const UpperHalfPlane.continuous_re)⟩

/-- Points off the imaginary axis are dense in the upper half-plane. -/
theorem native_re_ne_zero_dense : Dense {z : UpperHalfPlane | (z : ℂ).re ≠ 0} :=
  (dense_compl_singleton (0 : ℝ)).preimage UpperHalfPlane.isOpenMap_re

theorem nativeTriangleChamber_nonempty : (nativeTriangleChamber : Set UpperHalfPlane).Nonempty := by
  obtain ⟨z,hz,hn⟩ := native_re_ne_zero_dense.inter_open_nonempty _
    Center.Native.isOpen_pingRegion ⟨Center.Native.twoI,Center.Native.twoI_mem_pingRegion⟩
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · refine ⟨Center.Native.reflect z,(Center.Native.reflect_mem_pingRegion_iff z).mpr hz,?_⟩
    change 0 < ((Center.Native.reflect z : UpperHalfPlane) : ℂ).re
    rw [Center.Native.re_reflect]
    exact neg_pos.mpr hneg
  · exact ⟨z,hz,hpos⟩

/-- The closure of the positive triangle is the closed half-quadrilateral. -/
theorem nativeTriangleChamber_closure : closure (nativeTriangleChamber : Set UpperHalfPlane) = Center.Native.halfTile := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro z hz
      exact ⟨Center.Native.pingRegion_subset_closedTile hz.1,hz.2.le⟩
    · exact Center.Native.isClosed_closedTile.inter (isClosed_le continuous_const UpperHalfPlane.continuous_re)
  · intro z hz
    rw [mem_closure_iff_nhds]
    intro U hU
    by_cases hre : (z : ℂ).re = 0
    · have hS : Center.Native.reflect z = z := (Center.Native.reflect_eq_self_iff z).mpr hre
      have hSU : Center.Native.reflect ⁻¹' U ∈ 𝓝 z := by
        exact (Center.Native.continuous_reflect.continuousAt (x := z)).preimage_mem_nhds (hS.symm ▸ hU)
      obtain ⟨V,hVU,hVo,hzV⟩ := mem_nhds_iff.mp (inter_mem hU hSU)
      have hzC := Center.Native.closedTile_subset_closure_pingRegion hz.1
      obtain ⟨w,hwV,hwP⟩ := (mem_closure_iff_nhds.mp hzC) V (hVo.mem_nhds hzV)
      obtain ⟨y,hy,hyne⟩ := native_re_ne_zero_dense.inter_open_nonempty _
        (hVo.inter Center.Native.isOpen_pingRegion) ⟨w,hwV,hwP⟩
      rcases lt_or_gt_of_ne hyne with hn | hp
      · exact ⟨Center.Native.reflect y,(hVU hy.1).2,
          (Center.Native.reflect_mem_pingRegion_iff y).mpr hy.2,by change 0 < ((Center.Native.reflect y : UpperHalfPlane) : ℂ).re; rw [Center.Native.re_reflect]; exact neg_pos.mpr hn⟩
      · exact ⟨y,(hVU hy.1).1,hy.2,hp⟩
    · have hpos : 0 < (z : ℂ).re := lt_of_le_of_ne hz.2 (Ne.symm hre)
      have hP : {w : UpperHalfPlane | 0 < (w : ℂ).re} ∈ 𝓝 z :=
        (isOpen_lt continuous_const UpperHalfPlane.continuous_re).mem_nhds hpos
      obtain ⟨w,hw,hwP⟩ := (mem_closure_iff_nhds.mp
        (Center.Native.closedTile_subset_closure_pingRegion hz.1)) _ (inter_mem hU hP)
      exact ⟨w,hw.1,hwP,hw.2⟩

/-- The frontier consists of points of the half-quadrilateral outside the open triangle. -/
theorem nativeTriangleChamber_frontier : frontier (nativeTriangleChamber : Set UpperHalfPlane) =
    Center.Native.halfTile \ (nativeTriangleChamber : Set UpperHalfPlane) := by
  rw [frontier, nativeTriangleChamber.isOpen.interior_eq,nativeTriangleChamber_closure]

/-- Reflecting the positive triangle covers the closed fundamental quadrilateral. -/
theorem nativeTriangleChamber_cover (z : UpperHalfPlane) :
    ∃ g : Center.Native.Γ, g • z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane) ∨
      Center.Native.reflect (g • z) ∈ closure (nativeTriangleChamber : Set UpperHalfPlane) := by
  obtain ⟨g,hg⟩ := Center.Native.exists_baseAction_mem_closedTile z
  refine ⟨g,?_⟩
  rw [nativeTriangleChamber_closure]
  rcases le_or_gt 0 ((g • z : UpperHalfPlane) : ℂ).re with h | h
  · exact Or.inl ⟨hg,h⟩
  · exact Or.inr ⟨(Center.Native.reflect_mem_closedTile_iff _).mpr hg,by rw [Center.Native.re_reflect]; linarith⟩

/-- Two points of the same closed native triangle in one orbit coincide. -/
theorem nativeTriangleChamber_same (z w : UpperHalfPlane)
    (hz : z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane))
    (hw : w ∈ closure (nativeTriangleChamber : Set UpperHalfPlane))
    (he : triangleOrbit Center.Native.Γ z = triangleOrbit Center.Native.Γ w) : z = w := by
  rw [nativeTriangleChamber_closure] at hz hw
  obtain ⟨g,hg⟩ := Quotient.exact he
  rcases Center.Native.smul_eq_reflect_of_mem_closedTile hw.1 (hg.symm ▸ hz.1) with h1 | hS
  · simpa only [h1,one_smul] using hg.symm
  · have heS : z = Center.Native.reflect w := hg.symm.trans hS.2
    have hre : (w : ℂ).re = 0 := by
      have hzr := hz.2
      rw [heS,Center.Native.re_reflect] at hzr
      linarith [hw.2]
    exact heS.trans ((Center.Native.reflect_eq_self_iff w).mpr hre)

/-- Orbit identifications between the two native triangles occur exactly on their common boundary. -/
theorem nativeTriangleChamber_across (z w : UpperHalfPlane)
    (hz : z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane))
    (hw : w ∈ closure (nativeTriangleChamber : Set UpperHalfPlane)) :
    (triangleOrbit Center.Native.Γ z = triangleOrbit Center.Native.Γ (Center.Native.reflect w) ↔
      z = w ∧ z ∈ frontier (nativeTriangleChamber : Set UpperHalfPlane)) := by
  rw [nativeTriangleChamber_closure] at hz hw
  constructor
  · intro he
    obtain ⟨g,hg⟩ := Quotient.exact he
    rcases Center.Native.smul_eq_reflect_of_mem_closedTile
      ((Center.Native.reflect_mem_closedTile_iff w).mpr hw.1) (hg.symm ▸ hz.1) with h1 | hS
    · have heS : z = Center.Native.reflect w := by simpa only [h1,one_smul] using hg.symm
      have hre : (w : ℂ).re = 0 := by
        have hzr := hz.2
        rw [heS,Center.Native.re_reflect] at hzr
        linarith [hw.2]
      have hew := heS.trans ((Center.Native.reflect_eq_self_iff w).mpr hre)
      refine ⟨hew,?_⟩
      rw [hew,nativeTriangleChamber_frontier]
      refine ⟨hw,?_⟩
      intro h
      have hp : 0 < (w : ℂ).re := h.2
      rw [hre] at hp
      exact lt_irrefl _ hp
    · have hew : z = w := hg.symm.trans (hS.2.trans (Center.Native.reflect_reflect w))
      refine ⟨hew,?_⟩
      rw [hew,nativeTriangleChamber_frontier]
      exact ⟨hw,fun h => hS.1 ((Center.Native.reflect_mem_pingRegion_iff w).mpr h.1)⟩
  · rintro ⟨hew,hb⟩
    subst z
    rw [nativeTriangleChamber_frontier] at hb
    by_cases hP : w ∈ Center.Native.pingRegion
    · have hre : (w : ℂ).re = 0 := by
        have hn : ¬ 0 < (w : ℂ).re := fun h => hb.2 ⟨hP,h⟩
        exact le_antisymm (le_of_not_gt hn) hw.2
      rw [(Center.Native.reflect_eq_self_iff w).mpr hre]
    · obtain ⟨g,hg⟩ := Center.Native.exists_smul_eq_reflect hw.1 hP
      exact (Quotient.sound (show MulAction.orbitRel Center.Native.Γ UpperHalfPlane (Center.Native.reflect w) w from ⟨g,hg⟩)).symm

/-- Reflection in the imaginary axis as a homeomorphism. -/
def nativeAxisReflection : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun := Center.Native.reflect
  invFun := Center.Native.reflect
  left_inv := Center.Native.reflect_reflect
  right_inv := Center.Native.reflect_reflect
  continuous_toFun := Center.Native.continuous_reflect
  continuous_invFun := Center.Native.continuous_reflect

/-- The three geodesic side reflections of the native triangle. -/
def nativeSideReflection : Fin 3 → UpperHalfPlane ≃ₜ UpperHalfPlane :=
  ![nativeAxisReflection.trans (Center.Native.baseAction Center.Native.a₁),
    nativeAxisReflection,(Center.Native.baseAction Center.Native.a₂).trans nativeAxisReflection]

theorem nativeSideReflection_zero (z : UpperHalfPlane) :
    nativeSideReflection 0 z = Center.Native.a₁ • Center.Native.reflect z := rfl

theorem nativeSideReflection_one (z : UpperHalfPlane) :
    nativeSideReflection 1 z = Center.Native.reflect z := rfl

theorem nativeSideReflection_two (z : UpperHalfPlane) :
    nativeSideReflection 2 z = Center.Native.reflect (Center.Native.a₂ • z) := rfl

/-- The real fractional-linear formulas of the three side reflections. -/
theorem nativeSideReflection_coe (z : UpperHalfPlane) :
    ((nativeSideReflection 0 z : UpperHalfPlane) : ℂ) =
      (-(Center.Native.c₁ : ℂ)*conj (z:ℂ)+3*(Center.Native.c₁ : ℂ)^2)/
        (conj (z:ℂ)+Center.Native.c₁) ∧
    ((nativeSideReflection 1 z : UpperHalfPlane) : ℂ) = -conj (z:ℂ) ∧
    ((nativeSideReflection 2 z : UpperHalfPlane) : ℂ) = (conj (z:ℂ)+1)/(conj (z:ℂ)-1) := by
  refine ⟨?_,rfl,?_⟩
  · rw [nativeSideReflection_zero,Center.Native.a₁_smul,Center.Native.ell₁_smul_coe',Center.Native.coe_reflect]
    congr 1 <;> ring
  · rw [nativeSideReflection_two,Center.Native.coe_reflect,Center.Native.a₂_smul,Center.Native.ell₂_smul_coe]
    simp only [map_div₀,map_add,map_sub,map_one]
    rw [← neg_div,div_eq_div_iff]
    · ring
    · simpa only [map_sub,map_one] using (map_ne_zero (starRingEnd ℂ)).mpr (Center.Native.one_sub_coe_ne z)
    · intro h
      have := congrArg Complex.im h
      simp only [Complex.sub_im,Complex.conj_im,Complex.one_im,Complex.zero_im,sub_zero] at this
      have hz : 0 < (z : ℂ).im := z.im_pos
      linarith

/-- Each side reflection is an involution. -/
theorem nativeSideReflection_involution (i : Fin 3) (z : UpperHalfPlane) :
    nativeSideReflection i (nativeSideReflection i z) = z := by
  fin_cases i
  · apply UpperHalfPlane.ext
    change ((nativeSideReflection 0 (nativeSideReflection 0 z) : UpperHalfPlane) : ℂ) = (z : ℂ)
    rw [(nativeSideReflection_coe _).1,(nativeSideReflection_coe _).1]
    simp only [map_div₀,map_add,map_mul,map_neg,map_pow,map_ofNat,Complex.conj_ofReal,
      Complex.conj_conj]
    have hc : (Center.Native.c₁ : ℂ) ≠ 0 := by exact_mod_cast Center.Native.c₁_pos.ne'
    have hd := Center.Native.coe_add_c₁_ne z
    field_simp [hc,hd]
    ring_nf
    field_simp [hc]
  · exact Center.Native.reflect_reflect z
  · apply UpperHalfPlane.ext
    change ((nativeSideReflection 2 (nativeSideReflection 2 z) : UpperHalfPlane) : ℂ) = (z : ℂ)
    rw [(nativeSideReflection_coe _).2.2,(nativeSideReflection_coe _).2.2]
    simp only [map_div₀,map_add,map_sub,map_one,Complex.conj_conj]
    have hd : (z : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have := congrArg Complex.im h
      simp only [Complex.one_im] at this
      exact z.im_pos.ne' this)
    field_simp
    ring

/-- The side reflections have real coefficients and negative determinant. -/
theorem nativeSideReflection_antiMobius (i : Fin 3) :
    ∃ a b c d : ℝ, a*d-b*c < 0 ∧ ∀ z : UpperHalfPlane,
      (nativeSideReflection i z : ℂ) = (a*conj (z:ℂ)+b)/(c*conj (z:ℂ)+d) := by
  fin_cases i
  · refine ⟨-Center.Native.c₁,3*Center.Native.c₁^2,1,Center.Native.c₁,?_,?_⟩
    · nlinarith [sq_pos_of_pos Center.Native.c₁_pos]
    · intro z
      change ((nativeSideReflection 0 z : UpperHalfPlane) : ℂ) = _
      simpa only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,
        Complex.ofReal_ofNat,Complex.ofReal_one,one_mul] using (nativeSideReflection_coe z).1
  · refine ⟨-1,0,0,1,by norm_num,?_⟩
    intro z
    simpa using (nativeSideReflection_coe z).2.1
  · refine ⟨1,1,1,-1,by norm_num,?_⟩
    intro z
    change ((nativeSideReflection 2 z : UpperHalfPlane) : ℂ) = _
    simpa only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,sub_eq_add_neg] using
      (nativeSideReflection_coe z).2.2

/-- The fixed sets of the three reflections are the three geodesic sides. -/
theorem nativeSideReflection_fixed (z : UpperHalfPlane) :
    (nativeSideReflection 0 z = z ↔ Complex.normSq ((z:ℂ)+Center.Native.c₁) = Center.Native.r₁^2) ∧
    (nativeSideReflection 1 z = z ↔ (z:ℂ).re = 0) ∧
    (nativeSideReflection 2 z = z ↔ Complex.normSq ((z:ℂ)-1) = 2) := by
  refine ⟨?_,Center.Native.reflect_eq_self_iff z,?_⟩
  · rw [← UpperHalfPlane.coe_inj,(nativeSideReflection_coe z).1,div_eq_iff]
    · have he : Complex.normSq ((z:ℂ)+Center.Native.c₁) = Center.Native.r₁^2 ↔
          -(Center.Native.c₁ : ℂ)*conj (z:ℂ)+3*(Center.Native.c₁ : ℂ)^2 =
            (z:ℂ)*(conj (z:ℂ)+Center.Native.c₁) := by
        rw [Complex.ext_iff]
        simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
          Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.conj_re,Complex.conj_im,pow_two]
        norm_num only [Complex.re_ofNat,Complex.im_ofNat]
        simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
          Complex.ofReal_im,Center.Native.r₁_eq]
        constructor
        · intro h; constructor <;> nlinarith
        · rintro ⟨h,_⟩; nlinarith
      exact he.symm
    · intro h
      have := congrArg Complex.im h
      simp only [Complex.add_im,Complex.conj_im,Complex.ofReal_im,Complex.zero_im,add_zero] at this
      have hz : 0 < (z : ℂ).im := z.im_pos
      linarith
  · constructor
    · intro h
      have he := congrArg (fun w : UpperHalfPlane => (w:ℂ)) h
      rw [(nativeSideReflection_coe z).2.2,div_eq_iff] at he
      · have hre := congrArg Complex.re he
        simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.sub_im,
          Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im] at hre
        simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
          Complex.one_im]
        nlinarith
      · intro h
        have := congrArg Complex.im h
        simp only [Complex.sub_im,Complex.conj_im,Complex.one_im,Complex.zero_im,sub_zero] at this
        have hz : 0 < (z : ℂ).im := z.im_pos
        linarith
    · intro h
      rw [nativeSideReflection_two,Center.Native.a₂_smul,Center.Native.ell₂_smul_eq_reflect h,
        Center.Native.reflect_reflect]

/-- Three strict inequalities describe the native triangle. -/
theorem nativeTriangleChamber_normSq (z : UpperHalfPlane) :
    z ∈ nativeTriangleChamber ↔ 0 < (z:ℂ).re ∧ 2 < Complex.normSq ((z:ℂ)-1) ∧
      Complex.normSq ((z:ℂ)+Center.Native.c₁) < Center.Native.r₁^2 := by
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,hr⟩
    exact ⟨hr,h3,h2⟩
  · rintro ⟨hr,h3,h2⟩
    have hd1 := Center.Native.normSq_add_c₁_sub_normSq_sub_c₁ z
    have hd2 := Center.Native.normSq_add_one_sub_normSq_sub_one z
    have hc := Center.Native.c₁_pos
    exact ⟨⟨by nlinarith,h2,h3,by linarith⟩,hr⟩

/-- The circular description of the native triangle. -/
theorem nativeTriangleChamber_norm (z : UpperHalfPlane) :
    z ∈ nativeTriangleChamber ↔ 0 < (z:ℂ).re ∧ Real.sqrt 2 < ‖(z:ℂ)-1‖ ∧
      ‖(z:ℂ)+(1+Real.sqrt 2)‖ < 2*(1+Real.sqrt 2) := by
  rw [nativeTriangleChamber_normSq,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hc := Center.Native.c₁_pos
  have hn1 := norm_nonneg ((z:ℂ)-1)
  have hn2 := norm_nonneg ((z:ℂ)+Center.Native.c₁)
  have hs0 := Real.sqrt_nonneg (2:ℝ)
  have hcC : (1 : ℂ) + Real.sqrt 2 = (Center.Native.c₁ : ℂ) := by simp [Center.Native.c₁]
  rw [Center.Native.r₁_eq,hcC]
  change (0 < (z:ℂ).re ∧ 2 < ‖(z:ℂ)-1‖^2 ∧
      ‖(z:ℂ)+Center.Native.c₁‖^2 < (2*Center.Native.c₁)^2) ↔
    (0 < (z:ℂ).re ∧ Real.sqrt 2 < ‖(z:ℂ)-1‖ ∧
      ‖(z:ℂ)+Center.Native.c₁‖ < 2*Center.Native.c₁)
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> refine ⟨h1,?_,?_⟩ <;> nlinarith

/-- The sides are exactly the finite boundary of the triangle. -/
theorem nativeTriangleChamber_edges : frontier (nativeTriangleChamber : Set UpperHalfPlane) =
    closure (nativeTriangleChamber : Set UpperHalfPlane) ∩
      {z | ∃ i, nativeSideReflection i z = z} := by
  ext z
  rw [nativeTriangleChamber_frontier,nativeTriangleChamber_closure]
  simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_setOf_eq]
  constructor
  · rintro ⟨hz,hn⟩
    refine ⟨hz,?_⟩
    have hzw := (Center.Native.mem_halfTile_iff z).mp hz
    change ¬ z ∈ nativeTriangleChamber at hn
    rw [nativeTriangleChamber_normSq] at hn
    by_cases h0 : (z:ℂ).re = 0
    · exact ⟨1,(nativeSideReflection_fixed z).2.1.mpr h0⟩
    by_cases h1 : Complex.normSq ((z:ℂ)-1) = 2
    · exact ⟨2,(nativeSideReflection_fixed z).2.2.mpr h1⟩
    refine ⟨0,(nativeSideReflection_fixed z).1.mpr ?_⟩
    by_contra h2
    exact hn ⟨lt_of_le_of_ne hzw.2.2 (Ne.symm h0),
      lt_of_le_of_ne hzw.1 (Ne.symm h1),lt_of_le_of_ne hzw.2.1 h2⟩
  · rintro ⟨hz,⟨i,hi⟩⟩
    refine ⟨hz,?_⟩
    intro h
    have hh := (nativeTriangleChamber_normSq z).mp h
    fin_cases i
    · have he := (nativeSideReflection_fixed z).1.mp hi
      exact (ne_of_lt hh.2.2) he
    · have he := (nativeSideReflection_fixed z).2.1.mp hi
      exact (ne_of_gt hh.1) he
    · have he := (nativeSideReflection_fixed z).2.2.mp hi
      exact (ne_of_gt hh.2.1) he

/-- The two circular sides do not meet at a finite point. -/
theorem nativeTriangleChamber_no_third_vertex :
    ¬ ∃ z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane),
      nativeSideReflection 0 z = z ∧ nativeSideReflection 2 z = z := by
  rintro ⟨z,hz,h0,h2⟩
  have hleft := (Center.Native.stripAngle_re_eq_zero_iff z).mpr
    ((nativeSideReflection_fixed z).1.mp h0)
  have hright := (Center.Native.stripAngle_re_eq_pi_iff z).mpr
    ((nativeSideReflection_fixed z).2.2.mp h2)
  exact Real.pi_ne_zero (hright.symm.trans hleft)

/-- The interior of the triangle is the interior of the straightened half-strip. -/
theorem nativeTriangleChamber_stripAngle (z : UpperHalfPlane) :
    z ∈ nativeTriangleChamber ↔ 0 < (Center.Native.stripAngle z).re ∧
      (Center.Native.stripAngle z).re < Real.pi ∧ 0 < (Center.Native.stripAngle z).im := by
  constructor
  · intro hz
    have hw := (Center.Native.mem_halfTile_iff_stripAngle z).mp
      (nativeTriangleChamber_closure ▸ subset_closure hz)
    have hs := (nativeTriangleChamber_normSq z).mp hz
    refine ⟨lt_of_le_of_ne hw.1 ?_,lt_of_le_of_ne hw.2.1 ?_,lt_of_le_of_ne hw.2.2 ?_⟩
    · intro he
      exact (ne_of_lt hs.2.2) ((Center.Native.stripAngle_re_eq_zero_iff z).mp he.symm)
    · intro he
      exact (ne_of_gt hs.2.1) ((Center.Native.stripAngle_re_eq_pi_iff z).mp he)
    · intro he
      exact (ne_of_gt hs.1) ((Center.Native.stripAngle_im_eq_zero_iff z).mp he.symm)
  · rintro ⟨h0,hp,hi⟩
    have hw := (Center.Native.mem_halfTile_iff z).mp
      ((Center.Native.mem_halfTile_iff_stripAngle z).mpr ⟨h0.le,hp.le,hi.le⟩)
    rw [nativeTriangleChamber_normSq]
    refine ⟨lt_of_le_of_ne hw.2.2 ?_,lt_of_le_of_ne hw.1 ?_,lt_of_le_of_ne hw.2.1 ?_⟩
    · intro he
      exact (ne_of_gt hi) ((Center.Native.stripAngle_im_eq_zero_iff z).mpr he.symm)
    · intro he
      exact (ne_of_lt hp) ((Center.Native.stripAngle_re_eq_pi_iff z).mpr he.symm)
    · intro he
      exact (ne_of_gt h0) ((Center.Native.stripAngle_re_eq_zero_iff z).mpr he)

/-- Undoing the straightening of the horocyclic coordinate. -/
def nativeStripInverse (ξ : ℂ) : ℂ :=
  let u : ℝ := Center.Native.stripLeft + ξ.re / Center.Native.stripScale
  (u : ℂ) + ((ξ.im / Center.Native.stripScale + Center.Native.arc u : ℝ) : ℂ)*Complex.I

theorem nativeStripInverse_continuous : Continuous nativeStripInverse := by
  unfold nativeStripInverse Center.Native.arc
  fun_prop

theorem nativeStripInverse_stripAngle (z : UpperHalfPlane) :
    nativeStripInverse (Center.Native.stripAngle z) = (Center.Native.cuspCoord z : ℂ) := by
  have hs := Center.Native.stripScale_pos.ne'
  apply Complex.ext
  · simp [nativeStripInverse,Center.Native.stripAngle_re,hs]
  · simp [nativeStripInverse,Center.Native.stripAngle_re,Center.Native.stripAngle_im,hs]

/-- Straightening the horocyclic coordinate is a topological embedding. -/
theorem nativeStripAngle_embedding : Topology.IsEmbedding Center.Native.stripAngle := by
  apply Topology.IsEmbedding.of_comp Center.Native.continuous_stripAngle nativeStripInverse_continuous
  convert UpperHalfPlane.isEmbedding_coe.comp Center.Native.cuspCoord.isEmbedding using 1
  funext z
  exact nativeStripInverse_stripAngle z

/-- A bounded triangular coordinate on the closed native half-tile. -/
def nativeTrianglePack (z : Center.Native.halfTile) : UpperHalfPlane :=
  ⟨((Center.Native.stripAngle z.val).re / (Real.pi*(1+(Center.Native.stripAngle z.val).im)) : ℝ) +
    ((1 / (1+(Center.Native.stripAngle z.val).im) : ℝ) : ℂ)*Complex.I,by
      have hi := ((Center.Native.mem_halfTile_iff_stripAngle z.val).mp z.property).2.2
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,zero_add]
      positivity⟩

/-- The inverse real coordinates of the bounded triangular map. -/
def nativeTriangleUnpack (w : UpperHalfPlane) : ℂ :=
  ((Real.pi*(w:ℂ).re/(w:ℂ).im : ℝ) : ℂ) +
    ((1/(w:ℂ).im-1 : ℝ) : ℂ)*Complex.I

theorem nativeTrianglePack_continuous : Continuous nativeTrianglePack := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have hn (z : Center.Native.halfTile) : 1+(Center.Native.stripAngle z.val).im ≠ 0 := by
    have hi := ((Center.Native.mem_halfTile_iff_stripAngle z.val).mp z.property).2.2
    positivity
  have hc : Continuous (fun z : Center.Native.halfTile => Center.Native.stripAngle z.val) :=
    Center.Native.continuous_stripAngle.comp continuous_subtype_val
  change Continuous (fun z : Center.Native.halfTile =>
    (((Center.Native.stripAngle z.val).re / (Real.pi*(1+(Center.Native.stripAngle z.val).im)) : ℝ) : ℂ) +
      ((1 / (1+(Center.Native.stripAngle z.val).im) : ℝ) : ℂ)*Complex.I)
  exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.comp hc).div
    (continuous_const.mul (continuous_const.add (Complex.continuous_im.comp hc)))
    (fun z => mul_ne_zero Real.pi_ne_zero (hn z)))).add
      ((Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (Complex.continuous_im.comp hc)) hn)).mul continuous_const)

theorem nativeTriangleUnpack_continuous : Continuous nativeTriangleUnpack := by
  unfold nativeTriangleUnpack
  have hn (w : UpperHalfPlane) : (w:ℂ).im ≠ 0 := w.im_pos.ne'
  fun_prop

theorem nativeTriangleUnpack_pack (z : Center.Native.halfTile) :
    nativeTriangleUnpack (nativeTrianglePack z) = Center.Native.stripAngle z.val := by
  have hi := ((Center.Native.mem_halfTile_iff_stripAngle z.val).mp z.property).2.2
  have hn : 1+(Center.Native.stripAngle z.val).im ≠ 0 := by positivity
  apply Complex.ext <;>
    simp only [nativeTriangleUnpack,nativeTrianglePack,UpperHalfPlane.coe_mk,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero] <;>
    field_simp [hn,Real.pi_ne_zero] <;> ring


/-- The bounded triangular coordinate is an embedding. -/
theorem nativeTrianglePack_embedding : Topology.IsEmbedding nativeTrianglePack := by
  apply Topology.IsEmbedding.of_comp nativeTrianglePack_continuous nativeTriangleUnpack_continuous
  convert nativeStripAngle_embedding.comp Topology.IsEmbedding.subtypeVal using 1
  funext z
  exact nativeTriangleUnpack_pack z

/-- The closed Euclidean triangle with vertices `0`, `I`, and `1+I`. -/
def nativeClosedTriangle : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ w.im ∧ w.im ≤ 1}

theorem nativeClosedTriangle_closed : IsClosed nativeClosedTriangle :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))

theorem nativeClosedTriangle_compact : IsCompact nativeClosedTriangle := by
  apply Metric.isCompact_of_isClosed_isBounded nativeClosedTriangle_closed
  have hb : Bornology.IsBounded (Metric.closedBall (0 : ℂ) 2) := Metric.isBounded_closedBall
  apply hb.subset
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  have h1 : 0 ≤ w.im := hw.1.trans hw.2.1
  have h2 := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_nonneg hw.1,abs_of_nonneg h1] at h2
  linarith [hw.2.1,hw.2.2]

theorem nativeClosedTriangle_convex : Convex ℝ nativeClosedTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ (a • x+b • y).re ∧ (a • x+b • y).re ≤ (a • x+b • y).im ∧
    (a • x+b • y).im ≤ 1
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),?_,?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha,mul_le_mul_of_nonneg_left hy.2.2 hb]

/-- The three strict affine inequalities describe the triangle's interior. -/
theorem nativeClosedTriangle_interior : interior nativeClosedTriangle =
    {w | 0 < w.re ∧ w.re < w.im ∧ w.im < 1} := by
  have hR : IsOpenMap (fun w : ℂ => w.re) :=
    Complex.reCLM.isOpenMap (fun r => ⟨(r:ℂ),Complex.ofReal_re r⟩)
  have hI : IsOpenMap (fun w : ℂ => w.im) :=
    Complex.imCLM.isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have hD : IsOpenMap (fun w : ℂ => w.im-w.re) :=
    (Complex.imCLM-Complex.reCLM).isOpenMap (fun r => ⟨(r:ℂ)*Complex.I,by simp⟩)
  have he : nativeClosedTriangle =
      (fun w : ℂ => w.re) ⁻¹' Set.Ici 0 ∩
      ((fun w : ℂ => w.im-w.re) ⁻¹' Set.Ici 0 ∩
        (fun w : ℂ => w.im) ⁻¹' Set.Iic 1) := by
    ext w
    simp only [nativeClosedTriangle,Set.mem_setOf_eq,Set.mem_inter_iff,
      Set.mem_preimage,Set.mem_Ici,Set.mem_Iic,sub_nonneg]
  rw [he,interior_inter,interior_inter,
    ← hR.preimage_interior_eq_interior_preimage Complex.continuous_re,
    ← hD.preimage_interior_eq_interior_preimage (Complex.continuous_im.sub Complex.continuous_re),
    ← hI.preimage_interior_eq_interior_preimage Complex.continuous_im,
    interior_Ici,interior_Iic]
  ext w
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioi,Set.mem_Iio,sub_pos]

/-- The triangle has nonempty interior. -/
theorem nativeClosedTriangle_interior_nonempty : (interior nativeClosedTriangle).Nonempty := by
  rw [nativeClosedTriangle_interior]
  refine ⟨(1/4:ℂ)+(1/2:ℂ)*Complex.I,?_⟩
  norm_num

/-- The bounded triangular coordinate takes its values in the Euclidean triangle. -/
theorem nativeTrianglePack_mem (z : Center.Native.halfTile) :
    (nativeTrianglePack z : ℂ) ∈ nativeClosedTriangle := by
  have hz := (Center.Native.mem_halfTile_iff_stripAngle z.val).mp z.property
  have hn : 0 < 1+(Center.Native.stripAngle z.val).im := by linarith [hz.2.2]
  change 0 ≤ (nativeTrianglePack z : ℂ).re ∧
    (nativeTrianglePack z : ℂ).re ≤ (nativeTrianglePack z : ℂ).im ∧
      (nativeTrianglePack z : ℂ).im ≤ 1
  simp only [nativeTrianglePack,UpperHalfPlane.coe_mk,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  refine ⟨div_nonneg hz.1 (mul_pos Real.pi_pos hn).le,?_,?_⟩
  · rw [div_le_div_iff₀ (mul_pos Real.pi_pos hn) hn]
    nlinarith [hz.2.1]
  · rw [div_le_one hn]
    linarith [hz.2.2]

/-- The bounded coordinate valued in the closed Euclidean triangle. -/
def nativeTrianglePackToTriangle (z : Center.Native.halfTile) : nativeClosedTriangle :=
  ⟨nativeTrianglePack z,nativeTrianglePack_mem z⟩

theorem nativeTrianglePackToTriangle_embedding : Topology.IsEmbedding nativeTrianglePackToTriangle :=
  (UpperHalfPlane.isEmbedding_coe.comp nativeTrianglePack_embedding).codRestrict _ _

/-- The inverse triangular coordinate is injective in the upper half-plane. -/
theorem nativeTriangleUnpack_injective : Function.Injective nativeTriangleUnpack := by
  intro w v h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [nativeTriangleUnpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
    add_zero,zero_add,sub_zero] at hr hi
  have he : (w:ℂ).im = (v:ℂ).im := by
    apply inv_injective
    simpa only [one_div] using sub_left_injective hi
  apply UpperHalfPlane.ext
  apply Complex.ext _ he
  rw [he] at hr
  have ht := (div_left_inj' (show (v:ℂ).im ≠ 0 from v.im_pos.ne')).mp hr
  exact mul_left_cancel₀ Real.pi_ne_zero ht

/-- The puncture of the Euclidean triangle is the image of the finite half-tile. -/
theorem nativeTrianglePackToTriangle_range : Set.range nativeTrianglePackToTriangle =
    {⟨0,by simp [nativeClosedTriangle]⟩}ᶜ := by
  ext w
  simp only [Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro ⟨z,rfl⟩ he
    have hi := congrArg (fun q : nativeClosedTriangle => q.val.im) he
    have hp : 0 < (nativeTrianglePack z : ℂ).im := (nativeTrianglePack z).im_pos
    change (nativeTrianglePack z : ℂ).im = 0 at hi
    linarith
  · intro hw
    have hi : 0 < w.val.im := by
      have hnn := w.property.1.trans w.property.2.1
      apply lt_of_le_of_ne hnn
      intro he
      have hre : w.val.re = 0 := le_antisymm (by linarith [w.property.2.1]) w.property.1
      apply hw
      apply Subtype.ext
      exact Complex.ext hre he.symm
    let W : UpperHalfPlane := ⟨w.val,hi⟩
    have hu : 0 ≤ (nativeTriangleUnpack W).re ∧
        (nativeTriangleUnpack W).re ≤ Real.pi ∧ 0 ≤ (nativeTriangleUnpack W).im := by
      simp only [nativeTriangleUnpack,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,
        add_zero,zero_add,sub_zero,W,UpperHalfPlane.coe_mk]
      refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le w.property.1) hi.le,?_,?_⟩
      · rw [div_le_iff₀ hi]
        exact mul_le_mul_of_nonneg_left w.property.2.1 Real.pi_pos.le
      · rw [sub_nonneg,le_div_iff₀ hi,one_mul]
        exact w.property.2.2
    obtain ⟨z,hz,hze⟩ := Center.Native.exists_stripAngle_eq (nativeTriangleUnpack W) hu.1 hu.2.1 hu.2.2
    refine ⟨⟨z,hz⟩,?_⟩
    apply Subtype.ext
    change (nativeTrianglePack ⟨z,hz⟩ : ℂ) = (W : ℂ)
    congr 1
    exact nativeTriangleUnpack_injective ((nativeTriangleUnpack_pack ⟨z,hz⟩).trans hze)

/-- The finite closed half-tile is noncompact. -/
theorem nativeTriangleChamber_noncompact : ¬ IsCompact Center.Native.halfTile := by
  intro h
  obtain ⟨M,hM⟩ := h.bddAbove_image
    (Complex.continuous_im.comp Center.Native.continuous_stripAngle).continuousOn
  let t : ℝ := max M 0+1
  obtain ⟨z,hz,hze⟩ := Center.Native.exists_stripAngle_eq ((t:ℂ)*Complex.I)
    (by simp) (by simpa using Real.pi_pos.le) (by simp [t]; positivity)
  have ht : (Center.Native.stripAngle z).im ≤ M := hM ⟨z,hz,rfl⟩
  rw [hze] at ht
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
    Complex.I_re,mul_one,mul_zero,add_zero] at ht
  dsimp [t] at ht
  linarith [le_max_left M 0]

/-- The closed triangle in the one-point compactification of the upper half-plane. -/
def nativeCompactTriangle : Set (OnePoint UpperHalfPlane) :=
  closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' nativeTriangleChamber)

theorem nativeCompactTriangle_finite (z : UpperHalfPlane) :
    (z : OnePoint UpperHalfPlane) ∈ nativeCompactTriangle ↔ z ∈ Center.Native.halfTile := by
  change z ∈ ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) ⁻¹'
    closure (((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' nativeTriangleChamber) ↔ _
  rw [← OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image,
    nativeTriangleChamber_closure]

theorem nativeCompactTriangle_infty : (OnePoint.infty : OnePoint UpperHalfPlane) ∈ nativeCompactTriangle := by
  by_contra hn
  have he : nativeCompactTriangle =
      ((↑) : UpperHalfPlane → OnePoint UpperHalfPlane) '' Center.Native.halfTile := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hn]
    | coe z => simpa only [OnePoint.coe_injective.mem_set_image] using nativeCompactTriangle_finite z
  apply nativeTriangleChamber_noncompact
  have hc : IsClosed nativeCompactTriangle := isClosed_closure
  rw [he,OnePoint.isClosed_image_coe] at hc
  exact hc.2

/-- The finite inclusion of the half-tile into its compactification. -/
def nativeTriangleFiniteInclusion (z : Center.Native.halfTile) : nativeCompactTriangle :=
  ⟨z.val,(nativeCompactTriangle_finite z.val).mpr z.property⟩

theorem nativeTriangleFiniteInclusion_embedding : Topology.IsEmbedding nativeTriangleFiniteInclusion :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _

theorem nativeTriangleFiniteInclusion_range : Set.range nativeTriangleFiniteInclusion =
    {⟨OnePoint.infty,nativeCompactTriangle_infty⟩}ᶜ := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩ he
    exact OnePoint.coe_ne_infty z.val (congrArg Subtype.val he)
  · intro hx
    have hn : x.val ≠ OnePoint.infty := fun he => hx (Subtype.ext he)
    obtain ⟨z,hz⟩ := OnePoint.ne_infty_iff_exists.mp hn
    refine ⟨⟨z,(nativeCompactTriangle_finite z).mp (hz.symm ▸ x.property)⟩,?_⟩
    exact Subtype.ext hz

/-- Both triangular compactifications are the one-point compactification of the finite half-tile. -/
def nativeTriangleCompactHomeomorph : nativeCompactTriangle ≃ₜ nativeClosedTriangle := by
  letI : CompactSpace nativeCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace nativeClosedTriangle := isCompact_iff_compactSpace.mp nativeClosedTriangle_compact
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,nativeCompactTriangle_infty⟩
    nativeTriangleFiniteInclusion nativeTriangleFiniteInclusion_embedding
    nativeTriangleFiniteInclusion_range).symm.trans
    (OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [nativeClosedTriangle]⟩
      nativeTrianglePackToTriangle nativeTrianglePackToTriangle_embedding nativeTrianglePackToTriangle_range)

theorem nativeTriangleCompactHomeomorph_finite (z : Center.Native.halfTile) :
    nativeTriangleCompactHomeomorph (nativeTriangleFiniteInclusion z) = nativeTrianglePackToTriangle z := by
  letI : CompactSpace nativeCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace nativeClosedTriangle := isCompact_iff_compactSpace.mp nativeClosedTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,nativeCompactTriangle_infty⟩
    nativeTriangleFiniteInclusion nativeTriangleFiniteInclusion_embedding nativeTriangleFiniteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [nativeClosedTriangle]⟩
    nativeTrianglePackToTriangle nativeTrianglePackToTriangle_embedding nativeTrianglePackToTriangle_range
  change f (e.symm (nativeTriangleFiniteInclusion z)) = _
  have he : e (z : OnePoint Center.Native.halfTile) = nativeTriangleFiniteInclusion z := rfl
  rw [← he,e.symm_apply_apply]
  rfl

theorem nativeTriangleCompactHomeomorph_infty :
    nativeTriangleCompactHomeomorph ⟨OnePoint.infty,nativeCompactTriangle_infty⟩ = ⟨0,by simp [nativeClosedTriangle]⟩ := by
  letI : CompactSpace nativeCompactTriangle := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  letI : CompactSpace nativeClosedTriangle := isCompact_iff_compactSpace.mp nativeClosedTriangle_compact
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨OnePoint.infty,nativeCompactTriangle_infty⟩
    nativeTriangleFiniteInclusion nativeTriangleFiniteInclusion_embedding nativeTriangleFiniteInclusion_range
  let f := OnePoint.equivOfIsEmbeddingOfRangeEq ⟨0,by simp [nativeClosedTriangle]⟩
    nativeTrianglePackToTriangle nativeTrianglePackToTriangle_embedding nativeTrianglePackToTriangle_range
  change f (e.symm ⟨OnePoint.infty,nativeCompactTriangle_infty⟩) = _
  have he : e OnePoint.infty = ⟨OnePoint.infty,nativeCompactTriangle_infty⟩ := rfl
  rw [← he,e.symm_apply_apply]
  rfl

/-- An ambient homeomorphism carrying the closed triangle to the closed disk. -/
theorem nativeTriangleDisk_exists : ∃ e : ℂ ≃ₜ ℂ,
    e '' nativeClosedTriangle = Metric.closedBall (0:ℂ) 1 ∧
      e '' interior nativeClosedTriangle = Metric.ball (0:ℂ) 1 := by
  obtain ⟨e,hi,hc,hf⟩ := exists_homeomorph_image_eq nativeClosedTriangle_convex
    nativeClosedTriangle_interior_nonempty (nativeClosedTriangle_compact.isVonNBounded ℝ)
    (convex_closedBall (0:ℂ) 1)
    (show (interior (Metric.closedBall (0:ℂ) 1)).Nonempty from
      ⟨0,Metric.ball_subset_interior_closedBall (by simp)⟩)
    ((isCompact_closedBall (0:ℂ) 1).isVonNBounded ℝ)
  exact ⟨e,by simpa only [nativeClosedTriangle_closed.closure_eq,Metric.isClosed_closedBall.closure_eq] using hc,
    by simpa only [interior_closedBall (0:ℂ) one_ne_zero] using hi⟩

/-- The ambient triangle-to-disk homeomorphism. -/
def nativeTriangleDiskAmbient : ℂ ≃ₜ ℂ := nativeTriangleDisk_exists.choose

theorem nativeTriangleDiskAmbient_image : nativeTriangleDiskAmbient '' nativeClosedTriangle =
    Metric.closedBall (0:ℂ) 1 := nativeTriangleDisk_exists.choose_spec.1

theorem nativeTriangleDiskAmbient_interior : nativeTriangleDiskAmbient '' interior nativeClosedTriangle =
    Metric.ball (0:ℂ) 1 := nativeTriangleDisk_exists.choose_spec.2

/-- The closed triangle is homeomorphic to the closed unit disk. -/
def nativeTriangleDiskHomeomorph : nativeCompactTriangle ≃ₜ Metric.closedBall (0:ℂ) 1 :=
  nativeTriangleCompactHomeomorph.trans (nativeTriangleDiskAmbient.subtype (by
    intro z
    rw [← nativeTriangleDiskAmbient_image,nativeTriangleDiskAmbient.injective.mem_set_image]))

/-- The bounded triangular coordinate identifies the two open interiors. -/
theorem nativeTrianglePack_interior (z : Center.Native.halfTile) :
    (nativeTrianglePack z : ℂ) ∈ interior nativeClosedTriangle ↔ z.val ∈ nativeTriangleChamber := by
  rw [nativeClosedTriangle_interior,nativeTriangleChamber_stripAngle]
  have hz := (Center.Native.mem_halfTile_iff_stripAngle z.val).mp z.property
  have hn : 0 < 1+(Center.Native.stripAngle z.val).im := by linarith [hz.2.2]
  simp only [Set.mem_setOf_eq,nativeTrianglePack,UpperHalfPlane.coe_mk,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero,zero_add,sub_zero]
  rw [lt_div_iff₀ (mul_pos Real.pi_pos hn),zero_mul,
    div_lt_div_iff₀ (mul_pos Real.pi_pos hn) hn,div_lt_one hn]
  constructor
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩
  · rintro ⟨h0,hp,hi⟩
    exact ⟨h0,by nlinarith,by linarith⟩

/-- The closed disk homeomorphism carries exactly the open chamber to the open disk. -/
theorem nativeTriangleDiskHomeomorph_interior (x : nativeCompactTriangle) :
    ‖(nativeTriangleDiskHomeomorph x).val‖ < 1 ↔
      ∃ z ∈ nativeTriangleChamber, (z : OnePoint UpperHalfPlane) = x.val := by
  change ‖nativeTriangleDiskAmbient (nativeTriangleCompactHomeomorph x).val‖ < 1 ↔ _
  have he (w : ℂ) : ‖w‖ < 1 ↔ w ∈ Metric.ball (0:ℂ) 1 := by simp only [Metric.mem_ball,dist_zero_right]
  rw [he]
  rw [← nativeTriangleDiskAmbient_interior,nativeTriangleDiskAmbient.injective.mem_set_image]
  obtain ⟨x,hx⟩ := x
  induction x using OnePoint.rec with
  | infty =>
      rw [nativeTriangleCompactHomeomorph_infty,nativeClosedTriangle_interior]
      simp
  | coe z =>
      have hz := (nativeCompactTriangle_finite z).mp hx
      change (nativeTriangleCompactHomeomorph (nativeTriangleFiniteInclusion ⟨z,hz⟩)).val ∈
        interior nativeClosedTriangle ↔ _
      rw [nativeTriangleCompactHomeomorph_finite]
      change (nativeTrianglePack ⟨z,hz⟩ : ℂ) ∈ interior nativeClosedTriangle ↔ _
      rw [nativeTrianglePack_interior]
      simp

/-- Real coordinates of the two elliptic vertices. -/
theorem nativeVertices_coordinates :
    (nativeFirstPoint : ℂ).re = 0 ∧ (nativeFirstPoint : ℂ).im = Center.Native.t₁ ∧
      (nativeSecondPoint : ℂ).re = 0 ∧ (nativeSecondPoint : ℂ).im = 1 := by
  simp [nativeFirstPoint,nativeSecondPoint,Center.Native.t₁]

/-- The square of the height of the first elliptic vertex. -/
theorem nativeFirstPoint_height_sq : Center.Native.t₁^2 = 3*Center.Native.c₁^2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  change (Real.sqrt 3*Center.Native.c₁)^2 = _
  rw [mul_pow,hs]

/-- The first elliptic vertex lies on both large circles. -/
theorem nativeFirstPoint_circles :
    Complex.normSq ((nativeFirstPoint : ℂ)-Center.Native.c₁) = Center.Native.r₁^2 ∧
      Complex.normSq ((nativeFirstPoint : ℂ)+Center.Native.c₁) = Center.Native.r₁^2 := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,nativeVertices_coordinates.1,nativeVertices_coordinates.2.1,
    Center.Native.r₁_eq]
  constructor <;> nlinarith [nativeFirstPoint_height_sq]

/-- The second elliptic vertex lies on both small circles. -/
theorem nativeSecondPoint_circles :
    Complex.normSq ((nativeSecondPoint : ℂ)-1) = 2 ∧
      Complex.normSq ((nativeSecondPoint : ℂ)+1) = 2 := by
  norm_num [nativeSecondPoint,Complex.normSq_apply]

/-- The elliptic vertices lie in the closed native half-tile. -/
theorem nativeVertices_mem : nativeFirstPoint ∈ Center.Native.halfTile ∧
    nativeSecondPoint ∈ Center.Native.halfTile := by
  have hF := Center.Native.strict_small_of_tight_large_pos nativeFirstPoint_circles.1
  have hS := Center.Native.strict_large_of_tight_small_one nativeSecondPoint_circles.1
  constructor
  · exact ⟨⟨nativeFirstPoint_circles.1.le,nativeFirstPoint_circles.2.le,hF.1.le,hF.2.le⟩,
      nativeVertices_coordinates.1.ge⟩
  · exact ⟨⟨hS.1.le,hS.2.le,nativeSecondPoint_circles.1.ge,nativeSecondPoint_circles.2.ge⟩,
      nativeVertices_coordinates.2.2.1.ge⟩

/-- The large side meets the imaginary axis only at the first vertex. -/
theorem nativeFirstPoint_unique (z : UpperHalfPlane) (hr : (z:ℂ).re = 0)
    (hc : Complex.normSq ((z:ℂ)+Center.Native.c₁) = Center.Native.r₁^2) : z = nativeFirstPoint := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [nativeVertices_coordinates.1,hr]
  · rw [nativeVertices_coordinates.2.1]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Center.Native.r₁_eq,hr] at hc
    have hi : 0 < (z:ℂ).im := z.im_pos
    nlinarith [nativeFirstPoint_height_sq,Center.Native.t₁_pos]

/-- The small side meets the imaginary axis only at the second vertex. -/
theorem nativeSecondPoint_unique (z : UpperHalfPlane) (hr : (z:ℂ).re = 0)
    (hc : Complex.normSq ((z:ℂ)-1) = 2) : z = nativeSecondPoint := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rw [nativeVertices_coordinates.2.2.1,hr]
  · rw [nativeVertices_coordinates.2.2.2]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,hr] at hc
    have hi : 0 < (z:ℂ).im := z.im_pos
    nlinarith

/-- The two elliptic vertices are distinct. -/
theorem nativeVertices_distinct : nativeFirstPoint ≠ nativeSecondPoint := by
  intro h
  have hi := congrArg (fun z : UpperHalfPlane => (z:ℂ).im) h
  rw [nativeVertices_coordinates.2.1,nativeVertices_coordinates.2.2.2] at hi
  have hc : 1 < Center.Native.c₁ := by
    change 1 < 1+Real.sqrt 2
    have hs : 0 < Real.sqrt 2 := by positivity
    linarith
  nlinarith [nativeFirstPoint_height_sq]

/-- The first pair of sides meets precisely at the first elliptic vertex. -/
theorem nativeTriangle_first_vertex :
    {z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane) |
      nativeSideReflection 0 z = z ∧ nativeSideReflection 1 z = z} = {nativeFirstPoint} := by
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz,h0,h1⟩
    exact nativeFirstPoint_unique z ((nativeSideReflection_fixed z).2.1.mp h1)
      ((nativeSideReflection_fixed z).1.mp h0)
  · rintro rfl
    exact ⟨nativeTriangleChamber_closure.symm ▸ nativeVertices_mem.1,
      (nativeSideReflection_fixed nativeFirstPoint).1.mpr nativeFirstPoint_circles.2,
      (nativeSideReflection_fixed nativeFirstPoint).2.1.mpr nativeVertices_coordinates.1⟩

/-- The second pair of sides meets precisely at the second elliptic vertex. -/
theorem nativeTriangle_second_vertex :
    {z ∈ closure (nativeTriangleChamber : Set UpperHalfPlane) |
      nativeSideReflection 1 z = z ∧ nativeSideReflection 2 z = z} = {nativeSecondPoint} := by
  ext z
  simp only [Set.mem_setOf_eq,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz,h1,h2⟩
    exact nativeSecondPoint_unique z ((nativeSideReflection_fixed z).2.1.mp h1)
      ((nativeSideReflection_fixed z).2.2.mp h2)
  · rintro rfl
    exact ⟨nativeTriangleChamber_closure.symm ▸ nativeVertices_mem.2,
      (nativeSideReflection_fixed nativeSecondPoint).2.1.mpr nativeVertices_coordinates.2.2.1,
      (nativeSideReflection_fixed nativeSecondPoint).2.2.mpr nativeSecondPoint_circles.1⟩

/-- Each distinguished generator fixes its elliptic vertex. -/
theorem nativeVertices_fixed : Center.Native.a₁ • nativeFirstPoint = nativeFirstPoint ∧
    Center.Native.a₂ • nativeSecondPoint = nativeSecondPoint :=
  ⟨Center.Native.a₁_smul_self nativeVertices_coordinates.1 nativeFirstPoint_circles.1,
    Center.Native.a₂_smul_self nativeVertices_coordinates.2.2.1 nativeSecondPoint_circles.1⟩

/-- The first finite stabilizer is the first cyclic factor. -/
theorem nativeTriangle_first_stabilizer :
    MulAction.stabilizer Center.Native.Γ nativeFirstPoint = Subgroup.zpowers Center.Native.a₁ := by
  apply le_antisymm
  · intro g hg
    have hcover : ∀ᶠ y in 𝓝 nativeFirstPoint, ∃ s : Center.Native.Γ,
        s ∈ Subgroup.zpowers Center.Native.a₁ ∧ s⁻¹ • y ∈ Center.Native.closedTile := by
      filter_upwards [Center.Native.eventually_cover_vertex_three
        nativeFirstPoint_circles.1 nativeFirstPoint_circles.2] with y hy
      rcases hy with h | h | h
      · exact ⟨1,one_mem _,by simpa only [inv_one,one_smul] using h⟩
      · exact ⟨Center.Native.a₁⁻¹,inv_mem (Subgroup.mem_zpowers _),by simpa only [inv_inv] using h⟩
      · exact ⟨(Center.Native.a₁^2)⁻¹,inv_mem (pow_mem (Subgroup.mem_zpowers _) _),
          by simpa only [inv_inv] using h⟩
    have hmem := Center.Native.inv_mem_of_smul_mem_closedTile hcover
      (show g • nativeFirstPoint ∈ Center.Native.closedTile from hg.symm ▸ nativeVertices_mem.1.1)
    exact (Subgroup.inv_mem_iff _).mp hmem
  · exact Subgroup.zpowers_le.mpr nativeVertices_fixed.1

/-- The second finite stabilizer is the second cyclic factor. -/
theorem nativeTriangle_second_stabilizer :
    MulAction.stabilizer Center.Native.Γ nativeSecondPoint = Subgroup.zpowers Center.Native.a₂ := by
  apply le_antisymm
  · intro g hg
    have hcover : ∀ᶠ y in 𝓝 nativeSecondPoint, ∃ s : Center.Native.Γ,
        s ∈ Subgroup.zpowers Center.Native.a₂ ∧ s⁻¹ • y ∈ Center.Native.closedTile := by
      filter_upwards [Center.Native.eventually_cover_vertex_four
        nativeSecondPoint_circles.1 nativeSecondPoint_circles.2] with y hy
      rcases hy with h | h | h | h
      · exact ⟨1,one_mem _,by simpa only [inv_one,one_smul] using h⟩
      · exact ⟨Center.Native.a₂⁻¹,inv_mem (Subgroup.mem_zpowers _),by simpa only [inv_inv] using h⟩
      · exact ⟨(Center.Native.a₂^2)⁻¹,inv_mem (pow_mem (Subgroup.mem_zpowers _) _),
          by simpa only [inv_inv] using h⟩
      · exact ⟨(Center.Native.a₂^3)⁻¹,inv_mem (pow_mem (Subgroup.mem_zpowers _) _),
          by simpa only [inv_inv] using h⟩
    have hmem := Center.Native.inv_mem_of_smul_mem_closedTile hcover
      (show g • nativeSecondPoint ∈ Center.Native.closedTile from hg.symm ▸ nativeVertices_mem.2.1)
    exact (Subgroup.inv_mem_iff _).mp hmem
  · exact Subgroup.zpowers_le.mpr nativeVertices_fixed.2

/-- The distinguished cyclic factors generate the native group. -/
theorem nativeTriangle_generators : Subgroup.closure {Center.Native.a₁,Center.Native.a₂} = ⊤ := by
  apply top_unique
  intro g hg
  clear hg
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
      rw [Center.Native.Multiplicative.zmod_eq_pow m,map_pow]
      exact pow_mem (Subgroup.subset_closure (by simp [Center.Native.a₁,Center.Native.a₂])) _
  | inr m =>
      rw [Center.Native.Multiplicative.zmod_eq_pow m,map_pow]
      exact pow_mem (Subgroup.subset_closure (by simp [Center.Native.a₁,Center.Native.a₂])) _
  | mul g h hg hh => exact mul_mem hg hh

/-- The two cyclic factors have the prescribed orders. -/
theorem nativeTriangle_orders : orderOf Center.Native.a₁ = 3 ∧ orderOf Center.Native.a₂ = 4 := by
  constructor
  · change orderOf (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 3))) = 3
    rw [orderOf_injective _ Monoid.Coprod.inl_injective]
    simp
  · change orderOf (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 4))) = 4
    rw [orderOf_injective _ Monoid.Coprod.inr_injective]
    simp

/-- Only the two elliptic orbits have nontrivial stabilizer. -/
theorem nativeTriangle_other_stabilizers (z : UpperHalfPlane)
    (hF : triangleOrbit Center.Native.Γ z ≠ triangleOrbit Center.Native.Γ nativeFirstPoint)
    (hS : triangleOrbit Center.Native.Γ z ≠ triangleOrbit Center.Native.Γ nativeSecondPoint) :
    MulAction.stabilizer Center.Native.Γ z = ⊥ := by
  apply le_antisymm _ bot_le
  intro g hg
  change g = 1
  by_contra hn
  have hgz : g • z = z := hg
  obtain ⟨u,hu⟩ := Center.Native.exists_baseAction_mem_closedTile z
  let q := u • z
  let k := u*g*u⁻¹
  have hk : k ≠ 1 := by
    intro he
    apply hn
    have := congrArg (fun t : Center.Native.Γ => u⁻¹*t*u) he
    simpa [k,mul_assoc] using this
  have hkq : k • q = q := by
    simp only [k,q,mul_smul,inv_smul_smul,hgz]
  obtain ⟨hnot,href⟩ := (Center.Native.smul_eq_reflect_of_mem_closedTile hu
    (show k • q ∈ Center.Native.closedTile from hkq.symm ▸ hu)).resolve_left hk
  have hre : (q:ℂ).re = 0 := (Center.Native.reflect_eq_self_iff q).mp (href.symm.trans hkq)
  have hq := (Center.Native.mem_halfTile_iff q).mp ⟨hu,hre.ge⟩
  have hv : q = nativeFirstPoint ∨ q = nativeSecondPoint := by
    by_cases he : Complex.normSq ((q:ℂ)+Center.Native.c₁) = Center.Native.r₁^2
    · exact Or.inl (nativeFirstPoint_unique q hre he)
    · refine Or.inr (nativeSecondPoint_unique q hre ?_)
      by_contra hs
      have hd1 := Center.Native.normSq_add_c₁_sub_normSq_sub_c₁ q
      have hd2 := Center.Native.normSq_add_one_sub_normSq_sub_one q
      rw [hre] at hd1 hd2
      apply hnot
      change q ∈ Center.Native.pingRegion
      exact ⟨by nlinarith [lt_of_le_of_ne hq.2.1 he],lt_of_le_of_ne hq.2.1 he,
        lt_of_le_of_ne hq.1 (Ne.symm hs),by nlinarith [lt_of_le_of_ne hq.1 (Ne.symm hs)]⟩
  have horbit : triangleOrbit Center.Native.Γ q = triangleOrbit Center.Native.Γ z :=
    Quotient.sound (show MulAction.orbitRel Center.Native.Γ UpperHalfPlane q z from ⟨u,rfl⟩)
  rcases hv with he | he
  · exact hF (horbit.symm.trans (congrArg (triangleOrbit Center.Native.Γ) he))
  · exact hS (horbit.symm.trans (congrArg (triangleOrbit Center.Native.Γ) he))

/-- Dilation by two in the upper half-plane. -/
def nativeDoubleHomeomorph : UpperHalfPlane ≃ₜ UpperHalfPlane where
  toFun z := ⟨2*(z:ℂ),by
    have hi : 0 < (z:ℂ).im := z.im_pos
    simpa only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero] using
      mul_pos (show (0:ℝ)<2 by norm_num) hi⟩
  invFun z := ⟨(z:ℂ)/2,by
    have hi : 0 < (z:ℂ).im := z.im_pos
    simpa only [Complex.div_ofNat_im] using div_pos hi (show (0:ℝ)<2 by norm_num)⟩
  left_inv z := by apply UpperHalfPlane.ext; simp
  right_inv z := by apply UpperHalfPlane.ext; dsimp; ring
  continuous_toFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (continuous_const.mul UpperHalfPlane.continuous_coe)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (UpperHalfPlane.continuous_coe.div_const (2:ℂ))

/-- Holomorphy of the dilation and its inverse. -/
theorem nativeDoubleHomeomorph_biholomorphic : Bihol upperAtlas.charts upperAtlas.charts nativeDoubleHomeomorph := by
  have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (2:ℂ)*(z:ℂ)) :=
    contMDiff_const.mul UpperHalfPlane.contMDiff_coe
  have hI : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (z:ℂ)/(2:ℂ)) :=
    UpperHalfPlane.contMDiff_coe.div_const 2
  constructor
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 nativeDoubleHomeomorph
    have he : (fun z : UpperHalfPlane => UpperHalfPlane.ofComplex (2*(z:ℂ))) = nativeDoubleHomeomorph :=
      funext (fun z => UpperHalfPlane.ofComplex_apply (nativeDoubleHomeomorph z))
    rw [← he]
    intro z
    exact (UpperHalfPlane.contMDiffAt_ofComplex (nativeDoubleHomeomorph z).im_pos).comp z (hF z)
  · change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 nativeDoubleHomeomorph.symm
    have he : (fun z : UpperHalfPlane => UpperHalfPlane.ofComplex ((z:ℂ)/2)) = nativeDoubleHomeomorph.symm :=
      funext (fun z => UpperHalfPlane.ofComplex_apply (nativeDoubleHomeomorph.symm z))
    rw [← he]
    intro z
    exact (UpperHalfPlane.contMDiffAt_ofComplex (nativeDoubleHomeomorph.symm z).im_pos).comp z (hI z)

/-- The primitive cusp coordinate as a homeomorphism of the upper half-plane. -/
def nativeTriangleCusp : UpperHalfPlane ≃ₜ UpperHalfPlane :=
  Center.Native.cuspCoord.trans nativeDoubleHomeomorph

theorem nativeTriangleCusp_apply (z : UpperHalfPlane) :
    (nativeTriangleCusp z : ℂ) = 2*(Center.Native.cuspCoord z : ℂ) := rfl

/-- The primitive cusp coordinate and its inverse are holomorphic. -/
theorem nativeTriangleCusp_biholomorphic : Bihol upperAtlas.charts upperAtlas.charts nativeTriangleCusp := by
  have hc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 Center.Native.cuspCoord := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (Matrix.SpecialLinearGroup.mapGL ℝ Center.Native.cuspCoordMat) • z)
    exact UpperHalfPlane.contMDiff_smul (by simp)
  have hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 Center.Native.cuspCoord.symm := by
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => (Matrix.SpecialLinearGroup.mapGL ℝ Center.Native.cuspCoordMat⁻¹) • z)
    exact UpperHalfPlane.contMDiff_smul (by simp)
  exact ⟨nativeDoubleHomeomorph_biholomorphic.1.comp hc,
    hi.comp nativeDoubleHomeomorph_biholomorphic.2⟩

/-- The positive primitive cusp loop translates the normalized coordinate by one. -/
theorem nativeTriangleCusp_shift (z : UpperHalfPlane) :
    (nativeTriangleCusp ((Center.Native.a₁*Center.Native.a₂)⁻¹ • z) : ℂ) = (nativeTriangleCusp z : ℂ)+1 := by
  rw [nativeTriangleCusp_apply,nativeTriangleCusp_apply]
  change 2*(Center.Native.cuspCoord (Center.Native.baseAction Center.Native.a₀ z) : ℂ) = _
  rw [Center.Native.cuspCoord_ell₀]
  ring

/-- A high cusp horoball is precisely invariant under the primitive parabolic subgroup. -/
theorem nativeTriangleCusp_precisely_invariant (g : Center.Native.Γ)
    (h : ∃ z, 2 < (nativeTriangleCusp z : ℂ).im ∧ 2 < (nativeTriangleCusp (g • z) : ℂ).im) :
    g ∈ Subgroup.zpowers (Center.Native.a₁*Center.Native.a₂)⁻¹ := by
  obtain ⟨z,hz,hgz⟩ := h
  rw [nativeTriangleCusp_apply] at hz hgz
  simp only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero] at hz hgz
  apply Center.Native.horoballPreciselyInvariant (R := 1) (by norm_num) g z
  · change 1 < (Center.Native.cuspCoord z : ℂ).im
    linarith
  · change 1 < (Center.Native.cuspCoord (g • z) : ℂ).im
    linarith

/-- The native unnormalized cusp strip has width one quarter. -/
theorem nativeTriangle_strip_width : 2*(Center.Native.stripRight-Center.Native.stripLeft) = (1/2:ℝ) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hc : 1+Real.sqrt 2 ≠ 0 := by positivity
  unfold Center.Native.stripRight Center.Native.stripLeft Center.Native.c₁
  field_simp
  nlinarith

/-- The high native chamber is a strip of width one half in the primitive cusp coordinate. -/
theorem nativeTriangleCusp_strip (z : UpperHalfPlane) (hz : 2 < (nativeTriangleCusp z : ℂ).im) :
    (z ∈ nativeTriangleChamber ↔
      2*Center.Native.stripLeft < (nativeTriangleCusp z : ℂ).re ∧
        (nativeTriangleCusp z : ℂ).re < 2*Center.Native.stripLeft+1/2) := by
  have hzim : 1 < (Center.Native.cuspCoord z : ℂ).im := by
    rw [nativeTriangleCusp_apply] at hz
    simp only [Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero] at hz
    linarith
  have harc : Center.Native.arc (Center.Native.cuspCoord z : ℂ).re ≤ 1 := by
    apply (Center.Native.arc_le _).trans
    rw [div_le_one (mul_pos (by norm_num) Center.Native.c₁_pos)]
    change 1 ≤ 2*(1+Real.sqrt 2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hIm : 0 < (Center.Native.stripAngle z).im := by
    rw [Center.Native.stripAngle_im]
    exact mul_pos Center.Native.stripScale_pos (by linarith)
  rw [nativeTriangleChamber_stripAngle,nativeTriangleCusp_apply]
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  rw [Center.Native.stripAngle_re]
  have hscale := Center.Native.stripScale_pos
  have hwidth := Center.Native.stripScale_mul_width
  have hw := nativeTriangle_strip_width
  constructor
  · rintro ⟨h0,hp,hi⟩
    have hL : Center.Native.stripLeft < (Center.Native.cuspCoord z : ℂ).re := by nlinarith
    have hR : (Center.Native.cuspCoord z : ℂ).re < Center.Native.stripRight := by nlinarith
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hL,hR⟩
    refine ⟨mul_pos hscale (by linarith),?_,hIm⟩
    rw [← hwidth]
    exact mul_lt_mul_of_pos_left (by linarith) hscale

/-- The fundamental reflected native triangle. -/
def nativeTriangle : ReflectedTriangle Center.Native.Γ 3 4 where
  orders := by norm_num
  chamber := nativeTriangleChamber
  nonempty := nativeTriangleChamber_nonempty
  reflection := nativeSideReflection
  involution := nativeSideReflection_involution
  antiMobius := nativeSideReflection_antiMobius
  compactTriangle := nativeTriangleDiskHomeomorph
  interior := nativeTriangleDiskHomeomorph_interior
  edge_boundary := nativeTriangleChamber_edges
  p₁ := nativeFirstPoint
  p₂ := nativeSecondPoint
  distinct := nativeVertices_distinct
  first_vertex := nativeTriangle_first_vertex
  second_vertex := nativeTriangle_second_vertex
  no_third_finite_vertex := nativeTriangleChamber_no_third_vertex
  g₁ := Center.Native.a₁
  g₂ := Center.Native.a₂
  generators := nativeTriangle_generators
  first_product z := by rw [nativeSideReflection_zero,nativeSideReflection_one,Center.Native.reflect_reflect]
  second_product z := by rw [nativeSideReflection_one,nativeSideReflection_two,Center.Native.reflect_reflect]
  first_order := nativeTriangle_orders.1
  second_order := nativeTriangle_orders.2
  faithful := native_geometric_inputs.1
  proper := native_geometric_inputs.2.1
  holomorphic g := by
    obtain ⟨m,hm⟩ := Center.Native.exists_sl_baseAction g
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : UpperHalfPlane => g • z)
    have he : (fun z : UpperHalfPlane => g • z) =
        fun z : UpperHalfPlane => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z := by
      funext z
      rw [Center.Native.Γ_smul_def,hm,Center.Native.slToHomeo_apply]
      rfl
    rw [he]
    exact UpperHalfPlane.contMDiff_smul (by simp)
  cover := nativeTriangleChamber_cover
  same_triangle := nativeTriangleChamber_same
  across_triangles := nativeTriangleChamber_across
  first_stabilizer := nativeTriangle_first_stabilizer
  second_stabilizer := nativeTriangle_second_stabilizer
  other_stabilizers := nativeTriangle_other_stabilizers
  cusp := nativeTriangleCusp
  cusp_holomorphic := nativeTriangleCusp_biholomorphic
  cusp_shift := nativeTriangleCusp_shift
  height := 2
  height_positive := by norm_num
  precisely_invariant := nativeTriangleCusp_precisely_invariant
  strip_left := 2*Center.Native.stripLeft
  strip := nativeTriangleCusp_strip

theorem nativeTriangle_chamber : (nativeTriangle.chamber : Set UpperHalfPlane) =
    {z : UpperHalfPlane | 0 < (z:ℂ).re ∧ Real.sqrt 2 < ‖(z:ℂ)-1‖ ∧ ‖(z:ℂ)+(1+Real.sqrt 2)‖ < 2*(1+Real.sqrt 2)} := by
  ext z
  exact nativeTriangleChamber_norm z

theorem nativeTriangle_marking : nativeTriangle.p₁ = nativeFirstPoint ∧
    nativeTriangle.p₂ = nativeSecondPoint ∧ nativeTriangle.g₁ = Center.Native.a₁ ∧
    nativeTriangle.g₂ = Center.Native.a₂ := ⟨rfl,rfl,rfl,rfl⟩

end Center.Native.Complex
end
