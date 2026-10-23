/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.TorusQuotient
import Lib.Topology.Covering.DiagonalQuotient

/-!
# Proper affine descent as a torus torsor

For a free properly discontinuous holomorphic action on the base and affine torus data `D`, the
orbit space `AffineOrbit P D` of the torus family is a complex manifold (`affineQuotientAtlas`)
over the orbit space of the base (`baseQuotientAtlas`), the projection being a proper
holomorphic submersion (`proper_affine_descent`) which is locally the product of a slice of the
base with the torus (`affine_slice`). The same data with zero shifts (`linearTorusData`) gives a
family of complex Lie groups (`linear_family_operations`, `linear_fibre_group`) acting simply
transitively and holomorphically on the fibres of `AffineOrbit P D` (`torsorAction`,
`torsor_simply_transitive`): the descended family is a torsor under the descended group family.
The two projections of a fibre product of descended families are holomorphic
(`pairsAtlas_fst_hol`, `pairsAtlas_snd_hol`), and so is the inclusion of a fibre with its
transported structure (`descendedFibre_inclusion_hol`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF

/-- The affine torus data with the same linear parts and zero shifts. -/
def linearTorusData (D : AffineTorusData P (G := G) Λ) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : AffineTorusData P (G := G) Λ where
  linear := D.linear
  linear_one := D.linear_one
  linear_mul := D.linear_mul
  lattice := D.lattice
  shift := fun _ _ => 0
  shift_one := fun _ => rfl
  shift_mul := fun g h b => by rw [map_zero, add_zero]
  base_hol := D.base_hol
  covariance := D.covariance
  local_lifts := fun g b => ⟨⊤, trivial, fun _ => 0, fun Q => by
    let _i := a.charts
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun z => Q.matrix (g • z) (R.embed 0)) _
    simp only [map_zero]
    exact contMDiffOn_const, fun z _ => by rw [map_zero]⟩

theorem linearTorusData_components (g : G) (b : B) :
    (linearTorusData P D).linear g = D.linear g ∧ (linearTorusData P D).shift g b = 0 :=
  ⟨rfl, rfl⟩

/-- The orbit space of the torus family under the affine torus action. -/
def AffineOrbit (D : AffineTorusData P (G := G) Λ) : Type (max uB uV) :=
  letI := affineTorusAction P D
  MulAction.orbitRel.Quotient G (B × (V ⧸ Λ))

instance affineOrbitTopology : TopologicalSpace (AffineOrbit P D) := by
  unfold AffineOrbit
  infer_instance

/-- The orbit of `(b, x)`. -/
def affineOrbitMk (b : B) (x : V ⧸ Λ) : AffineOrbit P D :=
  letI := affineTorusAction P D
  Quotient.mk _ (b,x)

/-- The projection of the orbit space of the torus family to the orbit space of the base. -/
def affineProjection (D : AffineTorusData P (G := G) Λ) :
    AffineOrbit P D → MulAction.orbitRel.Quotient G B :=
  letI := affineTorusAction P D
  Quotient.lift (fun y : B × (V ⧸ Λ) => Quotient.mk (MulAction.orbitRel G B) y.1) fun y y' h => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

theorem affineProjection_mk (b : B) (x : V ⧸ Λ) :
    affineProjection P D (affineOrbitMk P D b x) = Quotient.mk _ b := rfl

omit [ContinuousConstSMul G B] [IsZLattice ℝ Λ] in
theorem affineProjection_continuous : Continuous (affineProjection P D) := by
  letI := affineTorusAction P D
  exact Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_fst) _

end

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quotient of a vector space by a discrete subgroup is Hausdorff and locally compact. -/
theorem torus_t2_locallyCompact [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    T2Space (V ⧸ Λ) ∧ LocallyCompactSpace (V ⧸ Λ) := by
  haveI : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
  haveI : IsClosed (Λ.toAddSubgroup : Set V) := AddSubgroup.isClosed_of_discrete
  exact ⟨inferInstanceAs (T2Space (V ⧸ Λ.toAddSubgroup)),
    inferInstanceAs (LocallyCompactSpace (V ⧸ Λ.toAddSubgroup))⟩

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF
variable [baseFree : IsCancelSMul G B] [baseProper : ProperlyDiscontinuousSMul G B]
include baseFree baseProper

/-- The affine torus action of a free properly discontinuous base action is free and properly
discontinuous. -/
theorem affine_total_free_proper : letI := affineTorusAction P D
    IsCancelSMul G (B × (V ⧸ Λ)) ∧ ProperlyDiscontinuousSMul G (B × (V ⧸ Λ)) := by
  letI := affineTorusAction P D
  refine ⟨isCancelSMul_iff_eq_one_of_smul_eq.2 fun g y hgy => ?_, ⟨fun {K L} hK hL => ?_⟩⟩
  · have h₁ : g • y.1 = y.1 := congrArg Prod.fst hgy
    exact IsCancelSMul.right_cancel g 1 y.1 (by rw [h₁, one_smul])
  · refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) (hK.image continuous_fst)
      (hL.image continuous_fst)).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    exact ⟨g • y.1, ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩, ⟨g • y, hgy, rfl⟩⟩

omit fdV fdW fdF baseFree baseProper in
theorem base_locallyCompact (a : Atlas E B) : LocallyCompactSpace B := by
  let _i := a.charts
  exact ChartedSpace.locallyCompactSpace E B

omit fdV fdW fdF in
/-- The orbit projection of the base is a quotient covering. -/
theorem base_isQuotientCoveringMap (a : Atlas E B) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G B)) G := by
  haveI := base_locallyCompact a
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit projection of the torus family is a quotient covering. -/
theorem total_isQuotientCoveringMap : letI := affineTorusAction P D
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ)))) G := by
  letI := affineTorusAction P D
  haveI := base_locallyCompact a
  obtain ⟨h₁, h₂⟩ := torus_t2_locallyCompact Λ
  obtain ⟨h₃, h₄⟩ := affine_total_free_proper P D
  haveI : ContinuousConstSMul G (B × (V ⧸ Λ)) := ⟨fun g => by
    have h := affineTorusAction_holomorphic P D g
    let _t := (torusAtlas P Λ).charts
    exact (h : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 _).continuous⟩
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The complex structure of the orbit space of the base. -/
def baseQuotientAtlas (D : AffineTorusData P (G := G) Λ) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] : Atlas E (MulAction.orbitRel.Quotient G B) :=
  quotientAtlas a (base_isQuotientCoveringMap a) D.base_hol

/-- The complex structure of the orbit space of the torus family. -/
def affineQuotientAtlas (D : AffineTorusData P (G := G) Λ) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] : Atlas (E × F) (AffineOrbit P D) :=
  letI := affineTorusAction P D
  quotientAtlas (torusAtlas P Λ) (total_isQuotientCoveringMap P D) (affineTorusAction_holomorphic P D)

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF

omit fdE fdV fdW fdF [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B]
  [ProperlyDiscontinuousSMul G B] in
/-- On a slice, the orbit map of the base is injective. -/
theorem slice_injOn (U : Set B) (hU : ∀ g : G, g ≠ 1 → Disjoint ((fun b : B => g • b) '' U) U)
    {b b' : B} (hb : b ∈ U) (hb' : b' ∈ U) {g : G} (hg : g • b = b') : g = 1 := by
  by_contra hne
  exact Set.disjoint_left.1 (hU g hne) ⟨b, hb, hg⟩ hb'

omit fdV fdW fdF in
/-- Every point of the base has a slice: an open neighbourhood disjoint from its nontrivial
translates. -/
theorem exists_slice (a : Atlas E B) (b : B) : ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∀ g : G, g ≠ 1 → Disjoint ((fun b : B => g • b) '' (U : Set B)) U := by
  haveI := base_locallyCompact a
  obtain ⟨O, hO, hdisj⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image G b
  refine ⟨⟨interior O, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hO, fun g hg => ?_⟩
  have hgb : g • b ≠ b := fun h => hg (IsCancelSMul.right_cancel g 1 b (by rw [h, one_smul]))
  exact (hdisj g hgb).mono (Set.image_mono interior_subset) interior_subset

/-- The affine torus action is by homeomorphisms. -/
theorem affine_continuousConstSMul : letI := affineTorusAction P D
    ContinuousConstSMul G (B × (V ⧸ Λ)) := by
  letI := affineTorusAction P D
  exact ⟨fun g => by
    have h := affineTorusAction_holomorphic P D g
    let _t := (torusAtlas P Λ).charts
    exact (h : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 _).continuous⟩

/-- Over a slice of the base, the orbit space of the torus family is the product of the slice with
the torus. -/
theorem affine_slice_aux (U : TopologicalSpace.Opens B)
    (hU : ∀ g : G, g ≠ 1 → Disjoint ((fun b : B => g • b) '' (U : Set B)) U) :
    ∃ e : (U × (V ⧸ Λ)) ≃ₜ
      {x : AffineOrbit P D | affineProjection P D x ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U},
      ∀ b x, (e (b,x)).val = affineOrbitMk P D b.val x := by
  letI := affineTorusAction P D
  haveI := affine_continuousConstSMul P D
  let sm : U × (V ⧸ Λ) → AffineOrbit P D := fun p => affineOrbitMk P D p.1.val p.2
  have hcont : Continuous sm :=
    continuous_quotient_mk'.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hinj : Function.Injective sm := by
    rintro ⟨⟨u, hu⟩, x⟩ ⟨⟨u', hu'⟩, x'⟩ h
    have h' : Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (u, x) = Quotient.mk _ (u', x') := h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h'))
    have hg1 : g = 1 := slice_injOn U hU hu' hu (congrArg Prod.fst hg)
    rw [hg1, one_smul] at hg
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hg).symm) (congrArg Prod.snd hg).symm
  have hopen : IsOpenMap sm := by
    intro O hO
    have h₁ : IsOpen ((fun p : U × (V ⧸ Λ) => (p.1.val, p.2)) '' O) :=
      (U.2.isOpenMap_subtype_val.prodMap IsOpenMap.id) O hO
    have h₂ := (MulAction.isOpenQuotientMap_quotientMk (Γ := G)).isOpenMap _ h₁
    have heq : sm '' O = Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) ''
        ((fun p : U × (V ⧸ Λ) => (p.1.val, p.2)) '' O) := by
      rw [Set.image_image]
      rfl
    rw [heq]
    exact h₂
  have hemb : IsEmbedding sm := (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    hopen).isEmbedding
  have hrange : range sm =
      {x : AffineOrbit P D | affineProjection P D x ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U} := by
    ext x
    constructor
    · rintro ⟨⟨u, y⟩, rfl⟩
      exact ⟨u.val, u.2, rfl⟩
    · intro hx
      induction x using Quotient.inductionOn with
      | h z =>
      obtain ⟨u, hu, hπ⟩ := hx
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hπ))
      refine ⟨(⟨u, hu⟩, (g • z).2), ?_⟩
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (u, (g • z).2) = Quotient.mk _ z
      have hfst : (g • z).1 = u := by
        rw [affineTorusAction_fst]; exact hg
      rw [show ((u, (g • z).2) : B × (V ⧸ Λ)) = g • z from Prod.ext hfst.symm rfl]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun b x => rfl⟩

omit fdE fdV fdW fdF [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B]
  [ProperlyDiscontinuousSMul G B] in
/-- On a slice the orbit map of the base is an open embedding. -/
theorem slice_isOpenEmbedding (U : TopologicalSpace.Opens B)
    (hU : ∀ g : G, g ≠ 1 → Disjoint ((fun b : B => g • b) '' (U : Set B)) U)
    [ContinuousConstSMul G B] :
    IsOpenEmbedding (fun u : U => Quotient.mk (MulAction.orbitRel G B) u.val) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quotient_mk'.comp continuous_subtype_val) ?_ ?_
  · rintro ⟨u, hu⟩ ⟨u', hu'⟩ h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
    have hg1 : g = 1 := slice_injOn U hU hu' hu hg
    rw [hg1, one_smul] at hg
    exact Subtype.ext hg.symm
  · intro O hO
    have := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := B)).isOpenMap _
      (U.2.isOpenMap_subtype_val O hO)
    rwa [Set.image_image] at this

/-- The fibre of the orbit space of the torus family over the orbit of `b` is the torus. -/
theorem affine_fibre_homeomorph (b : B) :
    ∃ e : (V ⧸ Λ) ≃ₜ ((affineProjection P D) ⁻¹' {Quotient.mk _ b}),
      ∀ x, (e x).val = affineOrbitMk P D b x := by
  obtain ⟨U, hbU, hU⟩ := exists_slice (G := G) a b
  obtain ⟨e, he⟩ := affine_slice_aux P D U hU
  let ι : (V ⧸ Λ) → (affineProjection P D) ⁻¹' {Quotient.mk _ b} := fun x =>
    ⟨affineOrbitMk P D b x, rfl⟩
  have hsub : ∀ x' : (affineProjection P D) ⁻¹' {Quotient.mk _ b},
      affineProjection P D x'.val ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U := fun x' =>
    ⟨b, hbU, x'.2.symm⟩
  let κ : (affineProjection P D) ⁻¹' {Quotient.mk _ b} → (V ⧸ Λ) := fun x' =>
    (e.symm ⟨x'.val, hsub x'⟩).2
  have hfst : ∀ x' : (affineProjection P D) ⁻¹' {Quotient.mk _ b},
      ((e.symm ⟨x'.val, hsub x'⟩).1 : B) = b := by
    intro x'
    set p := e.symm ⟨x'.val, hsub x'⟩
    have h₁ : affineProjection P D (e p).val = Quotient.mk _ b := by
      rw [e.apply_symm_apply]; exact x'.2
    have h₂ : Quotient.mk (MulAction.orbitRel G B) p.1.val = Quotient.mk _ b := by
      rw [← h₁, show p = (p.1, p.2) from rfl, he]
      rfl
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₂))
    have hg1 := slice_injOn (U : Set B) hU hbU p.1.2 hg
    rw [hg1, one_smul] at hg
    exact hg.symm
  have hl : ∀ x, κ (ι x) = x := by
    intro x
    have h₁ : e.symm ⟨(ι x).val, hsub (ι x)⟩ = (⟨b, hbU⟩, x) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (he ⟨b, hbU⟩ x).symm
    show (e.symm ⟨(ι x).val, hsub (ι x)⟩).2 = x
    rw [h₁]
  have hr : ∀ x', ι (κ x') = x' := by
    intro x'
    apply Subtype.ext
    show affineOrbitMk P D b (e.symm ⟨x'.val, hsub x'⟩).2 = x'.val
    have h₁ := congrArg Subtype.val (e.apply_symm_apply ⟨x'.val, hsub x'⟩)
    rw [show e.symm ⟨x'.val, hsub x'⟩ = ((e.symm ⟨x'.val, hsub x'⟩).1, (e.symm ⟨x'.val, hsub x'⟩).2)
      from rfl, he, hfst] at h₁
    exact h₁
  have hιc : Continuous ι :=
    (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have hκc : Continuous κ :=
    continuous_snd.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  let e' : (V ⧸ Λ) ≃ₜ ((affineProjection P D) ⁻¹' {Quotient.mk _ b}) :=
    { toFun := ι
      invFun := κ
      left_inv := hl
      right_inv := hr
      continuous_toFun := hιc
      continuous_invFun := hκc }
  exact ⟨e', fun x => rfl⟩

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF
variable [baseFree : IsCancelSMul G B] [baseProper : ProperlyDiscontinuousSMul G B]
include baseFree baseProper

/-- The projection of the orbit space of the torus family to the orbit space of the base is a
proper holomorphic submersion. -/
theorem proper_affine_descent :
    Hol (affineQuotientAtlas P D).charts (baseQuotientAtlas P D).charts (affineProjection P D) ∧
    Submersive (affineQuotientAtlas P D).charts (baseQuotientAtlas P D).charts (affineProjection P D) ∧
    IsProperMap (affineProjection P D) := by
  letI := affineTorusAction P D
  obtain ⟨p, hp, hps, hpq, -⟩ := free_base_projection_descent P D
    (Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ)))) (total_isQuotientCoveringMap P D)
    (Quotient.mk (MulAction.orbitRel G B)) (base_isQuotientCoveringMap a)
  have hpeq : p = affineProjection P D := funext fun x => by
    induction x using Quotient.inductionOn with
    | h y => exact hpq y.1 y.2
  subst hpeq
  refine ⟨hp, hps, ?_⟩
  haveI := (lattice_compactSpace Λ)
  have hfc : Continuous (affineProjection P D) :=
    Continuous.quotient_lift (continuous_quotient_mk'.comp continuous_fst) _
  choose S hbS hS using fun b : B => exists_slice (G := G) a b
  have hSopen : ∀ b, IsOpen ((Quotient.mk (MulAction.orbitRel G B)) '' (S b : Set B)) := fun b =>
    (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := B)).isOpenMap _ (S b).2
  let U : B → TopologicalSpace.Opens (MulAction.orbitRel.Quotient G B) := fun b =>
    ⟨(Quotient.mk (MulAction.orbitRel G B)) '' (S b : Set B), hSopen b⟩
  have hU : TopologicalSpace.IsOpenCover U := by
    refine TopologicalSpace.IsOpenCover.of_sets hSopen ?_
    refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨y.out, y.out, hbS y.out, ?_⟩
    exact Quotient.out_eq y
  have htriv : ∀ b, ∃ h : (affineProjection P D ⁻¹' (U b : Set (MulAction.orbitRel.Quotient G B))) ≃ₜ
      ((U b) × (V ⧸ Λ)), ∀ x, ((h x).1 : MulAction.orbitRel.Quotient G B) =
        affineProjection P D x.val := by
    intro b
    obtain ⟨e, he⟩ := affine_slice_aux P D (S b) (hS b)
    have hemb := slice_isOpenEmbedding (G := G) (S b) (hS b)
    have hrange : range (fun u : S b => Quotient.mk (MulAction.orbitRel G B) u.val) =
        ((U b : Set (MulAction.orbitRel.Quotient G B))) := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u.val, u.2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨⟨u, hu⟩, rfl⟩
    let σ : S b ≃ₜ U b := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
    let ρ : (affineProjection P D ⁻¹' (U b : Set (MulAction.orbitRel.Quotient G B))) ≃ₜ
        {x : AffineOrbit P D | affineProjection P D x ∈
          (Quotient.mk (MulAction.orbitRel G B)) '' (S b : Set B)} :=
      Homeomorph.setCongr rfl
    refine ⟨ρ.trans (e.symm.trans (σ.prodCongr (Homeomorph.refl _))), fun x => ?_⟩
    show (Quotient.mk (MulAction.orbitRel G B) ((e.symm (ρ x)).1 : B)) = affineProjection P D x.val
    have h₁ := he (e.symm (ρ x)).1 (e.symm (ρ x)).2
    rw [show (((e.symm (ρ x)).1, (e.symm (ρ x)).2) : S b × (V ⧸ Λ)) = e.symm (ρ x) from rfl,
      e.apply_symm_apply] at h₁
    have h₂ : (ρ x).val = x.val := rfl
    rw [← h₂, h₁]
    rfl
  choose h hbase using htriv
  exact DiagonalQuotient.proper_of_localTrivializations (affineProjection P D) hfc U hU h hbase

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF

omit [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] in
theorem affineAction_snd_one (D : AffineTorusData P (G := G) Λ) (b : B) (x : V ⧸ Λ) :
    latticeLinearMap Λ (D.linear 1).toContinuousLinearMap (fun y hy => (D.lattice 1 y).mp hy) x +
      D.shift 1 b = x := by
  letI := affineTorusAction P D
  exact congrArg Prod.snd (one_smul G (b, x))

omit [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] in
theorem affineAction_snd_mul (D : AffineTorusData P (G := G) Λ) (g h : G) (b : B) (x : V ⧸ Λ) :
    latticeLinearMap Λ (D.linear (g * h)).toContinuousLinearMap
        (fun y hy => (D.lattice (g * h) y).mp hy) x + D.shift (g * h) b =
      latticeLinearMap Λ (D.linear g).toContinuousLinearMap (fun y hy => (D.lattice g y).mp hy)
        (latticeLinearMap Λ (D.linear h).toContinuousLinearMap (fun y hy => (D.lattice h y).mp hy) x +
          D.shift h b) + D.shift g (h • b) := by
  letI := affineTorusAction P D
  exact congrArg Prod.snd (mul_smul g h (b, x))

/-- The diagonal action of two affine torus data on `B × ((V ⧸ Λ) × (V ⧸ Λ))`. -/
@[instance_reducible]
def pairTorusAction (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    MulAction G (B × ((V ⧸ Λ) × (V ⧸ Λ))) where
  smul g p := (g • p.1,
    (latticeLinearMap Λ (D₁.linear g).toContinuousLinearMap (fun x hx => (D₁.lattice g x).mp hx)
      p.2.1 + D₁.shift g p.1,
     latticeLinearMap Λ (D₂.linear g).toContinuousLinearMap (fun x hx => (D₂.lattice g x).mp hx)
      p.2.2 + D₂.shift g p.1))
  one_smul p := Prod.ext (one_smul G p.1)
    (Prod.ext (affineAction_snd_one P D₁ p.1 p.2.1) (affineAction_snd_one P D₂ p.1 p.2.2))
  mul_smul g h p := Prod.ext (mul_smul g h p.1)
    (Prod.ext (affineAction_snd_mul P D₁ g h p.1 p.2.1) (affineAction_snd_mul P D₂ g h p.1 p.2.2))

/-- The doubled linear part is covariant for the doubled family. -/
theorem pair_covariant (D₁ D₂ : AffineTorusData P (G := G) Λ) (g : G) :
    Covariant P.pair P.pair (fun b => g • b)
      ((D₁.linear g).toContinuousLinearMap.prodMap (D₂.linear g).toContinuousLinearMap) := by
  rintro b _ ⟨w, hw, rfl⟩
  have h₁ := D₁.covariance g b (Submodule.mem_map_of_mem (Submodule.mem_prod.1 hw).1)
  have h₂ := D₂.covariance g b (Submodule.mem_map_of_mem (Submodule.mem_prod.1 hw).2)
  exact Submodule.mem_prod.2 ⟨h₁, h₂⟩

/-- Two local affine lifts give a local affine lift for the doubled family. -/
theorem pair_affineSectionOn (h : B → B) (hh : Hol a.charts a.charts h) (t₁ t₂ : B → V)
    (U : Set B) (hU : IsOpen U) (ht₁ : AffineSectionOn P h t₁ U) (ht₂ : AffineSectionOn P h t₂ U) :
    ∀ Q₂ : QuotientFrame P.pair, HolOn a.charts (inferInstance : ChartedSpace (F × F) (F × F))
      (fun b => Q₂.matrix (h b) (R.pair.embed (t₁ b, t₂ b))) (U ∩ h ⁻¹' Q₂.domain) := by
  intro Q₂
  let _i := a.charts
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 h := hh
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F × F) 1 _ _
  refine contMDiffOn_of_locally_contMDiffOn fun b₀ hb₀ => ?_
  let Q := frameAt P (h b₀)
  obtain ⟨C, hC, hCb⟩ := frameChange_holomorphic P.pair Q.pair Q₂
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F × F →L[ℂ] F × F) 1 C
      ((Q.pair.domain : Set B) ∩ Q₂.domain) := hC
  have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun b => Q.matrix (h b) (R.embed (t₁ b)))
      (U ∩ h ⁻¹' Q.domain) := ht₁ Q
  have h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun b => Q.matrix (h b) (R.embed (t₂ b)))
      (U ∩ h ⁻¹' Q.domain) := ht₂ Q
  refine ⟨h ⁻¹' ((Q.domain : Set B) ∩ Q₂.domain),
    (Q.domain.2.inter Q₂.domain.2).preimage hh'.continuous,
    ⟨mem_frameAt_domain P (h b₀), hb₀.2⟩, ?_⟩
  refine ((hC'.comp hh'.contMDiffOn (fun b hb => hb.2)).clm_apply
    ((h₁.prodMk_space h₂).mono fun b hb => ⟨hb.1.1, hb.2.1⟩)).congr fun b hb => ?_
  show Q₂.matrix (h b) (R.pair.embed (t₁ b, t₂ b)) =
    C (h b) (Q.matrix (h b) (R.embed (t₁ b)), Q.matrix (h b) (R.embed (t₂ b)))
  rw [hCb (h b) hb.2]
  exact (frameChange_apply P.pair Q.pair Q₂ (h b) hb.2 _).symm

/-- The diagonal action of two affine torus data is by holomorphic maps of the doubled torus
family. -/
theorem pairTorusAction_holomorphic (D₁ D₂ : AffineTorusData P (G := G) Λ) (g : G) :
    letI := pairTorusAction P D₁ D₂
    Hol (torusPairAtlas P Λ).charts (torusPairAtlas P Λ).charts
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => g • p) := by
  letI := pairTorusAction P D₁ D₂
  intro y₀
  obtain ⟨U₁, hbU₁, t₁, ht₁, hl₁⟩ := D₁.local_lifts g y₀.1
  obtain ⟨U₂, hbU₂, t₂, ht₂, hl₂⟩ := D₂.local_lifts g y₀.1
  let U : Set B := (U₁ : Set B) ∩ U₂
  have hUo : IsOpen U := U₁.2.inter U₂.2
  let _i := a.charts
  have ht₁' : AffineSectionOn P (fun b => g • b) t₁ U := fun Q =>
    (ht₁ Q).mono fun b hb => ⟨hb.1.1, hb.2⟩
  have ht₂' : AffineSectionOn P (fun b => g • b) t₂ U := fun Q =>
    (ht₂ Q).mono fun b hb => ⟨hb.1.2, hb.2⟩
  have _j := a.manifold
  let _c := (vectorAtlas P.pair).charts
  have _jc := (vectorAtlas P.pair).manifold
  letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
  let _t := (torusPairAtlas P Λ).charts
  have hcov : Hol (vectorAtlas P.pair).charts (torusPairAtlas P Λ).charts
      (fun p : B × (V × V) => (p.1, (Λ.mkQ p.2.1, Λ.mkQ p.2.2))) :=
    (quotient_locally_biholomorphic (vectorAtlas P.pair) (latticePair_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P.pair _).1)).1
  have hO : IsOpen (U ×ˢ (univ : Set ((V ⧸ Λ) × (V ⧸ Λ)))) := hUo.prod isOpen_univ
  have hOn : ContMDiffOn 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × (F × F)) 1
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => g • p) (U ×ˢ (univ : Set ((V ⧸ Λ) × (V ⧸ Λ)))) := by
    refine (ComplexManifold.holomorphic_quotient_on_iff (latticePair_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P.pair _).1) _ hO _).2 ?_
    intro p hp
    have hp₁ : p.1 ∈ U := hp.1
    have hF := affine_contMDiffAt P.pair P.pair (fun b => g • b) (D₁.base_hol g)
      ((D₁.linear g).toContinuousLinearMap.prodMap (D₂.linear g).toContinuousLinearMap)
      (pair_covariant P D₁ D₂ g) (fun b => (t₁ b, t₂ b)) U hUo
      (pair_affineSectionOn P (fun b => g • b) (D₁.base_hol g) t₁ t₂ U hUo ht₁' ht₂') p hp₁
    have hcomp : ContMDiffAt 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × (F × F)) 1
        ((fun q : B × (V × V) => (q.1, (Λ.mkQ q.2.1, Λ.mkQ q.2.2))) ∘
          fun q : B × (V × V) => (g • q.1,
            ((D₁.linear g).toContinuousLinearMap.prodMap (D₂.linear g).toContinuousLinearMap) q.2 +
              (t₁ q.1, t₂ q.1))) p :=
      (hcov _).comp p hF
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hUo.prod isOpen_univ |>.mem_nhds (show p ∈ U ×ˢ (univ : Set (V × V))
      from ⟨hp₁, trivial⟩)] with q hq
    show (g • q.1, (Λ.mkQ (D₁.linear g q.2.1) + D₁.shift g q.1,
        Λ.mkQ (D₂.linear g q.2.2) + D₂.shift g q.1)) =
      (g • q.1, (Λ.mkQ (D₁.linear g q.2.1 + t₁ q.1), Λ.mkQ (D₂.linear g q.2.2 + t₂ q.1)))
    rw [← hl₁ q.1 hq.1.1, ← hl₂ q.1 hq.1.2, map_add, map_add]
  exact hOn.contMDiffAt (hO.mem_nhds ⟨⟨hbU₁, hbU₂⟩, trivial⟩)

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF
variable [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]

/-- The orbit projection of the doubled torus family is a quotient covering. -/
theorem pair_isQuotientCoveringMap (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    letI := pairTorusAction P D₁ D₂
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G (B × ((V ⧸ Λ) × (V ⧸ Λ))))) G := by
  letI := pairTorusAction P D₁ D₂
  haveI := base_locallyCompact a
  obtain ⟨h₁, h₂⟩ := torus_t2_locallyCompact Λ
  haveI : ContinuousConstSMul G (B × ((V ⧸ Λ) × (V ⧸ Λ))) := ⟨fun g => by
    have h := pairTorusAction_holomorphic P D₁ D₂ g
    let _t := (torusPairAtlas P Λ).charts
    exact (h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × (F × F)) 1 _).continuous⟩
  haveI : IsCancelSMul G (B × ((V ⧸ Λ) × (V ⧸ Λ))) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun g y hgy =>
      IsCancelSMul.right_cancel g 1 y.1 (by
        have h := congrArg Prod.fst hgy
        rw [one_smul]
        exact h)
  haveI : ProperlyDiscontinuousSMul G (B × ((V ⧸ Λ) × (V ⧸ Λ))) := ⟨fun {K L} hK hL => by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hK.image continuous_fst) (hL.image continuous_fst)).subset ?_
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    exact ⟨g • y.1, ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩, ⟨g • y, hgy, rfl⟩⟩⟩
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit space of the doubled torus family is the fibre product of the two orbit spaces. -/
theorem pairOrbit_homeomorph (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    ∃ Φ : (letI := pairTorusAction P D₁ D₂
        MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ)))) ≃ₜ
      {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
        affineProjection P D₁ p.1 = affineProjection P D₂ p.2},
      ∀ b x y, (Φ (letI := pairTorusAction P D₁ D₂; Quotient.mk _ (b, (x, y)))).val =
        (affineOrbitMk P D₁ b x, affineOrbitMk P D₂ b y) := by
  classical
  letI := pairTorusAction P D₁ D₂
  let Φ₀ : MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ))) →
      {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
        affineProjection P D₁ p.1 = affineProjection P D₂ p.2} :=
    Quotient.lift (fun y => ⟨(affineOrbitMk P D₁ y.1 y.2.1, affineOrbitMk P D₂ y.1 y.2.2), rfl⟩)
      fun y y' h => by
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        refine Subtype.ext (Prod.ext ?_ ?_)
        · letI := affineTorusAction P D₁
          exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
        · letI := affineTorusAction P D₂
          exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  have hinj : Function.Injective Φ₀ := by
    intro x x'
    induction x using Quotient.inductionOn with
    | h y =>
    induction x' using Quotient.inductionOn with
    | h y' =>
    intro hxx
    have h₁ : affineOrbitMk P D₁ y.1 y.2.1 = affineOrbitMk P D₁ y'.1 y'.2.1 :=
      congrArg (fun p => p.val.1) hxx
    have h₂ : affineOrbitMk P D₂ y.1 y.2.2 = affineOrbitMk P D₂ y'.1 y'.2.2 :=
      congrArg (fun p => p.val.2) hxx
    obtain ⟨g, hg⟩ : ∃ g : G, (letI := affineTorusAction P D₁; g • ((y'.1, y'.2.1) : B × (V ⧸ Λ))) =
        (y.1, y.2.1) := by
      letI := affineTorusAction P D₁
      exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₁))
    obtain ⟨g', hg'⟩ : ∃ g : G, (letI := affineTorusAction P D₂; g • ((y'.1, y'.2.2) : B × (V ⧸ Λ))) =
        (y.1, y.2.2) := by
      letI := affineTorusAction P D₂
      exact MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₂))
    have hgg : g' = g := by
      have e₁ : g • y'.1 = y.1 := congrArg Prod.fst hg
      have e₂ : g' • y'.1 = y.1 := congrArg Prod.fst hg'
      exact IsCancelSMul.right_cancel g' g y'.1 (e₂.trans e₁.symm)
    subst hgg
    refine Quotient.sound (MulAction.orbitRel_apply.2 ⟨g', ?_⟩)
    show g' • y' = y
    have c₁ := congrArg Prod.fst hg
    have c₂ := congrArg Prod.snd hg
    have c₃ := congrArg Prod.snd hg'
    exact Prod.ext c₁ (Prod.ext c₂ c₃)
  have hsurj : Function.Surjective Φ₀ := by
    rintro ⟨⟨o₁, o₂⟩, ho⟩
    induction o₁ using Quotient.inductionOn with
    | h z₁ =>
    induction o₂ using Quotient.inductionOn with
    | h z₂ =>
    have hπ : Quotient.mk (MulAction.orbitRel G B) z₁.1 = Quotient.mk _ z₂.1 := ho
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hπ))
    refine ⟨Quotient.mk _ (z₁.1, (z₁.2, (letI := affineTorusAction P D₂; g • z₂).2)), ?_⟩
    refine Subtype.ext (Prod.ext rfl ?_)
    show affineOrbitMk P D₂ z₁.1 (letI := affineTorusAction P D₂; g • z₂).2 = Quotient.mk _ z₂
    letI := affineTorusAction P D₂
    have hfst : (g • z₂).1 = z₁.1 := by rw [affineTorusAction_fst]; exact hg
    show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (z₁.1, (g • z₂).2) = Quotient.mk _ z₂
    rw [show ((z₁.1, (g • z₂).2) : B × (V ⧸ Λ)) = g • z₂ from Prod.ext hfst.symm rfl]
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  have hcont : Continuous Φ₀ := by
    refine Continuous.quotient_lift (Continuous.subtype_mk ?_ _) _
    exact (continuous_quotient_mk'.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_quotient_mk'.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  let Ψ := Equiv.ofBijective Φ₀ ⟨hinj, hsurj⟩
  have hinvc : Continuous Ψ.symm := by
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨y₀, hy₀⟩ := hsurj p₀
    induction y₀ using Quotient.inductionOn with
    | h y₀ =>
    obtain ⟨U, hbU, hU⟩ := exists_slice (G := G) a y₀.1
    obtain ⟨e₁, he₁⟩ := affine_slice_aux P D₁ U hU
    obtain ⟨e₂, he₂⟩ := affine_slice_aux P D₂ U hU
    let N : Set {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
        affineProjection P D₁ p.1 = affineProjection P D₂ p.2} :=
      {p | affineProjection P D₁ p.val.1 ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U}
    have hNo : IsOpen N := by
      have hregion : IsOpen ((Quotient.mk (MulAction.orbitRel G B)) '' (U : Set B)) :=
        (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := B)).isOpenMap _ U.2
      exact hregion.preimage ((affineProjection_continuous P D₁).comp
        (continuous_fst.comp continuous_subtype_val))
    have hp₀N : p₀ ∈ N := by
      rw [← hy₀]
      exact ⟨y₀.1, hbU, rfl⟩
    have hN₂ : ∀ p ∈ N, affineProjection P D₂ p.val.2 ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U :=
      fun p hp => p.2 ▸ hp
    let κ : {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
        affineProjection P D₁ p.1 = affineProjection P D₂ p.2} →
        MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ))) := fun p =>
      if hp : p ∈ N then Quotient.mk _ ((e₁.symm ⟨p.val.1, hp⟩).1.val,
        ((e₁.symm ⟨p.val.1, hp⟩).2, (e₂.symm ⟨p.val.2, hN₂ p hp⟩).2)) else Quotient.mk _ y₀
    have hκ : ∀ p ∈ N, Ψ.symm p = κ p := by
      intro p hp
      rw [Equiv.symm_apply_eq]
      simp only [κ, dif_pos hp]
      apply Subtype.ext
      set q₁ := e₁.symm ⟨p.val.1, hp⟩
      set q₂ := e₂.symm ⟨p.val.2, hN₂ p hp⟩
      have hq₁ : affineOrbitMk P D₁ q₁.1.val q₁.2 = p.val.1 := by
        rw [← he₁, show ((q₁.1, q₁.2) : U × (V ⧸ Λ)) = q₁ from rfl, e₁.apply_symm_apply]
      have hq₂ : affineOrbitMk P D₂ q₂.1.val q₂.2 = p.val.2 := by
        rw [← he₂, show ((q₂.1, q₂.2) : U × (V ⧸ Λ)) = q₂ from rfl, e₂.apply_symm_apply]
      have hsame : q₂.1 = q₁.1 := by
        have h₁ : Quotient.mk (MulAction.orbitRel G B) q₁.1.val =
            Quotient.mk (MulAction.orbitRel G B) q₂.1.val := by
          have := congrArg (affineProjection P D₁) hq₁
          rw [p.2, ← hq₂] at this
          exact this
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₁))
        have hg1 := slice_injOn (U : Set B) hU q₂.1.2 q₁.1.2 hg
        rw [hg1, one_smul] at hg
        exact Subtype.ext hg
      show p.val = (affineOrbitMk P D₁ q₁.1.val q₁.2, affineOrbitMk P D₂ q₁.1.val q₂.2)
      have hq₂' : affineOrbitMk P D₂ q₁.1.val q₂.2 = p.val.2 := by rw [← hsame]; exact hq₂
      rw [hq₁, hq₂']
    have hκc : ContinuousAt κ p₀ := by
      have hNn : N ∈ 𝓝 p₀ := hNo.mem_nhds hp₀N
      have hform : ContinuousOn (fun p : {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
          affineProjection P D₁ p.1 = affineProjection P D₂ p.2} => κ p) N := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hf : Continuous (fun p : N => Quotient.mk (MulAction.orbitRel G
            (B × ((V ⧸ Λ) × (V ⧸ Λ)))) ((e₁.symm ⟨p.val.val.1, p.2⟩).1.val,
              ((e₁.symm ⟨p.val.val.1, p.2⟩).2, (e₂.symm ⟨p.val.val.2, hN₂ p.val p.2⟩).2))) := by
          refine continuous_quotient_mk'.comp (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_))
          · exact continuous_subtype_val.comp (continuous_fst.comp (e₁.symm.continuous.comp
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)))
          · exact continuous_snd.comp (e₁.symm.continuous.comp
              ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
          · exact continuous_snd.comp (e₂.symm.continuous.comp
              ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))
        refine hf.congr fun p => ?_
        rw [show N.domRestrict (fun p => κ p) p = κ p.val from rfl]
        simp only [κ, dif_pos p.2]
      exact hform.continuousAt hNn
    exact (hκc.congr (Filter.eventuallyEq_of_mem (hNo.mem_nhds hp₀N) fun p hp => (hκ p hp).symm))
  exact ⟨{ toEquiv := Ψ, continuous_toFun := hcont, continuous_invFun := hinvc },
    fun b x y => rfl⟩

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF
variable [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]

/-- The chosen identification of the orbit space of the doubled family with the fibre product. -/
def pairOrbitHomeomorph (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    (letI := pairTorusAction P D₁ D₂; MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ)))) ≃ₜ
    {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
      affineProjection P D₁ p.1 = affineProjection P D₂ p.2} :=
  Classical.choose (pairOrbit_homeomorph P D₁ D₂)

theorem pairOrbitHomeomorph_mk (D₁ D₂ : AffineTorusData P (G := G) Λ) (b : B) (x y : V ⧸ Λ) :
    (pairOrbitHomeomorph P D₁ D₂ (letI := pairTorusAction P D₁ D₂; Quotient.mk _ (b, (x, y)))).val =
      (affineOrbitMk P D₁ b x, affineOrbitMk P D₂ b y) :=
  Classical.choose_spec (pairOrbit_homeomorph P D₁ D₂) b x y

/-- The complex structure of the orbit space of the doubled family. -/
def pairQuotientAtlas (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    Atlas (E × (F × F)) (letI := pairTorusAction P D₁ D₂;
      MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ)))) :=
  letI := pairTorusAction P D₁ D₂
  quotientAtlas (torusPairAtlas P Λ) (pair_isQuotientCoveringMap P D₁ D₂)
    (pairTorusAction_holomorphic P D₁ D₂)

/-- The complex structure of the fibre product of two orbit spaces, transported from the orbit
space of the doubled family. -/
def pairsAtlas (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    Atlas (E × (F × F)) {p : AffineOrbit P D₁ × AffineOrbit P D₂ //
      affineProjection P D₁ p.1 = affineProjection P D₂ p.2} :=
  letI := (pairQuotientAtlas P D₁ D₂).charts
  haveI := (pairQuotientAtlas P D₁ D₂).manifold
  { charts := ManifoldAtlasTransport.chartedSpace (H := E × (F × F)) (pairOrbitHomeomorph P D₁ D₂)
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, E × (F × F)) 1
      (pairOrbitHomeomorph P D₁ D₂) }

/-- The inverse of the identification of the fibre product is holomorphic. -/
theorem pairOrbitHomeomorph_symm_hol (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    Hol (pairsAtlas P D₁ D₂).charts (pairQuotientAtlas P D₁ D₂).charts
      (pairOrbitHomeomorph P D₁ D₂).symm := by
  let _q := (pairQuotientAtlas P D₁ D₂).charts
  have _j := (pairQuotientAtlas P D₁ D₂).manifold
  let _n := ManifoldAtlasTransport.chartedSpace (H := E × (F × F)) (pairOrbitHomeomorph P D₁ D₂)
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E × (F × F))
    (pairOrbitHomeomorph P D₁ D₂)
  have hfun : ((pairOrbitHomeomorph P D₁ D₂).symm : _ → _) = e.symm := by
    funext x
    rw [← Diffeomorph.coe_toHomeomorph_symm, he]
  rw [hfun]
  exact e.symm.contMDiff

/-- The fst projection of the fibre product of two orbit spaces is holomorphic: it lifts to
the projection `(b, (x, y)) ↦ (b, x)` of the doubled torus family,
an affine map with constant section. -/
theorem pairsAtlas_fst_hol (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    Hol (pairsAtlas P D₁ D₂).charts (affineQuotientAtlas P D₁).charts (fun p => p.val.1) := by
  -- the projection of the doubled period structure
  have hid : Hol a.charts a.charts (id : B → B) := by
    let _i := a.charts
    exact contMDiff_id
  have hcov : Covariant P.pair P id (ContinuousLinearMap.fst ℝ V V) := by
    rintro b w ⟨u, hu, rfl⟩
    have hu' : u.1 ∈ P.plane b := hu.1
    show complexify R.pair R (ContinuousLinearMap.fst ℝ V V) u ∈ P.plane b
    rw [complexify_apply]
    exact (R.decompose u.1).symm ▸ hu'
  have hv : Hol (vectorAtlas P.pair).charts (vectorAtlas P).charts
      (fun p : B × (V × V) => (p.1, p.2.1)) := by
    have h := (affine_hol_iff P.pair P id hid (ContinuousLinearMap.fst ℝ V V) hcov (fun _ => 0)).2
      (affineSection_constant (V := V) (W := W) (F := F) P id hid 0)
    simpa using h
  -- descended to the torus families
  have ht : Hol (torusPairAtlas P Λ).charts (torusAtlas P Λ).charts
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.1)) := by
    letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
    refine (quotient_hol_iff (vectorAtlas P.pair) (latticePair_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P.pair _).1) (torusAtlas P Λ) _).2 ?_
    have hcv := torus_cover_holomorphic P Λ
    let _c₂ := (vectorAtlas P.pair).charts
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun p : B × (V × V) => (p.1, p.2.1))) :=
      hcv.comp hv
    exact h
  -- descended to the orbit spaces
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D₁).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D₁ y.1 y.2) :=
    (letI := affineTorusAction P D₁; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D₁) (affineTorusAction_holomorphic P D₁)).1)
  have hg : Hol (pairQuotientAtlas P D₁ D₂).charts (affineQuotientAtlas P D₁).charts
      (fun z => (pairOrbitHomeomorph P D₁ D₂ z).val.1) := by
    letI := pairTorusAction P D₁ D₂
    refine (quotient_hol_iff (torusPairAtlas P Λ) (pair_isQuotientCoveringMap P D₁ D₂)
      (pairTorusAction_holomorphic P D₁ D₂) (affineQuotientAtlas P D₁) _).2 ?_
    let _t₂ := (torusPairAtlas P Λ).charts
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P D₁).charts
    have h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
        ((fun y : B × (V ⧸ Λ) => affineOrbitMk P D₁ y.1 y.2) ∘
          (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.1))) :=
      ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq ht
    show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1 _
    convert h using 1
    funext y
    exact congrArg Prod.fst (pairOrbitHomeomorph_mk P D₁ D₂ y.1 y.2.1 y.2.2)
  have h₁ := pairOrbitHomeomorph_symm_hol P D₁ D₂
  let _p := (pairsAtlas P D₁ D₂).charts
  let _q := (pairQuotientAtlas P D₁ D₂).charts
  let _o := (affineQuotientAtlas P D₁).charts
  have h := ContMDiff.comp (I' := 𝓘(ℂ, E × (F × F))) hg h₁
  show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1 _
  convert h using 1
  funext p
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]

/-- The snd projection of the fibre product of two orbit spaces is holomorphic: it lifts to
the projection `(b, (x, y)) ↦ (b, y)` of the doubled torus family, an affine map with constant
section. -/
theorem pairsAtlas_snd_hol (D₁ D₂ : AffineTorusData P (G := G) Λ) :
    Hol (pairsAtlas P D₁ D₂).charts (affineQuotientAtlas P D₂).charts (fun p => p.val.2) := by
  -- the projection of the doubled period structure
  have hid : Hol a.charts a.charts (id : B → B) := by
    let _i := a.charts
    exact contMDiff_id
  have hcov : Covariant P.pair P id (ContinuousLinearMap.snd ℝ V V) := by
    rintro b w ⟨u, hu, rfl⟩
    have hu' : u.2 ∈ P.plane b := hu.2
    show complexify R.pair R (ContinuousLinearMap.snd ℝ V V) u ∈ P.plane b
    rw [complexify_apply]
    exact (R.decompose u.2).symm ▸ hu'
  have hv : Hol (vectorAtlas P.pair).charts (vectorAtlas P).charts
      (fun p : B × (V × V) => (p.1, p.2.2)) := by
    have h := (affine_hol_iff P.pair P id hid (ContinuousLinearMap.snd ℝ V V) hcov (fun _ => 0)).2
      (affineSection_constant (V := V) (W := W) (F := F) P id hid 0)
    simpa using h
  -- descended to the torus families
  have ht : Hol (torusPairAtlas P Λ).charts (torusAtlas P Λ).charts
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.2)) := by
    letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
    refine (quotient_hol_iff (vectorAtlas P.pair) (latticePair_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P.pair _).1) (torusAtlas P Λ) _).2 ?_
    have hcv := torus_cover_holomorphic P Λ
    let _c₂ := (vectorAtlas P.pair).charts
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun p : B × (V × V) => (p.1, p.2.2))) :=
      hcv.comp hv
    exact h
  -- descended to the orbit spaces
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D₂).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D₂ y.1 y.2) :=
    (letI := affineTorusAction P D₂; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D₂) (affineTorusAction_holomorphic P D₂)).1)
  have hg : Hol (pairQuotientAtlas P D₁ D₂).charts (affineQuotientAtlas P D₂).charts
      (fun z => (pairOrbitHomeomorph P D₁ D₂ z).val.2) := by
    letI := pairTorusAction P D₁ D₂
    refine (quotient_hol_iff (torusPairAtlas P Λ) (pair_isQuotientCoveringMap P D₁ D₂)
      (pairTorusAction_holomorphic P D₁ D₂) (affineQuotientAtlas P D₂) _).2 ?_
    let _t₂ := (torusPairAtlas P Λ).charts
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P D₂).charts
    have h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
        ((fun y : B × (V ⧸ Λ) => affineOrbitMk P D₂ y.1 y.2) ∘
          (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.2))) :=
      ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq ht
    show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1 _
    convert h using 1
    funext y
    exact congrArg Prod.snd (pairOrbitHomeomorph_mk P D₁ D₂ y.1 y.2.1 y.2.2)
  have h₁ := pairOrbitHomeomorph_symm_hol P D₁ D₂
  let _p := (pairsAtlas P D₁ D₂).charts
  let _q := (pairQuotientAtlas P D₁ D₂).charts
  let _o := (affineQuotientAtlas P D₂).charts
  have h := ContMDiff.comp (I' := 𝓘(ℂ, E × (F × F))) hg h₁
  show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1 _
  convert h using 1
  funext p
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]

omit [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] in
/-- Two points of the orbit space over the same base point agree exactly when their fibre
coordinates agree. -/
theorem affineOrbitMk_inj (D : AffineTorusData P (G := G) Λ) [IsCancelSMul G B] (b : B)
    {u v : V ⧸ Λ} (h : affineOrbitMk P D b u = affineOrbitMk P D b v) : u = v := by
  letI := affineTorusAction P D
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h))
  have hgb : g • b = b := congrArg Prod.fst hg
  have hg1 : g = 1 := IsCancelSMul.right_cancel g 1 b (by rw [hgb, one_smul])
  subst hg1
  rw [one_smul] at hg
  exact (congrArg Prod.snd hg).symm

omit [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] in
/-- A point of the orbit space over the orbit of `b` has a representative over `b`. -/
theorem affineOrbit_rep (D : AffineTorusData P (G := G) Λ) (b : B) (x : AffineOrbit P D)
    (hx : affineProjection P D x = Quotient.mk _ b) : ∃ u, x = affineOrbitMk P D b u := by
  letI := affineTorusAction P D
  induction x using Quotient.inductionOn with
  | h z =>
  have hπ : Quotient.mk (MulAction.orbitRel G B) z.1 = Quotient.mk _ b := hx
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hπ))
  refine ⟨(g⁻¹ • z).2, ?_⟩
  have hfst : (g⁻¹ • z).1 = b := by rw [affineTorusAction_fst, ← hg, inv_smul_smul]
  show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) z =
    Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (b, (g⁻¹ • z).2)
  rw [show ((b, (g⁻¹ • z).2) : B × (V ⧸ Λ)) = g⁻¹ • z from Prod.ext hfst.symm rfl]
  exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, by
    show g • g⁻¹ • z = z
    rw [smul_inv_smul]⟩)

variable (D : AffineTorusData P (G := G) Λ)

/-- The fibrewise sum of the orbit spaces of a linear and an affine data with the same linear
parts. -/
def pairSum (D : AffineTorusData P (G := G) Λ) :
    (letI := pairTorusAction P (linearTorusData P D) D;
      MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ)))) → AffineOrbit P D :=
  letI := pairTorusAction P (linearTorusData P D) D
  Quotient.lift (fun y => affineOrbitMk P D y.1 (y.2.1 + y.2.2)) fun y y' h => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    letI := affineTorusAction P D
    show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • y'.1,
      (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2.1 + 0) +
        (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2.2 + D.shift g y'.1)) =
      Quotient.mk _ (y'.1, y'.2.1 + y'.2.2)
    have : ((g • y'.1, (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
        (fun x hx => (D.lattice g x).mp hx) y'.2.1 + 0) +
        (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
          (fun x hx => (D.lattice g x).mp hx) y'.2.2 + D.shift g y'.1)) : B × (V ⧸ Λ)) =
        g • (y'.1, y'.2.1 + y'.2.2) := by
      refine Prod.ext rfl ?_
      show _ = latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (y'.2.1 + y'.2.2) +
        D.shift g y'.1
      rw [map_add, add_zero, add_assoc]
    rw [this]
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

/-- The fibrewise sum is holomorphic. -/
theorem pairSum_hol :
    Hol (pairQuotientAtlas P (linearTorusData P D) D).charts (affineQuotientAtlas P D).charts
      (pairSum P D) := by
  letI := pairTorusAction P (linearTorusData P D) D
  letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
  refine (quotient_hol_iff (torusPairAtlas P Λ) (pair_isQuotientCoveringMap P (linearTorusData P D) D)
    (pairTorusAction_holomorphic P (linearTorusData P D) D) (affineQuotientAtlas P D) _).2 ?_
  have hsum := (torus_operations P Λ).2.2
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) :=
    (letI := affineTorusAction P D; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D) (affineTorusAction_holomorphic P D)).1)
  let _t₂ := (torusPairAtlas P Λ).charts
  let _t := (torusAtlas P Λ).charts
  let _o := (affineQuotientAtlas P D).charts
  show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
    ((fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) ∘
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.1 + p.2.2)))
  exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq hsum

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF
variable [baseFree : IsCancelSMul G B] [baseProper : ProperlyDiscontinuousSMul G B]
include baseFree baseProper

/-- Pairs of points of the descended linear and affine families over the same base point. -/
def TorsorPairs : Type (max uB uV) :=
  {p : AffineOrbit P (linearTorusData P D) × AffineOrbit P D //
    affineProjection P (linearTorusData P D) p.1 = affineProjection P D p.2}

instance torsorPairsTopology : TopologicalSpace (TorsorPairs P D) :=
  inferInstanceAs (TopologicalSpace {p : AffineOrbit P (linearTorusData P D) × AffineOrbit P D //
    affineProjection P (linearTorusData P D) p.1 = affineProjection P D p.2})

/-- The complex structure of the fibre product of the descended linear and affine families. -/
def torsorPairsAtlas (D : AffineTorusData P (G := G) Λ) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] : Atlas (E × (F × F)) (TorsorPairs P D) :=
  pairsAtlas P (linearTorusData P D) D

/-- The action of the descended linear family on the descended affine family. -/
def torsorAction (D : AffineTorusData P (G := G) Λ) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] : TorsorPairs P D → AffineOrbit P D :=
  fun p => pairSum P D ((pairOrbitHomeomorph P (linearTorusData P D) D).symm p)

theorem torsorAction_mk (b : B) (x y : V ⧸ Λ)
    (he : affineProjection P (linearTorusData P D) (affineOrbitMk P (linearTorusData P D) b x) =
      affineProjection P D (affineOrbitMk P D b y)) :
    torsorAction P D ⟨(affineOrbitMk P (linearTorusData P D) b x, affineOrbitMk P D b y),he⟩ =
      affineOrbitMk P D b (x+y) := by
  have h : (pairOrbitHomeomorph P (linearTorusData P D) D).symm
      ⟨(affineOrbitMk P (linearTorusData P D) b x, affineOrbitMk P D b y), he⟩ =
      (letI := pairTorusAction P (linearTorusData P D) D; Quotient.mk _ (b, (x, y))) := by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (pairOrbitHomeomorph_mk P (linearTorusData P D) D b x y).symm
  show pairSum P D ((pairOrbitHomeomorph P (linearTorusData P D) D).symm _) = _
  rw [h]
  rfl

/-- The action of the descended linear family is holomorphic. -/
theorem torsorAction_holomorphic :
    Hol (torsorPairsAtlas P D).charts (affineQuotientAtlas P D).charts (torsorAction P D) := by
  have h₁ := pairOrbitHomeomorph_symm_hol P (linearTorusData P D) D
  have h₂ := pairSum_hol P D
  let _p := (torsorPairsAtlas P D).charts
  let _q := (pairQuotientAtlas P (linearTorusData P D) D).charts
  let _o := (affineQuotientAtlas P D).charts
  exact ContMDiff.comp (I' := 𝓘(ℂ, E × (F × F))) h₂ h₁

/-- The descended linear family acts simply transitively on the fibres of the descended affine
family. -/
theorem torsor_simply_transitive (x y : AffineOrbit P D)
    (hxy : affineProjection P D x = affineProjection P D y) :
    ∃! z : {z : AffineOrbit P (linearTorusData P D) //
        affineProjection P (linearTorusData P D) z = affineProjection P D x},
      torsorAction P D ⟨(z.val,x),z.property⟩ = y := by
  obtain ⟨b, hb⟩ : ∃ b : B, affineProjection P D x = Quotient.mk _ b :=
    ⟨(affineProjection P D x).out, (Quotient.out_eq _).symm⟩
  obtain ⟨ξ, rfl⟩ := affineOrbit_rep P D b x hb
  obtain ⟨η, rfl⟩ := affineOrbit_rep P D b y (hxy.symm.trans hb)
  refine ⟨⟨affineOrbitMk P (linearTorusData P D) b (η - ξ), rfl⟩, ?_, ?_⟩
  · show torsorAction P D ⟨(affineOrbitMk P (linearTorusData P D) b (η - ξ),
      affineOrbitMk P D b ξ), _⟩ = _
    rw [torsorAction_mk, sub_add_cancel]
  · rintro ⟨z, hz⟩ hzy
    obtain ⟨ζ, rfl⟩ := affineOrbit_rep P (linearTorusData P D) b z (hz.trans hb)
    have h₁ : affineOrbitMk P D b (ζ + ξ) = affineOrbitMk P D b η := by
      rw [← torsorAction_mk P D b ζ ξ (hz.trans hb ▸ hb ▸ rfl)]
      exact hzy
    have h₂ := affineOrbitMk_inj P D b h₁
    refine Subtype.ext ?_
    show affineOrbitMk P (linearTorusData P D) b ζ = affineOrbitMk P (linearTorusData P D) b (η - ξ)
    rw [← h₂, add_sub_cancel_right]

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF

omit fdE fdV fdW fdF [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B]
  [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- Composition of holomorphic maps, for explicitly named structures. -/
theorem holComp {E₁ : Type uE} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {E₂ : Type uV} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {E₃ : Type uW} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {Z : Type w} [TopologicalSpace Z]
    (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y) (cZ : ChartedSpace E₃ Z) {g : Y → Z}
    {f : X → Y} (hg : Hol cY cZ g) (hf : Hol cX cY f) : Hol cX cZ (g ∘ f) := by
  let _x := cX
  let _y := cY
  let _z := cZ
  exact ContMDiff.comp hg hf

omit [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] in
/-- The preferred frame intertwines the fibre complex structure with `i`. -/
theorem frameAt_fibreJ (b : B) (u : V) :
    frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b) (fibreJ P b u) =
      Complex.I • frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b) u := by
  rw [frameRealEquiv_apply, frameRealEquiv_apply]
  exact (frameAt P b).matrix_embed_fibreJ (mem_frameAt_domain P b) u

omit [T2Space B] [SecondCountableTopology B] [ContinuousConstSMul G B] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] in
/-- The linear part of affine torus data, read in the preferred frames, is complex linear. -/
def fibreLinear (g : G) (b : B) : F →L[ℂ] F :=
  let χ₁ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let χ₂ := frameRealEquiv P (frameAt P (g • b)) (g • b) (mem_frameAt_domain P (g • b))
  let L : F →L[ℝ] F := (χ₂ : V →L[ℝ] F).comp ((D.linear g : V →L[ℝ] V).comp (χ₁.symm : F →L[ℝ] V))
  have hI : ∀ w, L (Complex.I • w) = Complex.I • L w := fun w => by
    show χ₂ (D.linear g (χ₁.symm (Complex.I • w))) = Complex.I • χ₂ (D.linear g (χ₁.symm w))
    have h₁ : χ₁.symm (Complex.I • w) = fibreJ P b (χ₁.symm w) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, frameAt_fibreJ, ContinuousLinearEquiv.apply_symm_apply]
    have h₂ := (covariance_iff_intertwines P P (fun x => g • x) (D.linear g)).1 (D.covariance g) b
      (χ₁.symm w)
    rw [h₁, h₂]
    exact frameAt_fibreJ P (g • b) _
  ⟨⟨⟨L, L.map_add⟩, fun c w => by
    show L (c • w) = c • L w
    rw [RealForm.smul_eq_re_add_im c w, map_add, map_smul, map_smul, hI,
      RealForm.smul_eq_re_add_im c (L w)]⟩, L.continuous⟩

/-- An affine map of fibre tori induced by affine torus data is holomorphic: it lifts to the
affine map `v ↦ A v + t` of the fibres, which in the fibre charts is `fibreLinear` plus a
constant. -/
theorem fibre_affine_hol (g : G) (b : B) (s : V ⧸ Λ) :
    Hol (fibreTorusAtlas P Λ b).charts (fibreTorusAtlas P Λ (g • b)).charts
      (fun x => latticeLinearMap Λ (D.linear g).toContinuousLinearMap
        (fun y hy => (D.lattice g y).mp hy) x + s) := by
  let χ₁ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let χ₂ := frameRealEquiv P (frameAt P (g • b)) (g • b) (mem_frameAt_domain P (g • b))
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective Λ s
  let A : V →L[ℝ] V := (D.linear g).toContinuousLinearMap
  have hlift : Hol (fibreAtlas P b).charts (fibreAtlas P (g • b)).charts (fun v => A v + t) := by
    intro x
    refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts V _
      (fibreAtlas P (g • b)).charts 1 (fun v => A v + t) x
      (A.continuous.add continuous_const).continuousAt ?_
    have heq : ((@chartAt F _ V _ (fibreAtlas P (g • b)).charts (A x + t)) ∘ (fun v => A v + t) ∘
        (@chartAt F _ V _ (fibreAtlas P b).charts x).symm) = fun w => fibreLinear P D g b w + χ₂ t := by
      funext w
      show χ₂ (A (χ₁.symm w) + t) = fibreLinear P D g b w + χ₂ t
      rw [map_add]
      rfl
    rw [heq]
    exact ((fibreLinear P D g b).contDiff.add contDiff_const).contDiffAt
  refine (quotient_hol_iff (fibreAtlas P b)
    (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup
      (mkQ_isAddQuotientCoveringMap Λ))
    (fun g' : Multiplicative Λ.toAddSubgroup =>
      fibre_translation_holomorphic P b (Multiplicative.toAdd g').val)
    (fibreTorusAtlas P Λ (g • b)) _).2 ?_
  have hc := holComp _ _ _ (fibreTorus_cover_holomorphic P Λ (g • b)) hlift
  convert hc using 1
  funext v
  simp only [Function.comp_apply]
  rw [map_add]
  rfl

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF

/-- Over a slice of the base, the orbit space of the torus family is the product of the slice with
the torus. -/
theorem affine_slice (U : TopologicalSpace.Opens B)
    (hU : ∀ g : G, g ≠ 1 → Disjoint ((fun b : B => g • b) '' (U : Set B)) U) :
    ∃ e : (U × (V ⧸ Λ)) ≃ₜ
      {x : AffineOrbit P D | affineProjection P D x ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U},
      ∀ b x, (e (b,x)).val = affineOrbitMk P D b.val x :=
  affine_slice_aux P D U hU

/-- The chosen identification of the torus with the fibre over the orbit of `b`. -/
def fibreHomeo (b : B) : (V ⧸ Λ) ≃ₜ ((affineProjection P D) ⁻¹' {Quotient.mk _ b}) :=
  Classical.choose (affine_fibre_homeomorph P D b)

theorem fibreHomeo_apply (b : B) (x : V ⧸ Λ) :
    (fibreHomeo P D b x).val = affineOrbitMk P D b x :=
  Classical.choose_spec (affine_fibre_homeomorph P D b) x

/-- The identification of the torus with the fibre over `y` through the representative of `y`. -/
def descendedHomeo (y : MulAction.orbitRel.Quotient G B) :
    (V ⧸ Λ) ≃ₜ ((affineProjection P D) ⁻¹' {y}) :=
  (fibreHomeo P D y.out).trans (Homeomorph.setCongr (by rw [Quotient.out_eq]))

theorem descendedHomeo_apply (y : MulAction.orbitRel.Quotient G B) (x : V ⧸ Λ) :
    (descendedHomeo P D y x).val = affineOrbitMk P D y.out x :=
  fibreHomeo_apply P D y.out x

/-- The complex structure of a fibre of the descended family, transported from the fibre torus
over the representative. -/
def descendedFibreAtlas (D : AffineTorusData P (G := G) Λ)
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]
    (y : MulAction.orbitRel.Quotient G B) : Atlas F ((affineProjection P D) ⁻¹' {y}) :=
  letI := (fibreTorusAtlas P Λ y.out).charts
  haveI := (fibreTorusAtlas P Λ y.out).manifold
  { charts := ManifoldAtlasTransport.chartedSpace (H := F) (descendedHomeo P D y)
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, F) 1 (descendedHomeo P D y) }

/-- The transported fibre identification is biholomorphic. -/
theorem descendedHomeo_bihol (y : MulAction.orbitRel.Quotient G B) :
    Hol (fibreTorusAtlas P Λ y.out).charts (descendedFibreAtlas P D y).charts
      (descendedHomeo P D y) ∧
    Hol (descendedFibreAtlas P D y).charts (fibreTorusAtlas P Λ y.out).charts
      (descendedHomeo P D y).symm := by
  let _f := (fibreTorusAtlas P Λ y.out).charts
  have _j := (fibreTorusAtlas P Λ y.out).manifold
  let _d := ManifoldAtlasTransport.chartedSpace (H := F) (descendedHomeo P D y)
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := F) (descendedHomeo P D y)
  have h₁ : ((descendedHomeo P D y) : _ → _) = e := by
    funext x; rw [← Diffeomorph.coe_toHomeomorph, he]
  have h₂ : ((descendedHomeo P D y).symm : _ → _) = e.symm := by
    funext x; rw [← Diffeomorph.coe_toHomeomorph_symm, he]
  exact ⟨h₁ ▸ e.contMDiff, h₂ ▸ e.symm.contMDiff⟩

/-- The fibre of the descended family is holomorphically included in the descended family: through
the fibre identification it is the fibre inclusion of the torus family followed by the orbit
map. -/
theorem descendedFibre_inclusion_hol (y : MulAction.orbitRel.Quotient G B) :
    Hol (descendedFibreAtlas P D y).charts (affineQuotientAtlas P D).charts Subtype.val := by
  have h₁ := (descendedHomeo_bihol P D y).2
  have h₂ := (torus_fibres P Λ y.out).2.2.2
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D).charts
      (fun z : B × (V ⧸ Λ) => affineOrbitMk P D z.1 z.2) :=
    (letI := affineTorusAction P D; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D) (affineTorusAction_holomorphic P D)).1)
  have h := holComp _ _ _ hq (holComp _ _ _ h₂ h₁)
  convert h using 1
  funext x
  simp only [Function.comp_apply]
  rw [← descendedHomeo_apply, Homeomorph.apply_symm_apply]

/-- The fibre of the descended family over the orbit of `b` is biholomorphic to the fibre torus
over `b`. -/
theorem descended_fibre (b : B) :
    ∃ e : (V ⧸ Λ) ≃ₜ ((affineProjection P D) ⁻¹' {Quotient.mk _ b}),
      Bihol (fibreTorusAtlas P Λ b).charts (descendedFibreAtlas P D (Quotient.mk _ b)).charts e ∧
      ∀ x, (e x).val = affineOrbitMk P D b x := by
  let y : MulAction.orbitRel.Quotient G B := Quotient.mk _ b
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1
    (Quotient.exact (Quotient.out_eq y)))
  -- `hg : g • b = y.out`
  let φ : (V ⧸ Λ) → (V ⧸ Λ) := fun x => latticeLinearMap Λ (D.linear g).toContinuousLinearMap
    (fun z hz => (D.lattice g z).mp hz) x + D.shift g b
  let ψ : (V ⧸ Λ) → (V ⧸ Λ) := fun w => latticeLinearMap Λ (D.linear g⁻¹).toContinuousLinearMap
    (fun z hz => (D.lattice g⁻¹ z).mp hz) w + D.shift g⁻¹ y.out
  have hφ : Hol (fibreTorusAtlas P Λ b).charts (fibreTorusAtlas P Λ y.out).charts φ := by
    have := fibre_affine_hol P D g b (D.shift g b)
    rw [hg] at this
    exact this
  have hψ : Hol (fibreTorusAtlas P Λ y.out).charts (fibreTorusAtlas P Λ b).charts ψ := by
    have := fibre_affine_hol P D g⁻¹ y.out (D.shift g⁻¹ y.out)
    have hb : g⁻¹ • y.out = b := by rw [← hg, inv_smul_smul]
    rw [hb] at this
    exact this
  have hpsi : ∀ w, (letI := affineTorusAction P D; g⁻¹ • ((y.out, w) : B × (V ⧸ Λ))) = (b, ψ w) := by
    intro w
    letI := affineTorusAction P D
    refine Prod.ext ?_ rfl
    show g⁻¹ • y.out = b
    rw [← hg, inv_smul_smul]
  have hφψ : ∀ w, φ (ψ w) = w := by
    intro w
    letI := affineTorusAction P D
    have h₁ : g • ((b, ψ w) : B × (V ⧸ Λ)) = (y.out, w) := by
      rw [← hpsi, smul_inv_smul]
    exact congrArg Prod.snd h₁
  have hE : ∀ x, (descendedHomeo P D y (φ x)).val = (fibreHomeo P D b x).val := by
    intro x
    rw [descendedHomeo_apply, fibreHomeo_apply]
    letI := affineTorusAction P D
    show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (y.out, φ x) = Quotient.mk _ (b, x)
    have h₁ : ((y.out, φ x) : B × (V ⧸ Λ)) = g • (b, x) := Prod.ext hg.symm rfl
    rw [h₁]
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  obtain ⟨hE₁, hE₂⟩ := descendedHomeo_bihol P D y
  refine ⟨fibreHomeo P D b, ⟨?_, ?_⟩, fibreHomeo_apply P D b⟩
  · have hfun : (fibreHomeo P D b : (V ⧸ Λ) → _) = descendedHomeo P D y ∘ φ := by
      funext x
      exact Subtype.ext (hE x).symm
    rw [hfun]
    exact holComp _ _ _ hE₁ hφ
  · have hfun : ((fibreHomeo P D b).symm : _ → (V ⧸ Λ)) = ψ ∘ (descendedHomeo P D y).symm := by
      funext z
      rw [Function.comp_apply, Homeomorph.symm_apply_eq]
      apply Subtype.ext
      rw [← hE, hφψ, Homeomorph.apply_symm_apply]
    rw [hfun]
    exact holComp _ _ _ hψ hE₂

/-- Pairs of points of the descended linear family over the same base point. -/
def LinearPairs : Type (max uB uV) :=
  {p : AffineOrbit P (linearTorusData P D) × AffineOrbit P (linearTorusData P D) //
    affineProjection P (linearTorusData P D) p.1 = affineProjection P (linearTorusData P D) p.2}

instance linearPairsTopology : TopologicalSpace (LinearPairs P D) := by
  unfold LinearPairs
  infer_instance

/-- The complex structure of the fibre square of the descended linear family. -/
def linearPairsAtlas (D : AffineTorusData P (G := G) Λ)
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] :
    Atlas (E × (F × F)) (LinearPairs P D) :=
  pairsAtlas P (linearTorusData P D) (linearTorusData P D)

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (D : AffineTorusData P (G := G) Λ)
include fdE fdV fdW fdF

/-- The descended linear family has holomorphic zero section, inverse and fibrewise sum. -/
theorem linear_family_operations :
    ∃ zero : MulAction.orbitRel.Quotient G B → AffineOrbit P (linearTorusData P D),
    ∃ inv : AffineOrbit P (linearTorusData P D) → AffineOrbit P (linearTorusData P D),
    ∃ add : LinearPairs P D → AffineOrbit P (linearTorusData P D),
      Hol (baseQuotientAtlas P D).charts (affineQuotientAtlas P (linearTorusData P D)).charts zero ∧
      Hol (affineQuotientAtlas P (linearTorusData P D)).charts
        (affineQuotientAtlas P (linearTorusData P D)).charts inv ∧
      Hol (linearPairsAtlas P D).charts (affineQuotientAtlas P (linearTorusData P D)).charts add ∧
      (∀ b, zero (Quotient.mk _ b) = affineOrbitMk P (linearTorusData P D) b 0) ∧
      (∀ b x, inv (affineOrbitMk P (linearTorusData P D) b x) =
        affineOrbitMk P (linearTorusData P D) b (-x)) ∧
      (∀ b x y (he : affineProjection P (linearTorusData P D)
          (affineOrbitMk P (linearTorusData P D) b x) =
          affineProjection P (linearTorusData P D) (affineOrbitMk P (linearTorusData P D) b y)),
        add ⟨(affineOrbitMk P (linearTorusData P D) b x,
          affineOrbitMk P (linearTorusData P D) b y),he⟩ =
          affineOrbitMk P (linearTorusData P D) b (x+y)) := by
  let L := linearTorusData P D
  have hcovL : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P L).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P L y.1 y.2) :=
    (letI := affineTorusAction P L; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P L) (affineTorusAction_holomorphic P L)).1)
  -- the zero section
  let zero : MulAction.orbitRel.Quotient G B → AffineOrbit P L :=
    Quotient.lift (fun b => affineOrbitMk P L b 0) fun b b' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      letI := affineTorusAction P L
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • b', 0) = Quotient.mk _ (b', 0)
      have : ((g • b', 0) : B × (V ⧸ Λ)) = g • (b', 0) := by
        refine Prod.ext rfl ?_
        show (0 : V ⧸ Λ) = latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ 0 + 0
        rw [map_zero, add_zero]
      rw [this]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  -- the inverse
  let inv : AffineOrbit P L → AffineOrbit P L :=
    letI := affineTorusAction P L
    Quotient.lift (fun y : B × (V ⧸ Λ) => affineOrbitMk P L y.1 (-y.2)) fun y y' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) ((g • y').1, -(g • y').2) =
        Quotient.mk _ (y'.1, -y'.2)
      have : (((g • y').1, -(g • y').2) : B × (V ⧸ Λ)) = g • (y'.1, -y'.2) := by
        refine Prod.ext rfl ?_
        show -(latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2 + 0) =
          latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (-y'.2) + 0
        rw [map_neg, add_zero, add_zero]
      rw [this]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  let add : LinearPairs P D → AffineOrbit P L :=
    fun p => pairSum P L ((pairOrbitHomeomorph P L L).symm p)
  refine ⟨zero, inv, add, ?_, ?_, ?_, fun b => rfl, fun b x => rfl, fun b x y he => ?_⟩
  · refine (quotient_hol_iff a (base_isQuotientCoveringMap a) D.base_hol
      (affineQuotientAtlas P L) zero).2 ?_
    have h₀ := (torus_operations P Λ).1
    let _i := a.charts
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P L).charts
    show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1
      ((fun y : B × (V ⧸ Λ) => affineOrbitMk P L y.1 y.2) ∘ fun b : B => (b, (0 : V ⧸ Λ)))
    exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hcovL h₀
  · letI := affineTorusAction P L
    refine (quotient_hol_iff (torusAtlas P Λ) (total_isQuotientCoveringMap P L)
      (affineTorusAction_holomorphic P L) (affineQuotientAtlas P L) inv).2 ?_
    have hn := (torus_operations P Λ).2.1
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P L).charts
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
      ((fun y : B × (V ⧸ Λ) => affineOrbitMk P L y.1 y.2) ∘ fun p : B × (V ⧸ Λ) => (p.1, -p.2))
    exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hcovL hn
  · have h₁ := pairOrbitHomeomorph_symm_hol P L L
    have h₂ := pairSum_hol P L
    exact holComp _ _ _ h₂ h₁
  · have h : (pairOrbitHomeomorph P L L).symm
        ⟨(affineOrbitMk P L b x, affineOrbitMk P L b y), he⟩ =
        (letI := pairTorusAction P L L; Quotient.mk _ (b, (x, y))) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (pairOrbitHomeomorph_mk P L L b x y).symm
    show pairSum P L ((pairOrbitHomeomorph P L L).symm _) = _
    rw [h]
    rfl

/-- The fibres of the descended linear family are complex Lie groups, identified with the fibre
tori. -/
theorem linear_fibre_group (b : B) :
    ∃ C : AddCommGroup ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}),
    letI := C
    letI := (descendedFibreAtlas P (linearTorusData P D) (Quotient.mk _ b)).charts
    LieAddGroup 𝓘(ℂ, F) 1 ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}) ∧
    ∃ e : (V ⧸ Λ) ≃ₜ ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}),
      Bihol (fibreTorusAtlas P Λ b).charts
        (descendedFibreAtlas P (linearTorusData P D) (Quotient.mk _ b)).charts e ∧
      (∀ x y, e (x+y) = e x+e y) ∧
      ∀ x, (e x).val = affineOrbitMk P (linearTorusData P D) b x := by
  obtain ⟨e, ⟨he₁, he₂⟩, hval⟩ := descended_fibre P (linearTorusData P D) b
  let C := e.symm.toEquiv.addCommGroup
  have hadd : ∀ x y : V ⧸ Λ, (@HAdd.hAdd _ _ _ (@instHAdd _ C.toAdd) (e x) (e y)) = e (x + y) := by
    intro x y
    show e.symm.toEquiv.symm (e.symm.toEquiv (e x) + e.symm.toEquiv (e y)) = e (x + y)
    simp
  refine ⟨C, ?_, e, ⟨he₁, he₂⟩, fun x y => (hadd x y).symm, hval⟩
  letI := C
  let _d := (descendedFibreAtlas P (linearTorusData P D) (Quotient.mk _ b)).charts
  have _jd := (descendedFibreAtlas P (linearTorusData P D) (Quotient.mk _ b)).manifold
  let _f := (fibreTorusAtlas P Λ b).charts
  haveI := (torus_fibres P Λ b).2.2.1
  have he₁' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e := he₁
  have he₂' : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e.symm := he₂
  refine { _jd with contMDiff_add := ?_, contMDiff_neg := ?_ }
  · have hfun : (fun p : ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}) ×
        ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}) => p.1 + p.2) =
        e ∘ (fun q : (V ⧸ Λ) × (V ⧸ Λ) => q.1 + q.2) ∘ Prod.map e.symm e.symm := by
      funext p
      show e.symm.toEquiv.symm (e.symm.toEquiv p.1 + e.symm.toEquiv p.2) = _
      rfl
    rw [hfun]
    exact he₁'.comp ((contMDiff_add 𝓘(ℂ, F) 1).comp (he₂'.prodMap he₂'))
  · have hfun : (fun x : ((affineProjection P (linearTorusData P D)) ⁻¹' {Quotient.mk _ b}) => -x) =
        e ∘ (fun q : V ⧸ Λ => -q) ∘ e.symm := by
      funext x
      show e.symm.toEquiv.symm (-e.symm.toEquiv x) = _
      rfl
    rw [hfun]
    exact he₁'.comp ((contMDiff_neg 𝓘(ℂ, F) 1).comp he₂')

end

end ComplexGeometry

end
