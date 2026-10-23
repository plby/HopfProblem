/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Affine.ConstantAction
import Lib.Geometry.Complex.PeriodQuotient

/-! # Sections of flat vector and Grassmann bundles -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uW uG
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (a : Atlas E B) (W : Type uW) [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (G : Type uG) [Group G] [MulAction G B]
structure FlatLinearData where
  linear : G →* (W ≃L[ℂ] W)
  base_holomorphic : ∀ g : G, Hol a.charts a.charts (fun b : B => g • b)
variable {a W G}
def FlatLinearData.action (D : FlatLinearData a W G) : MulAction G (B × W) where
  smul g p := (g • p.1,D.linear g p.2)
  one_smul := by
    intro p
    change (1 • p.1, D.linear 1 p.2) = p
    rw [one_smul, map_one]
    rfl
  mul_smul := by
    intro g h p
    change ((g * h) • p.1, D.linear (g * h) p.2) = (g • h • p.1, D.linear g (D.linear h p.2))
    rw [mul_smul, map_mul]
    rfl

def EquivariantVectorMap (D : FlatLinearData a W G) (v : B → W) : Prop :=
  Hol a.charts (inferInstance : ChartedSpace W W) v ∧ ∀ g b, v (g • b) = D.linear g (v b)
theorem equivariantVectorMap_fixed (D : FlatLinearData a W G) (v : B → W)
    (hv : EquivariantVectorMap D v) (b : B) (g : MulAction.stabilizer G b) :
    D.linear g.val (v b) = v b := by
  rw [← hv.2, g.property]

abbrev RankPlane (r : ℕ) (W : Type uW) [NormedAddCommGroup W] [NormedSpace ℂ W] :=
  {P : Submodule ℂ W // Module.finrank ℂ P = r}
def HolomorphicPlaneMap (a : Atlas E B) (r : ℕ) (f : B → RankPlane r W) : Prop :=
  ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ M : B → ((Fin r → ℂ) →L[ℂ] W),
      HolOn a.charts (inferInstance : ChartedSpace ((Fin r → ℂ) →L[ℂ] W)
        ((Fin r → ℂ) →L[ℂ] W)) M U ∧
      ∀ z ∈ U, Function.Injective (M z) ∧ (M z).toLinearMap.range = (f z).val

def FlatLinearData.planeAction (D : FlatLinearData a W G) (r : ℕ) :
    MulAction G (B × RankPlane r W) where
  smul g p := (g • p.1,⟨p.2.val.map (D.linear g).toLinearMap,by
    rw [(D.linear g).toLinearEquiv.finrank_map_eq]
    exact p.2.property⟩)
  one_smul := by
    intro p
    apply Prod.ext
    · exact one_smul G p.1
    · apply Subtype.ext
      change p.2.val.map (D.linear 1).toLinearMap = p.2.val
      rw [map_one]
      exact Submodule.map_id _
  mul_smul := by
    intro g h p
    apply Prod.ext
    · exact mul_smul g h p.1
    · apply Subtype.ext
      change p.2.val.map (D.linear (g*h)).toLinearMap =
        (p.2.val.map (D.linear h).toLinearMap).map (D.linear g).toLinearMap
      rw [map_mul, ← Submodule.map_comp]
      rfl

def EquivariantPlaneMap (D : FlatLinearData a W G) (r : ℕ) (f : B → RankPlane r W) : Prop :=
  HolomorphicPlaneMap a r f ∧ ∀ g b, (f (g • b)).val = (f b).val.map (D.linear g).toLinearMap
theorem equivariantPlaneMap_fixed (D : FlatLinearData a W G) (r : ℕ)
    (f : B → RankPlane r W) (hf : EquivariantPlaneMap D r f)
    (b : B) (g : MulAction.stabilizer G b) :
    (f b).val.map (D.linear g.val).toLinearMap = (f b).val := by
  rw [← hf.2, g.property]
end
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B]
variable (D : FlatLinearData a W G)
def FlatAssociated : Type (max uB uW) :=
  letI := D.action
  MulAction.orbitRel.Quotient G (B × W)
instance flatAssociatedTopology : TopologicalSpace (FlatAssociated D) := by
  unfold FlatAssociated
  letI := D.action
  infer_instance
def flatAssociatedMk (b : B) (w : W) : FlatAssociated D :=
  letI := D.action
  Quotient.mk _ (b,w)
def flatAssociatedProjection : FlatAssociated D → MulAction.orbitRel.Quotient G B :=
  letI := D.action
  Quotient.map Prod.fst (by
    intro p q h
    obtain ⟨g, hg⟩ := h
    exact ⟨g, congrArg Prod.fst hg⟩)
theorem flatAssociatedProjection_mk (b : B) (w : W) :
    flatAssociatedProjection D (flatAssociatedMk D b w) = Quotient.mk _ b := rfl

/-- Equality in the associated bundle is equality up to the diagonal action. -/
theorem flatAssociatedMk_eq_iff (b c : B) (v w : W) :
    flatAssociatedMk D b v = flatAssociatedMk D c w ↔
      ∃ g : G, g • c = b ∧ D.linear g w = v := by
  change Quotient.mk _ (b,v) = Quotient.mk _ (c,w) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨g, hb, hw⟩
    exact ⟨g, Prod.ext hb hw⟩

/-- A vector in a fixed fibre is uniquely represented when the base action is free. -/
theorem flatAssociatedMk_injective [IsCancelSMul G B] (b : B) :
    Function.Injective (flatAssociatedMk D b) := by
  intro v w h
  obtain ⟨g, hb, hw⟩ := (flatAssociatedMk_eq_iff D b b v w).1 h
  have hg : g = 1 := IsCancelSMul.right_cancel g 1 b (hb.trans (one_smul G b).symm)
  subst g
  rw [map_one] at hw
  exact hw.symm

/-- Every element above a given base point has a representative in that fibre. -/
theorem flatAssociated_fibre_exists (b : B) (x : FlatAssociated D)
    (hx : flatAssociatedProjection D x = Quotient.mk _ b) :
    ∃ w : W, flatAssociatedMk D b w = x := by
  induction x using Quotient.inductionOn with | _ p =>
    obtain ⟨g, hg⟩ := Quotient.exact hx
    refine ⟨(D.linear g).symm p.2, ?_⟩
    apply (flatAssociatedMk_eq_iff D b p.1 _ _).2
    refine ⟨g⁻¹, ?_, ?_⟩
    · rw [← hg, inv_smul_smul]
    · rw [map_inv]
      rfl

/-- The vector of a class over a chosen lift, with zero used off that fibre. -/
def flatFibreValue (b : B) (x : FlatAssociated D) : W := by
  classical
  exact if h : ∃ w, flatAssociatedMk D b w = x then h.choose else 0

theorem flatFibreValue_spec (b : B) (x : FlatAssociated D)
    (hx : flatAssociatedProjection D x = Quotient.mk _ b) :
    flatAssociatedMk D b (flatFibreValue D b x) = x := by
  classical
  unfold flatFibreValue
  rw [dif_pos (flatAssociated_fibre_exists D b x hx)]
  exact (flatAssociated_fibre_exists D b x hx).choose_spec

theorem flatFibreValue_mk [IsCancelSMul G B] (b : B) (w : W) :
    flatFibreValue D b (flatAssociatedMk D b w) = w :=
  flatAssociatedMk_injective D b (flatFibreValue_spec D b _ rfl)
end
section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B] [ContinuousConstSMul G B]
variable [baseFree : IsCancelSMul G B] [baseProper : ProperlyDiscontinuousSMul G B]
variable (D : FlatLinearData a W G)
include baseFree baseProper

def flatBaseAtlas : Atlas E (MulAction.orbitRel.Quotient G B) :=
  quotientAtlas a (free_quotient_topology (G := G) (M := B)).1 D.base_holomorphic

/-- The product complex structure on the covering vector bundle. -/
def flatProductAtlas : Atlas (E × W) (B × W) := by
  letI := a.charts
  letI := a.manifold
  refine ⟨prodChartedSpace E B W W, ?_⟩
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod B W

/-- The diagonal transformations of the covering bundle are holomorphic. -/
theorem flatAction_holomorphic (g : G) :
    Hol (flatProductAtlas (a := a) (W := W)).charts (flatProductAtlas (a := a) (W := W)).charts
      (fun p : B × W => (g • p.1, D.linear g p.2)) := by
  letI := a.charts
  letI : ChartedSpace (E × W) (B × W) := prodChartedSpace E B W W
  change ContMDiff 𝓘(ℂ, E × W) 𝓘(ℂ, E × W) 1 _
  rw [modelWithCornersSelf_prod]
  exact ((D.base_holomorphic g).comp contMDiff_fst).prodMk
    ((D.linear g).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)

/-- The action on the product is continuous, free and properly discontinuous. -/
theorem flatAction_topology :
    letI := D.action
    ContinuousConstSMul G (B × W) ∧ IsCancelSMul G (B × W) ∧
      ProperlyDiscontinuousSMul G (B × W) := by
  letI := D.action
  refine ⟨⟨fun g => (continuous_const_smul g).prodMap (D.linear g).continuous⟩, ?_, ?_⟩
  · exact ⟨fun g h p hp => IsCancelSMul.right_cancel g h p.1 (congrArg Prod.fst hp)⟩
  · constructor
    intro K L hK hL
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G)
      (hK.image continuous_fst) (hL.image continuous_fst)).subset
    rintro g ⟨x, ⟨p, hp, rfl⟩, hx⟩
    exact ⟨g • p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩, ⟨g • p, hx, rfl⟩⟩

omit baseFree baseProper in
def flatAssociatedAtlas [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [ContinuousConstSMul G B] (D : FlatLinearData a W G)
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] : Atlas (E × W) (FlatAssociated D) := by
  letI := D.action
  letI := (flatAction_topology D).1
  letI := (flatAction_topology D).2.1
  letI := (flatAction_topology D).2.2
  exact quotientAtlas (flatProductAtlas (a := a) (W := W))
    (free_quotient_topology (G := G) (M := B × W)).1 (flatAction_holomorphic D)

theorem flatAssociated_topology :
    T2Space (FlatAssociated D) ∧ SecondCountableTopology (FlatAssociated D) ∧
    Hol (flatAssociatedAtlas D).charts (flatBaseAtlas D).charts (flatAssociatedProjection D) := by
  letI := D.action
  letI := (flatAction_topology D).1
  letI := (flatAction_topology D).2.1
  letI := (flatAction_topology D).2.2
  refine ⟨(free_quotient_topology (G := G) (M := B × W)).2.1,
    (free_quotient_topology (G := G) (M := B × W)).2.2, ?_⟩
  apply (quotient_hol_iff _ _ _ (flatBaseAtlas D) (flatAssociatedProjection D)).2
  letI := a.charts
  letI := (flatBaseAtlas D).charts
  letI : ChartedSpace (E × W) (B × W) := prodChartedSpace E B W W
  change ContMDiff 𝓘(ℂ, E × W) 𝓘(ℂ, E) 1 _
  rw [modelWithCornersSelf_prod]
  exact (quotient_locally_biholomorphic a
    (free_quotient_topology (G := G) (M := B)).1 D.base_holomorphic).1.comp contMDiff_fst

theorem flatAssociated_cover :
    letI := D.action
    IsQuotientCoveringMap (fun p : B × W => flatAssociatedMk D p.1 p.2) G := by
  letI := D.action
  letI := (flatAction_topology D).1
  letI := (flatAction_topology D).2.1
  letI := (flatAction_topology D).2.2
  exact (free_quotient_topology (G := G) (M := B × W)).1

theorem flatAssociatedAtlas_charts :
    (flatAssociatedAtlas D).charts =
      (letI := D.action; letI := a.charts
       letI : ChartedSpace (E × W) (B × W) := prodChartedSpace E B W W
       CoveringQuotient.chartedSpace (E := E × W) (flatAssociated_cover D)) := rfl

def flatProductQuotientCharts : ChartedSpace (E × W) ((MulAction.orbitRel.Quotient G B) × W) :=
  letI := (flatBaseAtlas D).charts
  prodChartedSpace E (MulAction.orbitRel.Quotient G B) W W

def flatLocalLift (D : FlatLinearData a W G) (b₀ : B) : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G B) B :=
  CoveringQuotient.localInverse (free_quotient_topology (G := G) (M := B)).1 b₀

/-- The local lift is a right inverse to the orbit projection. -/
theorem flatLocalLift_project (b₀ : B) {q : MulAction.orbitRel.Quotient G B}
    (hq : q ∈ (flatLocalLift D b₀).source) :
    Quotient.mk _ (flatLocalLift D b₀ q) = q :=
  CoveringQuotient.project_localInverse _ _ hq

/-- The inverse coordinate map on a local trivialization of the associated bundle. -/
def flatLocalPartialEquiv (b₀ : B) :
    PartialEquiv ((MulAction.orbitRel.Quotient G B) × W) (FlatAssociated D) where
  toFun p := flatAssociatedMk D (flatLocalLift D b₀ p.1) p.2
  invFun x := (flatAssociatedProjection D x,
    flatFibreValue D (flatLocalLift D b₀ (flatAssociatedProjection D x)) x)
  source := (flatLocalLift D b₀).source ×ˢ Set.univ
  target := flatAssociatedProjection D ⁻¹' (flatLocalLift D b₀).source
  map_source' p hp := by
    change Quotient.mk (MulAction.orbitRel G B) (flatLocalLift D b₀ p.1) ∈ (flatLocalLift D b₀).source
    rw [flatLocalLift_project D b₀ hp.1]
    exact hp.1
  map_target' x hx := ⟨hx, Set.mem_univ _⟩
  left_inv' p hp := by
    change (Quotient.mk _ (flatLocalLift D b₀ p.1), _) = p
    rw [flatAssociatedProjection_mk, flatLocalLift_project D b₀ hp.1, flatFibreValue_mk]
  right_inv' x hx := flatFibreValue_spec D _ x (flatLocalLift_project D b₀ hx).symm

omit baseFree baseProper in
def flatLocalChart [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [ContinuousConstSMul G B] (D : FlatLinearData a W G)
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] (b₀ : B) :
    OpenPartialHomeomorph (FlatAssociated D) ((MulAction.orbitRel.Quotient G B) × W) := by
  letI := D.action
  let L := (flatLocalLift D b₀).prod (OpenPartialHomeomorph.refl W)
  have hc : ContinuousOn (flatLocalPartialEquiv D b₀) (flatLocalPartialEquiv D b₀).source :=
    (flatAssociated_cover D).continuous.comp_continuousOn L.continuousOn
  have ho : IsOpenMap ((flatLocalPartialEquiv D b₀).source.domRestrict (flatLocalPartialEquiv D b₀)) :=
    (flatAssociated_cover D).isCoveringMap.isOpenMap.comp L.isOpenEmbedding_restrict.isOpenMap
  exact (OpenPartialHomeomorph.ofContinuousOpenRestrict (flatLocalPartialEquiv D b₀) hc ho
    L.open_source).symm

theorem flatLocalChart_source_target (b₀ : B) :
    (flatLocalChart D b₀).source = (flatAssociatedProjection D) ⁻¹' (flatLocalLift D b₀).source ∧
    (flatLocalChart D b₀).target = (flatLocalLift D b₀).source ×ˢ (Set.univ : Set W) := ⟨rfl, rfl⟩

theorem flatLocalChart_apply (b₀ : B) (q : MulAction.orbitRel.Quotient G B)
    (hq : q ∈ (flatLocalLift D b₀).source) (w : W) :
    flatLocalChart D b₀ (flatAssociatedMk D (flatLocalLift D b₀ q) w) = (q,w) ∧
    (flatLocalChart D b₀).symm (q,w) = flatAssociatedMk D (flatLocalLift D b₀ q) w :=
  ⟨(flatLocalPartialEquiv D b₀).left_inv (x := (q,w)) ⟨hq, Set.mem_univ _⟩, rfl⟩

/-- Diagonal translates represent the same point of the associated bundle. -/
theorem flatAssociatedMk_smul (g : G) (b : B) (w : W) :
    flatAssociatedMk D (g • b) (D.linear g w) = flatAssociatedMk D b w :=
  (flatAssociatedMk_eq_iff D _ _ _ _).2 ⟨g, rfl, rfl⟩

/-- The coordinate of a representative is changed by the element taking it to the local lift. -/
theorem flatLocalChart_mk_of_lift (b₀ b : B) (g : G)
    (hb : Quotient.mk (MulAction.orbitRel G B) b ∈ (flatLocalLift D b₀).source)
    (hg : flatLocalLift D b₀ (Quotient.mk _ b) = g • b) (w : W) :
    flatLocalChart D b₀ (flatAssociatedMk D b w) = (Quotient.mk _ b, D.linear g w) := by
  rw [← flatAssociatedMk_smul D g b w, ← hg]
  exact (flatLocalChart_apply D b₀ _ hb _).1

/-- A local lift is a fixed deck transformation near any point in its domain. -/
theorem flatLocalLift_deck (b₀ b : B)
    (hb : Quotient.mk (MulAction.orbitRel G B) b ∈ (flatLocalLift D b₀).source) :
    ∃ g : G, ∀ᶠ c in 𝓝 b, flatLocalLift D b₀ (Quotient.mk _ c) = g • c := by
  let hq := (free_quotient_topology (G := G) (M := B)).1
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.mp (flatLocalLift_project D b₀ hb)
  refine ⟨g, eventuallyEq_of_localHomeomorph_comp_eq hq.isCoveringMap.isLocalHomeomorph
    (((flatLocalLift D b₀).continuousAt hb).comp hq.continuous.continuousAt)
    (continuous_const_smul g).continuousAt hg.symm ?_⟩
  filter_upwards [hq.continuous.continuousAt ((flatLocalLift D b₀).open_source.mem_nhds hb)] with c hc
  exact (flatLocalLift_project D b₀ hc).trans (hq.map_smul g).symm

theorem flatLocalChart_holomorphic (b₀ : B) :
    HolOn (flatAssociatedAtlas D).charts (flatProductQuotientCharts D)
      (flatLocalChart D b₀) (flatLocalChart D b₀).source ∧
    HolOn (flatProductQuotientCharts D) (flatAssociatedAtlas D).charts
      (flatLocalChart D b₀).symm (flatLocalChart D b₀).target := by
  letI := D.action
  letI := a.charts
  letI := a.manifold
  letI := (flatBaseAtlas D).charts
  letI : ChartedSpace (E × W) (B × W) := prodChartedSpace E B W W
  letI := (flatAssociatedAtlas D).charts
  letI := flatProductQuotientCharts D
  letI hm : IsManifold 𝓘(ℂ, E × W) 1 (B × W) := (flatProductAtlas (a := a) (W := W)).manifold
  have hb := (quotient_locally_biholomorphic a
    (free_quotient_topology (G := G) (M := B)).1 D.base_holomorphic).1
  have ht := (quotient_locally_biholomorphic (flatProductAtlas (a := a) (W := W))
    (flatAssociated_cover D) (flatAction_holomorphic D)).1
  constructor
  · refine CoveringQuotient.contMDiffOn_of_comp (E := E × W) (M := B × W) (flatAssociated_cover D) 𝓘(ℂ, E × W) 1
      (flatLocalChart D b₀).open_source ?_
    intro p hp
    have hp' : Quotient.mk (MulAction.orbitRel G B) p.1 ∈ (flatLocalLift D b₀).source := hp
    obtain ⟨g, hg⟩ := flatLocalLift_deck D b₀ p.1 hp'
    have hs : ContMDiff 𝓘(ℂ, E × W) 𝓘(ℂ, E × W) 1
        (fun z : B × W => (Quotient.mk (MulAction.orbitRel G B) z.1, D.linear g z.2)) := by
      rw [modelWithCornersSelf_prod]
      exact (hb.comp contMDiff_fst).prodMk
        ((D.linear g).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
    apply ContMDiffAt.contMDiffWithinAt
    apply hs.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [Filter.Tendsto.eventually continuous_fst.continuousAt hg,
      (continuous_quot_mk.comp continuous_fst).continuousAt
        ((flatLocalLift D b₀).open_source.mem_nhds hp')] with z hz hz'
    exact flatLocalChart_mk_of_lift D b₀ z.1 g hz' hz z.2
  · have hl := (quotient_locally_biholomorphic a
      (free_quotient_topology (G := G) (M := B)).1 D.base_holomorphic).2 b₀
    change ContMDiffOn 𝓘(ℂ, E × W) 𝓘(ℂ, E × W) 1
      (fun z => flatAssociatedMk D (flatLocalLift D b₀ z.1) z.2)
      ((flatLocalLift D b₀).source ×ˢ Set.univ)
    apply ht.comp_contMDiffOn (f := fun z : (MulAction.orbitRel.Quotient G B) × W => (flatLocalLift D b₀ z.1, z.2))
    rw [modelWithCornersSelf_prod]
    exact (hl.comp contMDiffOn_fst (fun z hz => hz.1)).prodMk contMDiffOn_snd

theorem flatLocalChart_transition (b₀ b₁ : B) (q : MulAction.orbitRel.Quotient G B)
    (hq : q ∈ (flatLocalLift D b₀).source ∩ (flatLocalLift D b₁).source) :
    ∃ U : TopologicalSpace.Opens (MulAction.orbitRel.Quotient G B), q ∈ U ∧
      (U : Set _) ⊆ (flatLocalLift D b₀).source ∩ (flatLocalLift D b₁).source ∧
      ∃ g : G, ∀ q' ∈ U, (flatLocalLift D b₁ q' = g • flatLocalLift D b₀ q') ∧
        ∀ w : W, flatLocalChart D b₁ ((flatLocalChart D b₀).symm (q',w)) = (q',D.linear g w) := by
  let hp := (free_quotient_topology (G := G) (M := B)).1
  obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp
    ((flatLocalLift_project D b₁ hq.2).trans (flatLocalLift_project D b₀ hq.1).symm)
  have hn := ((flatLocalLift D b₀).open_source.inter (flatLocalLift D b₁).open_source).mem_nhds hq
  have he : (fun q' => flatLocalLift D b₁ q') =ᶠ[𝓝 q]
      (fun q' => g • flatLocalLift D b₀ q') := by
    apply eventuallyEq_of_localHomeomorph_comp_eq hp.isCoveringMap.isLocalHomeomorph
      ((flatLocalLift D b₁).continuousAt hq.2)
      ((continuous_const_smul g).continuousAt.comp ((flatLocalLift D b₀).continuousAt hq.1)) hg.symm
    filter_upwards [hn] with q' hq'
    simp only [Function.comp_apply]
    rw [hp.map_smul, flatLocalLift_project D b₁ hq'.2, flatLocalLift_project D b₀ hq'.1]
  have hev : ∀ᶠ q' in 𝓝 q, q' ∈ (flatLocalLift D b₀).source ∩ (flatLocalLift D b₁).source ∧
      flatLocalLift D b₁ q' = g • flatLocalLift D b₀ q' := Filter.Eventually.and hn he
  obtain ⟨U, hU, hUopen, hqU⟩ := mem_nhds_iff.mp hev
  refine ⟨⟨U,hUopen⟩, hqU, fun q' hq' => (hU hq').1, g, ?_⟩
  intro q' hq'
  refine ⟨(hU hq').2, fun w => ?_⟩
  change flatLocalChart D b₁ (flatAssociatedMk D (flatLocalLift D b₀ q') w) = _
  rw [← flatAssociatedMk_smul D g, ← (hU hq').2]
  exact (flatLocalChart_apply D b₁ q' (hU hq').1.2 _).1

def FlatHolomorphicSection :=
  {s : MulAction.orbitRel.Quotient G B → FlatAssociated D //
    Hol (flatBaseAtlas D).charts (flatAssociatedAtlas D).charts s ∧
      ∀ q, flatAssociatedProjection D (s q) = q}

/-- An equivariant vector map descends to a holomorphic section. -/
def flatVectorSection (v : {v : B → W // EquivariantVectorMap D v}) : FlatHolomorphicSection D := by
  letI := D.action
  let s : MulAction.orbitRel.Quotient G B → FlatAssociated D := Quotient.lift
    (fun b => flatAssociatedMk D b (v.val b)) (by
      rintro b c ⟨g, rfl⟩
      rw [v.property.2]
      exact flatAssociatedMk_smul D g c (v.val c))
  refine ⟨s, ?_, ?_⟩
  · apply (quotient_hol_iff a (free_quotient_topology (G := G) (M := B)).1
      D.base_holomorphic (flatAssociatedAtlas D) s).2
    letI := a.charts
    letI : ChartedSpace (E × W) (B × W) := prodChartedSpace E B W W
    letI := (flatAssociatedAtlas D).charts
    have hv : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × W) 1 (fun b => (b,v.val b)) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_id.prodMk v.property.1
    exact (quotient_locally_biholomorphic (flatProductAtlas (a := a) (W := W))
      (flatAssociated_cover D) (flatAction_holomorphic D)).1.comp hv
  · rintro ⟨b⟩
    rfl

/-- A lift centered at a base point is the identity on a neighbourhood upstairs. -/
theorem flatLocalLift_eventually_self (b : B) :
    ∀ᶠ c in 𝓝 b, flatLocalLift D b (Quotient.mk _ c) = c := by
  let hp := (free_quotient_topology (G := G) (M := B)).1
  have hb : Quotient.mk (MulAction.orbitRel G B) b ∈ (flatLocalLift D b).source :=
    hp.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  apply eventuallyEq_of_localHomeomorph_comp_eq hp.isCoveringMap.isLocalHomeomorph
    (((flatLocalLift D b).continuousAt hb).comp hp.continuous.continuousAt)
    continuousAt_id hp.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
  filter_upwards [hp.continuous.continuousAt ((flatLocalLift D b).open_source.mem_nhds hb)] with c hc
  exact flatLocalLift_project D b hc

/-- A section has a unique vector representative in every fibre upstairs. -/
def flatSectionVector (s : FlatHolomorphicSection D) : {v : B → W // EquivariantVectorMap D v} := by
  let v : B → W := fun b => flatFibreValue D b (s.val (Quotient.mk _ b))
  have hv (b : B) : flatAssociatedMk D b (v b) = s.val (Quotient.mk _ b) :=
    flatFibreValue_spec D b _ (s.property.2 _)
  refine ⟨v, ?_, ?_⟩
  · letI := a.charts
    letI := (flatBaseAtlas D).charts
    letI := (flatAssociatedAtlas D).charts
    letI := flatProductQuotientCharts D
    have hb := (quotient_locally_biholomorphic a
      (free_quotient_topology (G := G) (M := B)).1 D.base_holomorphic).1
    intro b
    have hmem : s.val (Quotient.mk (MulAction.orbitRel G B) b) ∈ (flatLocalChart D b).source := by
      change flatAssociatedProjection D (s.val (Quotient.mk _ b)) ∈ (flatLocalLift D b).source
      rw [s.property.2]
      exact (free_quotient_topology (G := G) (M := B)).1.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hc := ((flatLocalChart_holomorphic D b).1.contMDiffAt
      ((flatLocalChart D b).open_source.mem_nhds hmem)).comp b
        (s.property.1.comp hb).contMDiffAt
    have hsnd : ContMDiff 𝓘(ℂ, E × W) 𝓘(ℂ, W) 1
        (Prod.snd : (MulAction.orbitRel.Quotient G B) × W → W) := by
      rw [modelWithCornersSelf_prod]
      exact contMDiff_snd
    apply (hsnd.contMDiffAt.comp b hc).congr_of_eventuallyEq
    filter_upwards [flatLocalLift_eventually_self D b] with c hc
    change flatFibreValue D c (s.val (Quotient.mk _ c)) =
      flatFibreValue D (flatLocalLift D b (flatAssociatedProjection D (s.val (Quotient.mk _ c))))
        (s.val (Quotient.mk _ c))
    rw [s.property.2, hc]
  · intro g b
    apply flatAssociatedMk_injective D (g • b)
    rw [hv, flatAssociatedMk_smul D, hv]
    apply congrArg s.val
    exact Quotient.sound (s := MulAction.orbitRel G B) ⟨g, rfl⟩

omit baseFree baseProper in
def flatSectionEquiv [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] (D : FlatLinearData a W G)
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] :
    {v : B → W // EquivariantVectorMap D v} ≃ FlatHolomorphicSection D where
  toFun := flatVectorSection D
  invFun := flatSectionVector D
  left_inv v := by
    apply Subtype.ext
    funext b
    exact flatFibreValue_mk D b (v.val b)
  right_inv s := by
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with | _ b =>
      exact flatFibreValue_spec D b _ (s.property.2 _)

theorem flatSectionEquiv_apply (v : {v : B → W // EquivariantVectorMap D v}) (b : B) :
    (flatSectionEquiv D v).val (Quotient.mk _ b) = flatAssociatedMk D b (v.val b) := rfl
end
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B]
variable (D : FlatLinearData a W G) (r : ℕ)
def FlatGrassmannAssociated : Type (max uB uW) :=
  letI := D.planeAction r
  MulAction.orbitRel.Quotient G (B × RankPlane r W)
def flatPlaneMk (b : B) (P : RankPlane r W) : FlatGrassmannAssociated D r :=
  letI := D.planeAction r
  Quotient.mk _ (b,P)
def flatPlaneProjection : FlatGrassmannAssociated D r → MulAction.orbitRel.Quotient G B :=
  letI := D.planeAction r
  Quotient.map Prod.fst (by
    rintro p q ⟨g, hg⟩
    exact ⟨g, congrArg Prod.fst hg⟩)
def FlatHolomorphicPlaneSection :=
  {s : MulAction.orbitRel.Quotient G B → FlatGrassmannAssociated D r //
    (∀ q, flatPlaneProjection D r (s q) = q) ∧
    ∀ b₀ : B, ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧
      ∃ f : B → RankPlane r W, ∃ M : B → ((Fin r → ℂ) →L[ℂ] W),
        HolOn a.charts (inferInstance : ChartedSpace ((Fin r → ℂ) →L[ℂ] W)
          ((Fin r → ℂ) →L[ℂ] W)) M U ∧
        ∀ b ∈ U, Function.Injective (M b) ∧ (M b).toLinearMap.range = (f b).val ∧
          s (Quotient.mk _ b) = flatPlaneMk D r b (f b)}

/-- Equality in the Grassmann bundle is equality up to a diagonal translate. -/
theorem flatPlaneMk_eq_iff (b c : B) (P Q : RankPlane r W) :
    flatPlaneMk D r b P = flatPlaneMk D r c Q ↔
      ∃ g : G, g • c = b ∧ Q.val.map (D.linear g).toLinearMap = P.val := by
  change Quotient.mk _ (b,P) = Quotient.mk _ (c,Q) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, congrArg Prod.fst hg, congrArg (fun x => x.2.val) hg⟩
  · rintro ⟨g,hb,hP⟩
    exact ⟨g, Prod.ext hb (Subtype.ext hP)⟩

/-- A plane is uniquely determined by its class over a fixed free base point. -/
theorem flatPlaneMk_injective [IsCancelSMul G B] (b : B) :
    Function.Injective (flatPlaneMk D r b) := by
  intro P Q h
  obtain ⟨g,hg,hP⟩ := (flatPlaneMk_eq_iff D r b b P Q).1 h
  have hg1 : g = 1 := IsCancelSMul.right_cancel g 1 b (hg.trans (one_smul G b).symm)
  subst g
  apply Subtype.ext
  rw [map_one] at hP
  change Q.val.map (LinearMap.id) = P.val at hP
  rw [Submodule.map_id] at hP
  exact hP.symm

/-- Every class above an orbit has a representative over any chosen point of that orbit. -/
theorem flatPlane_fibre_exists (b : B) (x : FlatGrassmannAssociated D r)
    (hx : flatPlaneProjection D r x = Quotient.mk _ b) :
    ∃ P : RankPlane r W, flatPlaneMk D r b P = x := by
  induction x using Quotient.inductionOn with | _ p =>
    obtain ⟨g,hg⟩ := Quotient.exact hx
    let P : RankPlane r W := ⟨p.2.val.map (D.linear g⁻¹).toLinearMap, by
      rw [(D.linear g⁻¹).toLinearEquiv.finrank_map_eq]
      exact p.2.property⟩
    refine ⟨P, (flatPlaneMk_eq_iff D r _ _ _ _).2 ⟨g⁻¹, ?_, rfl⟩⟩
    rw [← hg, inv_smul_smul]

/-- The representative plane of a section over a chosen base point. -/
def flatPlaneSectionValue (s : FlatHolomorphicPlaneSection D r) (b : B) : RankPlane r W :=
  (flatPlane_fibre_exists D r b (s.val (Quotient.mk _ b)) (s.property.1 _)).choose

theorem flatPlaneSectionValue_spec (s : FlatHolomorphicPlaneSection D r) (b : B) :
    flatPlaneMk D r b (flatPlaneSectionValue D r s b) = s.val (Quotient.mk _ b) :=
  (flatPlane_fibre_exists D r b (s.val (Quotient.mk _ b)) (s.property.1 _)).choose_spec

/-- An equivariant plane map descends with its local holomorphic frames. -/
def flatPlaneMapSection (f : {f : B → RankPlane r W // EquivariantPlaneMap D r f}) :
    FlatHolomorphicPlaneSection D r := by
  let s : MulAction.orbitRel.Quotient G B → FlatGrassmannAssociated D r :=
    Quotient.lift (fun b => flatPlaneMk D r b (f.val b)) (by
      rintro b c ⟨g,rfl⟩
      exact (flatPlaneMk_eq_iff D r _ _ _ _).2 ⟨g,rfl,f.property.2 g c |>.symm⟩)
  refine ⟨s, ?_, ?_⟩
  · rintro ⟨b⟩
    rfl
  · intro b
    obtain ⟨U,hb,M,hM,hf⟩ := f.property.1 b
    exact ⟨U,hb,f.val,M,hM, fun c hc => ⟨(hf c hc).1,(hf c hc).2,rfl⟩⟩

/-- A section determines an equivariant plane map, with the section's local frames. -/
def flatSectionPlaneMap [IsCancelSMul G B] (s : FlatHolomorphicPlaneSection D r) :
    {f : B → RankPlane r W // EquivariantPlaneMap D r f} := by
  refine ⟨flatPlaneSectionValue D r s, ?_, ?_⟩
  · intro b
    obtain ⟨U,hb,f,M,hM,hf⟩ := s.property.2 b
    refine ⟨U,hb,M,hM,fun c hc => ⟨(hf c hc).1, ?_⟩⟩
    have h := flatPlaneMk_injective D r c ((flatPlaneSectionValue_spec D r s c).trans (hf c hc).2.2)
    rw [h]
    exact (hf c hc).2.1
  · intro g b
    let P : RankPlane r W := ⟨(flatPlaneSectionValue D r s b).val.map (D.linear g).toLinearMap, by
      rw [(D.linear g).toLinearEquiv.finrank_map_eq]
      exact (flatPlaneSectionValue D r s b).property⟩
    have h : flatPlaneSectionValue D r s (g • b) = P := by
      apply flatPlaneMk_injective D r (g • b)
      rw [flatPlaneSectionValue_spec]
      calc
        s.val (Quotient.mk _ (g • b)) = s.val (Quotient.mk _ b) :=
          congrArg s.val (Quotient.sound (s := MulAction.orbitRel G B) ⟨g,rfl⟩)
        _ = flatPlaneMk D r b (flatPlaneSectionValue D r s b) :=
          (flatPlaneSectionValue_spec D r s b).symm
        _ = flatPlaneMk D r (g • b) P :=
          ((flatPlaneMk_eq_iff D r _ _ _ _).2 ⟨g,rfl,rfl⟩).symm
    exact congrArg Subtype.val h

def flatPlaneSectionEquiv [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [ContinuousConstSMul G B]
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] :
    {f : B → RankPlane r W // EquivariantPlaneMap D r f} ≃ FlatHolomorphicPlaneSection D r where
  toFun := flatPlaneMapSection D r
  invFun := flatSectionPlaneMap D r
  left_inv f := by
    apply Subtype.ext
    funext b
    exact flatPlaneMk_injective D r b (flatPlaneSectionValue_spec D r (flatPlaneMapSection D r f) b)
  right_inv s := by
    apply Subtype.ext
    funext q
    induction q using Quotient.inductionOn with | _ b =>
      exact flatPlaneSectionValue_spec D r s b

theorem flatPlaneSectionEquiv_apply [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] [ContinuousConstSMul G B]
    [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B]
    (f : {f : B → RankPlane r W // EquivariantPlaneMap D r f}) (b : B) :
    (flatPlaneSectionEquiv D r f).val (Quotient.mk _ b) = flatPlaneMk D r b (f.val b) := rfl
end
end ComplexGeometry
end
