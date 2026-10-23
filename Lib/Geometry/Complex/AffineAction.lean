/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineMap

/-!
# Group actions and affine extensions

An action of a group `G` on the base together with a covariant linear cocycle `A_g` and
translation terms `t_g` gives an action on `B × V` by holomorphic affine maps
(`affine_vector_action`); in frame coordinates the linear parts and translation terms satisfy
the cocycle identities (`affine_coordinate_cocycle`). On torus families the translation terms are
only defined modulo the lattice: an `AffineTorusData` records lattice-preserving linear parts,
shifts `G → B → V ⧸ Λ` satisfying the cocycle identity and local holomorphic affine lifts of the
shifts; it defines an action on `B × (V ⧸ Λ)` (`affineTorusAction`) by holomorphic maps
(`affineTorusAction_holomorphic`). Holomorphy of a local lift does not depend on the choice of
lift (`affine_lift_independent`), and continuous maps into a torus lift locally
(`torus_local_lift`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
variable {V' : Type w} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
variable {W' : Type uW} [NormedAddCommGroup W'] [NormedSpace ℂ W'] [FiniteDimensional ℂ W']
variable {F' : Type uF} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
variable {a : Atlas E B} {a' : Atlas E' B'} {R : RealForm V W} {R' : RealForm V' W'}
variable (P : HolomorphicPeriodFamily F a R) (P' : HolomorphicPeriodFamily F' a' R')
include fdE fdV fdW fdF

omit fdV fdW fdF in
/-- A map into `V'` whose frame coordinates along `h` are continuous on an open set is
continuous there. -/
theorem continuousAt_of_frame (h : B → B') (hh : Hol a.charts a'.charts h) (t : B → V')
    (U : Set B) (hU : IsOpen U)
    (ht : ∀ Q' : QuotientFrame P', ContinuousOn (fun b => Q'.matrix (h b) (R'.embed (t b)))
      (U ∩ h ⁻¹' Q'.domain)) {b : B} (hb : b ∈ U) : ContinuousAt t b := by
  let _i := a.charts
  let _i' := a'.charts
  have : CompleteSpace V' := FiniteDimensional.complete ℝ V'
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  let Q' := frameAt P' (h b)
  have hQ : ContinuousOn Q'.matrix Q'.domain :=
    (Q'.holomorphic : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, W' →L[ℂ] F') 1 _ _).continuousOn
  let O := U ∩ h ⁻¹' Q'.domain
  have hO : IsOpen O := hU.inter (Q'.domain.2.preimage hh'.continuous)
  have hbO : b ∈ O := ⟨hb, mem_frameAt_domain P' (h b)⟩
  have hT : ContinuousOn (fun z => frameRealMap P' Q' (h z)) O :=
    (restrictEmbed (F := F') R').continuous.comp_continuousOn
      (hQ.comp hh'.continuous.continuousOn fun z hz => hz.2)
  have hinv : ContinuousAt (fun z => (frameRealMap P' Q' (h z)).inverse) b := by
    have h₁ := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)
      (frameRealEquiv P' Q' (h b) (mem_frameAt_domain P' (h b)))).continuousAt
    rw [coe_frameRealEquiv] at h₁
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (f := fun z => frameRealMap P' Q' (h z)) h₁ (hT.continuousAt (hO.mem_nhds hbO))
  refine (hinv.clm_apply ((ht Q').continuousAt (hO.mem_nhds hbO))).congr ?_
  filter_upwards [hO.mem_nhds hbO] with z hz
  show (frameRealMap P' Q' (h z)).inverse (Q'.matrix (h z) (R'.embed (t z))) = t z
  rw [inverse_frameRealMap P' Q' _ hz.2, ContinuousLinearEquiv.coe_coe,
    ← frameRealEquiv_apply P' Q' _ hz.2, ContinuousLinearEquiv.symm_apply_apply]

/-- An affine map whose translation part has holomorphic frame coordinates on an open set is
holomorphic over that set. -/
theorem affine_contMDiffAt (h : B → B') (hh : Hol a.charts a'.charts h)
    (A : V →L[ℝ] V') (hA : Covariant P P' h A) (t : B → V') (U : Set B) (hU : IsOpen U)
    (ht : ∀ Q' : QuotientFrame P', HolOn a.charts (inferInstance : ChartedSpace F' F')
      (fun b => Q'.matrix (h b) (R'.embed (t b))) (U ∩ h ⁻¹' Q'.domain))
    (p : B × V) (hp : p.1 ∈ U) :
    letI := (vectorAtlas P).charts
    letI := (vectorAtlas P').charts
    ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E' × F') 1 (fun p : B × V => (h p.1,A p.2+t p.1)) p := by
  let _i := a.charts
  have _j := a.manifold
  let _i' := a'.charts
  have _j' := a'.manifold
  let _c := (vectorAtlas P).charts
  let _c' := (vectorAtlas P').charts
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  have htc : ContinuousAt t p.1 := continuousAt_of_frame P' h hh t U hU
    (fun Q' => (ht Q' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 _ _).continuousOn) hp
  refine ComplexManifold.contMDiffAt_of_chartRep ((hh'.continuous.continuousAt.comp continuousAt_fst).prodMk
    ((A.continuous.continuousAt.comp continuousAt_snd).add (htc.comp continuousAt_fst))) ?_
  set Q := frameAt P p.1
  set e := baseChartAt P p.1
  set Q' := frameAt P' (h p.1)
  set e' := baseChartAt P' (h p.1)
  obtain ⟨C, hC, hCeq⟩ := linear_covariance P P' h hh A hA Q Q'
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F') 1 C ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) := hC
  have hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 (fun b => Q'.matrix (h b) (R'.embed (t b)))
      (U ∩ h ⁻¹' Q'.domain) := ht Q'
  let S := e.target ∩ e.symm ⁻¹' (U ∩ h ⁻¹' e'.source)
  have hS : IsOpen S :=
    e.isOpen_inter_preimage_symm (hU.inter (e'.open_source.preimage hh'.continuous))
  have hSsub : ∀ z ∈ S, e.symm z ∈ (Q.domain : Set B) ∩ h ⁻¹' Q'.domain := fun z hz =>
    ⟨baseChartAt_source_subset P p.1 (e.map_target hz.1),
      baseChartAt_source_subset P' (h p.1) hz.2.2⟩
  have hes : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm S :=
    (contMDiffOn_symm_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P p.1)).mono
      inter_subset_left
  have hH : ContDiffOn ℂ 1 (e' ∘ h ∘ e.symm) S :=
    (ComplexManifold.contDiffOn_chartRep hh' (baseChartAt_mem_maximalAtlas P p.1)
      (baseChartAt_mem_maximalAtlas P' (h p.1))).mono fun z hz => ⟨hz.1, hz.2.2⟩
  have hCe : ContDiffOn ℂ 1 (C ∘ e.symm) S :=
    contMDiffOn_iff_contDiffOn.1 (hC'.comp hes hSsub)
  have hge : ContDiffOn ℂ 1 ((fun b => Q'.matrix (h b) (R'.embed (t b))) ∘ e.symm) S :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp hes fun z hz => ⟨hz.2.1, (hSsub z hz).2⟩)
  have hO : IsOpen (S ×ˢ (univ : Set F)) := hS.prod isOpen_univ
  have hp' : chartAt (E × F) p p ∈ S ×ˢ (univ : Set F) := by
    refine ⟨⟨e.map_source (mem_baseChartAt_source P p.1), ?_⟩, trivial⟩
    show e.symm (e p.1) ∈ U ∩ h ⁻¹' e'.source
    rw [e.left_inv (mem_baseChartAt_source P p.1)]
    exact ⟨hp, mem_baseChartAt_source P' (h p.1)⟩
  have hrep : ContDiffOn ℂ 1 (fun q : E × F => ((e' ∘ h ∘ e.symm) q.1,
      (C ∘ e.symm) q.1 q.2 +
        ((fun b => Q'.matrix (h b) (R'.embed (t b))) ∘ e.symm) q.1)) (S ×ˢ (univ : Set F)) :=
    (hH.comp contDiffOn_fst fun q hq => hq.1).prodMk
      (((hCe.comp contDiffOn_fst fun q hq => hq.1).clm_apply contDiffOn_snd).add
        (hge.comp contDiffOn_fst fun q hq => hq.1))
  refine (hrep.contDiffAt (hO.mem_nhds hp')).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hp'] with q hq
  have hq₁ : q.1 ∈ e.target := hq.1.1
  have hb : e.symm q.1 ∈ Q.domain := (hSsub q.1 hq.1).1
  show periodChart P' Q' e' (baseChartAt_source_subset P' _)
    (h ((periodChart P Q e (baseChartAt_source_subset P _)).symm q).1,
      A ((periodChart P Q e (baseChartAt_source_subset P _)).symm q).2 +
        t ((periodChart P Q e (baseChartAt_source_subset P _)).symm q).1) = _
  rw [show q = (q.1, q.2) from rfl, periodChart_symm_apply P Q e _ q.1 hq₁ q.2,
    periodChart_apply]
  refine Prod.ext rfl ?_
  show Q'.matrix (h (e.symm q.1)) (R'.embed (A ((frameRealEquiv P Q (e.symm q.1) hb).symm q.2) +
    t (e.symm q.1))) = C (e.symm q.1) q.2 + Q'.matrix (h (e.symm q.1)) (R'.embed (t (e.symm q.1)))
  rw [map_add, map_add, ← complexify_embed (E := E) (F := F) (R := R) (R' := R') A,
    hCeq _ (hSsub q.1 hq.1), ← frameRealEquiv_apply P Q _ hb,
    ContinuousLinearEquiv.apply_symm_apply]

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B]
include fdE fdV fdW fdF

/-- The endomorphism of `V ⧸ Λ` induced by a real-linear map preserving `Λ`. -/
def latticeLinearMap (Λ : Submodule ℤ V) (A : V →L[ℝ] V)
    (hA : ∀ x ∈ Λ, A x ∈ Λ) : (V ⧸ Λ) →+ (V ⧸ Λ) :=
  (Λ.mapQ Λ ((A : V →ₗ[ℝ] V).restrictScalars ℤ) fun x hx => hA x hx).toAddMonoidHom

theorem latticeLinearMap_mk (Λ : Submodule ℤ V) (A : V →L[ℝ] V)
    (hA : ∀ x ∈ Λ, A x ∈ Λ) (x : V) :
    latticeLinearMap Λ A hA (Λ.mkQ x) = Λ.mkQ (A x) := rfl

/-- `t` is a holomorphic affine section along `h` over the set `U`. -/
def AffineSectionOn (h : B → B) (t : B → V) (U : Set B) : Prop :=
  ∀ Q : QuotientFrame P, HolOn a.charts (inferInstance : ChartedSpace F F)
    (fun b => Q.matrix (h b) (R.embed (t b))) (U ∩ h ⁻¹' Q.domain)

/-- Data of an action of `G` on the torus family by affine maps: lattice-preserving covariant
linear parts, shifts satisfying the cocycle identity, and local holomorphic lifts of the
shifts. -/
structure AffineTorusData (Λ : Submodule ℤ V) where
  linear : G → V ≃L[ℝ] V
  linear_one : linear 1 = ContinuousLinearEquiv.refl ℝ V
  linear_mul : ∀ g h x, linear (g*h) x = linear g (linear h x)
  lattice : ∀ g x, x ∈ Λ ↔ linear g x ∈ Λ
  shift : G → B → V ⧸ Λ
  shift_one : ∀ b, shift 1 b = 0
  shift_mul : ∀ g h b, shift (g*h) b =
    latticeLinearMap Λ (linear g).toContinuousLinearMap (fun x hx => (lattice g x).mp hx)
      (shift h b) + shift g (h • b)
  base_hol : ∀ g : G, Hol a.charts a.charts (fun b : B => g • b)
  covariance : ∀ g : G, Covariant P P (fun b => g • b) (linear g).toContinuousLinearMap
  local_lifts : ∀ (g : G) (b : B), ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ t : B → V, AffineSectionOn P (fun b => g • b) t U ∧
      ∀ z ∈ U, Λ.mkQ (t z) = shift g z

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B]
include fdE fdV fdW fdF
variable {Λ : Submodule ℤ V}

/-- The action of `G` on `B × (V ⧸ Λ)` defined by affine torus data. -/
@[instance_reducible]
def affineTorusAction (D : AffineTorusData P (G := G) Λ) : MulAction G (B × (V ⧸ Λ)) where
  smul g p := (g • p.1, latticeLinearMap Λ (D.linear g).toContinuousLinearMap
    (fun x hx => (D.lattice g x).mp hx) p.2 + D.shift g p.1)
  one_smul p := by
    obtain ⟨b, ξ⟩ := p
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
    show ((1 : G) • b, Λ.mkQ (D.linear 1 x) + D.shift 1 b) = (b, Λ.mkQ x)
    rw [one_smul, D.shift_one, add_zero, D.linear_one]
    rfl
  mul_smul g h p := by
    obtain ⟨b, ξ⟩ := p
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
    show ((g * h) • b, Λ.mkQ (D.linear (g * h) x) + D.shift (g * h) b) =
      (g • (h • b), latticeLinearMap Λ (D.linear g).toContinuousLinearMap
        (fun y hy => (D.lattice g y).mp hy) (Λ.mkQ (D.linear h x) + D.shift h b) +
          D.shift g (h • b))
    rw [mul_smul, D.shift_mul, map_add, D.linear_mul, ← add_assoc]
    rfl

theorem affineTorusAction_apply (D : AffineTorusData P (G := G) Λ) (g : G) (b : B) (x : V) :
    letI := affineTorusAction P D
    g • (b,Λ.mkQ x) = (g • b, Λ.mkQ (D.linear g x) + D.shift g b) := rfl

/-- The affine torus action is by holomorphic maps. -/
theorem affineTorusAction_holomorphic [T2Space B] [SecondCountableTopology B]
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (D : AffineTorusData P (G := G) Λ) (g : G) :
    letI := affineTorusAction P D
    Hol (torusAtlas P Λ).charts (torusAtlas P Λ).charts
      (fun p : B × (V ⧸ Λ) => g • p) := by
  letI := affineTorusAction P D
  have hcov := torus_cover_holomorphic P Λ
  intro y₀
  obtain ⟨U, hbU, t, ht, hlift⟩ := D.local_lifts g y₀.1
  let _i := a.charts
  have _j := a.manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  let _t := (torusAtlas P Λ).charts
  have hO : IsOpen ((U : Set B) ×ˢ (univ : Set (V ⧸ Λ))) := U.2.prod isOpen_univ
  have hOn : ContMDiffOn 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun p : B × (V ⧸ Λ) => g • p)
      ((U : Set B) ×ˢ (univ : Set (V ⧸ Λ))) := by
    refine (ComplexManifold.holomorphic_quotient_on_iff (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P _).1) _ hO _).2 ?_
    intro p hp
    have hp₁ : p.1 ∈ U := hp.1
    have hF := affine_contMDiffAt P P (fun b => g • b) (D.base_hol g)
      (D.linear g).toContinuousLinearMap (D.covariance g) t U U.2 ht p hp₁
    have hcomp : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
        ((fun q : B × V => (q.1, Λ.mkQ q.2)) ∘
          fun q : B × V => (g • q.1, (D.linear g).toContinuousLinearMap q.2 + t q.1)) p :=
      (hcov _).comp p hF
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(U.2.prod isOpen_univ).mem_nhds (show p ∈ (U : Set B) ×ˢ (univ : Set V)
      from ⟨hp₁, trivial⟩)] with q hq
    show (g • q.1, Λ.mkQ (D.linear g q.2) + D.shift g q.1) =
      (g • q.1, Λ.mkQ ((D.linear g).toContinuousLinearMap q.2 + t q.1))
    rw [← hlift q.1 hq.1, map_add]
    rfl
  exact hOn.contMDiffAt (hO.mem_nhds ⟨hbU, trivial⟩)

/-- Holomorphy of a local affine lift does not depend on the choice of the continuous lift. -/
theorem affine_lift_independent [DiscreteTopology Λ] (h : B → B)
    (hh : Hol a.charts a.charts h) (t t' : B → V) (U : Set B) (hU : IsOpen U)
    (hc : ContinuousOn t U) (hc' : ContinuousOn t' U)
    (he : ∀ b ∈ U, Λ.mkQ (t b) = Λ.mkQ (t' b)) :
    AffineSectionOn P h t U ↔ AffineSectionOn P h t' U := by
  have aux : ∀ s s' : B → V, ContinuousOn s U → ContinuousOn s' U →
      (∀ b ∈ U, Λ.mkQ (s b) = Λ.mkQ (s' b)) → AffineSectionOn P h s U →
        AffineSectionOn P h s' U := by
    intro s s' hs hs' hes H Q
    let _i := a.charts
    have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 h := hh
    have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 _ _
    refine contMDiffOn_of_locally_contMDiffOn fun b₀ hb₀ => ?_
    have hcmem : s' b₀ - s b₀ ∈ Λ := by
      have := (Submodule.Quotient.eq Λ).1 (hes b₀ hb₀.1).symm
      exact this
    obtain ⟨Ω, hΩ, hΩeq⟩ := isOpen_induced_iff.1
      (isOpen_discrete ({⟨s' b₀ - s b₀, hcmem⟩} : Set Λ))
    have hN : IsOpen (U ∩ (fun b => s' b - s b) ⁻¹' Ω) :=
      (hs'.sub hs).isOpen_inter_preimage hU hΩ
    have hconst : ∀ b ∈ U ∩ (fun b => s' b - s b) ⁻¹' Ω, s' b - s b = s' b₀ - s b₀ := by
      intro b hb
      have hmem : s' b - s b ∈ Λ := (Submodule.Quotient.eq Λ).1 (hes b hb.1).symm
      have : (⟨s' b - s b, hmem⟩ : Λ) ∈ Subtype.val ⁻¹' Ω := hb.2
      rw [hΩeq] at this
      exact congrArg Subtype.val this
    refine ⟨U ∩ (fun b => s' b - s b) ⁻¹' Ω, hN, ⟨hb₀.1, ?_⟩, ?_⟩
    · show s' b₀ - s b₀ ∈ Ω
      have : (⟨s' b₀ - s b₀, hcmem⟩ : Λ) ∈ Subtype.val ⁻¹' Ω := by rw [hΩeq]; rfl
      exact this
    · have hH : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun b => Q.matrix (h b) (R.embed (s b)))
          (U ∩ h ⁻¹' Q.domain) := H Q
      have hk : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1
          (fun b => Q.matrix (h b) (R.embed (s' b₀ - s b₀))) (U ∩ h ⁻¹' Q.domain) :=
        (hQ.clm_apply contMDiffOn_const).comp hh'.contMDiffOn fun b hb => hb.2
      refine ((hH.add hk).mono inter_subset_left).congr fun b hb => ?_
      show Q.matrix (h b) (R.embed (s' b)) =
        Q.matrix (h b) (R.embed (s b)) + Q.matrix (h b) (R.embed (s' b₀ - s b₀))
      rw [← map_add, ← map_add, ← hconst b ⟨hb.1.1, hb.2.2⟩, add_sub_cancel]
  exact ⟨aux t t' hc hc' he, aux t' t hc' hc fun b hb => (he b hb).symm⟩

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B]

/-- A covariant linear cocycle with holomorphic affine translation terms defines an action of `G`
on `B × V` by holomorphic affine maps. -/
theorem affine_vector_action (A : G → V ≃L[ℝ] V) (t : G → B → V)
    (h1 : ∀ x, A 1 x = x) (hm : ∀ g h x, A (g*h) x = A g (A h x))
    (ht1 : ∀ b, t 1 b = 0) (htm : ∀ g h b, t (g*h) b = A g (t h b)+t g (h • b))
    (hB : ∀ g : G, Hol a.charts a.charts (fun b : B => g • b))
    (hP : ∀ g : G, Covariant P P (fun b => g • b) (A g).toContinuousLinearMap)
    (ht : ∀ g : G, HolomorphicAffineSection (a := a) P (fun b => g • b) (t g)) :
    ∃ action : MulAction G (B × V),
      (∀ g b x, @SMul.smul G (B × V) action.toSMul g (b,x) = (g • b,A g x+t g b)) ∧
      (letI := action; ∀ g : G, Hol (vectorAtlas P).charts (vectorAtlas P).charts
        (fun p : B × V => g • p)) := by
  let action : MulAction G (B × V) :=
    { smul := fun g p => (g • p.1, A g p.2 + t g p.1)
      one_smul := fun p => by
        show ((1 : G) • p.1, A 1 p.2 + t 1 p.1) = p
        rw [one_smul, h1, ht1, add_zero]
      mul_smul := fun g h p => by
        show ((g * h) • p.1, A (g * h) p.2 + t (g * h) p.1) =
          (g • (h • p.1), A g (A h p.2 + t h p.1) + t g (h • p.1))
        rw [mul_smul, hm, htm, map_add, add_assoc] }
  exact ⟨action, fun g b x => rfl, fun g =>
    (affine_hol_iff P P (fun b => g • b) (hB g) (A g).toContinuousLinearMap (hP g) (t g)).2
      (ht g)⟩

/-- In frame coordinates the linear parts and the translation terms of an affine action satisfy
the cocycle identities. -/
theorem affine_coordinate_cocycle (A : G → V ≃L[ℝ] V) (t : G → B → V)
    (hm : ∀ g h x, A (g*h) x = A g (A h x))
    (htm : ∀ g h b, t (g*h) b = A g (t h b)+t g (h • b))
    (L : B → V ≃L[ℝ] F) (C : G → B → (F →L[ℂ] F))
    (hC : ∀ g b x, L (g • b) (A g x) = C g b (L b x)) (g h : G) (b : B) :
    C (g*h) b = (C g (h • b)).comp (C h b) ∧
    L ((g*h) • b) (t (g*h) b) =
      C g (h • b) (L (h • b) (t h b)) + L (g • (h • b)) (t g (h • b)) := by
  refine ⟨ContinuousLinearMap.ext fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (L b).surjective y
    rw [ContinuousLinearMap.comp_apply, ← hC, ← hC, ← hC, hm, mul_smul]
  · rw [htm, map_add, mul_smul, hC]

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A continuous map into a torus lifts continuously near every point. -/
theorem torus_local_lift (t : B → V ⧸ Λ) (ht : Continuous t) (b : B) :
    ∃ U : TopologicalSpace.Opens B, b ∈ U ∧ ∃ s : B → V,
      ContinuousOn s U ∧ ∀ z ∈ U, Λ.mkQ (s z) = t z := by
  have hl := (mkQ_isAddQuotientCoveringMap Λ).isCoveringMap.isLocalHomeomorph
  obtain ⟨x, hx⟩ := Submodule.mkQ_surjective Λ (t b)
  let L := hl.localInverseAt x
  have hxs : t b ∈ L.source := by
    rw [← hx]
    exact hl.apply_self_mem_localInverseAt_source
  refine ⟨⟨t ⁻¹' L.source, L.open_source.preimage ht⟩, hxs, fun z => L (t z),
    L.continuousOn.comp ht.continuousOn fun z hz => hz, fun z hz => ?_⟩
  exact hl.apply_localInverseAt_of_mem hz

end

end ComplexGeometry

end
