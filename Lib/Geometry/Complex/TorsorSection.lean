/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineTorsor

/-!
# Equivariant sections and comparison with the group family

A holomorphic section `b ↦ (b, σ b)` of the torus family which is equivariant for affine torus
data (`EquivariantSection`) identifies the descended affine family biholomorphically with the
descended linear family by `x ↦ x - σ b` (`section_comparison`); equivariant sections are the
holomorphic sections of the descended family (`equivariantSection_iff_section`), and with such a
section the descended affine family carries holomorphic group operations with zero `σ`
(`section_group_operations`). Translating by a holomorphic section is holomorphic
(`section_translation_hol`): locally the section lifts to a holomorphic affine section.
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
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF

/-- A holomorphic section of the torus family lifts near every point to a holomorphic affine
section. -/
theorem section_local_lift (τ : B → V ⧸ Λ)
    (hτ : Hol a.charts (torusAtlas P Λ).charts (fun b => (b, τ b))) (b₀ : B) :
    ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧ ∃ t : B → V, (∀ b ∈ U, Λ.mkQ (t b) = τ b) ∧
      AffineSectionOn P (fun b => b) t U := by
  let _i := a.charts
  have _j := a.manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  let _t := (torusAtlas P Λ).charts
  have hτ' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 (fun b => (b, τ b)) := hτ
  have hτc : Continuous τ := continuous_snd.comp hτ'.continuous
  obtain ⟨U₁, hb₁, t, htc, hlift⟩ := torus_local_lift (E := E) (W := W) (F := F) Λ τ hτc b₀
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  have hq₀ := lattice_isQuotientCoveringMap (B := B) Λ
  set y₀ : B × V := (b₀, t b₀)
  let L := CoveringQuotient.localInverse hq₀ y₀
  have hL : ContMDiffOn 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 L L.source :=
    (quotient_locally_biholomorphic (vectorAtlas P) hq₀
      (fun g => (constant_translation P _).1)).2 y₀
  have hy₀ : (b₀, τ b₀) ∈ L.source := by
    rw [← hlift b₀ hb₁]
    exact hq₀.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  -- the lift agrees with the local inverse near `b₀`
  have hfc : ContinuousAt (fun b : B => (b, t b)) b₀ :=
    continuousAt_id.prodMk (htc.continuousAt (U₁.2.mem_nhds hb₁))
  have hgc : ContinuousAt (fun b : B => L (b, τ b)) b₀ :=
    ContinuousAt.comp (f := fun b : B => (b, τ b)) (x := b₀) (L.continuousAt hy₀)
      hτ'.continuous.continuousAt
  have hev : (fun b : B => (b, t b)) =ᶠ[𝓝 b₀] fun b => L (b, τ b) := by
    refine ComplexManifold.lifts_eventuallyEq hq₀.isCoveringMap.isLocalHomeomorph hfc hgc ?_ ?_
    · show (b₀, t b₀) = L (b₀, τ b₀)
      rw [← hlift b₀ hb₁]
      exact (hq₀.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self).symm
    · filter_upwards [U₁.2.mem_nhds hb₁,
        hτ'.continuous.continuousAt.preimage_mem_nhds (L.open_source.mem_nhds hy₀)] with b hb hbL
      have h := CoveringQuotient.project_localInverse hq₀ y₀ hbL
      show (b, Λ.mkQ (t b)) = (fun p : B × V => (p.1, Λ.mkQ p.2)) (L (b, τ b))
      rw [hlift b hb]
      exact h.symm
  obtain ⟨U₂, hU₂sub, hU₂o, hb₂⟩ := mem_nhds_iff.1 (hev.and
    (hτ'.continuous.continuousAt.preimage_mem_nhds (L.open_source.mem_nhds hy₀)))
  let U : TopologicalSpace.Opens B := ⟨U₂ ∩ U₁, hU₂o.inter U₁.2⟩
  refine ⟨U, ⟨hb₂, hb₁⟩, t, fun b hb => hlift b hb.2, fun Q => ?_⟩
  -- holomorphy of the lift on `U`
  have hfU : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 (fun b : B => (b, t b)) U := by
    intro b hb
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 (fun b : B => L (b, τ b)) b :=
      (hL.contMDiffAt (L.open_source.mem_nhds (hU₂sub hb.1).2)).comp b (hτ' b)
    refine (h₁.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU₂o.mem_nhds hb.1] with b' hb'
    exact (hU₂sub hb').1
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun b => Q.matrix b (R.embed (t b))) _
  intro b hb
  let e := (chartAt E b).restr (Q.domain : Set B)
  have he : e.source ⊆ Q.domain := by
    show ((chartAt E b).restr _).source ⊆ _
    rw [OpenPartialHomeomorph.restr_source, Q.domain.isOpen.interior_eq]
    exact inter_subset_right
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B :=
    restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (StructureGroupoid.chart_mem_maximalAtlas _ b) Q.domain.2
  have hψ := periodChart_mem_maximalAtlas P Q e he hm
  have hbs : (b, t b) ∈ (periodChart P Q e he).source := by
    refine ⟨?_, trivial⟩
    show b ∈ ((chartAt E b).restr _).source
    rw [OpenPartialHomeomorph.restr_source, Q.domain.isOpen.interior_eq]
    exact ⟨mem_chart_source E b, hb.2⟩
  have hψf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1
      (periodChart P Q e he ∘ fun b : B => (b, t b)) b :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      ((periodChart P Q e he).open_source.mem_nhds hbs)).comp b
      (hfU.contMDiffAt (U.2.mem_nhds hb.1))
  exact (((contDiff_snd : ContDiff ℂ 1 (Prod.snd : E × F → F)).contMDiff.contMDiffAt).comp b
    hψf).contMDiffWithinAt

/-- Translation by a holomorphic section of the torus family is holomorphic. -/
theorem section_translation_hol (τ : B → V ⧸ Λ)
    (hτ : Hol a.charts (torusAtlas P Λ).charts (fun b => (b, τ b))) :
    Hol (torusAtlas P Λ).charts (torusAtlas P Λ).charts (fun p : B × (V ⧸ Λ) => (p.1, p.2 + τ p.1)) := by
  intro y₀
  obtain ⟨U, hbU, t, hlift, ht⟩ := section_local_lift P τ hτ y₀.1
  let _i := a.charts
  have _j := a.manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  let _t := (torusAtlas P Λ).charts
  have hcov := torus_cover_holomorphic P Λ
  have hcovid : Covariant P P (fun b => b) (ContinuousLinearMap.id ℝ V) := by
    rintro b _ ⟨w, hw, rfl⟩
    have : complexify R R (ContinuousLinearMap.id ℝ V) w = w := by
      rw [complexify_apply]
      exact R.decompose w
    show complexify R R (ContinuousLinearMap.id ℝ V) w ∈ P.plane b
    rw [this]
    exact hw
  have hO : IsOpen ((U : Set B) ×ˢ (univ : Set (V ⧸ Λ))) := U.2.prod isOpen_univ
  have hOn : ContMDiffOn 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
      (fun p : B × (V ⧸ Λ) => (p.1, p.2 + τ p.1)) ((U : Set B) ×ˢ (univ : Set (V ⧸ Λ))) := by
    refine (ComplexManifold.holomorphic_quotient_on_iff (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P _).1) _ hO _).2 ?_
    intro p hp
    have hp₁ : p.1 ∈ U := hp.1
    have hF := affine_contMDiffAt P P (fun b => b) contMDiff_id (ContinuousLinearMap.id ℝ V) hcovid
      t U U.2 ht p hp₁
    have hcomp : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
        ((fun q : B × V => (q.1, Λ.mkQ q.2)) ∘
          fun q : B × V => (q.1, (ContinuousLinearMap.id ℝ V) q.2 + t q.1)) p :=
      (hcov _).comp p hF
    refine (hcomp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(U.2.prod isOpen_univ).mem_nhds (show p ∈ (U : Set B) ×ˢ (univ : Set V)
      from ⟨hp₁, trivial⟩)] with q hq
    show (q.1, Λ.mkQ q.2 + τ q.1) = (q.1, Λ.mkQ (q.2 + t q.1))
    rw [map_add, hlift q.1 hq.1]
  exact hOn.contMDiffAt (hO.mem_nhds ⟨hbU, trivial⟩)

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

/-- A holomorphic section of the torus family which is equivariant for the affine torus data. -/
def EquivariantSection (σ : B → V ⧸ Λ) : Prop :=
  Hol a.charts (torusAtlas P Λ).charts (fun b => (b,σ b)) ∧
  ∀ (g : G) (b : B), σ (g • b) =
    latticeLinearMap Λ (D.linear g).toContinuousLinearMap
      (fun x hx => (D.lattice g x).mp hx) (σ b) + D.shift g b

omit baseFree baseProper in
/-- The negative of a holomorphic section is a holomorphic section. -/
theorem neg_section_hol (σ : B → V ⧸ Λ) (hσ : Hol a.charts (torusAtlas P Λ).charts (fun b => (b, σ b))) :
    Hol a.charts (torusAtlas P Λ).charts (fun b => (b, -σ b)) := by
  have h := (torus_operations P Λ).2.1
  let _i := a.charts
  let _t := (torusAtlas P Λ).charts
  exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) h hσ

omit baseFree baseProper in
/-- The descent of `(b, x) ↦ (b, x + τ b)` through the orbit projections of two affine torus
data is holomorphic. -/
theorem descended_translation_hol (D₁ D₂ : AffineTorusData P (G := G) Λ) [IsCancelSMul G B]
    [ProperlyDiscontinuousSMul G B] (τ : B → V ⧸ Λ)
    (hτ : Hol a.charts (torusAtlas P Λ).charts (fun b => (b, τ b))) (f : AffineOrbit P D₁ → AffineOrbit P D₂)
    (hf : ∀ b x, f (affineOrbitMk P D₁ b x) = affineOrbitMk P D₂ b (x + τ b)) :
    Hol (affineQuotientAtlas P D₁).charts (affineQuotientAtlas P D₂).charts f := by
  letI := affineTorusAction P D₁
  refine (quotient_hol_iff (torusAtlas P Λ) (total_isQuotientCoveringMap P D₁)
    (affineTorusAction_holomorphic P D₁) (affineQuotientAtlas P D₂) f).2 ?_
  have hT := section_translation_hol P τ hτ
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D₂).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D₂ y.1 y.2) :=
    (letI := affineTorusAction P D₂; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D₂) (affineTorusAction_holomorphic P D₂)).1)
  let _t := (torusAtlas P Λ).charts
  let _o := (affineQuotientAtlas P D₂).charts
  have h := ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq hT
  show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (f ∘ Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))))
  convert h using 1
  funext y
  exact hf y.1 y.2

/-- An equivariant section identifies the descended affine family with the descended linear
family. -/
theorem section_comparison (σ : B → V ⧸ Λ) (hσ : EquivariantSection P D σ) :
    ∃ e : AffineOrbit P D ≃ₜ AffineOrbit P (linearTorusData P D),
      Bihol (affineQuotientAtlas P D).charts (affineQuotientAtlas P (linearTorusData P D)).charts e ∧
      (∀ b x, e (affineOrbitMk P D b x) = affineOrbitMk P (linearTorusData P D) b (x-σ b)) ∧
      (∀ x, affineProjection P (linearTorusData P D) (e x) = affineProjection P D x) := by
  obtain ⟨hσh, hσe⟩ := hσ
  let L := linearTorusData P D
  let f₁ : AffineOrbit P D → AffineOrbit P L :=
    letI := affineTorusAction P D
    Quotient.lift (fun y : B × (V ⧸ Λ) => affineOrbitMk P L y.1 (y.2 - σ y.1)) fun y y' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      letI := affineTorusAction P L
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • y'.1,
        (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2 + D.shift g y'.1) -
          σ (g • y'.1)) = Quotient.mk _ (y'.1, y'.2 - σ y'.1)
      have : ((g • y'.1, (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
          (fun x hx => (D.lattice g x).mp hx) y'.2 + D.shift g y'.1) - σ (g • y'.1)) :
            B × (V ⧸ Λ)) = g • (y'.1, y'.2 - σ y'.1) := by
        refine Prod.ext rfl ?_
        show _ = latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (y'.2 - σ y'.1) + 0
        rw [hσe, map_sub, add_zero]
        abel
      rw [this]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  let f₂ : AffineOrbit P L → AffineOrbit P D :=
    letI := affineTorusAction P L
    Quotient.lift (fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 (y.2 + σ y.1)) fun y y' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      letI := affineTorusAction P D
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • y'.1,
        (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2 + 0) +
          σ (g • y'.1)) = Quotient.mk _ (y'.1, y'.2 + σ y'.1)
      have : ((g • y'.1, (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
          (fun x hx => (D.lattice g x).mp hx) y'.2 + 0) + σ (g • y'.1)) :
            B × (V ⧸ Λ)) = g • (y'.1, y'.2 + σ y'.1) := by
        refine Prod.ext rfl ?_
        show _ = latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (y'.2 + σ y'.1) +
          D.shift g y'.1
        rw [hσe, map_add, add_zero]
        abel
      rw [this]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  have hf₁ : Hol (affineQuotientAtlas P D).charts (affineQuotientAtlas P L).charts f₁ :=
    descended_translation_hol P D L (fun b => -σ b) (neg_section_hol P σ hσh) f₁
      fun b x => by
        show affineOrbitMk P L b (x - σ b) = affineOrbitMk P L b (x + -σ b)
        rw [sub_eq_add_neg]
  have hf₂ : Hol (affineQuotientAtlas P L).charts (affineQuotientAtlas P D).charts f₂ :=
    descended_translation_hol P L D σ hσh f₂ fun b x => rfl
  have hl : ∀ x, f₂ (f₁ x) = x := by
    intro x
    letI := affineTorusAction P D
    induction x using Quotient.inductionOn with
    | h y =>
    show affineOrbitMk P D y.1 (y.2 - σ y.1 + σ y.1) = Quotient.mk _ y
    rw [sub_add_cancel]
    rfl
  have hr : ∀ x, f₁ (f₂ x) = x := by
    intro x
    letI := affineTorusAction P L
    induction x using Quotient.inductionOn with
    | h y =>
    show affineOrbitMk P L y.1 (y.2 + σ y.1 - σ y.1) = Quotient.mk _ y
    rw [add_sub_cancel_right]
    rfl
  have hc₁ : Continuous f₁ := by
    let _a := (affineQuotientAtlas P D).charts
    let _l := (affineQuotientAtlas P L).charts
    exact (hf₁ : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 f₁).continuous
  have hc₂ : Continuous f₂ := by
    let _a := (affineQuotientAtlas P D).charts
    let _l := (affineQuotientAtlas P L).charts
    exact (hf₂ : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 f₂).continuous
  let e : AffineOrbit P D ≃ₜ AffineOrbit P L :=
    { toFun := f₁
      invFun := f₂
      left_inv := hl
      right_inv := hr
      continuous_toFun := hc₁
      continuous_invFun := hc₂ }
  refine ⟨e, ⟨hf₁, hf₂⟩, fun b x => rfl, fun x => ?_⟩
  letI := affineTorusAction P D
  induction x using Quotient.inductionOn with
  | h y => rfl

/-- Equivariant sections are the holomorphic sections of the descended family. -/
theorem equivariantSection_iff_section :
    (∃ σ : B → V ⧸ Λ, EquivariantSection P D σ) ↔
    ∃ s : MulAction.orbitRel.Quotient G B → AffineOrbit P D,
      Hol (baseQuotientAtlas P D).charts (affineQuotientAtlas P D).charts s ∧
      ∀ b, affineProjection P D (s b) = b := by
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) :=
    (letI := affineTorusAction P D; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D) (affineTorusAction_holomorphic P D)).1)
  constructor
  · rintro ⟨σ, hσh, hσe⟩
    let s : MulAction.orbitRel.Quotient G B → AffineOrbit P D :=
      Quotient.lift (fun b => affineOrbitMk P D b (σ b)) fun b b' h => by
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        letI := affineTorusAction P D
        show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • b', σ (g • b')) =
          Quotient.mk _ (b', σ b')
        rw [hσe]
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
    refine ⟨s, ?_, fun y => ?_⟩
    · refine (quotient_hol_iff a (base_isQuotientCoveringMap a) D.base_hol
        (affineQuotientAtlas P D) s).2 ?_
      let _i := a.charts
      let _t := (torusAtlas P Λ).charts
      let _o := (affineQuotientAtlas P D).charts
      show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1
        ((fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) ∘ fun b => (b, σ b))
      exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq hσh
    · induction y using Quotient.inductionOn with
      | h b => rfl
  · rintro ⟨s, hs, hps⟩
    -- the fibre coordinate of the section over each base point
    have hrep : ∀ b : B, ∃ u, s (Quotient.mk _ b) = affineOrbitMk P D b u := fun b =>
      affineOrbit_rep P D b _ (hps _)
    choose σ hσ using hrep
    refine ⟨σ, ?_, fun g b => ?_⟩
    · -- holomorphy through a local inverse of the covering
      intro b₀
      letI := affineTorusAction P D
      have hcov := total_isQuotientCoveringMap P D
      let y₀ : B × (V ⧸ Λ) := (b₀, σ b₀)
      let Lc := CoveringQuotient.localInverse hcov y₀
      have hLc : HolOn (affineQuotientAtlas P D).charts (torusAtlas P Λ).charts Lc Lc.source :=
        (quotient_locally_biholomorphic (torusAtlas P Λ) hcov
          (affineTorusAction_holomorphic P D)).2 y₀
      have hsπ : Hol a.charts (affineQuotientAtlas P D).charts
          (s ∘ Quotient.mk (MulAction.orbitRel G B)) := by
        have h₁ := (quotient_locally_biholomorphic a (base_isQuotientCoveringMap a)
          D.base_hol).1
        let _i := a.charts
        let _b := (baseQuotientAtlas P D).charts
        let _o := (affineQuotientAtlas P D).charts
        exact ContMDiff.comp hs h₁
      let _i := a.charts
      let _o : ChartedSpace (E × F) (Quotient (MulAction.orbitRel G (B × (V ⧸ Λ)))) :=
        (affineQuotientAtlas P D).charts
      let _t := (torusAtlas P Λ).charts
      let _oA : ChartedSpace (E × F) (AffineOrbit P D) := (affineQuotientAtlas P D).charts
      let sπ : B → Quotient (MulAction.orbitRel G (B × (V ⧸ Λ))) := fun b => s (Quotient.mk _ b)
      have hsπ' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 sπ := hsπ
      have hy₀ : sπ b₀ ∈ Lc.source := by
        show s (Quotient.mk _ b₀) ∈ Lc.source
        rw [hσ b₀]
        exact hcov.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      -- continuity of `σ` through a slice
      obtain ⟨U, hbU, hU⟩ := exists_slice (G := G) a b₀
      obtain ⟨e, he⟩ := affine_slice_aux P D U hU
      have hmem : ∀ b ∈ U, s (Quotient.mk _ b) ∈
          {x : AffineOrbit P D | affineProjection P D x ∈ (Quotient.mk (MulAction.orbitRel G B)) '' U} :=
        fun b hb => ⟨b, hb, (hps _).symm⟩
      have hσU : ∀ b (hb : b ∈ U), σ b = (e.symm ⟨s (Quotient.mk _ b), hmem b hb⟩).2 := by
        intro b hb
        set p := e.symm ⟨s (Quotient.mk _ b), hmem b hb⟩
        have h₁ : affineOrbitMk P D p.1.val p.2 = s (Quotient.mk _ b) := by
          rw [← he, show ((p.1, p.2) : U × (V ⧸ Λ)) = p from rfl, e.apply_symm_apply]
        have h₂ : Quotient.mk (MulAction.orbitRel G B) p.1.val = Quotient.mk _ b := by
          rw [← affineProjection_mk P D p.1.val p.2, h₁, hps]
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₂))
        have hg1 := slice_injOn (U : Set B) hU hb p.1.2 hg
        rw [hg1, one_smul] at hg
        have h₃ : affineOrbitMk P D b (σ b) = affineOrbitMk P D b p.2 := by
          rw [← hσ b, ← h₁, hg]
        exact affineOrbitMk_inj P D b h₃
      have hσc : ContinuousAt σ b₀ := by
        have hcont : ContinuousOn σ U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hκ : Continuous (fun b : U => (e.symm ⟨s (Quotient.mk _ b.val), hmem b.val b.2⟩).2) :=
            continuous_snd.comp (e.symm.continuous.comp
              ((hsπ'.continuous.comp continuous_subtype_val).subtype_mk _))
          refine hκ.congr fun b => ?_
          exact (hσU b.val b.2).symm
        exact hcont.continuousAt (U.2.mem_nhds hbU)
      -- the section is the local inverse applied to `s ∘ π`
      have hev : (fun b : B => (b, σ b)) =ᶠ[𝓝 b₀] fun b => Lc (sπ b) := by
        refine ComplexManifold.lifts_eventuallyEq hcov.isCoveringMap.isLocalHomeomorph
          (continuousAt_id.prodMk hσc)
          (ContinuousAt.comp (f := sπ) (x := b₀) (Lc.continuousAt hy₀) hsπ'.continuous.continuousAt)
          ?_ ?_
        · show (b₀, σ b₀) = Lc (s (Quotient.mk _ b₀))
          rw [hσ b₀]
          exact (hcov.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self).symm
        · filter_upwards [hsπ'.continuous.continuousAt.preimage_mem_nhds
            (Lc.open_source.mem_nhds hy₀)] with b hb
          have h := CoveringQuotient.project_localInverse hcov y₀ hb
          show Quotient.mk _ (b, σ b) = Quotient.mk _ (Lc (sπ b))
          rw [h]
          exact (hσ b).symm
      have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 (fun b => Lc (sπ b)) b₀ :=
        ((hLc : ContMDiffOn 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 Lc Lc.source).contMDiffAt
          (Lc.open_source.mem_nhds hy₀)).comp b₀ (hsπ' b₀)
      exact h₁.congr_of_eventuallyEq hev
    · have h₁ : affineOrbitMk P D (g • b) (σ (g • b)) = affineOrbitMk P D (g • b)
          (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
            (fun x hx => (D.lattice g x).mp hx) (σ b) + D.shift g b) := by
        rw [← hσ (g • b)]
        have h₂ : Quotient.mk (MulAction.orbitRel G B) (g • b) = Quotient.mk _ b :=
          Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
        rw [h₂, hσ b]
        letI := affineTorusAction P D
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹, by
          show g⁻¹ • g • (b, σ b) = (b, σ b)
          rw [inv_smul_smul]⟩)
      exact affineOrbitMk_inj P D (g • b) h₁

/-- With zero shifts, the zero section is equivariant. -/
theorem zero_is_equivariantSection (ht : ∀ (g : G) (b : B), D.shift g b = 0) :
    EquivariantSection P D (fun _ => 0) :=
  ⟨(torus_operations P Λ).1, fun g b => by rw [ht, map_zero, add_zero]⟩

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

/-- Pairs of points of the descended affine family over the same base point. -/
def AffineSelfPairs : Type (max uB uV) :=
  {p : AffineOrbit P D × AffineOrbit P D // affineProjection P D p.1 = affineProjection P D p.2}

instance affineSelfPairsTopology : TopologicalSpace (AffineSelfPairs P D) := by
  unfold AffineSelfPairs
  infer_instance

/-- The complex structure of the fibre square of the descended affine family. -/
def affineSelfPairsAtlas (D : AffineTorusData P (G := G) Λ)
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] [IsCancelSMul G B] [ProperlyDiscontinuousSMul G B] :
    Atlas (E × (F × F)) (AffineSelfPairs P D) :=
  pairsAtlas P D D

/-- The first projection of the fibre square of the descended affine family is holomorphic. -/
theorem affineSelfPairs_fst_hol :
    Hol (affineSelfPairsAtlas P D).charts (affineQuotientAtlas P D).charts (fun p => p.val.1) :=
  pairsAtlas_fst_hol P D D

/-- The second projection of the fibre square of the descended affine family is holomorphic. -/
theorem affineSelfPairs_snd_hol :
    Hol (affineSelfPairsAtlas P D).charts (affineQuotientAtlas P D).charts (fun p => p.val.2) :=
  pairsAtlas_snd_hol P D D

/-- With an equivariant section `σ` the descended affine family carries holomorphic group
operations with zero `σ`. -/
theorem section_group_operations (σ : B → V ⧸ Λ) (hσ : EquivariantSection P D σ) :
    ∃ zero : MulAction.orbitRel.Quotient G B → AffineOrbit P D,
    ∃ inv : AffineOrbit P D → AffineOrbit P D,
    ∃ add : AffineSelfPairs P D → AffineOrbit P D,
      Hol (baseQuotientAtlas P D).charts (affineQuotientAtlas P D).charts zero ∧
      Hol (affineQuotientAtlas P D).charts (affineQuotientAtlas P D).charts inv ∧
      Hol (affineSelfPairsAtlas P D).charts (affineQuotientAtlas P D).charts add ∧
      (∀ b, zero (Quotient.mk _ b) = affineOrbitMk P D b (σ b)) ∧
      (∀ b x, inv (affineOrbitMk P D b x) = affineOrbitMk P D b (σ b+σ b-x)) ∧
      (∀ b x y (he : affineProjection P D (affineOrbitMk P D b x) =
          affineProjection P D (affineOrbitMk P D b y)),
        add ⟨(affineOrbitMk P D b x,affineOrbitMk P D b y),he⟩ = affineOrbitMk P D b (x+y-σ b)) := by
  obtain ⟨hσh, hσe⟩ := hσ
  have hq : Hol (torusAtlas P Λ).charts (affineQuotientAtlas P D).charts
      (fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) :=
    (letI := affineTorusAction P D; (quotient_locally_biholomorphic (torusAtlas P Λ)
      (total_isQuotientCoveringMap P D) (affineTorusAction_holomorphic P D)).1)
  have hTσ := section_translation_hol P σ hσh
  have hTnσ := section_translation_hol P (fun b => -σ b) (neg_section_hol P σ hσh)
  -- the zero section
  let zero : MulAction.orbitRel.Quotient G B → AffineOrbit P D :=
    Quotient.lift (fun b => affineOrbitMk P D b (σ b)) fun b b' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      letI := affineTorusAction P D
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • b', σ (g • b')) =
        Quotient.mk _ (b', σ b')
      rw [hσe]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  -- the inverse
  let inv : AffineOrbit P D → AffineOrbit P D :=
    letI := affineTorusAction P D
    Quotient.lift (fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 (σ y.1 + σ y.1 - y.2))
      fun y y' h => by
        obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) ((g • y').1,
          σ (g • y').1 + σ (g • y').1 - (g • y').2) = Quotient.mk _ (y'.1, σ y'.1 + σ y'.1 - y'.2)
        have : (((g • y').1, σ (g • y').1 + σ (g • y').1 - (g • y').2) : B × (V ⧸ Λ)) =
            g • (y'.1, σ y'.1 + σ y'.1 - y'.2) := by
          refine Prod.ext rfl ?_
          show σ (g • y'.1) + σ (g • y'.1) -
              (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2 + D.shift g y'.1) =
            latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (σ y'.1 + σ y'.1 - y'.2) +
              D.shift g y'.1
          rw [hσe, map_sub, map_add]
          abel
        rw [this]
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  -- the sum on the orbit space of the doubled family
  let sumσ : (letI := pairTorusAction P D D;
      MulAction.orbitRel.Quotient G (B × ((V ⧸ Λ) × (V ⧸ Λ)))) → AffineOrbit P D :=
    letI := pairTorusAction P D D
    Quotient.lift (fun y => affineOrbitMk P D y.1 (y.2.1 + y.2.2 - σ y.1)) fun y y' h => by
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      letI := affineTorusAction P D
      show Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))) (g • y'.1,
        (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2.1 + D.shift g y'.1) +
          (latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ y'.2.2 + D.shift g y'.1) -
            σ (g • y'.1)) = Quotient.mk _ (y'.1, y'.2.1 + y'.2.2 - σ y'.1)
      have : ((g • y'.1, (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
          (fun x hx => (D.lattice g x).mp hx) y'.2.1 + D.shift g y'.1) +
          (latticeLinearMap Λ (D.linear g).toContinuousLinearMap
            (fun x hx => (D.lattice g x).mp hx) y'.2.2 + D.shift g y'.1) - σ (g • y'.1)) :
            B × (V ⧸ Λ)) = g • (y'.1, y'.2.1 + y'.2.2 - σ y'.1) := by
        refine Prod.ext rfl ?_
        show _ = latticeLinearMap Λ (D.linear g).toContinuousLinearMap _ (y'.2.1 + y'.2.2 - σ y'.1) +
          D.shift g y'.1
        rw [hσe, map_sub, map_add]
        abel
      rw [this]
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  have hsumσ : Hol (pairQuotientAtlas P D D).charts (affineQuotientAtlas P D).charts sumσ := by
    letI := pairTorusAction P D D
    refine (quotient_hol_iff (torusPairAtlas P Λ) (pair_isQuotientCoveringMap P D D)
      (pairTorusAction_holomorphic P D D) (affineQuotientAtlas P D) _).2 ?_
    have hsum := (torus_operations P Λ).2.2
    let _t₂ := (torusPairAtlas P Λ).charts
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P D).charts
    have h := ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq (ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hTnσ hsum)
    show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
      (sumσ ∘ Quotient.mk (MulAction.orbitRel G (B × ((V ⧸ Λ) × (V ⧸ Λ)))))
    convert h using 1
    funext y
    show affineOrbitMk P D y.1 (y.2.1 + y.2.2 - σ y.1) = affineOrbitMk P D y.1 (y.2.1 + y.2.2 + -σ y.1)
    rw [sub_eq_add_neg]
  let add : AffineSelfPairs P D → AffineOrbit P D :=
    fun p => sumσ ((pairOrbitHomeomorph P D D).symm p)
  refine ⟨zero, inv, add, ?_, ?_, ?_, fun b => rfl, fun b x => rfl, fun b x y he => ?_⟩
  · refine (quotient_hol_iff a (base_isQuotientCoveringMap a) D.base_hol
      (affineQuotientAtlas P D) zero).2 ?_
    let _i := a.charts
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P D).charts
    show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1
      ((fun y : B × (V ⧸ Λ) => affineOrbitMk P D y.1 y.2) ∘ fun b => (b, σ b))
    exact ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq hσh
  · letI := affineTorusAction P D
    refine (quotient_hol_iff (torusAtlas P Λ) (total_isQuotientCoveringMap P D)
      (affineTorusAction_holomorphic P D) (affineQuotientAtlas P D) inv).2 ?_
    have hn := (torus_operations P Λ).2.1
    let _t := (torusAtlas P Λ).charts
    let _o := (affineQuotientAtlas P D).charts
    have h := ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hq
      (ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hTσ (ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hTσ hn))
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (inv ∘ Quotient.mk (MulAction.orbitRel G (B × (V ⧸ Λ))))
    convert h using 1
    funext y
    show affineOrbitMk P D y.1 (σ y.1 + σ y.1 - y.2) = affineOrbitMk P D y.1 (-y.2 + σ y.1 + σ y.1)
    congr 1
    abel
  · exact holComp _ _ _ hsumσ (pairOrbitHomeomorph_symm_hol P D D)
  · have h : (pairOrbitHomeomorph P D D).symm ⟨(affineOrbitMk P D b x, affineOrbitMk P D b y), he⟩ =
        (letI := pairTorusAction P D D; Quotient.mk _ (b, (x, y))) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (pairOrbitHomeomorph_mk P D D b x y).symm
    show sumσ ((pairOrbitHomeomorph P D D).symm _) = _
    rw [h]
    rfl

end

end ComplexGeometry

end
