/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.TorusFamily
import Lib.Geometry.Complex.LinearCovariance
import Lib.Geometry.Complex.AffineSection

/-!
# Affine biholomorphisms

Over a holomorphic map `h` of bases, a covariant real-linear map `A` and a map `t : B → V'`, the
affine map `(b, x) ↦ (h b, A x + t b)` is holomorphic for the period structures exactly when `t`
is a holomorphic affine section (`affine_hol_iff`): in period charts it reads
`(z, w) ↦ (h z, C(z) w + L'(t)(z))` with `C` the descended complexification. For homeomorphic
bases and a real isomorphism the affine map is a biholomorphism with explicit inverse
(`affine_biholomorphic`). When `A` preserves lattices the affine map descends to the torus
families (`affine_torus_holomorphic`, `affine_torus_biholomorphic`); a constant translation part
gives the affine biholomorphisms `(s, [x]) ↦ (b s, [A x + c])` (`Finite.constant_affine`).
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

/-- An affine map over a holomorphic map of bases with covariant linear part is holomorphic
exactly when its translation part is a holomorphic affine section. -/
theorem affine_hol_iff (h : B → B') (hh : Hol a.charts a'.charts h)
    (A : V →L[ℝ] V') (hA : Covariant P P' h A) (t : B → V') :
    Hol (vectorAtlas P).charts (vectorAtlas P').charts
      (fun p : B × V => (h p.1,A p.2+t p.1)) ↔
    HolomorphicAffineSection (a := a) P' h t := by
  let _i := a.charts
  have _j := a.manifold
  let _i' := a'.charts
  have _j' := a'.manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  let _c' := (vectorAtlas P').charts
  have _jc' := (vectorAtlas P').manifold
  have hh' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh
  constructor
  · intro hf Q'
    -- the map `b ↦ (h b, t b)` is holomorphic
    have hσ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E' × F') 1 (fun b : B => (h b, t b)) := by
      have h₁ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E' × F') 1
          ((fun p : B × V => (h p.1, A p.2 + t p.1)) ∘ fun b : B => (b, (0 : V))) :=
        ContMDiff.comp (I' := 𝓘(ℂ, E × F)) hf ((vector_sections_fibres P).1 0)
      convert h₁ using 1
      funext b
      simp
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 _ _
    intro b hb
    let e' := (chartAt E' (h b)).restr (Q'.domain : Set B')
    have he' : e'.source ⊆ Q'.domain := by
      show ((chartAt E' (h b)).restr _).source ⊆ _
      rw [OpenPartialHomeomorph.restr_source, Q'.domain.isOpen.interior_eq]
      exact inter_subset_right
    have hm' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E') 1 B' :=
      restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ, E'))
        (StructureGroupoid.chart_mem_maximalAtlas _ (h b)) Q'.domain.2
    have hψ := periodChart_mem_maximalAtlas P' Q' e' he' hm'
    have hbs : (h b, t b) ∈ (periodChart P' Q' e' he').source := by
      refine ⟨?_, trivial⟩
      show h b ∈ ((chartAt E' (h b)).restr _).source
      rw [OpenPartialHomeomorph.restr_source, Q'.domain.isOpen.interior_eq]
      exact ⟨mem_chart_source E' (h b), hb⟩
    have hψσ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E' × F') 1
        (periodChart P' Q' e' he' ∘ fun b : B => (h b, t b)) b :=
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        ((periodChart P' Q' e' he').open_source.mem_nhds hbs)).comp b (hσ b)
    have hsnd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F') 1
        (Prod.snd ∘ periodChart P' Q' e' he' ∘ fun b : B => (h b, t b)) b :=
      ((contDiff_snd : ContDiff ℂ 1 (Prod.snd : E' × F' → F')).contMDiff.contMDiffAt).comp b hψσ
    exact hsnd.contMDiffWithinAt
  · intro ht p
    have htc : Continuous t :=
      (affineSection_smooth (V := V) (W := W) (F := F) P' h hh t ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V') ∞ t).continuous
    refine ComplexManifold.contMDiffAt_of_chartRep ((hh'.continuous.comp continuous_fst).prodMk
      ((A.continuous.comp continuous_snd).add (htc.comp continuous_fst))).continuousAt ?_
    set Q := frameAt P p.1
    set e := baseChartAt P p.1
    set Q' := frameAt P' (h p.1)
    set e' := baseChartAt P' (h p.1)
    obtain ⟨C, hC, hCeq⟩ := linear_covariance P P' h hh A hA Q Q'
    have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F') 1 C ((Q.domain : Set B) ∩ h ⁻¹' Q'.domain) := hC
    have hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 (fun b => Q'.matrix (h b) (R'.embed (t b)))
        (h ⁻¹' Q'.domain) := ht Q'
    let S := e.target ∩ e.symm ⁻¹' (h ⁻¹' e'.source)
    have hS : IsOpen S := e.isOpen_inter_preimage_symm (e'.open_source.preimage hh'.continuous)
    have hSsub : ∀ z ∈ S, e.symm z ∈ (Q.domain : Set B) ∩ h ⁻¹' Q'.domain := fun z hz =>
      ⟨baseChartAt_source_subset P p.1 (e.map_target hz.1),
        baseChartAt_source_subset P' (h p.1) hz.2⟩
    have hes : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm S :=
      (contMDiffOn_symm_of_mem_maximalAtlas (baseChartAt_mem_maximalAtlas P p.1)).mono
        inter_subset_left
    have hH : ContDiffOn ℂ 1 (e' ∘ h ∘ e.symm) S :=
      ComplexManifold.contDiffOn_chartRep hh' (baseChartAt_mem_maximalAtlas P p.1)
        (baseChartAt_mem_maximalAtlas P' (h p.1))
    have hCe : ContDiffOn ℂ 1 (C ∘ e.symm) S :=
      contMDiffOn_iff_contDiffOn.1 (hC'.comp hes hSsub)
    have hge : ContDiffOn ℂ 1 ((fun b => Q'.matrix (h b) (R'.embed (t b))) ∘ e.symm) S :=
      contMDiffOn_iff_contDiffOn.1 (hg.comp hes fun z hz => (hSsub z hz).2)
    have hO : IsOpen (S ×ˢ (univ : Set F)) := hS.prod isOpen_univ
    have hp : chartAt (E × F) p p ∈ S ×ˢ (univ : Set F) := by
      refine ⟨⟨e.map_source (mem_baseChartAt_source P p.1), ?_⟩, trivial⟩
      show h (e.symm (e p.1)) ∈ e'.source
      rw [e.left_inv (mem_baseChartAt_source P p.1)]
      exact mem_baseChartAt_source P' (h p.1)
    have hrep : ContDiffOn ℂ 1 (fun q : E × F => ((e' ∘ h ∘ e.symm) q.1,
        (C ∘ e.symm) q.1 q.2 +
          ((fun b => Q'.matrix (h b) (R'.embed (t b))) ∘ e.symm) q.1)) (S ×ˢ (univ : Set F)) :=
      (hH.comp contDiffOn_fst fun q hq => hq.1).prodMk
        (((hCe.comp contDiffOn_fst fun q hq => hq.1).clm_apply contDiffOn_snd).add
          (hge.comp contDiffOn_fst fun q hq => hq.1))
    refine (hrep.contDiffAt (hO.mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hp] with q hq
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
    rw [map_add, map_add, ← complexify_embed (R := R) (R' := R') A,
      hCeq _ (hSsub q.1 hq.1), ← frameRealEquiv_apply P Q _ hb,
      ContinuousLinearEquiv.apply_symm_apply]

end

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

/-- The inverse of a covariant real isomorphism is covariant along the inverse map. -/
theorem covariant_symm (h : B ≃ₜ B') (A : V ≃L[ℝ] V')
    (hA : Covariant P P' h A.toContinuousLinearMap) :
    Covariant P' P h.symm A.symm.toContinuousLinearMap := by
  rw [covariance_iff_intertwines] at hA ⊢
  intro b' x'
  have := hA (h.symm b') (A.symm x')
  rw [ContinuousLinearEquiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
  rw [← this, ContinuousLinearEquiv.symm_apply_apply]

/-- The translation part of the inverse of an affine biholomorphism is a holomorphic affine
section. -/
theorem affineSection_symm (h : B ≃ₜ B') (hh : Bihol a.charts a'.charts h) (A : V ≃L[ℝ] V')
    (hA : Covariant P P' h A.toContinuousLinearMap) (t : B → V')
    (ht : HolomorphicAffineSection (a := a) P' h t) :
    HolomorphicAffineSection (a := a') P h.symm (fun b' => -A.symm (t (h.symm b'))) := by
  intro Q
  let _i := a.charts
  let _i' := a'.charts
  have hh₁ : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') 1 h := hh.1
  have hh₂ : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) 1 h.symm := hh.2
  show ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, F) 1 _ _
  refine contMDiffOn_of_locally_contMDiffOn fun b'₀ hb'₀ => ?_
  let Q' := frameAt P' b'₀
  obtain ⟨C, hC, hCeq⟩ := linear_covariance P' P h.symm hh.2 A.symm.toContinuousLinearMap
    (covariant_symm P P' h A hA) Q' Q
  have hC' : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, F' →L[ℂ] F) 1 C
      ((Q'.domain : Set B') ∩ h.symm ⁻¹' Q.domain) := hC
  have hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F') 1 (fun b => Q'.matrix (h b) (R'.embed (t b)))
      (h ⁻¹' Q'.domain) := ht Q'
  have hg' : ContMDiffOn 𝓘(ℂ, E') 𝓘(ℂ, F') 1
      ((fun b => Q'.matrix (h b) (R'.embed (t b))) ∘ h.symm) (Q'.domain : Set B') :=
    hg.comp hh₂.contMDiffOn fun b' hb' => by
      show h (h.symm b') ∈ Q'.domain
      rw [Homeomorph.apply_symm_apply]
      exact hb'
  refine ⟨(Q'.domain : Set B') ∩ h.symm ⁻¹' Q.domain,
    Q'.domain.2.inter (Q.domain.2.preimage h.symm.continuous),
    ⟨mem_frameAt_domain P' b'₀, hb'₀⟩, ?_⟩
  refine ((hC'.mono inter_subset_right).clm_apply
    (hg'.mono fun b' hb' => hb'.2.1)).neg.congr fun b' hb' => ?_
  show Q.matrix (h.symm b') (R.embed (-A.symm (t (h.symm b')))) =
    -(C b' (Q'.matrix (h (h.symm b')) (R'.embed (t (h.symm b')))))
  rw [Homeomorph.apply_symm_apply, ← hCeq b' hb'.2, map_neg, map_neg,
    show A.symm (t (h.symm b')) = A.symm.toContinuousLinearMap (t (h.symm b')) from rfl,
    ← complexify_embed (R := R') (R' := R)]

/-- An affine map with covariant linear isomorphism and holomorphic translation part over a
biholomorphism of bases is a biholomorphism, with explicit inverse. -/
theorem affine_biholomorphic (h : B ≃ₜ B') (hh : Bihol a.charts a'.charts h)
    (A : V ≃L[ℝ] V') (hA : Covariant P P' h A.toContinuousLinearMap)
    (t : B → V') (ht : HolomorphicAffineSection (a := a) P' h t) :
    ∃ f : (B × V) ≃ₜ (B' × V'), Bihol (vectorAtlas P).charts (vectorAtlas P').charts f ∧
      (∀ b x, f (b,x) = (h b,A x+t b)) ∧
      (∀ b x, f.symm (b,x) = (h.symm b,A.symm (x-t (h.symm b)))) := by
  have hf := (affine_hol_iff P P' h hh.1 A.toContinuousLinearMap hA t).2 ht
  have hg := (affine_hol_iff P' P h.symm hh.2 A.symm.toContinuousLinearMap
    (covariant_symm P P' h A hA) (fun b' => -A.symm (t (h.symm b')))).2
    (affineSection_symm P P' h hh A hA t ht)
  have hfun : (fun p : B' × V' => (h.symm p.1, A.symm (p.2 - t (h.symm p.1)))) =
      fun p : B' × V' => (h.symm p.1, A.symm.toContinuousLinearMap p.2 + -A.symm (t (h.symm p.1))) := by
    funext p
    rw [map_sub, sub_eq_add_neg]
    rfl
  have hfc : Continuous (fun p : B × V => (h p.1, A p.2 + t p.1)) := by
    let _c := (vectorAtlas P).charts
    let _c' := (vectorAtlas P').charts
    exact (hf : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E' × F') 1 _).continuous
  have hgc : Continuous (fun p : B' × V' => (h.symm p.1, A.symm (p.2 - t (h.symm p.1)))) := by
    let _c := (vectorAtlas P).charts
    let _c' := (vectorAtlas P').charts
    rw [hfun]
    exact (hg : ContMDiff 𝓘(ℂ, E' × F') 𝓘(ℂ, E × F) 1 _).continuous
  refine ⟨{ toFun := fun p => (h p.1, A p.2 + t p.1)
            invFun := fun p => (h.symm p.1, A.symm (p.2 - t (h.symm p.1)))
            left_inv := fun p => by simp
            right_inv := fun p => by simp
            continuous_toFun := hfc
            continuous_invFun := hgc }, ⟨hf, ?_⟩, fun b x => rfl, fun b x => rfl⟩
  show Hol (vectorAtlas P').charts (vectorAtlas P).charts
    (fun p : B' × V' => (h.symm p.1, A.symm (p.2 - t (h.symm p.1))))
  rw [hfun]
  exact hg

end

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

omit fdE fdW fdF in
/-- The map of torus families induced by an affine map whose linear part preserves lattices. -/
def torusAffine (Λ : Submodule ℤ V) (Λ' : Submodule ℤ V') (h : B → B') (A : V →L[ℝ] V')
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ') (t : B → V') : B × (V ⧸ Λ) → B' × (V' ⧸ Λ') :=
  fun y => (h y.1, Λ.mapQ Λ' ((A : V →ₗ[ℝ] V').restrictScalars ℤ) (fun x hx => hΛ x hx) y.2 +
    Λ'.mkQ (t y.1))

omit fdE fdW fdF in
theorem torusAffine_mk (Λ : Submodule ℤ V) (Λ' : Submodule ℤ V') (h : B → B') (A : V →L[ℝ] V')
    (hΛ : ∀ x ∈ Λ, A x ∈ Λ') (t : B → V') (b : B) (x : V) :
    torusAffine Λ Λ' h A hΛ t (b, Λ.mkQ x) = (h b, Λ'.mkQ (A x + t b)) := by
  simp only [torusAffine, map_add]
  rfl

theorem torusAffine_hol
    (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    (Λ' : Submodule ℤ V') [DiscreteTopology Λ']
    (h : B → B') (hh : Hol a.charts a'.charts h) (A : V →L[ℝ] V')
    (hA : Covariant P P' h A) (hΛ : ∀ x ∈ Λ, A x ∈ Λ')
    (t : B → V') (ht : HolomorphicAffineSection (a := a) P' h t) :
    Hol (torusAtlas P Λ).charts (torusAtlas P' Λ').charts (torusAffine Λ Λ' h A hΛ t) := by
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  refine (quotient_hol_iff (vectorAtlas P) (lattice_isQuotientCoveringMap Λ)
    (fun g => (constant_translation P _).1) (torusAtlas P' Λ') _).2 ?_
  have hf := (affine_hol_iff P P' h hh A hA t).2 ht
  have hcov := torus_cover_holomorphic P' Λ'
  let _c := (vectorAtlas P).charts
  let _c' := (vectorAtlas P').charts
  let _t' := (torusAtlas P' Λ').charts
  have hcomp : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E' × F') 1
      ((fun p : B' × V' => (p.1, Λ'.mkQ p.2)) ∘ fun p : B × V => (h p.1, A p.2 + t p.1)) :=
    ContMDiff.comp (I' := 𝓘(ℂ, E' × F')) hcov hf
  show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E' × F') 1
    (torusAffine Λ Λ' h A hΛ t ∘ fun p : B × V => (p.1, Λ.mkQ p.2))
  convert hcomp using 1
  funext p
  exact torusAffine_mk Λ Λ' h A hΛ t p.1 p.2

/-- An affine map whose linear part preserves lattices descends to a holomorphic map of torus
families. -/
theorem affine_torus_holomorphic
    (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    (Λ' : Submodule ℤ V') [DiscreteTopology Λ']
    (h : B → B') (hh : Hol a.charts a'.charts h) (A : V →L[ℝ] V')
    (hA : Covariant P P' h A) (hΛ : ∀ x ∈ Λ, A x ∈ Λ')
    (t : B → V') (ht : HolomorphicAffineSection (a := a) P' h t) :
    ∃ f : B × (V ⧸ Λ) → B' × (V' ⧸ Λ'),
      Hol (torusAtlas P Λ).charts (torusAtlas P' Λ').charts f ∧
      ∀ b x, f (b,Λ.mkQ x) = (h b,Λ'.mkQ (A x+t b)) :=
  ⟨torusAffine Λ Λ' h A hΛ t, torusAffine_hol P P' Λ Λ' h hh A hA hΛ t ht,
    torusAffine_mk Λ Λ' h A hΛ t⟩

/-- An affine biholomorphism whose linear part identifies the lattices descends to a
biholomorphism of torus families, with explicit inverse. -/
theorem affine_torus_biholomorphic
    (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    (Λ' : Submodule ℤ V') [DiscreteTopology Λ']
    (h : B ≃ₜ B') (hh : Bihol a.charts a'.charts h) (A : V ≃L[ℝ] V')
    (hA : Covariant P P' h A.toContinuousLinearMap)
    (hΛ : ∀ x, x ∈ Λ ↔ A x ∈ Λ')
    (t : B → V') (ht : HolomorphicAffineSection (a := a) P' h t) :
    ∃ f : (B × (V ⧸ Λ)) ≃ₜ (B' × (V' ⧸ Λ')),
      Bihol (torusAtlas P Λ).charts (torusAtlas P' Λ').charts f ∧
      (∀ b x, f (b,Λ.mkQ x) = (h b,Λ'.mkQ (A x+t b))) ∧
      (∀ b x, f.symm (b,Λ'.mkQ x) =
        (h.symm b,Λ.mkQ (A.symm (x-t (h.symm b))))) := by
  have hΛ₁ : ∀ x ∈ Λ, A.toContinuousLinearMap x ∈ Λ' := fun x hx => (hΛ x).1 hx
  have hΛ₂ : ∀ x ∈ Λ', A.symm.toContinuousLinearMap x ∈ Λ := fun x hx => by
    rw [hΛ]
    show A (A.symm x) ∈ Λ'
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hx
  let t' : B' → V := fun b' => -A.symm (t (h.symm b'))
  let f₁ := torusAffine Λ Λ' h A.toContinuousLinearMap hΛ₁ t
  let f₂ := torusAffine Λ' Λ h.symm A.symm.toContinuousLinearMap hΛ₂ t'
  have hf₁ := torusAffine_hol P P' Λ Λ' h hh.1 A.toContinuousLinearMap hA hΛ₁ t ht
  have hf₂ := torusAffine_hol P' P Λ' Λ h.symm hh.2 A.symm.toContinuousLinearMap
    (covariant_symm P P' h A hA) hΛ₂ t' (affineSection_symm P P' h hh A hA t ht)
  have hf₁m : ∀ b x, f₁ (b, Λ.mkQ x) = (h b, Λ'.mkQ (A x + t b)) :=
    torusAffine_mk Λ Λ' h A.toContinuousLinearMap hΛ₁ t
  have hf₂m : ∀ b x, f₂ (b, Λ'.mkQ x) = (h.symm b, Λ.mkQ (A.symm (x - t (h.symm b)))) := by
    intro b x
    show torusAffine Λ' Λ h.symm A.symm.toContinuousLinearMap hΛ₂ t' (b, Λ'.mkQ x) = _
    rw [torusAffine_mk]
    simp only [t', sub_eq_add_neg, map_add, map_neg]
    rfl
  have hc₁ : Continuous f₁ := by
    let _t := (torusAtlas P Λ).charts
    let _t' := (torusAtlas P' Λ').charts
    exact (hf₁ : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E' × F') 1 f₁).continuous
  have hc₂ : Continuous f₂ := by
    let _t := (torusAtlas P Λ).charts
    let _t' := (torusAtlas P' Λ').charts
    exact (hf₂ : ContMDiff 𝓘(ℂ, E' × F') 𝓘(ℂ, E × F) 1 f₂).continuous
  have hl : ∀ y, f₂ (f₁ y) = y := by
    rintro ⟨b, ξ⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
    rw [hf₁m, hf₂m, Homeomorph.symm_apply_apply, add_sub_cancel_right,
      ContinuousLinearEquiv.symm_apply_apply]
  have hr : ∀ y, f₁ (f₂ y) = y := by
    rintro ⟨b, ξ⟩
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ' ξ
    rw [hf₂m, hf₁m, Homeomorph.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      sub_add_cancel]
  let f : (B × (V ⧸ Λ)) ≃ₜ (B' × (V' ⧸ Λ')) :=
    { toFun := f₁
      invFun := f₂
      left_inv := hl
      right_inv := hr
      continuous_toFun := hc₁
      continuous_invFun := hc₂ }
  exact ⟨f, ⟨hf₁, hf₂⟩, hf₁m, hf₂m⟩

end

end ComplexGeometry

end

/-! ### Constant affine biholomorphisms of a torus family -/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Periods
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
/-- A biholomorphism `b` of the base and a covariant real isomorphism `A` preserving `Λ` give,
for every constant `c`, the biholomorphism `(s, [x]) ↦ (b s, [A x + c])` of the torus family, with
inverse `(s, [x]) ↦ (b⁻¹ s, [A⁻¹ (x - c)])`. -/
theorem constant_affine (b : B ≃ₜ B) (hb : Bihol a.charts a.charts b)
    (A : V ≃L[ℝ] V) (hΛ : ∀ x, x ∈ Λ ↔ A x ∈ Λ)
    (hA : Covariant P P b A.toContinuousLinearMap) (c : V) :
    ∃ e : (B × (V ⧸ Λ)) ≃ₜ (B × (V ⧸ Λ)),
      Bihol (torusAtlas P Λ).charts (torusAtlas P Λ).charts e ∧
      (∀ s x, e (s,Λ.mkQ x) = (b s,Λ.mkQ (A x+c))) ∧
      (∀ s x, e.symm (s,Λ.mkQ x) = (b.symm s,Λ.mkQ (A.symm (x-c)))) :=
  affine_torus_biholomorphic P P Λ Λ b hb A hA hΛ (fun _ => c)
    (affineSection_constant (V := V) (W := W) (F := F) (a := a) P b hb.1 c)
end Periods
end ComplexGeometry.Finite
end
