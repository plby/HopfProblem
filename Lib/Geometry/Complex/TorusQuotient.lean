/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineAction

/-!
# Total quotient and projection descent

Let a group act on a torus family by affine torus data, with a quotient covering
`q : B × (V ⧸ Λ) → X`. Invariant holomorphic maps on the base descend to holomorphic maps on `X`
(`total_projection_descent`). When the action on the base is itself a quotient covering
`r : B → Y`, the projection descends to a holomorphic submersion `X → Y` whose fibre over `r b` is
the torus `V ⧸ Λ` through `x ↦ q (b, x)` (`free_base_projection_descent`).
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
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {G : Type u} [Group G] [MulAction G B]
include fdE fdV fdW fdF
variable {Λ : Submodule ℤ V}
variable [T2Space B] [SecondCountableTopology B] [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [T2Space B] [SecondCountableTopology B] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The first coordinate of a translate under the affine torus action. -/
theorem affineTorusAction_fst (D : AffineTorusData P (G := G) Λ) (g : G) (y : B × (V ⧸ Λ)) :
    (letI := affineTorusAction P D; g • y).1 = g • y.1 := rfl

omit [T2Space B] [SecondCountableTopology B] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- A function of the base which is invariant descends through the quotient of the total
space: it factors through the chosen representatives. -/
theorem descent_formula (D : AffineTorusData P (G := G) Λ)
    {X : Type v} [TopologicalSpace X] (q : B × (V ⧸ Λ) → X)
    (hq : letI := affineTorusAction P D; IsQuotientCoveringMap q G)
    {Y : Type w} (f : B → Y) (hi : ∀ (g : G) (b : B), f (g • b) = f b) (y : B × (V ⧸ Λ)) :
    f (letI := affineTorusAction P D; CoveringQuotient.representative hq (q y)).1 = f y.1 := by
  letI := affineTorusAction P D
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
    (hq.apply_eq_iff_mem_orbit.1 (CoveringQuotient.project_representative hq (q y)))
  rw [← hg, affineTorusAction_fst, hi]

/-- An invariant holomorphic map on the base descends to a holomorphic map on the quotient of
the torus family. -/
theorem total_projection_descent (D : AffineTorusData P (G := G) Λ)
    {X : Type v} [TopologicalSpace X] (q : B × (V ⧸ Λ) → X)
    (hq : letI := affineTorusAction P D; IsQuotientCoveringMap q G)
    {Y : Type w} [TopologicalSpace Y]
    {H : Type uE} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (c : Atlas H Y) (f : B → Y) (hf : Hol a.charts c.charts f)
    (hi : ∀ (g : G) (b : B), f (g • b) = f b) :
    letI := affineTorusAction P D
    ∃ p : X → Y,
      Hol (quotientAtlas (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)).charts c.charts p ∧
      ∀ b x, p (q (b,x)) = f b := by
  letI := affineTorusAction P D
  refine ⟨fun x => f (CoveringQuotient.representative hq x).1, ?_,
    fun b x => descent_formula P D q hq f hi (b, x)⟩
  refine (quotient_hol_iff (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D) c _).2 ?_
  have h₁ := (torus_projection P Λ).1
  have h₂ : Hol (torusAtlas P Λ).charts c.charts (f ∘ Prod.fst) := by
    let _i := a.charts
    let _t := (torusAtlas P Λ).charts
    let _c := c.charts
    exact ContMDiff.comp hf h₁
  convert h₂ using 1
  funext y
  exact descent_formula P D q hq f hi y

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
variable [T2Space B] [SecondCountableTopology B] [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- Over a quotient covering of the base, the projection descends to a holomorphic submersion
with torus fibres. -/
theorem free_base_projection_descent (D : AffineTorusData P (G := G) Λ)
    {X : Type v} [TopologicalSpace X] (q : B × (V ⧸ Λ) → X)
    (hq : letI := affineTorusAction P D; IsQuotientCoveringMap q G)
    {Y : Type w} [TopologicalSpace Y] (r : B → Y) (hr : IsQuotientCoveringMap r G) :
    letI := affineTorusAction P D
    ∃ p : X → Y,
      Hol (quotientAtlas (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)).charts
        (quotientAtlas a hr D.base_hol).charts p ∧
      Submersive (quotientAtlas (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)).charts
        (quotientAtlas a hr D.base_hol).charts p ∧
      (∀ b x, p (q (b,x)) = r b) ∧
      ∀ b, ∃ e : (V ⧸ Λ) ≃ₜ (p ⁻¹' {r b}), ∀ x, (e x).val = q (b,x) := by
  letI := affineTorusAction P D
  have hri : ∀ (g : G) (b : B), r (g • b) = r b := fun g b => hr.map_smul g
  let p : X → Y := fun x => r (CoveringQuotient.representative hq x).1
  have hp : ∀ y, p (q y) = r y.1 := fun y => descent_formula P D q hq r hri y
  have hrhol := (quotient_locally_biholomorphic a hr D.base_hol).1
  refine ⟨p, ?_, ?_, fun b x => hp (b, x), ?_⟩
  · -- holomorphy
    refine (quotient_hol_iff (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)
      (quotientAtlas a hr D.base_hol) _).2 ?_
    have h₁ := (torus_projection P Λ).1
    have h₂ : Hol (torusAtlas P Λ).charts (quotientAtlas a hr D.base_hol).charts
        (r ∘ Prod.fst) := by
      let _i := a.charts
      let _t := (torusAtlas P Λ).charts
      let _y := (quotientAtlas a hr D.base_hol).charts
      exact ContMDiff.comp hrhol h₁
    convert h₂ using 1
    funext y
    exact hp y
  · -- the submersion, in charts
    let _i := a.charts
    have _j := a.manifold
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    let _X := (quotientAtlas (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)).charts
    have _jX := (quotientAtlas (torusAtlas P Λ) hq (affineTorusAction_holomorphic P D)).manifold
    let _Y := (quotientAtlas a hr D.base_hol).charts
    have _jY := (quotientAtlas a hr D.base_hol).manifold
    have hq₀ := lattice_isQuotientCoveringMap (B := B) Λ
    letI := fibreTranslation (B := B) Λ.toAddSubgroup
    refine ⟨ULift.{uE} F, inferInstance, inferInstance, fun x => ?_⟩
    set y := CoveringQuotient.representative hq x with hy
    set v := CoveringQuotient.representative hq₀ y with hv
    set b₁ := v.1 with hb₁
    have hqy : q y = x := CoveringQuotient.project_representative hq x
    have hqv : (v.1, Λ.mkQ v.2) = y := CoveringQuotient.project_representative hq₀ y
    let L := CoveringQuotient.localInverse hq y
    let L₀ := CoveringQuotient.localInverse hq₀ v
    set e := baseChartAt P b₁ with he
    let φ := periodChart P (frameAt P b₁) e (baseChartAt_source_subset P _)
    have hchart : chartAt (E × F) x = L.trans (L₀.trans φ) := rfl
    let Lr := CoveringQuotient.localInverse hr b₁
    let cY := Lr.trans (chartAt E b₁)
    have hLs : ∀ w, L.symm w = q w := fun w =>
      congrFun (CoveringQuotient.localInverse_symm hq y) w
    have hL₀s : ∀ w, L₀.symm w = (w.1, Λ.mkQ w.2) := fun w =>
      congrFun (CoveringQuotient.localInverse_symm hq₀ v) w
    have hLrs : ∀ w, Lr.symm w = r w := fun w =>
      congrFun (CoveringQuotient.localInverse_symm hr b₁) w
    -- the projection in the chart
    have hK : ∀ z, p ((chartAt (E × F) x).symm z) = r (e.symm z.1) := by
      intro z
      rw [hchart]
      show p (L.symm (L₀.symm (φ.symm z))) = r (e.symm z.1)
      rw [hLs, hL₀s, hp]
      rfl
    have he_sub : e.source ⊆ (chartAt E b₁).source := by
      show ((chartAt E b₁).restr _).source ⊆ _
      rw [OpenPartialHomeomorph.restr_source]
      exact inter_subset_left
    have he_symm : ∀ z, e.symm z = (chartAt E b₁).symm z := fun z => rfl
    have he_tgt : e.target ⊆ (chartAt E b₁).target := by
      show ((chartAt E b₁).restr _).target ⊆ _
      rw [OpenPartialHomeomorph.restr_target]
      exact inter_subset_left
    -- the codomain chart
    have hcY : cY ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 Y := by
      refine mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · have h₁ := (CoveringQuotient.localInverse_holomorphic hr 1 D.base_hol b₁ :
          ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 Lr Lr.source)
        rw [OpenPartialHomeomorph.trans_source]
        exact (contMDiffOn_of_mem_maximalAtlas (StructureGroupoid.chart_mem_maximalAtlas _ b₁)).comp
          (h₁.mono inter_subset_left) fun w hw => hw.2
      · rw [OpenPartialHomeomorph.trans_target]
        have h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (r ∘ (chartAt E b₁).symm)
            ((chartAt E b₁).target ∩ (chartAt E b₁).symm ⁻¹' Lr.target) :=
          (hrhol : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 r).comp_contMDiffOn
            ((contMDiffOn_symm_of_mem_maximalAtlas
              (StructureGroupoid.chart_mem_maximalAtlas _ b₁)).mono inter_subset_left)
        refine h₂.congr fun w hw => ?_
        show Lr.symm ((chartAt E b₁).symm w) = r ((chartAt E b₁).symm w)
        exact hLrs _
    -- the restricted domain chart
    let Ω := (chartAt (E × F) x).source ∩ (chartAt (E × F) x) ⁻¹'
      ((e.target ∩ e.symm ⁻¹' Lr.target) ×ˢ (univ : Set F))
    have hΩ : IsOpen Ω := (chartAt (E × F) x).isOpen_inter_preimage
      ((e.isOpen_inter_preimage_symm Lr.open_target).prod isOpen_univ)
    have hdom : (chartAt (E × F) x).restr Ω ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × F) 1 X :=
      restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ, E × F))
        (StructureGroupoid.chart_mem_maximalAtlas _ x) hΩ
    have hdom_source : ((chartAt (E × F) x).restr Ω).source = Ω := by
      rw [OpenPartialHomeomorph.restr_source, hΩ.interior_eq]
      exact inter_eq_right.2 inter_subset_left
    have hLx : L x = y := by
      conv_lhs => rw [← hqy]
      exact hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
    have hL₀y : L₀ y = v := by
      conv_lhs => rw [← hqv]
      exact hq₀.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
    have hxΩ : x ∈ Ω := by
      refine ⟨mem_chart_source _ x, ?_⟩
      rw [hchart]
      show φ (L₀ (L x)) ∈ (e.target ∩ e.symm ⁻¹' Lr.target) ×ˢ (univ : Set F)
      rw [hLx, hL₀y]
      refine ⟨⟨e.map_source (mem_baseChartAt_source P b₁), ?_⟩, trivial⟩
      show e.symm (e b₁) ∈ Lr.target
      rw [e.left_inv (mem_baseChartAt_source P b₁)]
      exact hr.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    have hcY_apply : ∀ b' ∈ Lr.target ∩ (chartAt E b₁).source, cY (r b') = chartAt E b₁ b' := by
      intro b' hb'
      show chartAt E b₁ (Lr (r b')) = _
      rw [← hLrs, Lr.right_inv hb'.1]
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ E)
        (ContinuousLinearEquiv.ulift (R₁ := ℂ) (M₁ := F)).symm)
      ((chartAt (E × F) x).restr Ω) cY (by rw [hdom_source]; exact hxΩ) ?_ hdom hcY ?_ ?_
    · have hx' := hxΩ
      have hz := hxΩ.2
      have hpx : p x = r (e.symm ((chartAt (E × F) x x).1)) := by
        rw [← hK, (chartAt (E × F) x).left_inv (mem_chart_source _ x)]
      rw [hpx]
      refine ⟨?_, ?_⟩
      · rw [← hLrs]
        exact Lr.map_target hz.1.2
      · show Lr (r _) ∈ (chartAt E b₁).source
        rw [← hLrs, Lr.right_inv hz.1.2]
        exact he_sub (e.map_target hz.1.1)
    · intro x' hx'
      rw [hdom_source] at hx'
      have hz := hx'.2
      have hpx : p x' = r (e.symm ((chartAt (E × F) x x').1)) := by
        rw [← hK, (chartAt (E × F) x).left_inv hx'.1]
      show p x' ∈ cY.source
      rw [hpx, OpenPartialHomeomorph.trans_source]
      refine ⟨?_, ?_⟩
      · rw [← hLrs]
        exact Lr.map_target hz.1.2
      · show Lr (r _) ∈ (chartAt E b₁).source
        rw [← hLrs, Lr.right_inv hz.1.2]
        exact he_sub (e.map_target hz.1.1)
    · intro z hz
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hz
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Function.comp_apply]
      rw [OpenPartialHomeomorph.restr_target, hΩ.interior_eq] at hz
      have hzΩ := hz.2
      have hz' : z ∈ (e.target ∩ e.symm ⁻¹' Lr.target) ×ˢ (univ : Set F) := by
        have := hzΩ.2
        rwa [mem_preimage, (chartAt (E × F) x).right_inv hz.1] at this
      show cY (p ((chartAt (E × F) x).symm z)) = z.1
      rw [hK, hcY_apply _ ⟨hz'.1.2, he_sub (e.map_target hz'.1.1)⟩, he_symm]
      exact (chartAt E b₁).right_inv (he_tgt hz'.1.1)
  · -- the fibres
    intro b
    have hcancel := hr.isCancelSMul
    let ι : (V ⧸ Λ) → p ⁻¹' {r b} := fun ξ => ⟨q (b, ξ), by
      show p (q (b, ξ)) = r b
      exact hp (b, ξ)⟩
    have hinj : Function.Injective ι := by
      intro ξ ξ' h
      have h' : q (b, ξ) = q (b, ξ') := congrArg Subtype.val h
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1 h')
      have hgb : g • b = b := congrArg Prod.fst hg
      have hg1 : g = 1 := IsCancelSMul.right_cancel g 1 b (by rw [hgb, one_smul])
      rw [hg1, one_smul] at hg
      exact (congrArg Prod.snd hg).symm
    have hsurj : Function.Surjective ι := by
      rintro ⟨x', hx'⟩
      have hx'' : p x' = r b := hx'
      set y' := CoveringQuotient.representative hq x'
      have hqy : q y' = x' := CoveringQuotient.project_representative hq x'
      have hry : r y'.1 = r b := by rw [← hp y', hqy]; exact hx''
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hr.apply_eq_iff_mem_orbit.1 hry.symm)
      refine ⟨(g • y').2, Subtype.ext ?_⟩
      show q (b, (g • y').2) = x'
      have hfst : (g • y').1 = b := by
        rw [affineTorusAction_fst, hg]
      rw [← hqy, ← hq.map_smul g (e := y')]
      exact congrArg q (Prod.ext hfst.symm rfl)
    let ψ := Equiv.ofBijective ι ⟨hinj, hsurj⟩
    have hιc : Continuous ι :=
      (hq.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
    have hψc : Continuous ψ.symm := by
      rw [continuous_iff_continuousAt]
      intro x₁
      obtain ⟨ξ₁, rfl⟩ := hsurj x₁
      let y₁ : B × (V ⧸ Λ) := (b, ξ₁)
      let L := CoveringQuotient.localInverse hq y₁
      let Lr := CoveringQuotient.localInverse hr b
      have hN : IsOpen (L.source ∩ L ⁻¹' (Lr.target ×ˢ (univ : Set (V ⧸ Λ)))) :=
        L.isOpen_inter_preimage (Lr.open_target.prod isOpen_univ)
      have hx₁ : q y₁ ∈ L.source ∩ L ⁻¹' (Lr.target ×ˢ (univ : Set (V ⧸ Λ))) := by
        refine ⟨hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source, ?_⟩
        show L (q y₁) ∈ Lr.target ×ˢ (univ : Set (V ⧸ Λ))
        rw [show L (q y₁) = y₁ from hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self]
        exact ⟨hr.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, trivial⟩
      have hcont : ContinuousAt (fun x'' : p ⁻¹' {r b} => (L x''.val).2) (ι ξ₁) :=
        continuous_snd.continuousAt.comp (ContinuousAt.comp (x := ι ξ₁)
          (L.continuousAt hx₁.1) continuous_subtype_val.continuousAt)
      refine hcont.congr ?_
      · have hmem : Subtype.val ⁻¹' (L.source ∩ L ⁻¹' (Lr.target ×ˢ (univ : Set (V ⧸ Λ)))) ∈
            𝓝 (ι ξ₁) := (hN.preimage continuous_subtype_val).mem_nhds hx₁
        filter_upwards [hmem] with x'' hx''
        refine ((ψ.symm_apply_eq).2 (Subtype.ext ?_)).symm
        have hqL : q (L x''.val) = x''.val := CoveringQuotient.project_localInverse hq y₁ hx''.1
        have hrL : r (L x''.val).1 = r b := by
          rw [← hp, hqL]
          exact x''.2
        have hfst : (L x''.val).1 = b := by
          have hinjOn := Lr.symm.injOn
          rw [OpenPartialHomeomorph.symm_source, CoveringQuotient.localInverse_symm] at hinjOn
          exact hinjOn hx''.2.1 hr.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
            hrL
        show x''.val = q (b, (L x''.val).2)
        conv_lhs => rw [← hqL]
        exact congrArg q (Prod.ext hfst rfl)
    exact ⟨{ toEquiv := ψ, continuous_toFun := hιc, continuous_invFun := hψc }, fun x => rfl⟩

end

end ComplexGeometry

end
