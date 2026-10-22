/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.TorusQuotient
import Lib.Geometry.Complex.Surface.Quotient

/-!
# Projection to the coarse surface and ramification

An equivariant holomorphic map from a free quotient to a Riemann surface descends to a
holomorphic map to the orbit space of the surface (`coarse_projection`). The descended map need
not be a submersion: for the involution `(z, w) ↦ (-z, w + t)` of `ℂ × (ℂ ⧸ Λ)` with
`t ∉ Λ`, `2t ∈ Λ`, the quotient is a complex surface on which `z ↦ z²` is holomorphic but not a
submersion over `0` (`cyclic_translation_ramification`, `ramification_derivative`). The fibre of
the induced map of orbit spaces over the orbit of `s` is the quotient of the fibre over `s` by
the stabilizer of `s` (`orbit_fibre_homeomorph`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

/-! ### Maps with vanishing derivative are not submersions -/

section
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {E' : Type uV} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [Nontrivial E']
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
variable {N : Type v} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') 1 N]

/-- The derivative of a transition between two maximal-atlas charts at a point of its domain. -/
theorem transition_differentiableAt {X : Type w} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P : Type uB} [TopologicalSpace P] [ChartedSpace X P] [IsManifold 𝓘(ℂ, X) 1 P]
    {e e' : OpenPartialHomeomorph P X}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, X) 1 P) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, X) 1 P)
    {y : X} (hy : y ∈ e.target) (hy' : e.symm y ∈ e'.source) :
    DifferentiableAt ℂ (e' ∘ e.symm) y := by
  have hmem : e.symm.trans e' ∈ contDiffGroupoid 1 𝓘(ℂ, X) :=
    (contDiffGroupoid 1 𝓘(ℂ, X)).compatible_of_mem_maximalAtlas he he'
  have h₁ : ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hmem
    simpa [contDiffPregroupoid] using hmem.1
  have hsrc : y ∈ (e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨hy, hy'⟩
  exact (h₁.contDiffAt ((e.symm.trans e').open_source.mem_nhds hsrc)).differentiableAt one_ne_zero

/-- A map whose representation in some charts has vanishing derivative at a point is not a
submersion there. -/
theorem not_isSubmersionAt_of_hasFDerivAt_zero {f : M → N} {x : M}
    {φ₁ : OpenPartialHomeomorph M E} {ψ₁ : OpenPartialHomeomorph N E'}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 M)
    (hψ₁ : ψ₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E') 1 N)
    (hx : x ∈ φ₁.source) (hfx : f x ∈ ψ₁.source)
    (h0 : HasFDerivAt (ψ₁ ∘ f ∘ φ₁.symm) (0 : E →L[ℂ] E') (φ₁ x)) :
    ¬ IsSubmersionAt 𝓘(ℂ, E) 𝓘(ℂ, E') 1 f x := by
  rintro ⟨F', _, _, h⟩
  set φ := h.domChart
  set ψ := h.codChart
  set L := h.equiv
  have hφ := h.domChart_mem_maximalAtlas
  have hψ := h.codChart_mem_maximalAtlas
  have hxφ : x ∈ φ.source := h.mem_domChart_source
  have hfxψ : f x ∈ ψ.source := h.mem_codChart_source
  have hsrc : φ.source ⊆ f ⁻¹' ψ.source := h.source_subset_preimage_source
  have hw : ∀ y ∈ φ.target, ψ (f (φ.symm y)) = (L y).1 := by
    intro y hy
    have hy' : y ∈ (φ.extend 𝓘(ℂ, E)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      simpa using hy
    have := h.writtenInCharts hy'
    simpa using this
  set y₀ := φ₁ x
  have hy₀ : y₀ ∈ φ₁.target := φ₁.map_source hx
  have hy₀s : φ₁.symm y₀ = x := φ₁.left_inv hx
  -- the transitions
  have hTφ : DifferentiableAt ℂ (φ ∘ φ₁.symm) y₀ :=
    transition_differentiableAt hφ₁ hφ hy₀ (by rw [hy₀s]; exact hxφ)
  have hTφi : DifferentiableAt ℂ (φ₁ ∘ φ.symm) (φ x) :=
    transition_differentiableAt hφ hφ₁ (φ.map_source hxφ) (by rw [φ.left_inv hxφ]; exact hx)
  have hTψ : DifferentiableAt ℂ (ψ₁ ∘ ψ.symm) (ψ (f x)) :=
    transition_differentiableAt hψ hψ₁ (ψ.map_source hfxψ) (by rw [ψ.left_inv hfxψ]; exact hfx)
  have hTψi : DifferentiableAt ℂ (ψ ∘ ψ₁.symm) (ψ₁ (f x)) :=
    transition_differentiableAt hψ₁ hψ (ψ₁.map_source hfx) (by rw [ψ₁.left_inv hfx]; exact hfxψ)
  -- the local factorization
  have hfac : (ψ₁ ∘ f ∘ φ₁.symm) =ᶠ[𝓝 y₀]
      (ψ₁ ∘ ψ.symm) ∘ (fun y => (L y).1) ∘ (φ ∘ φ₁.symm) := by
    filter_upwards [(φ₁.isOpen_inter_preimage_symm φ.open_source).mem_nhds
      ⟨hy₀, by show φ₁.symm y₀ ∈ φ.source; rw [hy₀s]; exact hxφ⟩] with y hy
    have h₁ : φ (φ₁.symm y) ∈ φ.target := φ.map_source hy.2
    show ψ₁ (f (φ₁.symm y)) = ψ₁ (ψ.symm (L (φ (φ₁.symm y))).1)
    rw [← hw _ h₁, φ.left_inv hy.2, ψ.left_inv (hsrc hy.2)]
  have hLd : HasFDerivAt (fun y => (L y).1) ((ContinuousLinearMap.fst ℂ E' F').comp (L : E →L[ℂ] E' × F'))
      (φ (φ₁.symm y₀)) :=
    ((ContinuousLinearMap.fst ℂ E' F').comp (L : E →L[ℂ] E' × F')).hasFDerivAt
  have hval : (L (φ (φ₁.symm y₀))).1 = ψ (f x) := by
    rw [hy₀s, ← hw _ (φ.map_source hxφ), φ.left_inv hxφ]
  have hTψ' : DifferentiableAt ℂ (ψ₁ ∘ ψ.symm) (L (φ (φ₁.symm y₀))).1 := by rw [hval]; exact hTψ
  have hD : HasFDerivAt ((ψ₁ ∘ ψ.symm) ∘ (fun y => (L y).1) ∘ (φ ∘ φ₁.symm))
      ((fderiv ℂ (ψ₁ ∘ ψ.symm) (L (φ (φ₁.symm y₀))).1).comp
        (((ContinuousLinearMap.fst ℂ E' F').comp (L : E →L[ℂ] E' × F')).comp
          (fderiv ℂ (φ ∘ φ₁.symm) y₀))) y₀ :=
    hTψ'.hasFDerivAt.comp y₀ (hLd.comp y₀ hTφ.hasFDerivAt)
  have hzero := (h0.congr_of_eventuallyEq hfac.symm).unique hD
  -- the right inverses of the transition derivatives
  have hφr : ∀ e, fderiv ℂ (φ ∘ φ₁.symm) y₀ (fderiv ℂ (φ₁ ∘ φ.symm) (φ x) e) = e := by
    have heq : (φ ∘ φ₁.symm) ∘ (φ₁ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [(φ.isOpen_inter_preimage_symm φ₁.open_source).mem_nhds
        ⟨φ.map_source hxφ, by show φ.symm (φ x) ∈ φ₁.source; rw [φ.left_inv hxφ]; exact hx⟩]
        with z hz
      show φ (φ₁.symm (φ₁ (φ.symm z))) = z
      rw [φ₁.left_inv hz.2, φ.right_inv hz.1]
    have hpt : (φ₁ ∘ φ.symm) (φ x) = y₀ := by
      show φ₁ (φ.symm (φ x)) = φ₁ x
      rw [φ.left_inv hxφ]
    have hTφ' : DifferentiableAt ℂ (φ ∘ φ₁.symm) ((φ₁ ∘ φ.symm) (φ x)) := by rw [hpt]; exact hTφ
    have h₂ := ((hTφ'.hasFDerivAt.comp (φ x) hTφi.hasFDerivAt).congr_of_eventuallyEq heq.symm).unique
      (hasFDerivAt_id (φ x))
    rw [hpt] at h₂
    intro e
    exact congrArg (fun T => T e) h₂
  have hψr : ∀ e, fderiv ℂ (ψ₁ ∘ ψ.symm) (ψ (f x)) (fderiv ℂ (ψ ∘ ψ₁.symm) (ψ₁ (f x)) e) = e := by
    have heq : (ψ₁ ∘ ψ.symm) ∘ (ψ ∘ ψ₁.symm) =ᶠ[𝓝 (ψ₁ (f x))] id := by
      filter_upwards [(ψ₁.isOpen_inter_preimage_symm ψ.open_source).mem_nhds
        ⟨ψ₁.map_source hfx, by show ψ₁.symm (ψ₁ (f x)) ∈ ψ.source; rw [ψ₁.left_inv hfx]; exact hfxψ⟩]
        with z hz
      show ψ₁ (ψ.symm (ψ (ψ₁.symm z))) = z
      rw [ψ.left_inv hz.2, ψ₁.right_inv hz.1]
    have hpt : (ψ ∘ ψ₁.symm) (ψ₁ (f x)) = ψ (f x) := by
      show ψ (ψ₁.symm (ψ₁ (f x))) = ψ (f x)
      rw [ψ₁.left_inv hfx]
    have hTψ'' : DifferentiableAt ℂ (ψ₁ ∘ ψ.symm) ((ψ ∘ ψ₁.symm) (ψ₁ (f x))) := by
      rw [hpt]; exact hTψ
    have h₂ := ((hTψ''.hasFDerivAt.comp (ψ₁ (f x)) hTψi.hasFDerivAt).congr_of_eventuallyEq
      heq.symm).unique (hasFDerivAt_id (ψ₁ (f x)))
    rw [hpt] at h₂
    intro e
    exact congrArg (fun T => T e) h₂
  obtain ⟨v', hv'⟩ := exists_ne (0 : E')
  let b := fderiv ℂ (ψ ∘ ψ₁.symm) (ψ₁ (f x)) v'
  let e₀ := L.symm (b, 0)
  let y := fderiv ℂ (φ₁ ∘ φ.symm) (φ x) e₀
  have hcalc := congrArg (fun T : E →L[ℂ] E' => T y) hzero
  simp only [ContinuousLinearMap.comp_apply] at hcalc
  rw [ContinuousLinearMap.zero_apply] at hcalc
  rw [hφr, ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hval, hψr] at hcalc
  exact hv' hcalc.symm

/-- `z ↦ z ^ m` has vanishing derivative at `0` and is not a submersion there for `m > 1`. -/
theorem ramification_derivative (m : ℕ) (hm : 1 < m) :
    deriv (fun z : ℂ => z^m) 0 = 0 ∧
    ¬ IsSubmersionAt 𝓘(ℂ) 𝓘(ℂ) 1 (fun z : ℂ => z^m) 0 := by
  have hd : deriv (fun z : ℂ => z^m) 0 = 0 := by
    rw [deriv_pow_field, zero_pow (by omega), mul_zero]
  refine ⟨hd, ?_⟩
  have h0 : HasFDerivAt (fun z : ℂ => z ^ m) (0 : ℂ →L[ℂ] ℂ) 0 := by
    have := (hasDerivAt_pow m (0 : ℂ)).hasFDerivAt
    rw [zero_pow (by omega), mul_zero] at this
    simpa using this
  exact not_isSubmersionAt_of_hasFDerivAt_zero (M := ℂ) (N := ℂ)
    (StructureGroupoid.chart_mem_maximalAtlas _ (0 : ℂ))
    (StructureGroupoid.chart_mem_maximalAtlas _ ((0 : ℂ) ^ m))
    (mem_chart_source ℂ (0 : ℂ)) (mem_chart_source ℂ _)
    (by rw [chartAt_self_eq, chartAt_self_eq]; simpa using h0)

end

section
variable {S : Type v} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
variable {G : Type u} [Group G] [MulAction G S] [ContinuousConstSMul G S]
variable [ProperlyDiscontinuousSMul G S]
variable (a : Atlas ℂ S) (hG : ∀ g : G, Hol a.charts a.charts (fun p : S => g • p))
variable {X : Type w} [TopologicalSpace X] [MulAction G X]
variable {H : Type uE} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable (c : Atlas H X) (hX : ∀ g : G, Hol c.charts c.charts (fun x : X => g • x))
variable {Q : Type uB} [TopologicalSpace Q] (q : X → Q) (hq : IsQuotientCoveringMap q G)

/-- An equivariant holomorphic map to the surface descends to a holomorphic map from the free
quotient to the orbit space of the surface. -/
theorem coarse_projection (p : X → S) (hp : Hol c.charts a.charts p)
    (he : ∀ (g : G) (x : X), p (g • x) = g • p x) :
    ∃ f : Q → MulAction.orbitRel.Quotient G S,
      Hol (quotientAtlas c hq hX).charts (surfaceQuotientAtlas a hG).charts f ∧
      ∀ x, f (q x) = Quotient.mk _ (p x) := by
  have hfq : ∀ x, Quotient.mk (MulAction.orbitRel G S) (p (CoveringQuotient.representative hq (q x))) =
      Quotient.mk _ (p x) := by
    intro x
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (hq.apply_eq_iff_mem_orbit.1 (CoveringQuotient.project_representative hq (q x)))
    rw [← hg, he]
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  refine ⟨fun y => Quotient.mk _ (p (CoveringQuotient.representative hq y)), ?_, hfq⟩
  refine (quotient_hol_iff c hq hX (surfaceQuotientAtlas a hG) _).2 ?_
  have h₁ := surface_quotient_holomorphic a hG
  have h₂ : Hol c.charts (surfaceQuotientAtlas a hG).charts
      ((Quotient.mk (MulAction.orbitRel G S)) ∘ p) := by
    let _c := c.charts
    let _i := a.charts
    let _q := (surfaceQuotientAtlas a hG).charts
    exact ContMDiff.comp h₁ hp
  convert h₂ using 1
  funext x
  exact hfq x

end

section
variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X]
variable {B : Type w} [TopologicalSpace B] [MulAction G X] [MulAction G B]
variable [ContinuousConstSMul G X] [ContinuousConstSMul G B]
variable (p : X → B) (hp : Continuous p) (he : ∀ (g : G) (x : X), p (g • x) = g • p x)

/-- The map of orbit spaces induced by an equivariant map. -/
def orbitProjection (p : X → B) (he : ∀ (g : G) (x : X), p (g • x) = g • p x) :
    MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G B :=
  Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel G B) (p x)) fun x y h => by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, by rw [he]⟩)

omit [ContinuousConstSMul G X] [ContinuousConstSMul G B] in
theorem orbitProjection_mk (x : X) :
    orbitProjection p he (Quotient.mk _ x) = Quotient.mk _ (p x) := rfl

/-- The relation on the fibre over `s` given by the stabilizer of `s`. -/
def fibreOrbitRel (s : B) : Setoid (p ⁻¹' {s}) :=
  (MulAction.orbitRel (MulAction.stabilizer G s) X).comap Subtype.val

omit [ContinuousConstSMul G X] [ContinuousConstSMul G B] in
/-- The fibre of the induced map of orbit spaces over the orbit of `s` is the quotient of the
fibre over `s` by the stabilizer of `s`. -/
theorem orbit_fibre_homeomorph [T2Space (MulAction.orbitRel.Quotient G X)]
    (s : B) (hk : IsCompact (p ⁻¹' {s})) :
    ∃ e : Quotient (fibreOrbitRel (G := G) p s) ≃ₜ
        ((orbitProjection p he) ⁻¹' {Quotient.mk _ s}),
      ∀ x : p ⁻¹' {s}, (e (Quotient.mk _ x)).val = Quotient.mk _ x.val := by
  let ι : p ⁻¹' {s} → (orbitProjection p he) ⁻¹' {Quotient.mk _ s} := fun x =>
    ⟨Quotient.mk _ x.val, by
      show Quotient.mk (MulAction.orbitRel G B) (p x.val) = Quotient.mk _ s
      rw [show p x.val = s from x.2]⟩
  have hresp : ∀ x y : p ⁻¹' {s}, (fibreOrbitRel (G := G) p s) x y → ι x = ι y := by
    intro x y h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact Subtype.ext (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g.val, hg⟩))
  let Φ : Quotient (fibreOrbitRel (G := G) p s) → (orbitProjection p he) ⁻¹' {Quotient.mk _ s} :=
    Quotient.lift ι hresp
  have hinj : Function.Injective Φ := by
    intro x y
    induction x using Quotient.inductionOn with
    | h x =>
    induction y using Quotient.inductionOn with
    | h y =>
    intro hxy
    have h₁ : Quotient.mk (MulAction.orbitRel G X) x.val = Quotient.mk _ y.val :=
      congrArg Subtype.val hxy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₁))
    have hgs : g • s = s := by
      have := congrArg p hg
      rw [he, show p y.val = s from y.2, show p x.val = s from x.2] at this
      exact this
    have h' : (fibreOrbitRel (G := G) p s) x y :=
      MulAction.orbitRel_apply.2 ⟨⟨g, hgs⟩, hg⟩
    exact Quotient.sound h'
  have hsurj : Function.Surjective Φ := by
    rintro ⟨x', hx'⟩
    induction x' using Quotient.inductionOn with
    | h x' =>
    have h₁ : Quotient.mk (MulAction.orbitRel G B) (p x') = Quotient.mk _ s := hx'
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h₁))
    refine ⟨Quotient.mk _ ⟨g⁻¹ • x', ?_⟩, Subtype.ext ?_⟩
    · show p (g⁻¹ • x') = s
      rw [he, ← hg, inv_smul_smul]
    · exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹, rfl⟩)
  have hιc : Continuous ι :=
    Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtype_val) _
  have hcont : Continuous Φ := Continuous.quotient_lift hιc hresp
  haveI : CompactSpace (p ⁻¹' {s}) := isCompact_iff_compactSpace.1 hk
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩), fun x => rfl⟩

end

section

/-- The product structure on `ℂ × (ℂ ⧸ Λ)`. -/
def torusProductAtlas (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] : Atlas (ℂ × ℂ) (ℂ × (ℂ ⧸ Λ)) where
  charts := (prodChartedSpace ℂ ℂ ℂ (ℂ ⧸ Λ) : ChartedSpace (ℂ × ℂ) (ℂ × (ℂ ⧸ Λ)))
  manifold := by
    have h : IsManifold (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) 1 (ℂ × (ℂ ⧸ Λ)) := inferInstance
    rw [← modelWithCornersSelf_prod] at h
    exact h

/-- The map `(z, w) ↦ (-z, w + c)` of `ℂ × (ℂ ⧸ Λ)` is holomorphic. -/
theorem involution_hol (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] (c : ℂ ⧸ Λ) :
    Hol (torusProductAtlas Λ).charts (torusProductAtlas Λ).charts
      (fun y : ℂ × (ℂ ⧸ Λ) => (-y.1, y.2 + c)) := by
  let _t := (torusProductAtlas Λ).charts
  show ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) 1 (fun y : ℂ × (ℂ ⧸ Λ) => (-y.1, y.2 + c))
  rw [modelWithCornersSelf_prod]
  exact (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk
    ((contMDiff_add (𝓘(ℂ, ℂ)) 1).comp (contMDiff_snd.prodMk contMDiff_const))

/-- The free involution `(z, w) ↦ (-z, w + t)`, `t ∉ Λ`, `2t ∈ Λ`, defines a complex surface over
which `z ↦ z²` is holomorphic but not a submersion over `0`. -/
theorem cyclic_translation_ramification (Λ : Submodule ℤ ℂ)
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (t : ℂ) (ht : t ∉ Λ) (h2t : t+t ∈ Λ) :
    ∃ A : MulAction (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ)),
    letI := A
    letI := DiscreteQuotient.chartedSpace Λ
    (∀ z w : ℂ, Multiplicative.ofAdd (1 : ZMod 2) • (z,Λ.mkQ w) =
      (-z,Λ.mkQ (w+t))) ∧
    ∃ X : Type, ∃ top : TopologicalSpace X, letI := top
    ∃ c : Atlas (ℂ × ℂ) X, ∃ q : ℂ × (ℂ ⧸ Λ) → X, ∃ p : X → ℂ,
      IsQuotientCoveringMap q (Multiplicative (ZMod 2)) ∧
      Hol (E := ℂ × ℂ) (prodChartedSpace ℂ ℂ ℂ (ℂ ⧸ Λ) : ChartedSpace (ℂ × ℂ) (ℂ × (ℂ ⧸ Λ))) c.charts q ∧
      Hol c.charts (inferInstance : ChartedSpace ℂ ℂ) p ∧
      (∀ z w, p (q (z,w)) = z^2) ∧
      ¬ (letI := c.charts; IsSubmersionAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 1 p (q (0,0))) := by
  classical
  have h2t' : Λ.mkQ t + Λ.mkQ t = 0 := by
    rw [← map_add]
    exact (Submodule.Quotient.mk_eq_zero Λ).2 h2t
  have htne : Λ.mkQ t ≠ 0 := fun h => ht ((Submodule.Quotient.mk_eq_zero Λ).1 h)
  let σ : ℂ × (ℂ ⧸ Λ) → ℂ × (ℂ ⧸ Λ) := fun y => (-y.1, y.2 + Λ.mkQ t)
  have hσσ : ∀ y, σ (σ y) = y := fun y => by
    show (- -y.1, y.2 + Λ.mkQ t + Λ.mkQ t) = y
    rw [neg_neg, add_assoc, h2t', add_zero]
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let act : Multiplicative (ZMod 2) → ℂ × (ℂ ⧸ Λ) → ℂ × (ℂ ⧸ Λ) := fun g y =>
    if Multiplicative.toAdd g = 0 then y else σ y
  let A : MulAction (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ)) :=
    { smul := act
      one_smul := fun y => if_pos rfl
      mul_smul := fun g h y => by
        show act (g * h) y = act g (act h y)
        simp only [act, toAdd_mul]
        rcases h01 (Multiplicative.toAdd g) with hg | hg <;>
          rcases h01 (Multiplicative.toAdd h) with hh | hh <;>
          simp [hg, hh, h11, h10, hσσ] }
  letI := A
  letI _t : ChartedSpace (ℂ × ℂ) (ℂ × (ℂ ⧸ Λ)) := (torusProductAtlas Λ).charts
  have hsmul : ∀ (g : Multiplicative (ZMod 2)) y, g • y = act g y := fun _ _ => rfl
  have hσc : Continuous σ := continuous_fst.neg.prodMk (continuous_snd.add continuous_const)
  haveI : ContinuousConstSMul (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ)) := ⟨fun g => by
    show Continuous (act g)
    by_cases hg : Multiplicative.toAdd g = 0
    · simp only [act, hg, if_true]; exact continuous_id
    · simp only [act, hg, if_false]; exact hσc⟩
  haveI : IsCancelSMul (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ)) := by
    refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun g y hgy => ?_
    by_cases hg : Multiplicative.toAdd g = 0
    · exact hg
    · exfalso
      rw [hsmul] at hgy
      simp only [act, hg, if_false] at hgy
      have h₂ : y.2 + Λ.mkQ t = y.2 := congrArg Prod.snd hgy
      exact htne (add_eq_left.mp h₂)
  haveI : IsClosed (Λ.toAddSubgroup : Set ℂ) := AddSubgroup.isClosed_of_discrete
  haveI : T2Space (ℂ ⧸ Λ) := inferInstanceAs (T2Space (ℂ ⧸ Λ.toAddSubgroup))
  haveI : LocallyCompactSpace (ℂ ⧸ Λ) := inferInstanceAs (LocallyCompactSpace (ℂ ⧸ Λ.toAddSubgroup))
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod 2))
      (ℂ × (ℂ ⧸ Λ)))) (Multiplicative (ZMod 2)) :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have hG : ∀ g : Multiplicative (ZMod 2), Hol (torusProductAtlas Λ).charts
      (torusProductAtlas Λ).charts (fun y : ℂ × (ℂ ⧸ Λ) => g • y) := by
    intro g
    by_cases hg : Multiplicative.toAdd g = 0
    · have : (fun y : ℂ × (ℂ ⧸ Λ) => g • y) = id := funext fun y => by
        rw [hsmul]; simp only [act, hg, if_true]; rfl
      rw [this]
      exact contMDiff_id
    · have : (fun y : ℂ × (ℂ ⧸ Λ) => g • y) = σ := funext fun y => by
        rw [hsmul]; simp only [act, hg, if_false]
      rw [this]
      exact involution_hol Λ (Λ.mkQ t)
  let X := MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ))
  let q : ℂ × (ℂ ⧸ Λ) → X := Quotient.mk _
  let c := quotientAtlas (torusProductAtlas Λ) hq hG
  have hpresp : ∀ y y' : ℂ × (ℂ ⧸ Λ),
      (MulAction.orbitRel (Multiplicative (ZMod 2)) (ℂ × (ℂ ⧸ Λ))) y y' → y.1 ^ 2 = y'.1 ^ 2 := by
    intro y y' h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    rw [hsmul]
    by_cases hg : Multiplicative.toAdd g = 0
    · simp only [act, hg, if_true]
    · simp only [act, hg, if_false, σ, neg_sq]
  let p : X → ℂ := Quotient.lift (fun y : ℂ × (ℂ ⧸ Λ) => y.1 ^ 2) hpresp
  have hpq : ∀ y, p (q y) = y.1 ^ 2 := fun y => rfl
  refine ⟨A, fun z w => ?_, X, inferInstance, c, q, p, hq,
    (quotient_locally_biholomorphic (torusProductAtlas Λ) hq hG).1, ?_, fun z w => rfl, ?_⟩
  · rw [hsmul]
    simp only [act, toAdd_ofAdd, h10, if_false, σ, map_add]
  · refine (quotient_hol_iff (torusProductAtlas Λ) hq hG ⟨chartedSpaceSelf ℂ, inferInstance⟩ p).2 ?_
    show ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) 1 (fun y : ℂ × (ℂ ⧸ Λ) => y.1 ^ 2)
    rw [modelWithCornersSelf_prod]
    exact ((contDiff_id.pow 2).contMDiff).comp contMDiff_fst
  · let _c := c.charts
    have _j := c.manifold
    set x := q (0, 0)
    set r := CoveringQuotient.representative hq x
    have hqr : q r = x := CoveringQuotient.project_representative hq x
    have hr1 : r.1 = 0 := by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hqr))
      rw [← hg, hsmul]
      by_cases hg' : Multiplicative.toAdd g = 0
      · simp only [act, hg', if_true]
      · simp only [act, hg', if_false, σ, neg_zero]
    have hrep : (chartAt ℂ (p x)) ∘ p ∘ (chartAt (ℂ × ℂ) x).symm = fun w : ℂ × ℂ => w.1 ^ 2 := by
      funext w
      show p ((CoveringQuotient.localInverse hq r).symm ((chartAt (ℂ × ℂ) r).symm w)) = w.1 ^ 2
      rw [CoveringQuotient.localInverse_symm]
      rfl
    have hx1 : ((chartAt (ℂ × ℂ) x) x).1 = 0 := by
      show ((chartAt (ℂ × ℂ) r) (CoveringQuotient.localInverse hq r x)).1 = 0
      rw [← hqr, show CoveringQuotient.localInverse hq r (q r) = r from
        hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self]
      exact hr1
    have h0 : HasFDerivAt ((chartAt ℂ (p x)) ∘ p ∘ (chartAt (ℂ × ℂ) x).symm)
        (0 : ℂ × ℂ →L[ℂ] ℂ) ((chartAt (ℂ × ℂ) x) x) := by
      rw [hrep]
      have h1 := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (chartAt (ℂ × ℂ) x) x)).pow 2
      refine h1.congr_fderiv ?_
      ext v <;> simp [hx1]
    exact not_isSubmersionAt_of_hasFDerivAt_zero (M := X) (N := ℂ)
      (StructureGroupoid.chart_mem_maximalAtlas _ x)
      (StructureGroupoid.chart_mem_maximalAtlas _ (p x))
      (mem_chart_source _ x) (mem_chart_source ℂ (p x)) h0

end

end ComplexGeometry

end
