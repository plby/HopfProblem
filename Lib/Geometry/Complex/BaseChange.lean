/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineAction

/-!
# Base coordinate changes, restriction, and pullback

An open subset of a complex manifold carries the restricted complex structure
(`restrictedAtlas`), for which the inclusion is holomorphic. A holomorphic period family pulls
back along a holomorphic map `f : B' → B` (`pullbackFamily`): the planes are `P_{f b'}`, the
local quotient matrices are composed with `f`. The base change `(b', v) ↦ (f b', v)` is
holomorphic between the vector families (`vector_base_change`) and descends to the torus
families (`torus_base_change`). The torus family of the pullback is biholomorphic to the fibre
product `B' ×_B (B × (V ⧸ Λ))` with its transported structure (`pullbackTorus_biholomorphic`),
whose two projections are holomorphic (`pullbackTotal_fst_hol`, `pullbackTotal_snd_hol`) and
whose charts over a base chart read `(b', (f b', [x])) ↦ (ζ b', L_{f b'} x)`
(`pullbackTotal_chart`).
Restricting to an open subset of the base, the torus family of the pulled-back family is
biholomorphic to the open part of the torus family over it (`torus_restriction`): in period
charts over a base chart restricted to the open subset, the inclusion is the identity.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- The complex structure of an open subset. -/
def restrictedAtlas {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type uB} [TopologicalSpace B] (a : Atlas E B) (U : TopologicalSpace.Opens B) :
    Atlas E U where
  charts := letI := a.charts; TopologicalSpace.Opens.instChartedSpace U
  manifold := by
    letI := a.charts
    haveI := a.manifold
    exact (inferInstance : IsManifold 𝓘(ℂ, E) 1 U)

/-- The inclusion of an open subset is holomorphic. -/
theorem restriction_holomorphic {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Type uB} [TopologicalSpace B] (a : Atlas E B) (U : TopologicalSpace.Opens B) :
    Hol (restrictedAtlas a U).charts a.charts (Subtype.val : U → B) := by
  letI := a.charts
  exact contMDiff_subtype_val

/-- A map into an open subset is holomorphic exactly when its composite with the inclusion is. -/
theorem hol_restricted_iff {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type uV} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : Type uB} [TopologicalSpace B] {M : Type u} [TopologicalSpace M]
    (a : Atlas E B) (U : TopologicalSpace.Opens B) (c : Atlas X M) (g : M → U) :
    Hol c.charts (restrictedAtlas a U).charts g ↔ Hol c.charts a.charts (Subtype.val ∘ g) := by
  letI := a.charts
  letI := c.charts
  exact forall_congr' fun x =>
    (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ, X) 𝓘(ℂ, E) 1) g univ x).symm

/-- A holomorphic map is continuous. -/
theorem hol_continuous {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type uV} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {B : Type uB} [TopologicalSpace B] {M : Type u} [TopologicalSpace M]
    (c : ChartedSpace X M) (a : ChartedSpace E B) {f : M → B} (hf : Hol c a f) : Continuous f := by
  letI := a
  letI := c
  exact ContMDiff.continuous hf

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
variable (a' : Atlas E' B') (f : B' → B) (hf : Hol a'.charts a.charts f)
include fdE fdV fdW fdF fdE'

/-- The pullback of a holomorphic period family along a holomorphic map. -/
def pullbackFamily (P : HolomorphicPeriodFamily F a R) (a' : Atlas E' B') (f : B' → B)
    (hf : Hol a'.charts a.charts f) :
    HolomorphicPeriodFamily F a' R where
  plane b := P.plane (f b)
  transverse b := P.transverse (f b)
  rank b := P.rank (f b)
  localQuotient b := by
    obtain ⟨U, hbU, L, hL, hLr⟩ := P.localQuotient (f b)
    refine ⟨⟨f ⁻¹' U, U.isOpen.preimage (hol_continuous a'.charts a.charts hf)⟩, hbU, L ∘ f, ?_,
      fun z hz => hLr (f z) hz⟩
    letI := a.charts
    letI := a'.charts
    have hL' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L U := hL
    have hf' : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) 1 f := hf
    exact hL'.comp hf'.contMDiffOn fun z hz => hz

theorem pullbackFamily_plane (b : B') : (pullbackFamily P a' f hf).plane b = P.plane (f b) := rfl

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable {B' : Type u} [TopologicalSpace B']
variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [fdE' : FiniteDimensional ℂ E']
variable (a' : Atlas E' B') (f : B' → B) (hf : Hol a'.charts a.charts f)
include fdE fdV fdW fdF fdE'
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ]

/-- The fibre product of `f : B' → B` with the torus family `B × (V ⧸ Λ) → B`. -/
def PullbackTorus : Type (max u uB uV) := {p : B' × (B × (V ⧸ Λ)) // p.2.1 = f p.1}

instance pullbackTorusTopology : TopologicalSpace (PullbackTorus f Λ) :=
  inferInstanceAs (TopologicalSpace {p : B' × (B × (V ⧸ Λ)) // p.2.1 = f p.1})

omit fdE fdV fdW fdF fdE' [DiscreteTopology Λ] in
/-- The identification `B' × (V ⧸ Λ) ≅ B' ×_B (B × (V ⧸ Λ))`, `(b, x) ↦ (b, (f b, x))`. -/
def pullbackTorusHomeomorph (hfc : Continuous f) : (B' × (V ⧸ Λ)) ≃ₜ PullbackTorus f Λ where
  toFun p := ⟨(p.1, (f p.1, p.2)), rfl⟩
  invFun p := ((Subtype.val p).1, (Subtype.val p).2.2)
  left_inv p := rfl
  right_inv p := Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.property p).symm rfl))
  continuous_toFun :=
    (continuous_fst.prodMk ((hfc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))

/-- The canonical identification sends `(b, x)` to `(b, (f b, x))`. -/
theorem pullbackTorusHomeomorph_mk (hfc : Continuous f) (b : B') (x : V ⧸ Λ) :
    (pullbackTorusHomeomorph f Λ hfc (b,x)).val = (b,(f b,x)) := rfl

/-- The complex structure of the fibre product, transported from the torus family of the
pullback. -/
def pullbackTotalAtlas (P : HolomorphicPeriodFamily F a R) (a' : Atlas E' B')
    (f : B' → B) (hf : Hol a'.charts a.charts f) (Λ : Submodule ℤ V)
    [DiscreteTopology Λ]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E'] : Atlas (E' × F) (PullbackTorus f Λ) :=
  letI := (torusAtlas (pullbackFamily P a' f hf) Λ).charts
  haveI := (torusAtlas (pullbackFamily P a' f hf) Λ).manifold
  { charts := ManifoldAtlasTransport.chartedSpace (H := E' × F)
      (pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf))
    manifold := ManifoldAtlasTransport.isManifold 𝓘(ℂ, E' × F) 1 _ }

/-- The base change `(b', v) ↦ (f b', v)` of the vector families is holomorphic. -/
theorem vector_base_change :
    Hol (vectorAtlas (pullbackFamily P a' f hf)).charts (vectorAtlas P).charts
      (fun p : B' × V => (f p.1,p.2)) := by
  have hA : Covariant (pullbackFamily P a' f hf) P f (ContinuousLinearMap.id ℝ V) := by
    intro b
    rintro _ ⟨w, hw, rfl⟩
    have hc : complexify R R (ContinuousLinearMap.id ℝ V) w = w := by
      rw [complexify_apply]
      exact R.decompose w
    show complexify R R (ContinuousLinearMap.id ℝ V) w ∈ P.plane (f b)
    rw [hc]
    exact hw
  have ht : ∀ Q' : QuotientFrame P, HolOn a'.charts (inferInstance : ChartedSpace F F)
      (fun b => Q'.matrix (f b) (R.embed ((0 : B' → V) b))) (univ ∩ f ⁻¹' Q'.domain) := by
    intro Q'
    have h0 : (fun b => Q'.matrix (f b) (R.embed ((0 : B' → V) b))) = fun _ => (0 : F) := by
      funext b
      simp
    rw [h0]
    letI := a'.charts
    exact contMDiffOn_const
  intro p
  have h := affine_contMDiffAt (pullbackFamily P a' f hf) P f hf (ContinuousLinearMap.id ℝ V) hA
    0 univ isOpen_univ ht p trivial
  have heq : (fun p : B' × V => (f p.1, ContinuousLinearMap.id ℝ V p.2 + (0 : B' → V) p.1)) =
      fun p : B' × V => (f p.1, p.2) := by
    funext p
    simp
  rw [heq] at h
  exact h

/-- The torus family of the pullback is biholomorphic to the fibre product, through the canonical
identification. -/
theorem pullbackTorus_biholomorphic :
    ∃ e : (B' × (V ⧸ Λ)) ≃ₜ PullbackTorus f Λ,
      Bihol (torusAtlas (pullbackFamily P a' f hf) Λ).charts (pullbackTotalAtlas P a' f hf Λ).charts e ∧
      ∀ b x, (e (b,x)).val = (b,(f b,x)) := by
  let _t := (torusAtlas (pullbackFamily P a' f hf) Λ).charts
  have _j := (torusAtlas (pullbackFamily P a' f hf) Λ).manifold
  let h := pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf)
  let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
  obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
  refine ⟨h, ⟨?_, ?_⟩, fun b x => rfl⟩
  · have hfun : (h : _ → _) = D := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h
    rw [hfun]
    exact D.contMDiff
  · have hfun : (h.symm : _ → _) = D.symm := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm
    rw [hfun]
    exact D.symm.contMDiff

/-- The base change `(b', [x]) ↦ (f b', [x])` of the torus families is holomorphic: it lifts to
the base change of the vector families. -/
theorem torus_base_change :
    Hol (torusAtlas (pullbackFamily P a' f hf) Λ).charts (torusAtlas P Λ).charts
      (fun p => (f p.1, p.2)) := by
  letI := fibreTranslation (B := B') Λ.toAddSubgroup
  refine (quotient_hol_iff (vectorAtlas (pullbackFamily P a' f hf)) (lattice_isQuotientCoveringMap Λ)
    (fun g => (constant_translation (pullbackFamily P a' f hf) _).1) (torusAtlas P Λ) _).2 ?_
  have hv := vector_base_change P a' f hf
  have hcov := torus_cover_holomorphic P Λ
  let _c' := (vectorAtlas (pullbackFamily P a' f hf)).charts
  let _c := (vectorAtlas P).charts
  let _t := (torusAtlas P Λ).charts
  have h : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E × F) 1
      ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun p : B' × V => (f p.1, p.2))) := hcov.comp hv
  exact h

/-- The projection of the fibre product to `B'` is holomorphic. -/
theorem pullbackTotal_fst_hol :
    Hol (pullbackTotalAtlas P a' f hf Λ).charts a'.charts (fun p => p.val.1) := by
  let T := torusAtlas (pullbackFamily P a' f hf) Λ
  let h := pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf)
  have hs : Hol (pullbackTotalAtlas P a' f hf Λ).charts T.charts h.symm := by
    let _t := T.charts
    have _j := T.manifold
    let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
    obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
    have hfun : (h.symm : _ → _) = D.symm := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm
    rw [hfun]
    exact D.symm.contMDiff
  have hp : Hol T.charts a'.charts (Prod.fst : B' × (V ⧸ Λ) → B') := by
    letI := fibreTranslation (B := B') Λ.toAddSubgroup
    exact (quotient_hol_iff (vectorAtlas (pullbackFamily P a' f hf))
      (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation (pullbackFamily P a' f hf) _).1) a' Prod.fst).2
      (vector_projection (pullbackFamily P a' f hf)).1
  let _p := (pullbackTotalAtlas P a' f hf Λ).charts
  let _t := T.charts
  let _a := a'.charts
  have hp' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E') 1 (Prod.fst : B' × (V ⧸ Λ) → B') := hp
  have hs' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm := hs
  show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E') 1 ((Prod.fst : B' × (V ⧸ Λ) → B') ∘ h.symm)
  exact hp'.comp hs'

/-- The projection of the fibre product to the torus family is holomorphic. -/
theorem pullbackTotal_snd_hol :
    Hol (pullbackTotalAtlas P a' f hf Λ).charts (torusAtlas P Λ).charts (fun p => p.val.2) := by
  let T := torusAtlas (pullbackFamily P a' f hf) Λ
  let h := pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf)
  have hs : Hol (pullbackTotalAtlas P a' f hf Λ).charts T.charts h.symm := by
    let _t := T.charts
    have _j := T.manifold
    let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
    obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
    have hfun : (h.symm : _ → _) = D.symm := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm
    rw [hfun]
    exact D.symm.contMDiff
  let _p := (pullbackTotalAtlas P a' f hf Λ).charts
  let _t := T.charts
  let _t' := (torusAtlas P Λ).charts
  have hb : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E × F) 1
      (fun p : B' × (V ⧸ Λ) => (f p.1, p.2)) := torus_base_change P a' f hf Λ
  have hs' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm := hs
  have hc := hb.comp hs'
  show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E × F) 1 (fun p : PullbackTorus f Λ => p.val.2)
  convert hc using 1
  funext p
  exact Prod.ext p.property rfl

/-- The charts of the fibre product over a holomorphic chart `e` of `B'` inside `f⁻¹` of the
domain of a quotient frame `Q`: through a local inverse of the covering they read
`(b, (f b, [x])) ↦ (e b, Q_{f b} x)`, the pullback of the submersion chart. -/
theorem pullbackTotal_chart (Q : QuotientFrame P) (e : OpenPartialHomeomorph B' E')
    (he : e.source ⊆ f ⁻¹' (Q.domain : Set B))
    (heh : HolOn a'.charts (inferInstance : ChartedSpace E' E') e e.source)
    (hei : HolOn (inferInstance : ChartedSpace E' E') a'.charts e.symm e.target)
    (b₀ : B') (hb₀ : b₀ ∈ e.source) (x₀ : V) :
    letI := _root_.ComplexGeometry.fibreTranslation (B := B') Λ.toAddSubgroup
    let hq := _root_.ComplexGeometry.lattice_isQuotientCoveringMap (B := B') Λ
    let l := CoveringQuotient.localInverse hq (b₀,x₀)
    letI := (pullbackTotalAtlas P a' f hf Λ).charts
    ∃ c : OpenPartialHomeomorph (PullbackTorus f Λ) (E' × F),
      c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E' × F) 1 (PullbackTorus f Λ) ∧
      (⟨(b₀,(f b₀,Λ.mkQ x₀)),rfl⟩ : PullbackTorus f Λ) ∈ c.source ∧
      ∀ (b : B') (x : V), b ∈ e.source → (b,x) ∈ l.target →
        (⟨(b,(f b,Λ.mkQ x)),rfl⟩ : PullbackTorus f Λ) ∈ c.source ∧
        c (⟨(b,(f b,Λ.mkQ x)),rfl⟩ : PullbackTorus f Λ) = (e b,Q.matrix (f b) (R.embed x)) := by
  letI := fibreTranslation (B := B') Λ.toAddSubgroup
  intro hq l
  let PB := pullbackFamily P a' f hf
  let T := torusAtlas PB Λ
  let h := pullbackTorusHomeomorph f Λ (hol_continuous a'.charts a.charts hf)
  -- the pulled-back quotient frame and its period chart
  let Q' : QuotientFrame PB :=
    { domain := ⟨f ⁻¹' (Q.domain : Set B),
        Q.domain.isOpen.preimage (hol_continuous a'.charts a.charts hf)⟩
      matrix := fun b => Q.matrix (f b)
      holomorphic := by
        letI := a.charts
        letI := a'.charts
        have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
        have hf' : ContMDiff 𝓘(ℂ, E') 𝓘(ℂ, E) 1 f := hf
        exact hQ.comp hf'.contMDiffOn fun z hz => hz
      surjective := fun b hb => Q.surjective (f b) hb
      kernel := fun b hb => Q.kernel (f b) hb }
  have he' : e.source ⊆ Q'.domain := he
  let φ := periodChart PB Q' e he'
  have hem : (letI := a'.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E') 1 B') := by
    let _i := a'.charts
    have _j := a'.manifold
    exact mem_maximalAtlas_of_contMDiffOn heh hei
  have hφ : (letI := (vectorAtlas PB).charts
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E' × F) 1 (B' × V)) :=
    periodChart_mem_maximalAtlas PB Q' e he' hem
  -- holomorphy of the three pieces
  have hhs : Hol (pullbackTotalAtlas P a' f hf Λ).charts T.charts h.symm := by
    let _t := T.charts
    have _j := T.manifold
    let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
    obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
    have hfun : (h.symm : _ → _) = D.symm := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph_symm, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm
    rw [hfun]
    exact D.symm.contMDiff
  have hh : Hol T.charts (pullbackTotalAtlas P a' f hf Λ).charts h := by
    let _t := T.charts
    have _j := T.manifold
    let _n := ManifoldAtlasTransport.chartedSpace (H := E' × F) h
    obtain ⟨D, hD⟩ := ComplexManifold.transport_biholomorph (E := E' × F) h
    have hfun : (h : _ → _) = D := by
      funext x
      rw [← Diffeomorph.coe_toHomeomorph, hD]
    show ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h
    rw [hfun]
    exact D.contMDiff
  have hl := (quotient_locally_biholomorphic (vectorAtlas PB) hq
    (fun g => (constant_translation PB _).1)).2 (b₀, x₀)
  have hcov := torus_cover_holomorphic PB Λ
  let _p := (pullbackTotalAtlas P a' f hf Λ).charts
  have _jp := (pullbackTotalAtlas P a' f hf Λ).manifold
  let _t := T.charts
  have _jt := T.manifold
  let _c := (vectorAtlas PB).charts
  have _jc := (vectorAtlas PB).manifold
  have hl' : ContMDiffOn 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 l l.source := hl
  have hhs' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h.symm := hhs
  have hh' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 h := hh
  have hcov' : ContMDiff 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1
      (fun p : B' × V => (p.1, Λ.mkQ p.2)) := hcov
  have hlsymm : (l.symm : B' × V → B' × (V ⧸ Λ)) = fun p => (p.1, Λ.mkQ p.2) :=
    CoveringQuotient.localInverse_symm hq (b₀, x₀)
  let c := h.symm.toOpenPartialHomeomorph.trans (l.trans φ)
  have hc₁ : ContMDiffOn 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 c c.source :=
    ((contMDiffOn_of_mem_maximalAtlas hφ).comp (hl'.mono inter_subset_left)
      (fun y hy => hy.2)).comp hhs'.contMDiffOn (fun p hp => hp.2)
  have hc₂ : ContMDiffOn 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 c.symm c.target := by
    have h₁ : ContMDiffOn 𝓘(ℂ, E' × F) 𝓘(ℂ, E' × F) 1 (h ∘ l.symm ∘ φ.symm) φ.target := by
      rw [hlsymm]
      exact hh'.comp_contMDiffOn (hcov'.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ))
    exact h₁.mono fun z hz => hz.1.1
  refine ⟨c, mem_maximalAtlas_of_contMDiffOn hc₁ hc₂, ?_, fun b x hb hbx => ?_⟩
  · have hx₀ : (b₀, x₀) ∈ l.target :=
      hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    have hpt : h.symm (⟨(b₀,(f b₀,Λ.mkQ x₀)),rfl⟩ : PullbackTorus f Λ) = l.symm (b₀, x₀) := by
      rw [hlsymm]
      rfl
    refine ⟨trivial, ?_, ?_⟩
    · show h.symm _ ∈ l.source
      rw [hpt]
      exact l.map_target hx₀
    · show l (h.symm _) ∈ φ.source
      rw [hpt, l.right_inv hx₀]
      exact ⟨hb₀, trivial⟩
  · have hpt : h.symm (⟨(b,(f b,Λ.mkQ x)),rfl⟩ : PullbackTorus f Λ) = l.symm (b, x) := by
      rw [hlsymm]
      rfl
    refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · show h.symm _ ∈ l.source
      rw [hpt]
      exact l.map_target hbx
    · show l (h.symm _) ∈ φ.source
      rw [hpt, l.right_inv hbx]
      exact ⟨hb, trivial⟩
    · show φ (l (h.symm _)) = _
      rw [hpt, l.right_inv hbx]
      rfl

omit fdV fdW fdF in
/-- A holomorphic base coordinate change extends to the product with the fibre. -/
theorem base_coordinate_change (g : E → E') (U : Set E) (hg : ContDiffOn ℂ 1 g U) :
    ContDiffOn ℂ 1 (fun p : E × F => (g p.1,p.2)) (U ×ˢ (univ : Set F)) :=
  (hg.comp contDiffOn_fst fun _ hp => hp.1).prodMk contDiffOn_snd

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

/-- The restriction of a quotient frame to an open subset, as a frame of the pulled-back family. -/
def restrictFrame (U : TopologicalSpace.Opens B) (Q : QuotientFrame P) :
    QuotientFrame (pullbackFamily P (restrictedAtlas a U) Subtype.val
      (restriction_holomorphic a U)) where
  domain := ⟨Subtype.val ⁻¹' (Q.domain : Set B), Q.domain.isOpen.preimage continuous_subtype_val⟩
  matrix u := Q.matrix u.val
  holomorphic := by
    letI := a.charts
    have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
    exact hQ.comp (contMDiff_subtype_val (U := U)).contMDiffOn fun u hu => hu
  surjective u hu := Q.surjective u.val hu
  kernel u hu := Q.kernel u.val hu

/-- Over an open subset, a map `B × V → U × V` which is `(b, v) ↦ (b, v)` over `U` is
holomorphic at points over `U`: in period charts over a base chart restricted to `U` it is the
identity. -/
theorem restrict_vector_hol (U : TopologicalSpace.Opens B) (q₀ : B × V) (hq₀ : q₀.1 ∈ U)
    (g : B × V → U × V) (hg : ∀ q : B × V, q.1 ∈ U → ((g q).1 : B) = q.1 ∧ (g q).2 = q.2)
    (hgc : ContinuousAt g q₀) :
    letI := (vectorAtlas P).charts
    letI := (vectorAtlas (pullbackFamily P (restrictedAtlas a U) Subtype.val
      (restriction_holomorphic a U))).charts
    ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g q₀ := by
  let PU := pullbackFamily P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U)
  let _i := a.charts
  have _ij := a.manifold
  let _iU := (restrictedAtlas a U).charts
  have _iUj := (restrictedAtlas a U).manifold
  let _c := (vectorAtlas P).charts
  have _cj := (vectorAtlas P).manifold
  let _cU := (vectorAtlas PU).charts
  have _cUj := (vectorAtlas PU).manifold
  let Q := frameAt P q₀.1
  let QU := restrictFrame P U Q
  let S : TopologicalSpace.Opens B := Q.domain ⊓ U
  let eB := (chartAt E q₀.1).restr (S : Set B)
  have heBs : eB.source = (chartAt E q₀.1).source ∩ (S : Set B) := by
    rw [OpenPartialHomeomorph.restr_source, S.isOpen.interior_eq]
  have heB : eB.source ⊆ Q.domain := fun b hb => by
    rw [heBs] at hb
    exact hb.2.1
  let u₀ : U := ⟨q₀.1, hq₀⟩
  let eU := (chartAt E u₀).restr (QU.domain : Set U)
  have heUs : eU.source = (chartAt E u₀).source ∩ (QU.domain : Set U) := by
    rw [OpenPartialHomeomorph.restr_source, QU.domain.isOpen.interior_eq]
  have heU : eU.source ⊆ QU.domain := fun u hu => by
    rw [heUs] at hu
    exact hu.2
  have hmB : eB ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B :=
    restr_mem_maximalAtlas _ (StructureGroupoid.chart_mem_maximalAtlas _ q₀.1) S.isOpen
  have hmU : eU ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 U :=
    restr_mem_maximalAtlas _ (StructureGroupoid.chart_mem_maximalAtlas _ u₀) QU.domain.isOpen
  let φ := periodChart P Q eB heB
  let ψ := periodChart PU QU eU heU
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × F) 1 (B × V) :=
    periodChart_mem_maximalAtlas P Q eB heB hmB
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E × F) 1 (U × V) :=
    periodChart_mem_maximalAtlas PU QU eU heU hmU
  have hq₀φ : q₀ ∈ φ.source := by
    refine ⟨?_, trivial⟩
    show q₀.1 ∈ eB.source
    rw [heBs]
    exact ⟨mem_chart_source E q₀.1, mem_frameAt_domain P q₀.1, hq₀⟩
  have hgq₀ : (g q₀).1 = u₀ := Subtype.ext (hg q₀ hq₀).1
  have hgψ : g q₀ ∈ ψ.source := by
    refine ⟨?_, trivial⟩
    show (g q₀).1 ∈ eU.source
    rw [heUs, hgq₀]
    exact ⟨mem_chart_source E u₀, mem_frameAt_domain P q₀.1⟩
  have hkey : ∀ y ∈ φ.source, ψ (g y) = φ y := by
    intro y hy
    have hy' : y.1 ∈ eB.source := hy.1
    rw [heBs] at hy'
    obtain ⟨h1, h2⟩ := hg y hy'.2.2
    show (chartAt E q₀.1 ((g y).1 : B), Q.matrix ((g y).1 : B) (R.embed (g y).2)) =
      (chartAt E q₀.1 y.1, Q.matrix y.1 (R.embed y.2))
    rw [h1, h2]
  refine contMDiffAt_hol_of_charts hφ hψ hq₀φ hgψ hgc ?_
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hq₀φ)] with z hz
  show ψ (g (φ.symm z)) = z
  rw [hkey _ (φ.map_target hz), φ.right_inv hz]

/-- The torus family of the restriction to an open subset is the open part of the torus
family. -/
theorem torus_restriction (U : TopologicalSpace.Opens B) :
    ∃ e : (U × (V ⧸ Λ)) ≃ₜ {p : B × (V ⧸ Λ) // p.1 ∈ U},
      Bihol (torusAtlas (pullbackFamily P (restrictedAtlas a U) Subtype.val
        (restriction_holomorphic a U)) Λ).charts
        (restrictedAtlas (torusAtlas P Λ) ⟨{p : B × (V ⧸ Λ) | p.1 ∈ U},
          U.isOpen.preimage continuous_fst⟩).charts e ∧
      ∀ p, (e p).val = (p.1.val,p.2) := by
  let PU := pullbackFamily P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U)
  let O : TopologicalSpace.Opens (B × (V ⧸ Λ)) :=
    ⟨{p : B × (V ⧸ Λ) | p.1 ∈ U}, U.isOpen.preimage continuous_fst⟩
  let e : (U × (V ⧸ Λ)) ≃ₜ {p : B × (V ⧸ Λ) // p.1 ∈ U} :=
    { toFun := fun p => ⟨((p.1 : B), p.2), p.1.2⟩
      invFun := fun p => (⟨(Subtype.val p).1, Subtype.property p⟩, (Subtype.val p).2)
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd).subtype_mk _
      continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val) }
  refine ⟨e, ⟨?_, ?_⟩, fun p => rfl⟩
  · letI := fibreTranslation (B := U) Λ.toAddSubgroup
    refine (quotient_hol_iff (vectorAtlas PU) (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation PU _).1) _ _).2 ?_
    refine (hol_restricted_iff (torusAtlas P Λ) O (vectorAtlas PU) _).2 ?_
    have h1 := vector_base_change P (restrictedAtlas a U) Subtype.val (restriction_holomorphic a U)
    have h2 := torus_cover_holomorphic P Λ
    let _1 := (vectorAtlas PU).charts
    let _2 := (vectorAtlas P).charts
    let _3 := (torusAtlas P Λ).charts
    have h1' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun p : U × V => ((p.1 : B), p.2)) := h1
    have h2' : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun p : B × V => (p.1, Λ.mkQ p.2)) := h2
    exact h2'.comp h1'
  · let _1 := (torusAtlas P Λ).charts
    have _1m := (torusAtlas P Λ).manifold
    let _2 := (restrictedAtlas (torusAtlas P Λ) O).charts
    have _2m := (restrictedAtlas (torusAtlas P Λ) O).manifold
    let _3 := (vectorAtlas P).charts
    have _3m := (vectorAtlas P).manifold
    let _4 := (vectorAtlas PU).charts
    have _4m := (vectorAtlas PU).manifold
    let _5 := (torusAtlas PU Λ).charts
    have _5m := (torusAtlas PU Λ).manifold
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun p : O => e.symm p)
    intro p
    have hb₀ : (Subtype.val p).1 ∈ U := Subtype.property p
    obtain ⟨v₀, hv₀⟩ := Λ.mkQ_surjective (Subtype.val p).2
    letI := fibreTranslation (B := B) Λ.toAddSubgroup
    have hq := lattice_isQuotientCoveringMap (B := B) Λ
    let q₀ : B × V := ((Subtype.val p).1, v₀)
    have hq₀ : (fun y : B × V => (y.1, Λ.mkQ y.2)) q₀ = Subtype.val p := Prod.ext rfl hv₀
    let L := CoveringQuotient.localInverse hq q₀
    have hLhol := (quotient_locally_biholomorphic (vectorAtlas P) hq
      (fun g => (constant_translation P _).1)).2 q₀
    have hpL : Subtype.val p ∈ L.source := by
      rw [← hq₀]
      exact hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hLq : L (Subtype.val p) = q₀ := by
      rw [← hq₀]
      exact hq.isCoveringMap.isLocalHomeomorph.localInverseAt_apply_self
    classical
    let ret : B → U := fun b => if h : b ∈ U then ⟨b, h⟩ else ⟨_, hb₀⟩
    let g : B × V → U × V := fun y => (ret y.1, y.2)
    have hg : ∀ y : B × V, y.1 ∈ U → ((g y).1 : B) = y.1 ∧ (g y).2 = y.2 :=
      fun y hy => ⟨by simp [g, ret, hy], rfl⟩
    have hgc : ContinuousAt g (L (Subtype.val p)) := by
      rw [hLq]
      refine ContinuousAt.prodMk ?_ continuousAt_snd
      refine ContinuousAt.comp (f := Prod.fst) (g := ret) ?_ continuousAt_fst
      refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2 ?_
      refine continuousAt_id.congr ?_
      filter_upwards [U.isOpen.mem_nhds hb₀] with b hb
      have hb' : b ∈ U := hb
      simp only [ret, Function.comp_apply, id_eq, dif_pos hb']
    have h1 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (Subtype.val : O → B × (V ⧸ Λ)) p :=
      restriction_holomorphic (torusAtlas P Λ) O p
    have h2 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 L (Subtype.val p) :=
      hLhol.contMDiffAt (L.open_source.mem_nhds hpL)
    have h3 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 g (L (Subtype.val p)) :=
      restrict_vector_hol P U (L (Subtype.val p)) (by rw [hLq]; exact hb₀) g hg hgc
    have h4 : ContMDiffAt 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1 (fun y : U × V => (y.1, Λ.mkQ y.2))
        (g (L (Subtype.val p))) := torus_cover_holomorphic PU Λ _
    refine (h4.comp p (h3.comp p (h2.comp p h1))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_subtype_val.continuousAt (x := p)).preimage_mem_nhds
      (L.open_source.mem_nhds hpL)] with p' hp'
    have hc : (fun y : B × V => (y.1, Λ.mkQ y.2)) (L (Subtype.val p')) = Subtype.val p' :=
      CoveringQuotient.project_localInverse hq q₀ hp'
    have h1' : (L (Subtype.val p')).1 = (Subtype.val p').1 := congrArg Prod.fst hc
    have h2' : Λ.mkQ (L (Subtype.val p')).2 = (Subtype.val p').2 := congrArg Prod.snd hc
    have hU' : (L (Subtype.val p')).1 ∈ U := h1' ▸ Subtype.property p'
    show (⟨(Subtype.val p').1, Subtype.property p'⟩, (Subtype.val p').2) =
      ((g (L (Subtype.val p'))).1, Λ.mkQ (g (L (Subtype.val p'))).2)
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact ((hg _ hU').1.trans h1').symm
    · exact h2'.symm

end

end ComplexGeometry

end
