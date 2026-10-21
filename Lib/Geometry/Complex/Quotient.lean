/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Atlas
import Lib.Topology.Covering.Quotient
import Lib.Topology.Covering.InvariantSubset

/-!
# Holomorphic quotients by free properly discontinuous actions

The quotient of a complex manifold by a holomorphic quotient covering map carries the complex
structure `CoveringQuotient.chartedSpace`, for which the projection is a holomorphic local
diffeomorphism (`quotient_isManifold`, with the sheets `quotientSheet`); this structure is
characterized by that property (`quotient_atlas_unique`). Holomorphic maps out of the quotient
are those whose composite with the projection is holomorphic (`holomorphic_quotient_iff`),
invariant holomorphic maps descend uniquely (`holomorphic_descent`), continuous lifts of
holomorphic maps are holomorphic (`holomorphic_lift`), the quotient of an invariant open subset
carries the restricted structure (`quotient_restriction`), and biholomorphic coverings with the
same orbits have biholomorphic quotients (`quotient_comparison`). Any continuous open surjection
with the orbits as fibres is a model of the orbit space (`orbitHomeomorph`); for a free action with
disjoint sheets it is a quotient covering map (`fixedCarrier_cover`) and its target is a complex
manifold (`fixedCarrier_holomorphic`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace ComplexManifold

/-! ## Holomorphic quotient and uniqueness -/


section N08
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {Q : Type w} [TopologicalSpace Q] {G : Type a} [Group G] [MulAction G M]
  {q : M → Q}

set_option linter.overlappingInstances false in
/-- The sheet of the quotient covering over a point: the inverse of the local inverse of the
projection, as a partial biholomorphism. -/
def quotientSheet [IsManifold 𝓘(ℂ, E) 1 M] (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) (x : M) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M Q 1 :=
  letI := CoveringQuotient.chartedSpace (E := E) hq
  { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
    open_source := (CoveringQuotient.localInverse hq x).open_target
    open_target := (CoveringQuotient.localInverse hq x).open_source
    contMDiffOn_toFun := by
      change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (CoveringQuotient.localInverse hq x).symm
        (CoveringQuotient.localInverse hq x).target
      rw [CoveringQuotient.localInverse_symm]
      exact (CoveringQuotient.contMDiff_project hq 1 hG).contMDiffOn
    contMDiffOn_invFun := CoveringQuotient.localInverse_holomorphic hq 1 hG x }

/-- The quotient of a complex manifold by a holomorphic quotient covering is a complex manifold,
and the projection is a holomorphic local diffeomorphism. -/
theorem quotient_isManifold (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold 𝓘(ℂ, E) 1 Q ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  refine ⟨CoveringQuotient.isManifold hq 1 hG, fun x => ?_⟩
  refine ⟨quotientSheet hq hG x,
    hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, fun y _ => ?_⟩
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

/-- Two complex structures on the quotient for which the projection is a holomorphic local
diffeomorphism have the same maximal atlas. -/
theorem quotient_atlas_unique (c₁ c₂ : ChartedSpace E Q)
    (hq : Function.Surjective q)
    (h₁ : letI := c₁; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q)
    (h₂ : letI := c₂; IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 q)
    (hm₁ : letI := c₁; IsManifold 𝓘(ℂ, E) 1 Q)
    (hm₂ : letI := c₂; IsManifold 𝓘(ℂ, E) 1 Q) :
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c₁ =
      maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) c₂ := by
  have h₁c : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ _ E _ _ E _ 𝓘(ℂ, E) Q _ c₁ 1 q := by
    let _i := c₁; exact IsLocalDiffeomorph.contMDiff h₁
  have h₂c : @ContMDiff ℂ _ E _ _ E _ 𝓘(ℂ, E) M _ _ E _ _ E _ 𝓘(ℂ, E) Q _ c₂ 1 q := by
    let _i := c₂; exact IsLocalDiffeomorph.contMDiff h₂
  refine maxAtlas_eq_of_contMDiff_id c₁ c₂ hm₁ hm₂ ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    exact @contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ M _ _ Q _ c₁ 1 E _ _ Q _ c₂
      q id x (h₁ x) (h₂c x)
  · intro y
    obtain ⟨x, rfl⟩ := hq y
    exact @contMDiffAt_of_comp_isLocalDiffeomorphAt E _ _ E _ _ M _ _ Q _ c₂ 1 E _ _ Q _ c₁
      q id x (h₂ x) (h₁c x)

/-- The sheet over `x` is the inverse of the local inverse of the projection. -/
theorem quotientSheet_representation (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) (x : M) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    (quotientSheet hq hG x).toPartialEquiv =
      (CoveringQuotient.localInverse hq x).symm.toPartialEquiv := rfl
end N08

/-! ## Restriction of local diffeomorphisms to open subsets -/

section RestrictOpens
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {N : Type a} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) 1 N]

/-- A holomorphic local diffeomorphism restricts to a holomorphic local diffeomorphism between
open subsets, the first mapped into the second. -/
theorem IsLocalDiffeomorph.restrictOpens {φ : M → N}
    (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) 1 φ) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (hUV : ∀ x ∈ U, φ x ∈ V) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (fun u : U => (⟨φ u, hUV u u.2⟩ : V)) := by
  classical
  intro u
  obtain ⟨S, hu, heq⟩ := hφ u
  -- the restricted map and its inverse on the sheet `S`
  let ψ : U → V := fun u => ⟨φ u, hUV u u.2⟩
  let ψ' : V → U := fun v =>
    if h : S.toPartialEquiv.symm v ∈ U then ⟨S.toPartialEquiv.symm v, h⟩ else u
  have hψ'val : ∀ v : V, S.toPartialEquiv.symm v ∈ U → (ψ' v : M) = S.toPartialEquiv.symm v :=
    fun v h => by rw [show ψ' v = ⟨S.toPartialEquiv.symm v, h⟩ from dif_pos h]
  let src : Set U := {w | (w : M) ∈ S.source}
  let tgt : Set V := {v | (v : N) ∈ S.target ∧ S.toPartialEquiv.symm v ∈ U}
  have hsrc : IsOpen src := S.open_source.preimage continuous_subtype_val
  have htgt : IsOpen tgt := by
    have : IsOpen (S.target ∩ S.toPartialEquiv.symm ⁻¹' (U : Set M)) :=
      S.toOpenPartialHomeomorph.isOpen_inter_preimage_symm U.isOpen
    exact this.preimage continuous_subtype_val
  have hSU : ∀ w : U, (w : M) ∈ S.source → φ w = S w := fun w hw => heq hw
  have hinv_mem : ∀ v : V, (v : N) ∈ S.target → S.toPartialEquiv.symm v ∈ U →
      (ψ' v : M) ∈ S.source :=
    fun v hv h => by rw [hψ'val v h]; exact S.map_target hv
  have hcont' : ∀ v ∈ tgt, ContinuousAt ψ' v := by
    intro v hv
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have h1 : ContinuousAt (S.toPartialEquiv.symm ∘ (Subtype.val : V → N)) v :=
      (S.contMDiffOn_invFun.continuousOn.continuousAt (S.open_target.mem_nhds hv.1)).comp
        continuous_subtype_val.continuousAt
    refine h1.congr ?_
    filter_upwards [htgt.mem_nhds hv] with w hw
    exact (hψ'val w hw.2).symm
  refine ⟨{ toFun := ψ
            invFun := ψ'
            source := src
            target := tgt
            map_source' := fun w hw => ?_
            map_target' := fun v hv => ?_
            left_inv' := fun w hw => ?_
            right_inv' := fun v hv => ?_
            open_source := hsrc
            open_target := htgt
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, hu, fun _ _ => rfl⟩
  · have h1 : (ψ w : N) = S w := hSU w hw
    refine ⟨by rw [h1]; exact S.map_source hw, ?_⟩
    show S.toPartialEquiv.symm (ψ w) ∈ U
    rw [h1, S.left_inv hw]; exact w.2
  · exact hinv_mem v hv.1 hv.2
  · apply Subtype.ext
    show (ψ' (ψ w) : M) = w
    have h1 : (ψ w : N) = S w := hSU w hw
    have h2 : S.toPartialEquiv.symm (ψ w) ∈ U := by rw [h1, S.left_inv hw]; exact w.2
    rw [hψ'val _ h2, h1]
    exact S.left_inv hw
  · apply Subtype.ext
    show φ (ψ' v) = v
    rw [hSU _ (hinv_mem v hv.1 hv.2), hψ'val v hv.2]
    exact S.right_inv hv.1
  · intro w _
    apply ContMDiffAt.contMDiffWithinAt
    refine contMDiffAt_of_isLocalDiffeomorphAt_comp (open_inclusion V (ψ w))
      ((hφ.contMDiff.continuous.comp continuous_subtype_val).subtype_mk
        (fun u => hUV u u.2)).continuousAt ?_
    exact (hφ.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  · intro v hv
    apply ContMDiffAt.contMDiffWithinAt
    refine contMDiffAt_of_isLocalDiffeomorphAt_comp (open_inclusion U (ψ' v)) (hcont' v hv) ?_
    have h1 : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (S.toPartialEquiv.symm ∘ (Subtype.val : V → N)) v :=
      (S.contMDiffOn_invFun.contMDiffAt (S.open_target.mem_nhds hv.1)).comp v
        contMDiff_subtype_val.contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [htgt.mem_nhds hv] with w hw
    exact hψ'val w hw.2

end RestrictOpens

/-! ## Holomorphic descent and restriction -/

section N09
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {Q : Type a} [TopologicalSpace Q] {G : Type b} [Group G] [MulAction G M]
  {Z : Type c} [TopologicalSpace Z] [ChartedSpace F Z]
  {q : M → Q} (hq : IsQuotientCoveringMap q G)
  (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x))

include hG

/-- A map out of the quotient is holomorphic exactly when its composite with the projection
is. -/
theorem holomorphic_quotient_iff (f : Q → Z) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f ↔
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (f ∘ q) := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  constructor
  · intro hf
    exact hf.comp (CoveringQuotient.contMDiff_project hq 1 hG)
  · intro hf
    exact CoveringQuotient.contMDiff_of_comp hq 𝓘(ℂ, F) 1 hf

/-- A map out of the quotient is holomorphic on an open set exactly when its composite with the
projection is holomorphic on the preimage. -/
theorem holomorphic_quotient_on_iff (O : Set Q) (hO : IsOpen O) (f : Q → Z) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f O ↔
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) 1 (f ∘ q) (q ⁻¹' O) := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  constructor
  · intro hf
    exact hf.comp (CoveringQuotient.contMDiff_project hq 1 hG).contMDiffOn (mapsTo_preimage q O)
  · intro hf
    exact CoveringQuotient.contMDiffOn_of_comp hq 𝓘(ℂ, F) 1 hO hf

/-- A continuous map into the covering manifold is holomorphic as soon as its projection is. -/
theorem holomorphic_lift (f : Z → M) (hf : Continuous f)
    (h : letI := CoveringQuotient.chartedSpace (E := E) hq
      ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 (q ∘ f)) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) 1 f := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  exact contMDiff_of_isLocalDiffeomorph_comp (quotient_isManifold hq hG).2 hf h

/-- An invariant holomorphic map descends uniquely to a holomorphic map on the quotient. -/
theorem holomorphic_descent (f : M → Z)
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f) (hinv : ∀ g : G, ∀ x, f (g • x) = f x) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    ∃! Φ : Q → Z, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) 1 Φ ∧ ∀ x, Φ (q x) = f x := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  let Φ : Q → Z := fun y => f (CoveringQuotient.representative hq y)
  have hΦ : ∀ x, Φ (q x) = f x := by
    intro x
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
      (hq.apply_eq_iff_mem_orbit.1 (CoveringQuotient.project_representative hq (q x)))
    show f (CoveringQuotient.representative hq (q x)) = f x
    rw [← hg, hinv]
  refine ⟨Φ, ⟨?_, hΦ⟩, ?_⟩
  · rw [holomorphic_quotient_iff hq hG]
    exact hf.congr fun x => hΦ x
  · rintro Φ' ⟨-, hΦ'⟩
    funext y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [hΦ', hΦ]
end N09

section N09Further
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {Q : Type w} [TopologicalSpace Q] {G : Type a} [Group G] [MulAction G M]
  {q : M → Q}

/-- The quotient of an invariant open subset carries the restricted structure of the quotient. -/
theorem quotient_restriction (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x))
    (W : TopologicalSpace.Opens M) [MulAction G W]
    (hcompat : ∀ (g : G) (x : W), ((g • x : W) : M) = g • (x : M)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    let O : TopologicalSpace.Opens Q := ⟨q '' (W : Set M), hq.isCoveringMap.isOpenMap _ W.isOpen⟩
    letI : ChartedSpace E (W : Set M) := inferInstanceAs (ChartedSpace E W)
    let hr := InvariantSubsetQuotient.imageProject_isQuotientCoveringMap hq hcompat
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
      (CoveringQuotient.chartedSpace (E := E) hr) =
    maxAtlas (contDiffGroupoid 1 𝓘(ℂ, E)) (inferInstance : ChartedSpace E O) := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  intro O
  letI _j : ChartedSpace E (W : Set M) := inferInstanceAs (ChartedSpace E W)
  intro hr
  -- the deck transformations of `W` are holomorphic
  have hGW : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : W => g • x) := by
    intro g
    rw [holomorphic_into_open_iff]
    exact ((hG g).comp contMDiff_subtype_val).congr fun x => hcompat g x
  have hW : @IsManifold ℂ _ E _ _ E _ 𝓘(ℂ, E) 1 (W : Set M) _ _j :=
    inferInstanceAs (IsManifold 𝓘(ℂ, E) 1 W)
  -- the restricted projection is a holomorphic local diffeomorphism for the restricted
  -- structure of the quotient
  have hQ : IsManifold 𝓘(ℂ, E) 1 Q := (quotient_isManifold hq hG).1
  have hres : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1
      (fun u : W => (⟨q u, u, u.2, rfl⟩ : O)) :=
    IsLocalDiffeomorph.restrictOpens (quotient_isManifold hq hG).2 W O fun x hx => ⟨x, hx, rfl⟩
  exact quotient_atlas_unique (CoveringQuotient.chartedSpace (E := E) hr)
    (TopologicalSpace.Opens.instChartedSpace O)
    InvariantSubsetQuotient.imageProject_surjective
    (quotient_isManifold hr hGW).2 hres (quotient_isManifold hr hGW).1
    (inferInstanceAs (IsManifold 𝓘(ℂ, E) 1 O))

/-- Two holomorphic quotient coverings whose covering manifolds are biholomorphic by a map
identifying the orbits have biholomorphic quotients, by a unique biholomorphism compatible with
the projections. -/
theorem quotient_comparison {N : Type b} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℂ, E) 1 N] {Q' : Type c} [TopologicalSpace Q']
    {G' : Type d} [Group G'] [MulAction G' N] {q' : N → Q'}
    (hq : IsQuotientCoveringMap q G) (hq' : IsQuotientCoveringMap q' G')
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x))
    (hG' : ∀ g : G', ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : N => g • x))
    (a : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) M N 1)
    (horbit : ∀ x y, q x = q y ↔ q' (a x) = q' (a y)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    letI := CoveringQuotient.chartedSpace (E := E) hq'
    ∃! d : Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) Q Q' 1, ∀ x, d (q x) = q' (a x) := by
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  let _i' := CoveringQuotient.chartedSpace (E := E) hq'
  -- the descended map and its inverse
  obtain ⟨d, ⟨hdc, hd⟩, -⟩ := holomorphic_descent hq hG (q' ∘ a)
    ((CoveringQuotient.contMDiff_project hq' 1 hG').comp a.contMDiff)
    (fun g x => (horbit _ _).1 (hq.map_smul g))
  obtain ⟨d', ⟨hd'c, hd'⟩, -⟩ := holomorphic_descent hq' hG' (q ∘ a.symm)
    ((CoveringQuotient.contMDiff_project hq 1 hG).comp a.symm.contMDiff)
    (fun g y => (horbit _ _).2 (by simpa using hq'.map_smul g (e := y)))
  have hdd' : ∀ y, d (d' y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hq'.surjective y
    show d (d' (q' x)) = q' x
    rw [hd', Function.comp_apply, hd, Function.comp_apply, Diffeomorph.apply_symm_apply]
  have hd'd : ∀ y, d' (d y) = y := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    show d' (d (q x)) = q x
    rw [hd, Function.comp_apply, hd', Function.comp_apply, Diffeomorph.symm_apply_apply]
  let dEquiv : Q ≃ Q' := ⟨d, d', hd'd, hdd'⟩
  refine ⟨⟨dEquiv, hdc, hd'c⟩, hd, ?_⟩
  intro d₂ hd₂
  apply Diffeomorph.ext
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  rw [hd₂]
  exact (hd x).symm
end N09Further

/-! ## Fixed quotient carrier -/

section N10
variable {M : Type u} [TopologicalSpace M] {Q : Type v} [TopologicalSpace Q]
  {G : Type w} [Group G] [MulAction G M] [ContinuousConstSMul G M]
  (p : M → Q) (hp : Continuous p) (ho : IsOpenMap p) (hs : Function.Surjective p)
  (horbit : ∀ x y : M, p x = p y ↔ ∃ g : G, y = g • x)

/-- The homeomorphism from the orbit space onto a given quotient carrier of the action. -/
def orbitHomeomorph (p : M → Q) (hp : Continuous p) (ho : IsOpenMap p)
    (hs : Function.Surjective p) (horbit : ∀ x y : M, p x = p y ↔ ∃ g : G, y = g • x) :
    MulAction.orbitRel.Quotient G M ≃ₜ Q := by
  have hwd : ∀ x y : M, MulAction.orbitRel G M x y → p x = p y := by
    intro x y hxy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxy)
    exact ((horbit y x).2 ⟨g, hg.symm⟩).symm
  let f : MulAction.orbitRel.Quotient G M → Q := Quotient.lift p hwd
  have hinj : Function.Injective f := by
    rintro ⟨x⟩ ⟨y⟩ hxy
    obtain ⟨g, hg⟩ := (horbit x y).1 hxy
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨g⁻¹, by
      rw [hg, inv_smul_smul]⟩))
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Quotient.mk _ x, rfl⟩
  have hcont : Continuous f := continuous_quot_lift _ hp
  have hopen : IsOpenMap f := by
    intro U hU
    have : f '' U = p '' (Quotient.mk (MulAction.orbitRel G M) ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := Quotient.exists_rep z
        exact ⟨x, hz, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Quotient.mk _ x, hx, rfl⟩
    rw [this]
    exact ho _ (hU.preimage continuous_quot_mk)
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen

/-- The orbit homeomorphism on classes. -/
@[simp]
theorem orbitHomeomorph_mk (x : M) :
    orbitHomeomorph p hp ho hs horbit (Quotient.mk (MulAction.orbitRel G M) x) = p x := rfl

include hp ho hs horbit

/-- A continuous open surjection with the orbits as fibres, for a free action with disjoint
sheets, is a quotient covering map. -/
theorem fixedCarrier_cover
    (hdisj : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ g : G, g ≠ 1 → Disjoint ((fun z : M => g • z) '' U) U) :
    IsQuotientCoveringMap p G where
  toIsQuotientMap := ho.isQuotientMap hp hs
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := by
    intro e₁ e₂
    rw [horbit, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, by rw [hg, inv_smul_smul]⟩
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  disjoint e := by
    obtain ⟨U, hU, heU, hdisjU⟩ := hdisj e
    refine ⟨U, hU.mem_nhds heU, fun g hg => ?_⟩
    by_contra hne
    exact (Set.disjoint_iff_inter_eq_empty.1 (hdisjU g hne)).symm ▸ hg |>.ne_empty rfl

/-- The quotient carrier of a free holomorphic action with disjoint sheets is a complex
manifold on which the projection is a holomorphic local diffeomorphism; it is second countable
when the covering manifold is. -/
theorem fixedCarrier_holomorphic
    {E : Type a} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M] [SecondCountableTopology M] [T2Space Q]
    (hdisj : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ g : G, g ≠ 1 → Disjoint ((fun z : M => g • z) '' U) U)
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (fun x : M => g • x)) :
    let hq := fixedCarrier_cover p hp ho hs horbit hdisj
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsManifold 𝓘(ℂ, E) 1 Q ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) 1 p ∧
      SecondCountableTopology Q := by
  intro hq
  let _i := CoveringQuotient.chartedSpace (E := E) hq
  exact ⟨(quotient_isManifold hq hG).1, (quotient_isManifold hq hG).2,
    hq.toIsQuotientMap.secondCountableTopology ho⟩
end N10

end ComplexManifold

end
