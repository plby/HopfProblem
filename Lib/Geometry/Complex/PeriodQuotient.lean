/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Lib.Geometry.Complex.Quotient

/-!
# Free complex quotients

The quotient of a complex manifold by a quotient covering map of a group acting by holomorphic
maps carries the complex structure whose charts are the source charts read through the local
inverses of the projection (`quotientAtlas`). The projection is holomorphic and its local
inverses are holomorphic (`quotient_locally_biholomorphic`), a map out of the quotient is
holomorphic exactly when its composite with the projection is (`quotient_hol_iff`), and these
properties characterize the structure (`quotientAtlas_unique`). The orbit projection of a free
properly discontinuous action on a second-countable locally compact Hausdorff space is such a
covering, with Hausdorff second-countable quotient (`free_quotient_topology`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section
variable {E₁ : Type uE} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
variable {E₂ : Type uV} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {E₃ : Type uW} [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/-- A map which near a point agrees with a composite of maps holomorphic at the relevant points
is holomorphic there, for explicitly named structures. -/
theorem holAt_of_eventuallyEq_comp (cX : ChartedSpace E₁ X) (cY : ChartedSpace E₂ Y)
    (cZ : ChartedSpace E₃ Z) {g : Y → Z} {f : X → Y} {h : X → Z} {x : X}
    (hg : letI := cY; letI := cZ; ContMDiffAt 𝓘(ℂ, E₂) 𝓘(ℂ, E₃) 1 g (f x))
    (hf : letI := cX; letI := cY; ContMDiffAt 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) 1 f x)
    (hh : h =ᶠ[𝓝 x] g ∘ f) :
    letI := cX; letI := cZ; ContMDiffAt 𝓘(ℂ, E₁) 𝓘(ℂ, E₃) 1 h x := by
  let _x := cX
  let _y := cY
  let _z := cZ
  exact (hg.comp x hf).congr_of_eventuallyEq hh

end

section
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M : Type u} [TopologicalSpace M] {Q : Type v} [TopologicalSpace Q]
variable {G : Type w} [Group G] [MulAction G M]
variable (a : Atlas E M) {q : M → Q} (hq : IsQuotientCoveringMap q G)
variable (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))

/-- The complex structure on the quotient of a quotient covering by holomorphic deck
transformations: the source charts read through the local inverses of the projection. -/
def quotientAtlas (a : Atlas E M) (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x)) : Atlas E Q where
  charts := letI := a.charts; CoveringQuotient.chartedSpace (E := E) hq
  manifold := by
    let _i := a.charts
    have _j := a.manifold
    exact (ComplexManifold.quotient_isManifold hq hG).1

/-- The charts of the quotient structure are the covering-quotient charts. -/
theorem quotientAtlas_charts :
    (quotientAtlas a hq hG).charts =
      (letI := a.charts; CoveringQuotient.chartedSpace (E := E) hq) := rfl

/-- The projection to the quotient and its local inverses are holomorphic. -/
theorem quotient_locally_biholomorphic : Hol a.charts (quotientAtlas a hq hG).charts q ∧
    ∀ x : M, HolOn (quotientAtlas a hq hG).charts a.charts
      (CoveringQuotient.localInverse hq x) (CoveringQuotient.localInverse hq x).source := by
  let _i := a.charts
  have _j := a.manifold
  exact ⟨CoveringQuotient.contMDiff_project hq 1 hG,
    fun x => CoveringQuotient.localInverse_holomorphic hq 1 hG x⟩

/-- A map out of the quotient is holomorphic exactly when its composite with the projection
is. -/
theorem quotient_hol_iff {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type uB} [TopologicalSpace Y] (b : Atlas F Y) (f : Q → Y) :
    Hol (quotientAtlas a hq hG).charts b.charts f ↔ Hol a.charts b.charts (f ∘ q) := by
  let _i := a.charts
  have _j := a.manifold
  let _b := b.charts
  exact ComplexManifold.holomorphic_quotient_iff hq hG f

/-- A complex structure on the quotient for which the projection and its local inverses are
holomorphic is the quotient structure. -/
theorem quotientAtlas_unique (b : Atlas E Q)
    (hp : Hol a.charts b.charts q)
    (hi : ∀ x : M, HolOn b.charts a.charts (CoveringQuotient.localInverse hq x)
      (CoveringQuotient.localInverse hq x).source) :
    Hol b.charts (quotientAtlas a hq hG).charts id ∧
    Hol (quotientAtlas a hq hG).charts b.charts id := by
  refine ⟨?_, (quotient_hol_iff a hq hG b id).2 hp⟩
  have hpq := (quotient_locally_biholomorphic a hq hG).1
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  have hx : q x ∈ (CoveringQuotient.localInverse hq x).source :=
    hq.isCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hL : letI := b.charts; letI := a.charts
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (CoveringQuotient.localInverse hq x) (q x) := by
    let _b := b.charts
    let _i := a.charts
    exact (hi x).contMDiffAt ((CoveringQuotient.localInverse hq x).open_source.mem_nhds hx)
  refine holAt_of_eventuallyEq_comp b.charts a.charts (quotientAtlas a hq hG).charts
    (hpq _) hL ?_
  filter_upwards [(CoveringQuotient.localInverse hq x).open_source.mem_nhds hx] with y hy
  exact (CoveringQuotient.project_localInverse hq x hy).symm

end

section

/-- The orbit projection of a free properly discontinuous action on a second-countable locally
compact Hausdorff space is a quotient covering map onto a Hausdorff second-countable space. -/
theorem free_quotient_topology {G : Type u} [Group G] {M : Type v} [TopologicalSpace M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MulAction G M]
    [ContinuousConstSMul G M] [IsCancelSMul G M] [ProperlyDiscontinuousSMul G M] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G ∧
    T2Space (MulAction.orbitRel.Quotient G M) ∧
    SecondCountableTopology (MulAction.orbitRel.Quotient G M) :=
  ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul, inferInstance,
    (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isQuotientMap.secondCountableTopology
      (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := M)).isOpenMap⟩

end

end ComplexGeometry

end
