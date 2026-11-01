/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.AnalyticCenterData
import Lib.Geometry.Complex.Gluing
import Lib.Geometry.Complex.Atlas

/-!
# The direct atlas on the fixed carrier and the new center projection

Local analytic data `D` give the fixed carrier `X₀` the complex structure whose charts are the
charts of the open center lifted along `α` and the charts of the corrected cap lifted along `β`.
Since `α` and `β` are open embeddings covering `X₀` which meet exactly along the biholomorphism
`G : U ≃ V`, this is a complex threefold structure for which `α` and `β` are holomorphic local
diffeomorphisms, and it is the only one. The projection `p_D` is defined by `p_D α = p_O` and
`p_D β = p_C`; the two prescriptions agree on the overlap since `p_C G = p_O`, so `p_D` is
holomorphic, and it is nonconstant along the native end. The gluing of the open center and the
corrected cap along `G` is biholomorphic to `X₀` by `α ⊔ β`, over the glued projection.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

set_option warn.classDefReducibility false in
/-- The complex atlas of the fixed carrier carried by the two parameterizations. -/
def AnalyticCenterData.atlas (D : AnalyticCenterData) : ChartedSpace E₃ (closedCenter.Space 0) :=
  letI := D.openAtlas.charts
  letI := D.capAtlas.charts
  ComplexManifold.twoOpenEmbeddingCoverAtlas (E := E₃) D.alpha D.beta
    D.parameterizations.1 D.parameterizations.2.1 D.parameterizations.2.2.1

private theorem manifold_localDiffeomorph (D : AnalyticCenterData) :
    letI := D.openAtlas.charts; letI := D.capAtlas.charts; letI := D.atlas
    IsManifold 𝓘(ℂ,E₃) 1 (closedCenter.Space 0) ∧
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.alpha ∧
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.beta := by
  let _ := D.openAtlas.charts
  have := D.openAtlas.manifold
  let _ := D.capAtlas.charts
  have := D.capAtlas.manifold
  obtain ⟨-, -, -, hT2, hSC, -⟩ := native_topology_projection
  exact ComplexManifold.twoOpenEmbeddingCover_isManifold D.alpha D.beta D.parameterizations.1
    D.parameterizations.2.1 D.parameterizations.2.2.1 D.U D.V D.G D.parameterizations.2.2.2

/-- The carried atlas is a complex threefold structure. -/
theorem AnalyticCenterData.manifold (D : AnalyticCenterData) :
    letI := D.atlas
    IsManifold 𝓘(ℂ,E₃) 1 (closedCenter.Space 0) :=
  (manifold_localDiffeomorph D).1

/-- Both parameterizations are holomorphic local diffeomorphisms. -/
theorem AnalyticCenterData.localDiffeomorph (D : AnalyticCenterData) :
    letI := D.openAtlas.charts; letI := D.capAtlas.charts; letI := D.atlas
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.alpha ∧
    IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.beta :=
  (manifold_localDiffeomorph D).2

/-- The new center projection: the open-center projection through `α` and the cap projection
through `β`. -/
def AnalyticCenterData.centerProjection (D : AnalyticCenterData) : closedCenter.Space 0 → CompactBase := by
  classical
  exact fun x => if hx : x ∈ range D.alpha then
    (baseProjection (Classical.choose hx) : CompactBase)
  else D.projection (Classical.choose (by
    have hc := Set.ext_iff.mp D.parameterizations.2.2.1 x
    have hu : x ∈ range D.alpha ∪ range D.beta := hc.mpr (Set.mem_univ x)
    exact hu.resolve_left hx))

/-- The center projection is the open-center projection on `α` and the cap projection on `β`. -/
theorem AnalyticCenterData.projection_equations (D : AnalyticCenterData) :
    D.centerProjection ∘ D.alpha=(fun o => (baseProjection o : CompactBase)) ∧
    D.centerProjection ∘ D.beta=D.projection := by
  classical
  obtain ⟨ha, hb, -, hmix⟩ := D.parameterizations
  refine ⟨funext fun o => ?_, funext fun n => ?_⟩
  · have hx : D.alpha o ∈ range D.alpha := ⟨o, rfl⟩
    simp only [Function.comp_apply, AnalyticCenterData.centerProjection, dif_pos hx]
    rw [ha.injective (Classical.choose_spec hx)]
  · simp only [Function.comp_apply, AnalyticCenterData.centerProjection]
    split_ifs with hx
    · obtain ⟨u, hu, hGu⟩ := (hmix _ n).1 (Classical.choose_spec hx)
      rw [← hu, ← D.overlap_projection u, hGu]
    · generalize_proofs h1
      exact congrArg D.projection (hb.injective (Classical.choose_spec h1))

/-- The center projection is holomorphic. -/
theorem AnalyticCenterData.projection_holomorphic (D : AnalyticCenterData) :
    letI : ChartedSpace E₃ (closedCenter.Space 0) := D.atlas; letI := D.baseAtlas.charts
    ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,ℂ) 1 D.centerProjection := by
  let _ := D.openAtlas.charts
  let _ := D.capAtlas.charts
  let _ : ChartedSpace E₃ (closedCenter.Space 0) := D.atlas
  let _ := D.baseAtlas.charts
  obtain ⟨hla, hlb⟩ := D.localDiffeomorph
  obtain ⟨hpa, hpb⟩ := D.projection_equations
  refine (ComplexManifold.holomorphic_iff_two_parameterizations D.alpha D.beta hla hlb
    D.parameterizations.2.2.1 D.centerProjection).2 ⟨?_, ?_⟩
  · rw [hpa]
    exact D.open_projection_holomorphic
  · rw [hpb]
    exact D.cap_projection_holomorphic

/-- The center projection is nonconstant: along the native end it separates radii. -/
theorem AnalyticCenterData.projection_nonconstant (D : AnalyticCenterData) :
    ∃ x y : closedCenter.Space 0, D.centerProjection x ≠ D.centerProjection y := by
  have hpa := D.projection_equations.1
  let m : Center.Native.MappingTorus := Quotient.mk'' (0, 0)
  let t₁ : Center.Native.Collar := ⟨1/4, by norm_num, by norm_num⟩
  let t₂ : Center.Native.Collar := ⟨1/3, by norm_num, by norm_num⟩
  refine ⟨D.alpha (toricCuspCap.cuspEnd (m, t₁)), D.alpha (toricCuspCap.cuspEnd (m, t₂)), ?_⟩
  intro h
  have h' := congrFun hpa (toricCuspCap.cuspEnd (m, t₁))
  rw [Function.comp_apply, h, ← Function.comp_apply (f := D.centerProjection), hpa] at h'
  have h'' := OnePoint.coe_injective h'
  rw [toricCuspCap.baseProjection_cuspEnd, toricCuspCap.baseProjection_cuspEnd] at h''
  change baseCuspEnd toricCusp.R toricCusp.R_pos (mtProj m, t₂) =
    baseCuspEnd toricCusp.R toricCusp.R_pos (mtProj m, t₁) at h''
  have h3 := baseCuspEnd_injective toricCusp.R_pos toricCusp.preciselyInvariant h''
  have h4 := congrArg (fun p => (p.2 : ℝ)) h3
  norm_num [t₁, t₂] at h4

/-- The carried atlas is the unique complex structure for which both parameterizations are
holomorphic local diffeomorphisms. -/
theorem AnalyticCenterData.atlas_unique (D : AnalyticCenterData)
    (d : ChartedSpace E₃ (closedCenter.Space 0))
    (hd : letI := d; IsManifold 𝓘(ℂ,E₃) 1 (closedCenter.Space 0))
    (hα : letI := D.openAtlas.charts; letI := d
      IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.alpha)
    (hβ : letI := D.capAtlas.charts; letI := d
      IsLocalDiffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 D.beta) :
    _root_.ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ,E₃)) D.atlas =
      _root_.ComplexManifold.maxAtlas (contDiffGroupoid 1 𝓘(ℂ,E₃)) d := by
  let _ := D.openAtlas.charts
  have := D.openAtlas.manifold
  let _ := D.capAtlas.charts
  have := D.capAtlas.manifold
  obtain ⟨-, -, -, hT2, hSC, -⟩ := native_topology_projection
  exact ComplexManifold.twoOpenEmbeddingCover_unique D.alpha D.beta D.parameterizations.1
    D.parameterizations.2.1 D.parameterizations.2.2.1 D.U D.V D.G D.parameterizations.2.2.2 d hd hα hβ

/-- The identification of the two images of `U` in the gluing of the open center and the corrected
cap along `G` is the biholomorphism `G`. -/
private theorem overlap_holomorphic (D : AnalyticCenterData) :
    letI := D.openAtlas.charts; letI := D.capAtlas.charts
    ComplexManifold.overlapHolomorphic (E := E₃) (e := (Subtype.val : D.U → OpenCenter))
      (f := fun u : D.U => (D.G u).val) D.U.isOpen.isOpenEmbedding_subtypeVal
      (by exact D.V.isOpen.isOpenEmbedding_subtypeVal.comp D.G.toHomeomorph.isOpenEmbedding) := by
  let _ := D.openAtlas.charts
  have := D.openAtlas.manifold
  let _ := D.capAtlas.charts
  have := D.capAtlas.manifold
  have he : IsOpenEmbedding (Subtype.val : D.U → OpenCenter) := D.U.isOpen.isOpenEmbedding_subtypeVal
  have hf : IsOpenEmbedding (fun u : D.U => (D.G u).val) :=
    D.V.isOpen.isOpenEmbedding_subtypeVal.comp D.G.toHomeomorph.isOpenEmbedding
  let U' : TopologicalSpace.Opens OpenCenter := ⟨range (Subtype.val : D.U → OpenCenter), he.isOpen_range⟩
  let V' : TopologicalSpace.Opens D.Cap := ⟨range (fun u : D.U => (D.G u).val), hf.isOpen_range⟩
  -- the identification of `U'` with `U` and of `V'` with `V`
  have hU : ∀ x : U', x.val ∈ D.U := fun x => by
    obtain ⟨u, hu⟩ := x.2
    rw [← hu]
    exact u.2
  have hV : ∀ y : V', y.val ∈ D.V := fun y => by
    obtain ⟨u, hu⟩ := y.2
    rw [← hu]
    exact (D.G u).2
  have hsymm : ∀ x : U', ((he.toIsEmbedding.toHomeomorph.symm x : D.U) : OpenCenter) = x.val :=
    fun x => congrArg Subtype.val (he.toIsEmbedding.toHomeomorph.apply_symm_apply x)
  have hsymm' : ∀ y : V', hf.toIsEmbedding.toHomeomorph.symm y = D.G.symm ⟨y.val, hV y⟩ := by
    intro y
    apply D.G.injective
    change D.G _ = D.G (D.G.symm _)
    rw [Diffeomorph.apply_symm_apply]
    apply Subtype.ext
    have h := congrArg Subtype.val (hf.toIsEmbedding.toHomeomorph.apply_symm_apply y)
    exact h
  have hinU : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 (fun x : U' => (⟨x.val, hU x⟩ : D.U)) :=
    (ComplexManifold.holomorphic_into_open_iff D.U _).2 contMDiff_subtype_val
  have hinV : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1 (fun y : V' => (⟨y.val, hV y⟩ : D.V)) :=
    (ComplexManifold.holomorphic_into_open_iff D.V _).2 contMDiff_subtype_val
  unfold ComplexManifold.overlapHolomorphic
  intro U'' V'' θ
  let _ : ChartedSpace E₃ (range (Subtype.val : D.U → OpenCenter)) := inferInstanceAs (ChartedSpace E₃ U')
  let _ : ChartedSpace E₃ (range (fun u : D.U => (D.G u).val)) := inferInstanceAs (ChartedSpace E₃ V')
  refine ⟨?_, ?_⟩
  · have h1 : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1
        (fun x : U' => ((D.G ⟨x.val, hU x⟩ : D.V) : D.Cap)) :=
      contMDiff_subtype_val.comp (D.G.contMDiff.comp hinU)
    refine (ComplexManifold.holomorphic_into_open_iff V' _).2 (h1.congr fun x => ?_)
    change ((D.G (he.toIsEmbedding.toHomeomorph.symm x) : D.V) : D.Cap) =
      ((D.G ⟨x.val, hU x⟩ : D.V) : D.Cap)
    congr 2
    exact Subtype.ext (hsymm x)
  · have h1 : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) 1
        (fun y : V' => ((D.G.symm ⟨y.val, hV y⟩ : D.U) : OpenCenter)) :=
      contMDiff_subtype_val.comp (D.G.symm.contMDiff.comp hinV)
    refine (ComplexManifold.holomorphic_into_open_iff U' _).2 (h1.congr fun y => ?_)
    change ((hf.toIsEmbedding.toHomeomorph.symm y : D.U) : OpenCenter) =
      ((D.G.symm ⟨y.val, hV y⟩ : D.U) : OpenCenter)
    rw [hsymm' y]

/-- The gluing of the open center and the corrected cap along `G` is biholomorphic to the fixed
carrier by `α ⊔ β`, over the glued projection. -/
def AnalyticCenterData.quotientDiffeomorph (D : AnalyticCenterData) :
    letI := D.openAtlas.charts; letI := D.capAtlas.charts; letI := D.atlas
    let e := (Subtype.val : D.U → OpenCenter)
    let f := fun u : D.U => (D.G u).val
    letI := _root_.ComplexManifold.glueAtlas (E := E₃) (e := e) (f := f)
      (by exact D.U.isOpen.isOpenEmbedding_subtypeVal)
      (by exact D.V.isOpen.isOpenEmbedding_subtypeVal.comp D.G.toHomeomorph.isOpenEmbedding)
    {d : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₃) (Glue e f) (closedCenter.Space 0) 1 //
      (∀ o, d (Glue.inl e f o)=D.alpha o) ∧ (∀ n, d (Glue.inr e f n)=D.beta n) ∧
      D.centerProjection ∘ d = Glue.lift (fun o => (baseProjection o : CompactBase))
        D.projection (by exact fun u => (D.overlap_projection u).symm)} := by
  intro e f
  let _ := D.openAtlas.charts
  let _ := D.capAtlas.charts
  let _ := D.atlas
  have := D.openAtlas.manifold
  have := D.capAtlas.manifold
  have := D.manifold
  obtain ⟨ha, hb, hcov, hmix⟩ := D.parameterizations
  obtain ⟨hla, hlb⟩ := D.localDiffeomorph
  obtain ⟨hpa, hpb⟩ := D.projection_equations
  have hgh : ∀ a, D.alpha (e a) = D.beta (f a) := fun a => (hmix _ _).2 ⟨a, rfl, rfl⟩
  have hmeet : ∀ x y, D.alpha x = D.beta y → ∃ a, x = e a ∧ y = f a := fun x y h => by
    obtain ⟨u, hu1, hu2⟩ := (hmix x y).1 h
    exact ⟨u, hu1.symm, hu2.symm⟩
  let r := ComplexManifold.glueDiffeomorph (E := E₃) (F := E₃)
    D.U.isOpen.isOpenEmbedding_subtypeVal
    (D.V.isOpen.isOpenEmbedding_subtypeVal.comp D.G.toHomeomorph.isOpenEmbedding)
    (overlap_holomorphic D) D.alpha D.beta hgh hla hlb ha.injective hb.injective hcov hmeet
  have hr : ∀ z, r.1 z = Glue.lift D.alpha D.beta hgh z := fun z => congrFun r.2 z
  refine ⟨r.1, fun o => (hr _).trans (Glue.lift_inl _ _ _ _),
    fun n => (hr _).trans (Glue.lift_inr _ _ _ _), funext fun z => ?_⟩
  rcases Glue.exists_rep z with ⟨x, rfl⟩ | ⟨y, -, rfl⟩
  · refine (congrArg D.centerProjection ((hr _).trans (Glue.lift_inl _ _ _ _))).trans ?_
    rw [Glue.lift_inl, ← Function.comp_apply (f := D.centerProjection), hpa]
  · refine (congrArg D.centerProjection ((hr _).trans (Glue.lift_inr _ _ _ _))).trans ?_
    rw [Glue.lift_inr, ← Function.comp_apply (f := D.centerProjection), hpb]

set_option warn.classDefReducibility false in
/-- The complex atlas of the fixed carrier for an admissible constant. -/
def constructedAtlas (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    ChartedSpace E₃ (closedCenter.Space 0) := (constructedAnalyticCenterData c hc).atlas

/-- The constructed atlas is a complex threefold structure. -/
theorem constructedAtlas_manifold (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    letI := constructedAtlas c hc
    IsManifold 𝓘(ℂ,E₃) 1 (closedCenter.Space 0) :=
  (constructedAnalyticCenterData c hc).manifold

/-- The new center projection for an admissible constant. -/
def constructedCenterProjection (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    closedCenter.Space 0 → CompactBase := (constructedAnalyticCenterData c hc).centerProjection

/-- The new center projection is holomorphic to the compactified base. -/
theorem constructed_projection_holomorphic (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    letI : ChartedSpace E₃ (closedCenter.Space 0) := constructedAtlas c hc
    letI := markedCompactBaseAtlas.charts
    ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,ℂ) 1 (constructedCenterProjection c hc) := by
  have h := (constructedAnalyticCenterData c hc).projection_holomorphic
  rw [(constructedAnalyticCenterData_atlases c hc).2] at h
  exact h

end Center.Native.Complex.FixedCarrier
end
