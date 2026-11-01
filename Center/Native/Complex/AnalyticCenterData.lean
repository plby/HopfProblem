/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.RestrictedComparison

/-!
# Local data and exact overlap

For each common-height comparison one restricted local analytic data set is chosen; for an
admissible constant this gives the constructed data, and for the explicit admissible constant the
selected data. Any local analytic data `D` parameterizes the fixed carrier `X₀` by
`α = j_O ∘ K⁻¹ : O → X₀` and `β = j_δ ∘ H⁻¹ : N_C → X₀`. Both are open embeddings, their images
cover `X₀`, and `α(o) = β(n)` exactly when `o ∈ U` and `n = G(o)`: by the native mixed equality
`α(o) = β(n)` means `K⁻¹ o = e_δ(a)` and `H⁻¹ n = f_δ(a)` for some `a`, and `G K e_δ = H f_δ`.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The local analytic data chosen for a common-height comparison. -/
def comparisonAnalyticCenterData {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) : AnalyticCenterData :=
  (restrictedComparison_exists C).choose

/-- The chosen local analytic data are restricted from the comparison. -/
theorem comparisonAnalyticCenterData_spec {c : ℂ} {hc : Center.Native.Complex.AdmissibleConstant c}
    (C : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc) :
    RestrictedComparisonSpec C (comparisonAnalyticCenterData C) :=
  (restrictedComparison_exists C).choose_spec

/-- The local analytic data of an admissible constant, from its chosen comparison. -/
def constructedAnalyticCenterData (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) : AnalyticCenterData :=
  comparisonAnalyticCenterData (initialComparison c hc)

/-- The constructed data carry the constructed open atlas and the compactified base. -/
theorem constructedAnalyticCenterData_atlases (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    (constructedAnalyticCenterData c hc).openAtlas=Center.Native.Complex.constructedOpenAtlas c hc ∧
    (constructedAnalyticCenterData c hc).baseAtlas=markedCompactBaseAtlas :=
  ⟨(comparisonAnalyticCenterData_spec (initialComparison c hc)).2.1,
    (comparisonAnalyticCenterData_spec (initialComparison c hc)).2.2.1⟩

/-- The local analytic data of the explicit admissible constant. -/
def selectedAnalyticCenterData : AnalyticCenterData :=
  constructedAnalyticCenterData selectedParameter selectedParameter_admissible

/-- The open-center parameterization `α = j_O ∘ K⁻¹` of the fixed carrier. -/
def AnalyticCenterData.alpha (D : AnalyticCenterData) : OpenCenter → closedCenter.Space 0 :=
  toricCuspCap.inclusion 0 ∘ D.K.symm

/-- The cap parameterization `β = j_δ ∘ H⁻¹` of the fixed carrier. -/
def AnalyticCenterData.beta (D : AnalyticCenterData) : D.Cap → closedCenter.Space 0 :=
  smallInclusion D.radius ∘ D.H.symm

/-- The two parameterizations are open embeddings covering the fixed carrier, and they meet
exactly along `G : U ≃ V`. -/
theorem AnalyticCenterData.parameterizations (D : AnalyticCenterData) :
    IsOpenEmbedding D.alpha ∧ IsOpenEmbedding D.beta ∧
    range D.alpha ∪ range D.beta=univ ∧
    ∀ o n, D.alpha o=D.beta n ↔ ∃ u : D.U, u.val=o ∧ (D.G u).val=n := by
  obtain ⟨-, -, -, -, -, hinc, -, -, -, -, -, -, -⟩ := native_topology_projection
  obtain ⟨-, -, hsinc, hcov, hmix, -, -, -⟩ := smallCover D.radius D.positive D.less_one
  refine ⟨hinc.comp D.K.symm.isOpenEmbedding, hsinc.comp D.H.symm.isOpenEmbedding, ?_,
    fun o n => ?_⟩
  · have h1 : range D.alpha = range (toricCuspCap.inclusion 0) :=
      D.K.symm.surjective.range_comp _
    have h2 : range D.beta = range (smallInclusion D.radius) := D.H.symm.surjective.range_comp _
    rw [h1, h2]
    exact hcov
  · change toricCuspCap.inclusion 0 (D.K.symm o) = smallInclusion D.radius (D.H.symm n) ↔ _
    rw [hmix]
    constructor
    · rintro ⟨q, hq1, hq2⟩
      obtain ⟨u, hu1, hu2⟩ := D.attachment q
      refine ⟨u, ?_, ?_⟩
      · rw [hu1, hq1, Homeomorph.apply_symm_apply]
      · rw [hu2, hq2, Homeomorph.apply_symm_apply]
    · rintro ⟨u, rfl, rfl⟩
      have hu : u.val ∈ D.K '' range (smallEnd D.radius) := D.U_eq ▸ u.2
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hu
      obtain ⟨u', hu'1, hu'2⟩ := D.attachment q
      have hu' : u' = u := Subtype.ext (hu'1.trans hq)
      subst hu'
      refine ⟨q, ?_, ?_⟩
      · rw [← hq, Homeomorph.symm_apply_apply]
      · rw [hu'2, Homeomorph.symm_apply_apply]

end Center.Native.Complex.FixedCarrier
end
