/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Toric.CountableFan
import Lib.Geometry.Complex.PeriodQuotient
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

/-!
# Regular characters on toric spaces and holomorphic quotients

A character `m` lying in the character monoid of every cone of a smooth fan is a regular function
on the glued toric space (`regularCharacter`), equal in each affine chart to evaluation at `m`
(`regularCharacter_chart`) and holomorphic (`regularCharacter_holomorphic`). The orbit space of a
free properly discontinuous holomorphic action on a second-countable Hausdorff complex manifold
is a complex manifold onto which invariant holomorphic functions descend uniquely
(`quotient_character`). A complex atlas is a real smooth atlas on the underlying real space
(`atlas_real_smooth`).
-/

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff
namespace ComplexGeometry.CuspFilling
universe u v w t

/-- A character regular on every cone of the fan, as a function on the glued toric space. -/
def regularCharacter {n : ℕ} {ι : Type u} (fan : SmoothFan n ι)
    (m : Fin n → ℤ) (hm : ∀ i, m ∈ (fan.cone i).characterMonoid) :
    ToricFanSpace fan → ℂ :=
  Quotient.lift (fun q : (i : ι) × (fan.cone i).characterPoint =>
      q.2 (Multiplicative.ofAdd ⟨m, hm q.1⟩)) (by
    rintro ⟨i, p⟩ ⟨j, q⟩ ⟨k, hi, hj, x, hx, hy⟩
    dsimp only at hx hy ⊢
    rw [← hx, ← hy, SmoothCone.faceEmbedding_character, SmoothCone.faceEmbedding_character])

/-- In the affine chart of a cone the regular character is evaluation at that character. -/
theorem regularCharacter_chart {n : ℕ} {ι : Type u} (fan : SmoothFan n ι)
    (m : Fin n → ℤ) (hm : ∀ i, m ∈ (fan.cone i).characterMonoid)
    (i : ι) (p : (fan.cone i).characterPoint) :
    regularCharacter fan m hm (toricChartMap fan i p) =
      p (Multiplicative.ofAdd ⟨m,hm i⟩) := rfl

/-- A regular character is holomorphic on the glued toric space. -/
theorem regularCharacter_holomorphic {n : ℕ} {ι : Type u} (fan : SmoothFan n ι)
    (m : Fin n → ℤ) (hm : ∀ i, m ∈ (fan.cone i).characterMonoid) :
    Hol (toricFanAtlas fan).charts complexCharts (regularCharacter fan m hm) := by
  let := (toricFanAtlas fan).charts
  intro x
  obtain ⟨i, p, rfl⟩ := toricChartMap_surjective fan x
  let := (fan.cone i).atlas.charts
  have hl := toricChartMap_localDiffeomorph fan i p
  have he := (fan.cone i).characterEvaluation_holomorphic ⟨m, hm i⟩ p
  exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
    (g := regularCharacter fan m hm) hl he

/-- The orbit space of a free properly discontinuous holomorphic action on a second-countable
Hausdorff complex manifold is a Hausdorff second-countable complex manifold with holomorphic
projection, and an invariant holomorphic function descends to a unique holomorphic function. -/
theorem quotient_character {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {M : Type v} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (a : Atlas E M) {G : Type w} [Group G] [MulAction G M]
    [ContinuousConstSMul G M] [ProperlyDiscontinuousSMul G M] [IsCancelSMul G M]
    (hG : ∀ g : G, Hol a.charts a.charts (fun x : M => g • x))
    (f : M → ℂ) (hf : Hol a.charts complexCharts f)
    (hinv : ∀ g : G, ∀ x, f (g • x)=f x) :
    T2Space (MulAction.orbitRel.Quotient G M) ∧
    SecondCountableTopology (MulAction.orbitRel.Quotient G M) ∧
    ∃ b : Atlas E (MulAction.orbitRel.Quotient G M),
      Hol a.charts b.charts (Quotient.mk (MulAction.orbitRel G M)) ∧
      ∃! p : MulAction.orbitRel.Quotient G M → ℂ,
        Hol b.charts complexCharts p ∧ ∀ x, p (Quotient.mk _ x)=f x := by
  let := a.charts
  have := a.manifold
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨hq, hT, hS⟩ := free_quotient_topology (G := G) (M := M)
  let c := CoveringQuotient.chartedSpace (E := E) hq
  have hQ := ComplexManifold.quotient_isManifold hq hG
  refine ⟨hT, hS, ⟨c, hQ.1⟩, hQ.2.contMDiff, ?_⟩
  exact ComplexManifold.holomorphic_descent hq hG f hf hinv

/-- A complex atlas on a finite-dimensional model is a real smooth atlas. -/
theorem atlas_real_smooth {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {X : Type v} [TopologicalSpace X]
    (A : Atlas E X) : letI := A.charts; IsManifold 𝓘(ℝ,E) ∞ X := by
  let := A.charts
  have := A.manifold
  refine isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ X ?_
  intro e e' he he'
  have h1 : ContDiffOn ℂ 1 (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    have := (HasGroupoid.compatible (G := contDiffGroupoid 1 𝓘(ℂ, E)) he he').1
    simpa only [contDiffGroupoid, contDiffPregroupoid, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
      preimage_id, inter_univ, mem_groupoid_of_pregroupoid] using this
  have h2 := ComplexManifold.contDiffOn_infty_of_one (e.symm ≫ₕ e').open_source h1
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, preimage_id, inter_univ] using h2.restrict_scalars ℝ

end ComplexGeometry.CuspFilling
end
