/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.OpenComparison
import Center.Native.FinitePointCharts
import Lib.GroupTheory.AffineLatticeExtension.PositiveFreeness
import Center.Native.Algebra.NoetherComplement.Coordinates

/-!
# Charts of the split open piece at the finite points

Over a precisely invariant disc `D` about the `i`-th finite point, the quotient
`(D × T⁴) / (ℤ/mᵢ)` is an open chart of the open center; transported to split coordinates it is
the chart `splitFiniteChart` (`splitFiniteChart_mk`, `splitFiniteChart_embedding`). The finite
lifts satisfy `d₁³ = t(v₁)`, `d₂⁴ = t(v₂)` (`finite_lift_marks`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

open _root_.Center.Native.FinitePoint _root_.Center.Native.FinitePoint.Charts

/-- The chart `[(z, x)] ↦ [(z, x)]` of the open center over a precisely invariant disc. -/
private def openChart (i : Fin 2) (r : Radius i) : ChartSource i r → OpenCenter :=
  Quotient.lift (localTriv (_root_.Center.Native.FinitePoint.Charts.disc i r)) (by
    intro p q hpq
    obtain ⟨c, hc⟩ := MulAction.orbitRel_apply.mp hpq
    rw [← hc]
    exact (toricCuspCap.inclusion_isOpenEmbedding 0).injective (closedLocalTriv_disc_smul 0 i r c q))

private theorem openChart_isOpenEmbedding (i : Fin 2) (r : Radius i) :
    Topology.IsOpenEmbedding (openChart i r) := by
  rw [← Topology.IsOpenEmbedding.of_comp_iff _ (toricCuspCap.inclusion_isOpenEmbedding 0)]
  have h : toricCuspCap.inclusion 0 ∘ openChart i r = chartMap 0 i r := by
    funext a
    induction a using Quotient.inductionOn' with
    | h p => rfl
  rw [h]
  exact chartMap_isOpenEmbedding 0 i r

/-- The finite-point chart of the split open piece. -/
def splitFiniteChart (s : Λ) (hs : γ s = 1) (i : Fin 2) (r : Radius i) :
    ChartSource i r → SplitOpen s hs :=
  (nativeSplitOrbitHomeomorph s hs).symm ∘ openChart i r

theorem splitFiniteChart_mk (s : Λ) (hs : γ s = 1) (i : Fin 2) (r : Radius i)
    (z : _root_.Center.Native.FinitePoint.Charts.disc i r) (x : Torus 4) :
    nativeSplitOrbitHomeomorph s hs (splitFiniteChart s hs i r (sourceMk i r (z,x))) =
      localTriv (_root_.Center.Native.FinitePoint.Charts.disc i r) (z,x) := by
  simp only [splitFiniteChart, Function.comp_apply, Homeomorph.apply_symm_apply]
  rfl

theorem splitFiniteChart_embedding (s : Λ) (hs : γ s = 1) (i : Fin 2) (r : Radius i) :
    Topology.IsOpenEmbedding (splitFiniteChart s hs i r) :=
  (nativeSplitOrbitHomeomorph s hs).symm.isOpenEmbedding.comp (openChart_isOpenEmbedding i r)

/-- The finite lifts power to the translations by the marks. -/
theorem finite_lift_marks : dLift₁ ^ 3 = dTrans v₁ ∧ dLift₂ ^ 4 = dTrans v₂ :=
  ⟨dLift₁_pow_three, dLift₂_pow_four⟩

end
end Center.Native.Algebra.NoetherComplement
