/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.TorusFamily

/-!
# Unused source text of `Lib.Geometry.Complex.TorusFamily`

The doubled period family was built from the doubled injective frames (`pair_localFrame`); it is
now built from the doubled quotient matrices. `pair_localFrame` and the old definition of
`HolomorphicPeriodFamily.pair` are kept verbatim below as text, since they use the old
injective-frame field of the period families.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

end ComplexGeometry

end

/-
`ComplexGeometry.pair_localFrame` (section with variables `B E V W F`, `{a} {R} (P : HolomorphicPeriodFamily F a R)`):

theorem pair_localFrame (b : B) : ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ M : B → (F × F →L[ℂ] W × W),
      HolOn a.charts (inferInstance : ChartedSpace (F × F →L[ℂ] W × W) (F × F →L[ℂ] W × W)) M U ∧
      ∀ z ∈ U, Function.Injective (M z) ∧
        (M z).toLinearMap.range = (P.plane z).prod (P.plane z) := by
  obtain ⟨U, hbU, M, hM, hMU⟩ := P.localFrame b
  refine ⟨U, hbU, fun z => (M z).prodMap (M z), holOn_prodMap hM, fun z hz => ?_⟩
  refine ⟨(hMU z hz).1.prodMap (hMU z hz).1, ?_⟩
  rw [ContinuousLinearMap.coe_prodMap, LinearMap.range_prodMap, (hMU z hz).2]
-/

/-
The old `ComplexGeometry.HolomorphicPeriodFamily.pair` (same section):

/-- The doubled period family `b ↦ P_b × P_b` in `W × W`. -/
def HolomorphicPeriodFamily.pair : HolomorphicPeriodFamily (F × F) a R.pair where
  plane b := (P.plane b).prod (P.plane b)
  transverse b := by
    rw [conjugate_pair]
    refine isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [Submodule.prod_inf_prod, (P.transverse b).inf_eq_bot, Submodule.prod_bot]
    · rw [Submodule.prod_sup_prod, (P.transverse b).sup_eq_top, Submodule.prod_top]
  rank b := by
    obtain ⟨U, hbU, M, -, hMU⟩ := pair_localFrame P b
    rw [← (hMU b hbU).2, LinearMap.finrank_range_of_inj (hMU b hbU).1]
  localFrame := pair_localFrame P
-/
