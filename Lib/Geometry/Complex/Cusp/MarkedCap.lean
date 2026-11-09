/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.MarkedInput
import Lib.Geometry.Complex.Cusp.Uniformization
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.GroupTheory.AffineLatticeExtension.Basic

/-!
# The analytic cap of a marked cusp

For an analytic input of a marked cusp datum, a filling radius
(`RealizationFunctor.AnalyticAssembly.Radius`) is a positive radius inside the disc of the
correction, small enough that the cusp height of the input lies below the logarithmic height of
the radius, with filling data for the correction. Such a radius exists
(`radius_exists`): fillings exist below any prescribed radius, since the correction may be
restricted to a smaller disc. The cap is the filled toric quotient at that radius, with its
height, its complex structure and its restricted periods.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly

open ComplexGeometry ComplexGeometry.CuspFilling

/-- The restriction of a correction to a smaller disc. -/
private def restrictCorrection {g : ℕ} (C : Correction g) (r : ℝ) (hr : 0 < r)
    (hrC : r ≤ C.radius) : Correction g where
  radius := r
  positive := hr
  less_one := lt_of_le_of_lt hrC C.less_one
  value := C.value
  holomorphic i j := (C.holomorphic i j).mono (Metric.ball_subset_ball hrC)

/-- Filling data for a restricted correction are filling data for the correction. -/
private def restrictFilling {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
    (r : ℝ) (hr : 0 < r) (hrC : r ≤ C.radius) (ρ : ℝ)
    (hρ : ρ ≤ (restrictCorrection C r hr hrC).radius) (ε : ℝ)
    (F : FillingData P (restrictCorrection C r hr hrC) ρ hρ ε) :
    FillingData P C ρ (hρ.trans hrC) ε where
  positive := F.positive
  nondegenerate := F.nondegenerate
  free := F.free
  proper_action := F.proper_action
  atlas := F.atlas
  hausdorff := F.hausdorff
  countable := F.countable
  quotient_holomorphic := F.quotient_holomorphic
  quotient_local := F.quotient_local
  height_holomorphic := F.height_holomorphic
  normal_crossings := F.normal_crossings
  proper_height := F.proper_height
  joint_proper := F.joint_proper
  joint_hausdorff := F.joint_hausdorff
  joint_countable := F.joint_countable
  joint_charts := F.joint_charts
  joint_smooth := F.joint_smooth
  joint_product := F.joint_product

/-- The cones of a periodic fan are countable: finitely many up to translation. -/
private theorem fan_countable {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) : Countable ι := by
  obtain ⟨J, hJ⟩ := P.finite_mod_translation
  have hs : Function.Surjective (fun p : J × (Fin g → ℤ) =>
      P.shears.permutation (Multiplicative.ofAdd p.2) p.1.val) := by
    intro i
    obtain ⟨j, hj, m, hm⟩ := hJ i
    exact ⟨(⟨j, hj⟩, m), hm⟩
  exact hs.countable

end AnalyticAssembly


namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
structure Radius {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) where
  value : ℝ
  positive : 0 < value
  smaller : value ≤ P.correction.radius
  cusp_small : P.cuspHeight < -Real.log value/(2*Real.pi)
  filling : FillingData D.fan P.correction value smaller 1
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem radius_exists {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) : Nonempty (Radius P) := by
  haveI := fan_countable D.fan
  have hpi := Real.pi_pos
  set C := P.correction
  set r := min C.radius (Real.exp (-(2*Real.pi*(P.cuspHeight+1)))) with hr_def
  have hr : 0 < r := lt_min C.positive (Real.exp_pos _)
  have hrC : r ≤ C.radius := min_le_left _ _
  obtain ⟨ρ, hρ, hρ0, -, ⟨F⟩⟩ :=
    filling_exists D.fan (restrictCorrection C r hr hrC) 1 one_pos
  have hρr : ρ ≤ r := hρ
  refine ⟨⟨ρ, hρ0, hρ.trans hrC, ?_, restrictFilling D.fan C r hr hrC ρ hρ 1 F⟩⟩
  have hlog : Real.log ρ ≤ -(2*Real.pi*(P.cuspHeight+1)) := by
    calc Real.log ρ ≤ Real.log (Real.exp (-(2*Real.pi*(P.cuspHeight+1)))) :=
          Real.log_le_log hρ0 (hρr.trans (min_le_right _ _))
      _ = _ := Real.log_exp _
  rw [lt_div_iff₀ (by positivity)]
  nlinarith
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
abbrev Cap {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) :=
  Filled D.fan (scaledCorrection P.correction 1) R.value R.smaller
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def capHeight {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : Cap R → ℂ :=
  fun x => (filledHeight D.fan (scaledCorrection P.correction 1) R.value R.smaller x).val
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def capAtlas {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : Atlas (Fin 3 → ℂ) (Cap R) :=
  R.filling.atlas 1 (by norm_num)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def periods {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} {P : Input D base} (R : Radius P) : CuspPeriodData 2 :=
  restrictedPeriods D.fan P.correction R.value R.smaller 1 R.filling 1 (by norm_num)
end AnalyticAssembly
end RealizationFunctor
