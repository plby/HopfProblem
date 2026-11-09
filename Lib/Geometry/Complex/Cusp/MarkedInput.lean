/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.MarkedGerm
import Lib.Geometry.Complex.Cusp.PeriodicFan
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Lib.Geometry.Complex.LinearCovariance

/-!
# The input of the analytic assembly of a marked cusp datum

The base of the analytic assembly (`RealizationFunctor.AnalyticAssembly.Base`) is a
holomorphic proper action of the free product on a Riemann surface `S` with a holomorphic
quotient map onto a compact Riemann surface `B` with one cusp point, together with a marked
logarithmic cusp `ζ ↦ cusp ζ` on which the peripheral element acts by `ζ ↦ ζ + 1`, precisely
invariant, over a disc chart around the cusp point. The linear action of the free product on the
complex fibre `ℂ² × ℂ²` is the complexification of its real action in the cusp coordinates
(`linearCoordinates`, `linearCoordinates_real`). The input of the assembly (`Input`) adds a
correction germ and an equivariant global period extension of it on a smaller cusp, for an
attachment vector zero; `polynomial` is the complexified untwisting polynomial
`ζ c₀ + ζ(ζ - 1)/2 (N c₀ - c₀)`.
-/

set_option autoImplicit false
set_option maxRecDepth 3000

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
abbrev RealFibre := (Fin 2 → ℝ) × (Fin 2 → ℝ)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
abbrev ComplexFibre := (Fin 2 → ℂ) × (Fin 2 → ℂ)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
structure Base (m : Fin 2 → ℕ) (S B : Type u) [TopologicalSpace S] [TopologicalSpace B] where
  coverAtlas : Atlas ℂ S
  compactAtlas : Atlas ℂ B
  action : CyclicFreeProduct m →* Equiv.Perm S
  holomorphic : ∀ g, Hol coverAtlas.charts coverAtlas.charts (action g)
  proper : letI := MulAction.compHom S action; ProperlyDiscontinuousSMul (CyclicFreeProduct m) S
  projection : S → B
  projection_holomorphic : Hol coverAtlas.charts compactAtlas.charts projection
  projection_open : IsOpenMap projection
  orbit_fibres : ∀ x y, projection x = projection y ↔ ∃ g, action g x = y
  cuspPoint : B
  range_projection : Set.range projection = {x | x ≠ cuspPoint}
  height : ℝ
  cusp : LogStrip height → S
  cusp_open : IsOpenEmbedding cusp
  cusp_holomorphic : Hol (inferInstance : ChartedSpace ℂ (LogStrip height)) coverAtlas.charts cusp
  peripheral : CyclicFreeProduct m
  peripheral_eq : peripheral = (cyclicGenerator m 0 * cyclicGenerator m 1)⁻¹
  peripheral_cusp : ∀ ζ : LogStrip height,
    action peripheral (cusp ζ) = cusp ⟨ζ.val+1,by change height < (ζ.val+1).im; simpa only [Complex.add_im, Complex.one_im, add_zero] using (show height < ζ.val.im from ζ.property)⟩
  precise : ∀ (g : CyclicFreeProduct m) (ζ η : LogStrip height),
    action g (cusp ζ) = cusp η ↔ ∃ n : ℤ, g = peripheral^n ∧ η.val = ζ.val+n
  disc : ℂ → B
  disc_open : IsOpenEmbedding (fun q : Metric.ball (0:ℂ) (Real.exp (-2*Real.pi*height)) => disc q.val)
  disc_holomorphic : HolOn complexCharts compactAtlas.charts disc (Metric.ball 0 (Real.exp (-2*Real.pi*height)))
  disc_zero : disc 0 = cuspPoint
  cusp_projection : ∀ ζ : LogStrip height, projection (cusp ζ) = disc (Complex.exp (2*Real.pi*Complex.I*ζ.val))
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

/-- The real action of a free-product element in the cusp coordinates. -/
private def realLinear {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order) :
    ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  LinearMap.toContinuousLinearMap ((realCoordinates D).toLinearMap ∘ₗ
    (realAction D.affine g).toLinearMap ∘ₗ (realCoordinates D).symm.toLinearMap)

private theorem realLinear_apply {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order)
    (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    realLinear D g p = realCoordinates D (realAction D.affine g ((realCoordinates D).symm p)) := rfl

private theorem complexify_inverse {K : Type u} [AddCommGroup K] [Module.Free ℤ K]
    [Module.Finite ℤ K] {ι : Type v} (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order)
    (w : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    complexify (normalizedRealForm 2) (normalizedRealForm 2) (realLinear D g⁻¹)
      (complexify (normalizedRealForm 2) (normalizedRealForm 2) (realLinear D g) w) = w := by
  have hid : ∀ p, realLinear D g⁻¹ (realLinear D g p) = p := by
    intro p
    rw [realLinear_apply, realLinear_apply, LinearEquiv.symm_apply_apply,
      ← realAction_mul_apply, inv_mul_cancel, realAction_one_apply, LinearEquiv.apply_symm_apply]
  rw [complexify_apply, re_complexify, im_complexify, hid, hid]
  exact (normalizedRealForm 2).decompose w

end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def linearCoordinates {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order) :
    ComplexFibre ≃L[ℂ] ComplexFibre :=
  ContinuousLinearEquiv.equivOfInverse
    (complexify (normalizedRealForm 2) (normalizedRealForm 2) (realLinear D g))
    (complexify (normalizedRealForm 2) (normalizedRealForm 2) (realLinear D g⁻¹))
    (complexify_inverse D g) (fun w => by
      have := complexify_inverse D g⁻¹ w
      rwa [inv_inv] at this)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
theorem linearCoordinates_real {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order) (x : RealSpace K) :
    linearCoordinates D g ((normalizedRealForm 2).embed (realCoordinates D x)) =
      (normalizedRealForm 2).embed (realCoordinates D (realAction D.affine g x)) := by
  change complexify (normalizedRealForm 2) (normalizedRealForm 2) (realLinear D g)
    ((normalizedRealForm 2).embed (realCoordinates D x)) = _
  rw [complexify_embed]
  change (normalizedRealForm 2).embed (realCoordinates D
    (realAction D.affine g ((realCoordinates D).symm (realCoordinates D x)))) = _
  rw [LinearEquiv.symm_apply_apply]
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
structure Input {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    (base : Base D.affine.order S B) where
  zero_attachment : D.attachment = 0
  correction : Correction 2
  cuspHeight : ℝ
  cusp_smaller : base.height ≤ cuspHeight
  extension : PeriodGerm.Extension (by decide : 0 < 2) base.coverAtlas (normalizedRealForm 2)
    (ContinuousLinearEquiv.refl ℂ ComplexFibre) D.block correction cuspHeight
    (fun ζ => base.cusp ⟨ζ.val,lt_of_le_of_lt cusp_smaller ζ.property⟩)
  equivariant : ∀ (g : CyclicFreeProduct D.affine.order) (z : S) (w : ComplexFibre),
    w ∈ extension.periods.plane z ↔ linearCoordinates D g w ∈ extension.periods.plane (base.action g z)
end AnalyticAssembly

namespace AnalyticAssembly
open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling
def polynomial {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} (D : CuspDatum K ι) (ζ : ℂ) : ComplexFibre :=
  let c := (normalizedRealForm 2).embed (realCoordinates D (peripheralShift D.affine))
  let nc := (normalizedRealForm 2).embed (realCoordinates D
    (realEquiv ((D.affine.linear 0 * D.affine.linear 1)⁻¹).toAddEquiv
      (peripheralShift D.affine) - peripheralShift D.affine))
  ζ • c + (ζ*(ζ-1)/2) • nc
end AnalyticAssembly
end RealizationFunctor
