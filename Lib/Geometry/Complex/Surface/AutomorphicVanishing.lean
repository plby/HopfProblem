/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.CyclicDescent
import Lib.Geometry.Complex.Surface.Compact
import Mathlib.Analysis.Meromorphic.Order

/-!
# Automorphic vanishing on analytic sphere quotients

An analytic quotient of a complex curve whose coarse coordinate identifies the orbit space with
the plane minus finitely many punctures, with power charts at every point. A product of
holomorphic functions descending to a function with nonnegative order at the punctures, bounded
pole order at infinity and more zeros than that pole order vanishes identically.
-/

noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry
universe u v
/-- An analytic quotient of a complex curve by a group whose coarse coordinate identifies the
orbit space with the plane minus finitely many punctures, with local power charts at every point
in which a stabilizer element acts as a primitive rotation. -/
structure AnalyticSphereQuotient (X : Type u) [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X]
    (a : ComplexGeometry.Atlas ℂ X) (G : Type v) [Group G] [MulAction G X] where
  coordinate : X → ℂ
  holomorphic : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts coordinate
  punctures : Finset ℂ
  range_coordinate : Set.range coordinate = (↑punctures : Set ℂ)ᶜ
  orbits : ∀ x y, coordinate x = coordinate y ↔ ∃ g : G, g • x = y
  action_holomorphic : ∀ g : G, ComplexGeometry.Hol a.charts a.charts (fun x : X => g • x)
  branchValues : Finset ℂ
  local_power : ∀ x, ∃ (c : ComplexGeometry.CenteredCurveChart a x) (m : ℕ),
    0 < m ∧ (coordinate x ∉ branchValues → m = 1) ∧
    (fun w => coordinate (c.chart.symm w)-coordinate x) =ᶠ[𝓝 (0 : ℂ)] (fun w => w^m) ∧
    ∃ ξ : ℂ, IsPrimitiveRoot ξ m ∧ ∃ g : G, g • x = x ∧
      (fun w => c.chart (g • c.chart.symm w)) =ᶠ[𝓝 (0 : ℂ)] (fun w => ξ*w)

/-- A holomorphic function on a curve is analytic in a centered chart. -/
theorem centered_analytic {X : Type u} [TopologicalSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (f : X → ℂ)
    (hf : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts f) (x : X)
    (c : ComplexGeometry.CenteredCurveChart a x) : AnalyticAt ℂ (f ∘ c.chart.symm) 0 := by
  let := a.charts
  have h0 : (0 : ℂ) ∈ c.chart.target := c.center ▸ c.chart.map_source c.mem_source
  have hi := c.inverse_holomorphic.contMDiffAt (c.chart.open_target.mem_nhds h0)
  have hc := contMDiffAt_iff_contDiffAt.mp ((hf (c.chart.symm 0)).comp 0 hi)
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((hc.eventually (by norm_num)).mono fun _ hw => hw.differentiableAt one_ne_zero)

/-- A function of the coarse coordinate whose pullback is holomorphic is analytic at every value
of the coordinate. -/
theorem descended_analytic {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X]
    (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X]
    (Q : AnalyticSphereQuotient X a Γ) (P : X → ℂ)
    (hP : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts P)
    (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = P x) (x : X) :
    AnalyticAt ℂ F (Q.coordinate x) := by
  obtain ⟨c, m, hm, -, hpow, ξ, hξ, -⟩ := Q.local_power x
  set u := Q.coordinate x
  let φ : ℂ → ℂ := P ∘ c.chart.symm
  have hφ : AnalyticAt ℂ φ 0 := centered_analytic a P hP x c
  have hφF : φ =ᶠ[𝓝 (0 : ℂ)] fun w => F (u + w^m) := by
    filter_upwards [hpow] with w hw
    simp only [φ, Function.comp_apply, ← hF]
    congr 1
    rw [← hw]
    ring
  have hmul : Tendsto (fun w : ℂ => ξ * w) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ξ).tendsto (0 : ℂ)
  have hinv : (fun w => φ (ξ*w)) =ᶠ[𝓝 (0 : ℂ)] φ := by
    filter_upwards [hφF, hmul.eventually hφF] with w hw hξw
    rw [hξw, hw, mul_pow, hξ.pow_eq_one, one_mul]
  obtain ⟨Φ, hΦ, hφΦ, -, -⟩ := cyclic_holomorphic_descent m hm ξ hξ φ hφ hinv
  obtain ⟨ε, hε, hεe⟩ := Metric.eventually_nhds_iff_ball.mp (hφF.symm.trans hφΦ)
  have hloc : F =ᶠ[𝓝 u] fun z => Φ (z - u) := by
    have hball : Metric.ball u (ε^m) ∈ 𝓝 u := Metric.ball_mem_nhds u (pow_pos hε m)
    filter_upwards [hball] with z hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z - u) hm
    have hwε : w ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right]
      rw [← hw, norm_pow] at hz
      exact (pow_lt_pow_iff_left₀ (norm_nonneg w) hε.le hm.ne').mp hz
    have := hεe w hwε
    simp only at this
    rw [hw, add_sub_cancel] at this
    exact this
  have hΦu : AnalyticAt ℂ (fun z => Φ (z - u)) u :=
    AnalyticAt.comp_of_eq hΦ (analyticAt_id.sub analyticAt_const) (by simp)
  exact hΦu.congr hloc.symm

/-- The common core of automorphic vanishing: a product of holomorphic functions descending to a
function on the coarse plane, meromorphic of nonnegative order at the punctures, with pole order
at most `d` at infinity and more than `d` prescribed zeros, vanishes; if one factor is not
identically zero, the other vanishes. -/
private theorem product_vanishing_core {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X]
    (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ)
    (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G)
    (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W)
    (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x)
    (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p)
    (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0)
    (s : Finset ℂ) (m : ℂ → ℕ)
    (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) :
    (∀ x, G x*W x = 0) ∧ ((∃ x, G x ≠ 0) → ∀ x, W x = 0) := by
  let := a.charts
  have hP : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts (fun x => G x * W x) :=
    (hG : ContMDiff _ _ 1 G).mul (hW : ContMDiff _ _ 1 W)
  have hFa : AnalyticOnNhd ℂ F Set.univ := by
    intro u _
    by_cases hu : u ∈ Q.punctures
    · exact (hfinite u hu).1.meromorphicOrderAt_nonneg_iff_analyticAt.mp (hfinite u hu).2
    · have : u ∈ Set.range Q.coordinate := by
        rw [Q.range_coordinate]; exact hu
      obtain ⟨x, rfl⟩ := this
      exact descended_analytic a Γ Q _ hP F hF x
  have hF0 := sphere_zero_obstruction F hFa d hinfty hord s m hz hm
  have hprod : ∀ x, G x * W x = 0 := fun x => by rw [← hF x, hF0]
  refine ⟨hprod, ?_⟩
  rintro ⟨x₀, hx₀⟩
  have hGc : Continuous G := (hG : ContMDiff _ _ 1 G).continuous
  have hopen : {x | G x ≠ 0} ∈ 𝓝 x₀ :=
    (isOpen_ne_fun hGc continuous_const).mem_nhds hx₀
  apply holomorphic_zero_germ a W hW x₀
  filter_upwards [hopen] with x hx
  exact (mul_eq_zero.mp (hprod x)).resolve_left hx

/-- Automorphic vanishing: for holomorphic `G` and `W` with reciprocal unit multipliers on an
analytic sphere quotient, if the descended product has nonnegative order at the punctures, a pole
of order at most `d` at infinity and finite zeros of total multiplicity greater than `d`, then
`G W = 0`, and `W = 0` whenever `G` is not identically zero. -/
theorem automorphic_vanishing {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X]
    (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ)
    (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G)
    (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W)
    (μ : Γ → X → ℂ)
    (hμ : ∀ g, ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts (μ g))
    (hμ0 : ∀ g x, μ g x ≠ 0)
    (hGa : ∀ g x, G (g • x) = μ g x * G x)
    (hWa : ∀ g x, W (g • x) = (μ g x)⁻¹ * W x)
    (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x)
    (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p)
    (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0)
    (s : Finset ℂ) (m : ℂ → ℕ)
    (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z) (hm : d < ∑ z ∈ s, m z) :
    (∀ x, G x*W x = 0) ∧ ((∃ x, G x ≠ 0) → ∀ x, W x = 0) :=
  product_vanishing_core a Γ Q G W hG hW F hF hfinite d hinfty hord s m hz hm
end ComplexGeometry
namespace ComplexGeometry
universe u v
/-- Vanishing of an invariant product: if the descended product of two holomorphic functions has
nonnegative order at the punctures, a pole of order at most `d` at infinity and finite zeros of
total multiplicity greater than `d`, and `G` is not identically zero, then `W = 0`. -/
theorem invariant_product_vanishing {X : Type u} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ConnectedSpace X]
    (a : ComplexGeometry.Atlas ℂ X) (Γ : Type v) [Group Γ] [MulAction Γ X]
    (Q : AnalyticSphereQuotient X a Γ) (G W : X → ℂ)
    (hG : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts G)
    (hW : ComplexGeometry.Hol a.charts ComplexGeometry.complexCharts W)
    (hinv : ∀ (g : Γ) (x : X), G (g • x)*W (g • x) = G x*W x)
    (F : ℂ → ℂ) (hF : ∀ x, F (Q.coordinate x) = G x*W x)
    (hfinite : ∀ p ∈ Q.punctures, MeromorphicNFAt F p ∧ 0 ≤ meromorphicOrderAt F p)
    (d : ℕ) (hinfty : MeromorphicAt (fun z : ℂ => F z⁻¹) 0)
    (hord : -(d : ℤ) ≤ meromorphicOrderAt (fun z : ℂ => F z⁻¹) 0)
    (s : Finset ℂ) (m : ℂ → ℕ) (hz : ∀ z ∈ s, m z ≤ analyticOrderAt F z)
    (hm : d < ∑ z ∈ s, m z) (hne : ∃ x, G x ≠ 0) : ∀ x, W x = 0 :=
  (product_vanishing_core a Γ Q G W hG hW F hF hfinite d hinfty hord s m hz hm).2 hne
end ComplexGeometry

end
