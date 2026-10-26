/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.NormalForm
import Lib.Geometry.Complex.Cusp.ExponentialQuotient

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uS uE uV uW uG uC
section
variable {S : Type uS} [TopologicalSpace S]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable (r : ℕ) (a : Atlas E S) (R : RealForm V W)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable (G : Type uG) [Group G] [MulAction G S]
structure EquivariantPeriodPlane where
  family : HolomorphicPeriodFamily (Fin r → ℂ) a R
  representation : G →* (V ≃L[ℝ] V)
  lattice : ∀ g x, x ∈ Λ ↔ representation g x ∈ Λ
  covariance : ∀ g, Covariant family family (fun s => g • s) (representation g).toContinuousLinearMap
  proper : ProperlyDiscontinuousSMul G S
  holomorphic : ∀ g : G, Hol a.charts a.charts (fun s : S => g • s)
theorem equivariantPeriodPlane_fixed (P : EquivariantPeriodPlane r a R Λ G)
    (g : G) (s : S) (hs : g • s=s) :
    (P.family.plane s).map (complexify R R (P.representation g).toContinuousLinearMap).toLinearMap = P.family.plane s := by
  apply le_antisymm
  · simpa only [hs] using P.covariance g s
  · intro w hw
    have his : g⁻¹ • s=s := (congrArg (fun x : S => g⁻¹ • x) hs.symm).trans (inv_smul_smul g s)
    have hv := P.covariance g⁻¹ s (Submodule.mem_map_of_mem hw)
    dsimp only at hv
    rw [his] at hv
    refine Submodule.mem_map.mpr ⟨complexify R R (P.representation g⁻¹).toContinuousLinearMap w,hv,?_⟩
    simp only [ContinuousLinearMap.coe_coe,complexify_apply,map_add,R.re_embed,R.re_I_embed,
      R.im_embed,R.im_I_embed,add_zero,zero_add]
    simp only [map_inv,ContinuousLinearEquiv.coe_coe,map_zero,smul_zero,add_zero,zero_add]
    change R.embed ((P.representation g) ((P.representation g).symm (R.re w))) +
      Complex.I • R.embed ((P.representation g) ((P.representation g).symm (R.im w))) = w
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,R.decompose]
end
section
variable {S : Type uS} [TopologicalSpace S]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {r : ℕ} {a : Atlas ℂ S} {R : RealForm V W}
variable {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
variable {G : Type uG} [Group G] [MulAction G S]
structure PeriodCuspMark (P : EquivariantPeriodPlane r a R Λ G) where
  peripheral : G
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  coordinate : OpenPartialHomeomorph S ℂ
  target : coordinate.target={s : ℂ | -Real.log radius/(2*Real.pi) < s.im}
  holomorphic : HolOn a.charts complexCharts coordinate coordinate.source
  inverse_holomorphic : HolOn complexCharts a.charts coordinate.symm coordinate.target
  shift : ∀ x ∈ coordinate.source, peripheral • x ∈ coordinate.source ∧ coordinate (peripheral • x)=coordinate x+1
  primitive : ∀ t : ℝ,
    (∃ g : G, ∀ x ∈ coordinate.source, g • x ∈ coordinate.source ∧ coordinate (g • x)=coordinate x+t) ↔
      ∃ n : ℤ, t=n
  integralBasis : ((Fin r → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] Λ
  realBasis : GraphReal r ≃L[ℝ] V
  complexBasis : GraphComplex r ≃L[ℂ] W
  integral_compatible : ∀ u w : Fin r → ℤ,
    realBasis ((fun j => (u j:ℝ)),(fun j => (w j:ℝ))) = (integralBasis (u,w)).val
  complex_compatible : ∀ v, complexBasis ((normalizedRealForm r).embed v)=R.embed (realBasis v)
  block : Matrix (Fin r) (Fin r) ℤ
  monodromy : ∀ v : GraphReal r,
    P.representation peripheral (realBasis v)=
      realBasis (v.1,v.2+(block.map (Int.cast : ℤ → ℝ)).mulVec v.1)
  correction : ℂ → Matrix (Fin r) (Fin r) ℂ
  correction_holomorphic : ∀ i j, AnalyticOnNhd ℂ (fun q => correction q i j) (Metric.ball 0 radius)
  quotientFrame : QuotientFrame P.family
  frame_domain : coordinate.source ⊆ quotientFrame.domain
  frame_equation : ∀ x ∈ coordinate.source, ∀ v : GraphComplex r,
    quotientFrame.matrix x (complexBasis v) =
      (-coordinate x • block.map (Int.cast : ℤ → ℂ)+
        correction (Complex.exp (2*Real.pi*Complex.I*coordinate x))).mulVec v.1+v.2
structure ToricPeriodCuspMark (P : EquivariantPeriodPlane r a R Λ G) extends PeriodCuspMark P where
  unimodular : IsUnit block.det
  unit_estimate : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ < radius ∧
    ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
      ‖realMatrixOperator ((2*Real.pi/Real.log ‖q‖) • (correction q).map Complex.im)‖ < ε
structure MarkedPeriodPlane (κ : Type uC) where
  plane : EquivariantPeriodPlane r a R Λ G
  cusp : κ → ToricPeriodCuspMark plane
end
end ComplexGeometry
end
