/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Algebra.MulAction

/-!
# Quotients in stages

For a normal subgroup `D` of a group `G` acting on a space `M`, the quotient group `G ⧸ D` acts on
the orbit space `M / D` by `(gD)[x] = [g x]` (`residualAction`, `residualAction_formula`), and the
orbit space of this residual action is homeomorphic to `M / G` by `[[x]] ↦ [x]`
(`quotientInStages`, `quotientInStages_mk`, `quotientInStages_orbits`). For complex structures in
which the three orbit projections are holomorphic local diffeomorphisms, the identification is
biholomorphic (`quotientInStages_biholomorphic`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Stages
variable {G : Type u} [Group G] {M : Type v} [TopologicalSpace M]
variable [MulAction G M] [ContinuousConstSMul G M] (D : Subgroup G) [D.Normal]
/-- The action of `G ⧸ D` on the orbit space `M / D`: `(gD)[x] = [g x]`. -/
def residualAction : MulAction (G ⧸ D) (MulAction.orbitRel.Quotient D M) where
  smul q y := Quotient.liftOn₂ q y (fun (g : G) (x : M) => Quotient.mk (MulAction.orbitRel D M) (g • x))
    (fun g x g' x' hg hx => by
      obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hx)
      have hk : g⁻¹ * g' ∈ D := QuotientGroup.leftRel_apply.1 hg
      apply Quotient.sound
      apply MulAction.orbitRel_apply.2
      apply MulAction.mem_orbit_iff.2
      refine ⟨⟨g * (d * (g⁻¹ * g')⁻¹) * g⁻¹, ?_⟩, ?_⟩
      · exact ‹D.Normal›.conj_mem _ (D.mul_mem d.2 (D.inv_mem hk)) g
      · show (g * (d * (g⁻¹ * g')⁻¹) * g⁻¹) • (g' • x') = g • x
        rw [← hd, smul_smul, Subgroup.smul_def, smul_smul]
        congr 1
        group)
  one_smul y := by
    induction y using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (one_smul G x)
  mul_smul q q' y := by
    induction q using QuotientGroup.induction_on with
    | H g =>
    induction q' using QuotientGroup.induction_on with
    | H g' =>
    induction y using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (mul_smul g g' x)

/-- The residual action on representatives. -/
theorem residualAction_formula (g : G) (x : M) :
    letI := residualAction (M := M) D
    (QuotientGroup.mk g : G ⧸ D) • (Quotient.mk (MulAction.orbitRel D M) x) =
      Quotient.mk (MulAction.orbitRel D M) (g • x) := rfl

/-- The orbit space of the residual action is the orbit space of `G`. -/
def quotientInStages :
    letI := residualAction (M := M) D
    MulAction.orbitRel.Quotient (G ⧸ D) (MulAction.orbitRel.Quotient D M) ≃ₜ
      MulAction.orbitRel.Quotient G M :=
  letI := residualAction (M := M) D
  let f : MulAction.orbitRel.Quotient (G ⧸ D) (MulAction.orbitRel.Quotient D M) →
      MulAction.orbitRel.Quotient G M :=
    Quotient.lift (Quotient.lift (fun x : M => Quotient.mk (MulAction.orbitRel G M) x)
      (fun x y h => by
        obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨(d : G), hd⟩)))
      (fun y y' h => by
        induction y using Quotient.inductionOn with
        | h x =>
        induction y' using Quotient.inductionOn with
        | h x' =>
        obtain ⟨q, hq⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        induction q using QuotientGroup.induction_on with
        | H g =>
        have hq' : Quotient.mk (MulAction.orbitRel D M) (g • x') =
            Quotient.mk (MulAction.orbitRel D M) x := hq
        obtain ⟨d, hd⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact hq'))
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨((d⁻¹ : D) : G) * g, by
          show (((d⁻¹ : D) : G) * g) • x' = x
          rw [mul_smul, ← hd]
          exact inv_smul_smul d x⟩))
  let f' : MulAction.orbitRel.Quotient G M →
      MulAction.orbitRel.Quotient (G ⧸ D) (MulAction.orbitRel.Quotient D M) :=
    Quotient.lift (fun x : M => Quotient.mk _ (Quotient.mk (MulAction.orbitRel D M) x))
      (fun x y h => by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
        apply Quotient.sound
        apply MulAction.orbitRel_apply.2
        apply MulAction.mem_orbit_iff.2
        exact ⟨(QuotientGroup.mk g : G ⧸ D), congrArg (Quotient.mk _) hg⟩)
  { toFun := f
    invFun := f'
    left_inv := fun z => by
      induction z using Quotient.inductionOn with
      | h y =>
      induction y using Quotient.inductionOn with
      | h x => rfl
    right_inv := fun z => by
      induction z using Quotient.inductionOn with
      | h x => rfl
    continuous_toFun := Continuous.quotient_lift
      (Continuous.quotient_lift continuous_quotient_mk' _) _
    continuous_invFun := Continuous.quotient_lift
      (continuous_quotient_mk'.comp continuous_quotient_mk') _ }

/-- The identification on representatives: `[[x]] ↦ [x]`. -/
theorem quotientInStages_mk (x : M) :
    letI := residualAction (M := M) D
    quotientInStages (M := M) D (Quotient.mk _ (Quotient.mk (MulAction.orbitRel D M) x)) =
      Quotient.mk (MulAction.orbitRel G M) x := rfl

/-- Two points have the same orbit in stages exactly when they have the same `G`-orbit. -/
theorem quotientInStages_orbits (x y : M) :
    letI := residualAction (M := M) D
    Quotient.mk (MulAction.orbitRel (G ⧸ D) (MulAction.orbitRel.Quotient D M))
        (Quotient.mk (MulAction.orbitRel D M) x) =
      Quotient.mk (MulAction.orbitRel (G ⧸ D) (MulAction.orbitRel.Quotient D M))
        (Quotient.mk (MulAction.orbitRel D M) y) ↔
      Quotient.mk (MulAction.orbitRel G M) x=Quotient.mk (MulAction.orbitRel G M) y := by
  let _i := residualAction (M := M) D
  rw [← quotientInStages_mk D x, ← quotientInStages_mk D y]
  exact (quotientInStages (M := M) D).injective.eq_iff.symm

/-- For complex structures in which the three orbit projections are holomorphic local
diffeomorphisms, the identification of the orbit space in stages with `M / G` is
biholomorphic. -/
theorem quotientInStages_biholomorphic {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : Atlas E M) (b : Atlas E (MulAction.orbitRel.Quotient D M))
    (c : Atlas E (MulAction.orbitRel.Quotient G M))
    (d : letI := residualAction (M := M) D
      Atlas E (MulAction.orbitRel.Quotient (G ⧸ D) (MulAction.orbitRel.Quotient D M)))
    (hqD : letI := a.charts; letI := b.charts
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel D M)))
    (hqG : letI := a.charts; letI := c.charts
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (Quotient.mk (MulAction.orbitRel G M)))
    (hres : letI := residualAction (M := M) D; letI := b.charts; letI := d.charts
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1
        (Quotient.mk (MulAction.orbitRel (G ⧸ D) (MulAction.orbitRel.Quotient D M)))) :
    letI := residualAction (M := M) D
    Bihol d.charts c.charts (quotientInStages (M := M) D) := by
  let _i := residualAction (M := M) D
  let _a := a.charts
  let _b := b.charts
  let _c := c.charts
  let _d := d.charts
  constructor
  · show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (quotientInStages (M := M) D)
    intro z
    induction z using Quotient.inductionOn with
    | h y =>
    induction y using Quotient.inductionOn with
    | h x =>
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1
        ((quotientInStages (M := M) D ∘ Quotient.mk (MulAction.orbitRel (G ⧸ D)
          (MulAction.orbitRel.Quotient D M))) ∘ Quotient.mk (MulAction.orbitRel D M)) x :=
      (hqG x).contMDiffAt
    have h₂ := ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hqD x) h₁
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hres _) h₂
  · show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) 1 (quotientInStages (M := M) D).symm
    intro z
    induction z using Quotient.inductionOn with
    | h x =>
    have h₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) 1
        ((quotientInStages (M := M) D).symm ∘ Quotient.mk (MulAction.orbitRel G M)) x :=
      (hres _).contMDiffAt.comp x (hqD x).contMDiffAt
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (hqG x) h₁
end Stages
end ComplexGeometry.Finite
end
