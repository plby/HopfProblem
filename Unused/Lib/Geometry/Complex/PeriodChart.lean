/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodChart

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodChart`

Moved here verbatim from `Lib/Geometry/Complex/PeriodChart.lean`: a real smooth chart
representation gives a real smooth map (`ComplexManifold.real_contMDiffAt_of_chartRep` states
the same for all orders). The old proof of `normalized_frame_exists`, whose initial quotient
frame came from `quotientFrame_exists`, is kept verbatim below as text.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map which is continuous at `x` and whose representation in the preferred charts is real
smooth at the image of `x` is real smooth at `x`. -/
theorem contMDiffAt_real_of_chartRep {f : M → N} {x : M} (hc : ContinuousAt f x)
    (h : ContDiffAt ℝ ∞ (chartAt Y (f x) ∘ f ∘ (chartAt X x).symm) (chartAt X x x)) :
    ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, Y) ∞ f x := by
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

end ComplexGeometry

end

/-
The old statement and proof of `ComplexGeometry.normalized_frame_exists`, with its section header:


section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

theorem normalized_frame_exists (b₀ : B) :
    let n := Module.finrank ℂ F
    ∃ e : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)),
      ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧
      ∃ Z : B → Matrix (Fin n) (Fin n) ℂ,
      ∃ L : B → (W →L[ℂ] (Fin n → ℂ)),
        (∀ i j, HolOn a.charts (inferInstance : ChartedSpace ℂ ℂ) (fun b => Z b i j) U) ∧
        HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] (Fin n → ℂ))
          (W →L[ℂ] (Fin n → ℂ))) L U ∧
        Z b₀ = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
        ∀ b ∈ U, (L b).toLinearMap.ker = P.plane b ∧ IsUnit ((Z b).map Complex.im).det ∧
          ∀ x y, L b (R.embed (e.symm (x,y))) =
            (fun i => (x i : ℂ)) + (Z b).mulVec (fun i => (y i : ℂ)) := by
  intro n
  let _i := a.charts
  have _j := a.manifold
  have hcF : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨Q, hb₀Q, -⟩ := quotientFrame_exists P b₀
  have hQh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
  -- complex coordinates on `F` and the frame read in them
  have hn : Module.finrank ℂ F = Module.finrank ℂ (Fin n → ℂ) := by rw [Module.finrank_fin_fun]
  let κ : F ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofFinrankEq F (Fin n → ℂ) hn).toContinuousLinearEquiv
  let L₀ : B → (W →L[ℂ] (Fin n → ℂ)) := fun b => (κ : F →L[ℂ] (Fin n → ℂ)).comp (Q.matrix b)
  have hL₀ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] (Fin n → ℂ)) 1 L₀ Q.domain :=
    contMDiffOn_const.clm_comp hQh
  have hL₀_apply : ∀ b w, L₀ b w = κ (Q.matrix b w) := fun b w => rfl
  -- the real basis `e_i`, `f_i = J e_i` of `V`
  let T₀ : V ≃L[ℝ] F := frameRealEquiv P Q b₀ hb₀Q
  let J : ComplexStructure (V := V) :=
    planeComplexStructureEquiv R ⟨P.plane b₀, P.transverse b₀⟩
  have hJ : ∀ v, Q.matrix b₀ (R.embed (J.val v)) = Complex.I • Q.matrix b₀ (R.embed v) := by
    intro v
    rw [← map_smul]
    apply Q.matrix_eq_of_sub_mem hb₀Q
    have h := quotient_intertwines R (P.plane b₀) (P.transverse b₀) v
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply] at h
    exact (Submodule.Quotient.eq _).1 h
  let ev : Fin n → V := fun i => T₀.symm (κ.symm (Pi.single i 1))
  let fv : Fin n → V := fun i => J.val (ev i)
  have hev : ∀ i, L₀ b₀ (R.embed (ev i)) = Pi.single i 1 := fun i => by
    rw [hL₀_apply, ← frameRealEquiv_apply P Q b₀ hb₀Q]
    show κ (T₀ (T₀.symm (κ.symm (Pi.single i 1)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hfv : ∀ i, L₀ b₀ (R.embed (fv i)) = Complex.I • Pi.single i 1 := fun i => by
    rw [hL₀_apply, hJ, map_smul, ← hev i]
    rfl
  -- the complex extension of the `e_i`, the normalizing matrix `G_b = L₀_b ∘ E₀`
  let E₀ : (Fin n → ℂ) →L[ℂ] W :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℂ (fun i => R.embed (ev i)))
  have hE₀ : ∀ c, E₀ c = ∑ i, c i • R.embed (ev i) := fun c =>
    Fintype.linearCombination_apply ℂ _ c
  have hE₀_single : ∀ i, E₀ (Pi.single i 1) = R.embed (ev i) := fun i => by
    rw [hE₀]
    simp [Pi.single_apply]
  let G : B → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := fun b => (L₀ b).comp E₀
  have hG : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 1 G Q.domain :=
    hL₀.clm_comp contMDiffOn_const
  have hG₀ : G b₀ = 1 := by
    refine ContinuousLinearMap.ext fun c => ?_
    show L₀ b₀ (E₀ c) = c
    rw [hE₀, map_sum]
    simp_rw [map_smul, hev]
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  let U : Set B := (Q.domain : Set B) ∩ {b | IsUnit (G b)}
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (f := G)
      (t := {T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) | IsUnit T}) hG.continuousOn Q.domain.isOpen
      Units.isOpen
  have hb₀U : b₀ ∈ U := ⟨hb₀Q, by show IsUnit (G b₀); rw [hG₀]; exact isUnit_one⟩
  -- the normalized quotient frame
  let L : B → (W →L[ℂ] (Fin n → ℂ)) := fun b => (Ring.inverse (G b)).comp (L₀ b)
  have hL : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] (Fin n → ℂ)) 1 L U :=
    (holOn_ringInverse a hU (hG.mono inter_subset_left) fun b hb => hb.2).clm_comp
      (hL₀.mono inter_subset_left)
  have hL_apply : ∀ b w, L b w = Ring.inverse (G b) (L₀ b w) := fun b w => rfl
  have hLe : ∀ b ∈ U, ∀ i, L b (R.embed (ev i)) = Pi.single i 1 := fun b hb i => by
    rw [hL_apply, ← hE₀_single, ← ContinuousLinearMap.comp_apply (L₀ b) E₀]
    exact ringInverse_comp_apply hb.2 _
  have hLinj : ∀ b ∈ U, ∀ v, L b (R.embed v) = 0 → v = 0 := by
    intro b hb v hv
    rw [hL_apply] at hv
    have h₁ : L₀ b (R.embed v) = 0 := by
      have h := congrArg (G b) hv
      rwa [comp_ringInverse_apply hb.2, map_zero] at h
    rw [hL₀_apply, map_eq_zero_iff κ κ.injective, ← frameRealEquiv_apply P Q b hb.1] at h₁
    exact (frameRealEquiv P Q b hb.1).injective (h₁.trans (map_zero _).symm)
  -- the period matrix and the real coordinate map
  let Z : B → Matrix (Fin n) (Fin n) ℂ := fun b => Matrix.of fun i j => L b (R.embed (fv j)) i
  let Ψ : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] V :=
    (Fintype.linearCombination ℝ ev).comp (LinearMap.fst ℝ _ _) +
      (Fintype.linearCombination ℝ fv).comp (LinearMap.snd ℝ _ _)
  have hΨ : ∀ x y, Ψ (x, y) = ∑ i, x i • ev i + ∑ i, y i • fv i := fun x y => by
    simp [Ψ, Fintype.linearCombination_apply]
  have hformula : ∀ b ∈ U, ∀ x y, L b (R.embed (Ψ (x, y))) =
      (fun i => (x i : ℂ)) + (Z b).mulVec (fun i => (y i : ℂ)) := by
    intro b hb x y
    have h₁ : L b (R.embed (Ψ (x, y))) =
        ∑ i, x i • L b (R.embed (ev i)) + ∑ i, y i • L b (R.embed (fv i)) := by
      rw [hΨ, map_add, map_sum, map_sum, map_add, map_sum, map_sum]
      simp_rw [map_smul, ContinuousLinearMap.map_smul_of_tower]
    rw [h₁]
    funext k
    simp only [hLe b hb, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      Complex.real_smul, Matrix.mulVec, dotProduct, Z, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    simp [mul_comm]
  have hZ₀ : Z b₀ = Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    show L b₀ (R.embed (fv j)) i = _
    rw [hL_apply, hG₀, Ring.inverse_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      hfv]
    simp [Matrix.one_apply, Pi.single_apply]
  have hΨinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ hu
    have h := hformula b₀ hb₀U x y
    rw [hu, map_zero, map_zero, hZ₀] at h
    have hk : ∀ k, (0 : ℂ) = (x k : ℂ) + Complex.I * (y k : ℂ) := fun k => by
      have h' := congrFun h k
      simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Matrix.smul_apply] using h'
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · have h' := congrArg Complex.re (hk k)
      simpa using h'.symm
    · have h' := congrArg Complex.im (hk k)
      simpa using h'.symm
  have hdim : Module.finrank ℝ ((Fin n → ℝ) × (Fin n → ℝ)) = Module.finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_fin_fun,
      plane_half_dimension R (P.plane b₀) (P.transverse b₀), P.rank b₀]
    omega
  have hΨbij : Function.Bijective Ψ :=
    ⟨hΨinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΨinj⟩
  let e : V ≃L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (LinearEquiv.ofBijective Ψ hΨbij).toContinuousLinearEquiv.symm
  have he : ∀ u, e.symm u = Ψ u := fun u => rfl
  refine ⟨e, ⟨U, hU⟩, hb₀U, Z, L, ?_, hL, hZ₀, fun b hb => ⟨?_, ?_, fun x y => ?_⟩⟩
  · intro i j
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, ℂ) 1 (fun b => L b (R.embed (fv j)) i) U
    exact (contMDiffOn_const (c := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i)).clm_apply
      (hL.clm_apply contMDiffOn_const)
  · ext w
    rw [LinearMap.mem_ker, ← Q.kernel b hb.1, LinearMap.mem_ker]
    show L b w = 0 ↔ Q.matrix b w = 0
    constructor
    · intro hw
      rw [hL_apply] at hw
      have h := congrArg (G b) hw
      rw [comp_ringInverse_apply hb.2, map_zero, hL₀_apply] at h
      exact (map_eq_zero_iff κ κ.injective).1 h
    · intro hw
      rw [hL_apply, hL₀_apply, hw, map_zero, map_zero]
  · have key : ∀ y : Fin n → ℝ, ((Z b).map Complex.im).mulVec y = 0 → y = 0 := by
      intro y hy
      have hv : L b (R.embed (Ψ (-((Z b).map Complex.re).mulVec y, y))) = 0 := by
        rw [hformula b hb]
        funext k
        rw [Pi.add_apply, Pi.zero_apply]
        apply Complex.ext
        · simp [re_mulVec_ofReal]
        · simp [im_mulVec_ofReal, hy]
      have h := hΨinj ((hLinj b hb _ hv).trans (map_zero Ψ).symm)
      exact congrArg Prod.snd h
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro y y' h
    exact sub_eq_zero.1 (key (y - y') (by rw [Matrix.mulVec_sub, h, sub_self]))
  · rw [he]
    exact hformula b hb x y
-/

#print axioms ComplexGeometry.contMDiffAt_real_of_chartRep
