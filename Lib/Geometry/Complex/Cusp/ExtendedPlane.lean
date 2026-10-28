/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.NormalForm
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Periodic

/-!
# Graph form and removability

A holomorphic family of `g`-planes in `ℂ^g × ℂ^g` near `0` whose value at `0` is transverse to
the vanishing subspace `0 × ℂ^g` is, on a smaller disc, the graph `y = -C(q) z` of a holomorphic
matrix (`extended_plane_graph`). A holomorphic matrix `Q` on a cusp region with
`Q(ζ+1) = Q(ζ) + B` and bounded `Q - ζB` on a fundamental strip is `ζB + C(e^{2πiζ})` with `C`
holomorphic on the full disc (`bounded_log_remainder`). For an equivariant period plane whose
untwisting extends transversally, the normalized frame `[-ζA + C(q), I]`
(`normalizedPeriodFrame`) cuts out the plane, is covariant, and detects real nondegeneracy
(`equivariant_plane_normalized_frame`).
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling

section Graph
variable {g : ℕ}

/-- The matrix of the first block of a linear map into the graph space. -/
private def firstBlock (A : (Fin g → ℂ) →L[ℂ] GraphComplex g) : Matrix (Fin g) (Fin g) ℂ :=
  LinearMap.toMatrix' ((ContinuousLinearMap.fst ℂ _ _).comp A).toLinearMap

/-- The matrix of the second block of a linear map into the graph space. -/
private def secondBlock (A : (Fin g → ℂ) →L[ℂ] GraphComplex g) : Matrix (Fin g) (Fin g) ℂ :=
  LinearMap.toMatrix' ((ContinuousLinearMap.snd ℂ _ _).comp A).toLinearMap

private theorem firstBlock_mulVec (A : (Fin g → ℂ) →L[ℂ] GraphComplex g) (v : Fin g → ℂ) :
    (firstBlock A).mulVec v = (A v).1 := by
  rw [firstBlock, LinearMap.toMatrix'_mulVec]; rfl

private theorem secondBlock_mulVec (A : (Fin g → ℂ) →L[ℂ] GraphComplex g) (v : Fin g → ℂ) :
    (secondBlock A).mulVec v = (A v).2 := by
  rw [secondBlock, LinearMap.toMatrix'_mulVec]; rfl

private theorem block_differentiable {U : Set ℂ} {A : ℂ → (Fin g → ℂ) →L[ℂ] GraphComplex g}
    (hA : DifferentiableOn ℂ A U) (i j : Fin g) :
    DifferentiableOn ℂ (fun z => firstBlock (A z) i j) U ∧
    DifferentiableOn ℂ (fun z => secondBlock (A z) i j) U := by
  have h (w : GraphComplex g →L[ℂ] (Fin g → ℂ)) :
      DifferentiableOn ℂ (fun z => w (A z (Pi.single j 1)) i) U := by
    have h1 : DifferentiableOn ℂ (fun z => A z (Pi.single j 1)) U :=
      hA.clm_apply (differentiableOn_const _)
    exact (differentiable_apply i).comp_differentiableOn (w.differentiable.comp_differentiableOn h1)
  constructor
  · simpa [firstBlock, LinearMap.toMatrix'_apply] using h (ContinuousLinearMap.fst ℂ _ _)
  · simpa [secondBlock, LinearMap.toMatrix'_apply] using h (ContinuousLinearMap.snd ℂ _ _)

end Graph

/-- A holomorphic plane family transverse at `0` to the vanishing subspace is a holomorphic graph
near `0`. -/
theorem extended_plane_graph {g : ℕ} (R : ℝ) (hR : 0 < R)
    (Ψ : ℂ → Submodule ℂ (GraphComplex g))
    (hframe : ∀ q ∈ Metric.ball (0:ℂ) R, ∃ U : Set ℂ, IsOpen U ∧ q ∈ U ∧
      U ⊆ Metric.ball 0 R ∧ ∃ A : ℂ → (Fin g → ℂ) →L[ℂ] GraphComplex g,
        DifferentiableOn ℂ A U ∧ ∀ z ∈ U,
          Function.Injective (A z) ∧ (A z).toLinearMap.range=Ψ z)
    (htrans : IsCompl (Ψ 0) (LinearMap.inr ℂ (Fin g → ℂ) (Fin g → ℂ)).range) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∃ C : ℂ → Matrix (Fin g) (Fin g) ℂ,
      (∀ i j, AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 ρ)) ∧
      ∀ q ∈ Metric.ball 0 ρ, Ψ q=originalGraphPlane (C q) := by
  obtain ⟨U, hUo, h0U, hUR, A, hA, hAinj⟩ := hframe 0 (Metric.mem_ball_self hR)
  set M₁ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun z => firstBlock (A z)
  set M₂ : ℂ → Matrix (Fin g) (Fin g) ℂ := fun z => secondBlock (A z)
  -- the first block is invertible at zero
  have hinj0 : Function.Injective (M₁ 0).mulVec := by
    change Function.Injective (M₁ 0).mulVecLin
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv' : (A 0 v).1 = 0 := by rw [← firstBlock_mulVec]; exact hv
    have hmem : A 0 v ∈ Ψ 0 := by rw [← (hAinj 0 h0U).2]; exact ⟨v, rfl⟩
    have hmem' : A 0 v ∈ (LinearMap.inr ℂ (Fin g → ℂ) (Fin g → ℂ)).range :=
      ⟨(A 0 v).2, Prod.ext hv'.symm rfl⟩
    have := Submodule.disjoint_def.mp htrans.disjoint _ hmem hmem'
    exact (hAinj 0 h0U).1 (by rw [this, map_zero])
  have hdet0 : (M₁ 0).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj0)).ne_zero
  -- the determinant stays nonzero near zero
  have hdetc : ContinuousOn (fun z => (M₁ z).det) U := by
    have : ContinuousOn M₁ U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      ((block_differentiable hA i j).1).continuousOn
    exact (Continuous.matrix_det continuous_id).comp_continuousOn this
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hev : ∀ᶠ z in 𝓝 (0:ℂ), (M₁ z).det ≠ 0 :=
    (hdetc.continuousAt (hUo.mem_nhds h0U)).eventually_ne hdet0
  obtain ⟨ε, hε, hεdet⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set ρ := min (min δ ε) (R/2)
  have hρ0 : 0 < ρ := lt_min (lt_min hδ hε) (by linarith)
  have hρR : ρ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hball : Metric.ball (0:ℂ) ρ ⊆ U := (Metric.ball_subset_ball
    ((min_le_left _ _).trans (min_le_left _ _))).trans hδU
  have hdetρ : ∀ z ∈ Metric.ball (0:ℂ) ρ, (M₁ z).det ≠ 0 := fun z hz =>
    hεdet z (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz)
  refine ⟨ρ, hρ0, hρR, fun z => -(M₂ z * (M₁ z)⁻¹), ?_, ?_⟩
  · intro i j
    refine (DifferentiableOn.analyticOnNhd ?_ Metric.isOpen_ball)
    have hinv : ∀ k l, DifferentiableOn ℂ (fun z => (M₁ z)⁻¹ k l) (Metric.ball 0 ρ) := by
      intro k l
      have he : ∀ z, (M₁ z)⁻¹ k l = Ring.inverse (M₁ z).det * (M₁ z).adjugate k l := by
        intro z; rw [Matrix.inv_def]; rfl
      simp only [he]
      refine DifferentiableOn.mul ?_ ?_
      · have hd : DifferentiableOn ℂ (fun z => (M₁ z).det) (Metric.ball 0 ρ) := by
          simp only [Matrix.det_apply]
          refine DifferentiableOn.fun_sum fun σ _ => ?_
          refine DifferentiableOn.const_smul (DifferentiableOn.fun_finsetProd fun m _ => ?_) _
          exact ((block_differentiable hA _ _).1).mono hball
        refine (hd.inv fun z hz => hdetρ z hz).congr fun z hz => ?_
        rw [Ring.inverse_eq_inv']
        rfl
      · simp only [Matrix.adjugate_apply, Matrix.det_apply]
        refine DifferentiableOn.fun_sum fun σ _ => ?_
        refine DifferentiableOn.const_smul (DifferentiableOn.fun_finsetProd fun m _ => ?_) _
        simp only [Matrix.updateRow_apply]
        split
        · simp only [Pi.single_apply]; exact differentiableOn_const _
        · exact ((block_differentiable hA _ _).1).mono hball
    simp only [Matrix.neg_apply, Matrix.mul_apply]
    refine DifferentiableOn.neg (DifferentiableOn.fun_sum fun k _ => ?_)
    exact (((block_differentiable hA i k).2).mono hball).mul (hinv k j)
  · intro z hz
    have hzU := hball hz
    have hu : IsUnit (M₁ z).det := isUnit_iff_ne_zero.mpr (hdetρ z hz)
    rw [← (hAinj z hzU).2]
    ext w
    rw [originalGraphPlane_mem]
    constructor
    · rintro ⟨v, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, Matrix.neg_mulVec, neg_neg]
      rw [← firstBlock_mulVec, ← secondBlock_mulVec]
      show (M₂ z).mulVec v = (M₂ z * (M₁ z)⁻¹).mulVec ((M₁ z).mulVec v)
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    · intro hw
      refine ⟨(M₁ z)⁻¹.mulVec w.1, ?_⟩
      simp only [ContinuousLinearMap.coe_coe]
      apply Prod.ext
      · rw [← firstBlock_mulVec]
        change (M₁ z).mulVec ((M₁ z)⁻¹.mulVec w.1) = w.1
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      · rw [← secondBlock_mulVec, hw, Matrix.neg_mulVec, neg_neg, Matrix.mulVec_mulVec]

/-- A periodic-after-subtraction holomorphic matrix with bounded remainder on a strip is a
holomorphic function of `q = e^{2πiζ}` on the full disc. -/
theorem bounded_log_remainder {g : ℕ} (B : Matrix (Fin g) (Fin g) ℤ)
    (Y : ℝ) (Q : ℂ → Matrix (Fin g) (Fin g) ℂ)
    (hQ : ∀ i j, DifferentiableOn ℂ (fun ζ => Q ζ i j) {ζ : ℂ | Y < ζ.im})
    (hshift : ∀ ζ : ℂ, Y < ζ.im → Q (ζ+1)=Q ζ+B.map (Int.cast : ℤ → ℂ))
    (hbounded : ∃ K : ℝ, ∀ ζ : ℂ, Y < ζ.im → 0 ≤ ζ.re → ζ.re ≤ 1 →
      ∀ i j, ‖(Q ζ-ζ • B.map (Int.cast : ℤ → ℂ)) i j‖ ≤ K) :
    ∃ C : ℂ → Matrix (Fin g) (Fin g) ℂ,
      (∀ i j, AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 (Real.exp (-2*Real.pi*Y)))) ∧
      ∀ ζ : ℂ, Y < ζ.im → Q ζ=ζ • B.map (Int.cast : ℤ → ℂ)+C (Complex.exp (2*Real.pi*Complex.I*ζ)) := by
  obtain ⟨K, hK⟩ := hbounded
  set Bc := B.map (Int.cast : ℤ → ℂ)
  let D : ℂ → Matrix (Fin g) (Fin g) ℂ := fun ζ => if Y < ζ.im then Q ζ - ζ • Bc else 0
  have hper (i j : Fin g) : Function.Periodic (fun ζ => D ζ i j) 1 := by
    intro ζ
    simp only [D, Complex.add_im, Complex.one_im, add_zero]
    split
    · rename_i h
      rw [hshift ζ h]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · rfl
  have hq (ζ : ℂ) : Function.Periodic.qParam 1 ζ = Complex.exp (2*Real.pi*Complex.I*ζ) := by
    simp [Function.Periodic.qParam]
  let C : ℂ → Matrix (Fin g) (Fin g) ℂ := fun q i j =>
    Function.Periodic.cuspFunction 1 (fun ζ => D ζ i j) q
  have hC (ζ : ℂ) (i j : Fin g) : C (Complex.exp (2*Real.pi*Complex.I*ζ)) i j = D ζ i j := by
    rw [← hq]; exact Function.Periodic.eq_cuspFunction one_ne_zero (hper i j) ζ
  have hDdiff (i j : Fin g) (ζ : ℂ) (hζ : Y < ζ.im) : DifferentiableAt ℂ (fun ζ => D ζ i j) ζ := by
    have hopen : IsOpen {ζ : ℂ | Y < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
    have h1 : DifferentiableAt ℂ (fun ζ => (Q ζ - ζ • Bc) i j) ζ := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hQ i j).differentiableAt (hopen.mem_nhds hζ)).sub
        (differentiableAt_id.mul (differentiableAt_const _))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hζ] with w hw
    simp only [D, if_pos (show Y < w.im from hw)]
  refine ⟨C, fun i j => ?_, fun ζ hζ => ?_⟩
  · refine DifferentiableOn.analyticOnNhd (fun q hq' => ?_) Metric.isOpen_ball
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hq0 : q = 0
    · subst hq0
      refine Function.Periodic.differentiableAt_cuspFunction_zero zero_lt_one (hper i j) ?_ ?_
      · refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨Y+1, fun b hb z hz => ?_⟩)
        exact hDdiff i j z (by rw [hz]; linarith)
      · refine Asymptotics.IsBigO.of_bound (max K 0) ?_
        refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨Y+1, fun b hb z hz => ?_⟩)
        have hzY : Y < z.im := by rw [hz]; linarith
        simp only [Pi.one_apply, norm_one, mul_one]
        set n := ⌊z.re⌋
        have hper' := (hper i j).sub_int_mul_eq (x := z) n
        simp only [mul_one] at hper'
        rw [← hper']
        have hw : Y < (z - n).im := by simpa using hzY
        simp only [D, if_pos hw]
        refine (hK (z - n) hw ?_ ?_ i j).trans (le_max_left _ _)
        · simp only [Complex.sub_re, Complex.intCast_re, sub_nonneg]; exact Int.floor_le z.re
        · simp only [Complex.sub_re, Complex.intCast_re]
          linarith [Int.lt_floor_add_one z.re]
    · have hinv := Function.Periodic.qParam_right_inv (h := 1) one_ne_zero hq0
      rw [← hinv]
      refine Function.Periodic.differentiableAt_cuspFunction one_ne_zero (hper i j) ?_
      apply hDdiff
      rw [Function.Periodic.im_invQParam]
      have hlt : Real.log ‖q‖ < -2*Real.pi*Y := by
        rw [← Real.log_exp (-2*Real.pi*Y)]
        exact Real.log_lt_log (norm_pos_iff.mpr hq0) (by simpa using hq')
      have := Real.pi_pos
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith
  · ext i j
    have := hC ζ i j
    simp only [D, if_pos hζ] at this
    simp only [Matrix.add_apply, this, Matrix.sub_apply]
    ring

/-- The normalized period frame `[-ζA + C(q), I]`. -/
def normalizedPeriodFrame {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ)
    (C : ℂ → Matrix (Fin g) (Fin g) ℂ) (ζ : ℂ) :
    GraphComplex g →L[ℂ] (Fin g → ℂ) :=
  graphQuotient (-ζ • A.map (Int.cast : ℤ → ℂ) +
    C (Complex.exp (2*Real.pi*Complex.I*ζ)))

theorem normalizedPeriodFrame_apply {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ)
    (C : ℂ → Matrix (Fin g) (Fin g) ℂ) (ζ : ℂ) (v : GraphComplex g) :
    normalizedPeriodFrame A C ζ v = v.2 +
      (-ζ • A.map (Int.cast : ℤ → ℂ) + C (Complex.exp (2*Real.pi*Complex.I*ζ))).mulVec v.1 ∧
    normalizedPeriodFrame A C ζ v =
      blockPeriod (-ζ • A.map (Int.cast : ℤ → ℂ) + C (Complex.exp (2*Real.pi*Complex.I*ζ))) v := by
  rw [normalizedPeriodFrame, graphQuotient_apply]
  exact ⟨add_comm _ _, rfl⟩

/-- An equivariant period plane whose untwisting extends transversally is cut out by the
normalized frame, which is holomorphic and covariant and detects real nondegeneracy. -/
theorem equivariant_plane_normalized_frame {g : ℕ}
    (A : Matrix (Fin g) (Fin g) ℤ) (hA : IsUnit A.det) (Y R : ℝ) (hR : 0 < R)
    (hdisc : Real.exp (-2*Real.pi*Y) ≤ R)
    (P Ψ : ℂ → Submodule ℂ (GraphComplex g))
    (hP : ∀ ζ : ℂ, Y < ζ.im → ∃ U : Set ℂ, IsOpen U ∧ ζ ∈ U ∧
      U ⊆ {z : ℂ | Y < z.im} ∧ ∃ L : ℂ → (Fin g → ℂ) →L[ℂ] GraphComplex g,
        DifferentiableOn ℂ L U ∧ ∀ z ∈ U,
          Function.Injective (L z) ∧ (L z).toLinearMap.range=P z)
    (hcov : ∀ ζ : ℂ, Y < ζ.im → P (ζ+1)=(P ζ).map
      (NormedSpace.exp (blockNilpotentOperator (A.map (Int.cast : ℤ → ℂ)))).toLinearMap)
    (hframe : ∀ q ∈ Metric.ball (0:ℂ) R, ∃ U : Set ℂ, IsOpen U ∧ q ∈ U ∧
      U ⊆ Metric.ball 0 R ∧ ∃ L : ℂ → (Fin g → ℂ) →L[ℂ] GraphComplex g,
        DifferentiableOn ℂ L U ∧ ∀ z ∈ U,
          Function.Injective (L z) ∧ (L z).toLinearMap.range=Ψ z)
    (huntwist : ∀ ζ : ℂ, Y < ζ.im →
      (P ζ).map (NormedSpace.exp ((-ζ) •
        blockNilpotentOperator (A.map (Int.cast : ℤ → ℂ)))).toLinearMap =
        Ψ (Complex.exp (2*Real.pi*Complex.I*ζ)))
    (htrans : IsCompl (Ψ 0) (LinearMap.inr ℂ (Fin g → ℂ) (Fin g → ℂ)).range) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ρ < Real.exp (-2*Real.pi*Y) ∧
      ∃ C : ℂ → Matrix (Fin g) (Fin g) ℂ,
        (∀ i j, AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 ρ)) ∧
        (∀ q ∈ Metric.ball 0 ρ, Ψ q=originalGraphPlane (C q)) ∧
        DifferentiableOn ℂ (normalizedPeriodFrame A C)
          {ζ : ℂ | ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ} ∧
        ∀ ζ : ℂ, ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ →
          let Q := -ζ • A.map (Int.cast : ℤ → ℂ) + C (Complex.exp (2*Real.pi*Complex.I*ζ))
          P ζ=(normalizedPeriodFrame A C ζ).toLinearMap.ker ∧
          P ζ=originalGraphPlane Q ∧
          (P ζ).map (NormedSpace.exp ((-ζ) •
            blockNilpotentOperator (A.map (Int.cast : ℤ → ℂ)))).toLinearMap =
            originalGraphPlane (C (Complex.exp (2*Real.pi*Complex.I*ζ))) ∧
          (∀ v : GraphComplex g, normalizedPeriodFrame A C (ζ+1)
            (v+blockNilpotentOperator (A.map (Int.cast : ℤ → ℂ)) v)=
            normalizedPeriodFrame A C ζ v) ∧
          (IsCompl (P ζ) (conjugate (normalizedRealForm g) (P ζ)) ↔
            IsUnit (Q.map Complex.im).det) ∧
          (Function.Bijective (fun v : GraphReal g =>
            normalizedPeriodFrame A C ζ ((normalizedRealForm g).embed v)) ↔
            IsUnit (Q.map Complex.im).det) := by
  obtain ⟨ρ₀, hρ₀, hρ₀R, C, hC, hΨ⟩ := extended_plane_graph R hR Ψ hframe htrans
  set ρ := min ρ₀ (Real.exp (-2*Real.pi*Y) / 2)
  have hexp := Real.exp_pos (-2*Real.pi*Y)
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) hρ₀R
  have hρY : ρ < Real.exp (-2*Real.pi*Y) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub : Metric.ball (0:ℂ) ρ ⊆ Metric.ball 0 ρ₀ := Metric.ball_subset_ball (min_le_left _ _)
  set Bc := A.map (Int.cast : ℤ → ℂ)
  refine ⟨ρ, hρ, hρR, hρY, C, fun i j => (hC i j).mono hsub, fun q hq => hΨ q (hsub hq), ?_, ?_⟩
  · -- the frame is holomorphic in `ζ`
    have hform : ∀ ζ, normalizedPeriodFrame A C ζ = ContinuousLinearMap.snd ℂ _ _ +
        (graphMulVecMap g (-ζ • Bc + C (Complex.exp (2*Real.pi*Complex.I*ζ)))).comp
          (ContinuousLinearMap.fst ℂ _ _) := by
      intro ζ
      refine ContinuousLinearMap.ext fun v => ?_
      rw [normalizedPeriodFrame, graphQuotient_apply]
      simp only [add_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
      rw [add_comm]
      rfl
    have hM : DifferentiableOn ℂ (fun ζ : ℂ => (-ζ • Bc + C (Complex.exp (2*Real.pi*Complex.I*ζ)) :
        Fin g → Fin g → ℂ)) {ζ : ℂ | ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ} := by
      refine differentiableOn_pi.mpr fun i => differentiableOn_pi.mpr fun j => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      refine ((differentiableOn_id.neg).mul (differentiableOn_const _)).add ?_
      intro ζ hζ
      have he : DifferentiableAt ℂ (fun ζ : ℂ => Complex.exp (2*Real.pi*Complex.I*ζ)) ζ :=
        (differentiableAt_const _ |>.mul differentiableAt_id).cexp
      exact ((((hC i j) _ (hsub (by simpa using hζ))).differentiableAt).comp ζ he).differentiableWithinAt
    have hd := ((graphMulVecMap g).differentiable.comp_differentiableOn hM).clm_comp
      (differentiableOn_const (c := ContinuousLinearMap.fst ℂ (Fin g → ℂ) (Fin g → ℂ)))
    exact ((differentiableOn_const _).add hd).congr fun ζ _ => hform ζ
  · intro ζ hζ Q
    set q := Complex.exp (2*Real.pi*Complex.I*ζ)
    have hY : Y < ζ.im := by
      have h1 : ‖q‖ = Real.exp (-2*Real.pi*ζ.im) := by
        rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
      have h2 : Real.exp (-2*Real.pi*ζ.im) < Real.exp (-2*Real.pi*Y) := by
        rw [← h1]; exact lt_trans hζ hρY
      have := Real.exp_lt_exp.mp h2
      have := Real.pi_pos
      nlinarith
    have hun := huntwist ζ hY
    rw [hΨ q (hsub (by simpa using hζ))] at hun
    have hinj : Function.Injective (NormedSpace.exp ((-ζ) • blockNilpotentOperator Bc)).toLinearMap := by
      intro v w hvw
      have h1 : blockExponential Bc (-ζ) v = blockExponential Bc (-ζ) w := by
        rw [blockExponential_eq_exp, blockExponential_eq_exp]; exact hvw
      have := congrArg (blockExponential Bc ζ) h1
      have hv := blockExponential_inverse Bc (-ζ) v
      have hw := blockExponential_inverse Bc (-ζ) w
      rw [neg_neg] at hv hw
      rw [hv, hw] at this
      exact this
    have hgraph : P ζ = originalGraphPlane Q := by
      apply Submodule.map_injective_of_injective hinj
      rw [hun]
      exact (blockPeriod_exp_kernel Bc (C q) ζ).symm
    refine ⟨hgraph, hgraph, hun, ?_, ?_, ?_⟩
    · intro v
      have hq1 : Complex.exp (2*Real.pi*Complex.I*(ζ+1)) = q := by
        rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have hZ : -(ζ+1) • Bc + C q = (-ζ • Bc + C q) - Bc := by
        rw [neg_add, add_smul, neg_one_smul]; abel
      rw [normalizedPeriodFrame, normalizedPeriodFrame, hq1, hZ, graphQuotient_apply, graphQuotient_apply,
        blockNilpotentOperator_apply]
      simp only [blockNilpotent, Prod.fst_add, Prod.snd_add, add_zero, Matrix.sub_mulVec]
      abel
    · rw [hgraph]; exact originalGraphPlane_transverse_iff Q
    · have he : (fun v : GraphReal g => normalizedPeriodFrame A C ζ ((normalizedRealForm g).embed v)) =
          realGraphPeriod Q := funext fun v => (graphQuotient_real Q v).1
      rw [he]
      exact realGraphPeriod_bijective_iff Q

end ComplexGeometry.CuspFilling
end
