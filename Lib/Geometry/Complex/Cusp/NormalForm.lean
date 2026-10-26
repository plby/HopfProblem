/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph
import Lib.Geometry.Complex.FlatSections
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry

def blockPeriod {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ)
    (v : (Fin r → ℂ) × (Fin r → ℂ)) : Fin r → ℂ := Z.mulVec v.1 + v.2
def blockNilpotent {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ)
    (v : (Fin r → ℂ) × (Fin r → ℂ)) : (Fin r → ℂ) × (Fin r → ℂ) :=
  (0, B.mulVec v.1)
def blockExponential {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
    (v : (Fin r → ℂ) × (Fin r → ℂ)) : (Fin r → ℂ) × (Fin r → ℂ) :=
  v + s • blockNilpotent B v

theorem blockPeriod_exponential {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ)
    (s : ℂ) (v : (Fin r → ℂ) × (Fin r → ℂ)) :
    blockPeriod (-s • B + C) (blockExponential B s v) = blockPeriod C v := by
  simp only [blockPeriod,blockExponential,blockNilpotent,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero,Matrix.add_mulVec,Matrix.smul_mulVec]
  module

/-- Opposite block translations are inverse. -/
theorem blockExponential_inverse {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ)
    (v : GraphComplex r) : blockExponential B (-s) (blockExponential B s v) = v := by
  ext i <;> simp [blockExponential,blockNilpotent]

theorem blockPeriod_kernel_untwisted {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ)
    (s : ℂ) :
    blockExponential B (-s) '' {v | blockPeriod (-s • B + C) v = 0} =
      {v | blockPeriod C v = 0} := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    have he := blockPeriod_exponential B C s (blockExponential B (-s) v)
    have hi := blockExponential_inverse B (-s) v
    rw [neg_neg] at hi
    rw [hi] at he
    exact he.symm.trans hv
  · intro hw
    refine ⟨blockExponential B s w,?_,blockExponential_inverse B s w⟩
    exact (blockPeriod_exponential B C s w).trans hw

/-- The divided difference of an analytic scalar function is analytic throughout the disc. -/
theorem analytic_disc_dslope (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) :
    AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 R) := by
  have hd := (Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0:ℂ) hR)).mpr hf.differentiableOn
  exact hd.analyticOnNhd Metric.isOpen_ball

theorem analytic_matrix_first_order {r : ℕ} (C : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (R : ℝ) (hR : 0 < R) (hC : ∀ i j, AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 R)) :
    ∃ C₁ : ℂ → Matrix (Fin r) (Fin r) ℂ,
      (∀ i j, AnalyticOnNhd ℂ (fun q => C₁ q i j) (Metric.ball 0 R)) ∧
      (∀ q ∈ Metric.ball 0 R, C q - C 0 = q • C₁ q) ∧
      ∃ ρ K : ℝ, 0 < ρ ∧ ρ < R ∧ 0 ≤ K ∧
        ∀ q ∈ Metric.ball 0 ρ, ∀ i j, ‖C q i j - C 0 i j‖ ≤ K * ‖q‖ := by
  let C₁ : ℂ → Matrix (Fin r) (Fin r) ℂ := fun q i j => dslope (fun w => C w i j) 0 q
  have h₁ (i j : Fin r) : AnalyticOnNhd ℂ (fun q => C₁ q i j) (Metric.ball 0 R) :=
    analytic_disc_dslope _ R hR (hC i j)
  have he (q : ℂ) : C q - C 0 = q • C₁ q := by
    ext i j
    change C q i j - C 0 i j = q * C₁ q i j
    simpa [C₁] using (sub_smul_dslope (fun w => C w i j) 0 q).symm
  have hc : ContinuousOn (fun q i j => C₁ q i j) (Metric.closedBall 0 (R/2)) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (h₁ i j).continuousOn.mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:ℂ) (R/2)).bddAbove_image hc.norm
  refine ⟨C₁,h₁,fun q _ => he q,R/2,max K 0,by positivity,by linarith,le_max_right _ _,?_⟩
  intro q hq i j
  have hb : ‖C₁ q i j‖ ≤ max K 0 := le_trans
    (le_trans (norm_le_pi_norm (C₁ q i) j) (norm_le_pi_norm (fun i j => C₁ q i j) i))
    (le_trans (hK ⟨q,Metric.ball_subset_closedBall hq,rfl⟩) (le_max_left _ _))
  have hij := congrFun (congrFun (he q) i) j
  change C q i j-C 0 i j=q*C₁ q i j at hij
  rw [hij,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg q)
end ComplexGeometry

namespace ComplexGeometry

def blockNilpotentOperator {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) : GraphComplex r →L[ℂ] GraphComplex r :=
  (ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin r → ℂ)).comp
    (B.mulVecLin.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin r → ℂ)))
theorem blockNilpotentOperator_apply {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (v : GraphComplex r) :
    blockNilpotentOperator B v = blockNilpotent B v := rfl
theorem blockNilpotentOperator_square {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    (blockNilpotentOperator B).comp (blockNilpotentOperator B)=0 := by
  ext v i <;> simp [ContinuousLinearMap.comp_apply,blockNilpotentOperator_apply,blockNilpotent]

/-- A square-zero continuous operator has an affine exponential. -/
theorem blockNilpotentOperator_exp {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) :
    NormedSpace.exp (s • blockNilpotentOperator B) = 1+s • blockNilpotentOperator B := by
  have hs : (s • blockNilpotentOperator B)^2=0 := by
    rw [sq]
    ext v i <;> simp [blockNilpotentOperator_apply,blockNilpotent]
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => ?_)]
  · simp [Finset.sum_range_succ]
  · have hn' : 2 ≤ n := by simp only [Finset.mem_range] at hn; omega
    rw [pow_eq_zero_of_le hn' hs,smul_zero]

theorem blockExponential_eq_exp {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) (v : GraphComplex r) :
    blockExponential B s v = NormedSpace.exp (s • blockNilpotentOperator B) v := by
  rw [blockNilpotentOperator_exp]
  rfl

theorem blockPeriod_kernel_graph {r : ℕ} (Z : Matrix (Fin r) (Fin r) ℂ) :
    {v : GraphComplex r | blockPeriod Z v=0} = (originalGraphPlane Z : Set (GraphComplex r)) ∧
    originalGraphPlane Z = (normalizedPlane r Z).comap (graphBlockExchange r).toLinearMap := by
  refine ⟨?_,originalGraphPlane_exchange Z⟩
  ext v
  change blockPeriod Z v=0 ↔ graphQuotient Z v=0
  rw [graphQuotient_apply]
  rfl

theorem blockPeriod_exp_kernel {r : ℕ} (B C : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) :
    (originalGraphPlane (-s • B+C)).map (NormedSpace.exp (-s • blockNilpotentOperator B)).toLinearMap =
      originalGraphPlane C := by
  apply SetLike.coe_injective
  rw [Submodule.map_coe,← (blockPeriod_kernel_graph _).1,← (blockPeriod_kernel_graph C).1]
  have he : ((NormedSpace.exp (-s • blockNilpotentOperator B)).toLinearMap : GraphComplex r → GraphComplex r) = blockExponential B (-s) :=
    funext fun v => (blockExponential_eq_exp B (-s) v).symm
  rw [he]
  exact blockPeriod_kernel_untwisted B C s

/-- The original graph is the range of its injective graph frame. -/
theorem originalGraphFrame_range {r : ℕ} (C : Matrix (Fin r) (Fin r) ℂ) :
    (originalGraphFrame C).toLinearMap.range=originalGraphPlane C := by
  ext v
  rw [originalGraphPlane_mem]
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro hv
    exact ⟨v.1,Prod.ext rfl hv.symm⟩

def graphPlaneRank {r : ℕ} (C : Matrix (Fin r) (Fin r) ℂ) : RankPlane r (GraphComplex r) :=
  ⟨originalGraphPlane C,by
    rw [← originalGraphFrame_range]
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (originalGraphFrame C).toLinearMap from
      fun x y he => congrArg Prod.fst he)]
    exact Module.finrank_fin_fun ℂ⟩

theorem untwisted_graph_holomorphic {r : ℕ} (C : ℂ → Matrix (Fin r) (Fin r) ℂ)
    (R : ℝ) (hR : 0 < R) (hC : ∀ i j, AnalyticOnNhd ℂ (fun q => C q i j) (Metric.ball 0 R)) :
    ∀ q ∈ Metric.ball 0 R, ∃ U : Set ℂ, IsOpen U ∧ q ∈ U ∧ U ⊆ Metric.ball 0 R ∧
      HolOn complexCharts (inferInstance : ChartedSpace ((Fin r → ℂ) →L[ℂ] GraphComplex r)
        ((Fin r → ℂ) →L[ℂ] GraphComplex r)) (fun z => originalGraphFrame (C z)) U ∧
      ∀ z ∈ U, (originalGraphFrame (C z)).toLinearMap.range = (graphPlaneRank (C z)).val := by
  intro q hq
  refine ⟨Metric.ball 0 R,Metric.isOpen_ball,hq,Subset.rfl,?_,fun z _ => originalGraphFrame_range (C z)⟩
  have hm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,Fin r → Fin r → ℂ) 1 (fun z i j => C z i j) (Metric.ball 0 R) :=
    contMDiffOn_pi_space.mpr fun i => contMDiffOn_pi_space.mpr fun j =>
      ((hC i j).contDiffOn Metric.isOpen_ball.uniqueDiffOn).contMDiffOn
  have hv := (graphMulVecMap r).contDiff.contMDiff.comp_contMDiffOn hm
  have hh := (contMDiffOn_const (c := ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin r → ℂ))).add
    ((contMDiffOn_const (c := ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin r → ℂ))).clm_comp hv.neg)
  change ContMDiffOn 𝓘(ℂ) 𝓘(ℂ,(Fin r → ℂ) →L[ℂ] GraphComplex r) 1 _ _
  convert hh using 1
  funext z
  ext v i <;> simp [originalGraphFrame_apply]
  rfl
end ComplexGeometry
end
