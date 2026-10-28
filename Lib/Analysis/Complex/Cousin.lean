/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/



import Lib.Analysis.Calculus.MorseLemma.PartitionOfUnity
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Lib.Analysis.Complex.RiemannMapping.TriangleQuotient
import Mathlib

/-!
# The additive Cousin problem on an open cover of ℂ

Given a Cousin distribution on an open cover of `ℂ` (local holomorphic functions whose
differences are consistent), there is a global holomorphic solution — via the Cauchy–Green
transform and smooth partitions of unity (Forster §13–14; Hörmander Ch. I §1.2–1.4):

* `HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution` — the normalized global
  solution of the additive Cousin problem.

## Outline of the proof

1. *Smooth first step.*  A smooth partition of unity subordinate to the cover
   (`exists_smoothPartitionOfUnity_eq_one_near_closed`, `.normalized_near_closed`) gives a
   global smooth function with the prescribed local differences.
2. *Correcting to holomorphic.*  The ∂̄ of the smooth step is a globally defined (0,1)-form;
   the Cauchy–Green integral solves ∂̄u = that form, and holomorphicity of the correction
   follows from the ∂̄-equation.

## Main definitions and results

* `HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution` : the solution theorem.

## References

* [Otto Forster, *Lectures on Riemann Surfaces*][forster81], §13–14
* [Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*][hormander66],
  Ch. I §1.2–1.4

## Tags

Cousin problem, Cauchy–Green, dolbeault, partition of unity
-/


set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped ContDiff Convolution

noncomputable section

/-! ### The partition cochain -/

/-- The divided difference of an analytic function is analytic. -/
theorem HolomorphicCousin.analyticOnNhd_dslope_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R)) : AnalyticOnNhd ℂ (dslope f 0) (Metric.ball 0 R) :=
  (Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).mpr
    ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds (0 : ℂ) hR)).mpr hf.differentiableOn)

/-- When `f 0 = 0`, multiplying the divided difference `dslope f 0 z` by `z` recovers `f z`. -/
theorem HolomorphicCousin.zero_mul_dslope {f : ℂ → ℂ} (hf : f 0 = 0) (z : ℂ) :
    z * dslope f 0 z = f z := by
  simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf z

/-- The cochain built from a partition of unity weighted cocycle. -/
def HolomorphicCousin.partitionCochain {ι E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : SmoothPartitionOfUnity ι I M Set.univ) (h : ι → ι → M → F) (i : ι) (x : M) : F :=
  ∑ᶠ k, ρ k x • h i k x

/-- A point in the finsupport lies in the cover element. -/
theorem HolomorphicCousin.mem_cover_of_mem_finsupport {ι E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {U : ι → Set M} {ρ : SmoothPartitionOfUnity ι I M Set.univ}
    (hρ : ρ.IsSubordinate U) {x : M} {k : ι} (hk : k ∈ ρ.finsupport x) : x ∈ U k := by
  apply hρ k
  apply subset_tsupport
  simpa only [ρ.mem_finsupport, Function.mem_support] using hk

/-- The partition cochain is smooth on each chart. -/
theorem HolomorphicCousin.partitionCochain_contMDiffOn {ι E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) {ρ : SmoothPartitionOfUnity ι I M Set.univ} (hρ : ρ.IsSubordinate U)
    {h : ι → ι → M → F} (hh : ∀ i j, ContMDiffOn I 𝓘(ℝ, F) ∞ (h i j) (U i ∩ U j)) (i : ι) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (partitionCochain ρ h i) (U i) := by
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply ρ.contMDiffAt_finsum
  intro k hk
  exact (hh i k).contMDiffAt ((hU i).inter (hU k) |>.mem_nhds ⟨hx, hρ k hk⟩)

/-- The cochain difference recovers the cocycle on the overlap. -/
theorem HolomorphicCousin.partitionCochain_sub_eq {ι E H M F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : ι → Set M}
    {ρ : SmoothPartitionOfUnity ι I M Set.univ} (hρ : ρ.IsSubordinate U) {h : ι → ι → M → F}
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x + h j k x = h i k x) (i j : ι) {x : M}
    (hi : x ∈ U i) (hj : x ∈ U j) :
    partitionCochain ρ h i x - partitionCochain ρ h j x = h i j x := by
  classical
  unfold partitionCochain
  rw [← ρ.sum_finsupport_smul_eq_finsum x (h i), ← ρ.sum_finsupport_smul_eq_finsum x (h j), ←
    Finset.sum_sub_distrib]
  calc
    (∑ k ∈ ρ.finsupport x, (ρ k x • h i k x - ρ k x • h j k x)) =
        ∑ k ∈ ρ.finsupport x, ρ k x • h i j x := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← smul_sub,
        sub_eq_iff_eq_add.mpr (hc i j k x hi hj (mem_cover_of_mem_finsupport hρ hk)).symm]
    _ = (∑ k ∈ ρ.finsupport x, ρ k x) • h i j x := (Finset.sum_smul ..).symm
    _ = h i j x := by rw [ρ.sum_finsupport x (Set.mem_univ x), one_smul]

/-- With a single weight the cochain is zero off the support. -/
theorem HolomorphicCousin.partitionCochain_eq_zero_of_weights_single {ι E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ι → Set M} {ρ : SmoothPartitionOfUnity ι I M Set.univ} {h : ι → ι → M → F}
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x + h j k x = h i k x) (j : ι) {x : M}
    (hj : x ∈ U j) (hρ0 : ∀ k, k ≠ j → ρ k x = 0) : partitionCochain ρ h j x = 0 := by
  have hdiag : h j j x = 0 := add_eq_left.mp (hc j j j x hj hj hj)
  have hz : ∀ k, ρ k x • h j k x = 0 := by
    intro k
    by_cases hkj : k = j
    · subst k
      rw [hdiag, smul_zero]
    · rw [hρ0 k hkj, zero_smul]
  simp only [partitionCochain, hz, finsum_zero]

/-- With a single weight the cochain equals the cocycle on the overlap. -/
theorem HolomorphicCousin.partitionCochain_eq_overlap_of_weights_single {ι E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ι → Set M} {ρ : SmoothPartitionOfUnity ι I M Set.univ} (hρ : ρ.IsSubordinate U)
    {h : ι → ι → M → F}
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x + h j k x = h i k x) (i j : ι) {x : M}
    (hi : x ∈ U i) (hj : x ∈ U j) (hρ0 : ∀ k, k ≠ j → ρ k x = 0) :
    partitionCochain ρ h i x = h i j x := by
  have he := partitionCochain_sub_eq hρ hc i j hi hj
  rwa [partitionCochain_eq_zero_of_weights_single hc j hj hρ0, sub_zero] at he

/-- A normalized smooth cochain bounding the cocycle exists. -/
theorem HolomorphicCousin.exists_normalized_smooth_cocycle_cochain {ι E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) {h : ι → ι → M → F}
    (hh : ∀ i j, ContMDiffOn I 𝓘(ℝ, F) ∞ (h i j) (U i ∩ U j))
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → h i j x + h j k x = h i k x) (i₀ : ι)
    {K : Set M} (hK : IsClosed K) (hKU : K ⊆ U i₀) :
    ∃ (V : Set M) (s : ι → M → F),
      IsOpen V ∧
        K ⊆ V ∧
          V ⊆ U i₀ ∧
            (∀ i, ContMDiffOn I 𝓘(ℝ, F) ∞ (s i) (U i)) ∧
              (∀ i j x, x ∈ U i → x ∈ U j → s i x - s j x = h i j x) ∧
                Set.EqOn (s i₀) (fun _ => 0) V ∧ ∀ i, Set.EqOn (s i) (h i i₀) (U i ∩ V) := by
  obtain ⟨V, hVo, hKV, hVU, ρ, hρ, _, hρ0, _⟩ :=
    exists_smoothPartitionOfUnity_eq_one_near_closed I U hU
      (fun x _ => Set.mem_iUnion.mpr (hcover x)) i₀ hK hKU
  refine
    ⟨V, partitionCochain ρ h, hVo, hKV, hVU, partitionCochain_contMDiffOn hU hρ hh,
      fun i j _ hi hj => partitionCochain_sub_eq hρ hc i j hi hj, ?_, ?_⟩
  · intro x hx
    exact partitionCochain_eq_zero_of_weights_single hc i₀ (hVU hx) (fun k hk => hρ0 k hk x hx)
  · intro i x hx
    exact
      partitionCochain_eq_overlap_of_weights_single hρ hc i i₀ hx.1 (hVU hx.2)
        (fun k hk => hρ0 k hk x hx.2)

/-! ### The ∂̄ operator -/

/-- The ∂̄ operator as a real-linear map. -/
def HolomorphicCousin.dbarLinear : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1 / (2 : ℂ)) •
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ) + Complex.I • ContinuousLinearMap.apply ℝ ℂ Complex.I)

/-- ∂̄ computes the Wirtinger derivative. -/
@[simp]
theorem HolomorphicCousin.dbarLinear_apply (L : ℂ →L[ℝ] ℂ) :
    dbarLinear L = (L 1 + Complex.I * L Complex.I) / 2 := by
  simp only [dbarLinear, smul_apply, add_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

/-- The ∂̄ derivative of a function. -/
def HolomorphicCousin.dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- ∂̄ agrees with the real-linear ∂̄ operator. -/
theorem HolomorphicCousin.dbar_eq_dbarLinear (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = dbarLinear (fderiv ℝ f z) :=
  (dbarLinear_apply _).symm

/-- The Wirtinger operator commutes with complex scalar multiplication: `dbarLinear (c • L) = c * dbarLinear L`. -/
theorem HolomorphicCousin.dbarLinear_complex_smul (c : ℂ) (L : ℂ →L[ℝ] ℂ) :
    dbarLinear (c • L) = c * dbarLinear L := by
  simp only [dbarLinear_apply, smul_apply, smul_eq_mul]
  ring

/-- Vanishing of `dbar f z` is equivalent to the Cauchy–Riemann identity for the chosen real Fréchet derivative. -/
theorem HolomorphicCousin.dbar_eq_zero_iff (f : ℂ → ℂ) (z : ℂ) :
    dbar f z = 0 ↔ fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
  constructor
  · intro h
    have hs : fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I = 0 := by
      simpa only [dbar, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] using h
    have hm := congrArg (fun w : ℂ => -Complex.I * w) hs
    simp only [mul_add, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg,
      MulZeroClass.mul_zero] at hm
    linear_combination hm
  · intro h
    rw [dbar, h, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, zero_div]

/-- Complex differentiability is equivalent to real differentiability together with vanishing of the Wirtinger derivative. -/
theorem HolomorphicCousin.differentiableAt_complex_iff_dbar {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbar f z = 0 := by
  rw [differentiableAt_complex_iff_differentiableAt_real, dbar_eq_zero_iff]
  rfl

/-- A complex-differentiable function has `∂̄f = 0`. -/
theorem HolomorphicCousin.dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : dbar f z = 0 :=
  (differentiableAt_complex_iff_dbar.mp hf).2

/-- A real-differentiable function on an open subset of the complex plane is analytic there if its Wirtinger derivative vanishes. -/
theorem HolomorphicCousin.analyticOnNhd_of_dbar_eq_zero {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℝ f U) (hd : ∀ z ∈ U, dbar f z = 0) : AnalyticOnNhd ℂ f U := by
  apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
  intro z hz
  exact
    ((differentiableAt_complex_iff_dbar).mpr
        ⟨(hf z hz).differentiableAt (hU.mem_nhds hz), hd z hz⟩).differentiableWithinAt

/-- ∂̄ of a difference is the difference of ∂̄. -/
theorem HolomorphicCousin.dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar_eq_dbarLinear, fderiv_fun_sub hf hg, map_sub]

/-- ∂̄ of `f ∘ (· − c)` is the shifted ∂̄. -/
theorem HolomorphicCousin.dbar_comp_const_sub {f : ℂ → ℂ} (a z : ℂ)
    (hf : DifferentiableAt ℝ f (a - z)) : dbar (fun w => f (a - w)) z = -dbar f (a - z) := by
  have hi : HasFDerivAt (fun w : ℂ => a - w) (-ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_sub a
  have he := (hf.hasFDerivAt.comp z hi).fderiv
  change fderiv ℝ (fun w => f (a - w)) z = _ at he
  simp only [dbar, he, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg]
  ring

/-- ∂̄ of a smooth function is smooth. -/
theorem HolomorphicCousin.contDiffAt_dbar {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dbar f) z := by
  have he : dbar f = dbarLinear ∘ fderiv ℝ f := funext (dbar_eq_dbarLinear f)
  rw [he]
  exact dbarLinear.contDiff.contDiffAt.comp z (hf.fderiv_right (by simp))

/-- ∂̄ of a sum with a holomorphic term is the ∂̄ of the remainder. -/
theorem HolomorphicCousin.dbar_eq_of_sub_differentiableAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfg : DifferentiableAt ℂ (fun w => f w - g w) z) : dbar f z = dbar g z := by
  have he := dbar_eq_zero_of_differentiableAt hfg
  rw [dbar_sub hf hg] at he
  exact sub_eq_zero.mp he

/-! ### Local potentials for a cocycle -/

/-- A local smooth potential for the Cousin cocycle near a point. -/
structure HolomorphicCousin.LocalPotential (ι : Type*) where
  domain : ι → Set ℂ
  isOpen_domain : ∀ i, IsOpen (domain i)
  cover : ∀ z : ℂ, ∃ i, z ∈ domain i
  potential : ι → ℂ → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (potential i) (domain i)
  analytic_difference :
    ∀ i j, AnalyticOnNhd ℂ (fun z => potential i z - potential j z) (domain i ∩ domain j)

/-- A chosen cover index at a point. -/
def HolomorphicCousin.LocalPotential.indexAt {ι : Type*} (P : HolomorphicCousin.LocalPotential ι)
    (z : ℂ) : ι :=
  (P.cover z).choose

/-- The point lies in the chosen cover element. -/
theorem HolomorphicCousin.LocalPotential.mem_domain_indexAt {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (z : ℂ) : z ∈ P.domain (P.indexAt z) :=
  (P.cover z).choose_spec

/-- The local potential is smooth at the point. -/
theorem HolomorphicCousin.LocalPotential.smoothAt {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {z : ℂ} (hz : z ∈ P.domain i) :
    ContDiffAt ℝ ∞ (P.potential i) z :=
  (P.smooth i z hz).contDiffAt ((P.isOpen_domain i).mem_nhds hz)

/-- The forcing ∂̄-data of the local potential. -/
def HolomorphicCousin.LocalPotential.forcing {ι : Type*} (P : HolomorphicCousin.LocalPotential ι)
    (z : ℂ) : ℂ :=
  HolomorphicCousin.dbar (P.potential (P.indexAt z)) z

/-- The forcing computes the ∂̄ of the cochain correction. -/
theorem HolomorphicCousin.LocalPotential.forcing_eq {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {z : ℂ} (hz : z ∈ P.domain i) :
    P.forcing z = HolomorphicCousin.dbar (P.potential i) z := by
  exact
    HolomorphicCousin.dbar_eq_of_sub_differentiableAt
      ((P.smoothAt (P.mem_domain_indexAt z)).differentiableAt (by simp))
      ((P.smoothAt hz).differentiableAt (by simp))
      (P.analytic_difference (P.indexAt z) i z ⟨P.mem_domain_indexAt z, hz⟩).differentiableAt

/-- The forcing eventually equals the ∂̄ cochain term. -/
theorem HolomorphicCousin.LocalPotential.forcing_eventuallyEq {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {z : ℂ} (hz : z ∈ P.domain i) :
    P.forcing =ᶠ[𝓝 z] HolomorphicCousin.dbar (P.potential i) := by
  filter_upwards [(P.isOpen_domain i).mem_nhds hz] with w hw
  exact P.forcing_eq hw

/-- The forcing is smooth. -/
theorem HolomorphicCousin.LocalPotential.forcing_contDiff {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) : ContDiff ℝ ∞ P.forcing := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact
    (HolomorphicCousin.contDiffAt_dbar
          (P.smoothAt (P.mem_domain_indexAt z))).congr_of_eventuallyEq
      (P.forcing_eventuallyEq (P.mem_domain_indexAt z))

/-- The forcing vanishes on the normalization set. -/
theorem HolomorphicCousin.LocalPotential.forcing_eq_zero {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {z : ℂ} (hz : z ∈ P.domain i)
    (hs : DifferentiableAt ℂ (P.potential i) z) : P.forcing z = 0 := by
  rw [P.forcing_eq hz]
  exact HolomorphicCousin.dbar_eq_zero_of_differentiableAt hs

/-- The corrected difference of two local potentials is analytic. -/
theorem HolomorphicCousin.LocalPotential.corrected_difference {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (u : ℂ → ℂ) (i j : ι) (z : ℂ) :
    (P.potential i z - u z) - (P.potential j z - u z) = P.potential i z - P.potential j z := by
  ring

/-- The corrected local potential is analytic on the normalization. -/
theorem HolomorphicCousin.LocalPotential.corrected_analytic {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {u : ℂ → ℂ} (hu : Differentiable ℝ u)
    (hsolve : ∀ z, HolomorphicCousin.dbar u z = P.forcing z) (i : ι) :
    AnalyticOnNhd ℂ (fun z => P.potential i z - u z) (P.domain i) := by
  apply HolomorphicCousin.analyticOnNhd_of_dbar_eq_zero (P.isOpen_domain i)
  · exact ((P.smooth i).differentiableOn (by simp)).sub hu.differentiableOn
  · intro z hz
    rw [HolomorphicCousin.dbar_sub ((P.smoothAt hz).differentiableAt (by simp)) (hu z), hsolve,
      P.forcing_eq hz, sub_self]

/-- The forcing vanishes on the normalization set. -/
theorem HolomorphicCousin.LocalPotential.forcing_eq_zero_on_normalization {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {V : Set ℂ} (hV : IsOpen V)
    (hVi : V ⊆ P.domain i) (hzero : Set.EqOn (P.potential i) (fun _ => 0) V) :
    Set.EqOn P.forcing (fun _ => 0) V := by
  intro z hz
  apply P.forcing_eq_zero (hVi hz)
  apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hz] with w hw
  exact hzero hw

/-- The forcing's support is contained off the normalization. -/
theorem HolomorphicCousin.LocalPotential.forcing_tsupport_subset_of_normalization {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {V : Set ℂ} (hV : IsOpen V)
    (hVi : V ⊆ P.domain i) (hzero : Set.EqOn (P.potential i) (fun _ => 0) V) :
    tsupport P.forcing ⊆ Vᶜ := by
  apply closure_minimal ?_ hV.isClosed_compl
  intro z hz hzV
  exact hz (P.forcing_eq_zero_on_normalization hV hVi hzero hzV)

/-- A normalized local potential exists at every point. -/
theorem HolomorphicCousin.exists_normalized_cocycle_localPotential {ι : Type*} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i) {h : ι → ι → ℂ → ℂ}
    (hh : ∀ i j, AnalyticOnNhd ℂ (h i j) (U i ∩ U j))
    (hc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → h i j z + h j k z = h i k z) (i₀ : ι) (R : ℝ)
    (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀) :
    ∃ P : LocalPotential ι,
      P.domain = U ∧
        (∀ i j z, z ∈ U i → z ∈ U j → P.potential i z - P.potential j z = h i j z) ∧
          (∃ V : Set ℂ,
              IsOpen V ∧
                (Metric.ball (0 : ℂ) R)ᶜ ⊆ V ∧
                  V ⊆ U i₀ ∧
                    Set.EqOn (P.potential i₀) (fun _ => 0) V ∧
                      ∀ i, Set.EqOn (P.potential i) (h i i₀) (U i ∩ V)) ∧
            tsupport P.forcing ⊆ Metric.ball (0 : ℂ) R ∧ HasCompactSupport P.forcing := by
  have hsmooth i j : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h i j) (U i ∩ U j) :=
    ((hh i j).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ |>.contMDiffOn
  obtain ⟨V, s, hVo, hRV, hVU, hs, htrans, hs0, hsOverlap⟩ :=
    exists_normalized_smooth_cocycle_cochain hU hcover hsmooth hc i₀
      Metric.isOpen_ball.isClosed_compl hRU
  let P : LocalPotential ι :=
    { domain := U
      isOpen_domain := hU
      cover := hcover
      potential := s
      smooth := fun i => (hs i).contDiffOn
      analytic_difference := fun i j =>
        (hh i j).congr ((hU i).inter (hU j)) (fun z hz => (htrans i j z hz.1 hz.2).symm) }
  have hsupport : tsupport P.forcing ⊆ Metric.ball (0 : ℂ) R := by
    have hsub := P.forcing_tsupport_subset_of_normalization hVo hVU hs0
    intro z hz
    by_contra hzR
    exact hsub hz (hRV hzR)
  have hcompact : HasCompactSupport P.forcing := by
    apply
      HasCompactSupport.of_support_subset_isCompact (ProperSpace.isCompact_closedBall (0 : ℂ) R)
    exact (subset_tsupport P.forcing).trans (hsupport.trans Metric.ball_subset_closedBall)
  exact ⟨P, rfl, htrans, ⟨V, hVo, hRV, hVU, hs0, hsOverlap⟩, hsupport, hcompact⟩

/-! ### The Cauchy–Green integral -/

/-- The kernel `1/z` is locally integrable. -/
theorem HolomorphicCousin.locallyIntegrable_complex_inv :
    MeasureTheory.LocallyIntegrable (fun z : ℂ => z⁻¹) := by
  refine
    MeasureTheory.locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by simp [Complex.finrank_real_complex]) (by norm_num [Complex.finrank_real_complex]) ?_ ?_
  · filter_upwards with z
    simp only [norm_inv, Real.rpow_neg_one, one_mul, le_refl]
  · exact Measurable.aestronglyMeasurable (by fun_prop)

/-- The Cauchy–Green integral of a compactly supported function. -/
def HolomorphicCousin.cauchyGreen (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ∫ w : ℂ, w⁻¹ * f (z - w)

/-- The Cauchy–Green integral of a `C^n` kernel is `C^n`. -/
theorem HolomorphicCousin.contDiff_cauchyGreen {n : ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ n f)
    (hcf : HasCompactSupport f) : ContDiff ℝ n (cauchyGreen f) := by
  change
    ContDiff ℝ n
      (fun z => (1 / (Real.pi : ℂ)) * ((fun w : ℂ => w⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ] f) z)
  exact
    contDiff_const.mul
      (hcf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_complex_inv
        hf)

/-- The Cauchy–Green integral is differentiable. -/
theorem HolomorphicCousin.hasFDerivAt_cauchyGreen {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (z : ℂ) :
    HasFDerivAt (cauchyGreen f)
      ((1 / (Real.pi : ℂ)) •
        ((fun w : ℂ => w⁻¹) ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ] fderiv ℝ f) z)
      z := by
  convert!
    (hcf.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) locallyIntegrable_complex_inv
          hf z).const_mul
      (1 / (Real.pi : ℂ)) using
    1

/-- ∂̄ of a right-composed product. -/
theorem HolomorphicCousin.dbarLinear_precompR_mul (a : ℂ) (L : ℂ →L[ℝ] ℂ) :
    dbarLinear ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ a L) = a * dbarLinear L := by
  change dbarLinear (a • L) = a * dbarLinear L
  exact dbarLinear_complex_smul a L

/-- ∂̄ commutes with the Cauchy–Green integral. -/
theorem HolomorphicCousin.dbar_cauchyGreen_eq_cauchyGreen_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (z : ℂ) : dbar (cauchyGreen f) z = cauchyGreen (dbar f) z := by
  have hi :
    MeasureTheory.Integrable
      (fun w : ℂ => (ContinuousLinearMap.mul ℝ ℂ).precompR ℂ w⁻¹ (fderiv ℝ f (z - w))) :=
    (hcf.fderiv ℝ).convolutionExists_right ((ContinuousLinearMap.mul ℝ ℂ).precompR ℂ)
      locallyIntegrable_complex_inv (hf.continuous_fderiv one_ne_zero) z
  rw [dbar_eq_dbarLinear, (hasFDerivAt_cauchyGreen hf hcf z).fderiv, dbarLinear_complex_smul,
    MeasureTheory.convolution_def, ← dbarLinear.integral_comp_comm hi]
  simp only [dbarLinear_precompR_mul, ← dbar_eq_dbarLinear, cauchyGreen]

/-! ### Polar decomposition of the Green kernel -/

/-- The unit-circle point at angle `θ`, used as the angular factor in polar coordinates. -/
def HolomorphicCousin.greenUnit (θ : ℝ) : ℂ :=
  circleMap 0 1 θ

/-- The angular unit vector is `cos θ + sin θ * I`. -/
theorem HolomorphicCousin.greenUnit_eq (θ : ℝ) :
    greenUnit θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  simp [greenUnit, circleMap, Complex.exp_mul_I]

/-- The green unit has norm one. -/
@[simp]
theorem HolomorphicCousin.norm_greenUnit (θ : ℝ) : ‖greenUnit θ‖ = 1 := by simp [greenUnit]

/-- The angular unit vector depends continuously on its real angle. -/
theorem HolomorphicCousin.continuous_greenUnit : Continuous greenUnit := by
  exact continuous_circleMap 0 1

/-- The polar coordinate inverse is the green unit scaled by the radius. -/
theorem HolomorphicCousin.polarCoord_symm_eq_greenUnit (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * greenUnit p.2 := by
  simp [Complex.polarCoord_symm_apply, greenUnit_eq]

/-- A real-linear map applied to a complex number in polar form. -/
theorem HolomorphicCousin.realLinear_apply_complex (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z = (z.re : ℂ) * D 1 + (z.im : ℂ) * D Complex.I := by
  calc
    D z = D (z.re • (1 : ℂ) + z.im • Complex.I) := by
      congr 1
      simp [Complex.real_smul]
    _ = (z.re : ℂ) * D 1 + (z.im : ℂ) * D Complex.I := by
      rw [map_add, map_smul, map_smul]
      simp [Complex.real_smul]

/-- A real-linear map splits into radial and angular parts. -/
theorem HolomorphicCousin.polar_realLinear_identity (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z + Complex.I * D (Complex.I * z) = Star.star z * (D 1 + Complex.I * D Complex.I) := by
  have hc : Star.star z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [realLinear_apply_complex D z, realLinear_apply_complex D (Complex.I * z), hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, MulZeroClass.zero_mul,
    one_mul, zero_sub, zero_add, Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]

/-- The radial component of the Green kernel. -/
def HolomorphicCousin.greenRadial (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ φ ((p.1 : ℂ) * greenUnit p.2) (greenUnit p.2)

/-- The angular component of the Green kernel. -/
def HolomorphicCousin.greenAngular (φ : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ φ ((p.1 : ℂ) * greenUnit p.2) (Complex.I * greenUnit p.2)

/-- The radial component is continuous. -/
theorem HolomorphicCousin.continuous_greenRadial {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (greenRadial φ) := by
  exact
    (hφ.continuous_fderiv_apply one_ne_zero).comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul
            (continuous_greenUnit.comp continuous_snd)).prodMk
        (continuous_greenUnit.comp continuous_snd))

/-- The angular component is continuous. -/
theorem HolomorphicCousin.continuous_greenAngular {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (greenAngular φ) := by
  exact
    (hφ.continuous_fderiv_apply one_ne_zero).comp
      (((Complex.continuous_ofReal.comp continuous_fst).mul
            (continuous_greenUnit.comp continuous_snd)).prodMk
        (continuous_const.mul (continuous_greenUnit.comp continuous_snd)))

/-- The radial component is differentiable. -/
theorem HolomorphicCousin.hasDerivAt_green_radial {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ)
    (r θ : ℝ) : HasDerivAt (fun t : ℝ => φ ((t : ℂ) * greenUnit θ)) (greenRadial φ (r, θ)) r := by
  apply (hφ _).hasFDerivAt.comp_hasDerivAt
  simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (greenUnit θ)

/-- The angular component is differentiable. -/
theorem HolomorphicCousin.hasDerivAt_green_angular {φ : ℂ → ℂ} (hφ : Differentiable ℝ φ)
    (r θ : ℝ) :
    HasDerivAt (fun t : ℝ => φ ((r : ℂ) * greenUnit t)) ((r : ℂ) * greenAngular φ (r, θ)) θ := by
  have hu : HasDerivAt greenUnit (Complex.I * greenUnit θ) θ := by
    change HasDerivAt (circleMap 0 1) (Complex.I * circleMap 0 1 θ) θ
    simpa [mul_comm] using hasDerivAt_circleMap 0 1 θ
  have hd := (hφ _).hasFDerivAt.comp_hasDerivAt θ (hu.const_mul (r : ℂ))
  simpa only [Function.comp_def, ← Complex.real_smul, map_smul, greenAngular] using hd

/-- The radial integral of the Green kernel. -/
theorem HolomorphicCousin.integral_greenRadial {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) (R θ : ℝ) :
    (∫ r in 0..R, greenRadial φ (r, θ)) = φ ((R : ℂ) * greenUnit θ) - φ 0 := by
  have hint :
    IntervalIntegrable (fun r => greenRadial φ (r, θ)) MeasureTheory.MeasureSpace.volume 0 R :=
    ((continuous_greenRadial hφ).comp (continuous_id.prodMk continuous_const)).intervalIntegrable
      _ _
  simpa using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_green_radial (hφ.differentiable one_ne_zero) r θ) hint

/-- The angular integral of the Green kernel. -/
theorem HolomorphicCousin.integral_greenAngular {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ) {r : ℝ}
    (hr : r ≠ 0) : (∫ θ in (-Real.pi)..Real.pi, greenAngular φ (r, θ)) = 0 := by
  have hint :
    IntervalIntegrable (fun θ => (r : ℂ) * greenAngular φ (r, θ))
      MeasureTheory.MeasureSpace.volume (-Real.pi) Real.pi :=
    (continuous_const.mul
          ((continuous_greenAngular hφ).comp
            (continuous_const.prodMk continuous_id))).intervalIntegrable
      _ _
  have heq :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_green_angular (hφ.differentiable one_ne_zero) r θ) hint
  have hend : greenUnit Real.pi = greenUnit (-Real.pi) := by simp [greenUnit_eq]
  have hz : (r : ℂ) * (∫ θ in (-Real.pi)..Real.pi, greenAngular φ (r, θ)) = 0 := by
    simpa only [intervalIntegral.integral_const_mul, hend, sub_self] using heq
  exact (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hr)

/-- A radius bounding the Green support exists. -/
theorem HolomorphicCousin.exists_green_support_radius {φ : ℂ → ℂ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → φ z = 0 ∧ fderiv ℝ φ z = 0 := by
  obtain ⟨R, hR, hs⟩ := hφ.isBounded.subset_ball_lt 0 (0 : ℂ)
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hn : z ∉ tsupport φ := by
    intro hmem
    have hlt : ‖z‖ < R := by simpa using hs hmem
    exact not_lt_of_ge hz hlt
  exact ⟨image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn⟩

/-- The kernel is integrable on a polar rectangle. -/
theorem HolomorphicCousin.integrableOn_polarRectangle {G : ℝ × ℝ → ℂ} {R : ℝ}
    (hG : ContinuousOn G (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi)) :
    MeasureTheory.IntegrableOn G (Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
  apply
    (hG.integrableOn_compact
        (CompactIccSpace.isCompact_Icc.prod CompactIccSpace.isCompact_Icc)).mono_set
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  exact ⟨⟨hr.1.le, hr.2⟩, ⟨hθ.1.le, hθ.2.le⟩⟩

/-- The kernel is integrable on the polar target given radial support. -/
theorem HolomorphicCousin.integrableOn_polarTarget_of_radial_support {G : ℝ × ℝ → ℂ} {R : ℝ}
    (hG : ContinuousOn G (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hzero : ∀ p, R < p.1 → G p = 0) : MeasureTheory.IntegrableOn G polarCoord.target := by
  apply
    (integrableOn_polarRectangle hG).of_forall_sdiff_eq_zero
      polarCoord.open_target.measurableSet
  rintro ⟨r, θ⟩ ⟨hp, hnot⟩
  apply hzero
  by_contra hr
  exact hnot ⟨⟨hp.1, le_of_not_gt hr⟩, hp.2⟩

/-- The polar target integral equals the rectangle integral. -/
theorem HolomorphicCousin.integral_polarTarget_eq_rectangle {G : ℝ × ℝ → ℂ} {R : ℝ}
    (hzero : ∀ p, R < p.1 → G p = 0) :
    (∫ p in polarCoord.target, G p) = ∫ p in Set.Ioc 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
  apply
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      polarCoord.open_target.measurableSet
  · rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ⟩
  · rintro ⟨r, θ⟩ ⟨hp, hnot⟩
    apply hzero
    by_contra hr
    exact hnot ⟨⟨hp.1, le_of_not_gt hr⟩, hp.2⟩

/-- The polar integral iterates radius then angle. -/
theorem HolomorphicCousin.integral_polarTarget_eq_radius_angle {G : ℝ × ℝ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hG : ContinuousOn G (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hzero : ∀ p, R < p.1 → G p = 0) :
    (∫ p in polarCoord.target, G p) = ∫ r in 0..R, ∫ θ in (-Real.pi)..Real.pi, G (r, θ) := by
  rw [integral_polarTarget_eq_rectangle hzero]
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod G
      (by
        simpa only [MeasureTheory.Measure.volume_eq_prod] using
          integrableOn_polarRectangle hG)]
  simp_rw [intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- The polar integral iterates angle then radius. -/
theorem HolomorphicCousin.integral_polarTarget_eq_angle_radius {G : ℝ × ℝ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hG : ContinuousOn G (Set.Icc 0 R ×ˢ Set.Icc (-Real.pi) Real.pi))
    (hzero : ∀ p, R < p.1 → G p = 0) :
    (∫ p in polarCoord.target, G p) = ∫ θ in (-Real.pi)..Real.pi, ∫ r in 0..R, G (r, θ) := by
  rw [integral_polarTarget_eq_rectangle hzero, MeasureTheory.Measure.volume_eq_prod, ←
    MeasureTheory.Measure.prod_restrict]
  rw [MeasureTheory.integral_prod_symm G
      (by
        simpa only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.prod_restrict,
          ← MeasureTheory.Measure.volume_eq_prod] using
          integrableOn_polarRectangle hG)]
  simp_rw [intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- The polar integrand of the Green kernel. -/
theorem HolomorphicCousin.green_polar_integrand (φ : ℂ → ℂ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    p.1 • ((Complex.polarCoord.symm p)⁻¹ * dbar φ (Complex.polarCoord.symm p)) =
      (greenRadial φ p + Complex.I * greenAngular φ p) / 2 := by
  have hr : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [polarCoord_symm_eq_greenUnit, Complex.real_smul, dbar]
  unfold greenRadial greenAngular
  rw [polar_realLinear_identity, Complex.star_def, ← Complex.inv_eq_conj (norm_greenUnit p.2)]
  field_simp

/-- The radial component vanishes past the support radius. -/
theorem HolomorphicCousin.greenRadial_radius_vanish {φ : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ∀ z : ℂ, R ≤ ‖z‖ → fderiv ℝ φ z = 0) :
    ∀ p : ℝ × ℝ, R < p.1 → greenRadial φ p = 0 := by
  intro p hp
  have hn : R ≤ ‖(p.1 : ℂ) * greenUnit p.2‖ := by
    simpa only [norm_mul, norm_greenUnit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hR.trans hp)] using hp.le
  simp only [greenRadial, hz _ hn, zero_apply]

/-- The angular component vanishes past the support radius. -/
theorem HolomorphicCousin.greenAngular_radius_vanish {φ : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ∀ z : ℂ, R ≤ ‖z‖ → fderiv ℝ φ z = 0) :
    ∀ p : ℝ × ℝ, R < p.1 → greenAngular φ p = 0 := by
  intro p hp
  have hn : R ≤ ‖(p.1 : ℂ) * greenUnit p.2‖ := by
    simpa only [norm_mul, norm_greenUnit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hR.trans hp)] using hp.le
  simp only [greenAngular, hz _ hn, zero_apply]

/-- The radial component is integrable. -/
theorem HolomorphicCousin.integrableOn_greenRadial {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : MeasureTheory.IntegrableOn (greenRadial φ) polarCoord.target := by
  obtain ⟨R, hR, hz⟩ := exists_green_support_radius hc
  exact
    integrableOn_polarTarget_of_radial_support (continuous_greenRadial hφ).continuousOn
      (greenRadial_radius_vanish hR (fun z h => (hz z h).2))

/-- The angular component is integrable. -/
theorem HolomorphicCousin.integrableOn_greenAngular {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : MeasureTheory.IntegrableOn (greenAngular φ) polarCoord.target := by
  obtain ⟨R, hR, hz⟩ := exists_green_support_radius hc
  exact
    integrableOn_polarTarget_of_radial_support (continuous_greenAngular hφ).continuousOn
      (greenAngular_radius_vanish hR (fun z h => (hz z h).2))

/-- The radial integral over the polar target. -/
theorem HolomorphicCousin.integral_greenRadial_polarTarget {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ p in polarCoord.target, greenRadial φ p) = -(2 * (Real.pi : ℂ)) * φ 0 := by
  obtain ⟨R, hR, hz⟩ := exists_green_support_radius hc
  rw [integral_polarTarget_eq_angle_radius hR.le (continuous_greenRadial hφ).continuousOn
      (greenRadial_radius_vanish hR (fun z h => (hz z h).2))]
  have hend (θ : ℝ) : φ ((R : ℂ) * greenUnit θ) = 0 := by
    apply (hz _ _).1
    simp [abs_of_pos hR]
  simp_rw [integral_greenRadial hφ, hend, zero_sub]
  simp only [intervalIntegral.integral_const, Complex.real_smul, sub_neg_eq_add,
    Complex.ofReal_add]
  ring

/-- The angular integral over the polar target. -/
theorem HolomorphicCousin.integral_greenAngular_polarTarget {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : (∫ p in polarCoord.target, greenAngular φ p) = 0 := by
  obtain ⟨R, hR, hz⟩ := exists_green_support_radius hc
  rw [integral_polarTarget_eq_radius_angle hR.le (continuous_greenAngular hφ).continuousOn
      (greenAngular_radius_vanish hR (fun z h => (hz z h).2))]
  apply intervalIntegral.integral_zero_ae
  filter_upwards with r hr
  have hr' : r ∈ Set.Ioc 0 R := by simpa only [Set.uIoc_of_le hR.le] using hr
  exact integral_greenAngular hφ hr'.1.ne'

/-! ### The ∂̄ solution -/

/-- The integral of `w⁻¹ * ∂̄φ` equals `−π * φ 0`. -/
theorem HolomorphicCousin.integral_inv_mul_dbar {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : (∫ w : ℂ, w⁻¹ * dbar φ w) = -(Real.pi : ℂ) * φ 0 := by
  rw [← Complex.integral_comp_polarCoord_symm]
  calc
    (∫ p in polarCoord.target,
          p.1 • ((Complex.polarCoord.symm p)⁻¹ * dbar φ (Complex.polarCoord.symm p))) =
        ∫ p in polarCoord.target, (greenRadial φ p + Complex.I * greenAngular φ p) / 2 := by
      apply MeasureTheory.setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      exact green_polar_integrand φ p hp.1
    _ =
        ((∫ p in polarCoord.target, greenRadial φ p) +
            Complex.I * (∫ p in polarCoord.target, greenAngular φ p)) /
          2 := by
      rw [MeasureTheory.integral_div,
        MeasureTheory.integral_add (integrableOn_greenRadial hφ hc)
          ((integrableOn_greenAngular hφ hc).const_mul Complex.I),
        MeasureTheory.integral_const_mul]
    _ = -(Real.pi : ℂ) * φ 0 := by
      rw [integral_greenRadial_polarTarget hφ hc, integral_greenAngular_polarTarget hφ hc]
      ring

/-- For a compactly supported `C¹` function, the Cauchy–Green transform of its Wirtinger derivative recovers the function exactly. -/
theorem HolomorphicCousin.cauchyGreen_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (z : ℂ) : cauchyGreen (dbar f) z = f z := by
  let φ : ℂ → ℂ := fun w => f (z - w)
  have hφ : ContDiff ℝ 1 φ := hf.comp (contDiff_const.sub contDiff_id)
  have hcφ : HasCompactSupport φ := hcf.comp_homeomorph (Homeomorph.subLeft z)
  have hd : dbar φ = fun w => -dbar f (z - w) := by
    funext w
    exact dbar_comp_const_sub z w ((hf.differentiable one_ne_zero) (z - w))
  have he := integral_inv_mul_dbar hφ hcφ
  have he' : -(∫ w : ℂ, w⁻¹ * dbar f (z - w)) = -((Real.pi : ℂ) * f z) := by
    simpa only [hd, mul_neg, MeasureTheory.integral_neg, φ, sub_zero, neg_mul] using he
  have hi := neg_injective he'
  unfold cauchyGreen
  rw [hi, one_div, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-- ∂̄ of the Cauchy–Green integral is the function. -/
theorem HolomorphicCousin.dbar_cauchyGreen {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (z : ℂ) : dbar (cauchyGreen f) z = f z := by
  rw [dbar_cauchyGreen_eq_cauchyGreen_dbar hf hcf, cauchyGreen_dbar hf hcf]

/-- The Cauchy–Green integral solves `∂̄u = f` for compactly supported `f`. -/
theorem HolomorphicCousin.cauchyGreen_smooth_dbar_solution {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcf : HasCompactSupport f) :
    ContDiff ℝ ∞ (cauchyGreen f) ∧ ∀ z, dbar (cauchyGreen f) z = f z := by
  refine ⟨contDiff_cauchyGreen hf hcf, ?_⟩
  exact dbar_cauchyGreen (hf.of_le (by simp)) hcf

/-- The Cauchy–Green integral extended at infinity. -/
def HolomorphicCousin.cauchyGreenInfinity (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * ∫ w : ℂ, u * (1 - w * u)⁻¹ * f w

/-- The extended Cauchy–Green integral vanishes at infinity. -/
@[simp]
theorem HolomorphicCousin.cauchyGreenInfinity_zero (f : ℂ → ℂ) : cauchyGreenInfinity f 0 = 0 := by
  simp [cauchyGreenInfinity]

/-- The area denominator is nonzero. -/
theorem HolomorphicCousin.area_denominator_ne_zero {R : ℝ} (hR : 0 < R)
    {u w : ℂ} (hu : u ∈ Metric.ball 0 R⁻¹) (hw : ‖w‖ ≤ R) : 1 - w * u ≠ 0 := by
  have hu' : ‖u‖ < R⁻¹ := by simpa using hu
  have hmul : ‖w * u‖ < 1 := by
    rw [norm_mul]
    calc
      ‖w‖ * ‖u‖ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg u)
      _ < R * R⁻¹ := (mul_lt_mul_of_pos_left hu' hR)
      _ = 1 := mul_inv_cancel₀ hR.ne'
  intro heq
  have hwu : w * u = 1 := (sub_eq_zero.mp heq).symm
  simp [hwu] at hmul

/-- A lower bound for the area denominator. -/
theorem HolomorphicCousin.area_denominator_lower_bound {R r : ℝ} (hR : 0 < R)
    {x w : ℂ} (hx : x ∈ Metric.ball 0 r) (hw : ‖w‖ ≤ R) : 1 - R * r ≤ ‖1 - w * x‖ := by
  have hx' : ‖x‖ ≤ r := le_of_lt (by simpa using hx)
  have hmul : ‖w * x‖ ≤ R * r := by
    rw [norm_mul]
    exact mul_le_mul hw hx' (norm_nonneg x) hR.le
  calc
    1 - R * r ≤ 1 - ‖w * x‖ := sub_le_sub_left hmul 1
    _ = ‖(1 : ℂ)‖ - ‖w * x‖ := by rw [NormOneClass.norm_one]
    _ ≤ ‖1 - w * x‖ := norm_sub_norm_le _ _

/-- The reciprocal area kernel is differentiable. -/
theorem HolomorphicCousin.area_reciprocal_kernel_hasDerivAt {w x : ℂ}
    (hne : 1 - w * x ≠ 0) : HasDerivAt (fun y : ℂ => y * (1 - w * y)⁻¹) (1 / (1 - w * x) ^ 2) x :=
  by
  have hn : HasDerivAt (fun y : ℂ => y) 1 x := hasDerivAt_id x
  have hd : HasDerivAt (fun y : ℂ => 1 - w * y) (-w) x := by
    simpa only [mul_one, id_eq] using! ((hasDerivAt_id x).const_mul w).const_sub 1
  have hnum : (1 : ℂ) * (1 - w * x) - x * -w = 1 := by ring
  simpa only [Pi.div_apply, hnum, div_eq_mul_inv] using! hn.div hd hne

/-- The extended Cauchy–Green integral is differentiable. -/
theorem HolomorphicCousin.hasDerivAt_cauchyGreenInfinity {f : ℂ → ℂ} {R : ℝ}
    (hf : MeasureTheory.Integrable f) (hR : 0 < R) (hbound : ∀ w ∈ Function.support f, ‖w‖ ≤ R)
    {u : ℂ} (hu : u ∈ Metric.ball 0 R⁻¹) :
    HasDerivAt (cauchyGreenInfinity f)
      ((1 / (Real.pi : ℂ)) * ∫ w : ℂ, (1 / (1 - w * u) ^ 2) * f w) u := by
  have hu' : ‖u‖ < R⁻¹ := by simpa using hu
  obtain ⟨r, hur, hrR⟩ := exists_between hu'
  have hsub : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 R⁻¹ := Metric.ball_subset_ball hrR.le
  have humem : u ∈ Metric.ball (0 : ℂ) r := by simpa using hur
  have hd : 0 < 1 - R * r := by
    have hlt : R * r < 1 := by
      calc
        R * r < R * R⁻¹ := mul_lt_mul_of_pos_left hrR hR
        _ = 1 := mul_inv_cancel₀ hR.ne'
    linarith
  have hmeas (x : ℂ) :
    MeasureTheory.AEStronglyMeasurable (fun w : ℂ => x * (1 - w * x)⁻¹ * f w)
      MeasureTheory.MeasureSpace.volume := by
    apply MeasureTheory.AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hint : MeasureTheory.Integrable (fun w : ℂ => u * (1 - w * u)⁻¹ * f w) := by
    refine (hf.norm.const_mul (‖u‖ * (1 - R * r)⁻¹)).mono' (hmeas u) ?_
    filter_upwards with w
    by_cases hw : f w = 0
    · simp [hw]
    · have hwb := hbound w hw
      simp only [norm_mul, norm_inv]
      gcongr
      exact area_denominator_lower_bound hR humem hwb
  change HasDerivAt (fun x => cauchyGreenInfinity f x) _ u
  simp only [cauchyGreenInfinity]
  apply HasDerivAt.const_mul
  refine
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun x w : ℂ =>
        (1 / (1 - w * x) ^ 2) * f w) (bound := fun w : ℂ => ((1 - R * r) ^ 2)⁻¹ * ‖f w‖)
        (Metric.isOpen_ball.mem_nhds humem) (Filter.Eventually.of_forall hmeas) hint ?_ ?_ ?_
        ?_).2
  · apply MeasureTheory.AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with w x hx
    by_cases hw : f w = 0
    · simp [hw]
    · have hwb := hbound w hw
      simp only [norm_mul, norm_inv, norm_pow, one_div]
      gcongr
      exact area_denominator_lower_bound hR hx hwb
  · exact hf.norm.const_mul _
  · filter_upwards with w x hx
    by_cases hw : f w = 0
    · simpa only [hw, MulZeroClass.mul_zero] using hasDerivAt_const x (0 : ℂ)
    · exact
        (area_reciprocal_kernel_hasDerivAt
              (area_denominator_ne_zero hR (hsub hx) (hbound w hw))).mul_const
          (f w)

/-- The extended integral is analytic for an integrable kernel. -/
theorem HolomorphicCousin.analyticOnNhd_cauchyGreenInfinity_of_integrable {f : ℂ → ℂ} {R : ℝ}
    (hf : MeasureTheory.Integrable f) (hR : 0 < R) (hbound : ∀ w ∈ Function.support f, ‖w‖ ≤ R) :
    AnalyticOnNhd ℂ (cauchyGreenInfinity f) (Metric.ball 0 R⁻¹) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro u hu
  exact (hasDerivAt_cauchyGreenInfinity hf hR hbound hu).differentiableAt.differentiableWithinAt

/-- The extended Cauchy–Green integral is analytic. -/
theorem HolomorphicCousin.analyticOnNhd_cauchyGreenInfinity {f : ℂ → ℂ} {R : ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hR : 0 < R)
    (hbound : ∀ w ∈ Function.support f, ‖w‖ ≤ R) :
    AnalyticOnNhd ℂ (cauchyGreenInfinity f) (Metric.ball 0 R⁻¹) :=
  analyticOnNhd_cauchyGreenInfinity_of_integrable (hf.integrable_of_hasCompactSupport hfc) hR
    hbound

/-- The extended integral computes the `1/z` integral. -/
theorem HolomorphicCousin.cauchyGreenInfinity_inv (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    cauchyGreenInfinity f z⁻¹ = cauchyGreen f z := by
  unfold cauchyGreenInfinity cauchyGreen
  congr 1
  calc
    (∫ w : ℂ, z⁻¹ * (1 - w * z⁻¹)⁻¹ * f w) = ∫ w : ℂ, (z - w)⁻¹ * f w := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with w
      have hden : 1 - w * z⁻¹ = (z - w) * z⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hz]
      rw [hden, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = ∫ w : ℂ, w⁻¹ * f (z - w) := by
      simpa only [sub_sub_self] using
        MeasureTheory.integral_sub_left_eq_self (fun w : ℂ => w⁻¹ * f (z - w))
          MeasureTheory.MeasureSpace.volume z

/-! ### The corrected local solution -/

/-- The analytic correction of a local potential. -/
def HolomorphicCousin.LocalPotential.correctedPart {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (i : ι) (z : ℂ) : ℂ :=
  P.potential i z - HolomorphicCousin.cauchyGreen P.forcing z

/-- The corrected part is analytic. -/
theorem HolomorphicCousin.LocalPotential.correctedPart_analytic {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (hc : HasCompactSupport P.forcing) (i : ι) :
    AnalyticOnNhd ℂ (P.correctedPart i) (P.domain i) := by
  obtain ⟨hs, he⟩ := HolomorphicCousin.cauchyGreen_smooth_dbar_solution P.forcing_contDiff hc
  exact P.corrected_analytic (hs.differentiable (by simp)) he i

/-- The corrected part subtracts the Cauchy–Green solution. -/
theorem HolomorphicCousin.LocalPotential.correctedPart_sub {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (i j : ι) (z : ℂ) :
    P.correctedPart i z - P.correctedPart j z = P.potential i z - P.potential j z :=
  P.corrected_difference (HolomorphicCousin.cauchyGreen P.forcing) i j z

/-- The local potential corrected at infinity. -/
def HolomorphicCousin.LocalPotential.correctedInfinity {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (u : ℂ) : ℂ :=
  -HolomorphicCousin.cauchyGreenInfinity P.forcing u

/-- The corrected potential vanishes at infinity. -/
@[simp]
theorem HolomorphicCousin.LocalPotential.correctedInfinity_zero {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) : P.correctedInfinity 0 = 0 := by
  simp [correctedInfinity]

/-- The corrected potential is analytic at infinity. -/
theorem HolomorphicCousin.LocalPotential.correctedInfinity_analytic {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) (hc : HasCompactSupport P.forcing) {R : ℝ}
    (hR : 0 < R) (hbound : ∀ z ∈ Function.support P.forcing, ‖z‖ ≤ R) :
    AnalyticOnNhd ℂ P.correctedInfinity (Metric.ball 0 R⁻¹) :=
  (HolomorphicCousin.analyticOnNhd_cauchyGreenInfinity P.forcing_contDiff.continuous hc hR
      hbound).neg

/-- The corrected part agrees with the infinity correction. -/
theorem HolomorphicCousin.LocalPotential.correctedPart_eq_infinity {ι : Type*}
    (P : HolomorphicCousin.LocalPotential ι) {i : ι} {z : ℂ} (hz : z ≠ 0)
    (hs : P.potential i z = 0) : P.correctedPart i z = P.correctedInfinity z⁻¹ := by
  simp only [correctedPart, hs, zero_sub, correctedInfinity,
    HolomorphicCousin.cauchyGreenInfinity_inv P.forcing hz]

/-! ### The Cousin solution -/

/-- A normalized holomorphic solution of the Cousin cocycle. -/
structure HolomorphicCousin.NormalizedCocycleSolution {ι : Type*} (U : ι → Set ℂ)
    (h : ι → ι → ℂ → ℂ) (i₀ : ι) (R : ℝ) where
  localPart : ι → ℂ → ℂ
  infinityPart : ℂ → ℂ
  local_analytic : ∀ i, AnalyticOnNhd ℂ (localPart i) (U i)
  infinity_analytic : AnalyticOnNhd ℂ infinityPart (Metric.ball 0 R⁻¹)
  infinity_zero : infinityPart 0 = 0
  equation : ∀ i j z, z ∈ U i → z ∈ U j → localPart i z - localPart j z = h i j z
  atInfinity : ∀ z, R < ‖z‖ → localPart i₀ z = infinityPart z⁻¹

/-- A normalized holomorphic solution of the additive Cousin problem exists. -/
theorem HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution {ι : Type*}
    {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i) {h : ι → ι → ℂ → ℂ}
    (hh : ∀ i j, AnalyticOnNhd ℂ (h i j) (U i ∩ U j))
    (hc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → h i j z + h j k z = h i k z) (i₀ : ι) {R : ℝ}
    (hR : 0 < R) (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀) :
    Nonempty (NormalizedCocycleSolution U h i₀ R) := by
  obtain ⟨P, hPU, htrans, ⟨V, _, hRV, _, hs0, _⟩, hsupport, hcompact⟩ :=
    exists_normalized_cocycle_localPotential hU hcover hh hc i₀ R hRU
  have hbound : ∀ z ∈ Function.support P.forcing, ‖z‖ ≤ R := by
    intro z hz
    have hzR := hsupport (subset_tsupport P.forcing hz)
    exact (show ‖z‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hzR).le
  refine
    ⟨{  localPart := P.correctedPart
        infinityPart := P.correctedInfinity
        local_analytic := ?_
        infinity_analytic := P.correctedInfinity_analytic hcompact hR hbound
        infinity_zero := P.correctedInfinity_zero
        equation := ?_
        atInfinity := ?_ }⟩
  · intro i
    simpa only [hPU] using P.correctedPart_analytic hcompact i
  · intro i j z hi hj
    exact (P.correctedPart_sub i j z).trans (htrans i j z hi hj)
  · intro z hz
    apply P.correctedPart_eq_infinity (norm_pos_iff.mp (hR.trans hz))
    apply hs0
    apply hRV
    simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz.le

/-- A holomorphic solution of the cocycle with value `−1` on the normalization. -/
structure HolomorphicCousin.NegativeOneCocycleSolution {ι : Type*} (U : ι → Set ℂ)
    (h : ι → ι → ℂ → ℂ) (i₀ : ι) (R : ℝ) where
  localPart : ι → ℂ → ℂ
  infinityPart : ℂ → ℂ
  local_analytic : ∀ i, AnalyticOnNhd ℂ (localPart i) (U i)
  infinity_analytic : AnalyticOnNhd ℂ infinityPart (Metric.ball 0 R⁻¹)
  equation : ∀ i j z, z ∈ U i → z ∈ U j → localPart i z - localPart j z = h i j z
  atInfinity : ∀ z, R < ‖z‖ → localPart i₀ z = z⁻¹ * infinityPart z⁻¹

/-- A normalized solution gives the `−1` solution. -/
def HolomorphicCousin.NormalizedCocycleSolution.negativeOne {ι : Type*} {U : ι → Set ℂ}
    {h : ι → ι → ℂ → ℂ} {i₀ : ι} {R : ℝ} (hR : 0 < R)
    (s : HolomorphicCousin.NormalizedCocycleSolution U h i₀ R) :
    HolomorphicCousin.NegativeOneCocycleSolution U h i₀ R
    where
  localPart := s.localPart
  infinityPart := dslope s.infinityPart 0
  local_analytic := s.local_analytic
  infinity_analytic :=
    HolomorphicCousin.analyticOnNhd_dslope_zero (inv_pos.mpr hR) s.infinity_analytic
  equation := s.equation
  atInfinity := by
    intro z hz
    rw [s.atInfinity z hz]
    exact (HolomorphicCousin.zero_mul_dslope s.infinity_zero z⁻¹).symm

/-- A `−1`-normalized holomorphic cocycle solution exists. -/
theorem HolomorphicCousin.exists_negativeOne_holomorphic_cocycle_solution {ι : Type*}
    {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i) {h : ι → ι → ℂ → ℂ}
    (hh : ∀ i j, AnalyticOnNhd ℂ (h i j) (U i ∩ U j))
    (hc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → h i j z + h j k z = h i k z) (i₀ : ι) {R : ℝ}
    (hR : 0 < R) (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀) :
    Nonempty (NegativeOneCocycleSolution U h i₀ R) := by
  obtain ⟨s⟩ := exists_normalized_holomorphic_cocycle_solution hU hcover hh hc i₀ hR hRU
  exact ⟨s.negativeOne hR⟩


/-! ### Holomorphic affine line torsors on the Riemann sphere -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe u
private theorem cousin_difference_zero {ι : Type u} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    (s t : ι → ℂ → ℂ) (hs : ∀ i, AnalyticOnNhd ℂ (s i) (U i))
    (ht : ∀ i, AnalyticOnNhd ℂ (t i) (U i))
    (hover : ∀ i j z, z ∈ U i → z ∈ U j → s i z-s j z = t i z-t j z)
    (i₀ : ι) (hext : ∀ᶠ z in cocompact ℂ, z ∈ U i₀)
    (hlim : Tendsto (fun z => s i₀ z-t i₀ z) (cocompact ℂ) (𝓝 0)) :
    ∀ i, EqOn (s i) (t i) (U i) := by
  classical
  let d (z : ℂ) := s (hcover z).choose z-t (hcover z).choose z
  have hd (i : ι) (z : ℂ) (hz : z ∈ U i) : d z = s i z-t i z := by
    have he := hover (hcover z).choose i z (hcover z).choose_spec hz
    dsimp only [d]
    linear_combination he
  have hdiff : Differentiable ℂ d := by
    intro z
    obtain ⟨i,hi⟩ := hcover z
    apply ((hs i z hi).differentiableAt.sub (ht i z hi).differentiableAt).congr_of_eventuallyEq
    filter_upwards [(hU i).mem_nhds hi] with w hw
    exact hd i w hw
  have hdl : Tendsto d (cocompact ℂ) (𝓝 0) := hlim.congr' (hext.mono fun z hz => (hd i₀ z hz).symm)
  intro i z hz
  exact sub_eq_zero.mp ((hd i z hz).symm.trans (hdiff.apply_eq_of_tendsto_cocompact z hdl))

private theorem cousin_exterior_mem {ι : Type u} {U : ι → Set ℂ} (i₀ : ι) {R : ℝ}
    (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀) : ∀ᶠ z in cocompact ℂ, z ∈ U i₀ := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  apply hRU
  simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hz.le

private theorem cousin_inv_limit : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  simpa only [Metric.cobounded_eq_cocompact] using (Filter.tendsto_inv₀_cobounded (α := ℂ))

private theorem cousin_eq_at_zero {R : ℝ} (hR : 0 < R) {s t : ℂ → ℂ}
    (hs : AnalyticOnNhd ℂ s (Metric.ball 0 R)) (ht : AnalyticOnNhd ℂ t (Metric.ball 0 R))
    (he : ∀ z ∈ Metric.ball (0 : ℂ) R, z ≠ 0 → s z = t z) : s 0 = t 0 := by
  have hb : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have he' : s =ᶠ[𝓝[≠] (0 : ℂ)] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hb)] with z hz hzR
    exact he z hzR hz
  exact tendsto_nhds_unique
    ((hs 0 hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((ht 0 hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he'.symm)

/-- The solution decaying to order one at infinity is unique. -/
theorem negativeOne_cousin_unique {ι : Type u} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    {h : ι → ι → ℂ → ℂ} (i₀ : ι) {R : ℝ} (hR : 0 < R)
    (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀)
    (s t : HolomorphicCousin.NegativeOneCocycleSolution U h i₀ R) :
    (∀ i, Set.EqOn (s.localPart i) (t.localPart i) (U i)) ∧
      Set.EqOn s.infinityPart t.infinityPart (Metric.ball 0 R⁻¹) := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R⁻¹ := Metric.mem_ball_self (inv_pos.mpr hR)
  have hlim := cousin_inv_limit.mul
    (((s.infinity_analytic 0 h0).continuousAt.tendsto.comp cousin_inv_limit).sub
      ((t.infinity_analytic 0 h0).continuousAt.tendsto.comp cousin_inv_limit))
  rw [zero_mul] at hlim
  have hext : ∀ᶠ z in cocompact ℂ,
      z⁻¹*(s.infinityPart z⁻¹-t.infinityPart z⁻¹) = s.localPart i₀ z-t.localPart i₀ z := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
    rw [s.atInfinity z hz,t.atInfinity z hz,mul_sub]
  have hl := cousin_difference_zero hU hcover s.localPart t.localPart s.local_analytic t.local_analytic
    (fun i j z hi hj => (s.equation i j z hi hj).trans (t.equation i j z hi hj).symm)
    i₀ (cousin_exterior_mem i₀ hRU) (hlim.congr' hext)
  have hi (ξ : ℂ) (hξ : ξ ∈ Metric.ball 0 R⁻¹) (hn : ξ ≠ 0) : s.infinityPart ξ = t.infinityPart ξ := by
    have hξR : ‖ξ‖ < R⁻¹ := by simpa using hξ
    have hz : R < ‖ξ⁻¹‖ := by rw [norm_inv]; exact (lt_inv_comm₀ hR (norm_pos_iff.mpr hn)).mpr hξR
    have hm : ξ⁻¹ ∈ U i₀ := hRU (by simpa using (not_lt.mpr hz.le))
    have he := hl i₀ hm
    rw [s.atInfinity _ hz,t.atInfinity _ hz,inv_inv] at he
    exact mul_left_cancel₀ hn he
  refine ⟨hl,fun ξ hξ => ?_⟩
  by_cases hn : ξ = 0
  · subst ξ
    exact cousin_eq_at_zero (inv_pos.mpr hR) s.infinity_analytic t.infinity_analytic hi
  · exact hi ξ hξ hn

/-- The solution with zero value at infinity is unique. -/
theorem normalized_cousin_unique {ι : Type u} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    {h : ι → ι → ℂ → ℂ} (i₀ : ι) {R : ℝ} (hR : 0 < R)
    (hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀)
    (s t : HolomorphicCousin.NormalizedCocycleSolution U h i₀ R) :
    (∀ i, Set.EqOn (s.localPart i) (t.localPart i) (U i)) ∧
      Set.EqOn s.infinityPart t.infinityPart (Metric.ball 0 R⁻¹) := by
  have hl := (negativeOne_cousin_unique hU hcover i₀ hR hRU (s.negativeOne hR) (t.negativeOne hR)).1
  refine ⟨hl,fun ξ hξ => ?_⟩
  by_cases hn : ξ = 0
  · subst ξ
    rw [s.infinity_zero,t.infinity_zero]
  · have hξR : ‖ξ‖ < R⁻¹ := by simpa using hξ
    have hz : R < ‖ξ⁻¹‖ := by rw [norm_inv]; exact (lt_inv_comm₀ hR (norm_pos_iff.mpr hn)).mpr hξR
    have hm : ξ⁻¹ ∈ U i₀ := hRU (by simpa using (not_lt.mpr hz.le))
    have he := hl i₀ hm
    change s.localPart i₀ ξ⁻¹ = t.localPart i₀ ξ⁻¹ at he
    simpa only [s.atInfinity _ hz,t.atInfinity _ hz,inv_inv] using he
end ComplexGeometry

namespace ComplexGeometry
universe uX uI uJ
section
variable {X : Type uX} [TopologicalSpace X] (a : Atlas ℂ X) (ι : Type uI)
/-- Holomorphic transition functions for a line bundle on an open cover. -/
structure LineTransition where
  domain : ι → TopologicalSpace.Opens X
  cover : ∀ x, ∃ i, x ∈ domain i
  change : ι → ι → X → ℂ
  holomorphic : ∀ i j, HolOn a.charts complexCharts (change i j) (domain i ∩ domain j)
  nonzero : ∀ i j x, x ∈ domain i → x ∈ domain j → change i j x ≠ 0
  self : ∀ i x, x ∈ domain i → change i i x = 1
  cocycle : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    change i j x * change j k x = change i k x
variable {a ι}
/-- A holomorphic section in the transition frames, extended by zero outside their domains. -/
structure LineSection (L : LineTransition a ι) where
  coefficient : ι → X → ℂ
  holomorphic : ∀ i, HolOn a.charts complexCharts (coefficient i) (L.domain i)
  outside : ∀ i x, x ∉ L.domain i → coefficient i x = 0
  overlap : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
    coefficient i x = L.change i j x * coefficient j x
/-- Affine transition shifts with the prescribed linear part. -/
structure AffineLineTorsor (L : LineTransition a ι) where
  shift : ι → ι → X → ℂ
  holomorphic : ∀ i j, HolOn a.charts complexCharts (shift i j) (L.domain i ∩ L.domain j)
  cocycle : ∀ i j k x, x ∈ L.domain i → x ∈ L.domain j → x ∈ L.domain k →
    shift i j x + L.change i j x * shift j k x = shift i k x
/-- A holomorphic section of an affine line torsor in local frames. -/
structure TorsorSection {L : LineTransition a ι} (T : AffineLineTorsor L) where
  coefficient : ι → X → ℂ
  holomorphic : ∀ i, HolOn a.charts complexCharts (coefficient i) (L.domain i)
  outside : ∀ i x, x ∉ L.domain i → coefficient i x = 0
  overlap : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
    coefficient i x = L.change i j x * coefficient j x + T.shift i j x
/-- A holomorphic change of frames between two line bundles. -/
structure LineIso {κ : Type uJ} (L : LineTransition a ι) (M : LineTransition a κ) where
  coefficient : κ → ι → X → ℂ
  holomorphic : ∀ i j, HolOn a.charts complexCharts (coefficient i j) (M.domain i ∩ L.domain j)
  nonzero : ∀ i j x, x ∈ M.domain i → x ∈ L.domain j → coefficient i j x ≠ 0
  overlap : ∀ i h j k x, x ∈ M.domain i → x ∈ M.domain h →
    x ∈ L.domain j → x ∈ L.domain k →
    coefficient i j x * L.change j k x = M.change i h x * coefficient h k x
end
/-- The complex atlas on the Riemann sphere. -/
def sphereAtlas : Atlas ℂ RiemannSphere where
  charts := inferInstance
  manifold := by infer_instance
/-- The finite coordinate of the sphere, assigned the value zero at infinity. -/
def sphereFiniteCoordinate (x : RiemannSphere) : ℂ := x.elim 0 id

private theorem sphereFiniteCoordinate_holomorphic :
    HolOn sphereAtlas.charts complexCharts sphereFiniteCoordinate {OnePoint.infty}ᶜ := by
  have hm : (RiemannSphere.standardCharts.parametrization false).symm ∈
      IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self false)
  have hh := contMDiffOn_of_mem_maximalAtlas hm
  have hd : (RiemannSphere.standardCharts.parametrization false).target =
      ({OnePoint.infty}ᶜ : Set RiemannSphere) := by
    rw [TwoAffineCharts.parametrization_target,OnePoint.compl_infty]
    rfl
  change ContMDiffOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
    sphereFiniteCoordinate {OnePoint.infty}ᶜ
  rw [← hd]
  apply hh.congr
  intro x hx
  change x ∈ (RiemannSphere.standardCharts.parametrization false).target at hx
  rw [hd] at hx
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  exact (RiemannSphere.standardCharts.parametrization_symm_apply false z).symm

private theorem sphereFiniteCoordinate_ne_zero (x : RiemannSphere)
    (hx : x ≠ OnePoint.infty) (hx0 : x ≠ ((0 : ℂ) : RiemannSphere)) :
    sphereFiniteCoordinate x ≠ 0 := by
  obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
  intro he
  apply hx0
  exact congrArg (fun z : ℂ => (z : RiemannSphere)) he

private theorem sphereFiniteCoordinate_zpow (k : ℤ) :
    HolOn sphereAtlas.charts complexCharts (fun x => sphereFiniteCoordinate x ^ k)
      (({OnePoint.infty}ᶜ : Set RiemannSphere) ∩ {((0 : ℂ) : RiemannSphere)}ᶜ) := by
  intro x hx
  have hh := sphereFiniteCoordinate_holomorphic.contMDiffAt
    (isOpen_compl_singleton.mem_nhds hx.1)
  have hn := sphereFiniteCoordinate_ne_zero x hx.1 hx.2
  exact (((analyticAt_id.zpow hn).contDiffAt.contMDiffAt).comp x hh).contMDiffWithinAt

/-- The line bundle with transition function `z ^ k` from the infinity frame to the finite frame. -/
def sphereLine (k : ℤ) : LineTransition sphereAtlas Bool where
  domain := fun b => if b then ⟨({((0 : ℂ) : RiemannSphere)} : Set RiemannSphere)ᶜ,isOpen_compl_singleton⟩ else ⟨{OnePoint.infty}ᶜ,isOpen_compl_singleton⟩
  cover := by
    intro x
    by_cases hx : x = OnePoint.infty
    · exact ⟨true,by simp [hx]⟩
    · exact ⟨false,hx⟩
  change := fun i j x => if i = j then 1 else if i then
    sphereFiniteCoordinate x ^ (-k) else sphereFiniteCoordinate x ^ k
  holomorphic := by
    intro i j
    cases i <;> cases j
    · exact contMDiffOn_const
    · exact sphereFiniteCoordinate_zpow k
    · change HolOn sphereAtlas.charts complexCharts (fun x => sphereFiniteCoordinate x ^ (-k))
        (({((0 : ℂ) : RiemannSphere)}ᶜ : Set RiemannSphere) ∩ {OnePoint.infty}ᶜ)
      rw [Set.inter_comm]
      exact sphereFiniteCoordinate_zpow (-k)
    · exact contMDiffOn_const
  nonzero := by
    intro i j x hi hj
    cases i <;> cases j
    · exact one_ne_zero
    · exact zpow_ne_zero _ (sphereFiniteCoordinate_ne_zero x hi hj)
    · exact zpow_ne_zero _ (sphereFiniteCoordinate_ne_zero x hj hi)
    · exact one_ne_zero
  self := by intros; simp
  cocycle := by
    intro i j l x hi hj hl
    cases i <;> cases j <;> cases l <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, one_mul]
    · simpa only [zpow_neg] using mul_inv_cancel₀ (zpow_ne_zero k (sphereFiniteCoordinate_ne_zero x hi hj))
    · simpa only [zpow_neg] using inv_mul_cancel₀ (zpow_ne_zero k (sphereFiniteCoordinate_ne_zero x hj hi))

/-- The line transition in the inverse coordinate at infinity. -/
theorem sphereLine_infinity_transition (k : ℤ) (ξ : ℂ) (hξ : ξ ≠ 0) :
    (sphereLine k).change false true (RiemannSphere.infinityParametrization ξ) = ξ^(-k) := by
  rw [RiemannSphere.infinityParametrization_of_ne hξ]
  simp [sphereLine,sphereFiniteCoordinate,zpow_neg]

/-- A polynomial is zero or has degree at most the given integer. -/
def PolynomialDegreeLE (p : Polynomial ℂ) (k : ℤ) : Prop := p = 0 ∨ (p.natDegree : ℤ) ≤ k

private theorem sphereLine_domain_chart (k : ℤ) (b : Bool) :
    (sphereLine k).domain b = (RiemannSphere.standardCharts.parametrization b).target := by
  cases b
  · rw [TwoAffineCharts.parametrization_target]
    exact OnePoint.compl_infty
  · rw [TwoAffineCharts.parametrization_target]
    change ({((0 : ℂ) : RiemannSphere)}ᶜ : Set RiemannSphere) =
      Set.range RiemannSphere.infinityParametrization
    ext x
    constructor
    · intro hx
      by_cases hi : x = OnePoint.infty
      · exact ⟨0, by simp [hi]⟩
      · obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hi
        have hz : z ≠ 0 := by intro hz; exact hx (congrArg OnePoint.some hz)
        exact ⟨z⁻¹,by simp [RiemannSphere.infinityParametrization,inv_ne_zero hz]⟩
    · rintro ⟨z,rfl⟩
      change RiemannSphere.infinityParametrization z ≠ ((0 : ℂ) : RiemannSphere)
      by_cases hz : z = 0 <;> simp [RiemannSphere.infinityParametrization,hz]

private theorem sphereChart_inverse (z : ℂ) (hz : z ≠ 0) :
    (RiemannSphere.standardCharts.parametrization true).symm (z : RiemannSphere) = z⁻¹ := by
  have h := RiemannSphere.standardCharts.parametrization_symm_apply true z⁻¹
  change (RiemannSphere.standardCharts.parametrization true).symm
    (RiemannSphere.infinityParametrization z⁻¹) = z⁻¹ at h
  simpa only [RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hz), inv_inv] using h

private def spherePairSection (k : ℤ) (F G : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F Set.univ) (hG : AnalyticOnNhd ℂ G Set.univ)
    (he : ∀ z : ℂ, z ≠ 0 → F z = z ^ k * G z⁻¹) : LineSection (sphereLine k) where
  coefficient := by
    classical
    exact fun b x => if x ∈ (sphereLine k).domain b then
      (if b then G else F) ((RiemannSphere.standardCharts.parametrization b).symm x) else 0
  holomorphic := by
    intro b
    have hm : (RiemannSphere.standardCharts.parametrization b).symm ∈
        IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
      IsManifold.subset_maximalAtlas (Set.mem_range_self b)
    have ha : ContDiff ℂ 1 (if b then G else F) := by
      cases b
      · exact hF.contDiff
      · exact hG.contDiff
    have hh := ha.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hm)
    change HolOn sphereAtlas.charts complexCharts
      ((if b then G else F) ∘ (RiemannSphere.standardCharts.parametrization b).symm)
      (RiemannSphere.standardCharts.parametrization b).target at hh
    rw [← sphereLine_domain_chart k b] at hh
    exact hh.congr (fun x hx => if_pos hx)
  outside := by intros; simp_all
  overlap := by
    intro i j x hi hj
    rw [if_pos hi,if_pos hj]
    by_cases hij : i = j
    · subst j
      simp only [sphereLine, ↓reduceIte, one_mul]
    · have hx : x ≠ OnePoint.infty := by cases i <;> cases j <;> simp_all [sphereLine]
      obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
      have hz : z ≠ 0 := by
        intro hz
        subst z
        cases i <;> cases j <;> simp_all [sphereLine]
      have hf : (RiemannSphere.standardCharts.parametrization false).symm (z : RiemannSphere) = z :=
        RiemannSphere.standardCharts.parametrization_symm_apply false z
      have hg := sphereChart_inverse z hz
      cases i <;> cases j <;> simp only [Bool.false_eq_true, Bool.true_eq_false] at hij
      · contradiction
      · change F ((RiemannSphere.standardCharts.parametrization false).symm (z : RiemannSphere)) =
          z^k * G ((RiemannSphere.standardCharts.parametrization true).symm (z : RiemannSphere))
        simpa only [hf,hg] using he z hz
      · change G ((RiemannSphere.standardCharts.parametrization true).symm (z : RiemannSphere)) =
          z^(-k) * F ((RiemannSphere.standardCharts.parametrization false).symm (z : RiemannSphere))
        rw [hf,hg,zpow_neg,he z hz,inv_mul_cancel_left₀ (zpow_ne_zero k hz)]
      · contradiction

private theorem polynomial_reflect_transition (k : ℤ) (p : Polynomial ℂ)
    (hp : PolynomialDegreeLE p k) (z : ℂ) (hz : z ≠ 0) :
    p.eval z = z ^ k * (p.reflect k.toNat).eval z⁻¹ := by
  rcases hp with hp | hp
  · subst p
    simp
  · have hk : 0 ≤ k := (Int.natCast_nonneg _).trans hp
    have hd : p.natDegree ≤ k.toNat := by omega
    let : Invertible z := invertibleOfNonzero hz
    have he := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) z k.toNat p hd
    simpa only [invOf_eq_inv,Polynomial.eval₂_id,Int.toNat_of_nonneg hk,
      ← zpow_natCast,Int.toNat_of_nonneg hk,mul_comm] using he.symm

/-- The sphere line section represented by a polynomial of degree at most `k`. -/
def spherePolynomialSection (k : ℤ) (p : Polynomial ℂ) (hp : PolynomialDegreeLE p k) :
    LineSection (sphereLine k) :=
  spherePairSection k p.eval (p.reflect k.toNat).eval
    (fun z _ => p.differentiable.analyticAt z)
    (fun z _ => (p.reflect k.toNat).differentiable.analyticAt z) (polynomial_reflect_transition k p hp)

/-- The finite-frame coefficient of a polynomial section is polynomial evaluation. -/
theorem spherePolynomialSection_finite (k : ℤ) (p : Polynomial ℂ)
    (hp : PolynomialDegreeLE p k) (z : ℂ) :
    (spherePolynomialSection k p hp).coefficient false z = p.eval z := by
  classical
  change (if (z : RiemannSphere) ∈ (sphereLine k).domain false then
    p.eval ((RiemannSphere.standardCharts.parametrization false).symm (z : RiemannSphere)) else 0) = p.eval z
  rw [if_pos (show (z : RiemannSphere) ∈ (sphereLine k).domain false from OnePoint.coe_ne_infty z)]
  exact congrArg p.eval (RiemannSphere.standardCharts.parametrization_symm_apply false z)


private theorem entire_polynomial_of_infinity (n : ℕ) {F g : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in cocompact ℂ, F z = z ^ n * g z⁻¹) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ z, F z = p.eval z := by
  induction n generalizing F g with
  | zero =>
    have hl : Tendsto F (cocompact ℂ) (𝓝 (g 0)) := by
      apply (hg.continuousAt.tendsto.comp cousin_inv_limit).congr'
      filter_upwards [he] with z hz
      simpa only [pow_zero,one_mul,Function.comp_apply] using hz.symm
    exact ⟨Polynomial.C (g 0),by simp,fun z => by
      simpa only [Polynomial.eval_C] using hF.apply_eq_of_tendsto_cocompact z hl⟩
  | succ n ih =>
    have hD : Differentiable ℂ (dslope F 0) := differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0 : ℂ))).mpr hF.differentiableOn)
    have hG : AnalyticAt ℂ (fun ξ => g ξ-F 0*ξ^(n+1)) 0 :=
      hg.sub (analyticAt_const.mul (analyticAt_id.pow (n+1)))
    have hE : ∀ᶠ z in cocompact ℂ,
        dslope F 0 z = z^n * (g z⁻¹-F 0*(z⁻¹)^(n+1)) := by
      filter_upwards [he,tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz hn
      have hn : z ≠ 0 := norm_pos_iff.mp hn
      rw [dslope_of_ne _ hn, slope, sub_zero,smul_eq_mul,hz]
      simp only [inv_pow,pow_succ,vsub_eq_sub]
      field_simp
    obtain ⟨p,hp,hval⟩ := ih hD hG hE
    refine ⟨Polynomial.C (F 0)+Polynomial.X*p,?_,?_⟩
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · apply (Polynomial.natDegree_mul_le).trans
        simp only [Polynomial.natDegree_X]
        omega
    · intro z
      have hs := sub_smul_dslope F 0 z
      simp only [sub_zero,smul_eq_mul,hval] at hs
      simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
      linear_combination -hs

private theorem entire_zero_of_negative_infinity {F g : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in cocompact ℂ, F z = z⁻¹ * g z⁻¹) : ∀ z, F z = 0 := by
  have hl := cousin_inv_limit.mul (hg.continuousAt.tendsto.comp cousin_inv_limit)
  rw [zero_mul] at hl
  exact fun z => hF.apply_eq_of_tendsto_cocompact z (hl.congr' (he.mono fun _ h => h.symm))


private def torsorDifference {X : Type uX} [TopologicalSpace X] {a : Atlas ℂ X}
    {ι : Type uI} {L : LineTransition a ι} {T : AffineLineTorsor L}
    (s t : TorsorSection T) : LineSection L where
  coefficient := fun i x => t.coefficient i x-s.coefficient i x
  holomorphic := by
    let := a.charts
    exact fun i => (t.holomorphic i).sub (s.holomorphic i)
  outside := by intro i x hx; rw [s.outside i x hx,t.outside i x hx,sub_self]
  overlap := by
    intro i j x hi hj
    rw [s.overlap i j x hi hj,t.overlap i j x hi hj]
    ring

private def linePushforward {X : Type uX} [TopologicalSpace X] {a : Atlas ℂ X}
    {ι : Type uI} {κ : Type uJ} {L : LineTransition a ι} {M : LineTransition a κ}
    (e : LineIso L M) (s : LineSection L) : LineSection M := by
  classical
  letI := a.charts
  let c (j : κ) (x : X) := if x ∈ M.domain j then
    e.coefficient j (L.cover x).choose x*s.coefficient (L.cover x).choose x else 0
  have hc (j : κ) (i : ι) (x : X) (hj : x ∈ M.domain j) (hi : x ∈ L.domain i) :
      c j x = e.coefficient j i x*s.coefficient i x := by
    dsimp only [c]
    rw [if_pos hj,s.overlap (L.cover x).choose i x (L.cover x).choose_spec hi,← mul_assoc]
    have he := e.overlap j j (L.cover x).choose i x hj hj (L.cover x).choose_spec hi
    rw [M.self j x hj,one_mul] at he
    rw [he]
  refine ⟨c,?_,?_,?_⟩
  · intro j x hx
    obtain ⟨i,hi⟩ := L.cover x
    have hh := ((e.holomorphic j i).contMDiffAt
      ((M.domain j).isOpen.inter (L.domain i).isOpen |>.mem_nhds ⟨hx,hi⟩)).mul
      ((s.holomorphic i).contMDiffAt ((L.domain i).isOpen.mem_nhds hi))
    apply ContMDiffAt.contMDiffWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [(M.domain j).isOpen.mem_nhds hx,(L.domain i).isOpen.mem_nhds hi] with y hy hj
    exact hc j i y hy hj
  · intro j x hx
    exact if_neg hx
  · intro j h x hj hh
    obtain ⟨i,hi⟩ := L.cover x
    rw [hc j i x hj hi,hc h i x hh hi]
    have he := e.overlap j h i i x hj hh hi hi
    rw [L.self i x hi,mul_one] at he
    rw [he,mul_assoc]

private theorem linePushforward_coefficient {X : Type uX} [TopologicalSpace X] {a : Atlas ℂ X}
    {ι : Type uI} {κ : Type uJ} {L : LineTransition a ι} {M : LineTransition a κ}
    (e : LineIso L M) (s : LineSection L) (j : κ) (i : ι) (x : X)
    (hj : x ∈ M.domain j) (hi : x ∈ L.domain i) :
    (linePushforward e s).coefficient j x = e.coefficient j i x*s.coefficient i x := by
  classical
  change (if x ∈ M.domain j then _ else 0) = _
  rw [if_pos hj,s.overlap (L.cover x).choose i x (L.cover x).choose_spec hi,← mul_assoc]
  have he := e.overlap j j (L.cover x).choose i x hj hj (L.cover x).choose_spec hi
  rw [M.self j x hj,one_mul] at he
  rw [he]

private theorem sphereSection_analytic (k : ℤ) (s : LineSection (sphereLine k)) (b : Bool) :
    Differentiable ℂ (s.coefficient b ∘ RiemannSphere.standardCharts.affineMap b) := by
  intro z
  have hm : RiemannSphere.standardCharts.affineMap b z ∈ (sphereLine k).domain b := by
    change RiemannSphere.standardCharts.affineMap b z ∈ ((sphereLine k).domain b : Set RiemannSphere)
    rw [sphereLine_domain_chart,TwoAffineCharts.parametrization_target]
    exact Set.mem_range_self z
  have hh := (s.holomorphic b).contMDiffAt ((sphereLine k).domain b |>.isOpen.mem_nhds hm)
  exact (hh.comp z ((RiemannSphere.standardCharts.affineMap_holomorphic b).of_le
    (by norm_num : (1 : ℕ∞ω) ≤ ω)).contMDiffAt).contDiffAt.differentiableAt (by norm_num)

private theorem sphereSection_polynomial (k : ℤ) (hk : -1 ≤ k)
    (s : LineSection (sphereLine k)) :
    ∃ p : Polynomial ℂ, PolynomialDegreeLE p k ∧
      ∀ z : ℂ, s.coefficient false z = p.eval z := by
  let F (z : ℂ) := s.coefficient false z
  let G (ξ : ℂ) := s.coefficient true (RiemannSphere.infinityParametrization ξ)
  have hF : Differentiable ℂ F := sphereSection_analytic k s false
  have hG : AnalyticAt ℂ G 0 := (sphereSection_analytic k s true).analyticAt 0
  have he : ∀ᶠ z in cocompact ℂ, F z = z^k * G z⁻¹ := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with z hz
    have hn : z ≠ 0 := norm_pos_iff.mp hz
    have hs := s.overlap false true (z : RiemannSphere) (OnePoint.coe_ne_infty z)
      (by simpa [sphereLine] using hn)
    simpa [F,G,sphereLine,sphereFiniteCoordinate,RiemannSphere.infinityParametrization,inv_ne_zero hn] using hs
  by_cases hn : k = -1
  · subst k
    have hzero := entire_zero_of_negative_infinity hF hG (by simpa only [zpow_neg_one] using he)
    exact ⟨0,Or.inl rfl,fun z => by simpa using hzero z⟩
  · have hnonneg : 0 ≤ k := by omega
    obtain ⟨p,hp,hval⟩ := entire_polynomial_of_infinity k.toNat hF hG
      (by simpa only [← zpow_natCast,Int.toNat_of_nonneg hnonneg] using he)
    exact ⟨p,Or.inr (by omega),hval⟩

/-- The difference of two sphere torsor sections is a unique polynomial of bounded degree. -/
theorem sphere_torsor_polynomial_freedom {ι : Type uI} (k : ℤ) (hk : -1 ≤ k)
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine k))
    (T : AffineLineTorsor L) (s t : TorsorSection T) :
    ∃! p : Polynomial ℂ, PolynomialDegreeLE p k ∧
      ∀ i (z : ℂ), (z : RiemannSphere) ∈ L.domain i →
        e.coefficient false i z * (t.coefficient i z-s.coefficient i z) = p.eval z := by
  obtain ⟨p,hp,hval⟩ := sphereSection_polynomial k hk (linePushforward e (torsorDifference s t))
  have he (i : ι) (z : ℂ) (hz : (z : RiemannSphere) ∈ L.domain i) :
      e.coefficient false i z*(t.coefficient i z-s.coefficient i z) = p.eval z := by
    rw [← hval z]
    exact (linePushforward_coefficient e (torsorDifference s t) false i z (OnePoint.coe_ne_infty z) hz).symm
  refine ⟨p,⟨hp,he⟩,?_⟩
  intro q hq
  apply Polynomial.funext
  intro z
  obtain ⟨i,hi⟩ := L.cover (z : RiemannSphere)
  exact (hq.2 i z hi).symm.trans (he i z hi)


private theorem sphere_eqOn_of_finite {U : Set RiemannSphere} (hU : IsOpen U)
    {f g : RiemannSphere → ℂ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : ∀ z : ℂ, (z : RiemannSphere) ∈ U → f z = g z) : EqOn f g U := by
  have hh : EqOn f g (U ∩ Set.range ((↑) : ℂ → RiemannSphere)) := by
    rintro x ⟨hx,z,rfl⟩
    exact he z hx
  exact hh.of_subset_closure hf hg Set.inter_subset_left
    (OnePoint.denseRange_coe.open_subset_closure_inter hU)

/-- Sphere torsor sections with homogeneous line of degree minus one are unique. -/
theorem sphere_torsor_negativeOne_unique {ι : Type uI}
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine (-1)))
    (T : AffineLineTorsor L) (s t : TorsorSection T) :
    ∀ i, EqOn (s.coefficient i) (t.coefficient i) (L.domain i) := by
  obtain ⟨p,⟨hp,he⟩,_⟩ := sphere_torsor_polynomial_freedom (-1) le_rfl L e T s t
  have hp0 : p = 0 := hp.elim id (fun hp => False.elim (by have := Int.natCast_nonneg p.natDegree; omega))
  subst p
  intro i
  apply sphere_eqOn_of_finite (L.domain i).isOpen (s.holomorphic i).continuousOn (t.holomorphic i).continuousOn
  intro z hz
  have h := he i z hz
  simp only [Polynomial.eval_zero] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (e.nonzero false i z (OnePoint.coe_ne_infty z) hz))).symm

private def lineIsoInverse {X : Type uX} [TopologicalSpace X] {a : Atlas ℂ X}
    {ι : Type uI} {κ : Type uJ} {L : LineTransition a ι} {M : LineTransition a κ}
    (e : LineIso L M) : LineIso M L where
  coefficient := fun i j x => (e.coefficient j i x)⁻¹
  holomorphic := by
    let := a.charts
    intro i j
    rw [Set.inter_comm]
    exact (e.holomorphic j i).inv₀ (fun x hx => e.nonzero j i x hx.1 hx.2)
  nonzero := fun i j x hi hj => inv_ne_zero (e.nonzero j i x hj hi)
  overlap := by
    intro i h j k x hi hh hj hk
    have hn := e.nonzero j i x hj hi
    have hn' := e.nonzero k h x hk hh
    have he := e.overlap j k i h x hj hk hi hh
    field_simp
    linear_combination -he

private def torsorAddSection {X : Type uX} [TopologicalSpace X] {a : Atlas ℂ X}
    {ι : Type uI} {L : LineTransition a ι} {T : AffineLineTorsor L}
    (s : TorsorSection T) (v : LineSection L) : TorsorSection T where
  coefficient := fun i x => s.coefficient i x+v.coefficient i x
  holomorphic := by
    let := a.charts
    exact fun i => (s.holomorphic i).add (v.holomorphic i)
  outside := by intro i x hx; rw [s.outside i x hx,v.outside i x hx,add_zero]
  overlap := by
    intro i j x hi hj
    rw [s.overlap i j x hi hj,v.overlap i j x hi hj]
    ring

private theorem torsorSection_eq_of_finite {ι : Type uI}
    {L : LineTransition sphereAtlas ι} {T : AffineLineTorsor L}
    (s t : TorsorSection T)
    (he : ∀ i (z : ℂ), (z : RiemannSphere) ∈ L.domain i → s.coefficient i z = t.coefficient i z) : s = t := by
  have hall (i : ι) : s.coefficient i = t.coefficient i := by
    funext x
    by_cases hx : x ∈ L.domain i
    · exact sphere_eqOn_of_finite (L.domain i).isOpen (s.holomorphic i).continuousOn
        (t.holomorphic i).continuousOn (he i) hx
    · rw [s.outside i x hx,t.outside i x hx]
  have hcoeff : s.coefficient = t.coefficient := funext hall
  cases s
  cases t
  cases hcoeff
  rfl

/-- Adding a polynomial section gives a unique translated torsor section. -/
theorem sphere_torsor_translate {ι : Type uI} (k : ℤ)
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine k))
    (T : AffineLineTorsor L) (s : TorsorSection T) (p : Polynomial ℂ)
    (hp : PolynomialDegreeLE p k) : ∃! t : TorsorSection T,
      ∀ i (z : ℂ), (z : RiemannSphere) ∈ L.domain i →
        e.coefficient false i z*(t.coefficient i z-s.coefficient i z)=p.eval z := by
  let v := linePushforward (lineIsoInverse e) (spherePolynomialSection k p hp)
  let t := torsorAddSection s v
  have ht (i : ι) (z : ℂ) (hz : (z : RiemannSphere) ∈ L.domain i) :
      e.coefficient false i z*(t.coefficient i z-s.coefficient i z)=p.eval z := by
    change e.coefficient false i z*(s.coefficient i z+v.coefficient i z-s.coefficient i z)=p.eval z
    rw [add_sub_cancel_left]
    rw [linePushforward_coefficient (lineIsoInverse e) _ i false z hz (OnePoint.coe_ne_infty z)]
    change e.coefficient false i z*((e.coefficient false i z)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ (e.nonzero false i z (OnePoint.coe_ne_infty z) hz),spherePolynomialSection_finite]
  refine ⟨t,ht,?_⟩
  intro t' ht'
  apply torsorSection_eq_of_finite t' t
  intro i z hz
  have he := (ht' i z hz).trans (ht i z hz).symm
  have hh := mul_left_cancel₀ (e.nonzero false i z (OnePoint.coe_ne_infty z) hz) he
  linear_combination hh


/-- The difference of two degree-zero sphere torsor sections is a unique constant. -/
theorem sphere_torsor_zero_constant {ι : Type uI}
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine 0))
    (T : AffineLineTorsor L) (s t : TorsorSection T) :
    ∃! c : ℂ, ∀ i x, x ∈ L.domain i → ∀ j, x ∈ (sphereLine 0).domain j →
      e.coefficient j i x * (t.coefficient i x-s.coefficient i x) = c := by
  obtain ⟨p,⟨hp,he⟩,_⟩ := sphere_torsor_polynomial_freedom 0 (by omega) L e T s t
  have hd : p.natDegree ≤ 0 := by rcases hp with rfl | hp <;> simp_all
  have hpC := Polynomial.eq_C_of_natDegree_le_zero hd
  have hc (i : ι) (x : RiemannSphere) (hi : x ∈ L.domain i)
      (j : Bool) (hj : x ∈ (sphereLine 0).domain j) :
      e.coefficient j i x*(t.coefficient i x-s.coefficient i x)=p.coeff 0 := by
    have hh := (e.holomorphic j i).mul
      (((t.holomorphic i).sub (s.holomorphic i)).mono Set.inter_subset_right)
    apply sphere_eqOn_of_finite ((sphereLine 0).domain j |>.isOpen.inter (L.domain i).isOpen)
      hh.continuousOn continuousOn_const (f := fun x => e.coefficient j i x*(t.coefficient i x-s.coefficient i x))
      (fun z hz => ?_) ⟨hj,hi⟩
    have hcoef := e.overlap j false i i z hz.1 (OnePoint.coe_ne_infty z) hz.2 hz.2
    rw [L.self i z hz.2,mul_one] at hcoef
    have hchange : (sphereLine 0).change j false z = 1 := by cases j <;> simp [sphereLine]
    rw [hchange,one_mul] at hcoef
    rw [hcoef,he i z hz.2,hpC,Polynomial.eval_C,Polynomial.coeff_C_zero]
  refine ⟨p.coeff 0,hc,?_⟩
  intro c hc'
  obtain ⟨i,hi⟩ := L.cover ((0 : ℂ) : RiemannSphere)
  exact (hc' i ((0 : ℂ) : RiemannSphere) hi false (OnePoint.coe_ne_infty 0)).symm.trans (hc i ((0 : ℂ) : RiemannSphere) hi false (OnePoint.coe_ne_infty 0))

/-- An additive cocycle on the plane has a solution vanishing to order one at infinity. -/
theorem planar_negativeOne_cousin {ι : Type uI} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    {h : ι → ι → ℂ → ℂ} (hh : ∀ i j, AnalyticOnNhd ℂ (h i j) (U i ∩ U j))
    (hc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → h i j z+h j k z=h i k z)
    (i₀ : ι) {R : ℝ} (hR : 0 < R) (hRU : (Metric.ball (0:ℂ) R)ᶜ ⊆ U i₀) :
    Nonempty (HolomorphicCousin.NegativeOneCocycleSolution U h i₀ R) :=
  HolomorphicCousin.exists_negativeOne_holomorphic_cocycle_solution hU hcover hh hc i₀ hR hRU

/-- An additive cocycle on the plane has a solution normalized to vanish at infinity. -/
theorem planar_normalized_cousin {ι : Type uI} {U : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, z ∈ U i)
    {h : ι → ι → ℂ → ℂ} (hh : ∀ i j, AnalyticOnNhd ℂ (h i j) (U i ∩ U j))
    (hc : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → h i j z+h j k z=h i k z)
    (i₀ : ι) {R : ℝ} (hR : 0 < R) (hRU : (Metric.ball (0:ℂ) R)ᶜ ⊆ U i₀) :
    Nonempty (HolomorphicCousin.NormalizedCocycleSolution U h i₀ R) :=
  HolomorphicCousin.exists_normalized_holomorphic_cocycle_solution hU hcover hh hc i₀ hR hRU

/-- A function on the Riemann sphere whose composite with an affine chart parametrization is
analytic at `z` is holomorphic at the image of `z`. -/
theorem sphere_at_of_affine (b : Bool) (z : ℂ) (f : RiemannSphere → ℂ)
    (hf : AnalyticAt ℂ (f ∘ RiemannSphere.standardCharts.affineMap b) z) :
    ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f
      (RiemannSphere.standardCharts.affineMap b z) := by
  let c := RiemannSphere.standardCharts.parametrization b
  have hm : c.symm ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℂ ℂ) 1 RiemannSphere :=
    IsManifold.subset_maximalAtlas (Set.mem_range_self b)
  have hz : z ∈ c.source := Set.mem_univ z
  have hi := contMDiffAt_of_mem_maximalAtlas hm (c.map_source hz)
  have hh : ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1
      (f ∘ RiemannSphere.standardCharts.affineMap b) (c.symm (c z)) := by
    rw [c.left_inv hz]
    exact hf.contDiffAt.contMDiffAt
  apply (hh.comp (c z) hi).congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds (c.map_source hz)] with x hx
  exact (congrArg f (c.right_inv hx)).symm

private theorem sphere_affine_analyticOn {U : Set RiemannSphere} (hU : IsOpen U)
    {f : RiemannSphere → ℂ} (hf : HolOn sphereAtlas.charts complexCharts f U) (b : Bool) :
    AnalyticOnNhd ℂ (f ∘ RiemannSphere.standardCharts.affineMap b)
      (RiemannSphere.standardCharts.affineMap b ⁻¹' U) := by
  apply (Complex.analyticOnNhd_iff_differentiableOn
    (hU.preimage (RiemannSphere.standardCharts.affineMap_holomorphic b).continuous)).mpr
  exact (hf.comp (RiemannSphere.standardCharts.affineMap_holomorphic b |>.of_le
    (by norm_num : (1 : ℕ∞ω) ≤ ω)).contMDiffOn (fun _ hz => hz)).contDiffOn.differentiableOn (by norm_num)

/-- A function on the Riemann sphere that agrees near infinity, in the coordinate `ξ = 1/z`, with a
function analytic at `0` (with the matching value at infinity) is holomorphic at infinity. -/
theorem sphere_at_infinity {f : RiemannSphere → ℂ} {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) (h0 : f OnePoint.infty = g 0)
    (he : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), f (RiemannSphere.infinityParametrization ξ) = g ξ) :
    ContMDiffAt (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) 1 f OnePoint.infty := by
  have he' : (f ∘ RiemannSphere.infinityParametrization) =ᶠ[𝓝 (0 : ℂ)] g := by
    rw [Filter.EventuallyEq,← nhdsNE_sup_pure 0, Filter.eventually_sup]
    exact ⟨he,by simpa using h0⟩
  have hh := sphere_at_of_affine true 0 f (hg.congr he'.symm)
  simpa only [TwoAffineCharts.affineMap,RiemannSphere.standardCharts,↓reduceIte,
    RiemannSphere.infinityParametrization_zero] using hh


/-- An affine line torsor on the sphere of degree at least minus one has a holomorphic section. -/
theorem sphere_torsor_exists {ι : Type uI} (k : ℤ) (hk : -1 ≤ k)
    (L : LineTransition sphereAtlas ι) (e : LineIso L (sphereLine k))
    (T : AffineLineTorsor L) : Nonempty (TorsorSection T) := by
  classical
  let U (i : ι) : Set ℂ := ((↑) : ℂ → RiemannSphere) ⁻¹' L.domain i
  let h (i j : ι) (z : ℂ) := e.coefficient false i z*T.shift i j z
  have hU (i : ι) : IsOpen (U i) := (L.domain i).isOpen.preimage OnePoint.continuous_coe
  have hcover (z : ℂ) : ∃ i, z ∈ U i := L.cover (z : RiemannSphere)
  have hef (i : ι) : AnalyticOnNhd ℂ (fun z : ℂ => e.coefficient false i z) (U i) := by
    intro z hz
    exact sphere_affine_analyticOn ((sphereLine k).domain false |>.isOpen.inter (L.domain i).isOpen)
      (e.holomorphic false i) false z ⟨OnePoint.coe_ne_infty z,hz⟩
  have htf (i j : ι) : AnalyticOnNhd ℂ (fun z : ℂ => T.shift i j z) (U i ∩ U j) :=
    sphere_affine_analyticOn ((L.domain i).isOpen.inter (L.domain j).isOpen) (T.holomorphic i j) false
  have eftrans (i j : ι) (z : ℂ) (hi : z ∈ U i) (hj : z ∈ U j) :
      e.coefficient false i z*L.change i j z = e.coefficient false j z := by
    simpa only [sphereLine,↓reduceIte,one_mul] using
      e.overlap false false i j z (OnePoint.coe_ne_infty z) (OnePoint.coe_ne_infty z) hi hj
  have hh (i j : ι) : AnalyticOnNhd ℂ (h i j) (U i ∩ U j) :=
    (hef i |>.mono Set.inter_subset_left).mul (htf i j)
  have hc (i j l : ι) (z : ℂ) (hi : z ∈ U i) (hj : z ∈ U j) (hl : z ∈ U l) :
      h i j z+h j l z=h i l z := by
    dsimp only [h]
    rw [← eftrans i j z hi hj]
    calc
      _ = e.coefficient false i z*(T.shift i j z+L.change i j z*T.shift j l z) := by ring
      _ = _ := congrArg (fun w => e.coefficient false i z*w) (T.cocycle i j l z hi hj hl)
  obtain ⟨i₀,hi₀⟩ := L.cover OnePoint.infty
  have hInfinity : U i₀ ∈ cocompact ℂ := by
    have ht : Tendsto ((↑) : ℂ → RiemannSphere) (cocompact ℂ) (𝓝 OnePoint.infty) := by
      simpa only [Filter.coclosedCompact_eq_cocompact] using (OnePoint.tendsto_coe_infty (X := ℂ))
    exact ht ((L.domain i₀).isOpen.mem_nhds hi₀)
  rw [← Metric.cobounded_eq_cocompact] at hInfinity
  obtain ⟨R₀,_,hR₀⟩ := (Metric.hasBasis_cobounded_compl_ball (0 : ℂ)).mem_iff.mp hInfinity
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRU : (Metric.ball (0 : ℂ) R)ᶜ ⊆ U i₀ := by
    intro z hz
    exact hR₀ (fun hn => hz (Metric.ball_subset_ball (le_max_left _ _) hn))
  obtain ⟨s⟩ := planar_negativeOne_cousin hU hcover hh hc i₀ hR hRU
  let q (i : ι) (z : ℂ) := s.localPart i z / e.coefficient false i z
  have hq (i : ι) : AnalyticOnNhd ℂ (q i) (U i) :=
    (s.local_analytic i).div (hef i) (fun z hz => e.nonzero false i z (OnePoint.coe_ne_infty z) hz)
  have hqover (i j : ι) (z : ℂ) (hi : z ∈ U i) (hj : z ∈ U j) :
      q i z = L.change i j z*q j z+T.shift i j z := by
    have hn := e.nonzero false i z (OnePoint.coe_ne_infty z) hi
    have hn' := e.nonzero false j z (OnePoint.coe_ne_infty z) hj
    have hs := s.equation i j z hi hj
    change s.localPart i z-s.localPart j z=e.coefficient false i z*T.shift i j z at hs
    have ht := eftrans i j z hi hj
    dsimp only [q]
    field_simp
    linear_combination e.coefficient false j z*hs - s.localPart j z*ht
  let m := (k+1).toNat
  have hm : (m : ℤ) = k+1 := Int.toNat_of_nonneg (by omega)
  let d (ξ : ℂ) := ξ^m*s.infinityPart ξ /
    e.coefficient true i₀ (RiemannSphere.infinityParametrization ξ)
  have hzchart : RiemannSphere.standardCharts.affineMap true (0 : ℂ) = OnePoint.infty :=
    RiemannSphere.infinityParametrization_zero
  have hd : AnalyticAt ℂ d 0 := by
    apply ((analyticAt_id.pow m).mul (s.infinity_analytic 0 (Metric.mem_ball_self (inv_pos.mpr hR)))).div
    · exact sphere_affine_analyticOn ((sphereLine k).domain true |>.isOpen.inter (L.domain i₀).isOpen)
        (e.holomorphic true i₀) true 0 ⟨by simp [hzchart,sphereLine],by
          change RiemannSphere.standardCharts.affineMap true 0 ∈ L.domain i₀
          rw [hzchart]
          exact hi₀⟩
    · simpa only [RiemannSphere.infinityParametrization_zero] using
        e.nonzero true i₀ OnePoint.infty (by simp [sphereLine]) hi₀
  have hqd (z : ℂ) (hz : R < ‖z‖) : q i₀ z = d z⁻¹ := by
    have hn : z ≠ 0 := norm_pos_iff.mp (hR.trans hz)
    have hi : z ∈ U i₀ := hRU (by simpa using (not_lt.mpr hz.le))
    have ht := e.overlap false true i₀ i₀ z (OnePoint.coe_ne_infty z)
      (by simpa [sphereLine] using hn) hi hi
    rw [L.self i₀ z hi,mul_one] at ht
    change e.coefficient false i₀ z=z^k*e.coefficient true i₀ z at ht
    dsimp only [q,d]
    rw [s.atInfinity z hz,ht,RiemannSphere.infinityParametrization_of_ne (inv_ne_zero hn),inv_inv]
    rw [← zpow_natCast,hm,zpow_add₀ (inv_ne_zero hn),zpow_one,inv_zpow]
    ring
  let g (i : ι) (ξ : ℂ) := L.change i i₀ (RiemannSphere.infinityParametrization ξ)*d ξ+
    T.shift i i₀ (RiemannSphere.infinityParametrization ξ)
  have hg (i : ι) (hi : OnePoint.infty ∈ L.domain i) : AnalyticAt ℂ (g i) 0 := by
    have hL := sphere_affine_analyticOn ((L.domain i).isOpen.inter (L.domain i₀).isOpen)
      (L.holomorphic i i₀) true 0 (by
        change RiemannSphere.standardCharts.affineMap true 0 ∈ L.domain i ∧
          RiemannSphere.standardCharts.affineMap true 0 ∈ L.domain i₀
        rw [hzchart]
        exact ⟨hi,hi₀⟩)
    have hT := sphere_affine_analyticOn ((L.domain i).isOpen.inter (L.domain i₀).isOpen)
      (T.holomorphic i i₀) true 0 (by
        change RiemannSphere.standardCharts.affineMap true 0 ∈ L.domain i ∧
          RiemannSphere.standardCharts.affineMap true 0 ∈ L.domain i₀
        rw [hzchart]
        exact ⟨hi,hi₀⟩)
    exact (hL.mul hd).add hT
  let c (i : ι) (x : RiemannSphere) := if x ∈ L.domain i then x.elim (g i 0) (q i) else 0
  have hcfin (i : ι) (z : ℂ) (hz : z ∈ U i) : c i z = q i z := if_pos hz
  have hchol (i : ι) : HolOn sphereAtlas.charts complexCharts (c i) (L.domain i) := by
    intro x hx
    by_cases hxInfinity : x = OnePoint.infty
    · subst x
      apply ContMDiffAt.contMDiffWithinAt
      apply sphere_at_infinity (hg i hx) (if_pos hx)
      have hni : ∀ᶠ ξ in 𝓝[≠] (0 : ℂ), RiemannSphere.infinityParametrization ξ ∈ L.domain i :=
        mem_nhdsWithin_of_mem_nhds ((RiemannSphere.infinityParametrization_continuous.continuousAt).preimage_mem_nhds
          (by simpa using (L.domain i).isOpen.mem_nhds hx))
      have hinv : Tendsto (fun ξ : ℂ => ξ⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
        simpa only [Metric.cobounded_eq_cocompact] using (Filter.tendsto_inv₀_nhdsNE_zero (α := ℂ))
      have hlarge := (tendsto_norm_cocompact_atTop.comp hinv).eventually_gt_atTop R
      filter_upwards [self_mem_nhdsWithin,hni,hlarge] with ξ hξ hi hξR
      have hξ : ξ ≠ 0 := hξ
      rw [RiemannSphere.infinityParametrization_of_ne hξ] at hi ⊢
      rw [hcfin i ξ⁻¹ hi,hqover i i₀ ξ⁻¹ hi (hRU (by simpa using (not_lt.mpr hξR.le))),hqd ξ⁻¹ hξR,inv_inv]
      simp only [g,RiemannSphere.infinityParametrization_of_ne hξ]
    · obtain ⟨z,rfl⟩ := OnePoint.ne_infty_iff_exists.mp hxInfinity
      apply ContMDiffAt.contMDiffWithinAt
      apply sphere_at_of_affine false z (c i)
      apply (hq i z hx).congr
      filter_upwards [(hU i).mem_nhds hx] with w hw
      exact (hcfin i w hw).symm
  refine ⟨⟨c,hchol,?_,?_⟩⟩
  · intro i x hx
    exact if_neg hx
  · intro i j x hi hj
    have hh := ((L.holomorphic i j).mul ((hchol j).mono Set.inter_subset_right)).add (T.holomorphic i j)
    apply sphere_eqOn_of_finite ((L.domain i).isOpen.inter (L.domain j).isOpen)
      ((hchol i).mono Set.inter_subset_left).continuousOn hh.continuousOn (fun z hz => ?_) ⟨hi,hj⟩
    change c i z = L.change i j z*c j z+T.shift i j z
    rw [hcfin i z hz.1,hcfin j z hz.2]
    exact hqover i j z hz.1 hz.2

end ComplexGeometry
end
