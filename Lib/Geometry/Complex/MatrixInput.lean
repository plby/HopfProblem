/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Surface.PeriodProjection
import Lib.Geometry.Complex.TorsorSection
import Lib.Geometry.Complex.FlatBundle
import Lib.Geometry.Complex.AffineDifferential
import Lib.Geometry.Complex.PeriodPlane.Alternating

/-!
# Equivalent matrix input and naturality

A holomorphic period family can be given by local holomorphic families of complex-linear maps
`W → F` which are bijective on the real form and have the same kernels on overlaps
(`QuotientMatrixInput`, `ofQuotientMatrices`): the planes are the kernels
(`ofQuotientMatrices_kernel`). The complex structure of the vector family depends only on the
planes (`period_choice_independent`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section Kernel
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (R : RealForm V W)

omit fdV fdW fdF in
/-- The kernel of a complex-linear map which is bijective on the real form is transverse to its
conjugate. -/
theorem ker_transverse (M : W →L[ℂ] F) (hM : Function.Bijective (fun v : V => M (R.embed v))) :
    IsCompl (M.toLinearMap.ker) (conjugate R M.toLinearMap.ker) := by
  have hc : ∀ x : W, M (R.conjMap x) = M (R.embed (R.re x)) - Complex.I • M (R.embed (R.im x)) :=
    fun x => by rw [RealForm.conjMap_apply, map_sub, map_smul]
  have hd : ∀ x : W, M x = M (R.embed (R.re x)) + Complex.I • M (R.embed (R.im x)) := fun x => by
    conv_lhs => rw [← R.decompose x]
    rw [map_add, map_smul]
  have hinj : ∀ v, M (R.embed v) = 0 → v = 0 := fun v hv =>
    hM.1 (show M (R.embed v) = M (R.embed 0) by rw [hv, map_zero, map_zero])
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    have h1' : M x = 0 := h1
    have h2' : M (R.conjMap x) = 0 := h2
    rw [hd] at h1'
    rw [hc] at h2'
    have hre : M (R.embed (R.re x)) = 0 := by
      have : (2 : ℂ) • M (R.embed (R.re x)) = 0 := by
        rw [two_smul]
        calc M (R.embed (R.re x)) + M (R.embed (R.re x))
            = (M (R.embed (R.re x)) + Complex.I • M (R.embed (R.im x))) +
              (M (R.embed (R.re x)) - Complex.I • M (R.embed (R.im x))) := by abel
          _ = 0 := by rw [h1', h2', add_zero]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have him : M (R.embed (R.im x)) = 0 := by
      rw [hre, zero_add, smul_eq_zero] at h1'
      exact h1'.resolve_left Complex.I_ne_zero
    rw [← R.decompose x, hinj _ hre, hinj _ him, map_zero, smul_zero, add_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    obtain ⟨a, ha⟩ := hM.2 ((1 / 2 : ℂ) • M x)
    obtain ⟨b, hb⟩ := hM.2 ((-(Complex.I / 2)) • M x)
    have ha' : M (R.embed a) = (1 / 2 : ℂ) • M x := ha
    have hb' : M (R.embed b) = (-(Complex.I / 2)) • M x := hb
    have hII : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    let q : W := R.embed a + Complex.I • R.embed b
    refine Submodule.mem_sup.2 ⟨x - q, ?_, q, ?_, sub_add_cancel x q⟩
    · show M (x - q) = 0
      rw [map_sub, map_add, map_smul, ha', hb', smul_smul, hII, sub_add_eq_sub_sub,
        sub_sub, ← add_smul]
      norm_num
    · show M (R.conjMap q) = 0
      rw [map_add, R.conjMap_embed, R.conjMap_I_smul, R.conjMap_embed, map_add, map_smul, ha',
        hb', smul_smul, neg_mul, hII, neg_smul, ← sub_eq_add_neg, sub_self]

/-- The kernel of a complex-linear map which is bijective on the real form has the dimension of
the target. -/
theorem ker_finrank (M : W →L[ℂ] F) (hM : Function.Bijective (fun v : V => M (R.embed v))) :
    Module.finrank ℂ (M.toLinearMap.ker) = Module.finrank ℂ F := by
  have h₁ := plane_half_dimension R (M.toLinearMap.ker) (ker_transverse R M hM)
  let φ : V →ₗ[ℝ] F := (M.toLinearMap.restrictScalars ℝ).comp R.embed.toLinearMap
  have h₂ := (LinearEquiv.ofBijective φ hM).finrank_eq
  have h₃ := finrank_real_of_complex F
  omega

end Kernel

section Frames
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B)
include fdE fdW fdF

/-- A holomorphic family of surjections on an open set has, near each point, a holomorphic
family of injective frames of its kernels. -/
theorem kernel_localFrame (L : B → (W →L[ℂ] F)) (D : Set B) (hD : IsOpen D)
    (hL : HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L D)
    (hs : ∀ b ∈ D, Function.Surjective (L b))
    (hrank : ∀ b ∈ D, Module.finrank ℂ (LinearMap.ker (L b).toLinearMap) = Module.finrank ℂ F)
    (b₀ : B) (hb₀ : b₀ ∈ D) :
    ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧ (U : Set B) ⊆ D ∧ ∃ M : B → (F →L[ℂ] W),
      HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] W) (F →L[ℂ] W)) M U ∧
      ∀ z ∈ U, Function.Injective (M z) ∧ (M z).toLinearMap.range = (L z).toLinearMap.ker := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _i := a.charts
  have hL' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L D := hL
  obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (L b₀).toLinearMap
    (LinearMap.range_eq_top.2 (hs b₀ hb₀))
  let ι : F →L[ℂ] W := LinearMap.toContinuousLinearMap ι₀
  have hι : ∀ f, L b₀ (ι f) = f := fun f => LinearMap.congr_fun hι₀ f
  let φ : F ≃ₗ[ℂ] LinearMap.ker (L b₀).toLinearMap :=
    LinearEquiv.ofFinrankEq (R := ℂ) F (LinearMap.ker (L b₀).toLinearMap) (hrank b₀ hb₀).symm
  let j : F →L[ℂ] W :=
    LinearMap.toContinuousLinearMap ((LinearMap.ker (L b₀).toLinearMap).subtype ∘ₗ φ.toLinearMap)
  have hj_mem : ∀ f, L b₀ (j f) = 0 := fun f => LinearMap.mem_ker.1 (φ f).2
  have hj_inj : Function.Injective j := fun f f' h => φ.injective (Subtype.ext h)
  have hj_range : ∀ w, L b₀ w = 0 → ∃ f, j f = w := fun w hw =>
    ⟨φ.symm ⟨w, LinearMap.mem_ker.2 hw⟩, by
      show ((φ (φ.symm ⟨w, LinearMap.mem_ker.2 hw⟩)) : W) = w
      rw [LinearEquiv.apply_symm_apply]⟩
  let U : Set B := D ∩ {z | IsUnit ((L z).comp ι)}
  have hU : IsOpen U :=
    ContinuousOn.isOpen_inter_preimage (f := fun z => (L z).comp ι)
      (t := {T : F →L[ℂ] F | IsUnit T})
      (hL'.continuousOn.clm_comp continuousOn_const) hD Units.isOpen
  have hb₀U : b₀ ∈ U := by
    refine ⟨hb₀, ?_⟩
    show IsUnit ((L b₀).comp ι)
    rw [show (L b₀).comp ι = 1 from ContinuousLinearMap.ext hι]
    exact isUnit_one
  let M : B → (F →L[ℂ] W) := fun z =>
    (ContinuousLinearMap.id ℂ W - ι.comp ((Ring.inverse ((L z).comp ι)).comp (L z))).comp j
  have hM : ∀ z f, M z f = j f - ι (Ring.inverse ((L z).comp ι) (L z (j f))) := fun z f => rfl
  refine ⟨⟨U, hU⟩, hb₀U, inter_subset_left, M, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
        (fun z => Ring.inverse ((L z).comp ι)) U :=
      holOn_ringInverse a hU ((hL'.mono inter_subset_left).clm_comp contMDiffOn_const)
        fun z hz => hz.2
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M U
    exact (contMDiffOn_const.sub ((contMDiffOn_const (c := ι)).clm_comp
      (hinv.clm_comp (hL'.mono inter_subset_left)))).clm_comp contMDiffOn_const
  · intro f f' hff'
    have h₁ : j f - j f' = ι (Ring.inverse ((L z).comp ι) (L z (j f)) -
        Ring.inverse ((L z).comp ι) (L z (j f'))) := by
      rw [map_sub]
      have h := hff'
      rw [hM, hM, sub_eq_sub_iff_sub_eq_sub] at h
      exact h
    have h₂ : L b₀ (j f - j f') = 0 := by rw [map_sub, hj_mem, hj_mem, sub_self]
    rw [h₁, hι] at h₂
    have h₃ : j f = j f' := by rw [← sub_eq_zero, h₁, h₂, map_zero]
    exact hj_inj h₃
  · have hz' : IsUnit ((L z).comp ι) := hz.2
    ext w
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨f, rfl⟩
      show L z (j f - ι (Ring.inverse ((L z).comp ι) (L z (j f)))) = 0
      rw [map_sub, ← ContinuousLinearMap.comp_apply (L z) ι, comp_ringInverse_apply hz', sub_self]
    · intro hw
      have hw' : L z w = 0 := hw
      obtain ⟨f, hf⟩ := hj_range (w - ι (L b₀ w)) (by rw [map_sub, hι, sub_self])
      refine ⟨f, ?_⟩
      show j f - ι (Ring.inverse ((L z).comp ι) (L z (j f))) = w
      rw [hf]
      have h : Ring.inverse ((L z).comp ι) (L z (w - ι (L b₀ w))) = -(L b₀ w) := by
        rw [map_sub, hw', zero_sub, map_neg, ← ContinuousLinearMap.comp_apply (L z) ι,
          ringInverse_comp_apply hz']
      rw [h, map_neg, sub_neg_eq_add, sub_add_cancel]

end Frames

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B) (R : RealForm V W)
include fdE fdV fdW fdF

/-- Local holomorphic families of complex-linear maps `W → F`, bijective on the real form, with
the same kernels on overlaps. -/
structure QuotientMatrixInput where
  Index : Type u
  domain : Index → TopologicalSpace.Opens B
  cover : ∀ b, ∃ i, b ∈ domain i
  matrix : Index → B → (W →L[ℂ] F)
  holomorphic : ∀ i, HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F))
    (matrix i) (domain i)
  real_bijective : ∀ i b, b ∈ domain i → Function.Bijective (fun v : V => matrix i b (R.embed v))
  same_kernel : ∀ i j b, b ∈ domain i → b ∈ domain j →
    (matrix i b).toLinearMap.ker = (matrix j b).toLinearMap.ker

/-- The holomorphic period family whose planes are the kernels of matrix input. -/
def ofQuotientMatrices (D : QuotientMatrixInput (F := F) a R)
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] : HolomorphicPeriodFamily F a R where
  plane b := (D.matrix (D.cover b).choose b).toLinearMap.ker
  transverse b := ker_transverse R _ (D.real_bijective _ b (D.cover b).choose_spec)
  rank b := ker_finrank R _ (D.real_bijective _ b (D.cover b).choose_spec)
  localFrame b := by
    let i := (D.cover b).choose
    have hb : b ∈ D.domain i := (D.cover b).choose_spec
    have hs : ∀ z ∈ (D.domain i : Set B), Function.Surjective (D.matrix i z) := fun z hz f => by
      obtain ⟨v, hv⟩ := (D.real_bijective i z hz).2 f
      exact ⟨R.embed v, hv⟩
    obtain ⟨U, hbU, hUD, M, hM, hMU⟩ := kernel_localFrame a (D.matrix i) (D.domain i)
      (D.domain i).isOpen (D.holomorphic i) hs
      (fun z hz => ker_finrank R _ (D.real_bijective i z hz)) b hb
    refine ⟨U, hbU, M, hM, fun z hz => ⟨(hMU z hz).1, ?_⟩⟩
    rw [(hMU z hz).2]
    exact D.same_kernel _ _ z (hUD hz) (D.cover z).choose_spec

theorem ofQuotientMatrices_kernel (D : QuotientMatrixInput (F := F) a R) (i : D.Index)
    (b : B) (hb : b ∈ D.domain i) :
    (ofQuotientMatrices a R D).plane b = (D.matrix i b).toLinearMap.ker :=
  D.same_kernel _ _ b (D.cover b).choose_spec hb

/-- The fibre complex structure depends only on the plane. -/
theorem fibreAtlas_id_hol (P P' : HolomorphicPeriodFamily F a R) (b : B)
    (h : P.plane b = P'.plane b) : Hol (fibreAtlas P b).charts (fibreAtlas P' b).charts id := by
  let φ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let φ' := frameRealEquiv P' (frameAt P' b) b (mem_frameAt_domain P' b)
  let L : F →L[ℝ] F := φ'.toContinuousLinearMap.comp φ.symm.toContinuousLinearMap
  have hJ : fibreJ P b = fibreJ P' b := by
    have hsub : (⟨P.plane b, P.transverse b⟩ : {Q : Submodule ℂ W // IsCompl Q (conjugate R Q)}) =
        ⟨P'.plane b, P'.transverse b⟩ := Subtype.ext h
    unfold fibreJ
    rw [hsub]
  have hLI : ∀ w, L (Complex.I • w) = Complex.I • L w := by
    intro w
    obtain ⟨v, rfl⟩ := φ.surjective w
    have h1 : Complex.I • φ v = φ (fibreJ P b v) := by
      rw [frameRealEquiv_apply, frameRealEquiv_apply,
        QuotientFrame.matrix_embed_fibreJ _ (mem_frameAt_domain P b)]
    show φ' (φ.symm (Complex.I • φ v)) = Complex.I • φ' (φ.symm (φ v))
    rw [h1, φ.symm_apply_apply, φ.symm_apply_apply, hJ, frameRealEquiv_apply,
      frameRealEquiv_apply, QuotientFrame.matrix_embed_fibreJ _ (mem_frameAt_domain P' b)]
  have hc : ContDiffOn ℂ 1 L univ := contDiffOn_complex_of_real isOpen_univ
    L.contDiff.contDiffOn (fun x _ w => by rw [L.fderiv]; exact hLI w)
  intro x
  refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts V _
    (fibreAtlas P' b).charts 1 id x continuousAt_id ?_
  have heq : ((@chartAt F _ V _ (fibreAtlas P' b).charts (id x)) ∘ id ∘
      (@chartAt F _ V _ (fibreAtlas P b).charts x).symm) = L := by
    funext w
    rfl
  rw [heq]
  exact hc.contDiffAt Filter.univ_mem

theorem period_choice_independent (P P' : HolomorphicPeriodFamily F a R)
    (h : ∀ b, P.plane b = P'.plane b) :
    Hol (vectorAtlas P).charts (vectorAtlas P').charts id ∧
    Hol (vectorAtlas P').charts (vectorAtlas P).charts id := by
  have hf : ∀ b, Hol (fibreAtlas P b).charts (vectorAtlas P').charts (fun x => (b,x)) := fun b =>
    holComp (fibreAtlas P b).charts (fibreAtlas P' b).charts (vectorAtlas P').charts
      ((vector_sections_fibres P').2 b) (fibreAtlas_id_hol a R P P' b (h b))
  obtain ⟨h1, h2⟩ := vectorAtlas_unique P (vectorAtlas P') (vectorAtlas_real_compatible P')
    (vector_projection P').1 hf (vector_sections_fibres P').1
  exact ⟨h2, h1⟩

end

end ComplexGeometry

end
