/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.PeriodFrame

/-!
# Unused declarations of `Lib.Geometry.Complex.PeriodFrame`

Moved here verbatim from `Lib/Geometry/Complex/PeriodFrame.lean`: membership in the holomorphic
groupoid of a model space (`ComplexManifold.mem_contDiffGroupoid_iff` states the same for all
orders) and the dimension of the ambient space of a period family.

The holomorphic period families were first defined by local holomorphic injective frames
`F → W` (field `localFrame`); they are now defined by local quotient matrices `W → F` (field
`localQuotient`). The source text that used the old field — the structure itself, the existence
of a quotient frame with a right inverse (`quotientFrame_exists`), the old choice `frameAt`, and
the old proof of `kernel_holomorphic` through a local frame of the kernels — is kept verbatim
below as text, since it does not elaborate against the new structure.
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B]
  [IsManifold 𝓘(ℂ, E) 1 B]

/-- Membership in the holomorphic groupoid of a model space. -/
theorem mem_contDiffGroupoid_iff_contDiffOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {e : OpenPartialHomeomorph X X} :
    e ∈ contDiffGroupoid 1 𝓘(ℂ, X) ↔ ContDiffOn ℂ 1 e e.source ∧ ContDiffOn ℂ 1 e.symm e.target := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simp [contDiffPregroupoid]

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B) (R : RealForm V W)
include fdE fdV fdW fdF
variable {F a R}
variable (P : HolomorphicPeriodFamily F a R)

/-- The ambient space of a period family has twice the dimension of the fibre model. -/
theorem HolomorphicPeriodFamily.finrank_eq (P : HolomorphicPeriodFamily F a R) (b : B) :
    Module.finrank ℂ W = 2 * Module.finrank ℂ F := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq (P.plane b) (conjugate R (P.plane b))
  rw [(P.transverse b).sup_eq_top, (P.transverse b).inf_eq_bot, finrank_top, finrank_bot,
    add_zero] at h₁
  have h₂ := plane_half_dimension R (P.plane b) (P.transverse b)
  have h₃ := plane_half_dimension R (conjugate R (P.plane b))
    (by rw [conjugate_conjugate]; exact (P.transverse b).symm)
  rw [P.rank b] at h₂
  rw [h₁, P.rank b]
  omega

end

end ComplexGeometry

end

/-
The structure `ComplexGeometry.HolomorphicPeriodFamily` with its old last field (in the section with variables `B E V W F a R` and `include fdE fdV fdW fdF`):

/-- A holomorphic family of period planes of rank `dim F` over `B`: locally the images of
holomorphic injective frames `F → W`. -/
structure HolomorphicPeriodFamily where
  plane : B → Submodule ℂ W
  transverse : ∀ b, IsCompl (plane b) (conjugate R (plane b))
  rank : ∀ b, Module.finrank ℂ (plane b) = Module.finrank ℂ F
  localFrame : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ M : B → (F →L[ℂ] W),
      HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] W) (F →L[ℂ] W)) M U ∧
      ∀ z ∈ U, Function.Injective (M z) ∧ (M z).toLinearMap.range = plane z
-/

/-
`ComplexGeometry.quotientFrame_exists` (in the section of `frameAt`, with `variable (P : HolomorphicPeriodFamily F a R)`):

theorem quotientFrame_exists (b : B) :
    ∃ Q : QuotientFrame P, b ∈ Q.domain ∧ ∃ s : F →L[ℂ] W,
      ∀ z ∈ Q.domain, (Q.matrix z).comp s = ContinuousLinearMap.id ℂ F := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨U, hbU, M, hM, hMU⟩ := P.localFrame b
  let _i := a.charts
  have hM' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M U := hM
  -- a left inverse `π` of the frame at `b`
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective (M b).toLinearMap
    (LinearMap.ker_eq_bot.2 (hMU b hbU).1)
  let π : W →L[ℂ] F := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ f, π (M b f) = f := fun f => LinearMap.congr_fun hπ₀ f
  -- the kernel of `π` is a complement of the plane at `b`, identified with `F`
  have hπs : Function.Surjective π := fun f => ⟨M b f, hπ f⟩
  have hK : Module.finrank ℂ (LinearMap.ker π.toLinearMap) = Module.finrank ℂ F := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (π : W →ₗ[ℂ] F)
    rw [LinearMap.range_eq_top.2 hπs, finrank_top, P.finrank_eq b] at h₁
    omega
  let φ : LinearMap.ker π.toLinearMap ≃ₗ[ℂ] F :=
    LinearEquiv.ofFinrankEq (R := ℂ) (LinearMap.ker π.toLinearMap) F hK
  let Φ : W →L[ℂ] F := LinearMap.toContinuousLinearMap
    (φ.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.ker π.toLinearMap)
      (LinearMap.id - (M b).toLinearMap ∘ₗ π.toLinearMap)
      (fun w => by simp [LinearMap.mem_ker, hπ]))
  have hΦk : ∀ k : LinearMap.ker π.toLinearMap, Φ k = φ k := by
    intro k
    have hk : π k = 0 := LinearMap.mem_ker.1 k.2
    show φ (LinearMap.codRestrict (LinearMap.ker π.toLinearMap)
      ((LinearMap.id : W →ₗ[ℂ] W) - (M b).toLinearMap ∘ₗ π.toLinearMap) _ k) = φ k
    congr 1
    ext
    simp [hk]
  -- the normalized frame, the quotient matrix and its domain
  let N : B → (F →L[ℂ] W) := fun z => (M z).comp (Ring.inverse (π.comp (M z)))
  let L : B → (W →L[ℂ] F) := fun z => Φ.comp (ContinuousLinearMap.id ℂ W - (N z).comp π)
  let D : Set B := (U : Set B) ∩ {z | IsUnit (π.comp (M z))}
  have hD : IsOpen D :=
    ContinuousOn.isOpen_inter_preimage (f := fun z => π.comp (M z))
      (t := {T : F →L[ℂ] F | IsUnit T}) (continuousOn_const.clm_comp hM'.continuousOn) U.2
      Units.isOpen
  have hbD : b ∈ D := by
    refine ⟨hbU, ?_⟩
    show IsUnit (π.comp (M b))
    rw [show π.comp (M b) = 1 from ContinuousLinearMap.ext hπ]
    exact isUnit_one
  have hπN : ∀ z ∈ D, ∀ f, π (N z f) = f := fun z hz f => by
    show π ((M z) (Ring.inverse (π ∘SL M z) f)) = f
    rw [← ContinuousLinearMap.comp_apply π (M z), comp_ringInverse_apply hz.2]
  have hker_mem : ∀ z ∈ D, ∀ w, w - N z (π w) ∈ LinearMap.ker π.toLinearMap := fun z hz w => by
    rw [LinearMap.mem_ker, map_sub]
    show π w - π (N z (π w)) = 0
    rw [hπN z hz, sub_self]
  have hL_eq : ∀ z (hz : z ∈ D), ∀ w, L z w = φ ⟨w - N z (π w), hker_mem z hz w⟩ :=
    fun z hz w => hΦk ⟨_, hker_mem z hz w⟩
  have hL_zero : ∀ z ∈ D, ∀ w, L z w = 0 ↔ w = N z (π w) := fun z hz w => by
    rw [hL_eq z hz, map_eq_zero_iff φ φ.injective, Submodule.mk_eq_zero, sub_eq_zero]
  have hplane : ∀ z ∈ D, ∀ w, w ∈ P.plane z ↔ w = N z (π w) := fun z hz w => by
    rw [← (hMU z hz.1).2, LinearMap.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      show M z f = M z (Ring.inverse (π ∘SL M z) (π (M z f)))
      rw [← ContinuousLinearMap.comp_apply π (M z), ringInverse_comp_apply hz.2]
    · intro h
      exact ⟨Ring.inverse (π ∘SL M z) (π w), h.symm⟩
  -- the right inverse through the complement
  let s : F →L[ℂ] W :=
    LinearMap.toContinuousLinearMap ((LinearMap.ker π.toLinearMap).subtype ∘ₗ φ.symm.toLinearMap)
  have hs_mem : ∀ f, π (s f) = 0 := fun f => LinearMap.mem_ker.1 (φ.symm f).2
  have hLs : ∀ z ∈ D, ∀ f, L z (s f) = f := fun z hz f => by
    rw [hL_eq z hz]
    have h : (⟨s f - N z (π (s f)), hker_mem z hz (s f)⟩ : LinearMap.ker π.toLinearMap) = φ.symm f := by
      ext
      simp only [hs_mem, map_zero, sub_zero]
      rfl
    rw [h, LinearEquiv.apply_symm_apply]
  -- holomorphy of the quotient matrix
  have hL : HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L D := by
    have hM'' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M D := hM'.mono inter_subset_left
    have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
        (fun z => Ring.inverse (π.comp (M z))) D :=
      holOn_ringInverse a hD (contMDiffOn_const.clm_comp hM'') (fun z hz => hz.2)
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L D
    exact contMDiffOn_const.clm_comp
      (contMDiffOn_const.sub ((hM''.clm_comp hinv).clm_comp contMDiffOn_const))
  refine ⟨⟨⟨D, hD⟩, L, hL, fun z hz f => ⟨s f, hLs z hz f⟩, fun z hz => ?_⟩, hbD, s,
    fun z hz => ContinuousLinearMap.ext (hLs z hz)⟩
  ext w
  rw [LinearMap.mem_ker, hplane z hz]
  exact hL_zero z hz w
-/

/-
The old `ComplexGeometry.frameAt` and `ComplexGeometry.mem_frameAt_domain` (same section):

/-- A quotient frame around a point of the base. -/
def frameAt (b : B) : QuotientFrame P := Classical.choose (quotientFrame_exists P b)

theorem mem_frameAt_domain (b : B) : b ∈ (frameAt P b).domain :=
  (Classical.choose_spec (quotientFrame_exists P b)).1
-/

/-
The old statement and proof of `ComplexGeometry.kernel_holomorphic` (section with variables `B E V W F`, `{a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)`):

theorem kernel_holomorphic (L : B → (W →L[ℂ] F))
    (hL : Hol a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L)
    (hs : ∀ b, Function.Surjective (L b))
    (ht : ∀ b, IsCompl (L b).toLinearMap.ker (conjugate R (L b).toLinearMap.ker))
    (hd : Module.finrank ℂ W = 2 * Module.finrank ℂ F) :
    ∃ P : HolomorphicPeriodFamily F a R, ∀ b, P.plane b = (L b).toLinearMap.ker := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _i := a.charts
  have hL' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L := hL
  have hrank : ∀ b, Module.finrank ℂ (LinearMap.ker (L b).toLinearMap) = Module.finrank ℂ F := by
    intro b
    have h₁ := LinearMap.finrank_range_add_finrank_ker (L b).toLinearMap
    rw [LinearMap.range_eq_top.2 (hs b), finrank_top, hd] at h₁
    omega
  refine ⟨⟨fun b => (L b).toLinearMap.ker, ht, hrank, fun b₀ => ?_⟩, fun b => rfl⟩
  -- a right inverse `ι` of `L b₀` and a frame `j` of its kernel
  obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (L b₀).toLinearMap
    (LinearMap.range_eq_top.2 (hs b₀))
  let ι : F →L[ℂ] W := LinearMap.toContinuousLinearMap ι₀
  have hι : ∀ f, L b₀ (ι f) = f := fun f => LinearMap.congr_fun hι₀ f
  let φ : F ≃ₗ[ℂ] LinearMap.ker (L b₀).toLinearMap :=
    LinearEquiv.ofFinrankEq (R := ℂ) F (LinearMap.ker (L b₀).toLinearMap) (hrank b₀).symm
  let j : F →L[ℂ] W :=
    LinearMap.toContinuousLinearMap ((LinearMap.ker (L b₀).toLinearMap).subtype ∘ₗ φ.toLinearMap)
  have hj_mem : ∀ f, L b₀ (j f) = 0 := fun f => LinearMap.mem_ker.1 (φ f).2
  have hj_inj : Function.Injective j := fun f f' h => φ.injective (Subtype.ext h)
  have hj_range : ∀ w, L b₀ w = 0 → ∃ f, j f = w := fun w hw =>
    ⟨φ.symm ⟨w, LinearMap.mem_ker.2 hw⟩, by
      show ((φ (φ.symm ⟨w, LinearMap.mem_ker.2 hw⟩)) : W) = w
      rw [LinearEquiv.apply_symm_apply]⟩
  -- the open set where `L_z ∘ ι` stays invertible, and the frame of the kernels there
  let U : Set B := {z | IsUnit ((L z).comp ι)}
  have hU : IsOpen U := by
    have h : Continuous fun z => (L z).comp ι := hL'.continuous.clm_comp continuous_const
    exact h.isOpen_preimage _ Units.isOpen
  have hb₀U : b₀ ∈ U := by
    show IsUnit ((L b₀).comp ι)
    rw [show (L b₀).comp ι = 1 from ContinuousLinearMap.ext hι]
    exact isUnit_one
  let M : B → (F →L[ℂ] W) := fun z =>
    (ContinuousLinearMap.id ℂ W - ι.comp ((Ring.inverse ((L z).comp ι)).comp (L z))).comp j
  have hM : ∀ z f, M z f = j f - ι (Ring.inverse ((L z).comp ι) (L z (j f))) := fun z f => rfl
  refine ⟨⟨U, hU⟩, hb₀U, M, ?_, fun z hz => ⟨?_, ?_⟩⟩
  · have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
        (fun z => Ring.inverse ((L z).comp ι)) U :=
      holOn_ringInverse a hU (hL'.contMDiffOn.clm_comp contMDiffOn_const) fun z hz => hz
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M U
    exact (contMDiffOn_const.sub ((contMDiffOn_const (c := ι)).clm_comp
      (hinv.clm_comp hL'.contMDiffOn))).clm_comp contMDiffOn_const
  · intro f f' hff'
    have hz' : IsUnit ((L z).comp ι) := hz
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
  · have hz' : IsUnit ((L z).comp ι) := hz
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
-/


#print axioms ComplexGeometry.mem_contDiffGroupoid_iff_contDiffOn
#print axioms ComplexGeometry.HolomorphicPeriodFamily.finrank_eq
