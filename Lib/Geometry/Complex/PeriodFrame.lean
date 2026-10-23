/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane

/-!
# Holomorphic quotient matrices and frame changes

A holomorphic period family over a complex manifold `B` (`HolomorphicPeriodFamily F a R`) is a
family of period planes `P_b ⊂ W` of constant rank `dim F` which locally are the kernels of
holomorphic families of surjections `W → F` (the local quotient matrices). A quotient frame
(`QuotientFrame`) is such a family on an open set; `frameAt P b` is one around `b`. A
holomorphic family of injective frames `F → W` with `dim W = 2 dim F` gives local quotient
matrices with kernel its image (`injective_frame_localQuotient`): normalize the frame by a fixed
left inverse `π` of the frame at the centre and take `w ↦ w − N_b(π w)`, read through the kernel
of `π`.

Two quotient frames differ on their common domain by a unique invertible endomorphism of `F`
(`frameChange`, `frameChange_apply`), which varies holomorphically (`frameChange_holomorphic`:
locally it is `L'_b ∘ ι ∘ (L_b ∘ ι)⁻¹` for a fixed right inverse `ι`) and satisfies the cocycle
identity (`frameChange_cocycle`). The quotient bundle `⨆_b W ⧸ P_b` (`QuotientBundle`) carries the
complex structure glued from the charts `[b, w] ↦ (ζ b, L_b w)` (`quotientBundleAtlas`,
`quotientBundleChart`); any such chart for a holomorphic base chart is holomorphic
(`quotientBundleChart_holomorphic`). A holomorphic family of surjections with transverse kernels
of half dimension is itself a quotient matrix of the family of its kernels
(`kernel_holomorphic`). Local holomorphic families of maps `W → F`, bijective on the real form
and with equal kernels on overlaps, define the family of their kernels
(`QuotientMatrixInput`, `ofQuotientMatrices`, `ofQuotientMatrices_kernel`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem ringInverse_comp_apply {T : F →L[ℂ] F} (hu : IsUnit T) (f : F) :
    Ring.inverse T (T f) = f := by
  have h := congrArg (fun S : F →L[ℂ] F => S f) (Ring.inverse_mul_cancel T hu)
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h

theorem comp_ringInverse_apply {T : F →L[ℂ] F} (hu : IsUnit T) (f : F) :
    T (Ring.inverse T f) = f := by
  have h := congrArg (fun S : F →L[ℂ] F => S f) (Ring.mul_inverse_cancel T hu)
  simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h

end

section

variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Inversion of a holomorphic family of invertible endomorphisms is holomorphic on an open
set. -/
theorem holOn_ringInverse (a : Atlas E B) {T : B → (F →L[ℂ] F)} {s : Set B} (hs : IsOpen s)
    (hT : HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] F) (F →L[ℂ] F)) T s)
    (hu : ∀ z ∈ s, IsUnit (T z)) :
    HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] F) (F →L[ℂ] F))
      (fun z => Ring.inverse (T z)) s := by
  let _i := a.charts
  have hT' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 T s := hT
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 (fun z => Ring.inverse (T z)) s
  intro z hz
  have h₁ : ContMDiffAt 𝓘(ℂ, F →L[ℂ] F) 𝓘(ℂ, F →L[ℂ] F) 1 Ring.inverse (T z) := by
    have h := contDiffAt_ringInverse ℂ (n := 1) (hu z hz).unit
    rw [IsUnit.unit_spec] at h
    exact h.contMDiffAt
  exact (h₁.comp z (hT'.contMDiffAt (hs.mem_nhds hz))).contMDiffWithinAt

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable (F : Type uF) [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable (a : Atlas E B) (R : RealForm V W)
include fdE fdV fdW fdF

/-- A holomorphic family of period planes of rank `dim F` over `B`: locally the kernels of
holomorphic families of surjections `W → F`. -/
structure HolomorphicPeriodFamily where
  plane : B → Submodule ℂ W
  transverse : ∀ b, IsCompl (plane b) (conjugate R (plane b))
  rank : ∀ b, Module.finrank ℂ (plane b) = Module.finrank ℂ F
  localQuotient : ∀ b : B, ∃ U : TopologicalSpace.Opens B, b ∈ U ∧
    ∃ L : B → (W →L[ℂ] F),
      HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L U ∧
      ∀ z ∈ U, Function.Surjective (L z) ∧ (L z).toLinearMap.ker = plane z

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

/-- A holomorphic family of surjections `W → F` on an open set whose kernels are the planes of
a period family. -/
structure QuotientFrame (P : HolomorphicPeriodFamily F a R) where
  domain : TopologicalSpace.Opens B
  matrix : B → (W →L[ℂ] F)
  holomorphic : HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) matrix domain
  surjective : ∀ b ∈ domain, Function.Surjective (matrix b)
  kernel : ∀ b ∈ domain, (matrix b).toLinearMap.ker = P.plane b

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

/-- A quotient frame around a point of the base, chosen from the local quotient matrices of
the family. -/
def frameAt {B : Type uB} [TopologicalSpace B]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R) (b : B) :
    QuotientFrame P where
  domain := Classical.choose (P.localQuotient b)
  matrix := Classical.choose (Classical.choose_spec (P.localQuotient b)).2
  holomorphic := (Classical.choose_spec (Classical.choose_spec (P.localQuotient b)).2).1
  surjective z hz := ((Classical.choose_spec (Classical.choose_spec (P.localQuotient b)).2).2 z hz).1
  kernel z hz := ((Classical.choose_spec (Classical.choose_spec (P.localQuotient b)).2).2 z hz).2

theorem mem_frameAt_domain (b : B) : b ∈ (frameAt P b).domain :=
  (Classical.choose_spec (P.localQuotient b)).1

/-- A holomorphic family of injective frames `M_z : F → W` with `dim W = 2 dim F` has, near each
point `b₀`, a holomorphic family of surjections `L_z : W → F` with kernel the image of `M_z`:
for a left inverse `π` of `M_{b₀}`, `L_z` is `w ↦ w − M_z (π M_z)⁻¹ π w`, read in the kernel of
`π`, which has the dimension of `F`. -/
theorem injective_frame_localQuotient (D : TopologicalSpace.Opens B)
    (M : B → (F →L[ℂ] W))
    (hM : HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] W) (F →L[ℂ] W)) M D)
    (hi : ∀ z ∈ D, Function.Injective (M z))
    (hd : Module.finrank ℂ W = 2 * Module.finrank ℂ F) (b₀ : B) (hb₀ : b₀ ∈ D) :
    ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧ (U : Set B) ⊆ D ∧
      ∃ L : B → (W →L[ℂ] F),
        HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L U ∧
        ∀ z ∈ U, Function.Surjective (L z) ∧ (L z).toLinearMap.ker = (M z).toLinearMap.range := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  let _i := a.charts
  have hM' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M D := hM
  -- a left inverse `π` of the frame at `b₀`
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective (M b₀).toLinearMap
    (LinearMap.ker_eq_bot.2 (hi b₀ hb₀))
  let π : W →L[ℂ] F := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ f, π (M b₀ f) = f := fun f => LinearMap.congr_fun hπ₀ f
  -- the kernel of `π` is a complement of the plane at `b`, identified with `F`
  have hπs : Function.Surjective π := fun f => ⟨M b₀ f, hπ f⟩
  have hK : Module.finrank ℂ (LinearMap.ker π.toLinearMap) = Module.finrank ℂ F := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (π : W →ₗ[ℂ] F)
    rw [LinearMap.range_eq_top.2 hπs, finrank_top, hd] at h₁
    omega
  let φ : LinearMap.ker π.toLinearMap ≃ₗ[ℂ] F :=
    LinearEquiv.ofFinrankEq (R := ℂ) (LinearMap.ker π.toLinearMap) F hK
  let Φ : W →L[ℂ] F := LinearMap.toContinuousLinearMap
    (φ.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.ker π.toLinearMap)
      (LinearMap.id - (M b₀).toLinearMap ∘ₗ π.toLinearMap)
      (fun w => by simp [LinearMap.mem_ker, hπ]))
  have hΦk : ∀ k : LinearMap.ker π.toLinearMap, Φ k = φ k := by
    intro k
    have hk : π k = 0 := LinearMap.mem_ker.1 k.2
    show φ (LinearMap.codRestrict (LinearMap.ker π.toLinearMap)
      ((LinearMap.id : W →ₗ[ℂ] W) - (M b₀).toLinearMap ∘ₗ π.toLinearMap) _ k) = φ k
    congr 1
    ext
    simp [hk]
  -- the normalized frame, the quotient matrix and its domain
  let N : B → (F →L[ℂ] W) := fun z => (M z).comp (Ring.inverse (π.comp (M z)))
  let L : B → (W →L[ℂ] F) := fun z => Φ.comp (ContinuousLinearMap.id ℂ W - (N z).comp π)
  let D' : Set B := (D : Set B) ∩ {z | IsUnit (π.comp (M z))}
  have hD' : IsOpen D' :=
    ContinuousOn.isOpen_inter_preimage (f := fun z => π.comp (M z))
      (t := {T : F →L[ℂ] F | IsUnit T}) (continuousOn_const.clm_comp hM'.continuousOn) D.2
      Units.isOpen
  have hbD : b₀ ∈ D' := by
    refine ⟨hb₀, ?_⟩
    show IsUnit (π.comp (M b₀))
    rw [show π.comp (M b₀) = 1 from ContinuousLinearMap.ext hπ]
    exact isUnit_one
  have hπN : ∀ z ∈ D', ∀ f, π (N z f) = f := fun z hz f => by
    show π ((M z) (Ring.inverse (π ∘SL M z) f)) = f
    rw [← ContinuousLinearMap.comp_apply π (M z), comp_ringInverse_apply hz.2]
  have hker_mem : ∀ z ∈ D', ∀ w, w - N z (π w) ∈ LinearMap.ker π.toLinearMap := fun z hz w => by
    rw [LinearMap.mem_ker, map_sub]
    show π w - π (N z (π w)) = 0
    rw [hπN z hz, sub_self]
  have hL_eq : ∀ z (hz : z ∈ D'), ∀ w, L z w = φ ⟨w - N z (π w), hker_mem z hz w⟩ :=
    fun z hz w => hΦk ⟨_, hker_mem z hz w⟩
  have hL_zero : ∀ z ∈ D', ∀ w, L z w = 0 ↔ w = N z (π w) := fun z hz w => by
    rw [hL_eq z hz, map_eq_zero_iff φ φ.injective, Submodule.mk_eq_zero, sub_eq_zero]
  have hplane : ∀ z ∈ D', ∀ w, w ∈ (M z).toLinearMap.range ↔ w = N z (π w) := fun z hz w => by
    rw [LinearMap.mem_range]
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
  have hLs : ∀ z ∈ D', ∀ f, L z (s f) = f := fun z hz f => by
    rw [hL_eq z hz]
    have h : (⟨s f - N z (π (s f)), hker_mem z hz (s f)⟩ : LinearMap.ker π.toLinearMap) = φ.symm f := by
      ext
      simp only [hs_mem, map_zero, sub_zero]
      rfl
    rw [h, LinearEquiv.apply_symm_apply]
  -- holomorphy of the quotient matrix
  have hL : HolOn a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L D' := by
    have hM'' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] W) 1 M D' := hM'.mono inter_subset_left
    have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
        (fun z => Ring.inverse (π.comp (M z))) D' :=
      holOn_ringInverse a hD' (contMDiffOn_const.clm_comp hM'') (fun z hz => hz.2)
    show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L D'
    exact contMDiffOn_const.clm_comp
      (contMDiffOn_const.sub ((hM''.clm_comp hinv).clm_comp contMDiffOn_const))
  refine ⟨⟨D', hD'⟩, hbD, fun z hz => hz.1, L, hL, fun z hz =>
    ⟨fun f => ⟨s f, hLs z hz f⟩, ?_⟩⟩
  ext w
  rw [LinearMap.mem_ker, hplane z hz]
  exact hL_zero z hz w

def frameChange (Q Q' : QuotientFrame P) (b : B)
    (hb : b ∈ (Q.domain : Set B) ∩ Q'.domain) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : F ≃L[ℂ] F :=
  LinearEquiv.toContinuousLinearEquiv
    (((Q.matrix b).toLinearMap.quotKerEquivOfSurjective (Q.surjective b hb.1)).symm.trans
      ((Submodule.quotEquivOfEq _ _ ((Q.kernel b hb.1).trans (Q'.kernel b hb.2).symm)).trans
        ((Q'.matrix b).toLinearMap.quotKerEquivOfSurjective (Q'.surjective b hb.2))))

theorem frameChange_apply (Q Q' : QuotientFrame P) (b : B)
    (hb : b ∈ (Q.domain : Set B) ∩ Q'.domain) (w : W) :
    frameChange P Q Q' b hb (Q.matrix b w) = Q'.matrix b w := by
  have h : ((Q.matrix b).toLinearMap.quotKerEquivOfSurjective (Q.surjective b hb.1)).symm
      (Q.matrix b w) = Submodule.Quotient.mk w :=
    (LinearEquiv.symm_apply_eq _).2 (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ w).symm
  show (((Q.matrix b).toLinearMap.quotKerEquivOfSurjective (Q.surjective b hb.1)).symm.trans
    ((Submodule.quotEquivOfEq _ _ ((Q.kernel b hb.1).trans (Q'.kernel b hb.2).symm)).trans
      ((Q'.matrix b).toLinearMap.quotKerEquivOfSurjective (Q'.surjective b hb.2))))
        (Q.matrix b w) = Q'.matrix b w
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem frameChange_holomorphic (Q Q' : QuotientFrame P) :
    ∃ C : B → (F →L[ℂ] F),
      HolOn a.charts (inferInstance : ChartedSpace (F →L[ℂ] F) (F →L[ℂ] F)) C
        ((Q.domain : Set B) ∩ Q'.domain) ∧
      ∀ b (hb : b ∈ (Q.domain : Set B) ∩ Q'.domain), C b = (frameChange P Q Q' b hb).toContinuousLinearMap := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine ⟨fun b => if hb : b ∈ (Q.domain : Set B) ∩ Q'.domain then
    (frameChange P Q Q' b hb).toContinuousLinearMap else 0, ?_, fun b hb => dif_pos hb⟩
  let _i := a.charts
  have hQh : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain := Q.holomorphic
  have hQh' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q'.matrix Q'.domain := Q'.holomorphic
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 _ _
  have hs : IsOpen ((Q.domain : Set B) ∩ Q'.domain) := Q.domain.2.inter Q'.domain.2
  refine contMDiffOn_of_locally_contMDiffOn fun b₀ hb₀ => ?_
  -- a right inverse `ι` of the first frame at `b₀`
  obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (Q.matrix b₀).toLinearMap
    (LinearMap.range_eq_top.2 (Q.surjective b₀ hb₀.1))
  let ι : F →L[ℂ] W := LinearMap.toContinuousLinearMap ι₀
  have hι : ∀ f, Q.matrix b₀ (ι f) = f := fun f => LinearMap.congr_fun hι₀ f
  let u : Set B := ((Q.domain : Set B) ∩ Q'.domain) ∩ {z | IsUnit ((Q.matrix z).comp ι)}
  have hu : IsOpen u :=
    ContinuousOn.isOpen_inter_preimage (f := fun z => (Q.matrix z).comp ι)
      (t := {T : F →L[ℂ] F | IsUnit T})
      ((hQh.continuousOn.mono inter_subset_left).clm_comp continuousOn_const) hs Units.isOpen
  have hb₀u : b₀ ∈ u := by
    refine ⟨hb₀, ?_⟩
    show IsUnit ((Q.matrix b₀).comp ι)
    rw [show (Q.matrix b₀).comp ι = 1 from ContinuousLinearMap.ext hι]
    exact isUnit_one
  refine ⟨u, hu, hb₀u, ?_⟩
  -- on `u` the frame change is `L'_z ∘ ι ∘ (L_z ∘ ι)⁻¹`
  have hQ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix
      (((Q.domain : Set B) ∩ Q'.domain) ∩ u) := hQh.mono fun z hz => hz.1.1
  have hQ' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q'.matrix
      (((Q.domain : Set B) ∩ Q'.domain) ∩ u) := hQh'.mono fun z hz => hz.1.2
  have hinv : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1
      (fun z => Ring.inverse ((Q.matrix z).comp ι)) (((Q.domain : Set B) ∩ Q'.domain) ∩ u) :=
    holOn_ringInverse a (hs.inter hu) (hQ.clm_comp contMDiffOn_const) fun z hz => hz.2.2
  refine (hQ'.clm_comp ((contMDiffOn_const (c := ι)).clm_comp hinv)).congr fun z hz => ?_
  rw [dif_pos hz.1]
  ext f
  obtain ⟨g, rfl⟩ : ∃ g, (Q.matrix z).comp ι g = f :=
    ⟨Ring.inverse ((Q.matrix z).comp ι) f, comp_ringInverse_apply hz.2.2 f⟩
  show (frameChange P Q Q' z hz.1) ((Q.matrix z) (ι g)) =
    (Q'.matrix z) (ι (Ring.inverse ((Q.matrix z).comp ι) (((Q.matrix z).comp ι) g)))
  rw [frameChange_apply, ringInverse_comp_apply hz.2.2]

theorem frameChange_cocycle (Q₀ Q₁ Q₂ : QuotientFrame P) (b : B)
    (h₀ : b ∈ Q₀.domain) (h₁ : b ∈ Q₁.domain) (h₂ : b ∈ Q₂.domain) :
    (frameChange P Q₁ Q₂ b ⟨h₁,h₂⟩).toContinuousLinearMap.comp
        (frameChange P Q₀ Q₁ b ⟨h₀,h₁⟩).toContinuousLinearMap =
      (frameChange P Q₀ Q₂ b ⟨h₀,h₂⟩).toContinuousLinearMap := by
  ext f
  obtain ⟨w, rfl⟩ := Q₀.surjective b h₀ f
  show frameChange P Q₁ Q₂ b ⟨h₁,h₂⟩ (frameChange P Q₀ Q₁ b ⟨h₀,h₁⟩ (Q₀.matrix b w)) =
    frameChange P Q₀ Q₂ b ⟨h₀,h₂⟩ (Q₀.matrix b w)
  rw [frameChange_apply P Q₀ Q₁ b ⟨h₀,h₁⟩ w, frameChange_apply P Q₁ Q₂ b ⟨h₁,h₂⟩ w,
    frameChange_apply P Q₀ Q₂ b ⟨h₀,h₂⟩ w]

end

section

variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E B]
  [IsManifold 𝓘(ℂ, E) 1 B]

/-- A chart which is holomorphic both ways belongs to the maximal holomorphic atlas. -/
theorem mem_maximalAtlas_of_contMDiffOn {e : OpenPartialHomeomorph B E}
    (h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e e.source)
    (h₂ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, E) 1 e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B := by
  intro e' he'
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B :=
    StructureGroupoid.subset_maximalAtlas _ he'
  have h₁' := contMDiffOn_of_mem_maximalAtlas he'm
  have h₂' := contMDiffOn_symm_of_mem_maximalAtlas he'm
  constructor
  · refine ComplexManifold.mem_contDiffGroupoid_iff.2 ⟨?_, ?_⟩
    · rw [← contMDiffOn_iff_contDiffOn, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source]
      exact h₁'.comp (h₂.mono inter_subset_left) inter_subset_right
    · rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm, ← contMDiffOn_iff_contDiffOn,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact h₁.comp (h₂'.mono inter_subset_left) inter_subset_right
  · refine ComplexManifold.mem_contDiffGroupoid_iff.2 ⟨?_, ?_⟩
    · rw [← contMDiffOn_iff_contDiffOn, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source]
      exact h₁.comp (h₂'.mono inter_subset_left) inter_subset_right
    · rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm, ← contMDiffOn_iff_contDiffOn,
        OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      exact h₁'.comp (h₂.mono inter_subset_left) inter_subset_right

end

section

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Inversion of a continuous family of invertible endomorphisms is continuous. -/
theorem continuousOn_ringInverse {X : Type w} [TopologicalSpace X] {T : X → (F →L[ℂ] F)}
    {s : Set X} (hT : ContinuousOn T s) (hu : ∀ x ∈ s, IsUnit (T x)) :
    ContinuousOn (fun x => Ring.inverse (T x)) s := fun x hx => by
  have h := NormedRing.inverse_continuousAt (hu x hx).unit
  rw [IsUnit.unit_spec] at h
  exact h.comp_continuousWithinAt (hT x hx)

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)

/-- Two pairs `(b, w)` are identified when they have the same base point and their difference
lies in the plane there. -/
def quotientBundleRel : Setoid (B × W) where
  r p q := p.1 = q.1 ∧ p.2-q.2 ∈ P.plane p.1
  iseqv := by
    constructor
    · intro p
      exact ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
    · rintro p q ⟨h₁, h₂⟩
      refine ⟨h₁.symm, ?_⟩
      rw [← h₁, ← neg_sub]
      exact neg_mem h₂
    · rintro p q r ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
      refine ⟨h₁.trans h₁', ?_⟩
      rw [← sub_add_sub_cancel p.2 q.2 r.2]
      refine add_mem h₂ ?_
      rw [h₁]
      exact h₂'

/-- The quotient bundle `⨆_b W ⧸ P_b` of a period family. -/
abbrev QuotientBundle := Quotient (quotientBundleRel P)

/-- The base point of a class in the quotient bundle. -/
def QuotientBundle.base : QuotientBundle P → B := Quotient.lift Prod.fst fun _ _ h => h.1

theorem QuotientBundle.base_mk (p : B × W) :
    QuotientBundle.base P (Quotient.mk _ p) = p.1 := rfl

theorem QuotientBundle.continuous_base : Continuous (QuotientBundle.base P) :=
  continuous_fst.quotient_lift _

variable {P}

theorem QuotientFrame.matrix_eq_of_sub_mem (Q : QuotientFrame P) {b : B} (hb : b ∈ Q.domain)
    {w w' : W} (h : w - w' ∈ P.plane b) : Q.matrix b w = Q.matrix b w' := by
  have h' : (Q.matrix b).toLinearMap (w - w') = 0 := by
    rw [← LinearMap.mem_ker, Q.kernel b hb]; exact h
  rw [map_sub] at h'
  exact sub_eq_zero.1 h'

theorem QuotientFrame.sub_mem_of_matrix_eq (Q : QuotientFrame P) {b : B} (hb : b ∈ Q.domain)
    {w w' : W} (h : Q.matrix b w = Q.matrix b w') : w - w' ∈ P.plane b := by
  rw [← Q.kernel b hb, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.2 h

theorem QuotientFrame.mem_domain_of_subset {Q : QuotientFrame P} {e : OpenPartialHomeomorph B E}
    (he : e.source ⊆ Q.domain) {b : B} (hb : b ∈ e.source) : b ∈ Q.domain := he hb

variable (P)

open scoped Classical in
/-- The chart `[b, w] ↦ (ζ b, L_b w)` of the quotient bundle over a base chart `ζ` inside the
domain of a quotient frame `L`. -/
def quotientBundleChart (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] :
    OpenPartialHomeomorph (QuotientBundle P) (E × F) where
  toFun := Quotient.lift
    (fun p : B × W => (e p.1, if p.1 ∈ Q.domain then Q.matrix p.1 p.2 else 0))
    (fun p q h => by
      obtain ⟨h₁, h₂⟩ := h
      refine Prod.ext (by simp only; rw [h₁]) ?_
      show (if p.1 ∈ Q.domain then Q.matrix p.1 p.2 else 0) =
        (if q.1 ∈ Q.domain then Q.matrix q.1 q.2 else 0)
      rw [← h₁]
      split_ifs with hd
      · exact Q.matrix_eq_of_sub_mem hd h₂
      · rfl)
  invFun x := Quotient.mk _ (e.symm x.1,
    if h : e.symm x.1 ∈ Q.domain then Function.surjInv (Q.surjective _ h) x.2 else 0)
  source := QuotientBundle.base P ⁻¹' e.source
  target := e.target ×ˢ univ
  map_source' := by
    intro q hq
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    exact ⟨e.map_source hq, trivial⟩
  map_target' := fun x hx => e.map_target hx.1
  left_inv' := by
    intro q hq
    obtain ⟨⟨b, w⟩, rfl⟩ := Quotient.exists_rep q
    have hb : b ∈ e.source := hq
    have h₁ : e.symm (e b) = b := e.left_inv hb
    have hc : e.symm (e b) ∈ Q.domain := h₁.symm ▸ QuotientFrame.mem_domain_of_subset he hb
    refine Quotient.sound ⟨h₁, ?_⟩
    show (if h : e.symm (e b) ∈ Q.domain then
      Function.surjInv (Q.surjective _ h) (if b ∈ Q.domain then Q.matrix b w else 0) else 0) - w ∈
        P.plane (e.symm (e b))
    rw [dif_pos hc]
    refine Q.sub_mem_of_matrix_eq hc ?_
    rw [Function.surjInv_eq (Q.surjective _ hc), if_pos (QuotientFrame.mem_domain_of_subset he hb),
      h₁]
  right_inv' := by
    intro x hx
    have hb : e.symm x.1 ∈ e.source := e.map_target hx.1
    show (e (e.symm x.1), if e.symm x.1 ∈ Q.domain then Q.matrix (e.symm x.1)
      (if h : e.symm x.1 ∈ Q.domain then Function.surjInv (Q.surjective _ h) x.2 else 0)
        else 0) = x
    have hbQ : e.symm x.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he hb
    rw [dif_pos hbQ, if_pos hbQ, Function.surjInv_eq (Q.surjective _ hbQ), e.right_inv hx.1]
  open_source := (QuotientBundle.continuous_base P).isOpen_preimage _ e.open_source
  open_target := e.open_target.prod isOpen_univ
  continuousOn_toFun := by
    let _i := a.charts
    have hQc : ContinuousOn Q.matrix Q.domain :=
      (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).continuousOn
    rw [continuousOn_open_iff ((QuotientBundle.continuous_base P).isOpen_preimage _ e.open_source)]
    intro t ht
    rw [← isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage]
    have hg : ContinuousOn (fun p : B × W => (e p.1, Q.matrix p.1 p.2)) (Prod.fst ⁻¹' e.source) := by
      refine (e.continuousOn.comp continuousOn_fst fun p hp => hp).prodMk ?_
      exact (hQc.comp continuousOn_fst fun p hp => he hp).clm_apply continuousOn_snd
    show IsOpen (Prod.fst ⁻¹' e.source ∩
      (fun p : B × W => (e p.1, if p.1 ∈ Q.domain then Q.matrix p.1 p.2 else 0)) ⁻¹' t)
    refine ContinuousOn.isOpen_inter_preimage (hg.congr fun p hp => ?_)
      (e.open_source.preimage continuous_fst) ht
    rw [if_pos (QuotientFrame.mem_domain_of_subset he hp)]
  continuousOn_invFun := by
    have : CompleteSpace F := FiniteDimensional.complete ℂ F
    let _i := a.charts
    have hQc : ContinuousOn Q.matrix Q.domain :=
      (Q.holomorphic : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 Q.matrix Q.domain).continuousOn
    refine continuousOn_of_locally_continuousOn fun x₀ hx₀ => ?_
    have hb₀ : e.symm x₀.1 ∈ e.source := e.map_target hx₀.1
    -- a right inverse of the frame at the centre and the open set where it stays a right inverse
    obtain ⟨ι₀, hι₀⟩ := LinearMap.exists_rightInverse_of_surjective (Q.matrix (e.symm x₀.1)).toLinearMap
      (LinearMap.range_eq_top.2 (Q.surjective _ (he hb₀)))
    let ι : F →L[ℂ] W := LinearMap.toContinuousLinearMap ι₀
    have hι : ∀ f, Q.matrix (e.symm x₀.1) (ι f) = f := fun f => LinearMap.congr_fun hι₀ f
    let u : Set B := (Q.domain : Set B) ∩ {z | IsUnit ((Q.matrix z).comp ι)}
    have hu : IsOpen u :=
      ContinuousOn.isOpen_inter_preimage (f := fun z => (Q.matrix z).comp ι)
        (t := {T : F →L[ℂ] F | IsUnit T}) (hQc.clm_comp continuousOn_const) Q.domain.2
        Units.isOpen
    let t : Set (E × F) := (e.target ×ˢ univ) ∩ (fun x : E × F => e.symm x.1) ⁻¹' u
    have ht : IsOpen t :=
      ContinuousOn.isOpen_inter_preimage (f := fun x : E × F => e.symm x.1) (t := u)
        (e.symm.continuousOn.comp continuousOn_fst fun x hx => hx.1)
        (e.open_target.prod isOpen_univ) hu
    have hx₀t : x₀ ∈ t := by
      refine ⟨hx₀, he hb₀, ?_⟩
      show IsUnit ((Q.matrix (e.symm x₀.1)).comp ι)
      rw [show (Q.matrix (e.symm x₀.1)).comp ι = 1 from ContinuousLinearMap.ext hι]
      exact isUnit_one
    refine ⟨t, ht, hx₀t, ?_⟩
    -- the continuous local section `x ↦ ι (L ι)⁻¹ x.2`
    let s : E × F → W := fun x => ι (Ring.inverse ((Q.matrix (e.symm x.1)).comp ι) x.2)
    have hs : ContinuousOn s ((e.target ×ˢ univ) ∩ t) := by
      refine ι.continuous.comp_continuousOn ?_
      refine ContinuousOn.clm_apply ?_ continuousOn_snd
      refine continuousOn_ringInverse ?_ fun x hx => hx.2.2.2
      exact (hQc.comp (e.symm.continuousOn.comp continuousOn_fst fun x hx => hx.1.1)
        fun x hx => hx.2.2.1).clm_comp continuousOn_const
    refine ((continuous_quotient_mk' (s := quotientBundleRel P)).comp_continuousOn
      ((e.symm.continuousOn.comp continuousOn_fst fun x hx => hx.1.1).prodMk hs)).congr
        fun x hx => ?_
    have hb : e.symm x.1 ∈ e.source := e.map_target hx.1.1
    have hbQ : e.symm x.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he hb
    show Quotient.mk (quotientBundleRel P) (e.symm x.1, if h : e.symm x.1 ∈ Q.domain then
      Function.surjInv (Q.surjective _ h) x.2 else 0) =
        Quotient.mk (quotientBundleRel P) (e.symm x.1, s x)
    rw [dif_pos hbQ]
    refine Quotient.sound ⟨rfl, Q.sub_mem_of_matrix_eq hbQ ?_⟩
    rw [Function.surjInv_eq (Q.surjective _ hbQ)]
    show x.2 = Q.matrix (e.symm x.1) (ι (Ring.inverse ((Q.matrix (e.symm x.1)).comp ι) x.2))
    rw [← ContinuousLinearMap.comp_apply, comp_ringInverse_apply hx.2.2.2]

open scoped Classical in
theorem quotientBundleChart_mk (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (b : B) (hb : b ∈ e.source) (w : W) :
    quotientBundleChart P Q e he (Quotient.mk _ (b,w)) = (e b,Q.matrix b w) := by
  show (e b, if b ∈ Q.domain then Q.matrix b w else 0) = (e b, Q.matrix b w)
  rw [if_pos (QuotientFrame.mem_domain_of_subset he hb)]

/-- The base chart at a point, restricted to the domain of the frame there. -/
def baseChartAt (b : B) : OpenPartialHomeomorph B E :=
  letI := a.charts; (chartAt E b).restr (frameAt P b).domain

theorem baseChartAt_source_subset (b : B) :
    (baseChartAt P b).source ⊆ (frameAt P b).domain := by
  let _i := a.charts
  show ((chartAt E b).restr _).source ⊆ _
  rw [OpenPartialHomeomorph.restr_source, (frameAt P b).domain.isOpen.interior_eq]
  exact inter_subset_right

theorem mem_baseChartAt_source (b : B) : b ∈ (baseChartAt P b).source := by
  let _i := a.charts
  show b ∈ ((chartAt E b).restr _).source
  rw [OpenPartialHomeomorph.restr_source, (frameAt P b).domain.isOpen.interior_eq]
  exact ⟨mem_chart_source E b, mem_frameAt_domain P b⟩

theorem baseChartAt_mem_maximalAtlas (b : B) :
    letI := a.charts; baseChartAt P b ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B := by
  let _i := a.charts
  have _j := a.manifold
  exact restr_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ, E))
    (StructureGroupoid.chart_mem_maximalAtlas _ b) (frameAt P b).domain.2

/-- The charted space of the quotient bundle: the charts over base charts of the maximal atlas
inside the domain of a quotient frame. -/
def quotientBundleCharts : ChartedSpace (E × F) (QuotientBundle P) where
  atlas := {c | ∃ (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E) (he : e.source ⊆ Q.domain),
    (letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) ∧ c = quotientBundleChart P Q e he}
  chartAt q := quotientBundleChart P (frameAt P (QuotientBundle.base P q))
    (baseChartAt P (QuotientBundle.base P q)) (baseChartAt_source_subset P _)
  mem_chart_source q := mem_baseChartAt_source P _
  chart_mem_atlas q := ⟨_, _, _, baseChartAt_mem_maximalAtlas P _, rfl⟩

open scoped Classical in
/-- The transition between two charts of the quotient bundle is holomorphic: it is the base
transition together with the frame change. -/
theorem quotientBundleChart_trans (Q Q' : QuotientFrame P) (e e' : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain) (he' : e'.source ⊆ Q'.domain)
    (hm : letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B)
    (hm' : letI := a.charts; e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) :
    ContDiffOn ℂ 1 ((quotientBundleChart P Q e he).symm.trans (quotientBundleChart P Q' e' he'))
      ((quotientBundleChart P Q e he).symm.trans (quotientBundleChart P Q' e' he')).source := by
  let _i := a.charts
  have _j := a.manifold
  obtain ⟨C, hC, hCb⟩ := frameChange_holomorphic P Q Q'
  have hC' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 C ((Q.domain : Set B) ∩ Q'.domain) := hC
  have hsrc : ∀ x ∈ ((quotientBundleChart P Q e he).symm.trans
      (quotientBundleChart P Q' e' he')).source, x.1 ∈ e.target ∧ e.symm x.1 ∈ e'.source := by
    intro x hx
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact ⟨hx.1.1, hx.2⟩
  have hbase : ContDiffOn ℂ 1 (fun x : E × F => e' (e.symm x.1))
      ((quotientBundleChart P Q e he).symm.trans (quotientBundleChart P Q' e' he')).source := by
    have h₁ : ContDiffOn ℂ 1 (e.symm.trans e') (e.symm.trans e').source :=
      (ComplexManifold.mem_contDiffGroupoid_iff.1
        ((contDiffGroupoid 1 𝓘(ℂ, E)).compatible_of_mem_maximalAtlas hm hm')).1
    refine h₁.comp contDiffOn_fst fun x hx => ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact hsrc x hx
  have hfib : ContDiffOn ℂ 1 (fun x : E × F => C (e.symm x.1))
      ((quotientBundleChart P Q e he).symm.trans (quotientBundleChart P Q' e' he')).source := by
    have h₁ : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) 1 (C ∘ e.symm)
        (e.target ∩ e.symm ⁻¹' e'.source) :=
      hC'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hm).mono inter_subset_left)
        fun y hy => ⟨he (e.map_target hy.1), he' hy.2⟩
    rw [contMDiffOn_iff_contDiffOn] at h₁
    exact h₁.comp contDiffOn_fst fun x hx => hsrc x hx
  refine (hbase.prodMk (hfib.clm_apply contDiffOn_snd)).congr fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := hsrc x hx
  have hb : e.symm x.1 ∈ e.source := e.map_target hx₁
  have hbQ : e.symm x.1 ∈ Q.domain := QuotientFrame.mem_domain_of_subset he hb
  have hbQ' : e.symm x.1 ∈ Q'.domain := QuotientFrame.mem_domain_of_subset he' hx₂
  show (e' (e.symm x.1), if e.symm x.1 ∈ Q'.domain then Q'.matrix (e.symm x.1)
    (if h : e.symm x.1 ∈ Q.domain then Function.surjInv (Q.surjective _ h) x.2 else 0) else 0) =
      (e' (e.symm x.1), C (e.symm x.1) x.2)
  rw [if_pos hbQ', dif_pos hbQ, hCb _ ⟨he hb, he' hx₂⟩]
  refine Prod.ext rfl ?_
  show Q'.matrix (e.symm x.1) (Function.surjInv (Q.surjective _ hbQ) x.2) =
    frameChange P Q Q' (e.symm x.1) ⟨he hb, he' hx₂⟩ x.2
  conv_rhs => rw [← Function.surjInv_eq (Q.surjective _ hbQ) x.2]
  rw [frameChange_apply P Q Q' (e.symm x.1) ⟨he hb, he' hx₂⟩]

theorem quotientBundle_isManifold :
    letI := quotientBundleCharts P; IsManifold 𝓘(ℂ, E × F) 1 (QuotientBundle P) := by
  let _i := quotientBundleCharts P
  refine isManifold_of_contDiffOn 𝓘(ℂ, E × F) 1 (QuotientBundle P) ?_
  rintro c c' ⟨Q, e, he, hm, rfl⟩ ⟨Q', e', he', hm', rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.range_id, Set.preimage_id, Set.inter_univ] using
    quotientBundleChart_trans P Q Q' e e' he he' hm hm'

def quotientBundleAtlas (P : HolomorphicPeriodFamily F a R)
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ F] : Atlas (E × F) (QuotientBundle P) where
  charts := quotientBundleCharts P
  manifold := quotientBundle_isManifold P

theorem quotientBundleChart_holomorphic (Q : QuotientFrame P) (e : OpenPartialHomeomorph B E)
    (he : e.source ⊆ Q.domain)
    (heh : HolOn a.charts (inferInstance : ChartedSpace E E) e e.source)
    (hei : HolOn (inferInstance : ChartedSpace E E) a.charts e.symm e.target) :
    HolOn (quotientBundleAtlas P).charts (inferInstance : ChartedSpace (E × F) (E × F))
      (quotientBundleChart P Q e he) (quotientBundleChart P Q e he).source ∧
    HolOn (inferInstance : ChartedSpace (E × F) (E × F)) (quotientBundleAtlas P).charts
      (quotientBundleChart P Q e he).symm (quotientBundleChart P Q e he).target := by
  have hm : (letI := a.charts; e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) 1 B) := by
    let _i := a.charts
    have _j := a.manifold
    exact mem_maximalAtlas_of_contMDiffOn heh hei
  let _i := (quotientBundleAtlas P).charts
  have _j := (quotientBundleAtlas P).manifold
  have hmem : quotientBundleChart P Q e he ∈
      IsManifold.maximalAtlas 𝓘(ℂ, E × F) 1 (QuotientBundle P) := by
    rintro c' ⟨Q', e', he', hm', rfl⟩
    constructor
    · refine ComplexManifold.mem_contDiffGroupoid_iff.2
        ⟨quotientBundleChart_trans P Q Q' e e' he he' hm hm', ?_⟩
      rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm]
      exact quotientBundleChart_trans P Q' Q e' e he' he hm' hm
    · refine ComplexManifold.mem_contDiffGroupoid_iff.2
        ⟨quotientBundleChart_trans P Q' Q e' e he' he hm' hm, ?_⟩
      rw [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm]
      exact quotientBundleChart_trans P Q Q' e e' he he' hm hm'
  exact ⟨contMDiffOn_of_mem_maximalAtlas hmem, contMDiffOn_symm_of_mem_maximalAtlas hmem⟩

/-- A holomorphic family of surjections `W → F` with transverse kernels, and `dim W = 2 dim F`,
is a holomorphic period family with these kernels: the family itself is a global quotient
matrix, and rank-nullity gives the rank. -/
theorem kernel_holomorphic (L : B → (W →L[ℂ] F))
    (hL : Hol a.charts (inferInstance : ChartedSpace (W →L[ℂ] F) (W →L[ℂ] F)) L)
    (hs : ∀ b, Function.Surjective (L b))
    (ht : ∀ b, IsCompl (L b).toLinearMap.ker (conjugate R (L b).toLinearMap.ker))
    (hd : Module.finrank ℂ W = 2 * Module.finrank ℂ F) :
    ∃ P : HolomorphicPeriodFamily F a R, ∀ b, P.plane b = (L b).toLinearMap.ker := by
  let _i := a.charts
  have hL' : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L := hL
  have hrank : ∀ b, Module.finrank ℂ (LinearMap.ker (L b).toLinearMap) = Module.finrank ℂ F := by
    intro b
    have h₁ := LinearMap.finrank_range_add_finrank_ker (L b).toLinearMap
    rw [LinearMap.range_eq_top.2 (hs b), finrank_top, hd] at h₁
    omega
  refine ⟨⟨fun b => (L b).toLinearMap.ker, ht, hrank, fun b => ⟨⊤, trivial, L, ?_,
    fun z _ => ⟨hs z, rfl⟩⟩⟩, fun b => rfl⟩
  show ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, W →L[ℂ] F) 1 L _
  exact hL'.contMDiffOn

end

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
  transverse b :=
    (real_bijective_kernel_period R _ (D.real_bijective _ b (D.cover b).choose_spec)).2.1
  rank b := (real_bijective_kernel_period R _ (D.real_bijective _ b (D.cover b).choose_spec)).2.2
  localQuotient b := by
    let i := (D.cover b).choose
    have hb : b ∈ D.domain i := (D.cover b).choose_spec
    refine ⟨D.domain i, hb, D.matrix i, D.holomorphic i, fun z hz =>
      ⟨(real_bijective_kernel_period R _ (D.real_bijective i z hz)).1, ?_⟩⟩
    exact D.same_kernel _ _ z hz (D.cover z).choose_spec

theorem ofQuotientMatrices_kernel (D : QuotientMatrixInput (F := F) a R) (i : D.Index)
    (b : B) (hb : b ∈ D.domain i) :
    (ofQuotientMatrices a R D).plane b = (D.matrix i b).toLinearMap.ker :=
  D.same_kernel _ _ b (D.cover b).choose_spec hb

end

end ComplexGeometry

end
