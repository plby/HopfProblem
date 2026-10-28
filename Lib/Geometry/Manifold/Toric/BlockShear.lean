/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Manifold.Toric.ParameterQuotient
import Lib.Geometry.Manifold.Flow.NormalCrossingDeformation
import Lib.Geometry.Complex.Cusp.RelativeDeformation
import Lib.Geometry.Manifold.Orientation

/-!
# The filled block shear of an integral matrix

For an integral matrix `L`, the units `e^{2πi a L m}` of the corrected actions are trivial at the
endpoints `a = 0, 1`, so the two endpoint actions coincide (`endpoint_actions_equal`) and the
endpoint fillings are identified (`endpointIdentification`) by a biholomorphism matching the
classes of the same tube point. In real period coordinates the identification is the shear
`(x, y) ↦ (x, y + Lx)` (`positive_endpoint_formula`). Composed with the relative filled
deformation from the correction `0` to `L`, it gives an orientation-preserving self-diffeomorphism
of the filled cap which preserves the height and the crossing orders of the divisor and is the
shear `(x, y) ↦ (x, y + Lx)` on a neighbourhood of a prescribed compact annulus
(`filled_integral_shear`).
-/

universe u v w

noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace ToricBlockShear
open _root_.ComplexGeometry _root_.ComplexGeometry.CuspFilling

variable {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (L : Matrix (Fin g) (Fin g) ℤ)
variable (ρ : ℝ) (hρ : ρ ≤ (integralCorrection L).radius)

/-- The units `e^{2πi a L m}` are trivial for `a = 0` and `a = 1`. -/
private theorem correctionUnits_endpoints :
    correctionUnits (scaledCorrection (integralCorrection L) 1) ρ hρ =
      correctionUnits (scaledCorrection (integralCorrection L) 0) ρ hρ := by
  unfold correctionUnits
  congr 1
  funext m q j
  have hint : ((L.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (m i:ℂ))) j = ((L.mulVec m j : ℤ) : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  simp only [scaledCorrection, integralCorrection, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
    zero_smul, Matrix.zero_mulVec, Pi.zero_apply, mul_zero, Complex.exp_zero, hint]
  rw [show 2 * (Real.pi:ℂ) * Complex.I * ((L.mulVec m j : ℤ) : ℂ) =
    ((L.mulVec m j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

/-- The corrected actions for the corrections `L` and `0` coincide. -/
theorem endpoint_actions_equal :
  correctedAction P (scaledCorrection (integralCorrection L) 1) ρ hρ =
    correctedAction P (scaledCorrection (integralCorrection L) 0) ρ hρ := by
  unfold correctedAction
  simp only [correctionUnits_endpoints L ρ hρ]

/-- The identification of the endpoint fillings: the class of a tube point for the correction
`L` goes to its class for the correction `0`. -/
def endpointIdentification : Fibre P L ρ hρ 1 ≃ₜ Fibre P L ρ hρ 0 where
  toEquiv :=
    letI := correctedAction P (scaledCorrection (integralCorrection L) 1) ρ hρ
    letI := correctedAction P (scaledCorrection (integralCorrection L) 0) ρ hρ
    Quotient.congr (Equiv.refl _) (fun x y => by
      rw [endpoint_actions_equal P L ρ hρ]
      rfl)
  continuous_toFun := by
    let _ := correctedAction P (scaledCorrection (integralCorrection L) 1) ρ hρ
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := by
    let _ := correctedAction P (scaledCorrection (integralCorrection L) 0) ρ hρ
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

/-- The endpoint identification on classes of tube points. -/
theorem endpointIdentification_mk (x : ToricTube P.fan P.heightOne ρ) :
  endpointIdentification P L ρ hρ (filledMk P (scaledCorrection (integralCorrection L) 1) ρ hρ x) =
    filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ x := rfl

private theorem endpointIdentification_symm_mk (x : ToricTube P.fan P.heightOne ρ) :
    (endpointIdentification P L ρ hρ).symm (filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ x) =
      filledMk P (scaledCorrection (integralCorrection L) 1) ρ hρ x := rfl

/-- A map out of a space covered by a surjective holomorphic local diffeomorphism is holomorphic
when its composite with the covering map is. -/
private theorem hol_of_comp {T : Type v} {Q₁ Q₂ : Type w} [TopologicalSpace T] [TopologicalSpace Q₁]
    [TopologicalSpace Q₂] {d : ℕ} (cT : ChartedSpace (Fin d → ℂ) T) (c₁ : ChartedSpace (Fin d → ℂ) Q₁)
    (c₂ : ChartedSpace (Fin d → ℂ) Q₂) (q₁ : T → Q₁) (q₂ : T → Q₂) (φ : Q₁ → Q₂)
    (hs : Function.Surjective q₁)
    (hl : letI := cT; letI := c₁; IsLocalDiffeomorph 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 q₁)
    (h₂ : Hol cT c₂ q₂) (hφ : ∀ t, φ (q₁ t) = q₂ t) : Hol c₁ c₂ φ := by
  let _ := cT
  let _ := c₁
  let _ := c₂
  intro z
  obtain ⟨t, rfl⟩ := hs z
  obtain ⟨Φ, ht, heq⟩ := hl t
  have hz : q₁ t ∈ Φ.target := by rw [heq ht]; exact Φ.map_source ht
  have hev : φ =ᶠ[𝓝 (q₁ t)] q₂ ∘ Φ.symm := by
    filter_upwards [Φ.open_target.mem_nhds hz] with w hw
    have h1 : q₁ (Φ.symm w) = w := (heq (Φ.map_target hw)).trans (Φ.right_inv hw)
    simp only [Function.comp_apply]
    rw [← hφ, h1]
  have hsymm : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 Φ.symm (q₁ t) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hz)
  have h2 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 q₂ (Φ.symm (q₁ t)) := h₂ _
  exact (h2.comp (q₁ t) hsymm).congr_of_eventuallyEq hev

/-- The endpoint identification is biholomorphic. -/
private theorem endpointIdentification_hol (A : Family P L ρ hρ) :
    Hol (A.atlas 1 (by norm_num)).charts (A.atlas 0 (by norm_num)).charts
        (endpointIdentification P L ρ hρ) ∧
      Hol (A.atlas 0 (by norm_num)).charts (A.atlas 1 (by norm_num)).charts
        (endpointIdentification P L ρ hρ).symm := by
  constructor
  · exact hol_of_comp (toricTubeAtlas P.fan P.heightOne ρ).charts _ _
      (filledMk P (scaledCorrection (integralCorrection L) 1) ρ hρ)
      (filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ) _
      Quotient.mk_surjective (A.quotient_local 1 _) (A.quotient_holomorphic 0 _)
      (endpointIdentification_mk P L ρ hρ)
  · exact hol_of_comp (toricTubeAtlas P.fan P.heightOne ρ).charts _ _
      (filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ)
      (filledMk P (scaledCorrection (integralCorrection L) 1) ρ hρ) _
      Quotient.mk_surjective (A.quotient_local 0 _) (A.quotient_holomorphic 1 _)
      (endpointIdentification_symm_mk P L ρ hρ)

/-- A holomorphic map between complex atlases is real smooth. -/
private theorem smooth_of_hol {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    {d : ℕ} (a : Atlas (Fin d → ℂ) X) (b : Atlas (Fin d → ℂ) Y) {f : X → Y}
    (hf : Hol a.charts b.charts f) : Smooth a.charts b.charts f := by
  let _ := a.charts
  let _ := b.charts
  have := a.manifold
  have := b.manifold
  exact fun x => ComplexManifold.contMDiffAt_real_of_holomorphic (hf x)

/-- The endpoint identification is a diffeomorphism. -/
theorem endpointIdentification_smooth (A : Family P L ρ hρ) :
  Smooth (A.atlas 1 (by norm_num)).charts (A.atlas 0 (by norm_num)).charts (endpointIdentification P L ρ hρ) ∧
  Smooth (A.atlas 0 (by norm_num)).charts (A.atlas 1 (by norm_num)).charts (endpointIdentification P L ρ hρ).symm :=
  ⟨smooth_of_hol _ _ (endpointIdentification_hol P L ρ hρ A).1,
    smooth_of_hol _ _ (endpointIdentification_hol P L ρ hρ A).2⟩

/-- In real period coordinates the endpoint identification is the shear `(x, y) ↦ (x, y + Lx)`. -/
theorem positive_endpoint_formula (ζ : ℂ) (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ)
    (x y : Fin g → ℝ) :
  endpointIdentification P L ρ hρ (realPoint P L ρ hρ 1 ζ hζ x y) =
    realPoint P L ρ hρ 0 ζ hζ x (y+(L.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  change filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ _ =
    filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ _
  congr 2
  change denseTorusPoint P ρ _ = denseTorusPoint P ρ _
  congr 1
  apply Subtype.ext
  simp only [Prod.mk.injEq, and_true]
  funext j
  congr 1
  simp only [periodMatrix, integralCorrection, Complex.ofReal_one, Complex.ofReal_zero, one_smul,
    zero_smul, add_zero, Matrix.add_mulVec, Pi.add_apply, Complex.ofReal_add]
  have hL : ((L.map (Int.cast : ℤ → ℝ)).mulVec x j : ℂ) =
      (L.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (x i : ℂ)) j := by
    simp [Matrix.mulVec, dotProduct]
  rw [hL]
  ring

/-- The exponential coordinates `w ↦ e^{2πi w}` of the dense torus. -/
private noncomputable def torusExp (w : (Fin g → ℂ) × ℂ) : (Fin g → ℂ) × ℂ :=
  (fun j => Complex.exp (2*Real.pi*Complex.I*w.1 j), Complex.exp (2*Real.pi*Complex.I*w.2))

private theorem torusExp_hasFDerivAt (w : (Fin g → ℂ) × ℂ) :
    ∃ M : ((Fin g → ℂ) × ℂ) →L[ℂ] ((Fin g → ℂ) × ℂ), Function.Injective M ∧
      HasFDerivAt torusExp M w := by
  have h1 : ∀ j : Fin g, HasFDerivAt (fun w : (Fin g → ℂ) × ℂ => Complex.exp (2*Real.pi*Complex.I*w.1 j))
      (Complex.exp (2*Real.pi*Complex.I*w.1 j) • ((2*Real.pi*Complex.I) •
        ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)))) w := fun j =>
    (((hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin g => ℂ) j w.1).comp w
      (hasFDerivAt_fst (𝕜 := ℂ) (p := w))).const_mul (2*Real.pi*Complex.I)).cexp
  have h2 : HasFDerivAt (fun w : (Fin g → ℂ) × ℂ => Complex.exp (2*Real.pi*Complex.I*w.2))
      (Complex.exp (2*Real.pi*Complex.I*w.2) • ((2*Real.pi*Complex.I) •
        (ContinuousLinearMap.snd ℂ (Fin g → ℂ) ℂ))) w :=
    (hasFDerivAt_snd.const_mul (2*Real.pi*Complex.I)).cexp
  refine ⟨_, ?_, (hasFDerivAt_pi.2 h1).prodMk h2⟩
  intro δ δ' h
  have hc : (2*Real.pi*Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    Prod.mk.injEq] at h
  obtain ⟨ha, hb⟩ := h
  refine Prod.ext (funext fun j => ?_) ?_
  · have := congrFun ha j
    simpa [Complex.exp_ne_zero, hc] using this
  · simpa [Complex.exp_ne_zero, hc] using hb


/-- The logarithmic dense-torus coordinates `(y + ζ B x, ζ)` of real period coordinates
`(x, y, ζ)`. -/
private def periodCoord (B : Matrix (Fin g) (Fin g) ℤ) (v : (Fin g → ℝ) × (Fin g → ℝ) × ℂ) :
    (Fin g → ℂ) × ℂ :=
  (fun j => (v.2.1 j : ℂ) + v.2.2 * (((B.map (Int.cast : ℤ → ℝ)).mulVec v.1 j : ℝ) : ℂ), v.2.2)

/-- At a point with `x = 0` and `Im ζ ≠ 0`, the logarithmic coordinates have an injective
derivative for an invertible `B`. -/
private theorem periodCoord_hasFDerivAt (B : Matrix (Fin g) (Fin g) ℤ) (hB : IsUnit B.det)
    (ζ₀ : ℂ) (hζ₀ : ζ₀.im ≠ 0) :
    ∃ K : ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) →L[ℝ] ((Fin g → ℂ) × ℂ), Function.Injective K ∧
      HasFDerivAt (periodCoord B) K (0, 0, ζ₀) := by
  set Br := B.map (Int.cast : ℤ → ℝ)
  let Klin : ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) →ₗ[ℝ] ((Fin g → ℂ) × ℂ) :=
    { toFun := fun δ => (fun j => (δ.2.1 j : ℂ) + ζ₀ * ((Br.mulVec δ.1 j : ℝ) : ℂ), δ.2.2)
      map_add' := by
        intro a b
        refine Prod.ext (funext fun j => ?_) rfl
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add, Complex.ofReal_add]
        ring
      map_smul' := by
        intro c a
        refine Prod.ext (funext fun j => ?_) rfl
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
          Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
        ring }
  let K := LinearMap.toContinuousLinearMap Klin
  refine ⟨K, ?_, ?_⟩
  · intro a b hab
    rw [← sub_eq_zero] at hab ⊢
    rw [← map_sub] at hab
    set δ := a - b
    have h2 : δ.2.2 = 0 := congrArg Prod.snd hab
    have h1 : ∀ j, (δ.2.1 j : ℂ) + ζ₀ * ((Br.mulVec δ.1 j : ℝ) : ℂ) = 0 :=
      fun j => congrFun (congrArg Prod.fst hab) j
    have hx : Br.mulVec δ.1 = 0 := by
      funext j
      have := congrArg Complex.im (h1 j)
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        mul_zero, Complex.zero_im] at this
      exact (mul_eq_zero.mp this).resolve_left hζ₀
    have hdet : Br.det ≠ 0 := by
      rw [show Br.det = ((B.det : ℤ) : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) B).symm]
      exact_mod_cast hB.ne_zero
    have hx0 : δ.1 = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hx
    have hy0 : δ.2.1 = 0 := by
      funext j
      have := congrArg Complex.re (h1 j)
      simp only [hx, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_re,
        Complex.zero_re] at this
      exact this
    exact Prod.ext hx0 (Prod.ext hy0 h2)
  · -- `periodCoord B = K + bil` with `bil` of derivative zero at the point
    let bil : ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) → ((Fin g → ℂ) × ℂ) :=
      fun v => (fun j => (v.2.2 - ζ₀) * ((Br.mulVec v.1 j : ℝ) : ℂ), 0)
    have hsplit : periodCoord B = fun v => K v + bil v := by
      funext v
      refine Prod.ext (funext fun j => ?_) (by simp [K, Klin, bil, periodCoord])
      simp only [periodCoord, K, Klin, bil, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add, Pi.add_apply, Br]
      ring
    have hbil : HasFDerivAt bil (0 : ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) →L[ℝ] ((Fin g → ℂ) × ℂ))
        (0, 0, ζ₀) := by
      have hlin : ∀ j : Fin g, HasFDerivAt (fun v : (Fin g → ℝ) × (Fin g → ℝ) × ℂ =>
          ((Br.mulVec v.1 j : ℝ) : ℂ))
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j).comp
            ((LinearMap.toContinuousLinearMap (Matrix.toLin' Br)).comp
              (ContinuousLinearMap.fst ℝ _ _)))) (0, 0, ζ₀) := by
        intro j
        have := (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j).comp
            ((LinearMap.toContinuousLinearMap (Matrix.toLin' Br)).comp
              (ContinuousLinearMap.fst ℝ ((Fin g → ℝ)) ((Fin g → ℝ) × ℂ))))).hasFDerivAt
          (x := ((0 : Fin g → ℝ), (0 : Fin g → ℝ), ζ₀))
        convert this using 1
        funext v
        simp
      have hz : HasFDerivAt (fun v : (Fin g → ℝ) × (Fin g → ℝ) × ℂ => v.2.2 - ζ₀)
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) (0, 0, ζ₀) :=
        ((ContinuousLinearMap.snd ℝ ((Fin g → ℝ)) ℂ).comp
          (ContinuousLinearMap.snd ℝ ((Fin g → ℝ)) ((Fin g → ℝ) × ℂ))).hasFDerivAt.sub_const ζ₀
      have hpi := hasFDerivAt_pi.2 fun j => hz.mul (hlin j)
      have h := hpi.prodMk (hasFDerivAt_const (0 : ℂ) ((0 : Fin g → ℝ), (0 : Fin g → ℝ), ζ₀))
      exact h.congr_fderiv (by ext δ <;> simp)
    have h := K.hasFDerivAt.add hbil
    rw [add_zero] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => congrFun hsplit v)


open Classical in
/-- A holomorphic local diffeomorphism from an open subset of a complex vector space, written
in the chart at the image point, has an injective complex derivative. -/
private theorem localDiffeo_chart_hasFDerivAt {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type*} [TopologicalSpace F]
    [ChartedSpace E F] (U : TopologicalSpace.Opens W) (G : U → F) (t₀ : U)
    (hG : IsLocalDiffeomorphAt 𝓘(ℂ, W) 𝓘(ℂ, E) 1 G t₀) :
    ∃ M : W →L[ℂ] E, Function.Injective M ∧
      HasFDerivAt (fun w => chartAt E (G t₀) (G (if h : w ∈ U then ⟨w, h⟩ else t₀))) M t₀.val := by
  classical
  have hmd : MDifferentiableAt 𝓘(ℂ, W) 𝓘(ℂ, E) G t₀ := hG.mdifferentiableAt one_ne_zero
  let M : W →L[ℂ] E := mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) G t₀
  have hinj : Function.Injective M :=
    (hG.mfderivToContinuousLinearEquiv one_ne_zero).injective
  refine ⟨M, hinj, ?_⟩
  have hd := hmd.differentiableWithinAt_writtenInExtChartAt
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  have hM : M = fderiv ℂ (writtenInExtChartAt 𝓘(ℂ, W) 𝓘(ℂ, E) t₀ G)
      (extChartAt 𝓘(ℂ, W) t₀ t₀) := by
    change mfderiv 𝓘(ℂ, W) 𝓘(ℂ, E) G t₀ = _
    rw [hmd.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have hpt : extChartAt 𝓘(ℂ, W) t₀ t₀ = t₀.val := rfl
  rw [hpt] at hd hM
  have heq : (fun w => chartAt E (G t₀) (G (if h : w ∈ U then ⟨w, h⟩ else t₀))) =ᶠ[𝓝 t₀.val]
      writtenInExtChartAt 𝓘(ℂ, W) 𝓘(ℂ, E) t₀ G := by
    filter_upwards [U.isOpen.mem_nhds t₀.property] with w hw
    change chartAt E (G t₀) (G (if h : w ∈ U then ⟨w, h⟩ else t₀)) =
      chartAt E (G t₀) (G ((chartAt W t₀).symm w))
    rw [dif_pos (show w ∈ U from hw)]
    congr 2
    apply Subtype.ext
    have htarget : w ∈ ((chartAt W t₀.val).subtypeRestr ⟨t₀⟩).target := by
      simp only [OpenPartialHomeomorph.subtypeRestr_def, OpenPartialHomeomorph.trans_target,
        chartAt_self_eq, OpenPartialHomeomorph.refl_target, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, mem_inter_iff, mem_univ, mem_preimage, id_eq, true_and]
      simpa using hw
    have := (chartAt W t₀.val).subtypeRestr_symm_eqOn ⟨t₀⟩ htarget
    simp only [Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq] at this
    exact this
  rw [hM]
  exact hd.hasFDerivAt.congr_of_eventuallyEq heq


/-- The real shear `(x, y, ζ) ↦ (x, y + t S x, ζ)`. -/
private noncomputable def realShear (S : Matrix (Fin g) (Fin g) ℝ) (t : ℝ) :
    ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) →L[ℝ] ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.1, v.2.1 + t • S.mulVec v.1, v.2.2)
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, smul_add, Prod.mk_add_mk]
        congr 2
        abel
      map_smul' := by
        intro c a
        simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply, Prod.smul_mk,
          smul_add]
        rw [smul_comm t c] }

private theorem realShear_apply (S : Matrix (Fin g) (Fin g) ℝ) (t : ℝ) (v) :
    realShear S t v = (v.1, v.2.1 + t • S.mulVec v.1, v.2.2) := rfl

/-- A real shear has positive determinant. -/
private theorem realShear_det_pos (S : Matrix (Fin g) (Fin g) ℝ) :
    0 < LinearMap.det (realShear S 1).toLinearMap := by
  have hsq : (realShear S 1).toLinearMap = (realShear S (1/2)).toLinearMap ∘ₗ
      (realShear S (1/2)).toLinearMap := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, realShear_apply, Prod.mk.injEq,
      true_and, and_true]
    rw [add_assoc, ← add_smul]
    norm_num
  have hinv : (realShear S 1).toLinearMap ∘ₗ (realShear S (-1)).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, realShear_apply, LinearMap.id_coe,
      id_eq]
    rw [add_assoc, ← add_smul]
    simp
  have hne : LinearMap.det (realShear S 1).toLinearMap ≠ 0 := by
    intro h0
    have := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
    exact zero_ne_one this
  rw [hsq, LinearMap.det_comp] at hne ⊢
  exact lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hne)

/-- Two finite-dimensional real spaces of equal dimension; a linear map conjugated by an injective
map to an endomorphism has the same determinant. -/
private theorem det_eq_of_intertwine {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) (N : V →L[ℝ] E) (hN : Function.Injective N)
    (J : E →L[ℝ] E) (T : V →L[ℝ] V) (h : J.comp N = N.comp T) :
    LinearMap.det J.toLinearMap = LinearMap.det T.toLinearMap := by
  have hsurj : Function.Surjective N :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := N.toLinearMap)).mp hN
  let Ne := LinearEquiv.ofBijective N.toLinearMap ⟨hN, hsurj⟩
  have hJ : J.toLinearMap = (Ne : V →ₗ[ℝ] E) ∘ₗ T.toLinearMap ∘ₗ (Ne.symm : E →ₗ[ℝ] V) := by
    apply LinearMap.ext
    intro e
    obtain ⟨v, rfl⟩ := hsurj e
    have hv : Ne.symm (N v) = v := Ne.symm_apply_apply v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, hv]
    exact congrArg (fun L : V →L[ℝ] E => L v) h
  rw [hJ, LinearMap.det_conj]

private theorem finrank_period_space :
    Module.finrank ℝ ((Fin g → ℝ) × (Fin g → ℝ) × ℂ) = Module.finrank ℝ (Fin (g+1) → ℂ) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Complex.finrank_real_complex,
    Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring


/-- The dense torus with height in the punctured disc is connected. -/
private theorem isPreconnected_toricOpen :
    IsPreconnected (toricOpenSet g ρ : Set ((Fin g → ℂ) × ℂ)) := by
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hset : (toricOpenSet g ρ : Set ((Fin g → ℂ) × ℂ)) =
      (Set.univ.pi fun _ => ({0}ᶜ : Set ℂ)) ×ˢ {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < ρ} := by
    ext p
    simp [toricOpenSet]
  have hann : {q : ℂ | 0 < ‖q‖ ∧ ‖q‖ < ρ} =
      (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Set.Ioo 0 ρ ×ˢ Metric.sphere (0:ℂ) 1) := by
    ext q
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨(‖q‖, q / ‖q‖), ⟨⟨h0, h1⟩, ?_⟩, ?_⟩
      · simp [h0.ne']
      · have : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
        simp only
        field_simp
    · rintro ⟨⟨r, u⟩, ⟨⟨hr0, hr1⟩, hu⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hu',
        mul_one]
      exact ⟨hr0, hr1⟩
  rw [hset, hann]
  exact (isPreconnected_univ_pi fun _ =>
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected).prod
    ((isPreconnected_Ioo.prod (isPreconnected_sphere hrank 0 1)).image _
      (Continuous.continuousOn (by fun_prop)))

/-- The positive-height part of the filled cap is connected. -/
private theorem isPreconnected_positive :
    IsPreconnected {x : Fibre P L ρ hρ 0 |
      (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x).val ≠ 0} := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  have hdense : Continuous (denseTorusPoint P ρ) :=
    (denseTorusPoint_localBiholomorphic P ρ).contMDiff.continuous
  have hmk : Continuous (filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ) := by
    let _ := correctedAction P (scaledCorrection (integralCorrection L) 0) ρ hρ
    exact continuous_quot_mk
  have : PreconnectedSpace (ToricOpen g ρ) :=
    Subtype.preconnectedSpace (isPreconnected_toricOpen ρ)
  have hset : {x : Fibre P L ρ hρ 0 |
      (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x).val ≠ 0} =
      Set.range (fun t => filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ
        (denseTorusPoint P ρ t)) := by
    ext x
    constructor
    · intro hx
      let _ := correctedAction P (scaledCorrection (integralCorrection L) 0) ρ hρ
      obtain ⟨z, rfl⟩ := Quotient.exists_rep x
      obtain ⟨t, ht⟩ := exists_dense P z hx
      exact ⟨t, congrArg (filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ) ht⟩
    · rintro ⟨t, rfl⟩
      change toricHeight P.fan P.heightOne (denseTorusPoint P ρ t).val ≠ 0
      rw [toricHeight_dense]
      exact norm_pos_iff.mp t.property.2.1
  rw [hset]
  exact isPreconnected_range (hmk.comp hdense)

/-- The positive-height part of the filled cap is dense: near a zero of the height, a
normal-crossing chart moves it off the divisor. -/
private theorem dense_positive (A : Family P L ρ hρ) :
    closure {x : Fibre P L ρ hρ 0 |
      (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x).val ≠ 0} = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases hx : (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x).val ≠ 0
  · exact subset_closure hx
  rw [ne_eq, not_not] at hx
  obtain ⟨φ, hxφ, k, hk, hkd, -, -, hz, hprod⟩ := A.normal_crossings 0 (by norm_num) x hx
  let path : ℂ → Fibre P L ρ hρ 0 := fun t => φ.symm (φ x + fun _ => t)
  have hφx : φ x + (fun _ => (0:ℂ)) = φ x := by ext; simp
  have hcont : ContinuousAt path 0 := by
    refine ContinuousAt.comp (f := fun t : ℂ => φ x + fun _ => t) ?_ (by fun_prop)
    rw [hφx]
    exact φ.continuousAt_symm (φ.map_source hxφ)
  have hp0 : path 0 = x := by simp only [path, hφx, φ.left_inv hxφ]
  have htgt : ∀ᶠ t in 𝓝 (0:ℂ), φ x + (fun _ => t) ∈ φ.target := by
    have hc : ContinuousAt (fun t : ℂ => φ x + fun _ => t) 0 := by fun_prop
    apply hc.preimage_mem_nhds
    rw [hφx]
    exact φ.open_target.mem_nhds (φ.map_source hxφ)
  rw [mem_closure_iff_nhds]
  intro O hO
  have hO' : ∀ᶠ t in 𝓝 (0:ℂ), path t ∈ O := hcont (by rw [hp0]; exact hO)
  obtain ⟨t, ⟨htO, httgt⟩, ht0⟩ := ((hO'.and htgt).filter_mono nhdsWithin_le_nhds |>.and
    self_mem_nhdsWithin).exists (f := 𝓝[≠] (0:ℂ))
  refine ⟨path t, htO, ?_⟩
  have hsrc : path t ∈ φ.source := φ.map_target httgt
  have hφp : φ (path t) = φ x + fun _ => t := φ.right_inv httgt
  have e := hprod _ hsrc
  dsimp only at e
  change (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ (path t)).val ≠ 0
  rw [e, hφp]
  have : ∀ i ∈ (Finset.univ.filter fun i : Fin (g+1) => i.val < k),
      (φ x + fun _ => t : Fin (g+1) → ℂ) i = t := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hz i hi]
  rw [Finset.prod_congr rfl this, Finset.prod_const]
  exact pow_ne_zero _ ht0


/-- A biholomorphic homeomorphism compatible with two functions carries their crossings. -/
private theorem crossingAt_of_bihol {d : ℕ} {X : Type v} {Y : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] (a : Atlas (Fin d → ℂ) X) (b : Atlas (Fin d → ℂ) Y) (hX : X → ℂ)
    (hY : Y → ℂ) (φ : X ≃ₜ Y) (hφ : Hol a.charts b.charts φ) (hφi : Hol b.charts a.charts φ.symm)
    (hh : ∀ x, hY (φ x) = hX x) (x : X) (k : ℕ) (hx : CrossingAt a hX x k) :
    CrossingAt b hY (φ x) k := by
  let _ := a.charts
  let _ := b.charts
  obtain ⟨hk, hkd, ψ, hxψ, hψ, hψi, hz, hprod⟩ := hx
  let ψ' := φ.symm.toOpenPartialHomeomorph.trans ψ
  have hsrc : ψ'.source = φ.symm ⁻¹' ψ.source := by
    simp [ψ']
  have htgt : ψ'.target = ψ.target := by
    simp [ψ']
  have happ : ∀ y, ψ' y = ψ (φ.symm y) := fun _ => rfl
  have hsymm : ∀ z, ψ'.symm z = φ (ψ.symm z) := fun _ => rfl
  refine ⟨hk, hkd, ψ', by rw [hsrc]; simpa using hxψ, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ ψ.source := hψ
    have h2 : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm := hφi
    change ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ' ψ'.source
    rw [hsrc]
    exact h1.comp h2.contMDiffOn (fun y hy => hy)
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ.symm ψ.target := hψi
    have h2 : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ := hφ
    change ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ'.symm ψ'.target
    rw [htgt]
    exact h2.comp_contMDiffOn h1
  · intro i hi
    rw [happ, φ.symm_apply_apply]
    exact hz i hi
  · intro y hy
    rw [hsrc] at hy
    rw [← φ.apply_symm_apply y, hh, φ.apply_symm_apply y]
    simp only [happ]
    exact hprod _ hy

/-- The endpoint identification preserves the height. -/
private theorem endpointIdentification_height (x : Fibre P L ρ hρ 1) :
    filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ (endpointIdentification P L ρ hρ x) =
      filledHeight P (scaledCorrection (integralCorrection L) 1) ρ hρ x := by
  obtain ⟨z, rfl⟩ : ∃ z, filledMk P (scaledCorrection (integralCorrection L) 1) ρ hρ z = x := by
    let _ := correctedAction P (scaledCorrection (integralCorrection L) 1) ρ hρ
    exact Quotient.exists_rep x
  rw [endpointIdentification_mk]
  apply Subtype.ext
  exact (filledHeight_mk P (scaledCorrection (integralCorrection L) 0) ρ hρ z).trans
    (filledHeight_mk P (scaledCorrection (integralCorrection L) 1) ρ hρ z).symm

/-- The real period coordinates of the filling for the correction `0` through the logarithmic
dense-torus coordinates. -/
private theorem realPoint_eq_coord (v : (Fin g → ℝ) × (Fin g → ℝ) × ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*v.2.2)‖ < ρ) :
    realPoint P L ρ hρ 0 v.2.2 hζ v.1 v.2.1 =
      filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ (denseTorusPoint P ρ
        ⟨torusExp (periodCoord P.block v),
          ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩⟩) := by
  change filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ (denseTorusPoint P ρ _) = _
  congr 2
  apply Subtype.ext
  simp only [torusExp, periodCoord, Prod.mk.injEq, and_true]
  funext j
  congr 2
  simp only [periodMatrix, integralCorrection, Complex.ofReal_zero, zero_smul, add_zero,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  congr 1
  simp [Matrix.mulVec, dotProduct]

open Classical in
/-- At a point of the axis `x = 0` of the prescribed annulus, a self-map of the filled cap which is
the shear `(x, y) ↦ (x, y + Lx)` in real period coordinates near that point has positive Jacobian
determinant. -/
private theorem preserving_at_axis (A : Family P L ρ hρ) :
    letI := (A.atlas 0 (by norm_num)).charts
    ∀ (D : Fibre P L ρ hρ 0 ≃ₘ^∞⟮𝓘(ℝ,Fin (g+1) → ℂ),𝓘(ℝ,Fin (g+1) → ℂ)⟯ Fibre P L ρ hρ 0)
      (U : Set ℝ), IsOpen U →
      (∀ ζ hζ, ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ U → ∀ x y,
        D (realPoint P L ρ hρ 0 ζ hζ x y) =
          realPoint P L ρ hρ 0 ζ hζ x (y+(L.map (Int.cast : ℤ → ℝ)).mulVec x)) →
      ∀ (ζ₀ : ℂ) (hζ₀ : ‖Complex.exp (2*Real.pi*Complex.I*ζ₀)‖ < ρ),
        ‖Complex.exp (2*Real.pi*Complex.I*ζ₀)‖ ∈ U → ζ₀.im ≠ 0 →
        0 < LinearMap.det (fderiv ℝ ((chartAt (Fin (g+1) → ℂ) (D (realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0))) ∘
          D ∘ (chartAt (Fin (g+1) → ℂ) (realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0)).symm)
          (chartAt (Fin (g+1) → ℂ) (realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0)
            (realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0))).toLinearMap := by
  let _ := (A.atlas 0 (by norm_num)).charts
  have := (A.atlas 0 (by norm_num)).manifold
  have : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (Fibre P L ρ hρ 0) :=
    ComplexManifold.induced_real_isManifold
  intro D U hU hD ζ₀ hζ₀ hU₀ him
  set E := Fin (g+1) → ℂ
  set V := (Fin g → ℝ) × (Fin g → ℝ) × ℂ
  set Lr := L.map (Int.cast : ℤ → ℝ)
  set v₀ : V := (0, 0, ζ₀)
  set p := realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0
  have hDp : D p = p := by
    have := hD ζ₀ hζ₀ hU₀ 0 0
    simpa only [Matrix.mulVec_zero, add_zero] using this
  rw [hDp]
  set c := chartAt E p
  -- the dense torus point of `p` and the local diffeomorphism through it
  let cod : ((Fin g → ℂ) × ℂ) → ToricOpen g ρ := fun w =>
    if h : w ∈ toricOpenSet g ρ then ⟨w, h⟩ else
      ⟨torusExp (periodCoord P.block v₀),
        ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ₀⟩⟩
  set t₀ : ToricOpen g ρ := ⟨torusExp (periodCoord P.block v₀),
    ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ₀⟩⟩
  let G : ToricOpen g ρ → Fibre P L ρ hρ 0 := fun t =>
    filledMk P (scaledCorrection (integralCorrection L) 0) ρ hρ (denseTorusPoint P ρ t)
  have hGt₀ : G t₀ = p := (realPoint_eq_coord P L ρ hρ v₀ hζ₀).symm
  have hGloc : IsLocalDiffeomorphAt 𝓘(ℂ, (Fin g → ℂ) × ℂ) 𝓘(ℂ, E) 1 G t₀ := by
    let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
    exact IsLocalDiffeomorphAt.comp (hf := denseTorusPoint_localBiholomorphic P ρ t₀)
      (hg := A.quotient_local 0 (by norm_num) (denseTorusPoint P ρ t₀))
  obtain ⟨M, hMinj, hM⟩ := localDiffeo_chart_hasFDerivAt (toricOpenSet g ρ) G t₀ hGloc
  obtain ⟨ME, hMEinj, hME⟩ := torusExp_hasFDerivAt (periodCoord P.block v₀)
  obtain ⟨K, hKinj, hK⟩ := periodCoord_hasFDerivAt P.block P.unimodular ζ₀ him
  rw [hGt₀] at hM
  set ψc : V → E := (fun w => c (G (if h : w ∈ toricOpenSet g ρ then ⟨w, h⟩ else t₀))) ∘
    torusExp ∘ periodCoord P.block
  set N : V →L[ℝ] E := (M.restrictScalars ℝ).comp ((ME.restrictScalars ℝ).comp K)
  have hN : HasFDerivAt ψc N v₀ :=
    (hM.restrictScalars ℝ).comp v₀ ((hME.restrictScalars ℝ).comp v₀ hK)
  have hNinj : Function.Injective N := hMinj.comp (hMEinj.comp hKinj)
  -- the curve of points near `p`
  let ψ : V → Fibre P L ρ hρ 0 := fun v =>
    G (if h : torusExp (periodCoord P.block v) ∈ toricOpenSet g ρ then
      ⟨torusExp (periodCoord P.block v), h⟩ else t₀)
  have hψc : ∀ v, ψc v = c (ψ v) := fun _ => rfl
  have hmem₀ : torusExp (periodCoord P.block v₀) ∈ toricOpenSet g ρ := t₀.property
  have hψ₀ : ψ v₀ = p := by
    simp only [ψ, dif_pos hmem₀]
    exact hGt₀
  have hcontT : Continuous (fun v : V => torusExp (periodCoord P.block v)) := by
    unfold torusExp periodCoord
    fun_prop
  have hcod : ContinuousAt (fun w : (Fin g → ℂ) × ℂ =>
      (if h : w ∈ toricOpenSet g ρ then (⟨w, h⟩ : ToricOpen g ρ) else t₀)) t₀.val := by
    have hO := (toricOpenSet g ρ).isOpen
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine continuousAt_id.congr ?_
    filter_upwards [hO.mem_nhds t₀.property] with w hw
    simp [dif_pos (show w ∈ toricOpenSet g ρ from hw)]
  have hGcont : ContinuousAt G t₀ := hGloc.contMDiffAt.continuousAt
  have hψcont : ContinuousAt ψ v₀ := by
    have h1 : ContinuousAt (fun v => (if h : torusExp (periodCoord P.block v) ∈ toricOpenSet g ρ then
        (⟨torusExp (periodCoord P.block v), h⟩ : ToricOpen g ρ) else t₀)) v₀ :=
      ContinuousAt.comp (f := fun v => torusExp (periodCoord P.block v)) (x := v₀) hcod
        hcontT.continuousAt
    exact ContinuousAt.comp_of_eq (g := G) hGcont h1 (by simp only [dif_pos hmem₀]; rfl)
  -- the shear identity near `v₀`
  set T := realShear Lr 1
  have hTv₀ : T v₀ = v₀ := by
    simp [T, realShear_apply, v₀, Matrix.mulVec_zero]
  have hnormc : Continuous (fun v : V => ‖Complex.exp (2*Real.pi*Complex.I*v.2.2)‖) := by fun_prop
  have hev : ∀ᶠ v in 𝓝 v₀, ‖Complex.exp (2*Real.pi*Complex.I*v.2.2)‖ < ρ ∧
      ‖Complex.exp (2*Real.pi*Complex.I*v.2.2)‖ ∈ U ∧ ψ v ∈ c.source := by
    refine (hnormc.continuousAt.eventually (gt_mem_nhds hζ₀)).and
      ((hnormc.continuousAt.eventually (hU.mem_nhds hU₀)).and ?_)
    apply hψcont.eventually
    rw [hψ₀]
    exact c.open_source.mem_nhds (mem_chart_source E p)
  have hψeq : ∀ v (hζ : ‖Complex.exp (2*Real.pi*Complex.I*v.2.2)‖ < ρ),
      ψ v = realPoint P L ρ hρ 0 v.2.2 hζ v.1 v.2.1 := by
    intro v hζ
    have hmem : torusExp (periodCoord P.block v) ∈ toricOpenSet g ρ :=
      ⟨fun _ => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), hζ⟩
    simp only [ψ, dif_pos hmem]
    exact (realPoint_eq_coord P L ρ hρ v hζ).symm
  have hshear : ((c ∘ D ∘ c.symm) ∘ ψc) =ᶠ[𝓝 v₀] ψc ∘ T := by
    filter_upwards [hev] with v ⟨hζ, hUv, hsrc⟩
    have hTζ : (T v).2.2 = v.2.2 := rfl
    have hζT : ‖Complex.exp (2*Real.pi*Complex.I*(T v).2.2)‖ < ρ := hζ
    simp only [Function.comp_apply, hψc]
    rw [c.left_inv hsrc, hψeq v hζ, hD v.2.2 hζ hUv, hψeq (T v) hζT]
    simp [T, realShear_apply]
  -- derivatives
  have hJd : DifferentiableAt ℝ (c ∘ D ∘ c.symm) (c p) := by
    have h := contDiffAt_chart_of_contMDiffAt (n := ∞) (D.contMDiff.contMDiffAt (x := p)) p p
      (mem_chart_source E p) (by rw [hDp]; exact mem_chart_source E p)
    exact h.differentiableAt (by simp)
  have hψv₀ : ψc v₀ = c p := by rw [hψc, hψ₀]
  have hJd' : DifferentiableAt ℝ (c ∘ D ∘ c.symm) (ψc v₀) := by rw [hψv₀]; exact hJd
  have hL := hJd'.hasFDerivAt.comp v₀ hN
  have hR : HasFDerivAt (ψc ∘ T) (N.comp T) v₀ := by
    have hN' : HasFDerivAt ψc N (T v₀) := by rw [hTv₀]; exact hN
    exact hN'.comp v₀ T.hasFDerivAt
  have hint := (hL.congr_of_eventuallyEq hshear.symm).unique hR
  rw [hψv₀] at hint
  rw [det_eq_of_intertwine finrank_period_space N hNinj _ T hint]
  exact realShear_det_pos Lr

/-- The filled cap carries an orientation-preserving self-diffeomorphism which preserves the
height and the crossing orders of the divisor and is the shear `(x, y) ↦ (x, y + Lx)` in real
period coordinates on a neighbourhood of a prescribed compact annulus. -/
theorem filled_integral_shear [Countable ι] (A₀ : Family P L ρ hρ)
    (r s : ℝ) (hr : 0 < r) (hrs : r < s) (hs : s < ρ) :
  let A := coherentFamily P L ρ hρ A₀
  letI := (A.atlas 0 (by norm_num)).charts
  ∃ D : Fibre P L ρ hρ 0 ≃ₘ^∞⟮𝓘(ℝ,Fin (g+1) → ℂ),𝓘(ℝ,Fin (g+1) → ℂ)⟯ Fibre P L ρ hρ 0,
    SmoothOrientation.Preserving
      (SmoothOrientation.complexOrientation (A.atlas 0 (by norm_num)))
      (SmoothOrientation.complexOrientation (A.atlas 0 (by norm_num))) D ∧
    (∀ x, filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ (D x)=
      filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x) ∧
    (∀ x k, CrossingAt (A.atlas 0 (by norm_num))
      (fun z => (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ z).val) x k ↔
      CrossingAt (A.atlas 0 (by norm_num))
      (fun z => (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ z).val) (D x) k) ∧
    ∃ U : Set ℝ, IsOpen U ∧ Set.Icc r s ⊆ U ∧ U ⊆ Set.Ioo 0 ρ ∧
      ∀ ζ hζ, ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ U → ∀ x y,
        D (realPoint P L ρ hρ 0 ζ hζ x y) =
          realPoint P L ρ hρ 0 ζ hζ x (y+(L.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  intro A
  let _ := (A.atlas 0 (by norm_num)).charts
  let _ := (A.atlas 1 (by norm_num)).charts
  have := (A.atlas 0 (by norm_num)).manifold
  have : IsManifold 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (Fibre P L ρ hρ 0) :=
    ComplexManifold.induced_real_isManifold
  have hρ0 : 0 < ρ := A.positive
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρ (by norm_num [integralCorrection])
  obtain ⟨D₁, hD₁, hD₁i, hD₁h, hD₁c, hD₁p⟩ := relative_filled_deformation P (integralCorrection L)
    ρ hρ 1 one_pos A (r/2) ((s+ρ)/2) (by positivity) (by linarith) (by linarith)
  set E₁ := endpointIdentification P L ρ hρ
  obtain ⟨hE, hEi⟩ := endpointIdentification_smooth P L ρ hρ A
  obtain ⟨hEh, hEhi⟩ := endpointIdentification_hol P L ρ hρ A
  have hs1 : ContMDiff 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (E₁ ∘ D₁) :=
    ContMDiff.comp (I' := 𝓘(ℝ, Fin (g+1) → ℂ)) hE hD₁
  have hs2 : ContMDiff 𝓘(ℝ, Fin (g+1) → ℂ) 𝓘(ℝ, Fin (g+1) → ℂ) ∞ (D₁.symm ∘ E₁.symm) :=
    ContMDiff.comp (I' := 𝓘(ℝ, Fin (g+1) → ℂ)) hD₁i hEi
  let D : Fibre P L ρ hρ 0 ≃ₘ^∞⟮𝓘(ℝ,Fin (g+1) → ℂ),𝓘(ℝ,Fin (g+1) → ℂ)⟯ Fibre P L ρ hρ 0 :=
    { toEquiv := (D₁.trans E₁).toEquiv
      contMDiff_toFun := hs1
      contMDiff_invFun := hs2 }
  have hDapp : ∀ x, D x = E₁ (D₁ x) := fun _ => rfl
  -- the shear on the annulus
  have hann : ∀ ζ hζ, ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ ∈ Set.Ioo (r/2) ((s+ρ)/2) → ∀ x y,
      D (realPoint P L ρ hρ 0 ζ hζ x y) =
        realPoint P L ρ hρ 0 ζ hζ x (y+(L.map (Int.cast : ℤ → ℝ)).mulVec x) := by
    intro ζ hζ hU x y
    rw [hDapp]
    change E₁ (D₁ (realPeriodPoint P (integralCorrection L) ρ hρ 0 ζ hζ y x)) = _
    rw [hD₁p ζ hζ (Set.Ioo_subset_Icc_self hU) y x]
    exact positive_endpoint_formula P L ρ hρ ζ hζ x y
  refine ⟨D, ?_, ?_, ?_, Set.Ioo (r/2) ((s+ρ)/2), isOpen_Ioo, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, hann⟩
  · -- orientation: the preserving points form a clopen set containing a positive-height point
    have hcl := SmoothOrientation.isClopen_preserving_points
      (SmoothOrientation.complexOrientation (A.atlas 0 _))
      (SmoothOrientation.complexOrientation (A.atlas 0 _)) D
    set m : ℝ := (r+s)/2 with hm
    have hm0 : 0 < m := by rw [hm]; linarith
    have hm1 : m < 1 := by rw [hm]; linarith
    set t₀ : ℝ := -Real.log m / (2*Real.pi)
    set ζ₀ : ℂ := Complex.I * t₀
    have hexp : ‖Complex.exp (2*Real.pi*Complex.I*ζ₀)‖ = m := by
      have : 2*Real.pi*Complex.I*ζ₀ = ((-(2*Real.pi*t₀) : ℝ) : ℂ) := by
        simp only [ζ₀]; push_cast; ring_nf; simp [Complex.I_sq]
      rw [this, Complex.norm_exp_ofReal]
      have h2 : -(2*Real.pi*t₀) = Real.log m := by
        simp only [t₀]; field_simp
      rw [h2, Real.exp_log hm0]
    have hζ₀ : ‖Complex.exp (2*Real.pi*Complex.I*ζ₀)‖ < ρ := by rw [hexp, hm]; linarith
    have hU₀ : ‖Complex.exp (2*Real.pi*Complex.I*ζ₀)‖ ∈ Set.Ioo (r/2) ((s+ρ)/2) := by
      rw [hexp, hm]; constructor <;> linarith
    have him : ζ₀.im ≠ 0 := by
      have hlog : Real.log m < 0 := Real.log_neg hm0 hm1
      have : ζ₀.im = t₀ := by simp [ζ₀]
      rw [this]
      exact (div_pos (by linarith) (by positivity)).ne'
    set p := realPoint P L ρ hρ 0 ζ₀ hζ₀ 0 0
    have hpS : p ∈ {x | 0 < (SmoothOrientation.complexOrientation (A.atlas 0 (by norm_num))).sign
        (chartAt (Fin (g+1) → ℂ) (D x)) (D x) *
        LinearMap.det (fderiv ℝ ((chartAt (Fin (g+1) → ℂ) (D x)) ∘ D ∘
          (chartAt (Fin (g+1) → ℂ) x).symm) (chartAt (Fin (g+1) → ℂ) x x)).toLinearMap *
        (SmoothOrientation.complexOrientation (A.atlas 0 (by norm_num))).sign
          (chartAt (Fin (g+1) → ℂ) x) x} := by
      rw [Set.mem_ofPred_eq]
      change 0 < 1 * _ * 1
      rw [one_mul, mul_one]
      exact preserving_at_axis P L ρ hρ A D _ isOpen_Ioo hann ζ₀ hζ₀ hU₀ him
    have hpP : p ∈ {x : Fibre P L ρ hρ 0 |
        (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ x).val ≠ 0} := by
      change toricHeight P.fan P.heightOne (denseTorusPoint P ρ _).val ≠ 0
      rw [toricHeight_dense]
      exact Complex.exp_ne_zero _
    have hsub := (isPreconnected_positive P L ρ hρ).subset_isClopen hcl ⟨p, hpP, hpS⟩
    have hall := hcl.isClosed.closure_subset_iff.mpr hsub
    rw [dense_positive P L ρ hρ A] at hall
    exact fun x => hall (Set.mem_univ x)
  · intro x
    rw [hDapp, endpointIdentification_height]
    exact Subtype.ext (hD₁h x)
  · intro x k
    rw [hDapp, hD₁c x k]
    constructor
    · intro h
      exact crossingAt_of_bihol _ _ _ _ E₁ hEh hEhi
        (fun y => congrArg Subtype.val (endpointIdentification_height P L ρ hρ y)) _ k h
    · intro h
      have := crossingAt_of_bihol _ _
        (fun z => (filledHeight P (scaledCorrection (integralCorrection L) 0) ρ hρ z).val)
        (fun z => (filledHeight P (scaledCorrection (integralCorrection L) 1) ρ hρ z).val)
        E₁.symm hEhi (by simpa using hEh)
        (fun y => by
          have := congrArg Subtype.val (endpointIdentification_height P L ρ hρ (E₁.symm y))
          rw [Homeomorph.apply_symm_apply] at this
          exact this.symm) _ k h
      simpa using this

end ToricBlockShear
