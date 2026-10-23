/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineSection

/-!
# Changes of the horizontal splitting

Translating `B × V` by a real smooth map `t : B → V`, `(b, x) ↦ (b, x + t b)`
(`affineTranslation`), changes the split structure `(i, J_b)` of the period family: its
differential is `(v, u) ↦ (v, u + dt_b v)` (`affineTranslation_differentials`), and the
transported tensor is `(v, u) ↦ (i v, J_b u + J_b (dt_b v) - dt_b (i v))`
(`translatedTensor_formula`). It is again the split structure exactly when `dt_b ∘ i = J_b ∘ dt_b`
for all `b`, that is, when `t` is a holomorphic affine section (`translatedTensor_split_iff`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

section

/-- The translated split structure, expanded. -/
theorem pullback_split_formula {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (D : E →L[ℝ] V) (v : E) (u : V) :
    (Complex.I • v, J (u+D v)-D (Complex.I • v)) =
      (Complex.I • v, J u+J (D v)-D (Complex.I • v)) := by
  rw [map_add]

/-- The translated split structure is the split structure exactly when `D` intertwines `i` and
`J`. -/
theorem pullback_split_iff {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (D : E →L[ℝ] V) :
    (∀ v u, J (u+D v)-D (Complex.I • v) = J u) ↔
      ∀ v, D (Complex.I • v) = J (D v) := by
  constructor
  · intro h v
    have h0 := h v 0
    rw [zero_add, map_zero, sub_eq_zero] at h0
    exact h0.symm
  · intro h v u
    rw [map_add, h v]
    abel

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

omit fdE fdV fdW fdF in
/-- A real smooth map into a vector space is continuous. -/
theorem smooth_continuous (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t) : Continuous t := by
  let _i := a.charts
  exact ContMDiff.continuous (ht : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ t)

omit fdE fdV fdW fdF in
/-- The fibrewise translation `(b, x) ↦ (b, x + t b)` by a real smooth map. -/
def affineTranslation (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t) : (B × V) ≃ₜ (B × V) where
  toFun p := (p.1, p.2 + t p.1)
  invFun p := (p.1, p.2 - t p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun :=
    continuous_fst.prodMk (continuous_snd.add ((smooth_continuous t ht).comp continuous_fst))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_snd.sub ((smooth_continuous t ht).comp continuous_fst))

omit fdW fdF in
theorem affineTranslation_apply_symm (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t) (b : B) (x : V) :
    affineTranslation (a := a) t ht (b,x) = (b,x+t b) ∧
    (affineTranslation (a := a) t ht).symm (b,x) = (b,x-t b) := ⟨rfl, rfl⟩

omit fdW fdF in
/-- The differentials of the translation and of its inverse. -/
theorem affineTranslation_differentials (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t) (b : B) (x : V) :
    letI := a.charts
    letI := realProductCharts (V := V) a
    (∀ (v : E) (u : V),
      mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) (affineTranslation (a := a) t ht) (b,x) (v,u) =
        (v,u+(NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b v)))) ∧
    (∀ (v : E) (u : V),
      mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) (affineTranslation (a := a) t ht).symm
        (affineTranslation (a := a) t ht (b,x)) (v,u) =
        (v,u-(NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b v)))) := by
  let _i := a.charts
  let _r := realProductCharts (V := V) a
  have ht' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ t := ht
  have htd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) t b := (ht' b).mdifferentiableAt (by simp)
  refine ⟨fun v u => ?_, fun v u => ?_⟩
  · have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) (b, x)
    have h2 := hasMFDerivAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) (b, x)
    have h3 := htd.hasMFDerivAt.comp (b, x) h1
    have h5 := h1.prodMk (h2.add h3)
    rw [modelWithCornersSelf_prod]
    have h6 : HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) (𝓘(ℝ, E).prod 𝓘(ℝ, V))
        (fun p : B × V => (p.1, p.2 + t p.1)) (b, x) _ := h5
    exact (congrArg (fun L => L (v, u)) h6.mfderiv).trans rfl
  · have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) (b, x + t b)
    have h2 := hasMFDerivAt_snd (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, V)) (b, x + t b)
    have h3 := htd.hasMFDerivAt.comp (b, x + t b) h1
    have h5 := h1.prodMk (h2.sub h3)
    rw [modelWithCornersSelf_prod]
    have h6 : HasMFDerivAt (𝓘(ℝ, E).prod 𝓘(ℝ, V)) (𝓘(ℝ, E).prod 𝓘(ℝ, V))
        (fun p : B × V => (p.1, p.2 - t p.1)) (b, x + t b) _ := h5
    exact (congrArg (fun L => L (v, u)) h6.mfderiv).trans rfl

/-- The split structure transported by the translation. -/
def translatedTensor (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t)
    (p : B × V) (vu : E × V) : E × V :=
  letI := a.charts
  letI := realProductCharts (V := V) a
  let T := affineTranslation (a := a) t ht
  let dT := mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) T p vu
  mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) T.symm (T p)
    (Complex.I • dT.1,fibreJ P (T p).1 dT.2)

/-- The transported split structure in terms of the differential of `t`. -/
theorem translatedTensor_formula (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t)
    (b : B) (x : V) (v : E) (u : V) :
    letI := a.charts
    translatedTensor P t ht (b,x) (v,u) =
      (Complex.I • v, fibreJ P b u + fibreJ P b ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b v))) -
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b (Complex.I • v)))) := by
  let _i := a.charts
  let _r := realProductCharts (V := V) a
  obtain ⟨h1, h2⟩ := affineTranslation_differentials (a := a) t ht b x
  show mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) (affineTranslation (a := a) t ht).symm
      (affineTranslation (a := a) t ht (b, x))
      (Complex.I • (mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) (affineTranslation (a := a) t ht) (b, x)
        (v, u)).1, fibreJ P b (mfderiv 𝓘(ℝ, E × V) 𝓘(ℝ, E × V)
          (affineTranslation (a := a) t ht) (b, x) (v, u)).2) = _
  rw [h1, h2, map_add]

/-- The transported split structure is the split structure exactly when `t` is a holomorphic
affine section. -/
theorem translatedTensor_split_iff (t : B → V)
    (ht : Smooth a.charts (inferInstance : ChartedSpace V V) t) :
    (∀ (b : B) (x : V) (v : E) (u : V),
      translatedTensor P t ht (b,x) (v,u) = (Complex.I • v,fibreJ P b u)) ↔
      HolomorphicAffineSection (a := a) P id t := by
  let _i := a.charts
  have hid : Hol a.charts a.charts id := contMDiff_id
  rw [affineSection_iff_differential (E := E) (V := V) (W := W) (F := F) P id hid t ht]
  constructor
  · intro h b v
    have h0 := h b 0 v 0
    rw [translatedTensor_formula P t ht b 0 v 0] at h0
    have h0' := congrArg Prod.snd h0
    simp only [map_zero, zero_add, sub_eq_zero] at h0'
    exact h0'.symm
  · intro h b x v u
    rw [translatedTensor_formula P t ht b x v u]
    refine Prod.ext rfl ?_
    have e : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b (Complex.I • v)) : V) =
        fibreJ P b (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t b)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) t b v)) := h b v
    rw [e]
    abel

end

end ComplexGeometry

end
