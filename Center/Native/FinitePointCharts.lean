/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Center.Native.FinitePointQuotients
import Center.Native.RegularFibre
import Center.Native.BaseFaithful
import Center.Native.TorusInvariants

/-!
# The local charts at the two finite cone points

The two elliptic fixed points `p₁ = t₁ i` and `p₂ = i` of the `(3, 4, ∞)` triangle group on `ℍ`
(`point`, `point_values`, `generator_fixed`), the action of `Γ` on `ℍ` by orientation-preserving
smooth isometries (`action_isometry`, `action_smooth`, `action_orientation`), and the separation
properties of the closed total spaces and of the compactified base (`closed_t2`, `base_t2`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native UpperHalfPlane Topology TopologicalSpace
open Center.Native.FinitePoint
open scoped ContinuousMap Manifold ContDiff MatrixGroups

namespace Center.Native.FinitePoint.Charts

/-! ## The two base points -/

/-- The fixed points `p₁ = t₁ i` of `a₁` and `p₂ = i` of `a₂`. -/
def point (i : Fin 2) : ℍ :=
  if i = 0 then ⟨(Center.Native.t₁ : ℂ) * Complex.I, by simp [t₁_pos]⟩ else ⟨Complex.I, by simp⟩

theorem point_values : ((point 0 : ℍ) : ℂ) = ((Real.sqrt 3 * (1+Real.sqrt 2) : ℝ) : ℂ) * Complex.I ∧
    ((point 1 : ℍ) : ℂ) = Complex.I := by
  refine ⟨?_, ?_⟩ <;> simp [point, Center.Native.t₁]

theorem point_zero_coe : ((point 0 : ℍ) : ℂ) = (Center.Native.t₁ : ℂ) * Complex.I := by
  simp [point]

theorem point_one_coe : ((point 1 : ℍ) : ℂ) = Complex.I := by
  simp [point]

/-! ## The action of `Γ` on `ℍ` -/

theorem action_faithful : Function.Injective Center.Native.baseAction :=
  Center.Native.baseAction_injective

/-- Every element of `Γ` acts through a finite product of Möbius transformations of
`SL(2, ℝ)`; a property closed under composition and satisfied by every `slToHomeo m` holds for
every `baseAction g`. -/
theorem action_induction {P : (ℍ → ℍ) → Prop}
    (hsl : ∀ m : SL(2, ℝ), P (fun z => m • z))
    (hcomp : ∀ f g : ℍ → ℍ, P f → P g → P (f ∘ g)) (g : Γ) :
    P (Center.Native.baseAction g) := by
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₁, map_pow, baseAction_a₁, ← map_pow]
    exact hsl _
  | inr m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₂, map_pow, baseAction_a₂, ← map_pow]
    exact hsl _
  | mul x y hx hy =>
    rw [map_mul]
    have hmul : ⇑(Center.Native.baseAction x * Center.Native.baseAction y) =
        ⇑(Center.Native.baseAction x) ∘ ⇑(Center.Native.baseAction y) :=
      funext fun z => Homeomorph.mul_apply _ _ z
    rw [hmul]
    exact hcomp _ _ hx hy

theorem action_isometry (g : Γ) : Isometry (Center.Native.baseAction g) :=
  action_induction (P := fun f => Isometry f) (fun m => isometry_smul ℍ m)
    (fun _ _ hf hg => hf.comp hg) g

/-- The real-analytic manifold structure of `ℍ` underlying its complex one. -/
instance upperHalfPlane_isManifold_real : IsManifold 𝓘(ℝ, ℂ) ω ℍ :=
  UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton

/-- A complex-smooth map of `ℍ` is real-smooth. -/
theorem contMDiff_real_of_complex {f : ℍ → ℍ} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ⊤ f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f := by
  rw [contMDiff_iff] at hf ⊢
  refine ⟨hf.1, fun x y => ?_⟩
  exact (hf.2 x y).restrict_scalars ℝ

theorem sl_smul_eq_gl_smul (m : SL(2, ℝ)) :
    (fun z : ℍ => m • z) = fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z :=
  rfl

theorem action_smooth (g : Γ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (Center.Native.baseAction g) :=
  action_induction (P := fun f => ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f)
    (fun m => by
      rw [sl_smul_eq_gl_smul]
      exact contMDiff_real_of_complex (UpperHalfPlane.contMDiff_smul (by simp)))
    (fun _ _ hf hg => hf.comp hg) g

/-- The derivative of a map of `ℍ` is the real derivative of its extension through `ofComplex`. -/
theorem mfderiv_eq_fderiv_ofComplex (f : ℍ → ℍ) (p : ℍ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p =
      fderiv ℝ (fun z : ℂ => ((f (UpperHalfPlane.ofComplex z) : ℍ) : ℂ)) (p : ℂ) := by
  rw [hf.mfderiv]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem det_fderiv_sl_smul (m : SL(2, ℝ)) (p : ℍ) :
    0 < LinearMap.det (fderiv ℝ (fun z : ℂ =>
      (((Matrix.SpecialLinearGroup.mapGL ℝ m) • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (p : ℂ)).toLinearMap := by
  rw [(UpperHalfPlane.hasStrictFDerivAt_smul (Matrix.SpecialLinearGroup.mapGL ℝ m) p).hasFDerivAt.fderiv]
  have h := UpperHalfPlane.det_smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ m) p
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ m).det.val = 1 := by simp
  change 0 < (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ m) p).det
  rw [h, hdet]
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ m) p ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  simp only [one_pow, mul_one, sign_one, SignType.coe_one]
  positivity

theorem det_comp_pos (A B : ℂ →L[ℝ] ℂ) (hA : 0 < LinearMap.det A.toLinearMap)
    (hB : 0 < LinearMap.det B.toLinearMap) : 0 < LinearMap.det (A.comp B).toLinearMap := by
  have : (A.comp B).toLinearMap = A.toLinearMap.comp B.toLinearMap := rfl
  rw [this, LinearMap.det_comp]
  exact mul_pos hA hB

theorem action_orientation (g : Γ) (p : ℍ) :
    0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Center.Native.baseAction g) p).toLinearMap := by
  have key : ∀ g : Γ, ∀ p : ℍ,
      0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Center.Native.baseAction g) p).toLinearMap ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (Center.Native.baseAction g) := by
    intro g
    refine action_induction (P := fun f => ∀ p : ℍ,
      0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p).toLinearMap ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f) ?_ ?_ g
    · intro m p
      have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (fun z : ℍ => m • z) := by
        rw [sl_smul_eq_gl_smul]
        exact contMDiff_real_of_complex (UpperHalfPlane.contMDiff_smul (by simp))
      refine ⟨?_, hsm⟩
      rw [mfderiv_eq_fderiv_ofComplex _ _ (hsm.mdifferentiableAt (by simp)), sl_smul_eq_gl_smul]
      exact det_fderiv_sl_smul m p
    · intro f g hf hg p
      refine ⟨?_, (hf p).2.comp (hg p).2⟩
      rw [mfderiv_comp p ((hf (g p)).2.mdifferentiableAt (by simp)) ((hg p).2.mdifferentiableAt (by simp))]
      exact det_comp_pos _ _ (hf (g p)).1 (hg p).1
  exact (key g p).1

/-! ## Projection and separation -/

theorem closed_projection_square (ℓ : ℤ) (z : ℍ) (x : Torus 4) :
    toricProjection ℓ (Center.Native.fibreAt ℓ z x) = (baseMk z : CompactBase) :=
  Center.Native.toricProjection_fibreAt ℓ z x

instance closed_t2 (ℓ : ℤ) : T2Space (ToricClosed ℓ) :=
  Center.Native.toricClosed_t2Space ℓ

instance base_locallyCompact : LocallyCompactSpace BaseOrbifold :=
  (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).locallyCompactSpace

instance base_t2 : T2Space CompactBase :=
  inferInstance

/-! ## The generators fix the base points -/

theorem generator_fixed (i : Fin 2) : (if i=0 then a₁ else a₂) • point i = point i := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht : (Center.Native.t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [a₁_smul]
    apply UpperHalfPlane.ext
    rw [ell₁_smul_coe, point_zero_coe, div_eq_iff]
    · linear_combination ((√3 : ℝ) : ℂ) * (Center.Native.t₁ : ℂ) ^ 2 * Complex.I_sq
    · intro h
      have := congrArg Complex.re h
      simp at this
      exact t₁_pos.ne' this
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [a₂_smul]
    apply UpperHalfPlane.ext
    rw [ell₂_smul_coe, point_one_coe, div_eq_iff]
    · linear_combination Complex.I_sq
    · intro h
      have := congrArg Complex.re h
      simp at this

end Center.Native.FinitePoint.Charts

end
