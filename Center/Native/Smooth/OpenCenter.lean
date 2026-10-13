/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib
import Center.Native.Smooth.QuotientManifold
import Center.Native.CuspEndFundamentalGroup

/-!
# The smooth structure of the open center `X° = (ℍ × ℝ⁴)/Γ̃`

The total space `ℍ × ℝ⁴` is an open subset of `ℂ³ = ModelSpace` through the single chart
`totalChart : (z, v) ↦ (z, v₀ + i v₁, v₂ + i v₃)`, hence a real-analytic manifold modelled on
`ModelSpace` (`IsOpenEmbedding.singletonChartedSpace`).  Every element of the deck group `Γ̃` is an affine
lift `(z, v) ↦ (g · z, A v + c)` (`Center/Native/DeckGroupStructure.lean`) with `g ∈ Γ` acting by
a Möbius transformation of `SL(2, ℝ)`, so it is smooth in the chart; the deck action being free
and properly discontinuous (`isQuotientCoveringMap_openCenterMk`), the open center inherits the
quotient manifold structure of `Center/Native/Smooth/QuotientManifold.lean`
(`Lib`'s `CoveringQuotient.chartedSpace`).

Towards placeholder P4 (`Center/Native/Smooth/ClosedCenter.lean`).
-/

open Set Function Manifold Topology Complex

open scoped ContDiff UpperHalfPlane MatrixGroups

noncomputable section

namespace Center.Native

/-! ## The model space -/

/-- The model space `ModelSpace = ℂ³ ≅ ℝ⁶` of the native center's smooth structure. -/
abbrev ModelSpace := Fin 3 → ℂ

theorem finrank_V : Module.finrank ℝ ModelSpace = 6 := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]

/-- `ℝ⁴ ≅ ℂ × ℂ`, `v ↦ (v₀ + i v₁, v₂ + i v₃)`. -/
def fibreEquiv : E 4 ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun v => (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
       invFun := fun p => ![p.1.re, p.1.im, p.2.re, p.2.im]
       map_add' := fun v w => rfl
       map_smul' := fun a v =>
         Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
       left_inv := fun v => by
         funext i
         fin_cases i <;> rfl
       right_inv := fun p => by ext <;> simp } : E 4 ≃ₗ[ℝ] ℂ × ℂ)

@[simp] theorem fibreEquiv_apply (v : E 4) : fibreEquiv v = (⟨v 0, v 1⟩, ⟨v 2, v 3⟩) := rfl

@[simp] theorem fibreEquiv_symm_apply (p : ℂ × ℂ) :
    fibreEquiv.symm p = ![p.1.re, p.1.im, p.2.re, p.2.im] := rfl

/-- `ℂ × (ℂ × ℂ) ≅ ℂ³`. -/
def tripleEquiv : (ℂ × (ℂ × ℂ)) ≃L[ℝ] ModelSpace :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p => ![p.1, p.2.1, p.2.2]
       invFun := fun w => (w 0, w 1, w 2)
       map_add' := fun p q => by
         funext i
         fin_cases i <;> rfl
       map_smul' := fun a p => by
         funext i
         fin_cases i <;> rfl
       left_inv := fun p => rfl
       right_inv := fun w => by
         funext i
         fin_cases i <;> rfl } : (ℂ × (ℂ × ℂ)) ≃ₗ[ℝ] ModelSpace)

@[simp] theorem tripleEquiv_apply (p : ℂ × (ℂ × ℂ)) : tripleEquiv p = ![p.1, p.2.1, p.2.2] := rfl

@[simp] theorem tripleEquiv_symm_apply (w : ModelSpace) : tripleEquiv.symm w = (w 0, w 1, w 2) := rfl

/-! ## The chart of `ℍ × ℝ⁴` -/

/-- The chart `ℍ × ℝ⁴ → ℂ³`, `(z, v) ↦ (z, v₀ + i v₁, v₂ + i v₃)`. -/
def totalChart (p : Total 4) : ModelSpace := tripleEquiv ((p.1 : ℂ), fibreEquiv p.2)

theorem totalChart_eq : totalChart = tripleEquiv ∘ Prod.map ((↑) : ℍ → ℂ) fibreEquiv := rfl

theorem totalChart_isOpenEmbedding : IsOpenEmbedding totalChart := by
  rw [totalChart_eq]
  exact tripleEquiv.toHomeomorph.isOpenEmbedding.comp
    (UpperHalfPlane.isOpenEmbedding_coe.prodMap fibreEquiv.toHomeomorph.isOpenEmbedding)

@[simp] theorem totalChart_zero (p : Total 4) : totalChart p 0 = p.1 := rfl

theorem range_totalChart : range totalChart = {w : ModelSpace | 0 < (w 0).im} := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    show 0 < (totalChart p 0).im
    rw [totalChart_zero]
    exact p.1.im_pos
  · intro hw
    refine ⟨(⟨w 0, hw⟩, fibreEquiv.symm (w 1, w 2)), ?_⟩
    simp only [totalChart, ContinuousLinearEquiv.apply_symm_apply, tripleEquiv_apply]
    funext i
    fin_cases i <;> rfl

theorem isOpen_range_totalChart : IsOpen (range totalChart) :=
  totalChart_isOpenEmbedding.isOpen_range

/-- The charted structure of `ℍ × ℝ⁴`: the single chart `totalChart`. -/
instance instChartedSpaceTotal : ChartedSpace ModelSpace (Total 4) :=
  totalChart_isOpenEmbedding.singletonChartedSpace

instance instIsManifoldTotal : IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ (Total 4) :=
  totalChart_isOpenEmbedding.isManifold_singleton

theorem chartAt_total (p : Total 4) :
    chartAt ModelSpace p = totalChart_isOpenEmbedding.toOpenPartialHomeomorph totalChart := rfl

theorem contMDiff_totalChart :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞ totalChart := by
  intro p
  have h := contMDiffOn_chart (I := modelWithCornersSelf ℝ ModelSpace) (n := ∞) (x := p)
  rw [chartAt_total] at h
  exact (h.contMDiffAt (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => rfl)

section Criteria

variable {𝕜' : Type*} {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners ℝ F H)

/-- A map into `ℍ × ℝ⁴` is smooth iff its composite with the chart is. -/
theorem contMDiff_into_total_iff {g : N → Total 4} :
    ContMDiff I (modelWithCornersSelf ℝ ModelSpace) ∞ g ↔
      ContMDiff I (modelWithCornersSelf ℝ ModelSpace) ∞ (totalChart ∘ g) := by
  constructor
  · intro hg
    exact contMDiff_totalChart.comp hg
  · intro hg
    have hsymm := contMDiffOn_chart_symm (I := modelWithCornersSelf ℝ ModelSpace) (n := ∞)
      (x := Classical.arbitrary (Total 4))
    rw [chartAt_total] at hsymm
    have := hsymm.comp_contMDiff hg fun x => by
      simp only [IsOpenEmbedding.toOpenPartialHomeomorph_target, Function.comp_apply]
      exact mem_range_self _
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]
    exact totalChart_isOpenEmbedding.toOpenPartialHomeomorph_left_inv.symm

/-- A map into `ℍ × ℝ⁴` is smooth at a point iff its composite with the chart is. -/
theorem contMDiffAt_into_total_iff {g : N → Total 4} {x : N} :
    ContMDiffAt I (modelWithCornersSelf ℝ ModelSpace) ∞ g x ↔
      ContMDiffAt I (modelWithCornersSelf ℝ ModelSpace) ∞ (totalChart ∘ g) x := by
  constructor
  · intro hg
    exact contMDiff_totalChart.contMDiffAt.comp x hg
  · intro hg
    have hsymm := contMDiffOn_chart_symm (I := modelWithCornersSelf ℝ ModelSpace) (n := ∞)
      (x := Classical.arbitrary (Total 4))
    rw [chartAt_total] at hsymm
    have hmem : (totalChart_isOpenEmbedding.toOpenPartialHomeomorph totalChart).target ∈
        𝓝 ((totalChart ∘ g) x) := by
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact isOpen_range_totalChart.mem_nhds (mem_range_self _)
    have := (hsymm.contMDiffAt hmem).comp x hg
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply]
    exact totalChart_isOpenEmbedding.toOpenPartialHomeomorph_left_inv.symm

/-- A map out of `ℍ × ℝ⁴` is smooth when it factors through a map smooth on the image of the
chart. -/
theorem contMDiff_of_total {g : Total 4 → N} {G : ModelSpace → N}
    (hG : ContMDiffOn (modelWithCornersSelf ℝ ModelSpace) I ∞ G (range totalChart))
    (hg : ∀ p, g p = G (totalChart p)) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) I ∞ g := by
  have := hG.comp_contMDiff contMDiff_totalChart fun p => mem_range_self p
  exact this.congr fun p => hg p

end Criteria

/-! ## Möbius transformations are smooth on the upper half-plane -/

/-- The Möbius transformation of `m ∈ SL(2, ℝ)` on `ℂ`. -/
def mobius (m : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ((m 0 0 : ℝ) * w + (m 0 1 : ℝ)) / ((m 1 0 : ℝ) * w + (m 1 1 : ℝ))

theorem coe_sl_smul (m : SL(2, ℝ)) (z : ℍ) : ((m • z : ℍ) : ℂ) = mobius m z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [mobius]

theorem mobius_denom_ne_zero (m : SL(2, ℝ)) {w : ℂ} (hw : 0 < w.im) :
    (m 1 0 : ℝ) * w + (m 1 1 : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
  have hc : m 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h0 | h0
    · exact h0
    · exact absurd h0 hw.ne'
  have hre := congrArg Complex.re h
  simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re, hc, zero_add] at hre
  have hdet := m.2
  rw [Matrix.det_fin_two] at hdet
  simp only [hc, hre] at hdet
  norm_num at hdet

theorem contDiffOn_mobius (m : SL(2, ℝ)) : ContDiffOn ℝ ∞ (mobius m) {w : ℂ | 0 < w.im} := by
  have h : ContDiffOn ℂ ∞ (mobius m) {w : ℂ | 0 < w.im} := by
    refine ContDiffOn.div ?_ ?_ fun w hw => mobius_denom_ne_zero m hw
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
    · exact ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
  exact h.restrict_scalars ℝ

/-- Every element of `Γ` acts on `ℍ` through some matrix of `SL(2, ℝ)`. -/
theorem exists_sl_baseAction (g : Γ) : ∃ m : SL(2, ℝ), baseAction g = slToHomeo m := by
  induction g using Monoid.Coprod.induction_on with
  | inl x =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = Multiplicative.ofAdd 1 ^ k := ⟨_, Multiplicative.zmod_eq_pow x⟩
    refine ⟨ell₁ ^ k, ?_⟩
    rw [map_pow, ← a₁, map_pow, baseAction_a₁, map_pow]
  | inr x =>
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = Multiplicative.ofAdd 1 ^ k := ⟨_, Multiplicative.zmod_eq_pow x⟩
    refine ⟨ell₂ ^ k, ?_⟩
    rw [map_pow, ← a₂, map_pow, baseAction_a₂, map_pow]
  | mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨m', hm'⟩ := hy
    exact ⟨m * m', by rw [map_mul, map_mul, hm, hm']⟩

/-! ## The deck transformations are smooth -/

/-- The chart representation of an affine lift: `w ↦ (mobius m w₀, ψ (A ψ⁻¹(w₁, w₂) + c))`. -/
def affineChart (m : SL(2, ℝ)) (A : Matrix (Fin 4) (Fin 4) ℝ) (c : E 4) (w : ModelSpace) : ModelSpace :=
  tripleEquiv (mobius m (w 0), fibreEquiv (A.mulVec (fibreEquiv.symm (w 1, w 2)) + c))

theorem contDiffOn_affineChart (m : SL(2, ℝ)) (A : Matrix (Fin 4) (Fin 4) ℝ) (c : E 4) :
    ContDiffOn ℝ ∞ (affineChart m A c) (range totalChart) := by
  rw [range_totalChart]
  refine tripleEquiv.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
  · exact (contDiffOn_mobius m).comp (contDiff_apply ℝ ℂ 0).contDiffOn fun w hw => hw
  · refine ContDiff.contDiffOn ?_
    refine fibreEquiv.contDiff.comp ?_
    refine ContDiff.add ?_ contDiff_const
    refine (Matrix.mulVecLin A).toContinuousLinearMap.contDiff.comp ?_
    exact fibreEquiv.symm.contDiff.comp ((contDiff_apply ℝ ℂ 1).prodMk (contDiff_apply ℝ ℂ 2))

theorem totalChart_affineLift {e : Total 4 ≃ₜ Total 4} {g : Γ} {c : E 4}
    (he : paperData.IsAffineLift e g c) {m : SL(2, ℝ)} (hm : baseAction g = slToHomeo m)
    (p : Total 4) :
    totalChart (e p) = affineChart m (paperData.linRepReal g) c (totalChart p) := by
  rw [he.1 p, hm]
  simp only [affineChart, totalChart, tripleEquiv_apply, slToHomeo_apply, coe_sl_smul]
  congr 2

/-- Every deck transformation is smooth on `ℍ × ℝ⁴`. -/
theorem contMDiff_deck_smul (e : DeckGroup) :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞
      (fun p : Total 4 => e • p) := by
  obtain ⟨g, c, hgc⟩ := paperData.deckGroup_le_affineLift e.2
  obtain ⟨m, hm⟩ := exists_sl_baseAction g
  rw [contMDiff_into_total_iff]
  refine contMDiff_of_total (modelWithCornersSelf ℝ ModelSpace)
    (G := affineChart m (paperData.linRepReal g) c) (contDiffOn_affineChart m _ c).contMDiffOn
    fun p => ?_
  exact totalChart_affineLift hgc hm p

/-! ## The open center -/

/-- The charted structure of the open center: the covering quotient of `ℍ × ℝ⁴`. -/
instance instChartedSpaceOpenCenter : ChartedSpace ModelSpace OpenCenter :=
  CoveringQuotient.chartedSpace (E := ModelSpace) isQuotientCoveringMap_openCenterMk

instance instIsManifoldOpenCenter : IsManifold (modelWithCornersSelf ℝ ModelSpace) ∞ OpenCenter :=
  QuotientManifold.isManifold isQuotientCoveringMap_openCenterMk ∞ contMDiff_deck_smul

theorem contMDiff_openCenterMk :
    ContMDiff (modelWithCornersSelf ℝ ModelSpace) (modelWithCornersSelf ℝ ModelSpace) ∞ openCenterMk :=
  QuotientManifold.contMDiff_project isQuotientCoveringMap_openCenterMk ∞ contMDiff_deck_smul

end Center.Native

end
