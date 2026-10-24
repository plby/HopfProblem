/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.AffineUntwisting

/-!
# Cutting off a translation on a product collar

For an exactly covariant `v : ℝ → E` (`v (s + 1) = M v s`) and a cutoff `χ` of the collar
parameter, the maps `([x, s], r) ↦ ([x + [t χ(r) v(s)], s], r)` are homeomorphisms of
`A_{M,c} × J`, jointly continuous in `t`, smooth for smooth data, equal to the translation by
`[v]` where `χ = 1` and to the identity where `χ = 0`.  Conversely a translation joined to the
identity through translations has zero defect.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel.Data

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The translation section `s ↦ [λ v(s)]` of a scalar multiple of an exactly covariant `v`. -/
def scaledSection (D : Data E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    (μ : ℝ) : D.Section :=
  ⟨⟨fun s => D.lattice.mkQ (μ • v s), D.lattice.continuous_mkQ.comp
    (continuous_const.smul v.continuous)⟩, fun s => by
      change D.lattice.mkQ (μ • v (s + 1)) = D.fibreMonodromy (D.lattice.mkQ (μ • v s))
      rw [hv, fibreMonodromy_mk, D.monodromy.map_smul]⟩

theorem scaledSection_apply (D : Data E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    (μ s : ℝ) : (D.scaledSection v hv μ).1 s = D.lattice.mkQ (μ • v s) :=
  rfl

theorem scaledSection_neg (D : Data E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    (μ : ℝ) : -D.scaledSection v hv μ = D.scaledSection v hv (-μ) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  change -D.lattice.mkQ (μ • v s) = D.lattice.mkQ ((-μ) • v s)
  rw [neg_smul, map_neg]

/-- The cutoff isotopy `([x, s], r) ↦ ([x + [t χ(r) v(s)], s], r)` of a product collar. -/
def cutoff (D : Data E) (c : E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    {J : Type v} [TopologicalSpace J] (χ : C(J, ℝ)) (t : ℝ) :
    D.Total c × J ≃ₜ D.Total c × J where
  toFun z := (D.translation c (D.scaledSection v hv (t * χ z.2)) z.1, z.2)
  invFun z := (D.translation c (D.scaledSection v hv (-t * χ z.2)) z.1, z.2)
  left_inv z := by
    obtain ⟨z, r⟩ := z
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    simp only [translation_mk, scaledSection_apply, Prod.mk.injEq, and_true]
    rw [add_assoc, ← map_add, ← add_smul, neg_mul, add_neg_cancel, zero_smul, map_zero,
      add_zero]
  right_inv z := by
    obtain ⟨z, r⟩ := z
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    simp only [translation_mk, scaledSection_apply, Prod.mk.injEq, and_true]
    rw [add_assoc, ← map_add, ← add_smul, neg_mul, neg_add_cancel, zero_smul, map_zero,
      add_zero]
  continuous_toFun := by
    have h := (D.translation_joint c (P := J) (fun r => D.scaledSection v hv (t * χ r))
      (D.lattice.continuous_mkQ.comp ((continuous_const.mul (χ.continuous.comp continuous_fst)).smul
        (v.continuous.comp continuous_snd)))).1
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := by
    have h := (D.translation_joint c (P := J) (fun r => D.scaledSection v hv (-t * χ r))
      (D.lattice.continuous_mkQ.comp ((continuous_const.mul (χ.continuous.comp continuous_fst)).smul
        (v.continuous.comp continuous_snd)))).1
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

/-- The cutoff isotopy on representatives. -/
theorem cutoff_mk (D : Data E) (c : E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    {J : Type v} [TopologicalSpace J] (χ : C(J, ℝ)) (t : ℝ) (x : D.Fibre) (s : ℝ) (r : J) :
    D.cutoff c v hv χ t (D.point c x s, r) =
      (D.point c (x + D.lattice.mkQ ((t * χ r) • v s)) s, r) :=
  rfl

/-- The cutoff isotopy is jointly continuous with its inverses, starts at the identity, and is
inverted by negating the time. -/
theorem cutoff_joint (D : Data E) (c : E) (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s))
    {J : Type v} [TopologicalSpace J] (χ : C(J, ℝ)) :
    Continuous (fun z : ℝ × (D.Total c × J) => D.cutoff c v hv χ z.1 z.2) ∧
      Continuous (fun z : ℝ × (D.Total c × J) => (D.cutoff c v hv χ z.1).symm z.2) ∧
      D.cutoff c v hv χ 0 = Homeomorph.refl _ ∧
      ∀ t, (D.cutoff c v hv χ t).symm = D.cutoff c v hv χ (-t) := by
  have hf : ∀ σ : ℝ, Continuous (fun z : (ℝ × J) × ℝ =>
      (D.scaledSection v hv (σ * z.1.1 * χ z.1.2)).1 z.2) := fun σ =>
    D.lattice.continuous_mkQ.comp (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
      (χ.continuous.comp (continuous_snd.comp continuous_fst))).smul (v.continuous.comp continuous_snd))
  have h1 := (D.translation_joint c (P := ℝ × J)
    (fun p => D.scaledSection v hv (1 * p.1 * χ p.2)) (hf 1)).1
  have h2 := (D.translation_joint c (P := ℝ × J)
    (fun p => D.scaledSection v hv (-1 * p.1 * χ p.2)) (hf (-1))).1
  have hre : Continuous (fun z : ℝ × (D.Total c × J) => ((z.1, z.2.2), z.2.1)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  refine ⟨?_, ?_, ?_, fun t => ?_⟩
  · have := (h1.comp hre).prodMk (continuous_snd.comp continuous_snd)
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, one_mul]
    rfl
  · have := (h2.comp hre).prodMk (continuous_snd.comp continuous_snd)
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, neg_one_mul]
    rfl
  · ext ⟨z, r⟩
    · obtain ⟨x, s, rfl⟩ := D.point_surjective c z
      change D.point c (x + D.lattice.mkQ ((0 * χ r) • v s)) s = D.point c x s
      rw [zero_mul, zero_smul, map_zero, add_zero]
    · rfl
  · ext ⟨z, r⟩
    · rfl
    · rfl

/-- A translation joined to the identity through translations has zero defect. -/
theorem collar_converse (D : Data E) [DiscreteTopology D.lattice] (f : D.Section)
    (h : D.Isotopic f 0) : D.defect f = 0 := by
  rw [D.defect_isotopy f 0 h, ← defectHom_apply, map_zero]

attribute [local instance] totalChartedSpace

/-- For smooth data the cutoff isotopy is jointly smooth, with its inverses. -/
theorem cutoff_smooth (D : Data E) [DiscreteTopology D.lattice] (c : E)
    (v : C(ℝ, E)) (hv : ∀ s, v (s + 1) = D.monodromy (v s)) (hvs : ContDiff ℝ ∞ v)
    (χ : C(ℝ, ℝ)) (hχ : ContDiff ℝ ∞ χ) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ)))) ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × (D.Total c × ℝ) => D.cutoff c v hv χ z.1 z.2) ∧
    ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ)))) ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : ℝ × (D.Total c × ℝ) => (D.cutoff c v hv χ z.1).symm z.2) := by
  have hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))))
      (((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))).prod (𝓘(ℝ, E × ℝ))) ∞
      (fun z : ℝ × (D.Total c × ℝ) => ((z.1, z.2.2), z.2.1)) :=
    (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_snd)
  have hf : ∀ σ : ℝ, ContMDiff ((((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, E)) ∞
      (fun z : (ℝ × ℝ) × ℝ => (D.scaledSection v hv (σ * z.1.1 * χ z.1.2)).1 z.2) := by
    intro σ
    apply (D.lattice_smooth).2.1.comp
    have h1 : ContMDiff ((((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
        (fun z : (ℝ × ℝ) × ℝ => σ * z.1.1 * χ z.1.2) := by
      have hA : ContMDiff ((((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
          (fun z : (ℝ × ℝ) × ℝ => z.1.1) := contMDiff_fst.comp contMDiff_fst
      have hB : ContMDiff ((((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
          (fun z : (ℝ × ℝ) × ℝ => χ z.1.2) :=
        hχ.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)
      have hc : ContMDiff ((((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ)) ∞
          (fun _ : (ℝ × ℝ) × ℝ => σ) := contMDiff_const
      have := (hc.smul hA).smul hB
      convert this using 1
      funext z
      simp [smul_eq_mul]
    exact h1.smul (hvs.contMDiff.comp contMDiff_snd)
  have h1 := (D.translation_smooth c ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
    (fun p : ℝ × ℝ => D.scaledSection v hv (1 * p.1 * χ p.2)) (hf 1)).1
  have h2 := (D.translation_smooth c ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
    (fun p : ℝ × ℝ => D.scaledSection v hv (-1 * p.1 * χ p.2)) (hf (-1))).1
  constructor
  · have := (h1.comp hψ).prodMk (contMDiff_snd.comp contMDiff_snd)
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, one_mul]
    rfl
  · have := (h2.comp hψ).prodMk (contMDiff_snd.comp contMDiff_snd)
    refine this.congr fun z => ?_
    simp only [Function.comp_apply, neg_one_mul]
    rfl

/-- The cutoff isotopy equals the translation by `[v]` where `χ = 1` and the identity where
`χ = 0`. -/
theorem cutoff_boundary (D : Data E) (c : E) (f : D.Section) (v : C(ℝ, E))
    (hv : ∀ s, v (s + 1) = D.monodromy (v s)) (hl : ∀ s, D.lattice.mkQ (v s) = f.1 s)
    (χ : C(ℝ, ℝ)) (r : ℝ) (z : D.Total c) :
    (χ r = 1 → D.cutoff c v hv χ 1 (z, r) = (D.translation c f z, r)) ∧
      (χ r = 0 → ∀ t, D.cutoff c v hv χ t (z, r) = (z, r)) := by
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  constructor
  · intro h1
    rw [cutoff_mk, translation_mk, h1, mul_one, one_smul, hl]
  · intro h0 t
    rw [cutoff_mk, h0, mul_zero, zero_smul, map_zero, add_zero]

end MappingTorus.LatticeModel.Data

end
