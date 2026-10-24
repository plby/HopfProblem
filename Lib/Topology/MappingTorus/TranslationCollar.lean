/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.AffineUntwisting
import Lib.Topology.Collar.Extension
import Lib.Geometry.Manifold.Collar.Extension

/-!
# Cutting off a translation on a product collar

For an exactly covariant `v : ℝ → E` (`v (s + 1) = M v s`) and a cutoff `χ` of the collar
parameter, the maps `([x, s], r) ↦ ([x + [t χ(r) v(s)], s], r)` are homeomorphisms of
`A_{M,c} × J`, jointly continuous in `t`, smooth for smooth data, equal to the translation by
`[v]` where `χ = 1` and to the identity where `χ = 0`.  Conversely a translation joined to the
identity through translations has zero defect.

On an open end `A_{M,c} × (0, a)` of a Hausdorff space whose truncation `A_{M,c} × (0, d]` has
closed image, a translation family of zero class is cut off by a joint exact lift and extended by
the identity, continuously, and smoothly for smooth data.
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

/-! ### Open ends -/

/-- The translation section `s ↦ [μ v(s, r)]` of a scalar multiple of an exactly covariant
family at the parameter `r`. -/
def familyScaled (D : Data E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (μ : ℝ) (r : J) : D.Section :=
  ⟨⟨fun s => D.lattice.mkQ (μ • v (s, r)), D.lattice.continuous_mkQ.comp
    (continuous_const.smul (v.continuous.comp (continuous_id.prodMk continuous_const)))⟩,
    fun s => by
      change D.lattice.mkQ (μ • v (s + 1, r)) = D.fibreMonodromy (D.lattice.mkQ (μ • v (s, r)))
      rw [hv, fibreMonodromy_mk, D.monodromy.map_smul]⟩

/-- The cutoff `([x, s], r) ↦ ([x + [t χ(r) v(s, r)], s], r)` of an exactly covariant family. -/
def familyCutoff (D : Data E) (c : E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) (t : ℝ) :
    D.Total c × J ≃ₜ D.Total c × J where
  toFun z := (D.translation c (D.familyScaled v hv (t * χ z.2) z.2) z.1, z.2)
  invFun z := (D.translation c (D.familyScaled v hv (-t * χ z.2) z.2) z.1, z.2)
  left_inv z := by
    obtain ⟨z, r⟩ := z
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    simp only [translation_mk, Prod.mk.injEq, and_true]
    change D.point c (x + D.lattice.mkQ ((t * χ r) • v (s, r)) +
      D.lattice.mkQ ((-t * χ r) • v (s, r))) s = D.point c x s
    rw [add_assoc, ← map_add, ← add_smul, neg_mul, add_neg_cancel, zero_smul, map_zero, add_zero]
  right_inv z := by
    obtain ⟨z, r⟩ := z
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    simp only [translation_mk, Prod.mk.injEq, and_true]
    change D.point c (x + D.lattice.mkQ ((-t * χ r) • v (s, r)) +
      D.lattice.mkQ ((t * χ r) • v (s, r))) s = D.point c x s
    rw [add_assoc, ← map_add, ← add_smul, neg_mul, neg_add_cancel, zero_smul, map_zero, add_zero]
  continuous_toFun := by
    have h := (D.translation_joint c (P := J) (fun r => D.familyScaled v hv (t * χ r) r)
      (D.lattice.continuous_mkQ.comp ((continuous_const.mul (χ.continuous.comp continuous_fst)).smul
        (v.continuous.comp (continuous_snd.prodMk continuous_fst))))).1
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd
  continuous_invFun := by
    have h := (D.translation_joint c (P := J) (fun r => D.familyScaled v hv (-t * χ r) r)
      (D.lattice.continuous_mkQ.comp ((continuous_const.mul (χ.continuous.comp continuous_fst)).smul
        (v.continuous.comp (continuous_snd.prodMk continuous_fst))))).1
    exact (h.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

theorem familyCutoff_mk (D : Data E) (c : E) {J : Type*} [TopologicalSpace J] (v : C(ℝ × J, E))
    (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) (t : ℝ) (x : D.Fibre)
    (s : ℝ) (r : J) :
    D.familyCutoff c v hv χ t (D.point c x s, r) =
      (D.point c (x + D.lattice.mkQ ((t * χ r) • v (s, r))) s, r) :=
  rfl

/-- The family cutoff is jointly continuous with its inverses, and starts at the identity. -/
theorem familyCutoff_joint (D : Data E) (c : E) {J : Type*} [TopologicalSpace J]
    (v : C(ℝ × J, E)) (hv : ∀ s r, v (s + 1, r) = D.monodromy (v (s, r))) (χ : C(J, ℝ)) :
    Continuous (fun z : ℝ × (D.Total c × J) => D.familyCutoff c v hv χ z.1 z.2) ∧
      Continuous (fun z : ℝ × (D.Total c × J) => (D.familyCutoff c v hv χ z.1).symm z.2) ∧
      D.familyCutoff c v hv χ 0 = Homeomorph.refl _ := by
  have hf : ∀ σ : ℝ, Continuous (fun z : (ℝ × J) × ℝ =>
      (D.familyScaled v hv (σ * z.1.1 * χ z.1.2) z.1.2).1 z.2) := fun σ =>
    D.lattice.continuous_mkQ.comp (((continuous_const.mul (continuous_fst.comp continuous_fst)).mul
      (χ.continuous.comp (continuous_snd.comp continuous_fst))).smul
      (v.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  have h1 := (D.translation_joint c (P := ℝ × J)
    (fun p => D.familyScaled v hv (1 * p.1 * χ p.2) p.2) (hf 1)).1
  have h2 := (D.translation_joint c (P := ℝ × J)
    (fun p => D.familyScaled v hv (-1 * p.1 * χ p.2) p.2) (hf (-1))).1
  have hre : Continuous (fun z : ℝ × (D.Total c × J) => ((z.1, z.2.2), z.2.1)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)
  refine ⟨?_, ?_, ?_⟩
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
      change D.point c (x + D.lattice.mkQ ((0 * χ r) • v (s, r))) s = D.point c x s
      rw [zero_mul, zero_smul, map_zero, add_zero]
    · rfl

/-- On an open end whose truncation has closed image, a translation family of zero class is the
endpoint, near the end, of an isotopy which is the identity off the truncation and preserves
time and radius. -/
theorem joint_end_correction (D : Data E) [DiscreteTopology D.lattice] (c : E)
    {O : Type v} [TopologicalSpace O] [T2Space O]
    (a b d : ℝ) (hb : 0 < b) (hbd : b < d) (hda : d < a)
    (e : D.Total c × Ioo (0 : ℝ) a → O) (he : IsOpenEmbedding e)
    (hc : IsClosed (e '' {z | (z.2 : ℝ) ≤ d}))
    (f : C(ℝ × Ioo (0 : ℝ) a, D.Fibre))
    (hf : ∀ s r, f (s + 1, r) = D.fibreMonodromy (f (s, r)))
    (hz : D.defect (D.familySection f hf ⟨b, hb, lt_trans hbd hda⟩) = 0) :
    ∃ K : Collar.Isotopy O,
      (∀ x s (r : Ioo (0 : ℝ) a), (r : ℝ) ≤ b →
        K.maps 1 (e (D.point c x s, r)) = e (D.point c (x + f (s, r)) s, r)) ∧
      (∀ t y, y ∉ e '' {z | (z.2 : ℝ) ≤ d} → K.maps t y = y) ∧
      ∀ t x s r, ∃ x', K.maps t (e (D.point c x s, r)) = e (D.point c x' s, r) := by
  obtain ⟨w, hw, hwc⟩ := D.interval_joint_zero (Ioo (0 : ℝ) a) ordConnected_Ioo
    ⟨b, hb, lt_trans hbd hda⟩ f hf hz
  let χ : C(Ioo (0 : ℝ) a, ℝ) := ⟨fun r => min 1 (max 0 ((d - r) / (d - b))),
    continuous_const.min (continuous_const.max
      ((continuous_const.sub continuous_subtype_val).div_const _))⟩
  have hχ1 : ∀ r : Ioo (0 : ℝ) a, (r : ℝ) ≤ b → χ r = 1 := by
    intro r hr
    have : 1 ≤ (d - r) / (d - b) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    change min 1 (max 0 ((d - r) / (d - b))) = 1
    rw [max_eq_right (by linarith), min_eq_left this]
  have hχ0 : ∀ r : Ioo (0 : ℝ) a, d ≤ (r : ℝ) → χ r = 0 := by
    intro r hr
    have : (d - r) / (d - b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    change min 1 (max 0 ((d - r) / (d - b))) = 0
    rw [max_eq_left this, min_eq_right (by norm_num)]
  obtain ⟨hcont, hcont', hzero⟩ := D.familyCutoff_joint c w hwc χ
  have hval : Continuous (fun z : unitInterval × (D.Total c × Ioo (0 : ℝ) a) =>
      ((z.1 : ℝ), z.2)) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have heval : Continuous (fun z : unitInterval × (D.Total c × Ioo (0 : ℝ) a) =>
      D.familyCutoff c w hwc χ (z.1 : ℝ) z.2) := by
    have h := hcont.comp hval
    exact h
  have heval' : Continuous (fun z : unitInterval × (D.Total c × Ioo (0 : ℝ) a) =>
      (D.familyCutoff c w hwc χ (z.1 : ℝ)).symm z.2) := by
    have h := hcont'.comp hval
    exact h
  have hinit : D.familyCutoff c w hwc χ ((0 : unitInterval) : ℝ) = Homeomorph.refl _ := by
    rw [Set.Icc.coe_zero, hzero]
  let Jiso : Collar.Isotopy (D.Total c × Ioo (0 : ℝ) a) :=
    ⟨fun t => D.familyCutoff c w hwc χ t, heval, heval', hinit⟩
  have hr : ∀ t z, (Jiso.maps t z).2 = z.2 := fun t z => rfl
  have hs : ∀ t z, d ≤ (z.2 : ℝ) → Jiso.maps t z = z := by
    rintro t ⟨z, r⟩ hr
    obtain ⟨x, s, rfl⟩ := D.point_surjective c z
    change D.familyCutoff c w hwc χ t (D.point c x s, r) = (D.point c x s, r)
    rw [familyCutoff_mk, hχ0 r hr, mul_zero, zero_smul, map_zero, add_zero]
  obtain ⟨K, hK, hKo⟩ := Collar.open_end_extension a d (lt_trans hb hbd) hda e he hc Jiso hr hs
  refine ⟨K, fun x s r hrb => ?_, hKo, fun t x s r => ?_⟩
  · rw [hK]
    change e (D.familyCutoff c w hwc χ ((1 : unitInterval) : ℝ) (D.point c x s, r)) = _
    rw [Set.Icc.coe_one, familyCutoff_mk, hχ1 r hrb, mul_one, one_smul, hw]
  · rw [hK]
    exact ⟨_, rfl⟩

/-- A smooth cutoff of the radius, one up to `b` and zero from `d` on. -/
private def radialCutoff (b d : ℝ) (r : ℝ) : ℝ := Real.smoothTransition ((d - r) / (d - b))

private theorem radialCutoff_contDiff (b d : ℝ) : ContDiff ℝ ∞ (radialCutoff b d) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub contDiff_id).div_const _)

private theorem radialCutoff_one {b d r : ℝ} (hbd : b < d) (hr : r ≤ b) :
    radialCutoff b d r = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

private theorem radialCutoff_zero {b d r : ℝ} (hbd : b < d) (hr : d ≤ r) :
    radialCutoff b d r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The section `s ↦ [μ v(s, r)]` at a radius `r` of the open end. -/
private def endSection (D : Data E) {a : ℝ} (v : ℝ × ℝ → E)
    (hvs : ContinuousOn v (Set.univ ×ˢ Ioo (0 : ℝ) a))
    (hv : ∀ s r, r ∈ Ioo (0 : ℝ) a → v (s + 1, r) = D.monodromy (v (s, r))) (μ r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) a) : D.Section :=
  ⟨⟨fun s => D.lattice.mkQ (μ • v (s, r)), D.lattice.continuous_mkQ.comp
    (continuous_const.smul (hvs.comp_continuous (continuous_id.prodMk continuous_const)
      (fun s => ⟨Set.mem_univ _, hr⟩)))⟩, fun s => by
      change D.lattice.mkQ (μ • v (s + 1, r)) = D.fibreMonodromy (D.lattice.mkQ (μ • v (s, r)))
      rw [hv s r hr, fibreMonodromy_mk, D.monodromy.map_smul]⟩

/-- On an open end of a smooth manifold whose truncation has closed image, a smooth exactly
covariant family is the endpoint, near the end, of a smooth isotopy which is the identity off the
truncation and preserves time and radius. -/
theorem smooth_joint_end_correction (D : Data E) [DiscreteTopology D.lattice] (c : E)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w} [TopologicalSpace H] {O : Type*} [TopologicalSpace O] [ChartedSpace H O]
    (I : ModelWithCorners ℝ F H) [T2Space O]
    (a b d : ℝ) (hb : 0 < b) (hbd : b < d) (hda : d < a)
    (e : OpenPartialHomeomorph (D.Total c × ℝ) O)
    (he : e.source = Set.univ ×ˢ Ioo (0 : ℝ) a)
    (hes : ContMDiffOn ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) I ∞ e e.source)
    (heis : ContMDiffOn I ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) ∞ e.symm e.target)
    (hc : IsClosed (e '' {z | 0 < z.2 ∧ z.2 ≤ d}))
    (v : ℝ × ℝ → E) (hvs : ContDiffOn ℝ ∞ v (Set.univ ×ˢ Ioo (0 : ℝ) a))
    (hv : ∀ s r, r ∈ Ioo (0 : ℝ) a → v (s + 1, r) = D.monodromy (v (s, r))) :
    ∃ K : ℝ → O ≃ₜ O,
      K 0 = Homeomorph.refl O ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod I) I ∞ (fun z : ℝ × O => K z.1 z.2) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod I) I ∞ (fun z : ℝ × O => (K z.1).symm z.2) ∧
      (∀ x s r, 0 < r → r ≤ b →
        K 1 (e (D.point c x s, r)) = e (D.point c (x + D.lattice.mkQ (v (s, r))) s, r)) ∧
      (∀ t y, y ∉ e '' {z | 0 < z.2 ∧ z.2 ≤ d} → K t y = y) ∧
      ∀ t x s r, r ∈ Ioo (0 : ℝ) a → ∃ x',
        K t (e (D.point c x s, r)) = e (D.point c x' s, r) := by
  classical
  have hvc := hvs.continuousOn
  -- the cutoff on the end, in coordinates
  let Φ : ℝ → D.Total c × ℝ → D.Total c × ℝ := fun t w =>
    if hr : w.2 ∈ Ioo (0 : ℝ) a then
      (D.translation c (D.endSection v hvc hv (t * radialCutoff b d w.2) w.2 hr) w.1, w.2) else w
  have hΦ : ∀ t x s r (hr : r ∈ Ioo (0 : ℝ) a),
      Φ t (D.point c x s, r) = (D.point c (x + D.lattice.mkQ ((t * radialCutoff b d r) • v (s, r))) s, r) := by
    intro t x s r hr
    simp only [Φ, dif_pos hr]
    rfl
  have hΦ2 : ∀ t w, (Φ t w).2 = w.2 := by
    intro t w
    simp only [Φ]
    split_ifs <;> rfl
  have hΦinv : ∀ t w, Φ (-t) (Φ t w) = w := by
    rintro t ⟨z, r⟩
    by_cases hr : r ∈ Ioo (0 : ℝ) a
    · obtain ⟨x, s, rfl⟩ := D.point_surjective c z
      rw [hΦ t x s r hr, hΦ (-t) _ s r hr, add_assoc, ← map_add, ← add_smul, neg_mul,
        add_neg_cancel, zero_smul, map_zero, add_zero]
    · simp only [Φ, dif_neg hr]
  have hΦ0 : ∀ w, Φ 0 w = w := by
    rintro ⟨z, r⟩
    by_cases hr : r ∈ Ioo (0 : ℝ) a
    · obtain ⟨x, s, rfl⟩ := D.point_surjective c z
      rw [hΦ 0 x s r hr, zero_mul, zero_smul, map_zero, add_zero]
    · simp only [Φ, dif_neg hr]
  have hΦd : ∀ t w, d < w.2 → Φ t w = w := by
    rintro t ⟨z, r⟩ hr
    by_cases hra : r ∈ Ioo (0 : ℝ) a
    · obtain ⟨x, s, rfl⟩ := D.point_surjective c z
      rw [hΦ t x s r hra, radialCutoff_zero hbd hr.le, mul_zero, zero_smul, map_zero, add_zero]
    · simp only [Φ, dif_neg hra]
  have hsrc : ∀ t w, w ∈ e.source → Φ t w ∈ e.source := by
    intro t w hw
    rw [he] at hw ⊢
    exact ⟨Set.mem_univ _, by rw [hΦ2]; exact hw.2⟩
  -- the extension by the identity
  let G : ℝ → O → O := fun t y => if y ∈ e.target then e (Φ t (e.symm y)) else y
  have hGinv : ∀ t y, G (-t) (G t y) = y := by
    intro t y
    by_cases hy : y ∈ e.target
    · have h1 : Φ t (e.symm y) ∈ e.source := hsrc t _ (e.map_target hy)
      simp only [G, if_pos hy, if_pos (e.map_source h1), e.left_inv h1, hΦinv, e.right_inv hy]
    · simp only [G, if_neg hy]
  have hset : {z : D.Total c × ℝ | 0 < z.2 ∧ z.2 ≤ d} ⊆ e.source := by
    intro z hz
    rw [he]
    exact ⟨Set.mem_univ _, hz.1, lt_of_le_of_lt hz.2 hda⟩
  have hGd : ∀ t y, y ∉ e '' {z | 0 < z.2 ∧ z.2 ≤ d} → G t y = y := by
    intro t y hy
    by_cases hyt : y ∈ e.target
    · simp only [G, if_pos hyt]
      have hs := e.map_target hyt
      have hr : (e.symm y).2 ∈ Ioo (0 : ℝ) a := by rw [he] at hs; exact hs.2
      have hd : d < (e.symm y).2 := by
        by_contra hle
        exact hy ⟨e.symm y, ⟨hr.1, not_lt.mp hle⟩, e.right_inv hyt⟩
      rw [hΦd t _ hd, e.right_inv hyt]
    · simp only [G, if_neg hyt]
  have hproj : ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞
      (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) := (D.total_smooth c).2.contMDiff
  have hGsmooth : ContMDiff ((𝓘(ℝ, ℝ)).prod I) I ∞ (fun z : ℝ × O => G z.1 z.2) := by
    rintro ⟨t₀, y₀⟩
    by_cases hy₀ : y₀ ∈ e.target
    · have hw₀ : e.symm y₀ ∈ e.source := e.map_target hy₀
      have hr₀ : (e.symm y₀).2 ∈ Ioo (0 : ℝ) a := by rw [he] at hw₀; exact hw₀.2
      obtain ⟨p₀, hp₀⟩ := D.total_projection_surjective c (e.symm y₀).1
      have hloc := (D.total_smooth c).2 p₀
      set L := hloc.localInverse
      have hLsrc : (e.symm y₀).1 ∈ L.source := by
        rw [← hp₀]; exact hloc.localInverse_mem_source
      have hLp : L (e.symm y₀).1 = p₀ := by
        rw [← hp₀]; exact hloc.localInverse_left_inv hloc.localInverse_mem_target
      have hLat : ContMDiffAt (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ L (e.symm y₀).1 := by
        rw [← hp₀]; exact hloc.localInverse_contMDiffAt
      have hW : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) ∞
          (fun z : ℝ × O => e.symm z.2) (t₀, y₀) :=
        (heis.contMDiffAt (e.open_target.mem_nhds hy₀)).comp (t₀, y₀) contMDiffAt_snd
      have hR : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ)) ∞
          (fun z : ℝ × O => (e.symm z.2).2) (t₀, y₀) := contMDiffAt_snd.comp (t₀, y₀) hW
      have hP : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E × ℝ)) ∞
          (fun z : ℝ × O => L (e.symm z.2).1) (t₀, y₀) :=
        hLat.comp (t₀, y₀) (contMDiffAt_fst.comp (t₀, y₀) hW)
      have hX : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E)) ∞
          (fun z : ℝ × O => (L (e.symm z.2).1).1) (t₀, y₀) :=
        (contDiff_fst.contMDiff.contMDiffAt).comp (t₀, y₀) hP
      have hS : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ)) ∞
          (fun z : ℝ × O => (L (e.symm z.2).1).2) (t₀, y₀) :=
        (contDiff_snd.contMDiff.contMDiffAt).comp (t₀, y₀) hP
      have hvmem : ((L (e.symm y₀).1).2, (e.symm y₀).2) ∈ Set.univ ×ˢ Ioo (0 : ℝ) a :=
        ⟨Set.mem_univ _, hr₀⟩
      have hV : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E)) ∞
          (fun z : ℝ × O => v ((L (e.symm z.2).1).2, (e.symm z.2).2)) (t₀, y₀) :=
        ((hvs.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hvmem)).contMDiffAt).comp (t₀, y₀)
          (hS.prodMk_space hR)
      have hχ : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ)) ∞
          (fun z : ℝ × O => z.1 * radialCutoff b d (e.symm z.2).2) (t₀, y₀) := by
        have := contMDiffAt_fst.smul
          (((radialCutoff_contDiff b d).contMDiff.contMDiffAt).comp (t₀, y₀) hR)
        exact this
      have hXn := hX.add (hχ.smul hV)
      have hψ : ContMDiffAt ((𝓘(ℝ, ℝ)).prod I) ((𝓘(ℝ, E × ℝ)).prod (𝓘(ℝ, ℝ))) ∞
          (fun z : ℝ × O => (D.point c (D.lattice.mkQ ((L (e.symm z.2).1).1 +
            (z.1 * radialCutoff b d (e.symm z.2).2) • v ((L (e.symm z.2).1).2, (e.symm z.2).2)))
            (L (e.symm z.2).1).2, (e.symm z.2).2)) (t₀, y₀) :=
        ((hproj _).comp (t₀, y₀) (hXn.prodMk_space hS)).prodMk hR
      have hψsrc : (D.point c (D.lattice.mkQ ((L (e.symm y₀).1).1 +
            (t₀ * radialCutoff b d (e.symm y₀).2) • v ((L (e.symm y₀).1).2, (e.symm y₀).2)))
            (L (e.symm y₀).1).2, (e.symm y₀).2) ∈ e.source := by
        rw [he]; exact ⟨Set.mem_univ _, hr₀⟩
      have hE := (hes.contMDiffAt (e.open_source.mem_nhds hψsrc)).comp (t₀, y₀) hψ
      apply hE.congr_of_eventuallyEq
      have hopen : IsOpen (Prod.snd ⁻¹' (e.target ∩ e.symm ⁻¹' (Prod.fst ⁻¹' L.source)) :
          Set (ℝ × O)) :=
        (e.isOpen_inter_preimage_symm (L.open_source.preimage continuous_fst)).preimage
          continuous_snd
      filter_upwards [hopen.mem_nhds ⟨hy₀, hLsrc⟩] with z hz
      obtain ⟨hzt, hzL⟩ := hz
      change (if z.2 ∈ e.target then e (Φ z.1 (e.symm z.2)) else z.2) = _
      rw [if_pos hzt]
      simp only [Function.comp_apply]
      congr 1
      have hwr : (e.symm z.2).2 ∈ Ioo (0 : ℝ) a := by
        have := e.map_target hzt
        rw [he] at this
        exact this.2
      have hwz : (e.symm z.2).1 = D.point c (D.lattice.mkQ (L (e.symm z.2).1).1)
          (L (e.symm z.2).1).2 := (hloc.localInverse_right_inv hzL).symm
      have : e.symm z.2 = ((e.symm z.2).1, (e.symm z.2).2) := rfl
      rw [this, hwz, hΦ _ _ _ _ hwr, map_add]
      rw [← hwz]
    · have hy' : y₀ ∉ e '' {z | 0 < z.2 ∧ z.2 ≤ d} := by
        rintro ⟨w, hw, rfl⟩
        exact hy₀ (e.map_source (hset hw))
      have hopen : IsOpen (Set.univ ×ˢ (e '' {z | 0 < z.2 ∧ z.2 ≤ d})ᶜ : Set (ℝ × O)) :=
        isOpen_univ.prod hc.isOpen_compl
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds ⟨Set.mem_univ _, hy'⟩] with z hz
      exact hGd z.1 z.2 hz.2
  have hGcont : ∀ t, Continuous (G t) := fun t =>
    hGsmooth.continuous.comp (continuous_const.prodMk continuous_id)
  let K : ℝ → O ≃ₜ O := fun t =>
    { toFun := G t
      invFun := G (-t)
      left_inv := hGinv t
      right_inv := fun y => by
        have := hGinv (-t) y
        rwa [neg_neg] at this
      continuous_toFun := hGcont t
      continuous_invFun := hGcont (-t) }
  refine ⟨K, ?_, hGsmooth, ?_, ?_, hGd, ?_⟩
  · ext y
    change G 0 y = y
    by_cases hy : y ∈ e.target
    · simp only [G, if_pos hy, hΦ0, e.right_inv hy]
    · simp only [G, if_neg hy]
  · exact hGsmooth.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  · intro x s r hr0 hrb
    have hmem : (D.point c x s, r) ∈ e.source := by
      rw [he]; exact ⟨Set.mem_univ _, hr0, by linarith⟩
    change G 1 (e (D.point c x s, r)) = _
    simp only [G, if_pos (e.map_source hmem), e.left_inv hmem]
    rw [hΦ 1 x s r ⟨hr0, by linarith⟩, one_mul, radialCutoff_one hbd hrb, one_smul]
  · intro t x s r hr
    have hmem : (D.point c x s, r) ∈ e.source := by rw [he]; exact ⟨Set.mem_univ _, hr⟩
    refine ⟨x + D.lattice.mkQ ((t * radialCutoff b d r) • v (s, r)), ?_⟩
    change G t (e (D.point c x s, r)) = _
    simp only [G, if_pos (e.map_source hmem), e.left_inv hmem]
    rw [hΦ t x s r hr]

end MappingTorus.LatticeModel.Data

end
