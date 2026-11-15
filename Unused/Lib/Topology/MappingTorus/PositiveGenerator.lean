/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.MappingTorus.Basic

/-!
# Mapping tori presented by a positive generator

If a quotient map `q : T × ℝ → Y` identifies `(x, s)` with `(g x, s + 1)` and with nothing else,
then `Y` is homeomorphic to the mapping torus of `g⁻¹` by `q (x, s) ↦ mk g⁻¹ (s, x)`
(`homeomorphOfPositiveGenerator`, with `homeomorphOfPositiveGenerator_spec`).

Nothing in the project uses these declarations; the final section of
`Lib.Topology.MappingTorus.Basic` is moved here verbatim (receipt
`Lib/reports/complex-C6/COMPLEX-C6-STAGE6.md`, "Dead-annulus archive packet — 2026-11-02").
-/

@[expose] public section

open Set Function Filter Manifold Topology

open scoped ContinuousMap

noncomputable section

/-! ### Mapping tori presented by a positive generator -/

namespace MappingTorus

universe u v

private theorem symm_zpow_neg {T : Type u} [TopologicalSpace T] (g : T ≃ₜ T) (n : ℤ) :
    g.symm ^ (-n) = g ^ n := by
  rw [show g.symm = g⁻¹ from rfl, inv_zpow', neg_neg]

/-- The relation `(x, s) ~ (gⁿ x, s + n)` is the deck relation of the mapping torus of `g⁻¹`
after swapping the factors. -/
private theorem positiveGenerator_rel {T : Type u} [TopologicalSpace T]
    {Q : Type v} (g : T ≃ₜ T) (q : T × ℝ → Q)
    (hf : ∀ x y : T × ℝ, q x = q y ↔
      ∃ n : ℤ, y.1 = (g ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ)) (x y : T × ℝ) :
    q x = q y ↔ mk g.symm (x.2, x.1) = mk g.symm (y.2, y.1) := by
  rw [hf, mk_eq_mk_iff]
  simp only [symm_zpow_neg]
  constructor <;> rintro ⟨n, h1, h2⟩ <;> exact ⟨n, h2, h1⟩

variable {T : Type u} [TopologicalSpace T] {Q : Type v} [TopologicalSpace Q] in
private theorem positiveGenerator_fwd (g : T ≃ₜ T) (q : T × ℝ → Q) (hq : IsOpenQuotientMap q)
    (hf : ∀ x y : T × ℝ, q x = q y ↔
      ∃ n : ℤ, y.1 = (g ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ)) (p : T × ℝ) :
    mk g.symm ((hq.surjective (q p)).choose.2, (hq.surjective (q p)).choose.1) =
      mk g.symm (p.2, p.1) :=
  (positiveGenerator_rel g q hf _ _).1 (hq.surjective (q p)).choose_spec

variable {T : Type u} [TopologicalSpace T] {Q : Type v} in
private theorem positiveGenerator_bwd (g : T ≃ₜ T) (q : T × ℝ → Q)
    (hf : ∀ x y : T × ℝ, q x = q y ↔
      ∃ n : ℤ, y.1 = (g ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ)) (r : ℝ × T) :
    q ((mk_surjective g.symm (mk g.symm r)).choose.2, (mk_surjective g.symm (mk g.symm r)).choose.1) =
      q (r.2, r.1) :=
  (positiveGenerator_rel g q hf _ _).2 (mk_surjective g.symm (mk g.symm r)).choose_spec

/-- A space `Q` presented as the quotient of `T × ℝ` by the positive generator
`(x, s) ↦ (g x, s + 1)` is homeomorphic to the mapping torus of `g⁻¹`, by `[x, s] ↦ [s, x]`. -/
def homeomorphOfPositiveGenerator {T : Type u} [TopologicalSpace T]
    {Q : Type v} [TopologicalSpace Q] (g : T ≃ₜ T) (q : T × ℝ → Q)
    (hq : IsOpenQuotientMap q)
    (hf : ∀ x y : T × ℝ, q x = q y ↔
      ∃ n : ℤ, y.1 = (g ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ)) :
    Q ≃ₜ Torus g.symm where
  toFun z := mk g.symm ((hq.surjective z).choose.2, (hq.surjective z).choose.1)
  invFun w := q ((mk_surjective g.symm w).choose.2, (mk_surjective g.symm w).choose.1)
  left_inv z := by
    obtain ⟨p, rfl⟩ := hq.surjective z
    change q ((mk_surjective g.symm (mk g.symm ((hq.surjective (q p)).choose.2,
      (hq.surjective (q p)).choose.1))).choose.2, _) = q p
    have h := positiveGenerator_bwd g q hf ((hq.surjective (q p)).choose.2,
      (hq.surjective (q p)).choose.1)
    refine h.trans ?_
    exact (hq.surjective (q p)).choose_spec
  right_inv w := by
    obtain ⟨r, rfl⟩ := mk_surjective g.symm w
    change mk g.symm ((hq.surjective (q ((mk_surjective g.symm (mk g.symm r)).choose.2,
      (mk_surjective g.symm (mk g.symm r)).choose.1))).choose.2, _) = mk g.symm r
    refine (positiveGenerator_fwd g q hq hf _).trans ?_
    exact (mk_surjective g.symm (mk g.symm r)).choose_spec
  continuous_toFun := by
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have : (fun z => mk g.symm ((hq.surjective z).choose.2, (hq.surjective z).choose.1)) ∘ q =
        fun p => mk g.symm (p.2, p.1) := funext (positiveGenerator_fwd g q hq hf)
    rw [this]
    exact (mk_continuous g.symm).comp (continuous_snd.prodMk continuous_fst)
  continuous_invFun := by
    refine ((mk_open g.symm).isQuotientMap (mk_continuous g.symm)
      (mk_surjective g.symm)).continuous_iff.2 ?_
    have : (fun w => q ((mk_surjective g.symm w).choose.2, (mk_surjective g.symm w).choose.1)) ∘
        mk g.symm = fun r => q (r.2, r.1) := funext (positiveGenerator_bwd g q hf)
    rw [this]
    exact hq.continuous.comp (continuous_snd.prodMk continuous_fst)

/-- The positive-generator homeomorphism is `[x, s] ↦ [s, x]` in both directions, lies over the
circle coordinate `[s]`, and is the only homeomorphism with this representative formula. -/
theorem homeomorphOfPositiveGenerator_spec {T : Type u} [TopologicalSpace T]
    {Q : Type v} [TopologicalSpace Q] (g : T ≃ₜ T) (q : T × ℝ → Q)
    (hq : IsOpenQuotientMap q)
    (hf : ∀ x y : T × ℝ, q x = q y ↔
      ∃ n : ℤ, y.1 = (g ^ n) x.1 ∧ y.2 = x.2 + (n : ℝ)) :
    (∀ x s, homeomorphOfPositiveGenerator g q hq hf (q (x,s)) = mk g.symm (s,x)) ∧
    (∀ x s, (homeomorphOfPositiveGenerator g q hq hf).symm (mk g.symm (s,x)) = q (x,s)) ∧
    (∀ x s, base g.symm (homeomorphOfPositiveGenerator g q hq hf (q (x,s))) = (s : _root_.MappingTorus.Circle)) ∧
    ∀ b : Q ≃ₜ Torus g.symm,
      (∀ x s, b (q (x,s)) = mk g.symm (s,x)) → b = homeomorphOfPositiveGenerator g q hq hf := by
  have h1 : ∀ x s, homeomorphOfPositiveGenerator g q hq hf (q (x,s)) = mk g.symm (s,x) :=
    fun x s => positiveGenerator_fwd g q hq hf (x, s)
  refine ⟨h1, fun x s => ?_, fun x s => by rw [h1, base_mk], fun b hb => ?_⟩
  · rw [Homeomorph.symm_apply_eq, h1]
  · ext z
    obtain ⟨⟨x, s⟩, rfl⟩ := hq.surjective z
    rw [hb, h1]

end MappingTorus
