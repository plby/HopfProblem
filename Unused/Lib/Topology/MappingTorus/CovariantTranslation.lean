/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.MappingTorus.Basic

/-!
# Covariant translations of an affine mapping torus

Let `π : V → T` be a continuous additive map from a real topological vector space to an abelian
topological group, `A` a continuous linear automorphism of `V` and `L` a continuous additive
automorphism of `T` with `L ∘ π = π ∘ A`, and let `g = L + π c` be the affine automorphism of `T`
with translation part `π c`. A continuous section `σ : ℝ × Z → V` which is covariant,
`σ (s + 1, z) = A (σ (s, z))`, translates the mapping torus of `g⁻¹`, fibrewise over a parameter
space `Z`: `[s, x] ↦ [s, x + π (u σ (s, z))]` is well defined, and for real `u` these maps form a
continuous one-parameter group of homeomorphisms of `Torus g⁻¹ × Z` over the circle and over `Z`.
-/

@[expose] public section

noncomputable section

open Set Function Topology

universe u v w

namespace MappingTorus

section CovariantTranslation

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  {T : Type v} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  {Z : Type w} [TopologicalSpace Z]
  (π : V →+ T) (A : V ≃L[ℝ] V) (L : ContinuousAddEquiv T T) (c : V)

/-- The affine automorphism `x ↦ L x + π c` of `T`. -/
def covariantAffineHomeomorph : T ≃ₜ T := L.toHomeomorph.trans (Homeomorph.addRight (π c))

/-- The translation of `Torus g⁻¹ × Z` by `u` times a covariant section `σ`:
`([s, x], z) ↦ ([s, x + π (u σ (s, z))], z)`. -/
def covariantTranslation (hπ : Continuous π) (hL : ∀ v, L (π v) = π (A v)) (σ : ℝ × Z → V) (hσ : Continuous σ)
    (hc : ∀ s z, σ (s+1,z) = A (σ (s,z))) (u : ℝ) :
    (Torus (covariantAffineHomeomorph π L c).symm × Z) ≃ₜ
    (Torus (covariantAffineHomeomorph π L c).symm × Z) :=
  -- the translation is invariant under the deck relation of the mapping torus of `g⁻¹`
  have wd : ∀ (u : ℝ) (z : Z) (a b : ℝ × T),
      (orbitSetoid (covariantAffineHomeomorph π L c).symm).r a b →
      mk (covariantAffineHomeomorph π L c).symm (a.1, a.2 + π (u • σ (a.1, z))) =
        mk (covariantAffineHomeomorph π L c).symm (b.1, b.2 + π (u • σ (b.1, z))) := by
    intro u z a b hab
    set g := covariantAffineHomeomorph π L c
    let F : ℝ × T → Torus g.symm := fun r => mk g.symm (r.1, r.2 + π (u • σ (r.1, z)))
    have hg : ∀ x, g x = L x + π c := fun _ => rfl
    have hz : g.symm ^ (-1 : ℤ) = g := by
      rw [show g.symm = g⁻¹ from rfl, inv_zpow', neg_neg, zpow_one]
    have hstep : ∀ r, F (deck g.symm 1 r) = F r := by
      rintro ⟨s, x⟩
      have hd : deck g.symm 1 (s, x) = (s + 1, g x) := by
        simp only [deck, Int.cast_one, hz]
      simp only [F, hd]
      have : g x + π (u • σ (s + 1, z)) = g (x + π (u • σ (s, z))) := by
        rw [hg, hg, hc, ← map_smul, map_add L, hL]
        abel
      rw [this, mk_add_one, Homeomorph.symm_apply_apply]
    have hstep' : ∀ r, F (deck g.symm (-1) r) = F r := fun r => by
      rw [← hstep (deck g.symm (-1) r), ← deck_add, add_neg_cancel, deck_zero]
    obtain ⟨n, rfl⟩ := hab
    change F a = F (deck g.symm n a)
    induction n using Int.induction_on with
    | zero => rw [deck_zero]
    | succ n ih => rw [add_comm, deck_add, hstep, ih]
    | pred n ih => rw [sub_eq_add_neg, add_comm, deck_add, hstep', ih]
  { toFun p := (Quotient.lift (s := orbitSetoid (covariantAffineHomeomorph π L c).symm)
      (fun r : ℝ × T => mk (covariantAffineHomeomorph π L c).symm (r.1, r.2 + π (u • σ (r.1, p.2))))
      (wd u p.2) p.1, p.2)
    invFun p := (Quotient.lift (s := orbitSetoid (covariantAffineHomeomorph π L c).symm)
      (fun r : ℝ × T => mk (covariantAffineHomeomorph π L c).symm (r.1, r.2 + π ((-u) • σ (r.1, p.2))))
      (wd (-u) p.2) p.1, p.2)
    left_inv p := by
      obtain ⟨w, z⟩ := p
      obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective _ w
      change (mk _ (s, (x + π (u • σ (s, z))) + π ((-u) • σ (s, z))), z) = (mk _ (s, x), z)
      rw [neg_smul, map_neg, add_neg_cancel_right]
    right_inv p := by
      obtain ⟨w, z⟩ := p
      obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective _ w
      change (mk _ (s, (x + π ((-u) • σ (s, z))) + π (u • σ (s, z))), z) = (mk _ (s, x), z)
      rw [neg_smul, map_neg, neg_add_cancel_right]
    continuous_toFun := by
      have hq : IsOpenQuotientMap (Prod.map (mk (covariantAffineHomeomorph π L c).symm) (id : Z → Z)) :=
        IsOpenQuotientMap.prodMap ⟨mk_surjective _, mk_continuous _, mk_open _⟩ IsOpenQuotientMap.id
      refine hq.continuous_comp_iff.1 ?_
      exact ((mk_continuous _).comp (continuous_fst.comp continuous_fst |>.prodMk
        ((continuous_snd.comp continuous_fst).add (hπ.comp
          (continuous_const.smul (hσ.comp ((continuous_fst.comp continuous_fst).prodMk
            continuous_snd))))))).prodMk continuous_snd
    continuous_invFun := by
      have hq : IsOpenQuotientMap (Prod.map (mk (covariantAffineHomeomorph π L c).symm) (id : Z → Z)) :=
        IsOpenQuotientMap.prodMap ⟨mk_surjective _, mk_continuous _, mk_open _⟩ IsOpenQuotientMap.id
      refine hq.continuous_comp_iff.1 ?_
      exact ((mk_continuous _).comp (continuous_fst.comp continuous_fst |>.prodMk
        ((continuous_snd.comp continuous_fst).add (hπ.comp
          (continuous_const.smul (hσ.comp ((continuous_fst.comp continuous_fst).prodMk
            continuous_snd))))))).prodMk continuous_snd }

/-- The covariant translations: the representative formula, inverse `u ↦ -u`, identity at `0`,
additivity, joint continuity of the maps and their inverses in `(u, p)`, and preservation of the
parameter in `Z` and of the circle coordinate. -/
theorem covariantTranslation_spec (hπ : Continuous π) (hL : ∀ v, L (π v) = π (A v)) (σ : ℝ × Z → V) (hσ : Continuous σ)
    (hc : ∀ s z, σ (s+1,z) = A (σ (s,z))) :
    let g := covariantAffineHomeomorph π L c
    let I := covariantTranslation π A L c hπ hL σ hσ hc
    (∀ u s x z, I u (mk g.symm (s,x),z) =
      (mk g.symm (s,x + π (u • σ (s,z))),z)) ∧
    (∀ u, (I u).symm = I (-u)) ∧ I 0 = Homeomorph.refl _ ∧
    (∀ u v, (I v).trans (I u) = I (u+v)) ∧
    Continuous (fun p : ℝ × (Torus g.symm × Z) => I p.1 p.2) ∧
    Continuous (fun p : ℝ × (Torus g.symm × Z) => (I p.1).symm p.2) ∧
    (∀ u p, (I u p).2 = p.2) ∧
    ∀ u p, base g.symm (I u p).1 = base g.symm p.1 := by
  intro g I
  have hI : ∀ u s x z, I u (mk g.symm (s,x),z) = (mk g.symm (s,x + π (u • σ (s,z))),z) :=
    fun _ _ _ _ => rfl
  have hsymm : ∀ u, (I u).symm = I (-u) := fun u => Homeomorph.ext fun _ => rfl
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (Prod.map (mk g.symm) (id : Z → Z))) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id
      (IsOpenQuotientMap.prodMap ⟨mk_surjective _, mk_continuous _, mk_open _⟩ IsOpenQuotientMap.id)
  have hjoint : Continuous (fun p : ℝ × (Torus g.symm × Z) => I p.1 p.2) := by
    refine hq.continuous_comp_iff.1 ?_
    have : (fun p : ℝ × (Torus g.symm × Z) => I p.1 p.2) ∘
        Prod.map (id : ℝ → ℝ) (Prod.map (mk g.symm) (id : Z → Z)) =
        fun r : ℝ × ((ℝ × T) × Z) =>
          (mk g.symm (r.2.1.1, r.2.1.2 + π (r.1 • σ (r.2.1.1, r.2.2))), r.2.2) :=
      funext fun _ => rfl
    rw [this]
    have h1 : Continuous fun r : ℝ × ((ℝ × T) × Z) => r.2.1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun r : ℝ × ((ℝ × T) × Z) => r.2.1.2 :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous fun r : ℝ × ((ℝ × T) × Z) => r.2.2 :=
      continuous_snd.comp continuous_snd
    exact ((mk_continuous _).comp (h1.prodMk (h2.add (hπ.comp
      (continuous_fst.smul (hσ.comp (h1.prodMk h3))))))).prodMk h3
  refine ⟨hI, hsymm, ?_, ?_, hjoint, ?_, fun u p => rfl, fun u p => ?_⟩
  · refine Homeomorph.ext fun ⟨w, z⟩ => ?_
    obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective _ w
    rw [hI, zero_smul, map_zero, add_zero]
    rfl
  · intro u v
    refine Homeomorph.ext fun ⟨w, z⟩ => ?_
    obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective _ w
    rw [Homeomorph.trans_apply, hI, hI, hI, add_smul, map_add, add_comm (π (u • σ (s, z))),
      add_assoc]
  · have : (fun p : ℝ × (Torus g.symm × Z) => (I p.1).symm p.2) =
        (fun p : ℝ × (Torus g.symm × Z) => I p.1 p.2) ∘ Prod.map Neg.neg id := by
      funext p
      rw [hsymm]
      rfl
    rw [this]
    exact hjoint.comp (continuous_neg.prodMap continuous_id)
  · obtain ⟨w, z⟩ := p
    obtain ⟨⟨s, x⟩, rfl⟩ := mk_surjective _ w
    rw [hI, base_mk, base_mk]

end CovariantTranslation

end MappingTorus
