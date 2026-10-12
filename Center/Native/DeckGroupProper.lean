/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Center.Native.DeckGroupStructure
import Center.Native.BaseFaithful

/-!
# Proper discontinuity of the deck group from the base

The deck group `Γ̃` of a center is an extension of `Γ` by the lattice `Λ`; it acts properly
discontinuously on `ℍ × ℝⁿ` as soon as `Γ` acts properly discontinuously on `ℍ`
(`LatticeData.properlyDiscontinuousSMul_of_base`; faithfulness of the base action, which the
argument also uses, is proved by ping-pong in `Center/Native/BaseFaithful.lean`).  Proof: for compact `K, L ⊆ ℍ × ℝⁿ`, a
deck transformation `e = (g, A_g, c)` with `e K ∩ L ≠ ∅` has `g K₁ ∩ L₁ ≠ ∅` for the compact
projections to `ℍ`, so `g` lies in a finite set; for fixed `g` the affine part `c` lies in the
compact set `L₂ - A_g K₂` and in a single coset `c₀ + ℤⁿ` (two lifts of the same `g` differ by a
lattice translation, because both descend to the torus action of `g`); a coset of `ℤⁿ` meets a
compact set in finitely many points; and `e` is determined by `(g, c)` (faithfulness of the base
action identifies `g`).  No rank enters.

This reduces placeholder P2 to the base statement `BaseDiscreteness`: `Δ(3,4,∞)` acts properly
discontinuously on `ℍ`.
-/

open UpperHalfPlane Topology

noncomputable section

namespace Center.Native

/-- The base statement behind proper discontinuity (replaces P2): `Γ` acts properly
discontinuously on `ℍ`.  (Faithfulness of the action is proved: `baseAction_injective`,
`Center/Native/BaseFaithful.lean`.) -/
structure BaseDiscreteness : Prop where
  properlyDiscontinuous : ProperlyDiscontinuousSMul Γ ℍ

variable {n : ℕ}

/-- Two real vectors with the same image in the torus differ by an integer vector. -/
theorem exists_int_of_toTorus_eq {c c' : E n} (h : toTorus c = toTorus c') :
    ∃ m : Fin n → ℤ, c = c' + fun i => (m i : ℝ) := by
  have : ∀ i, ∃ m : ℤ, c i - c' i = m := by
    intro i
    have hi := congrFun h i
    simp only [toTorus] at hi
    have h0 : ((c i - c' i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hi, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    exact ⟨m, by simpa using hm.symm⟩
  choose m hm using this
  refine ⟨m, funext fun i => ?_⟩
  have := hm i
  simp only [Pi.add_apply]
  linarith

/-- A coset of `ℤⁿ` meets a bounded set of `ℝⁿ` in finitely many points. -/
theorem finite_coset_inter_of_isBounded (c₀ : E n) {C : Set (E n)} (hC : Bornology.IsBounded C) :
    Set.Finite {c | c ∈ C ∧ ∃ m : Fin n → ℤ, c = c₀ + fun i => (m i : ℝ)} := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall 0
  set N : ℕ := ⌈R + ‖c₀‖⌉₊
  have key : {c | c ∈ C ∧ ∃ m : Fin n → ℤ, c = c₀ + fun i => (m i : ℝ)} ⊆
      (fun m : Fin n → ℤ => c₀ + fun i => (m i : ℝ)) ''
        (Set.pi Set.univ fun _ => Set.Icc (-(N : ℤ)) N) := by
    rintro c ⟨hcC, m, rfl⟩
    refine ⟨m, ?_, rfl⟩
    intro i _
    have hc : ‖c₀ + fun i => (m i : ℝ)‖ ≤ R := by simpa using hR hcC
    have hi : |(m i : ℝ)| ≤ R + ‖c₀‖ := by
      have h1 : |(c₀ + fun i => (m i : ℝ)) i| ≤ R :=
        (norm_le_pi_norm _ i).trans hc |>.trans' le_rfl
      have h2 : |c₀ i| ≤ ‖c₀‖ := norm_le_pi_norm c₀ i
      have : (m i : ℝ) = (c₀ + fun i => (m i : ℝ)) i - c₀ i := by simp
      rw [this]
      calc |(c₀ + fun i => (m i : ℝ)) i - c₀ i|
          ≤ |(c₀ + fun i => (m i : ℝ)) i| + |c₀ i| := abs_sub _ _
        _ ≤ R + ‖c₀‖ := add_le_add h1 h2
    have hN : R + ‖c₀‖ ≤ (N : ℝ) := Nat.le_ceil _
    have hi' : |(m i : ℝ)| ≤ (N : ℝ) := hi.trans hN
    rw [abs_le] at hi'
    constructor
    · exact_mod_cast hi'.1
    · exact_mod_cast hi'.2
  refine Set.Finite.subset ((Set.Finite.pi fun _ => Set.finite_Icc _ _).image _) key

namespace LatticeData

variable (D : LatticeData n)

/-- Two affine lifts of the same `g` have affine parts differing by an integer vector. -/
theorem exists_int_of_isAffineLift {e e' : Total n ≃ₜ Total n} {g : Γ} {c c' : E n}
    (h : D.IsAffineLift e g c) (h' : D.IsAffineLift e' g c') :
    ∃ m : Fin n → ℤ, c = c' + fun i => (m i : ℝ) := by
  have h0 := h.2 0
  have h0' := h'.2 0
  rw [Matrix.mulVec_zero, zero_add] at h0 h0'
  exact exists_int_of_toTorus_eq (h0.trans h0'.symm)

/-- An affine lift is determined by its base element and affine part. -/
theorem eq_of_isAffineLift {e e' : Total n ≃ₜ Total n} {g : Γ} {c : E n}
    (h : D.IsAffineLift e g c) (h' : D.IsAffineLift e' g c) : e = e' :=
  Homeomorph.ext fun p => by rw [h.1, h'.1]

/-- Under faithfulness of the base action, the base element of an affine lift is determined
by the lift. -/
theorem base_eq_of_isAffineLift (hf : Function.Injective baseAction) {e : Total n ≃ₜ Total n}
    {g g' : Γ} {c c' : E n} (h : D.IsAffineLift e g c) (h' : D.IsAffineLift e g' c') : g = g' := by
  apply hf
  refine Homeomorph.ext fun z => ?_
  have := congrArg Prod.fst ((h.1 (z, 0)).symm.trans (h'.1 (z, 0)))
  exact this

/-- Proper discontinuity of the deck action from proper discontinuity of the base action (and
its faithfulness, `baseAction_injective`).  See the module docstring. -/
theorem properlyDiscontinuousSMul_of_base (H : BaseDiscreteness) :
    ProperlyDiscontinuousSMul D.DeckGroup (Total n) := by
  classical
  refine ⟨fun {K L} hK hL => ?_⟩
  -- the base element and affine part of a deck transformation
  have lift : ∀ e : D.DeckGroup, ∃ g c, D.IsAffineLift e g c := fun e => D.deckGroup_le_affineLift e.2
  choose gof cof hof using lift
  -- the finite set of base elements
  have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hL₁ : IsCompact (Prod.fst '' L) := hL.image continuous_fst
  have hS := H.properlyDiscontinuous.finite_disjoint_inter_image hK₁ hL₁
  -- the bounded set of affine parts for a given base element
  have hK₂ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hL₂ : IsCompact (Prod.snd '' L) := hL.image continuous_snd
  have hC : ∀ g : Γ, Bornology.IsBounded
      ((fun q : E n × E n => q.1 - (D.linRepReal g).mulVec q.2) ''
        ((Prod.snd '' L) ×ˢ (Prod.snd '' K))) := fun g =>
    ((hL₂.prod hK₂).image (continuous_fst.sub
      (continuous_const.matrix_mulVec continuous_snd))).isBounded
  -- the hitting set injects into `Γ × ℝⁿ` with image in a finite set
  set T := {e : D.DeckGroup | ((e • ·) '' K ∩ L).Nonempty}
  have hinj : Set.InjOn (fun e => (gof e, cof e)) T := by
    intro e _ e' _ hee'
    simp only [Prod.mk.injEq] at hee'
    apply Subtype.ext
    exact D.eq_of_isAffineLift (hof e) (hee'.1 ▸ hee'.2 ▸ hof e')
  have himage : (fun e => (gof e, cof e)) '' T ⊆
      ⋃ g ∈ {g : Γ | ((g • ·) '' (Prod.fst '' K) ∩ Prod.fst '' L).Nonempty},
        ({g} : Set Γ) ×ˢ {c | c ∈ (fun q : E n × E n => q.1 - (D.linRepReal g).mulVec q.2) ''
            ((Prod.snd '' L) ×ˢ (Prod.snd '' K)) ∧
          ∃ m : Fin n → ℤ, c = (if h : ∃ e : D.DeckGroup, gof e = g then cof h.choose else 0) +
            fun i => (m i : ℝ)} := by
    rintro _ ⟨e, ⟨q, ⟨p, hpK, rfl⟩, hqL⟩, rfl⟩
    have hep : (e • p) = (baseAction (gof e) p.1, (D.linRepReal (gof e)).mulVec p.2 + cof e) :=
      (hof e).1 p
    refine Set.mem_iUnion₂.mpr ⟨gof e, ⟨baseAction (gof e) p.1, ⟨p.1, ⟨p, hpK, rfl⟩, rfl⟩, ?_⟩, ?_⟩
    · exact ⟨e • p, hqL, congrArg Prod.fst hep⟩
    · refine ⟨rfl, ⟨((e • p).2, p.2), ⟨⟨e • p, hqL, rfl⟩, ⟨p, hpK, rfl⟩⟩, ?_⟩, ?_⟩
      · rw [hep]; simp
      · have hex : ∃ e' : D.DeckGroup, gof e' = gof e := ⟨e, rfl⟩
        rw [dif_pos hex]
        have hg : gof hex.choose = gof e := hex.choose_spec
        obtain ⟨m, hm⟩ := D.exists_int_of_isAffineLift (hof e) (hg ▸ hof hex.choose)
        exact ⟨m, hm⟩
  refine Set.Finite.of_finite_image (Set.Finite.subset ?_ himage) hinj
  refine hS.biUnion fun g _ => Set.Finite.prod (Set.finite_singleton g) ?_
  exact finite_coset_inter_of_isBounded _ (hC g)

/-- The open-center hypotheses from the two base statements: nothing about the fibre remains. -/
theorem OpenCenterHypotheses.ofBaseStatements (H₁ : BaseFixedPointConjugate)
    (H₂ : BaseDiscreteness) : D.OpenCenterHypotheses :=
  OpenCenterHypotheses.ofBase D H₁ (D.properlyDiscontinuousSMul_of_base H₂)

end LatticeData

end Center.Native
