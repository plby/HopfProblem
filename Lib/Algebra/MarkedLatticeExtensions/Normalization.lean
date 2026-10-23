/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Lib.Algebra.MarkedLatticeExtensions.Gauge

/-!
# Cohomology, fixed marks and normalization of marked extensions

Forgetting the marks, the extensions with fixed ends and fixed kernel action are classified by
the first cohomology `H¹(G, K)` of cocycles modulo coboundaries (`undecorated_classification`);
with marks this is no longer true (`sign_marked_counterexample`), and the automorphisms with
identity kernel part are parametrized by the marked stabilizer (`automorphismParameters`).

A mark fixed by `g` gives the fixed-mark equation `R g m - m + c η g = 0`, which is gauge
invariant; along a mark of charge `±1` the presentation can be normalized so that this mark has
coordinate `0`, after which it has no nontrivial stabilizer. Finally a primitive invariant
character is unique up to sign.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- The cocycles (crossed homomorphisms) `η g h = η g + R g (η h)` for an action `R`. -/
def cocycles (R : G →* Aut K) : AddSubgroup (G → K) where
  carrier := {eta | ∀ g h, eta (g*h) = eta g + R g (eta h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro a b ha hb g h
    simp only [Pi.add_apply, ha g h, hb g h, map_add]
    abel
  neg_mem' := by
    intro a ha g h
    simp only [Pi.neg_apply, ha g h, map_neg, neg_add]

/-- The coboundary map `t ↦ (g ↦ R g t - t)`. -/
def coboundary (R : G →* Aut K) : K →+ cocycles R where
  toFun t := ⟨fun g => R g t - t, by
    intro g h
    simp only [map_mul, LinearEquiv.mul_apply, map_sub]
    abel⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp only [map_add, AddMemClass.mk_add_mk, Pi.add_apply]; abel

/-- The first cohomology: cocycles modulo coboundaries. -/
abbrev H1 (R : G →* Aut K) := cocycles R ⧸ (coboundary R).range

/-- The marked stabilizer: the `G`-invariant kernel vectors annihilated by every charge. -/
def markedStabilizer (P : Presentation G K I) : AddSubgroup K where
  carrier := {t | (∀ g, P.R g t = t) ∧ ∀ i, P.charge i • t = 0}
  zero_mem' := ⟨fun g => by simp, fun i => by simp⟩
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun g => by rw [map_add, ha1, hb1], fun i => by rw [smul_add, ha2, hb2, add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha1, ha2⟩
    exact ⟨fun g => by rw [map_neg, ha1], fun i => by rw [smul_neg, ha2, neg_zero]⟩

/-- The isomorphism of presentations of `P` with itself given by the identity on the kernel and
a shift in the marked stabilizer. -/
def stabilizerPresentationIso (P : Presentation G K I) (t : markedStabilizer P) :
    PresentationIso P P where
  kernelEquiv := AddEquiv.refl K
  shift := t
  action_comm _ _ := rfl
  eta_comm g := by
    change P.eta g = P.eta g + (P.R g t - t)
    rw [t.2.1 g, sub_self, add_zero]
  charge_comm _ := rfl
  mark_comm i := by
    change P.mark i = P.mark i - P.charge i • (t : K)
    rw [t.2.2 i, sub_zero]

theorem shift_mem_markedStabilizer (P : Presentation G K I) (c : PresentationIso P P)
    (hc : c.kernelEquiv = AddEquiv.refl K) : c.shift ∈ markedStabilizer P := by
  constructor
  · intro g
    have h := c.eta_comm g
    rw [hc] at h
    change P.eta g = P.eta g + (P.R g c.shift - c.shift) at h
    have := sub_eq_zero.mp (add_eq_left.mp h.symm)
    exact this
  · intro i
    have h := c.mark_comm i
    rw [hc] at h
    change P.mark i = P.mark i - P.charge i • c.shift at h
    exact (sub_eq_self.mp h.symm)

/-- The marked automorphisms with identity kernel part correspond to the marked stabilizer. -/
def automorphismParameters (P : Presentation G K I) :
    {e : MarkedIso (reconstruct P) (reconstruct P) // e.kernelEquiv = AddEquiv.refl K} ≃
      markedStabilizer P where
  toFun e := ⟨(presentationIsoOfMarkedIso e.1).shift,
    shift_mem_markedStabilizer P _ e.2⟩
  invFun t := ⟨comparisonIso (stabilizerPresentationIso P t), rfl⟩
  left_inv e := by
    apply Subtype.ext
    change comparisonIso (stabilizerPresentationIso P _) = e.1
    conv_rhs => rw [← comparisonIso_presentationIsoOfMarkedIso e.1]
    congr 1
    exact presentationIso_ext e.2.symm rfl
  right_inv t := by
    apply Subtype.ext
    change (presentationIsoOfMarkedIso (comparisonIso (stabilizerPresentationIso P t))).shift = t
    rw [presentationIsoOfMarkedIso_comparisonIso]
    rfl

theorem equivariant_splitting_iff (E : MarkedExtension G K L I) (s : L)
    (hs : E.rightHom s = 1) :
    (∃ s' : L, E.rightHom s' = 1 ∧ ∀ g, E.A g s' = s') ↔
    ∃ t : K, ∀ g, (extract E s hs).eta g = E.R g t - t := by
  have key := (extract_equations E s hs).1
  constructor
  · rintro ⟨s', hs', hfix⟩
    obtain ⟨t, ht, -⟩ := splitting_torsor E s hs s' hs'
    refine ⟨-t, fun g => E.inl_injective ?_⟩
    have h := hfix g
    rw [ht, map_add, E.inl_equivariant] at h
    have h' := sub_eq_zero.mpr h
    rw [key]
    simp only [map_sub, map_neg]
    rw [← sub_eq_zero, ← h']; abel
  · rintro ⟨t, ht⟩
    refine ⟨s + E.inl (-t), ?_, fun g => ?_⟩
    · rw [map_add, AddGroupExtension.rightHom_inl, hs, add_zero]
    · have h := key g
      rw [ht, map_sub] at h
      have h' := sub_eq_zero.mpr h
      simp only [map_add, E.inl_equivariant, map_neg]
      rw [← sub_eq_zero, ← neg_eq_zero, ← h']; abel

theorem raw_mark_counterexample :
    (-(0 : ℤ) + (1 : ℤ) * 0, (1 : ℤ)) = (0,1) ∧
    (-(0 : ℤ) + (1 : ℤ) * (-2), (1 : ℤ)) ≠ (0,1) ∧
    (-(-1 : ℤ) + (1 : ℤ) * (-2), (1 : ℤ)) = (-1,1) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The presentation with no marks defined by a cocycle. -/
def unmarkedPresentation (R : G →* Aut K) (eta : cocycles R) : Presentation G K PEmpty where
  R := R
  eta := eta.1
  cocycle := eta.2
  charge := PEmpty.elim
  mark := PEmpty.elim

theorem undecorated_classification (R : G →* Aut K) (eta eta' : cocycles R) :
    (∃ e : MarkedIso (reconstruct (unmarkedPresentation R eta))
      (reconstruct (unmarkedPresentation R eta')), e.kernelEquiv = AddEquiv.refl K) ↔
      (QuotientAddGroup.mk eta : H1 R) = QuotientAddGroup.mk eta' := by
  rw [fixed_ends_iso_iff (unmarkedPresentation R eta) (unmarkedPresentation R eta') rfl,
    QuotientAddGroup.eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext (funext fun g => ?_)⟩
    have h := congrArg (fun P => Presentation.eta P g) ht
    change eta'.1 g = eta.1 g + (R g t - t) at h
    change R g t - t = (-eta + eta').1 g
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply]
    rw [h]; abel
  · rintro ⟨t, ht⟩
    refine ⟨t, presentation_ext _ _ rfl (fun g => ?_) (fun i => i.elim) (fun i => i.elim)⟩
    have h := congrArg (fun c : cocycles R => c.1 g) ht
    change R g t - t = (-eta + eta').1 g at h
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply] at h
    change eta'.1 g = eta.1 g + (R g t - t)
    rw [h]; abel

theorem automorphismParameters_action (P : Presentation G K I)
    (e : {e : MarkedIso (reconstruct P) (reconstruct P) // e.kernelEquiv = AddEquiv.refl K}) :
    e.1.totalEquiv = gaugeMap (automorphismParameters P e).1 := by
  ext x
  · rw [markedIso_reconstruct_totalEquiv e.1 x, e.2]
    change x.1 + x.2 • (e.1.totalEquiv (0, 1)).1 = x.1 - x.2 • -(e.1.totalEquiv (0, 1)).1
    rw [smul_neg, sub_neg_eq_add]
  · rw [markedIso_reconstruct_totalEquiv e.1 x]; rfl

theorem cocycles_mem (R : G →* Aut K) (eta : G → K) :
    eta ∈ cocycles R ↔ ∀ g h, eta (g*h) = eta g + R g (eta h) := Iff.rfl

theorem coboundary_apply (R : G →* Aut K) (t : K) (g : G) :
    (coboundary R t).1 g = R g t-t := rfl

theorem markedStabilizer_mem (P : Presentation G K I) (t : K) :
    t ∈ markedStabilizer P ↔ (∀ g, P.R g t = t) ∧ ∀ i, P.charge i • t = 0 := Iff.rfl

/-- The sign action of `ℤ/2` on `ℤ`. -/
def signAction : Multiplicative (ZMod 2) →* Aut ℤ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else LinearEquiv.neg ℤ
  map_one' := by simp
  map_mul' a b := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    ext x
    simp only [toAdd_mul, LinearEquiv.mul_apply]
    rcases h2 (Multiplicative.toAdd a) with ha | ha <;>
      rcases h2 (Multiplicative.toAdd b) with hb | hb <;>
      simp [ha, hb, show (1 : ZMod 2) + 1 = 0 from rfl]

theorem signAction_generator (k : ℤ) : signAction (Multiplicative.ofAdd 1) k = -k := by
  simp [signAction]

/-- The presentation of the sign action with zero cocycle and one mark `0` of charge `1`. -/
def signPresentation : Presentation (Multiplicative (ZMod 2)) ℤ Unit where
  R := signAction
  eta := fun _ => 0
  cocycle _ _ := by simp
  charge := fun _ => 1
  mark := fun _ => 0

/-- The gauge change of `signPresentation` by `1` with the mark reset to `0`. -/
def signWrongPresentation : Presentation (Multiplicative (ZMod 2)) ℤ Unit :=
  { gauge signPresentation 1 with mark := fun _ => 0 }

theorem sign_marked_counterexample :
    (QuotientAddGroup.mk ⟨signPresentation.eta,signPresentation.cocycle⟩ : H1 signAction) =
      QuotientAddGroup.mk ⟨signWrongPresentation.eta,signWrongPresentation.cocycle⟩ ∧
    ¬ Nonempty (MarkedIso (reconstruct signPresentation) (reconstruct signWrongPresentation)) := by
  constructor
  · rw [QuotientAddGroup.eq]
    refine ⟨1, Subtype.ext (funext fun g => ?_)⟩
    change signAction g 1 - 1 = -(0 : ℤ) + (0 + (signAction g 1 - 1))
    simp
  · rintro ⟨e⟩
    let c := presentationIsoOfMarkedIso e
    have hm := c.mark_comm ()
    change (0 : ℤ) = c.kernelEquiv 0 - (1 : ℤ) • c.shift at hm
    simp only [map_zero, one_smul, zero_sub, zero_eq_neg] at hm
    have he := c.eta_comm (Multiplicative.ofAdd 1)
    rw [hm] at he
    change (0 : ℤ) + (signAction (Multiplicative.ofAdd 1) 1 - 1) =
      c.kernelEquiv 0 + (signAction (Multiplicative.ofAdd 1) 0 - 0) at he
    rw [signAction_generator] at he
    simp at he

end MarkedLatticeExtension
open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem fixed_mark_iff (P : Presentation G K I) (g : G) (i : I) :
    (reconstruct P).A g ((reconstruct P).mark i) = (reconstruct P).mark i ↔
      P.R g (P.mark i) - P.mark i + P.charge i • P.eta g = 0 := by
  change (P.R g (P.mark i) + P.charge i • P.eta g, P.charge i) = (P.mark i, P.charge i) ↔ _
  rw [Prod.mk.injEq, and_iff_left rfl, ← sub_eq_zero]
  constructor <;> intro h <;> rw [← h] <;> abel

theorem cocycle_pow (P : Presentation G K I) (g : G) (m : ℕ) :
    P.eta (g ^ m) = ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g) := by
  induction m with
  | zero =>
    have h := P.cocycle 1 1
    simp only [mul_one, map_one] at h
    simpa using h
  | succ m ih =>
    rw [pow_succ, P.cocycle, ih, Finset.sum_range_succ, map_pow]

theorem cocycle_norm_eq_zero (P : Presentation G K I) (g : G) (m : ℕ)
    (h : g ^ m = 1) : ∑ j ∈ Finset.range m, (P.R g ^ j) (P.eta g) = 0 := by
  rw [← cocycle_pow, h]
  have h1 := P.cocycle 1 1
  simp only [mul_one, map_one] at h1
  simpa using h1

theorem fixed_mark_gauge (P : Presentation G K I) (g : G) (i : I) (t : K) :
    (gauge P t).R g ((gauge P t).mark i) - (gauge P t).mark i +
      (gauge P t).charge i • (gauge P t).eta g =
      P.R g (P.mark i) - P.mark i + P.charge i • P.eta g := by
  change P.R g (P.mark i - P.charge i • t) - (P.mark i - P.charge i • t) +
      P.charge i • (P.eta g + (P.R g t - t)) = _
  rw [map_sub, map_zsmul, smul_add, smul_sub]
  abel

end MarkedLatticeExtension
open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem unit_mark_normalization (E : MarkedExtension G K L I) (j : I)
    (eps : ℤ) (heps : eps = 1 ∨ eps = -1) (hj : E.rightHom (E.mark j) = eps)
    (s : L) (hs : E.rightHom s = 1) :
    ∃ hstar : E.rightHom (eps • E.mark j) = 1,
      eps • E.mark j = s + E.inl (eps • (extract E s hs).mark j) ∧
      extract E (eps • E.mark j) hstar = gauge (extract E s hs) (eps • (extract E s hs).mark j) ∧
      (extract E (eps • E.mark j) hstar).mark j = 0 ∧
      (∀ g, E.A g (E.mark j) = E.mark j → (extract E (eps • E.mark j) hstar).eta g = 0) := by
  have hee : eps * eps = 1 := CyclicIntegralAlgebra.sign_mul_self heps
  have hstar : E.rightHom (eps • E.mark j) = 1 := by
    rw [map_zsmul, hj, smul_eq_mul, hee]
  have hsj : eps • E.mark j = s + E.inl (eps • (extract E s hs).mark j) := by
    rw [map_zsmul, (extract_equations E s hs).2.1 j, hj, smul_sub, smul_smul, hee, one_smul]
    abel
  refine ⟨hstar, hsj, ?_, ?_, ?_⟩
  · have hext : ∀ (s1 s2 : L) (h1 : E.rightHom s1 = 1) (h2 : E.rightHom s2 = 1),
        s1 = s2 → extract E s1 h1 = extract E s2 h2 := by
      rintro _ _ _ _ rfl; rfl
    obtain ⟨hs', hgauge, -⟩ := splitting_change E s hs (eps • (extract E s hs).mark j)
    rw [hext _ _ hstar hs' hsj, hgauge]
  · apply E.inl_injective
    rw [(extract_equations E _ hstar).2.1 j, hj, smul_smul, hee, one_smul, sub_self, map_zero]
  · intro g hg
    apply E.inl_injective
    rw [(extract_equations E _ hstar).1 g, map_zsmul, hg, sub_self, map_zero]

theorem unit_mark_rigidity (P : Presentation G K I) (j : I)
    (hj : P.charge j = 1 ∨ P.charge j = -1) :
    ∀ t : markedStabilizer P, t = 0 := by
  intro t
  apply Subtype.ext
  have h := t.2.2 j
  rcases hj with hj | hj <;> rw [hj] at h
  · simpa using h
  · simpa using h

end MarkedLatticeExtension
open CategoryTheory
namespace MarkedLatticeExtension
universe u v w
variable {G K L I : Type u} [Group G] [AddCommGroup K] [AddCommGroup L]
variable {R : Type v} [CommRing R] {M M' : Type u}
    [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

theorem signed_character_unique (A : G →* Aut L) (chi : L →+ ℤ)
    (hchi : Function.Surjective chi) (hinv : ∀ g x, chi (A g x) = chi x)
    (hcyclic : ∀ psi : L →+ ℤ, (∀ g x, psi (A g x) = psi x) → ∃ n : ℤ, psi = n • chi)
    (v : L) (hv : chi v = 1 ∨ chi v = -1) :
    ∃! gamma : L →+ ℤ, Function.Surjective gamma ∧
      (∀ g x, gamma (A g x) = gamma x) ∧ gamma v = 1 := by
  have hvv : chi v * chi v = 1 := CyclicIntegralAlgebra.sign_mul_self hv
  have hinv' : ∀ g x, (chi v • chi) (A g x) = (chi v • chi) x := fun g x => by
    simp [hinv]
  refine ⟨chi v • chi, ⟨?_, hinv', by simp [hvv]⟩, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := hchi (chi v * y)
    exact ⟨x, by simp [hx, ← mul_assoc, hvv]⟩
  · rintro gamma ⟨-, hg, hgv⟩
    obtain ⟨n, rfl⟩ := hcyclic gamma hg
    have hn : n * chi v = 1 := by simpa using hgv
    have : n = chi v := by
      have := congrArg (· * chi v) hn
      simp only [mul_assoc, hvv, mul_one, one_mul] at this
      exact this
    rw [this]

theorem character_counterexamples :
    (∃ f g : (ℤ × ℤ) →+ ℤ, f ≠ g ∧ f (1,0) = 1 ∧ g (1,0) = 1) ∧
    ¬ ∃ s : ℤ × ℤ, (2 : ℤ) • s = (1,2) := by
  refine ⟨⟨AddMonoidHom.fst ℤ ℤ, AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ, ?_, rfl, rfl⟩, ?_⟩
  · intro h
    have := DFunLike.congr_fun h (0, 1)
    simp at this
  · rintro ⟨s, hs⟩
    have := congrArg Prod.fst hs
    simp only [Prod.smul_fst, smul_eq_mul] at this
    omega

theorem primitive_invariant_characters (A : G →* Aut L) (chi : L →+ ℤ)
    (hchi : Function.Surjective chi) (hinv : ∀ g x, chi (A g x) = chi x)
    (hcyclic : ∀ psi : L →+ ℤ, (∀ g x, psi (A g x) = psi x) → ∃ n : ℤ, psi = n • chi)
    (psi : L →+ ℤ) (hpsi : ∀ g x, psi (A g x) = psi x) :
    Function.Surjective psi ↔ psi = chi ∨ psi = -chi := by
  obtain ⟨n, rfl⟩ := hcyclic psi hpsi
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := hs 1
    have hu : IsUnit n := IsUnit.of_mul_eq_one (chi x) (by simpa using hx)
    rcases Int.isUnit_iff.mp hu with rfl | rfl
    · left; simp
    · right; simp
  · rintro (h | h) <;> rw [h]
    · exact hchi
    · intro y
      obtain ⟨x, hx⟩ := hchi (-y)
      exact ⟨x, by simp [hx]⟩

end MarkedLatticeExtension
