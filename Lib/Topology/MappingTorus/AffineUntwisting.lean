/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect

/-!
# Square-zero polynomials and affine untwisting

For a monodromy with `(M - 1)² = 0` the polynomial `p_v(s) = s v + (s (s - 1) / 2) (M - 1) v`
satisfies `p_v(s + 1) = M p_v(s) + v`, and more generally
`p_v(s + j) - M^j p_v(s) = j v + (j (j - 1) / 2) (M - 1) v` for every integer `j`, the second
coefficient being an integer.  Reducing `p_d` for a lattice vector `d` gives a smooth translation
section of class `[d]`.  A path `k` with `k (s + 1) = M k s + c` untwists the affine mapping torus:
`[x, s] ↦ [x - k s, s]` is a smooth isomorphism `A_{M,c} → A_{M,0}` over the circle commuting with
every translation.  Such a `k` exists smoothly for every `M`; the constant conjugacy question is a
different one.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-! ### The square-zero polynomial -/

/-- The polynomial `p_v(s) = s v + (s (s - 1) / 2) (M v - v)`. -/
def polynomial (M : E ≃L[ℝ] E) (v : E) (s : ℝ) : E :=
  s • v + (s * (s - 1) / 2) • (M v - v)

/-- Under `(M - 1)² = 0` the operator `M` fixes `M v - v`. -/
theorem monodromy_nilpotent (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    M (M v - v) = M v - v := by
  have h := congrArg (fun T : E →L[ℝ] E => T v) hM
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

/-- The square-zero polynomial vanishes at `0`, equals `v` at `1`, and satisfies
`p_v(s + 1) = M p_v(s) + v`. -/
theorem polynomial_recurrence (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) :
    polynomial M v 0 = 0 ∧ polynomial M v 1 = v ∧
      ∀ s, polynomial M v (s + 1) = M (polynomial M v s) + v := by
  refine ⟨by simp [polynomial], by simp [polynomial], fun s => ?_⟩
  have hN := monodromy_nilpotent M hM v
  simp only [polynomial, map_add, map_smul, hN]
  have hMv : M v = v + (M v - v) := by abel
  rw [hMv]
  simp only [add_sub_cancel_left, smul_add]
  rw [show (s + 1) * (s + 1 - 1) / 2 = s + s * (s - 1) / 2 by ring, add_smul, add_smul, one_smul]
  abel

/-- The square-zero polynomial is smooth. -/
theorem polynomial_smooth (M : E ≃L[ℝ] E) (v : E) : ContDiff ℝ ∞ (polynomial M v) :=
  (contDiff_id.smul contDiff_const).add
    (((contDiff_id.mul (contDiff_id.sub contDiff_const)).div_const 2).smul contDiff_const)

/-- Under `(M - 1)² = 0`: `M^j = 1 + j (M - 1)` for every integer `j`, the polynomial satisfies
`p_v(s + j) - M^j p_v(s) = j v + (j (j - 1) / 2) (M v - v)`, and `j (j - 1) / 2` is an integer. -/
theorem polynomial_integer (M : E ≃L[ℝ] E)
    (hM : (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (M.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (v : E) (j : ℤ) (s : ℝ) :
    (∀ x, (M ^ j) x = x + (j : ℝ) • (M x - x)) ∧
      polynomial M v (s + j) - (M ^ j) (polynomial M v s) =
        j • v + (j * (j - 1) / 2 : ℤ) • (M v - v) ∧
      ((j * (j - 1) / 2 : ℤ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  have hN := monodromy_nilpotent M hM
  have hpow : ∀ x, (M ^ j) x = x + (j : ℝ) • (M x - x) := by
    induction j using Int.induction_on with
    | zero => intro x; simp; rfl
    | succ n ih =>
      intro x
      rw [zpow_add_one]
      change (M ^ (n : ℤ)) (M x) = _
      rw [ih, ← map_sub, hN]
      push_cast
      have : M x = x + (M x - x) := by abel
      rw [add_smul, one_smul]
      nth_rewrite 1 [this]
      abel
    | pred n ih =>
      intro x
      rw [zpow_sub_one]
      change (M ^ (-(n : ℤ))) (M.symm x) = _
      have hinv : M.symm x = x - (M x - x) := by
        apply M.injective
        rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, hN]
        abel
      have hinv' : M (M.symm x) - M.symm x = M x - x := by
        rw [ContinuousLinearEquiv.apply_symm_apply, hinv]
        abel
      rw [ih, hinv', hinv]
      push_cast
      rw [sub_smul, one_smul]
      abel
  have hdiv : (2 : ℤ) ∣ j * (j - 1) := by
    rcases Int.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (j - 1), by rw [hk]; ring⟩
    · exact ⟨j * k, by rw [hk]; ring⟩
  have hcast : ((j * (j - 1) / 2 : ℤ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
    rw [Int.cast_div hdiv (by norm_num)]
    push_cast
    ring
  refine ⟨hpow, ?_, hcast⟩
  have hMP : M (polynomial M v s) - polynomial M v s = s • (M v - v) := by
    rw [polynomial, map_add, map_smul, map_smul, hN]
    module
  rw [hpow, hMP, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, hcast]
  simp only [polynomial]
  module

/-- For `(M - 1)² = 0` and a lattice vector `d`, the reduction of `p_d` is a smooth translation
section of class `[d]`, and its integer multiples have the multiple classes. -/
theorem polynomial_section (D : Data E) [DiscreteTopology D.lattice]
    (hM : (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) (d : D.lattice) :
    ∃ f : D.Section, (∀ s, f.1 s = D.lattice.mkQ (polynomial D.monodromy d s)) ∧
      ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ f.1 ∧
      ∀ l : ℤ, D.defect (l • f) = l • D.image.mkQ d := by
  obtain ⟨-, -, hrec⟩ := polynomial_recurrence D.monodromy hM (d : E)
  have hd0 : D.lattice.mkQ (d : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr d.2
  let f : D.Section := ⟨⟨fun s => D.lattice.mkQ (polynomial D.monodromy d s),
    D.lattice.continuous_mkQ.comp (polynomial_smooth D.monodromy d).continuous⟩, fun s => by
      change D.lattice.mkQ (polynomial D.monodromy d (s + 1)) =
        D.fibreMonodromy (D.lattice.mkQ (polynomial D.monodromy d s))
      rw [hrec, map_add, hd0, add_zero]
      rfl⟩
  have hdef : D.defect f = D.image.mkQ d :=
    D.defect_lift f ⟨polynomial D.monodromy d, (polynomial_smooth D.monodromy d).continuous⟩
      (fun s => rfl) d (fun s => by
        change polynomial D.monodromy d (s + 1) - D.monodromy (polynomial D.monodromy d s) = d
        rw [hrec, add_sub_cancel_left])
  refine ⟨f, fun s => rfl, (D.lattice_smooth).2.1.comp (polynomial_smooth D.monodromy d).contMDiff,
    fun l => ?_⟩
  rw [← defectHom_apply, map_zsmul, defectHom_apply, hdef]

/-! ### Affine untwisting -/

/-- A map out of `A_{M,c}` is smooth when its composition with the covering projection is. -/
theorem contMDiff_total_of_comp (D : Data E) (c : E) [DiscreteTopology D.lattice]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H' : Type*} [TopologicalSpace H'] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (J : ModelWithCorners ℝ F' H') (g : D.Total c → N)
    (hg : ContMDiff (𝓘(ℝ, E × ℝ)) J ∞ (fun p : E × ℝ => g (D.point c (D.lattice.mkQ p.1) p.2))) :
    ContMDiff (𝓘(ℝ, E × ℝ)) J ∞ g := by
  intro w
  obtain ⟨p₀, rfl⟩ := D.total_projection_surjective c w
  have hloc := (D.total_smooth c).2 p₀
  set L := hloc.localInverse
  apply ((hg (L (D.point c (D.lattice.mkQ p₀.1) p₀.2))).comp _
    hloc.localInverse_contMDiffAt).congr_of_eventuallyEq
  filter_upwards [L.open_source.mem_nhds hloc.localInverse_mem_source] with q hq
  exact congrArg g (hloc.localInverse_right_inv hq).symm

/-- The untwisting `[x, s] ↦ [x - k s, s]` of `A_{M,c}` onto `A_{M,0}`, for a path `k` with
`k (s + 1) = M k s + c`. -/
def untwist (D : Data E) (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) : D.Total c ≃ₜ D.Total 0 :=
  D.descend D c 0 (fun s => Homeomorph.addRight (-D.lattice.mkQ (k s)))
    ((continuous_fst.add (D.lattice.continuous_mkQ.comp (k.continuous.comp continuous_snd)).neg))
    (by
      change Continuous (fun p : D.Fibre × ℝ => p.1 + -(-D.lattice.mkQ (k p.2)))
      exact continuous_fst.add (D.lattice.continuous_mkQ.comp
        (k.continuous.comp continuous_snd)).neg.neg)
    (by
      intro s x
      change D.affine c x + -D.lattice.mkQ (k (s + 1)) =
        D.affine 0 (x + -D.lattice.mkQ (k s))
      rw [affine_apply, affine_apply, hk, map_add, map_add, map_neg, fibreMonodromy_mk, map_zero,
        add_zero]
      abel)

/-- The untwisting on representatives. -/
theorem untwist_mk (D : Data E) (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) (x : D.Fibre) (s : ℝ) :
    D.untwist c k hk (D.point c x s) = D.point 0 (x - D.lattice.mkQ (k s)) s := by
  change D.point 0 (x + -D.lattice.mkQ (k s)) s = _
  rw [sub_eq_add_neg]

/-- The inverse untwisting on representatives. -/
theorem untwist_symm_mk (D : Data E) (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) (x : D.Fibre) (s : ℝ) :
    (D.untwist c k hk).symm (D.point 0 x s) = D.point c (x + D.lattice.mkQ (k s)) s := by
  change D.point c (x + -(-D.lattice.mkQ (k s))) s = _
  rw [neg_neg]

/-- Untwisting commutes with every translation. -/
theorem untwist_conjugacy (D : Data E) (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) (f : D.Section) (z : D.Total c) :
    D.untwist c k hk (D.translation c f z) = D.translation 0 f (D.untwist c k hk z) := by
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  rw [translation_mk, untwist_mk, untwist_mk, translation_mk]
  congr 1
  abel

/-- Untwisting along a smooth path is smooth with smooth inverse. -/
theorem untwist_smooth (D : Data E) [DiscreteTopology D.lattice] (c : E) (k : C(ℝ, E))
    (hk : ∀ s, k (s + 1) = D.monodromy (k s) + c) (hks : ContDiff ℝ ∞ k) :
    ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk) ∧
      ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk).symm := by
  constructor
  · apply D.contMDiff_total_of_comp c
    have h : (fun p : E × ℝ => D.untwist c k hk (D.point c (D.lattice.mkQ p.1) p.2)) =
        (fun p : E × ℝ => D.point 0 (D.lattice.mkQ p.1) p.2) ∘
          (fun p : E × ℝ => (p.1 - k p.2, p.2)) := by
      funext p
      rw [untwist_mk, Function.comp_apply, map_sub]
    rw [h]
    exact (D.total_smooth 0).2.contMDiff.comp
      ((contDiff_fst.sub (hks.comp contDiff_snd)).prodMk contDiff_snd).contMDiff
  · apply D.contMDiff_total_of_comp 0
    have h : (fun p : E × ℝ => (D.untwist c k hk).symm (D.point 0 (D.lattice.mkQ p.1) p.2)) =
        (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) ∘
          (fun p : E × ℝ => (p.1 + k p.2, p.2)) := by
      funext p
      rw [untwist_symm_mk, Function.comp_apply, map_add]
    rw [h]
    exact (D.total_smooth c).2.contMDiff.comp
      ((contDiff_fst.add (hks.comp contDiff_snd)).prodMk contDiff_snd).contMDiff

/-- For `(M - 1)² = 0` the polynomial `p_c` untwists `A_{M,c}` smoothly over the circle. -/
theorem polynomial_untwist (D : Data E) [DiscreteTopology D.lattice] (c : E)
    (hM : (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) *
      (D.monodromy.toContinuousLinearMap - ContinuousLinearMap.id ℝ E) = 0) :
    ∃ k : C(ℝ, E), (∀ s, k s = polynomial D.monodromy c s) ∧
      ∃ hk : ∀ s, k (s + 1) = D.monodromy (k s) + c,
        ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk) ∧
        ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk).symm ∧
        ∀ z, D.base 0 (D.untwist c k hk z) = D.base c z := by
  obtain ⟨-, -, hrec⟩ := polynomial_recurrence D.monodromy hM c
  let k : C(ℝ, E) := ⟨polynomial D.monodromy c, (polynomial_smooth D.monodromy c).continuous⟩
  have hk : ∀ s, k (s + 1) = D.monodromy (k s) + c := hrec
  obtain ⟨h1, h2⟩ := D.untwist_smooth c k hk (polynomial_smooth D.monodromy c)
  refine ⟨k, fun s => rfl, hk, h1, h2, fun z => ?_⟩
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  rw [untwist_mk, base_mk, base_mk]

/-- The square-zero polynomial is natural under intertwiners. -/
theorem polynomial_natural {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (D : Data E) (D' : Data E') (L : Intertwiner D D') (v : E) (s : ℝ) :
    L.realMap (polynomial D.monodromy v s) = polynomial D'.monodromy (L.realMap v) s := by
  simp only [polynomial, map_add, map_smul, map_sub, L.commute]

/-! ### Constant conjugacy -/

/-- The constant translation by `[a]` conjugates `x ↦ M x + [c]` to `M` exactly when
`c + a - M a ∈ Λ`. -/
theorem constant_conjugacy (D : Data E) (c a : E) :
    (∀ x : D.Fibre, D.affine c (x - D.lattice.mkQ a) + D.lattice.mkQ a = D.fibreMonodromy x) ↔
      c + a - D.monodromy a ∈ D.lattice := by
  have key : ∀ x : D.Fibre, D.affine c (x - D.lattice.mkQ a) + D.lattice.mkQ a =
      D.fibreMonodromy x + D.lattice.mkQ (c + a - D.monodromy a) := by
    intro x
    rw [affine_apply, map_sub, fibreMonodromy_mk, map_sub, map_add]
    abel
  simp only [key, add_eq_left]
  constructor
  · intro h
    exact (Submodule.Quotient.mk_eq_zero D.lattice).mp (h 0)
  · intro h x
    exact (Submodule.Quotient.mk_eq_zero D.lattice).mpr h

/-- A constant conjugacy exists exactly when `c ∈ (I - M) E + Λ`. -/
theorem constant_conjugacy_exists (D : Data E) (c : E) :
    (∃ a : E, c + a - D.monodromy a ∈ D.lattice) ↔
      ∃ v : E, ∃ l : D.lattice, c = v - D.monodromy v + l := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, ⟨_, ha⟩, ?_⟩
    simp only [map_neg]
    abel
  · rintro ⟨v, l, rfl⟩
    refine ⟨-v, ?_⟩
    have : v - D.monodromy v + l + -v - D.monodromy (-v) = l := by
      rw [map_neg]
      abel
    rw [this]
    exact l.2

/-- Every affine mapping torus is smoothly untwisted, for an arbitrary monodromy. -/
theorem smooth_untwist (D : Data E) [DiscreteTopology D.lattice] (c : E) :
    ∃ k : C(ℝ, E), ∃ hk : ∀ s, k (s + 1) = D.monodromy (k s) + c,
      ContDiff ℝ ∞ k ∧
      ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk) ∧
      ContMDiff (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞ (D.untwist c k hk).symm := by
  obtain ⟨b, hb, -, hrec⟩ := smooth_recurrence D.monodromy c
  let k : C(ℝ, E) := ⟨b, hb.continuous⟩
  have hk : ∀ s, k (s + 1) = D.monodromy (k s) + c := hrec
  exact ⟨k, hk, hb, D.untwist_smooth c k hk hb⟩

/-! ### Changing the affine shift by a fixed lattice vector -/

/-- Changing the affine shift `d` by a lattice vector `t` fixed by the monodromy: the mapping
tori of `d - t` and `d` are smoothly identified by `[x, s] ↦ [x + [s t], s]`, the square-zero
polynomials differ by `s t`, the affine fibre maps agree, and the identification is the translation
section `s ↦ [s t]`, whose defect is the class of `t`. -/
theorem integral_fixed_shift_comparison (D : _root_.MappingTorus.LatticeModel.Data E)
    [DiscreteTopology D.lattice] (d : E) (t : D.lattice)
    (ht : D.monodromy t = t)
    (hM : (D.monodromy.toContinuousLinearMap-ContinuousLinearMap.id ℝ E) *
      (D.monodromy.toContinuousLinearMap-ContinuousLinearMap.id ℝ E) = 0) :
  ∃ F : D.Total (d-t) ≃ₜ D.Total d,
    ContMDiff (𝓘(ℝ,E × ℝ)) (𝓘(ℝ,E × ℝ)) ∞ F ∧
    ContMDiff (𝓘(ℝ,E × ℝ)) (𝓘(ℝ,E × ℝ)) ∞ F.symm ∧
    (∀ x s, F (D.point (d-t) x s) = D.point d (x+D.lattice.mkQ (s • (t:E))) s) ∧
    (∀ s, _root_.MappingTorus.LatticeModel.Data.polynomial D.monodromy d s =
      _root_.MappingTorus.LatticeModel.Data.polynomial D.monodromy (d-t) s+s • (t:E)) ∧
    D.affine (d-t)=D.affine d ∧
    ∃ f : D.Section, (∀ s, f.1 s=D.lattice.mkQ (s • (t:E))) ∧
      D.defect f=D.image.mkQ t := by
  have htl : D.lattice.mkQ (t : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr t.2
  have haff : D.affine (d - t) = D.affine d := by
    ext x
    rw [affine_apply, affine_apply, map_sub, htl, sub_zero]
  have hcont : Continuous fun s : ℝ => D.lattice.mkQ (s • (t : E)) :=
    D.lattice.continuous_mkQ.comp (continuous_id.smul continuous_const)
  let F : D.Total (d - t) ≃ₜ D.Total d :=
    D.descend D (d - t) d (fun s => Homeomorph.addRight (D.lattice.mkQ (s • (t : E))))
      (continuous_fst.add (hcont.comp continuous_snd))
      (by
        change Continuous (fun p : D.Fibre × ℝ => p.1 + -D.lattice.mkQ (p.2 • (t : E)))
        exact continuous_fst.add (hcont.comp continuous_snd).neg)
      (by
        intro s x
        change D.affine (d - t) x + D.lattice.mkQ ((s + 1) • (t : E)) =
          D.affine d (x + D.lattice.mkQ (s • (t : E)))
        rw [haff, affine_apply, affine_apply, map_add, fibreMonodromy_mk, D.monodromy.map_smul, ht,
          add_smul, one_smul, map_add, htl, add_zero]
        abel)
  have hF : ∀ x s, F (D.point (d - t) x s) = D.point d (x + D.lattice.mkQ (s • (t : E))) s :=
    fun x s => rfl
  have hFs : ∀ x s, F.symm (D.point d x s) = D.point (d - t) (x - D.lattice.mkQ (s • (t : E))) s := by
    intro x s
    apply F.injective
    rw [Homeomorph.apply_symm_apply, hF, sub_add_cancel]
  refine ⟨F, ?_, ?_, hF, ?_, haff, ?_⟩
  · apply D.contMDiff_total_of_comp (d - t)
    have h : (fun p : E × ℝ => F (D.point (d - t) (D.lattice.mkQ p.1) p.2)) =
        (fun p : E × ℝ => D.point d (D.lattice.mkQ p.1) p.2) ∘
          (fun p : E × ℝ => (p.1 + p.2 • (t : E), p.2)) := by
      funext p
      rw [hF, Function.comp_apply, map_add]
    rw [h]
    exact (D.total_smooth d).2.contMDiff.comp
      ((contDiff_fst.add (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd).contMDiff
  · apply D.contMDiff_total_of_comp d
    have h : (fun p : E × ℝ => F.symm (D.point d (D.lattice.mkQ p.1) p.2)) =
        (fun p : E × ℝ => D.point (d - t) (D.lattice.mkQ p.1) p.2) ∘
          (fun p : E × ℝ => (p.1 - p.2 • (t : E), p.2)) := by
      funext p
      rw [hFs, Function.comp_apply, map_sub]
    rw [h]
    exact (D.total_smooth (d - t)).2.contMDiff.comp
      ((contDiff_fst.sub (contDiff_snd.smul contDiff_const)).prodMk contDiff_snd).contMDiff
  · intro s
    simp only [polynomial, map_sub, ht, smul_sub]
    abel
  · let b : C(ℝ, E) := ⟨fun s => s • (t : E), continuous_id.smul continuous_const⟩
    let f : D.Section := ⟨⟨fun s => D.lattice.mkQ (s • (t : E)), hcont⟩, by
      intro s
      change D.lattice.mkQ ((s + 1) • (t : E)) = D.fibreMonodromy (D.lattice.mkQ (s • (t : E)))
      rw [fibreMonodromy_mk, D.monodromy.map_smul, ht, add_smul, one_smul, map_add, htl, add_zero]⟩
    refine ⟨f, fun s => rfl, ?_⟩
    exact D.defect_lift f b (fun s => rfl) t (fun s => by
      change (s + 1) • (t : E) - D.monodromy (s • (t : E)) = t
      rw [D.monodromy.map_smul, ht, add_smul, one_smul, add_sub_cancel_left])

end Data

end MappingTorus.LatticeModel

end
