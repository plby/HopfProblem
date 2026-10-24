/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.LatticeLifting

/-!
# The affine mapping torus as a smooth manifold

The projection `E × ℝ → A_{M,c}`, `(x, s) ↦ [[x], s]`, is a covering map: it is the quotient by the
group of affine maps `(x, s) ↦ (F^n x + l, s + n)` with `F x = M x + c` and `l ∈ Λ`, every point of
which has a neighbourhood disjoint from its nontrivial translates.  Pushing forward the charts of
`E × ℝ` makes `A_{M,c}` a smooth manifold for which the projection is a local diffeomorphism.  For
a full lattice in a finite-dimensional space the mapping torus is Hausdorff, second countable and
compact, and its map to the circle `ℝ / ℤ` is locally trivial with fibre the torus.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace MappingTorus.LatticeModel

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Data

/-! ### The affine lift and its powers -/

/-- The affine map `x ↦ M x + c` of `E`. -/
def affineLift (D : Data E) (c : E) : E ≃ₜ E :=
  D.monodromy.toHomeomorph.trans (Homeomorph.addRight c)

theorem affineLift_apply (D : Data E) (c x : E) : D.affineLift c x = D.monodromy x + c :=
  rfl

theorem affineLift_symm_apply (D : Data E) (c x : E) :
    (D.affineLift c).symm x = D.monodromy.symm (x - c) := by
  change D.monodromy.symm (x + -c) = _
  rw [sub_eq_add_neg]

/-- The inverse monodromy preserves the lattice. -/
theorem monodromy_symm_mem (D : Data E) {v : E} (hv : v ∈ D.lattice) :
    D.monodromy.symm v ∈ D.lattice := by
  have h := D.integral_apply (D.integral.symm ⟨v, hv⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  have h' : D.monodromy.symm v = (D.integral.symm ⟨v, hv⟩ : E) := by
    rw [← D.monodromy.symm_apply_apply (D.integral.symm ⟨v, hv⟩ : E), ← h]
  rw [h']
  exact (D.integral.symm ⟨v, hv⟩).2

/-- The monodromy preserves the lattice. -/
theorem monodromy_mem (D : Data E) {v : E} (hv : v ∈ D.lattice) : D.monodromy v ∈ D.lattice := by
  rw [← D.integral_apply ⟨v, hv⟩]
  exact (D.integral ⟨v, hv⟩).2

/-- Integer powers of the monodromy preserve the lattice. -/
theorem monodromy_zpow_mem (D : Data E) (n : ℤ) {v : E} (hv : v ∈ D.lattice) :
    (D.monodromy.toHomeomorph ^ n) v ∈ D.lattice := by
  induction n using Int.induction_on generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply]
    exact ih (D.monodromy_mem hv)
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply]
    exact ih (D.monodromy_symm_mem hv)

/-- Integer powers of the monodromy are continuous linear maps. -/
theorem monodromy_zpow_linear (D : Data E) (n : ℤ) :
    ∃ L : E →L[ℝ] E, ∀ x, (D.monodromy.toHomeomorph ^ n) x = L x := by
  induction n using Int.induction_on with
  | zero => exact ⟨ContinuousLinearMap.id ℝ E, fun x => by simp⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L.comp (D.monodromy : E →L[ℝ] E), fun x => ?_⟩
    rw [zpow_add_one, Homeomorph.mul_apply, hL]
    rfl
  | pred n ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L.comp (D.monodromy.symm : E →L[ℝ] E), fun x => ?_⟩
    rw [zpow_sub_one, Homeomorph.mul_apply, hL]
    rfl

/-- Powers of the affine lift are affine over powers of the monodromy. -/
theorem affineLift_zpow_add (D : Data E) (c : E) (n : ℤ) (x v : E) :
    (D.affineLift c ^ n) (x + v) = (D.affineLift c ^ n) x + (D.monodromy.toHomeomorph ^ n) v := by
  induction n using Int.induction_on generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply,
      Homeomorph.mul_apply, affineLift_apply, affineLift_apply]
    have h : D.monodromy (x + v) + c = (D.monodromy x + c) + D.monodromy v := by
      rw [map_add]; abel
    rw [h, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply,
      Homeomorph.mul_apply]
    have h1 : ∀ y, (D.affineLift c)⁻¹ y = (D.affineLift c).symm y := fun _ => rfl
    have h2 : ∀ y, (D.monodromy.toHomeomorph)⁻¹ y = D.monodromy.symm y := fun _ => rfl
    rw [h1, h1, h2, affineLift_symm_apply, affineLift_symm_apply, add_sub_right_comm, map_add]
    exact ih _ _

/-- Integer powers of the affine lift are smooth. -/
theorem affineLift_zpow_contDiff (D : Data E) (c : E) (n : ℤ) :
    ContDiff ℝ ∞ (D.affineLift c ^ n) := by
  obtain ⟨L, hL⟩ := D.monodromy_zpow_linear n
  have h : ⇑(D.affineLift c ^ n) = fun x => L x + (D.affineLift c ^ n) 0 := by
    funext x
    have := D.affineLift_zpow_add c n 0 x
    rw [zero_add] at this
    rw [this, hL, add_comm]
  rw [h]
  exact L.contDiff.add contDiff_const

/-- The projection of the affine lift is the affine torus map. -/
theorem mkQ_affineLift_zpow (D : Data E) (c : E) (n : ℤ) (x : E) :
    D.lattice.mkQ ((D.affineLift c ^ n) x) = (D.affine c ^ n) (D.lattice.mkQ x) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
    congr 1

/-! ### The relation and the projection -/

/-- The defining relation of the mapping torus. -/
theorem point_eq_point_iff (D : Data E) (c : E) (x y : D.Fibre) (s t : ℝ) :
    D.point c x s = D.point c y t ↔ ∃ n : ℤ, t = s + n ∧ y = (D.affine c ^ n) x := by
  change Quotient.mk _ (x, s) = Quotient.mk _ (y, t) ↔ _
  rw [Quotient.eq]
  change (∃ n : ℤ, _root_.MappingTorus.deck (D.affine c).symm n (s, x) = (t, y)) ↔ _
  have hpow : ∀ n : ℤ, ((D.affine c).symm ^ (-n)) = D.affine c ^ n := by
    intro n
    rw [zpow_neg, ← inv_zpow]
    rfl
  simp only [_root_.MappingTorus.deck, Prod.mk.injEq, hpow]
  constructor
  · rintro ⟨n, ht, hy⟩
    exact ⟨n, ht.symm, hy.symm⟩
  · rintro ⟨n, ht, hy⟩
    exact ⟨n, ht.symm, hy.symm⟩

/-- The projection `E × ℝ → A_{M,c}`. -/
def projection (D : Data E) (c : E) (p : E × ℝ) : D.Total c :=
  D.point c (D.lattice.mkQ p.1) p.2

theorem projection_apply (D : Data E) (c : E) (p : E × ℝ) :
    D.projection c p = D.point c (D.lattice.mkQ p.1) p.2 :=
  rfl

/-- Every point of the mapping torus has the form `[x, s]`. -/
theorem point_surjective (D : Data E) (c : E) (z : D.Total c) : ∃ x s, D.point c x s = z := by
  obtain ⟨⟨x, s⟩, rfl⟩ := Quotient.mk_surjective z
  exact ⟨x, s, rfl⟩

/-- The projection from `(E / Λ) × ℝ` is continuous. -/
theorem continuous_point (D : Data E) (c : E) :
    Continuous (fun p : D.Fibre × ℝ => D.point c p.1 p.2) :=
  continuous_quotient_mk'

/-- The projection from `(E / Λ) × ℝ` is open. -/
theorem isOpenMap_point (D : Data E) (c : E) :
    IsOpenMap (fun p : D.Fibre × ℝ => D.point c p.1 p.2) := by
  intro U hU
  apply (isQuotientMap_quotient_mk' (s := D.positiveSetoid c)).isOpen_preimage.mp
  have h : (Quotient.mk (D.positiveSetoid c)) ⁻¹'
      ((fun p : D.Fibre × ℝ => D.point c p.1 p.2) '' U) =
      ⋃ n : ℤ, (fun p : D.Fibre × ℝ => ((D.affine c ^ n) p.1, p.2 + n)) '' U := by
    ext ⟨y, t⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨x, s, hU, he⟩
      obtain ⟨n, ht, hy⟩ := (D.point_eq_point_iff c x y s t).mp he
      exact ⟨n, x, s, hU, by rw [hy, ht]⟩
    · rintro ⟨n, x, s, hU, he⟩
      refine ⟨x, s, hU, (D.point_eq_point_iff c x y s t).mpr ⟨n, ?_, ?_⟩⟩
      · exact (congrArg Prod.snd he).symm
      · exact (congrArg Prod.fst he).symm
  change IsOpen ((Quotient.mk (D.positiveSetoid c)) ⁻¹'
      ((fun p : D.Fibre × ℝ => D.point c p.1 p.2) '' U))
  rw [h]
  refine isOpen_iUnion fun n => ?_
  let h : (D.Fibre × ℝ) ≃ₜ (D.Fibre × ℝ) :=
    (D.affine c ^ n).prodCongr (Homeomorph.addRight (n : ℝ))
  exact h.isOpenMap U hU

/-! ### The deck group of the projection -/

/-- Integer powers of the monodromy are additive. -/
theorem monodromy_zpow_add (D : Data E) (n : ℤ) (v w : E) :
    (D.monodromy.toHomeomorph ^ n) (v + w) =
      (D.monodromy.toHomeomorph ^ n) v + (D.monodromy.toHomeomorph ^ n) w := by
  obtain ⟨L, hL⟩ := D.monodromy_zpow_linear n
  rw [hL, hL, hL, map_add]

/-- The affine permutation `(x, s) ↦ (F^n x + l, s + n)` of `E × ℝ`. -/
def deckPerm (D : Data E) (c : E) (n : ℤ) (l : E) : Equiv.Perm (E × ℝ) :=
  ((D.affineLift c ^ n).toEquiv.trans (Equiv.addRight l)).prodCongr (Equiv.addRight (n : ℝ))

theorem deckPerm_apply (D : Data E) (c : E) (n : ℤ) (l : E) (p : E × ℝ) :
    D.deckPerm c n l p = ((D.affineLift c ^ n) p.1 + l, p.2 + n) :=
  rfl

/-- The group of affine permutations `(x, s) ↦ (F^n x + l, s + n)` with `l ∈ Λ`. -/
def deckGroup (D : Data E) (c : E) : Subgroup (Equiv.Perm (E × ℝ)) where
  carrier := {g | ∃ n : ℤ, ∃ l ∈ D.lattice, ∀ p, g p = ((D.affineLift c ^ n) p.1 + l, p.2 + n)}
  mul_mem' := by
    rintro g h ⟨n, l, hl, hg⟩ ⟨m, k, hk, hh⟩
    refine ⟨n + m, (D.monodromy.toHomeomorph ^ n) k + l,
      add_mem (D.monodromy_zpow_mem n hk) hl, fun p => ?_⟩
    rw [Equiv.Perm.mul_apply, hh, hg]
    refine Prod.ext ?_ ?_
    · simp only
      rw [D.affineLift_zpow_add, zpow_add, Homeomorph.mul_apply, add_assoc]
    · simp only [Int.cast_add]
      ring
  one_mem' := ⟨0, 0, zero_mem _, fun p => by simp⟩
  inv_mem' := by
    rintro g ⟨n, l, hl, hg⟩
    refine ⟨-n, -(D.monodromy.toHomeomorph ^ (-n)) l, neg_mem (D.monodromy_zpow_mem _ hl),
      fun p => ?_⟩
    apply g.injective
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hg]
    refine Prod.ext ?_ ?_
    · simp only
      rw [D.affineLift_zpow_add, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
        Homeomorph.one_apply]
      have h0 : (D.monodromy.toHomeomorph ^ n) (-(D.monodromy.toHomeomorph ^ (-n)) l) =
          -((D.monodromy.toHomeomorph ^ n) ((D.monodromy.toHomeomorph ^ (-n)) l)) := by
        obtain ⟨L, hL⟩ := D.monodromy_zpow_linear n
        rw [hL, hL, map_neg]
      rw [h0, ← Homeomorph.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Homeomorph.one_apply]
      abel
    · simp only [Int.cast_neg]
      ring

theorem deckPerm_mem (D : Data E) (c : E) (n : ℤ) {l : E} (hl : l ∈ D.lattice) :
    D.deckPerm c n l ∈ D.deckGroup c :=
  ⟨n, l, hl, fun _ => rfl⟩

/-- The projection `E × ℝ → A_{M,c}` is the quotient by the deck group, and every point has a
neighbourhood disjoint from its nontrivial translates. -/
theorem projection_isQuotientCoveringMap (D : Data E) (c : E) [DiscreteTopology D.lattice] :
    IsQuotientCoveringMap (D.projection c) (D.deckGroup c) where
  toIsQuotientMap :=
    (isQuotientMap_quotient_mk' (s := D.positiveSetoid c)).comp
      (D.lattice.isOpenQuotientMap_mkQ.prodMap IsOpenQuotientMap.id).isQuotientMap
  continuous_const_smul := by
    intro g
    obtain ⟨n, l, hl, hg⟩ := g.2
    have h' : ∀ p : E × ℝ, g • p = ((D.affineLift c ^ n) p.1 + l, p.2 + n) := hg
    have h : (fun p : E × ℝ => g • p) =
        fun p : E × ℝ => ((D.affineLift c ^ n) p.1 + l, p.2 + n) := funext h'
    rw [h]
    fun_prop
  apply_eq_iff_mem_orbit := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    constructor
    · intro he
      obtain ⟨n, hst, hxy⟩ := (D.point_eq_point_iff c _ _ t s).mp he.symm
      change D.lattice.mkQ x = (D.affine c ^ n) (D.lattice.mkQ y) at hxy
      have hl : x - (D.affineLift c ^ n) y ∈ D.lattice := by
        apply (Submodule.Quotient.eq D.lattice).mp
        change D.lattice.mkQ x = D.lattice.mkQ _
        rw [D.mkQ_affineLift_zpow]
        exact hxy
      refine ⟨⟨D.deckPerm c n _, D.deckPerm_mem c n hl⟩, ?_⟩
      change D.deckPerm c n _ (y, t) = (x, s)
      rw [deckPerm_apply]
      refine Prod.ext ?_ hst.symm
      simp
    · rintro ⟨⟨g, n, l, hl, hg⟩, hgp⟩
      change g (y, t) = (x, s) at hgp
      rw [hg] at hgp
      simp only [Prod.mk.injEq] at hgp
      obtain ⟨rfl, rfl⟩ := hgp
      apply ((D.point_eq_point_iff c _ _ t _).mpr ⟨n, rfl, ?_⟩).symm
      change D.lattice.mkQ ((D.affineLift c ^ n) y + l) = (D.affine c ^ n) (D.lattice.mkQ y)
      have hl0 : D.lattice.mkQ l = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr hl
      rw [map_add, hl0, add_zero,
        D.mkQ_affineLift_zpow]
  disjoint := by
    rintro ⟨x, s⟩
    obtain ⟨ε, hε, hball⟩ := D.lattice_disjoint_balls
    refine ⟨Metric.ball x (ε / 2) ×ˢ Set.Ioo (s - 1 / 2) (s + 1 / 2),
      (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨Metric.mem_ball_self (half_pos hε),
        by constructor <;> linarith⟩, ?_⟩
    rintro g ⟨_, ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, ⟨hy', ht'⟩⟩
    obtain ⟨n, l, hl, hg⟩ := g.2
    have hgyt : g • (y, t) = ((D.affineLift c ^ n) y + l, t + n) := hg (y, t)
    change (g • (y, t)).1 ∈ Metric.ball x (ε / 2) at hy'
    change (g • (y, t)).2 ∈ Set.Ioo (s - 1 / 2) (s + 1 / 2) at ht'
    rw [hgyt] at hy' ht'
    have hn : n = 0 := by
      have h1 : n < 1 := by
        exact_mod_cast (show (n : ℝ) < 1 by linarith [ht.1, ht.2, ht'.1, ht'.2])
      have h2 : -1 < n := by
        exact_mod_cast (show (-1 : ℝ) < n by linarith [ht.1, ht.2, ht'.1, ht'.2])
      omega
    subst hn
    simp only [zpow_zero, Homeomorph.one_apply] at hy'
    have hl0 : l = 0 := by
      by_contra hne
      have hd := hball ⟨l, hl⟩ 0 (fun h => hne (congrArg Subtype.val h))
      apply Set.disjoint_left.mp hd (Metric.mem_ball_self hε)
      rw [Metric.mem_ball] at hy hy' ⊢
      change dist l 0 < ε
      rw [dist_zero_right]
      calc ‖l‖ = dist (y + l) y := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ dist (y + l) x + dist y x := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hy' hy
        _ = ε := add_halves ε
    apply Subtype.ext
    apply Equiv.ext
    intro p
    rw [hg p, hl0]
    simp

/-! ### Smooth structure pushed forward along a quotient covering -/

section QuotientManifold

variable {V Q G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace Q] [Group G]
  [MulAction G V] {q : V → Q}

/-- The charts pushed forward along a quotient covering of a real normed space by smooth deck
transformations form a smooth atlas, and the covering is a local diffeomorphism for it. -/
private theorem quotientCovering_smooth (hq : IsQuotientCoveringMap q G)
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (fun x : V => g • x)) (hs : Function.Surjective q) :
    letI := hq.isCoveringMap.isLocalHomeomorph.chartedSpace (H := V) hs
    IsManifold 𝓘(ℝ, V) ∞ Q ∧ IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ q := by
  let := hq.isCoveringMap.isLocalHomeomorph.chartedSpace (H := V) hs
  set hl := hq.isCoveringMap.isLocalHomeomorph
  set r := hs.hasRightInverse.choose
  have hchart : ∀ y, chartAt V y = (hl.localInverseAt (r y)).trans (OpenPartialHomeomorph.refl V) :=
    fun y => rfl
  have hlift : ∀ a : V, ContDiffOn ℝ ∞ (hl.localInverseAt a ∘ q) (q ⁻¹' (hl.localInverseAt a).source) :=
    fun a => (CoveringQuotient.contMDiffOn_lift hq ∞ hG a).contDiffOn
  have hsymm : ∀ a : V, ((hl.localInverseAt a).symm : V → Q) = q := fun a => hl.localInverseAt_symm a
  have hman : IsManifold 𝓘(ℝ, V) ∞ Q := by
    apply isManifold_of_contDiffOn
    rintro e e' ⟨x, rfl⟩ ⟨y, rfl⟩
    simp only [chartAt_self_eq, OpenPartialHomeomorph.trans_refl, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Set.range_id, Set.preimage_id_eq, Set.inter_univ,
      Function.id_comp, Function.comp_id]
    refine (hlift (r y)).mono ?_ |>.congr ?_
    · intro z hz
      have h := hz.2
      simp only [OpenPartialHomeomorph.symm_symm, Set.mem_preimage] at h
      rw [hsymm] at h
      exact h
    · intro z _
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm]
      rfl
  have hext : ∀ y, (extChartAt 𝓘(ℝ, V) y : Q → V) = hl.localInverseAt (r y) := by
    intro y
    rw [extChartAt_coe, hchart, OpenPartialHomeomorph.trans_refl, modelWithCornersSelf_coe,
      Function.id_comp]
  have hext_symm : ∀ y, ((extChartAt 𝓘(ℝ, V) y).symm : V → Q) = q := by
    intro y
    rw [extChartAt_coe_symm, hchart, OpenPartialHomeomorph.trans_refl, modelWithCornersSelf_coe_symm,
      Function.comp_id, hsymm]
  have hsrc : ∀ y, y ∈ (hl.localInverseAt (r y)).source := by
    intro y
    have h := mem_chart_source V y
    rw [hchart, OpenPartialHomeomorph.trans_refl] at h
    exact h
  have hproj : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ q := by
    intro x
    rw [contMDiffAt_iff_target_of_mem_source (mem_chart_source V (q x))]
    refine ⟨hq.continuous.continuousAt, ?_⟩
    rw [hext]
    exact ((hlift (r (q x))).contDiffAt
      (((hl.localInverseAt (r (q x))).open_source.preimage hq.continuous).mem_nhds
        (hsrc (q x)))).contMDiffAt
  have hinv : ∀ a, ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (hl.localInverseAt a)
      (hl.localInverseAt a).source := by
    intro a y hy
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_source_of_mem_source (mem_chart_source V y), hext_symm,
      modelWithCornersSelf_coe, Set.range_id]
    have hw : q (extChartAt 𝓘(ℝ, V) y y) = y := by
      rw [hext]
      exact hl.apply_localInverseAt_of_mem (hsrc y)
    have hmem : extChartAt 𝓘(ℝ, V) y y ∈ q ⁻¹' (hl.localInverseAt a).source := by
      rw [Set.mem_preimage, hw]
      exact hy
    exact ((hlift a).contDiffAt (((hl.localInverseAt a).open_source.preimage
      hq.continuous).mem_nhds hmem)).contMDiffAt.contMDiffWithinAt
  refine ⟨hman, fun x => ?_⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V Q ∞ :=
    { toPartialEquiv := (hl.localInverseAt x).symm.toPartialEquiv
      open_source := (hl.localInverseAt x).open_target
      open_target := (hl.localInverseAt x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (hl.localInverseAt x).symm
          (hl.localInverseAt x).target
        rw [hsymm]
        exact hproj.contMDiffOn
      contMDiffOn_invFun := hinv x }
  refine ⟨Φ, hl.self_mem_localInverseAt_target, ?_⟩
  intro y _
  change q y = (hl.localInverseAt x).symm y
  rw [hsymm]

end QuotientManifold

/-! ### The covering, the charts and the smooth structure -/

/-- The projection `E × ℝ → A_{M,c}` is a covering map. -/
theorem total_covering (D : Data E) (c : E) [DiscreteTopology D.lattice] :
    IsCoveringMap (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) :=
  (D.projection_isQuotientCoveringMap c).isCoveringMap

/-- The projection `E × ℝ → A_{M,c}` is surjective. -/
theorem total_projection_surjective (D : Data E) (c : E) :
    Function.Surjective (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) := by
  intro z
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  obtain ⟨y, rfl⟩ := D.lattice.mkQ_surjective x
  exact ⟨(y, s), rfl⟩

/-- The charts of `A_{M,c}` pushed forward from `E × ℝ` along the covering projection. -/
@[instance_reducible]
def totalChartedSpace (D : Data E) (c : E) [DiscreteTopology D.lattice] :
    ChartedSpace (E × ℝ) (D.Total c) :=
  (D.total_covering c).isLocalHomeomorph.chartedSpace (D.total_projection_surjective c)

attribute [instance] totalChartedSpace

/-- The deck transformations of the projection are smooth. -/
theorem deckGroup_smooth (D : Data E) (c : E) (g : D.deckGroup c) :
    ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) ∞ (fun x : E × ℝ => g • x) := by
  obtain ⟨n, l, hl, hg⟩ := g.2
  have h' : ∀ p : E × ℝ, g • p = ((D.affineLift c ^ n) p.1 + l, p.2 + n) := hg
  have h : (fun p : E × ℝ => g • p) =
      fun p : E × ℝ => ((D.affineLift c ^ n) p.1 + l, p.2 + n) := funext h'
  rw [h]
  apply ContDiff.contMDiff
  exact (((D.affineLift_zpow_contDiff c n).comp contDiff_fst).add contDiff_const).prodMk
    (contDiff_snd.add contDiff_const)

/-- `A_{M,c}` is a smooth manifold and the projection is a local diffeomorphism. -/
theorem total_smooth (D : Data E) (c : E) [DiscreteTopology D.lattice] :
    IsManifold (𝓘(ℝ, E × ℝ)) ∞ (D.Total c) ∧
      IsLocalDiffeomorph (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, E × ℝ)) ∞
        (fun p : E × ℝ => D.point c (D.lattice.mkQ p.1) p.2) :=
  quotientCovering_smooth (D.projection_isQuotientCoveringMap c) (D.deckGroup_smooth c)
    (D.total_projection_surjective c)

/-! ### The base circle -/

/-- The projection of `A_{M,c}` to the circle `ℝ / ℤ`. -/
def base (D : Data E) (c : E) : C(D.Total c, _root_.MappingTorus.Circle) where
  toFun := Quotient.lift (fun p : D.Fibre × ℝ => (p.2 : _root_.MappingTorus.Circle)) (by
    rintro ⟨x, s⟩ ⟨y, t⟩ h
    obtain ⟨n, rfl, -⟩ := (D.point_eq_point_iff c x y s t).mp (Quotient.sound h)
    exact (_root_.MappingTorus.circle_coe_eq_iff s (s + n)).mpr ⟨n, rfl⟩)
  continuous_toFun :=
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd).quotient_lift _

/-- The base map reads off the time coordinate. -/
theorem base_mk (D : Data E) (c : E) (x : D.Fibre) (s : ℝ) :
    D.base c (D.point c x s) = (s : _root_.MappingTorus.Circle) :=
  rfl

/-- Swapping the coordinates identifies `A_{M,c}` with the mapping torus of the inverse affine
torus map in the convention of `MappingTorus.Torus`. -/
def torusHomeomorph (D : Data E) (c : E) :
    D.Total c ≃ₜ _root_.MappingTorus.Torus (D.affine c).symm where
  toFun := Quotient.map' Prod.swap (fun _ _ h => h)
  invFun := Quotient.map' Prod.swap (fun _ _ h => h)
  left_inv := by
    rintro ⟨p⟩
    rfl
  right_inv := by
    rintro ⟨p⟩
    rfl
  continuous_toFun := continuous_swap.quotient_map' _
  continuous_invFun := continuous_swap.quotient_map' _

theorem torusHomeomorph_point (D : Data E) (c : E) (x : D.Fibre) (s : ℝ) :
    D.torusHomeomorph c (D.point c x s) = _root_.MappingTorus.mk (D.affine c).symm (s, x) :=
  rfl

theorem torusHomeomorph_base (D : Data E) (c : E) (z : D.Total c) :
    _root_.MappingTorus.base (D.affine c).symm (D.torusHomeomorph c z) = D.base c z := by
  obtain ⟨x, s, rfl⟩ := D.point_surjective c z
  rfl

/-- The map to the circle is locally trivial with fibre the torus. -/
theorem base_bundle (D : Data E) (c : E) :
    ∀ a : _root_.MappingTorus.Circle, ∃ U : Set _root_.MappingTorus.Circle,
      IsOpen U ∧ a ∈ U ∧ ∃ h : {z : D.Total c // D.base c z ∈ U} ≃ₜ U × D.Fibre,
        ∀ z, (h z).1.1 = D.base c z.1 := by
  intro a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  set a0 : ℝ := t + 1 / 2
  have hne : ((t : ℝ) : _root_.MappingTorus.Circle) ≠ (a0 : _root_.MappingTorus.Circle) := by
    intro h
    obtain ⟨n, hn⟩ := (_root_.MappingTorus.circle_coe_eq_iff _ _).mp h
    have h1 : (n : ℝ) = 1 / 2 := by simp only [a0] at hn; linarith
    have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
    omega
  let f := (D.affine c).symm
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) a0
  refine ⟨{(a0 : _root_.MappingTorus.Circle)}ᶜ, isOpen_compl_singleton, hne, ?_⟩
  let h1 : {z : D.Total c // D.base c z ∈ ({(a0 : _root_.MappingTorus.Circle)}ᶜ : Set _)} ≃ₜ
      {q : _root_.MappingTorus.Torus f // _root_.MappingTorus.base f q ≠ (a0 : _)} :=
    (D.torusHomeomorph c).subtype (fun z => by
      rw [torusHomeomorph_base]
      rfl)
  let h2 := _root_.MappingTorus.intervalHomeomorph f a0
  let h3 : (Set.Ioo a0 (a0 + 1) × D.Fibre) ≃ₜ
      (({(a0 : _root_.MappingTorus.Circle)}ᶜ : Set _root_.MappingTorus.Circle) × D.Fibre) :=
    e.toHomeomorphSourceTarget.prodCongr (Homeomorph.refl _)
  refine ⟨(h1.trans h2).trans h3, fun z => ?_⟩
  have hw := _root_.MappingTorus.intervalHomeomorph_symm_coe f a0 (h2 (h1 z))
  rw [Homeomorph.symm_apply_apply] at hw
  have hb := congrArg (_root_.MappingTorus.base f) hw
  rw [_root_.MappingTorus.base_mk] at hb
  change ((h2 (h1 z)).1 : ℝ) = (D.base c z.1)
  rw [← torusHomeomorph_base]
  exact hb.symm

/-! ### Separation, countability and compactness -/

/-- The integer translations of `(E / Λ) × ℝ` act freely. -/
theorem positive_deck_free (D : Data E) (c : E) (j : ℤ) (p : D.Fibre × ℝ) :
    ((D.affine c ^ j) p.1, p.2 + (j : ℝ)) = p → j = 0 := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [add_eq_left, Int.cast_eq_zero] at h2
  exact h2

/-- The integer translations of `(E / Λ) × ℝ` act properly discontinuously. -/
theorem positive_deck_proper (D : Data E) (c : E) (K : Set (D.Fibre × ℝ)) (hK : IsCompact K) :
    {j : ℤ | (((fun p : D.Fibre × ℝ => ((D.affine c ^ j) p.1, p.2 + (j : ℝ))) '' K) ∩ K).Nonempty}.Finite := by
  obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨M', hM'⟩ := (hK.image continuous_snd).bddAbove
  apply (Set.finite_Icc (⌊m - M'⌋) (⌈M' - m⌉)).subset
  rintro j ⟨_, ⟨p, hp, rfl⟩, hq⟩
  have h1 : m ≤ p.2 := hm ⟨p, hp, rfl⟩
  have h2 : p.2 ≤ M' := hM' ⟨p, hp, rfl⟩
  have h3 : m ≤ p.2 + j := hm ⟨_, hq, rfl⟩
  have h4 : p.2 + j ≤ M' := hM' ⟨_, hq, rfl⟩
  constructor
  · have : ((⌊m - M'⌋ : ℤ) : ℝ) ≤ j := (Int.floor_le _).trans (by linarith)
    exact_mod_cast this
  · have : (j : ℝ) ≤ ⌈M' - m⌉ := (by linarith : (j : ℝ) ≤ M' - m).trans (Int.le_ceil _)
    exact_mod_cast this

/-- The dimension of `A_{M,c}` is one more than that of the fibre. -/
theorem total_dimension [FiniteDimensional ℝ E] :
    Module.finrank ℝ (E × ℝ) = Module.finrank ℝ E + 1 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- For a full lattice, `A_{M,c}` is Hausdorff, second countable and compact. -/
theorem total_topology (D : Data E) (c : E) [FiniteDimensional ℝ E]
    [DiscreteTopology D.lattice] [IsZLattice ℝ D.lattice] :
    T2Space (D.Total c) ∧ SecondCountableTopology (D.Total c) ∧ CompactSpace (D.Total c) := by
  obtain ⟨hT2, hSC, hC⟩ := D.fibre_topology
  have := hT2
  have := hSC
  have := hC
  refine ⟨?_, ?_, ?_⟩
  · rw [t2Space_iff]
    intro z w hzw
    by_cases hb : D.base c z = D.base c w
    · obtain ⟨U, hU, ha, h, hh⟩ := D.base_bundle c (D.base c z)
      have hsub : T2Space {z : D.Total c // D.base c z ∈ U} := h.isEmbedding.t2Space
      have hopen : IsOpen {z : D.Total c | D.base c z ∈ U} := hU.preimage (D.base c).continuous
      have hzU : D.base c z ∈ U := ha
      have hwU : D.base c w ∈ U := hb ▸ ha
      obtain ⟨u, v, hu, hv, hzu, hwv, huv⟩ :=
        t2_separation (x := (⟨z, hzU⟩ : {z : D.Total c // D.base c z ∈ U})) (y := ⟨w, hwU⟩)
          (fun h => hzw (congrArg Subtype.val h))
      refine ⟨Subtype.val '' u, Subtype.val '' v, hopen.isOpenMap_subtype_val u hu,
        hopen.isOpenMap_subtype_val v hv, ⟨_, hzu, rfl⟩, ⟨_, hwv, rfl⟩, ?_⟩
      exact (Set.disjoint_image_iff Subtype.val_injective).mpr huv
    · obtain ⟨u, v, hu, hv, hzu, hwv, huv⟩ := t2_separation hb
      exact ⟨_, _, hu.preimage (D.base c).continuous, hv.preimage (D.base c).continuous, hzu, hwv,
        huv.preimage _⟩
  · exact TopologicalSpace.Quotient.secondCountableTopology (D.isOpenMap_point c)
  · refine ⟨?_⟩
    have hsurj : (fun p : D.Fibre × ℝ => D.point c p.1 p.2) '' (Set.univ ×ˢ Set.Icc 0 1) =
        Set.univ := by
      refine Set.eq_univ_of_forall fun z => ?_
      obtain ⟨x, s, rfl⟩ := D.point_surjective c z
      refine ⟨((D.affine c ^ (-⌊s⌋)) x, Int.fract s), ⟨Set.mem_univ _,
        Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
      apply ((D.point_eq_point_iff c _ _ _ _).mpr ⟨-⌊s⌋, ?_, rfl⟩).symm
      rw [Int.fract, Int.cast_neg, sub_eq_add_neg]
    rw [← hsurj]
    exact (isCompact_univ.prod isCompact_Icc).image (D.continuous_point c)

end Data

end MappingTorus.LatticeModel

end
