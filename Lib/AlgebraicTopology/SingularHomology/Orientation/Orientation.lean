/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib
public import Lib.AlgebraicTopology.SingularHomology.Orientation.OrientationCover

/-!
# Orientations of a manifold

A *local orientation* of an `n`-manifold `M` at `x` is a generator of the local homology
`H_n(M, M ∖ {x}) ≅ ℤ`, and an *orientation* is a locally consistent choice of local orientations
(Hatcher, *Algebraic Topology*, §3.3): a family `μ : ∀ x, H_n(M, M ∖ {x})` of generators such
that every point has a compact homology ball `K` (`x ∈ interior K`) and a class
`β ∈ H_n(M, M ∖ K)` restricting to `μ y` for all `y ∈ K`.

* `ManifoldOrientation.IsGenerator`, `ManifoldOrientation.IsLocallyConsistent`,
  `ManifoldOrientation.Orientation M n`, `ManifoldOrientation.IsOrientable M n`.

Sections of the local homology covering give locally consistent families
(`isLocallyConsistent_sectionClass`), and the lifting criterion for covering spaces gives the
first existence theorem: **a simply connected manifold is orientable**
(`isOrientable_of_simplyConnectedSpace`, Hatcher, the corollary of Proposition 3.25): the
identity of `M` lifts through the covering `proj : LocalHomologyCover M n → M` starting at a
generator, the lifted section is locally consistent, and the set of points where it is a
generator is clopen.

## Main definitions and results

* `ManifoldOrientation.Orientation`, `ManifoldOrientation.IsOrientable`.
* `ManifoldOrientation.isGenerator_localRestriction_iff` : along a homology ball, generators
  correspond to generators.
* `ManifoldOrientation.sectionClass`, `ManifoldOrientation.isLocallyConsistent_sectionClass`.
* `ManifoldOrientation.isOrientable_of_simplyConnectedSpace`.

## References

* [Allen Hatcher, *Algebraic Topology*][hatcher02], §3.3, orientations and Proposition 3.25

## Tags

orientation, local orientation, simply connected, covering space
-/

open Set Function Topology

@[expose] public noncomputable section

namespace ManifoldOrientation

open RelativeSingularHomology

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-! ### Generators and local consistency -/

/-- A class of the local homology at `x` is a generator if it spans. -/
def IsGenerator {x : M} (μ : localHomology M x n) : Prop := Submodule.span ℤ {μ} = ⊤

/-- Generators correspond under linear equivalences. -/
theorem span_singleton_eq_top_iff_of_linearEquiv {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] (e : A ≃ₗ[ℤ] B) (a : A) :
    Submodule.span ℤ {e a} = ⊤ ↔ Submodule.span ℤ {a} = ⊤ := by
  rw [← Submodule.map_eq_top_iff (e := e), Submodule.map_span, Set.image_singleton]
  rfl

/-- A linear equivalence with `ℤ` carries `1` to a generator. -/
theorem span_singleton_symm_one_eq_top {A : Type*} [AddCommGroup A] [Module ℤ A] (e : A ≃ₗ[ℤ] ℤ) :
    Submodule.span ℤ {e.symm 1} = ⊤ := by
  rw [← span_singleton_eq_top_iff_of_linearEquiv e, e.apply_symm_apply, eq_top_iff]
  intro m _
  rw [Submodule.mem_span_singleton]
  exact ⟨m, by simp⟩

/-- Along a homology ball, the restriction of `β` at `y ∈ K` is a generator iff `β` spans. -/
theorem isGenerator_localRestriction_iff {K : Set M} (hKb : IsHomologyBall M n K) {y : M} (hy : y ∈ K)
    (β : RelativeHomology M Kᶜ n) :
    IsGenerator (localRestriction hy n β) ↔ Submodule.span ℤ {β} = ⊤ :=
  span_singleton_eq_top_iff_of_linearEquiv (LinearEquiv.ofBijective _ (hKb y hy)) β

/-- A family of local classes is locally consistent if every point has a compact homology ball
`K` with the point in its interior and a class `β ∈ H_n(M, M ∖ K)` restricting to the family on
`K`. -/
def IsLocallyConsistent (s : ∀ x : M, localHomology M x n) : Prop :=
  ∀ x, ∃ K : Set M, IsCompact K ∧ IsHomologyBall M n K ∧ x ∈ interior K ∧
    ∃ β : RelativeHomology M Kᶜ n, ∀ y (hy : y ∈ K), s y = localRestriction hy n β

/-- For a locally consistent family, the set of points where it is a generator is clopen. -/
theorem isClopen_isGenerator_of_isLocallyConsistent {s : ∀ x : M, localHomology M x n}
    (hs : IsLocallyConsistent s) : IsClopen {x | IsGenerator (s x)} := by
  have key : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, (IsGenerator (s y) ↔ IsGenerator (s x)) := by
    intro x
    obtain ⟨K, _, hKb, hxK, β, hβ⟩ := hs x
    refine ⟨interior K, isOpen_interior.mem_nhds hxK, fun y hy => ?_⟩
    rw [hβ y (interior_subset hy), hβ x (interior_subset hxK),
      isGenerator_localRestriction_iff hKb, isGenerator_localRestriction_iff hKb]
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hUx⟩ := key x
    exact Filter.mem_of_superset hU fun y hy => fun hgen => hx ((hUx y hy).mp hgen)
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hUx⟩ := key x
    exact Filter.mem_of_superset hU fun y hy => (hUx y hy).mpr hx

/-- **An orientation** of `M` in degree `n`: a locally consistent family of generators of the local
homology groups (Hatcher, §3.3). -/
structure Orientation (M : Type) [TopologicalSpace M] (n : ℕ) where
  /-- The local orientation at each point. -/
  cls : ∀ x : M, localHomology M x n
  /-- Each local orientation generates the local homology. -/
  isGenerator : ∀ x, IsGenerator (cls x)
  /-- The local orientations are locally consistent. -/
  isLocallyConsistent : IsLocallyConsistent cls

/-- `M` is orientable in degree `n` if it has an orientation. -/
def IsOrientable (M : Type) [TopologicalSpace M] (n : ℕ) : Prop := Nonempty (Orientation M n)

/-! ### The orientation double covering -/

/-- The generators of the local homology groups, as a subspace of the local homology covering:
the orientation double covering. -/
abbrev GeneratorCover (M : Type) [TopologicalSpace M] (n : ℕ) : Type :=
  {p : LocalHomologyCover M n // IsGenerator p.2}

/-- The projection of the orientation double covering. -/
def generatorCoverProjection (M : Type) [TopologicalSpace M] (n : ℕ) :
    GeneratorCover M n → M :=
  fun p => p.val.1

/-- The negative of an orientation. -/
def Orientation.neg (μ : Orientation M n) : Orientation M n where
  cls x := -μ.cls x
  isGenerator x := by
    have h := μ.isGenerator x
    unfold IsGenerator at h ⊢
    rw [← Set.neg_singleton, Submodule.span_neg, h]
  isLocallyConsistent x := by
    obtain ⟨K, hK, hKb, hxK, β, hβ⟩ := μ.isLocallyConsistent x
    exact ⟨K, hK, hKb, hxK, -β, fun y hy => by
      show -μ.cls y = _
      rw [map_neg, hβ y hy]⟩

theorem Orientation.ext' {μ ν : Orientation M n} (h : ∀ x, μ.cls x = ν.cls x) : μ = ν := by
  cases μ
  cases ν
  congr
  funext x
  exact h x

/-! ### Sections of the local homology covering -/

/-- A point of the total space over `x` is `⟨x, μ⟩` for a unique `μ`. -/
theorem exists_eq_mk (p : Σ x : M, localHomology M x n) {x : M} (h : p.1 = x) :
    ∃ μ : localHomology M x n, p = ⟨x, μ⟩ := by
  subst h
  exact ⟨p.2, rfl⟩

/-- The family of local classes of a section `F` of the local homology covering. -/
def sectionClass (F : M → LocalHomologyCover M n) (hF : ∀ x, (F x).1 = x) (x : M) :
    localHomology M x n :=
  Classical.choose (exists_eq_mk (F x) (hF x))

theorem sectionClass_spec (F : M → LocalHomologyCover M n) (hF : ∀ x, (F x).1 = x) (x : M) :
    F x = LocalHomologyCover.mk x (sectionClass F hF x) :=
  Classical.choose_spec (exists_eq_mk (F x) (hF x))

section Manifold

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [T2Space M]

/-- The family of local classes of a continuous section is locally consistent. -/
theorem isLocallyConsistent_sectionClass (F : C(M, LocalHomologyCover M n)) (hF : ∀ x, (F x).1 = x) :
    IsLocallyConsistent (sectionClass F hF) := by
  intro x
  obtain ⟨K, hK, hKb, β, _, hFx⟩ :=
    exists_generating_sheet_mem (F x) (U := Set.univ) Filter.univ_mem
  have hW : IsOpen (F ⁻¹' sheet K β) := (isOpen_sheet hK hKb β).preimage F.continuous
  have hxK : x ∈ interior K := by
    have := hFx.1
    rwa [hF x] at this
  obtain ⟨K', hK', hK'sub, hxK', hK'b⟩ := exists_isHomologyBall (n := n) x
    (Filter.inter_mem (hW.mem_nhds hFx) (isOpen_interior.mem_nhds hxK)) n
  have hK'K : K' ⊆ K := hK'sub.trans (inter_subset_right.trans interior_subset)
  refine ⟨K', hK', hK'b, hxK', restriction (compl_subset_compl.mpr hK'K) n β, fun y hy => ?_⟩
  have hFy : F y ∈ sheet K β := (hK'sub hy).1
  rw [sectionClass_spec F hF y] at hFy
  obtain ⟨hyK, hβ⟩ := hFy
  change y ∈ interior K at hyK
  change sectionClass F hF y = localRestriction (interior_subset hyK) n β at hβ
  rw [hβ]
  exact (LinearMap.congr_fun (localRestriction_comp_restriction hK'K hy n) β).symm

/-- **A simply connected manifold is orientable** (Hatcher, §3.3, after Proposition 3.25): for
`n ≥ 2`, a simply connected `T₂` manifold modelled on `ℝⁿ` has an orientation in degree `n`. -/
theorem isOrientable_of_simplyConnectedSpace [SimplyConnectedSpace M] (hn : 2 ≤ n) :
    IsOrientable M n := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  -- a generator at a base point
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨e⟩ := localHomology_equiv_int hn x₀
  set μ₀ : localHomology M x₀ n := e.symm 1 with hμ₀
  have hgen₀ : IsGenerator μ₀ := span_singleton_symm_one_eq_top e
  -- lift the identity through the covering
  obtain ⟨F, ⟨hF₀, hFproj⟩, -⟩ := isCoveringMap_proj.existsUnique_continuousMap_lifts
    (ContinuousMap.id M) x₀ (LocalHomologyCover.mk x₀ μ₀) rfl
  have hF : ∀ x, (F x).1 = x := fun x => congrFun hFproj x
  -- the section is locally consistent, and generates at `x₀`
  have hcons := isLocallyConsistent_sectionClass F hF
  have hgen : ∀ x, IsGenerator (sectionClass F hF x) := by
    have hclopen := isClopen_isGenerator_of_isLocallyConsistent hcons
    have hx₀ : x₀ ∈ {x | IsGenerator (sectionClass F hF x)} := by
      change IsGenerator (sectionClass F hF x₀)
      have h := sectionClass_spec F hF x₀
      rw [hF₀] at h
      have : μ₀ = sectionClass F hF x₀ := by
        have h' : (⟨x₀, μ₀⟩ : Σ x : M, localHomology M x n) = ⟨x₀, sectionClass F hF x₀⟩ := h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      rw [← this]
      exact hgen₀
    have huniv := hclopen.eq_univ ⟨x₀, hx₀⟩
    intro x
    have : x ∈ {x | IsGenerator (sectionClass F hF x)} := by rw [huniv]; trivial
    exact this
  exact ⟨⟨sectionClass F hF, hgen, hcons⟩⟩

/-! ### Uniqueness of orientations and the orientation double covering -/

/-- The section `x ↦ (x, μ_x)` of the local homology covering defined by an orientation. -/
def Orientation.toSection (μ : Orientation M n) : C(M, LocalHomologyCover M n) where
  toFun x := LocalHomologyCover.mk x (μ.cls x)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨K, _, _, hxK, β, hβ⟩ := μ.isLocallyConsistent x
    refine ((continuousOn_sectionMap K β).continuousAt (isOpen_interior.mem_nhds hxK)).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hxK] with y hy
    rw [sectionMap_of_mem β (interior_subset hy), ← hβ y (interior_subset hy)]

/-- **Uniqueness of orientations**: on a connected manifold two orientations agreeing at one
point agree (unique lifting through the local homology covering). -/
theorem orientation_eq_of_cls_eq [ConnectedSpace M] (_hn : 2 ≤ n) (μ ν : Orientation M n) (x : M)
    (h : μ.cls x = ν.cls x) : μ = ν := by
  have hs := (isCoveringMap_proj (M := M) (n := n)).eq_of_comp_eq μ.toSection.continuous
    ν.toSection.continuous rfl x (by
      change LocalHomologyCover.mk x (μ.cls x) = LocalHomologyCover.mk x (ν.cls x)
      rw [h])
  refine Orientation.ext' fun y => ?_
  have hy := congrFun hs y
  change (⟨y, μ.cls y⟩ : LocalHomologyCover M n) = ⟨y, ν.cls y⟩ at hy
  exact eq_of_heq (Sigma.mk.inj_iff.mp hy).2

/-- **Orientations of a simply connected manifold** are determined by, and exist for, every
generator at a point. -/
theorem orientation_extending_localGenerator [SimplyConnectedSpace M] (hn : 2 ≤ n) (x : M)
    (g : localHomology M x n) (hg : IsGenerator g) : ∃! μ : Orientation M n, μ.cls x = g := by
  obtain ⟨μ⟩ := isOrientable_of_simplyConnectedSpace (M := M) hn
  obtain ⟨e⟩ := localHomology_equiv_int hn x
  -- `g = ± μ_x`
  have hgen : ∀ a : localHomology M x n, IsGenerator a → IsUnit (e a) := by
    intro a ha
    have h := (span_singleton_eq_top_iff_of_linearEquiv e a).mpr ha
    rw [← Ideal.span, Ideal.span_singleton_eq_top] at h
    exact h
  have hpm : g = μ.cls x ∨ g = -μ.cls x := by
    rcases Int.isUnit_iff.mp (hgen g hg) with h1 | h1 <;>
    rcases Int.isUnit_iff.mp (hgen _ (μ.isGenerator x)) with h2 | h2
    · left; exact e.injective (h1.trans h2.symm)
    · right; apply e.injective; rw [map_neg, h1, h2]; norm_num
    · right; apply e.injective; rw [map_neg, h1, h2]
    · left; exact e.injective (h1.trans h2.symm)
  have huniq : ∀ ν : Orientation M n, ν.cls x = g → ∀ ν' : Orientation M n, ν'.cls x = g →
      ν = ν' := fun ν hν ν' hν' => orientation_eq_of_cls_eq hn ν ν' x (hν.trans hν'.symm)
  rcases hpm with h | h
  · exact ⟨μ, h.symm, fun ν hν => huniq ν hν μ h.symm⟩
  · exact ⟨μ.neg, h.symm, fun ν hν => huniq ν hν μ.neg h.symm⟩

/-- **The orientation double covering is a covering space**: over the interior of a compact
homology ball `K` it is the product with the generators of `H_n(M, M ∖ K)`. -/
theorem generatorCover_isCoveringMap (_hn : 2 ≤ n) :
    IsCoveringMap (generatorCoverProjection M n) := by
  intro x
  obtain ⟨K, hK, -, hxK, hKb⟩ := exists_isHomologyBall (n := n) x Filter.univ_mem n
  set t := trivialization hK hKb with ht
  let G := {β : Fibre M n K // Submodule.span ℤ {(@id (RelativeHomology M Kᶜ n) β)} = ⊤}
  have hcont : Continuous (generatorCoverProjection M n) :=
    continuous_proj.comp continuous_subtype_val
  let A : generatorCoverProjection M n ⁻¹' interior K ≃ₜ
      {p : proj M n ⁻¹' interior K // IsGenerator p.1.2} :=
    { toFun := fun e => ⟨⟨e.1.1, e.2⟩, e.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        _).subtype_mk _ }
  have hb : interior K ⊆ t.baseSet := fun _ h => h
  have hiff : ∀ p : proj M n ⁻¹' interior K, IsGenerator p.1.2 ↔
      Submodule.span ℤ {@id (RelativeHomology M Kᶜ n) (t.preimageHomeomorph hb p).2} = ⊤ := by
    intro p
    have hpK : p.1.1 ∈ K := interior_subset p.2
    have h2 : (t.preimageHomeomorph hb p).2 = (t p.1).2 :=
      congrArg Prod.snd (Bundle.Trivialization.preimageHomeomorph_apply t hb p)
    have h3 : (t p.1).2 = classOf hKb p.1 hpK := by
      change (trivToFun hKb p.1).2 = _
      rw [trivToFun_of_mem hKb p.1 hpK]
    refine (congrArg (IsGenerator (M := M) (n := n) (x := p.1.1))
      (localRestriction_classOf hKb p.1 hpK).symm).to_iff.trans
      ((isGenerator_localRestriction_iff hKb hpK _).trans ?_)
    rw [h2, h3]
    rfl
  let B := (t.preimageHomeomorph hb).subtype
    (p := fun p => IsGenerator p.1.2)
    (q := fun z => Submodule.span ℤ {@id (RelativeHomology M Kᶜ n) z.2} = ⊤) hiff
  let C : {z : interior K × Fibre M n K //
      Submodule.span ℤ {(@id (RelativeHomology M Kᶜ n) z.2)} = ⊤} ≃ₜ interior K × G :=
    { toFun := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
      invFun := fun w => ⟨(w.1, w.2.1), w.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := G)
    ⟨inferInstance, interior K, hxK, isOpen_interior, isOpen_interior.preimage hcont,
      A.trans (B.trans C), fun e => ?_⟩
  exact congrArg (fun z => (z.1 : M))
    (Bundle.Trivialization.preimageHomeomorph_apply t hb ⟨e.1.1, e.2⟩)

/-- **The orientation double covering has two sheets.** -/
theorem generatorCover_fiber_card (hn : 2 ≤ n) (x : M) :
    Nat.card {p : GeneratorCover M n // generatorCoverProjection M n p = x} = 2 := by
  obtain ⟨e⟩ := localHomology_equiv_int hn x
  let f : {g : localHomology M x n // IsGenerator g} →
      {p : GeneratorCover M n // generatorCoverProjection M n p = x} :=
    fun g => ⟨⟨⟨x, g.1⟩, g.2⟩, rfl⟩
  have hf : Bijective f := by
    constructor
    · intro g g' h
      have h' := congrArg (fun p => p.1.1) h
      change (⟨x, g.1⟩ : LocalHomologyCover M n) = ⟨x, g'.1⟩ at h'
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
    · rintro ⟨⟨⟨y, g⟩, hg⟩, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  have e2 : {g : localHomology M x n // IsGenerator g} ≃ {a : ℤ // IsUnit a} :=
    e.toEquiv.subtypeEquiv fun g => by
      change IsGenerator g ↔ IsUnit (e g)
      rw [IsGenerator, ← span_singleton_eq_top_iff_of_linearEquiv e, ← Ideal.span,
        Ideal.span_singleton_eq_top]
  rw [Nat.card_congr e2, Nat.card_eq_two_iff]
  refine ⟨⟨1, isUnit_one⟩, ⟨-1, isUnit_one.neg⟩, by simp, ?_⟩
  ext ⟨a, ha⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, Subtype.mk.injEq]
  exact Int.isUnit_iff.mp ha

end Manifold

end ManifoldOrientation
