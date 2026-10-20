/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.Quotient
import Lib.AlgebraicTopology.SingularCochains

/-!
# Free actions of finite groups: covering, charts, the unit torus

A free action of a finite group `G` on a Hausdorff space `M` makes the orbit map `M → M/G` a
quotient covering map with `|G|` points in each fibre: around every point, finitely many separating
neighbourhoods of the point and its translates intersect to a neighbourhood whose translates are
pairwise disjoint (`finiteFreeCover`).  When `M` is a manifold, the quotient inherits the smooth
atlas of charts `a ∘ (q|U)⁻¹` (`quotientAtlas`, `quotientAtlas_smooth`).  The unit torus
`(ℝ/ℤ)ⁿ` is the quotient of `ℝⁿ` by the translation action of `ℤⁿ`, which gives it its atlas and
its (analytic) manifold structure (`unitTorusAtlas`, `unitTorusSmooth`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Topology TopologicalSpace
open scoped ContinuousMap ContDiff
open AlgebraicTopology

namespace EquivariantQuotientGeometry

/-! ## Finite free actions -/

/-- A free action of a finite group on a Hausdorff space is a quotient covering map. -/
theorem finiteFreeCover (G : Type u) [Group G] [Finite G] {M : Type v} [TopologicalSpace M]
    [T2Space M] [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G M)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul g := continuous_const_smul g
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint e := by
    have hsep : ∀ g : G, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ e ∈ U ∧ g • e ∈ V ∧
        (g ≠ 1 → Disjoint U V) := by
      intro g
      by_cases hg : g = 1
      · exact ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, trivial, trivial,
          fun h => absurd hg h⟩
      · have hne : e ≠ g • e := fun h => hg (hfree g e h.symm)
        obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation hne
        exact ⟨U, V, hU, hV, heU, heV, fun _ => hUV⟩
    choose U V hU hV heU heV hUV using hsep
    refine ⟨⋂ g, U g ∩ (fun x => g • x) ⁻¹' V g, ?_, ?_⟩
    · exact Filter.iInter_mem.mpr fun g => Filter.inter_mem ((hU g).mem_nhds (heU g))
        ((continuous_const_smul g).continuousAt.preimage_mem_nhds ((hV g).mem_nhds (heV g)))
    · rintro g ⟨y, ⟨w, hw, rfl⟩, hy⟩
      by_contra hg
      have h1 : g • w ∈ V g := (Set.mem_iInter.mp hw g).2
      have h2 : g • w ∈ U g := (Set.mem_iInter.mp hy g).1
      exact Set.disjoint_left.mp (hUV g hg) h2 h1

/-- Each fibre of the orbit map of a free action of a finite group has `|G|` points. -/
theorem finiteFreeCover_degree (G : Type u) [Group G] [Finite G] {M : Type v}
    [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) (y : MulAction.orbitRel.Quotient G M) :
    Nat.card {x : M // Quotient.mk (MulAction.orbitRel G M) x = y} = Nat.card G := by
  obtain ⟨e, rfl⟩ := Quotient.exists_rep y
  exact Nat.card_congr
    ((finiteFreeCover G hfree).fiberEquivGroup (x := Quotient.mk (MulAction.orbitRel G M) e)
      ⟨e, rfl⟩)

/-! ## The transported atlas -/

/-- The smooth atlas of the quotient of a manifold by a free action of a finite group: the
chart at `q x` is `a ∘ (q|U)⁻¹` for a chart `a` at `x` and `U` a neighbourhood with pairwise
disjoint translates. -/
@[instance_reducible]
def quotientAtlas (G : Type u) [Group G] [Finite G] {E M : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    ChartedSpace E (MulAction.orbitRel.Quotient G M) :=
  CoveringQuotient.chartedSpace (finiteFreeCover G hfree)

/-- The transported atlas is smooth when the action is by smooth maps. -/
theorem quotientAtlas_smooth (G : Type u) [Group G] [Finite G] {E M : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
    [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1)
    (hsmooth : ∀ g : G, ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
      (fun x : M => g • x)) :
    letI := quotientAtlas G (E := E) hfree
    IsManifold (modelWithCornersSelf ℝ E) ∞ (MulAction.orbitRel.Quotient G M) :=
  CoveringQuotient.isManifold (finiteFreeCover G hfree) ∞ hsmooth

/-! ## The unit torus -/

/-- The translation action of `ℤⁿ` (written multiplicatively) on `ℝⁿ`. -/
@[instance_reducible]
def latticeTranslation (n : ℕ) : MulAction (Multiplicative (Fin n → ℤ)) (Fin n → ℝ) where
  smul g x := fun i => ((Multiplicative.toAdd g) i : ℝ) + x i
  one_smul x := by
    funext i
    show (((Multiplicative.toAdd (1 : Multiplicative (Fin n → ℤ))) i : ℤ) : ℝ) + x i = x i
    rw [toAdd_one, Pi.zero_apply, Int.cast_zero, zero_add]
  mul_smul g h x := by
    funext i
    show (((Multiplicative.toAdd (g * h)) i : ℤ) : ℝ) + x i =
      ((Multiplicative.toAdd g) i : ℝ) + (((Multiplicative.toAdd h) i : ℝ) + x i)
    rw [toAdd_mul, Pi.add_apply, Int.cast_add, add_assoc]

attribute [local instance] latticeTranslation

theorem latticeTranslation_smul (n : ℕ) (g : Multiplicative (Fin n → ℤ)) (x : Fin n → ℝ) :
    g • x = (fun i => ((Multiplicative.toAdd g) i : ℝ)) + x := rfl

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ`. -/
def unitTorusMk (n : ℕ) (x : Fin n → ℝ) : Fin n → AddCircle (1 : ℝ) :=
  fun i => (x i : AddCircle (1 : ℝ))

theorem continuous_unitTorusMk (n : ℕ) : Continuous (unitTorusMk n) :=
  continuous_pi fun i => continuous_quotient_mk'.comp (continuous_apply i)

theorem isOpenMap_unitTorusMk (n : ℕ) : IsOpenMap (unitTorusMk n) :=
  IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

theorem unitTorusMk_surjective (n : ℕ) : Function.Surjective (unitTorusMk n) := by
  intro x
  have : ∀ i, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = x i := fun i =>
    QuotientAddGroup.mk_surjective (x i)
  choose r hr using this
  exact ⟨r, funext hr⟩

/-- Two reals have the same image in `ℝ/ℤ` exactly when they differ by an integer. -/
theorem unitCircle_coe_eq_iff (a b : ℝ) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ m : ℤ, a = (m : ℝ) + b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [zsmul_eq_mul, mul_one, hm]; ring⟩

/-- Two real vectors have the same image in the torus exactly when they differ by an integer
vector. -/
theorem unitTorusMk_eq_iff (n : ℕ) (x y : Fin n → ℝ) :
    unitTorusMk n x = unitTorusMk n y ↔ ∃ m : Fin n → ℤ, x = (fun i => (m i : ℝ)) + y := by
  constructor
  · intro h
    have : ∀ i, ∃ m : ℤ, x i = (m : ℝ) + y i := fun i =>
      (unitCircle_coe_eq_iff _ _).mp (congrFun h i)
    choose m hm using this
    exact ⟨m, funext fun i => hm i⟩
  · rintro ⟨m, rfl⟩
    funext i
    exact (unitCircle_coe_eq_iff _ _).mpr ⟨m i, rfl⟩

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ` is a quotient covering map for the translation action of
`ℤⁿ`: the open cube of side one around a point meets none of its nonzero translates. -/
theorem unitTorusCover (n : ℕ) :
    IsQuotientCoveringMap (unitTorusMk n) (Multiplicative (Fin n → ℤ)) where
  toIsQuotientMap := (isOpenMap_unitTorusMk n).isQuotientMap (continuous_unitTorusMk n)
    (unitTorusMk_surjective n)
  continuous_const_smul g := by
    rw [show (fun x : Fin n → ℝ => g • x) =
      fun x => (fun i => ((Multiplicative.toAdd g) i : ℝ)) + x from rfl]
    exact continuous_const.add continuous_id
  apply_eq_iff_mem_orbit {e₁ e₂} := by
    rw [unitTorusMk_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨Multiplicative.ofAdd m, by rw [latticeTranslation_smul, hm]; rfl⟩
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, by rw [← hg]; rfl⟩
  disjoint e := by
    refine ⟨{x | ∀ i, |x i - e i| < 1 / 2}, ?_, ?_⟩
    · have hopen : IsOpen {x : Fin n → ℝ | ∀ i, |x i - e i| < 1 / 2} := by
        have : {x : Fin n → ℝ | ∀ i, |x i - e i| < 1 / 2} =
            ⋂ i, {x : Fin n → ℝ | |x i - e i| < 1 / 2} := by
          ext x; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const))
            continuous_const
      exact hopen.mem_nhds fun i => by simp
    · rintro g ⟨y, ⟨w, hw, rfl⟩, hy⟩
      have hm : ∀ i, Multiplicative.toAdd g i = 0 := by
        intro i
        have h1 := hw i
        have h2 : |((Multiplicative.toAdd g) i : ℝ) + w i - e i| < 1 / 2 := hy i
        have h3 : |((Multiplicative.toAdd g) i : ℝ)| < 1 := by
          calc |((Multiplicative.toAdd g) i : ℝ)|
              = |(((Multiplicative.toAdd g) i : ℝ) + w i - e i) - (w i - e i)| := by
                congr 1; ring
            _ ≤ |((Multiplicative.toAdd g) i : ℝ) + w i - e i| + |w i - e i| := abs_sub _ _
            _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
            _ = 1 := by norm_num
        exact Int.abs_lt_one_iff.mp (by exact_mod_cast h3)
      exact Multiplicative.toAdd.injective (funext fun i => by rw [hm i]; rfl)

/-- The atlas of the unit torus `(ℝ/ℤ)ⁿ` transported from `ℝⁿ` along the covering. -/
instance unitTorusAtlas (n : ℕ) : ChartedSpace (Fin n → ℝ) (Fin n → AddCircle (1 : ℝ)) :=
  CoveringQuotient.chartedSpace (unitTorusCover n)

/-- The translations of `ℝⁿ` are analytic. -/
theorem latticeTranslation_contMDiff (n : ℕ) (g : Multiplicative (Fin n → ℤ)) :
    ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) (modelWithCornersSelf ℝ (Fin n → ℝ)) ⊤
      (fun x : Fin n → ℝ => g • x) := by
  rw [show (fun x : Fin n → ℝ => g • x) =
    fun x => (fun i => ((Multiplicative.toAdd g) i : ℝ)) + x from rfl]
  exact contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)

/-- The transition maps of the unit torus are translations, so it is an analytic manifold. -/
instance unitTorusSmooth (n : ℕ) :
    IsManifold (modelWithCornersSelf ℝ (Fin n → ℝ)) ⊤ (Fin n → AddCircle (1 : ℝ)) :=
  CoveringQuotient.isManifold (unitTorusCover n) ⊤ (latticeTranslation_contMDiff n)

/-- The quotient map `ℝⁿ → (ℝ/ℤ)ⁿ` is analytic. -/
theorem contMDiff_unitTorusMk (n : ℕ) :
    ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) (modelWithCornersSelf ℝ (Fin n → ℝ)) ⊤
      (unitTorusMk n) :=
  CoveringQuotient.contMDiff_project (unitTorusCover n) ⊤ (latticeTranslation_contMDiff n)

/-- A map out of the unit torus is `C^k` when its lift to `ℝⁿ` is. -/
theorem unitTorus_contMDiff_of_comp (n : ℕ) {F H N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    (I : ModelWithCorners ℝ F H) (k : ℕ∞ω) {f : (Fin n → AddCircle (1 : ℝ)) → N}
    (hf : ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) I k (f ∘ unitTorusMk n)) :
    ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) I k f :=
  CoveringQuotient.contMDiff_of_comp (unitTorusCover n) I k hf

/-- A self-map of the unit torus covered by a `C^k` map of `ℝⁿ` is `C^k`. -/
theorem unitTorus_contMDiff_of_lift (n : ℕ) (k : ℕ∞ω)
    {f : (Fin n → AddCircle (1 : ℝ)) → (Fin n → AddCircle (1 : ℝ))} {L : (Fin n → ℝ) → (Fin n → ℝ)}
    (hL : ContDiff ℝ k L) (h : ∀ x, f (unitTorusMk n x) = unitTorusMk n (L x)) :
    ContMDiff (modelWithCornersSelf ℝ (Fin n → ℝ)) (modelWithCornersSelf ℝ (Fin n → ℝ)) k f := by
  refine unitTorus_contMDiff_of_comp n _ k ?_
  rw [show f ∘ unitTorusMk n = unitTorusMk n ∘ L from funext h]
  exact ((contMDiff_unitTorusMk n).of_le le_top).comp (contMDiff_iff_contDiff.mpr hL)

end EquivariantQuotientGeometry

end
