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

/-! ## Equivariant contractions of the base descend to the diagonal quotient -/

section QuotientRetraction

variable (G : Type u) [Group G] {U : Type v} [TopologicalSpace U] [MulAction G U]
  [ContinuousConstSMul G U] {F : Type w} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]

/-- The retraction `(U × F)/G → F/G`, `[(u, x)] ↦ [x]`. -/
def retraction : C((MulAction.orbitRel.Quotient G (U × F)), (MulAction.orbitRel.Quotient G F)) :=
  ⟨Quotient.lift (fun ux : U × F => Quotient.mk (MulAction.orbitRel G F) ux.2) (by
      rintro ⟨u, x⟩ ⟨u', x'⟩ ⟨g, hg⟩
      exact Quotient.sound ⟨g, congrArg Prod.snd hg⟩),
    continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_snd)⟩

theorem retraction_mk (u : U) (x : F) : retraction G (F := F) (Quotient.mk (MulAction.orbitRel G (U × F)) (u,x)) = Quotient.mk (MulAction.orbitRel G F) x :=
  rfl

/-- The inclusion `F/G → (U × F)/G`, `[x] ↦ [(p, x)]`, of the fibre over a fixed point `p`. -/
def inclusion (p : U) (hp : ∀ g : G, g • p = p) : C((MulAction.orbitRel.Quotient G F), (MulAction.orbitRel.Quotient G (U × F))) :=
  ⟨Quotient.lift (fun x : F => Quotient.mk (MulAction.orbitRel G (U × F)) (p, x)) (by
      rintro x x' ⟨g, rfl⟩
      exact Quotient.sound ⟨g, Prod.ext (hp g) rfl⟩),
    continuous_quot_lift _ (continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id))⟩

theorem inclusion_mk (p : U) (hp : ∀ g : G, g • p = p) (x : F) : inclusion G (F := F) p hp (Quotient.mk (MulAction.orbitRel G F) x) = Quotient.mk (MulAction.orbitRel G (U × F)) (p,x) :=
  rfl

/-- The product of the interval with the orbit map is an open quotient map. -/
theorem interval_quotient_open : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval)
    (Quotient.mk (MulAction.orbitRel G (U × F)))) :=
  IsOpenQuotientMap.id.prodMap (MulAction.isOpenQuotientMap_quotientMk)

/-- An equivariant homotopy of `U` descends to `(U × F)/G`. -/
def quotientHomotopy (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u)) : C(unitInterval × (MulAction.orbitRel.Quotient G (U × F)), (MulAction.orbitRel.Quotient G (U × F))) :=
  ⟨(fun tq => Quotient.lift (fun ux : U × F => Quotient.mk (MulAction.orbitRel G (U × F)) (r (tq.1,ux.1),ux.2)) (by
      intro ux ux' h
      obtain ⟨g, hg⟩ := h
      have h1 : g • ux'.1 = ux.1 := congrArg Prod.fst hg
      have h2 : g • ux'.2 = ux.2 := congrArg Prod.snd hg
      apply Quotient.sound
      refine ⟨g, Prod.ext ?_ h2⟩
      show g • r (tq.1, ux'.1) = r (tq.1, ux.1)
      rw [← heq, h1]) tq.2), by
    refine (interval_quotient_open G (F := F)).continuous_comp_iff.mp ?_
    show Continuous (fun p : unitInterval × (U × F) =>
      Quotient.mk (MulAction.orbitRel G (U × F)) (r (p.1, p.2.1), p.2.2))
    exact continuous_quotient_mk'.comp
      ((r.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))⟩

theorem quotientHomotopy_mk (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u)) (t : unitInterval) (u : U) (x : F) :
    quotientHomotopy G (F := F) r heq (t,Quotient.mk (MulAction.orbitRel G (U × F)) (u,x)) = Quotient.mk (MulAction.orbitRel G (U × F)) (r (t,u),x) :=
  rfl

/-- The descended homotopy starts at the identity. -/
theorem quotientHomotopy_zero (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u)) (hzero : ∀ u : U, r (0,u) = u)
    (q : (MulAction.orbitRel.Quotient G (U × F))) : quotientHomotopy G (F := F) r heq (0,q) = q := by
  induction q using Quotient.inductionOn with
  | h ux =>
    obtain ⟨u, x⟩ := ux
    rw [quotientHomotopy_mk, hzero]

/-- The descended homotopy ends at the retraction onto the central fibre. -/
theorem quotientHomotopy_one (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u)) (hone : ∀ u : U, r (1,u) = p)
    (q : (MulAction.orbitRel.Quotient G (U × F))) : quotientHomotopy G (F := F) r heq (1,q) = inclusion G (F := F) p hp (retraction G (F := F) q) := by
  induction q using Quotient.inductionOn with
  | h ux =>
    obtain ⟨u, x⟩ := ux
    rw [quotientHomotopy_mk, hone, retraction_mk, inclusion_mk]

/-- The retraction is a left inverse of the inclusion. -/
theorem retraction_inclusion (p : U) (hp : ∀ g : G, g • p = p) : (retraction G (F := F)).comp (inclusion G (F := F) p hp) = ContinuousMap.id (MulAction.orbitRel.Quotient G F) := by
  ext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- The descended homotopy fixes the central fibre. -/
theorem quotientHomotopy_fixed (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u)) (hfix : ∀ t : unitInterval, r (t,p) = p)
    (t : unitInterval) (x : (MulAction.orbitRel.Quotient G F)) :
    quotientHomotopy G (F := F) r heq (t,inclusion G (F := F) p hp x) = inclusion G (F := F) p hp x := by
  induction x using Quotient.inductionOn with
  | h x => rw [inclusion_mk, quotientHomotopy_mk, hfix]

variable {W : Type v} [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W]

/-- An equivariant map `W → U` descends to `(W × F)/G → (U × F)/G`. -/
def quotientInclusion (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) : C((MulAction.orbitRel.Quotient G (W × F)), (MulAction.orbitRel.Quotient G (U × F))) :=
  ⟨Quotient.lift (fun wx : W × F => Quotient.mk (MulAction.orbitRel G (U × F)) (e wx.1, wx.2)) (by
      rintro ⟨w, x⟩ ⟨w', x'⟩ ⟨g, hg⟩
      have h1 : g • w' = w := congrArg Prod.fst hg
      have h2 : g • x' = x := congrArg Prod.snd hg
      apply Quotient.sound
      exact ⟨g, Prod.ext (by show g • e w' = e w; rw [← he, h1]) h2⟩),
    continuous_quot_lift _ (continuous_quotient_mk'.comp
      ((e.continuous.comp continuous_fst).prodMk continuous_snd))⟩

theorem quotientInclusion_mk (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (w : W) (x : F) :
    quotientInclusion G (F := F) e he (Quotient.mk (MulAction.orbitRel G (W × F)) (w,x)) = Quotient.mk (MulAction.orbitRel G (U × F)) (e w,x) :=
  rfl

/-- The retraction is compatible with the shrinking. -/
theorem retraction_shrink (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) : (retraction G (F := F)).comp (quotientInclusion G (F := F) e he) = retraction G := by
  ext q
  induction q using Quotient.inductionOn with
  | h wx => rfl

/-- The inclusion of the central fibre is compatible with the shrinking. -/
theorem inclusion_shrink (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (pW : W) (hpW : ∀ g : G, g • pW = pW)
    (p : U) (hp : ∀ g : G, g • p = p) (hep : e pW = p) :
    (quotientInclusion G (F := F) e he).comp (inclusion G (F := F) pW hpW) = inclusion G (F := F) p hp := by
  ext x
  induction x using Quotient.inductionOn with
  | h x =>
    show Quotient.mk (MulAction.orbitRel G (U × F)) (e pW, x) = Quotient.mk (MulAction.orbitRel G (U × F)) (p, x)
    rw [hep]

/-- The descended homotopies are natural for the shrinking. -/
theorem homotopy_shrink (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (rW : C(unitInterval × W, W))
    (heqW : ∀ (g : G) (t : unitInterval) (w : W), rW (t,g • w) = g • rW (t,w))
    (hr : ∀ (t : unitInterval) (w : W), r (t,e w) = e (rW (t,w)))
    (t : unitInterval) (q : (MulAction.orbitRel.Quotient G (W × F))) :
    quotientHomotopy G (F := F) r heq (t,quotientInclusion G (F := F) e he q) =
      quotientInclusion G (F := F) e he (quotientHomotopy G (F := F) rW heqW (t,q)) := by
  induction q using Quotient.inductionOn with
  | h wx =>
    obtain ⟨w, x⟩ := wx
    rw [quotientInclusion_mk, quotientHomotopy_mk, quotientHomotopy_mk, quotientInclusion_mk, hr]

/-! ## Slices of the diagonal quotient -/

/-- The central slice `F/G → (U × F)/G`, `[x] ↦ [(p, x)]`. -/
abbrev centralSlice (p : U) (hp : ∀ g : G, g • p = p) : C((MulAction.orbitRel.Quotient G F), (MulAction.orbitRel.Quotient G (U × F))) :=
  inclusion G (F := F) p hp

/-- The slice `F → (U × F)/G`, `x ↦ [(z, x)]`, at a point `z` of the base. -/
def slice (z : U) : C(F, (MulAction.orbitRel.Quotient G (U × F))) :=
  ⟨fun x => Quotient.mk (MulAction.orbitRel G (U × F)) (z,x),
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩

theorem slice_apply (z : U) (x : F) : slice G (F := F) z x = Quotient.mk (MulAction.orbitRel G (U × F)) (z,x) :=
  rfl

theorem retraction_slice (z : U) (x : F) : retraction G (F := F) (slice G (F := F) z x) = Quotient.mk (MulAction.orbitRel G F) x :=
  rfl

theorem retraction_centralSlice (p : U) (hp : ∀ g : G, g • p = p) : (retraction G (F := F)).comp (centralSlice G (F := F) p hp) = ContinuousMap.id (MulAction.orbitRel.Quotient G F) :=
  retraction_inclusion G p hp

/-- The descended contraction as a homotopy from the identity to `j ∘ R`. -/
def contractionHomotopy (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p) :
    ContinuousMap.Homotopy (ContinuousMap.id (MulAction.orbitRel.Quotient G (U × F)))
      ((centralSlice G (F := F) p hp).comp (retraction G (F := F))) where
  toContinuousMap := quotientHomotopy G (F := F) r heq
  map_zero_left q := quotientHomotopy_zero G r heq hzero q
  map_one_left q := quotientHomotopy_one G p hp r heq hone q

/-- `j ∘ R` is homotopic to the identity, by the reversed descended contraction. -/
def centralSlice_homotopy (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p) :
    ContinuousMap.Homotopy ((centralSlice G (F := F) p hp).comp (retraction G (F := F))) (ContinuousMap.id (MulAction.orbitRel.Quotient G (U × F))) :=
  (contractionHomotopy G p hp r heq hzero hone).symm

theorem slice_shrink {W : Type v} [TopologicalSpace W] [MulAction G W] [ContinuousConstSMul G W] (e : C(W,U)) (he : ∀ (g : G) (w : W), e (g • w) = g • e w) (z : W) : (quotientInclusion G (F := F) e he).comp (slice G (F := F) z) = slice G (F := F) (e z) :=
  rfl

end QuotientRetraction

section SliceCohomology

variable (G : Type) [Group G] {U : Type} [TopologicalSpace U] [MulAction G U] [ContinuousConstSMul G U]
  {F : Type} [TopologicalSpace F] [MulAction G F] [ContinuousConstSMul G F]

/-- The homotopy equivalence `F/G ≃ (U × F)/G` through the central slice. -/
def centralSliceHomotopyEquiv (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p) :
    (MulAction.orbitRel.Quotient G F) ≃ₕ (MulAction.orbitRel.Quotient G (U × F)) where
  toFun := centralSlice G (F := F) p hp
  invFun := retraction G (F := F)
  left_inv := by
    rw [retraction_centralSlice]
  right_inv := ⟨centralSlice_homotopy G p hp r heq hzero hone⟩

/-- The cohomology isomorphism of the central slice. -/
def centralSliceCohomologyIso (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p)
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    (SingularCochains.complex (MulAction.orbitRel.Quotient G (U × F)) A).homology n ≅
      (SingularCochains.complex (MulAction.orbitRel.Quotient G F) A).homology n :=
  SingularCochains.homotopyEquivCohomologyIso A (centralSliceHomotopyEquiv G p hp r heq hzero hone) n

theorem centralSliceCohomologyIso_hom (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p)
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    (centralSliceCohomologyIso G (F := F) p hp r heq hzero hone A n).hom =
      HomologicalComplex.homologyMap (SingularCochains.pullback A (centralSlice G (F := F) p hp)) n :=
  rfl

theorem centralSliceCohomologyIso_inv (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p)
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    (centralSliceCohomologyIso G (F := F) p hp r heq hzero hone A n).inv =
      HomologicalComplex.homologyMap (SingularCochains.pullback A (retraction G (F := F))) n :=
  rfl

theorem slice_cohomology (p : U) (hp : ∀ g : G, g • p = p) (r : C(unitInterval × U, U)) (heq : ∀ (g : G) (t : unitInterval) (u : U), r (t,g • u) = g • r (t,u))
    (hzero : ∀ u : U, r (0,u) = u) (hone : ∀ u : U, r (1,u) = p)
    (z : U) (A : AddCommGrpCat.{0}) (n : ℕ) :
    (centralSliceCohomologyIso G (F := F) p hp r heq hzero hone A n).inv ≫
      HomologicalComplex.homologyMap (SingularCochains.pullback A (slice G (F := F) z)) n =
      HomologicalComplex.homologyMap (SingularCochains.pullback A
        ⟨Quotient.mk (MulAction.orbitRel G F), continuous_quotient_mk'⟩) n := by
  rw [centralSliceCohomologyIso_inv, ← HomologicalComplex.homologyMap_comp,
    ← SingularCochains.pullback_comp]
  rfl

end SliceCohomology

/-! ## Separation and countability of finite orbit quotients -/

/-- Two points of a Hausdorff space with disjoint `G`-orbits have `G`-stable disjoint open
neighbourhoods: separate the finitely many pairs of translates and intersect. -/
theorem exists_disjoint_invariant_nhds (G : Type u) [Group G] [Finite G] {M : Type v}
    [TopologicalSpace M] [T2Space M] [MulAction G M] [ContinuousConstSMul G M] (x y : M)
    (hxy : ∀ g : G, g • y ≠ x) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      Disjoint (⋃ g : G, (fun z => g • z) '' U) (⋃ g : G, (fun z => g • z) '' V) := by
  have hsep : ∀ p : G × G, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ p.1 • x ∈ A ∧ p.2 • y ∈ B ∧
      Disjoint A B := by
    intro p
    have hne : p.1 • x ≠ p.2 • y := by
      intro h
      apply hxy (p.1⁻¹ * p.2)
      rw [mul_smul, ← h, inv_smul_smul]
    obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
    exact ⟨A, B, hA, hB, hxA, hyB, hAB⟩
  choose A B hA hB hxA hyB hAB using hsep
  refine ⟨⋂ p : G × G, (fun z => p.1 • z) ⁻¹' A p, ⋂ p : G × G, (fun z => p.2 • z) ⁻¹' B p,
    isOpen_iInter_of_finite fun p => (hA p).preimage (continuous_const_smul _),
    isOpen_iInter_of_finite fun p => (hB p).preimage (continuous_const_smul _),
    Set.mem_iInter.mpr fun p => hxA p, Set.mem_iInter.mpr fun p => hyB p, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨_, ⟨g, rfl⟩, ⟨u, hu, rfl⟩⟩ ⟨_, ⟨h, rfl⟩, ⟨v, hv, hvz⟩⟩
  have hu' : g • u ∈ A (g, h) := Set.mem_iInter.mp hu (g, h)
  have hv' : h • v ∈ B (g, h) := Set.mem_iInter.mp hv (g, h)
  have hvz' : h • v = g • u := hvz
  rw [hvz'] at hv'
  exact Set.disjoint_left.mp (hAB (g, h)) hu' hv'

/-- The orbit space of a finite group acting on a Hausdorff space is Hausdorff. -/
theorem finiteQuotient_t2 (G : Type u) [Group G] [Finite G] {M : Type v} [TopologicalSpace M] [T2Space M]
    [MulAction G M] [ContinuousConstSMul G M] : T2Space (MulAction.orbitRel.Quotient G M) := by
  constructor
  rintro ⟨x⟩ ⟨y⟩ hne
  have hxy : ∀ g : G, g • y ≠ x := by
    intro g hg
    exact hne (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hg⟩) :
      Quotient.mk (MulAction.orbitRel G M) x = Quotient.mk _ y)
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := exists_disjoint_invariant_nhds G x y hxy
  refine ⟨Quotient.mk _ '' U, Quotient.mk _ '' V, isOpenMap_quotient_mk'_mul _ hU,
    isOpenMap_quotient_mk'_mul _ hV, ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hvu)
  have hg' : g • u = v := hg
  exact Set.disjoint_left.mp hUV (Set.mem_iUnion.mpr ⟨g, u, hu, hg'⟩)
    (Set.mem_iUnion.mpr ⟨1, v, hv, one_smul G v⟩)

/-- The images of a countable basis form a countable basis of the orbit space. -/
theorem quotient_countable_basis (G : Type u) [Group G] {M : Type v} [TopologicalSpace M]
    [MulAction G M] [ContinuousConstSMul G M]
    (B : Set (Set M)) (hB : IsTopologicalBasis B) (hc : B.Countable) :
    IsTopologicalBasis ((fun s => Quotient.mk (MulAction.orbitRel G M) '' s) '' B) ∧
      ((fun s => Quotient.mk (MulAction.orbitRel G M) '' s) '' B).Countable :=
  ⟨hB.isQuotientMap isQuotientMap_quotient_mk' (isOpenMap_quotient_mk'_mul), hc.image _⟩

/-- The quotient chart of a free action of a finite group at a point of the orbit space. -/
def quotientLocalChart (G : Type u) [Group G] [Finite G] {E M : Type v} [NormedAddCommGroup E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1)
    (x : MulAction.orbitRel.Quotient G M) :
    OpenPartialHomeomorph (MulAction.orbitRel.Quotient G M) E :=
  CoveringQuotient.chart (E := E) (finiteFreeCover G hfree) x

/-- The orbit space of a free action of a finite group on a locally contractible Hausdorff space
is locally contractible: the projection is a local homeomorphism. -/
theorem quotient_locallyContractible (G : Type u) [Group G] [Finite G] {M : Type v} [TopologicalSpace M] [T2Space M]
    (hLC : LocallyContractibleSpace M) [MulAction G M] [ContinuousConstSMul G M]
    (hfree : ∀ (g : G) (x : M), g • x = x → g = 1) :
    LocallyContractibleSpace (MulAction.orbitRel.Quotient G M) := by
  intro q U hU
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  have hcov := (finiteFreeCover G hfree).isCoveringMap
  obtain ⟨e, hxe, hπe⟩ := hcov.isLocalHomeomorph x
  have hW : Quotient.mk (MulAction.orbitRel G M) ⁻¹' U ∩ e.source ∈ 𝓝 x :=
    Filter.inter_mem (hcov.continuous.continuousAt.preimage_mem_nhds hU)
      (e.open_source.mem_nhds hxe)
  obtain ⟨V, hVW, hVx, hnull⟩ := hLC x _ hW
  have hV'U : Quotient.mk (MulAction.orbitRel G M) '' V ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hVW hv).1
  refine ⟨_, hV'U, hcov.isOpenMap.image_mem_nhds hVx, ?_⟩
  have hmem : ∀ y : Quotient.mk (MulAction.orbitRel G M) '' V, y.1 ∈ e.target := by
    rintro ⟨y, v, hv, hvy⟩
    show y ∈ e.target
    rw [← hvy, congrFun hπe v]
    exact e.map_source (hVW hv).2
  have hsymm : ∀ y : Quotient.mk (MulAction.orbitRel G M) '' V, e.symm y.1 ∈ V := by
    rintro ⟨y, v, hv, hvy⟩
    show e.symm y ∈ V
    rw [← hvy, congrFun hπe v, e.left_inv (hVW hv).2]
    exact hv
  let j : C(Quotient.mk (MulAction.orbitRel G M) '' V, V) :=
    { toFun := fun y => ⟨e.symm y.1, hsymm y⟩
      continuous_toFun :=
        (e.continuousOn_symm.comp_continuous continuous_subtype_val hmem).subtype_mk hsymm }
  let p : C(↥(Quotient.mk (MulAction.orbitRel G M) ⁻¹' U ∩ e.source), U) :=
    { toFun := fun w => ⟨Quotient.mk (MulAction.orbitRel G M) w.1, w.2.1⟩
      continuous_toFun := (hcov.continuous.comp continuous_subtype_val).subtype_mk fun w => w.2.1 }
  have hcomp : p.comp ((ContinuousMap.inclusion hVW).comp j) = ContinuousMap.inclusion hV'U := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    show Quotient.mk (MulAction.orbitRel G M) (e.symm y.1) = y.1
    rw [congrFun hπe (e.symm y.1)]
    exact e.right_inv (hmem y)
  rw [← hcomp]
  exact (hnull.comp_left j).comp_right p

/-! ## Averaged and orbit metrics -/

section Metrics

variable (G : Type u) [Group G] [Fintype G] {M : Type v} [MetricSpace M] [MulAction G M]

/-- The sum of the distances between all translates of two points. -/
def averagedDist (x y : M) : ℝ := ∑ g : G, dist (g • x) (g • y)

theorem averagedDist_self (x : M) : averagedDist G x x = 0 := by
  simp [averagedDist]

theorem averagedDist_comm (x y : M) : averagedDist G x y = averagedDist G y x := by
  simp [averagedDist, dist_comm]

theorem averagedDist_triangle (x y z : M) :
    averagedDist G x z ≤ averagedDist G x y + averagedDist G y z := by
  unfold averagedDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => dist_triangle _ _ _

theorem averagedDist_nonneg (x y : M) : 0 ≤ averagedDist G x y :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem dist_le_averagedDist (x y : M) : dist x y ≤ averagedDist G x y := by
  have h := Finset.single_le_sum (f := fun g : G => dist (g • x) (g • y))
    (fun g _ => dist_nonneg) (Finset.mem_univ (1 : G))
  simpa [averagedDist] using h

theorem averagedDist_eq_zero {x y : M} (h : averagedDist G x y = 0) : x = y :=
  dist_le_zero.mp (h ▸ dist_le_averagedDist G x y)

/-- The averaged distance is invariant under the action. -/
theorem averagedDist_smul (h : G) (x y : M) : averagedDist G (h • x) (h • y) = averagedDist G x y := by
  unfold averagedDist
  simp_rw [smul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

theorem averagedDist_continuous [ContinuousConstSMul G M] (x : M) :
    Continuous fun y : M => averagedDist G x y :=
  continuous_finsetSum _ fun g _ => continuous_const.dist (continuous_const_smul g)

/-- The averaged metric, with its own metric topology. -/
@[instance_reducible] def averagedMetricCore : MetricSpace M where
  dist := averagedDist G
  dist_self := averagedDist_self G
  dist_comm := averagedDist_comm G
  dist_triangle := averagedDist_triangle G
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero := averagedDist_eq_zero G

end Metrics

section AveragedTopology

variable (G : Type u) [Group G] [Fintype G] {M : Type v} [MetricSpace M] [MulAction G M]
  [ContinuousConstSMul G M]

theorem averagedMetricCore_topology :
    (inferInstance : TopologicalSpace M) = (averagedMetricCore G (M := M)).toUniformSpace.toTopologicalSpace := by
  apply TopologicalSpace.ext_nhds
  intro x
  have hb := @Metric.nhds_basis_ball M (averagedMetricCore G).toPseudoMetricSpace x
  apply le_antisymm
  · rw [hb.ge_iff]
    intro ε hε
    have hopen : IsOpen {y : M | averagedDist G y x < ε} := by
      have : {y : M | averagedDist G y x < ε} = {y : M | averagedDist G x y < ε} := by
        ext y; simp only [Set.mem_ofPred_eq, averagedDist_comm G y x]
      rw [this]
      exact isOpen_lt (averagedDist_continuous G x) continuous_const
    have hx : x ∈ {y : M | averagedDist G y x < ε} := by
      simp only [Set.mem_ofPred_eq, averagedDist_self]; exact hε
    exact hopen.mem_nhds hx
  · intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    exact hb.mem_iff.mpr ⟨ε, hε, fun y hy =>
      hball (lt_of_le_of_lt (dist_le_averagedDist G y x) hy)⟩

/-- The averaged metric `d_G(x, y) = ∑ d(g x, g y)`, inducing the original topology. -/
@[instance_reducible] def averagedMetric : MetricSpace M :=
  (averagedMetricCore G (M := M)).replaceTopology (averagedMetricCore_topology G)

theorem averagedMetric_dist (x y : M) :
    (averagedMetric G (M := M)).dist x y = ∑ g : G, dist (g • x) (g • y) :=
  rfl

theorem averagedMetric_topology :
    (averagedMetric G (M := M)).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) :=
  rfl

theorem averagedMetric_smul (h : G) (x y : M) :
    (averagedMetric G (M := M)).dist (h • x) (h • y) = (averagedMetric G (M := M)).dist x y :=
  averagedDist_smul G h x y

end AveragedTopology

section OrbitMetric

variable (G : Type u) [Group G] [Fintype G] {M : Type v} [MetricSpace M] [MulAction G M]
  [ContinuousConstSMul G M]

/-- The distance between two orbits: the minimum of the averaged distance over one orbit. -/
def orbitDist (x y : M) : ℝ := ⨅ g : G, averagedDist G x (g • y)

theorem orbitDist_le (x y : M) (g : G) : orbitDist G x y ≤ averagedDist G x (g • y) :=
  ciInf_le (Set.finite_range _).bddBelow g

theorem exists_orbitDist_eq (x y : M) : ∃ g : G, averagedDist G x (g • y) = orbitDist G x y :=
  exists_eq_ciInf_of_finite

theorem le_orbitDist {x y : M} {c : ℝ} (h : ∀ g : G, c ≤ averagedDist G x (g • y)) :
    c ≤ orbitDist G x y :=
  le_ciInf h

theorem orbitDist_nonneg (x y : M) : 0 ≤ orbitDist G x y :=
  le_orbitDist G fun g => averagedDist_nonneg G x (g • y)

theorem orbitDist_self (x : M) : orbitDist G x x = 0 :=
  le_antisymm (by simpa [averagedDist_self] using orbitDist_le G x x 1) (orbitDist_nonneg G x x)

theorem orbitDist_smul_right (x y : M) (h : G) : orbitDist G x (h • y) = orbitDist G x y := by
  apply le_antisymm
  · refine le_orbitDist G fun g => ?_
    have := orbitDist_le G x (h • y) (g * h⁻¹)
    rwa [mul_smul, inv_smul_smul] at this
  · refine le_orbitDist G fun g => ?_
    have := orbitDist_le G x y (g * h)
    rwa [mul_smul] at this

theorem orbitDist_smul_left (x y : M) (h : G) : orbitDist G (h • x) y = orbitDist G x y := by
  apply le_antisymm
  · refine le_orbitDist G fun g => ?_
    have := orbitDist_le G (h • x) y (h * g)
    rwa [mul_smul, averagedDist_smul] at this
  · refine le_orbitDist G fun g => ?_
    have := orbitDist_le G x y (h⁻¹ * g)
    rwa [mul_smul, ← averagedDist_smul G h, smul_inv_smul] at this

theorem orbitDist_comm (x y : M) : orbitDist G x y = orbitDist G y x := by
  have key : ∀ x y : M, orbitDist G x y ≤ orbitDist G y x := by
    intro x y
    obtain ⟨g, hg⟩ := exists_orbitDist_eq G y x
    rw [← hg, averagedDist_comm, ← orbitDist_smul_left G _ _ g]
    exact orbitDist_le G _ _ 1 |>.trans_eq (by rw [one_smul])
  exact le_antisymm (key x y) (key y x)

theorem orbitDist_triangle (x y z : M) :
    orbitDist G x z ≤ orbitDist G x y + orbitDist G y z := by
  obtain ⟨g, hg⟩ := exists_orbitDist_eq G x y
  obtain ⟨h, hh⟩ := exists_orbitDist_eq G y z
  rw [← hg, ← hh, ← averagedDist_smul G g y (h • z), smul_smul]
  exact (orbitDist_le G x z (g * h)).trans (averagedDist_triangle G _ _ _)

theorem orbitDist_eq_zero {x y : M} (h : orbitDist G x y = 0) : ∃ g : G, g • y = x := by
  obtain ⟨g, hg⟩ := exists_orbitDist_eq G x y
  exact ⟨g, (averagedDist_eq_zero G (hg.trans h)).symm⟩

theorem orbitDist_lt_iff (x y : M) (ε : ℝ) :
    orbitDist G x y < ε ↔ ∃ g : G, averagedDist G x (g • y) < ε := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := exists_orbitDist_eq G x y
    exact ⟨g, hg ▸ h⟩
  · rintro ⟨g, hg⟩
    exact (orbitDist_le G x y g).trans_lt hg

/-- The orbit distance descends to the orbit space. -/
def orbitQuotientDist (p q : MulAction.orbitRel.Quotient G M) : ℝ :=
  Quotient.liftOn₂' p q (orbitDist G) fun x y x' y' hx hy => by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hx
    obtain ⟨h, rfl⟩ := MulAction.orbitRel_apply.mp hy
    rw [orbitDist_smul_left, orbitDist_smul_right]

theorem orbitQuotientDist_mk (x y : M) :
    orbitQuotientDist G (Quotient.mk (MulAction.orbitRel G M) x) (Quotient.mk (MulAction.orbitRel G M) y) =
      orbitDist G x y :=
  rfl

/-- The orbit metric with its own metric topology. -/
@[instance_reducible] def orbitMetricCore : MetricSpace (MulAction.orbitRel.Quotient G M) where
  dist := orbitQuotientDist G
  dist_self p := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    exact orbitDist_self G x
  dist_comm p q := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    exact orbitDist_comm G x y
  dist_triangle p q r := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective r
    exact orbitDist_triangle G x y z
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {p q} h := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨g, hg⟩ := orbitDist_eq_zero G h
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hg⟩) :
      Quotient.mk (MulAction.orbitRel G M) x = Quotient.mk _ y)

theorem orbitMetricCore_topology :
    (inferInstance : TopologicalSpace (MulAction.orbitRel.Quotient G M)) =
      (orbitMetricCore G (M := M)).toUniformSpace.toTopologicalSpace := by
  apply le_antisymm
  · -- the projection is `1`-Lipschitz for the averaged metric
    have hcont : @Continuous M (MulAction.orbitRel.Quotient G M) _
        (orbitMetricCore G (M := M)).toUniformSpace.toTopologicalSpace
        (Quotient.mk (MulAction.orbitRel G M)) := by
      refine (@Metric.continuous_iff M _ (averagedMetric G (M := M)).toPseudoMetricSpace
        (orbitMetricCore G (M := M)).toPseudoMetricSpace _).mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
      change orbitDist G y x < ε
      have : averagedDist G y x < ε := hy
      exact (orbitDist_lt_iff G y x ε).mpr ⟨1, by rwa [one_smul]⟩
    exact continuous_iff_coinduced_le.mp hcont
  · rw [TopologicalSpace.le_def]
    intro s hs
    rw [@Metric.isOpen_iff _ (orbitMetricCore G (M := M)).toPseudoMetricSpace]
    rintro ⟨x⟩ hx
    have hopen : IsOpen (Quotient.mk (MulAction.orbitRel G M) ⁻¹' s) := hs
    obtain ⟨ε, hε, hball⟩ :=
      (@Metric.isOpen_iff M (averagedMetric G (M := M)).toPseudoMetricSpace _).mp hopen x hx
    refine ⟨ε, hε, ?_⟩
    rintro ⟨y⟩ hy
    obtain ⟨g, hg⟩ := (orbitDist_lt_iff G y x ε).mp hy
    have hmem : g⁻¹ • y ∈ @Metric.ball M (averagedMetric G (M := M)).toPseudoMetricSpace x ε := by
      show averagedDist G (g⁻¹ • y) x < ε
      rwa [← averagedDist_smul G g, smul_inv_smul]
    have := hball hmem
    rwa [Set.mem_preimage, (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g⁻¹, rfl⟩) :
      Quotient.mk (MulAction.orbitRel G M) (g⁻¹ • y) = Quotient.mk _ y)] at this

/-- The orbit metric `d̄([x], [y]) = min_g d_G(x, g y)`, inducing the quotient topology. -/
@[instance_reducible] def orbitMetric : MetricSpace (MulAction.orbitRel.Quotient G M) :=
  (orbitMetricCore G (M := M)).replaceTopology (orbitMetricCore_topology G)

theorem orbitMetric_dist (x y : M) :
    (orbitMetric G (M := M)).dist (Quotient.mk (MulAction.orbitRel G M) x) (Quotient.mk (MulAction.orbitRel G M) y) =
      ⨅ g : G, (averagedMetric G (M := M)).dist x (g • y) :=
  rfl

theorem orbitMetric_topology :
    (orbitMetric G (M := M)).toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (MulAction.orbitRel.Quotient G M)) :=
  rfl

end OrbitMetric

end EquivariantQuotientGeometry

end
