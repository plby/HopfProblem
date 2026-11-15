/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoefficients
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Homotopy.Lifting
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Lib.Topology.Sheaves.Cohomology.OpenClosedSequence
public import Lib.Topology.Sheaves.Cohomology.ShortExactTopCokernel
public import Lib.Topology.Sheaves.SingularCochainSheaf.Vanishing
public import Lib.Topology.Sheaves.FiniteSupport.Cohomology
public import Lib.Topology.Sheaves.ConstantPushforward

/-!
# Interval, circle and disc cell models

The closed interval `[0, 1]`, the closed barycentric triangle `Δ = {x ∈ ℝ³ | xᵢ ≥ 0, Σ xᵢ = 1}`
as a closed disc, and its perimeter `∂Δ` (the points with a vanishing barycentric coordinate) as
a circle, oriented by the cyclic order of the three vertices.  The interval and the disc are
contractible; all three are metrizable and locally contractible.

For an arbitrary abelian group `M`, the boundary sequence of the interval
`0 → (I° → I)_! M → M_I → M_{∂I} → 0` has global restriction `m ↦ (m, m)`.  Positive cohomology
of the constant interval sheaf and of the endpoint sheaf vanishes, so the interior extension has
`H¹ = M² / diag(M)` with coordinate `(a, b) ↦ b − a`, and vanishes in all other degrees.
The coordinate is natural in `M`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

open TopCat.Sheaf.OpenRestriction

/-! ## The models -/

/-- The closed interval `[0, 1]`. -/
abbrev CutInterval : Type := unitInterval

/-- The closed barycentric triangle, a closed disc. -/
abbrev CutDisc : Type := {x : Fin 3 → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The perimeter of the barycentric triangle, a circle. -/
abbrev CutCircle : Type := {x : CutDisc // ∃ i, x.val i = 0}

/-- The open interval `(0, 1)` inside the closed interval. -/
def cutIntervalInterior : Opens (TopCat.of CutInterval) :=
  ⟨{t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}, isOpen_Ioo.preimage continuous_subtype_val⟩

/-- The open triangle: all barycentric coordinates positive. -/
def cutDiscInterior : Opens (TopCat.of CutDisc) :=
  ⟨{x | ∀ i, 0 < x.val i}, by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)⟩

/-- The barycentre of the triangle. -/
def cutDiscCentre : CutDisc :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩

/-- The three vertices of the triangle, as points of its perimeter. -/
def cutVertex (i : Fin 3) : CutCircle :=
  ⟨⟨Pi.single i 1, fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h], by simp⟩,
    ⟨i + 1, by fin_cases i <;> simp⟩⟩

/-- The inclusion of the perimeter into the triangle. -/
def cutBoundaryInclusion : TopCat.of CutCircle ⟶ TopCat.of CutDisc :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The edge of the perimeter from vertex `e` to vertex `e + 1`, parametrized linearly. -/
def cutArc (e : Fin 3) : C(CutInterval, CutCircle) :=
  ⟨fun t => ⟨⟨fun i => (1 - (t : ℝ)) * (if i = e then 1 else 0) +
      (t : ℝ) * (if i = e + 1 then 1 else 0), fun i => by
        have h0 : 0 ≤ (t : ℝ) := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        dsimp only
        split_ifs <;> nlinarith, by
        fin_cases e <;> simp [Fin.sum_univ_three]⟩,
      ⟨e + 2, by fin_cases e <;> simp⟩⟩, by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_pi fun i => by fun_prop⟩

/-- The reflection `x ↦ x ∘ (i ↦ -i)` of the perimeter, fixing vertex `0` and exchanging the
other two vertices. -/
def cutReflection : CutCircle ≃ₜ CutCircle where
  toFun z := ⟨⟨fun i => z.val.val (-i), fun i => z.val.property.1 (-i),
      (Fintype.sum_equiv (Equiv.neg (Fin 3)) _ _ (fun _ => rfl)).trans z.val.property.2⟩,
    by
      obtain ⟨i, hi⟩ := z.property
      exact ⟨-i, by simpa using hi⟩⟩
  invFun z := ⟨⟨fun i => z.val.val (-i), fun i => z.val.property.1 (-i),
      (Fintype.sum_equiv (Equiv.neg (Fin 3)) _ _ (fun _ => rfl)).trans z.val.property.2⟩,
    by
      obtain ⟨i, hi⟩ := z.property
      exact ⟨-i, by simpa using hi⟩⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext; funext i; simp
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext; funext i; simp
  continuous_toFun :=
    by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_pi fun i =>
      (continuous_apply (-i)).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun :=
    by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_pi fun i =>
      (continuous_apply (-i)).comp (continuous_subtype_val.comp continuous_subtype_val)

/-- The reflection of the perimeter in barycentric coordinates. -/
theorem cutReflection_value (z : CutCircle) (i : Fin 3) :
    (cutReflection z).val.val i = z.val.val (-i) :=
  rfl

/-- The perimeter is closed in the triangle. -/
theorem cutCircle_isClosed :
    IsClosed {x : CutDisc | ∃ i, x.val i = 0} := by
  have : {x : CutDisc | ∃ i, x.val i = 0} = ⋃ i, {x : CutDisc | x.val i = 0} := by
    ext x; simp
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- The inclusion of the perimeter is a closed embedding. -/
theorem cutBoundaryInclusion_closedEmbedding : Topology.IsClosedEmbedding cutBoundaryInclusion :=
  cutCircle_isClosed.isClosedEmbedding_subtypeVal

/-- Each edge parametrization is a closed embedding. -/
theorem cutArc_closedEmbedding (e : Fin 3) : Topology.IsClosedEmbedding (cutArc e) := by
  apply (cutArc e).continuous.isClosedEmbedding
  intro s t hst
  have h := congrArg (fun z : CutCircle => z.val.val (e + 1)) hst
  have hne : e + 1 ≠ e := by fin_cases e <;> decide
  simp [cutArc] at h
  exact Subtype.ext h

/-- The edge from vertex `e` starts at vertex `e`. -/
theorem cutArc_zero (e : Fin 3) : cutArc e 0 = cutVertex e := by
  apply Subtype.ext; apply Subtype.ext; funext i
  simp [cutArc, cutVertex, Pi.single_apply]

/-- The edge from vertex `e` ends at vertex `e + 1`. -/
theorem cutArc_one (e : Fin 3) : cutArc e 1 = cutVertex (e + 1) := by
  apply Subtype.ext; apply Subtype.ext; funext i
  simp [cutArc, cutVertex, Pi.single_apply]

/-- The triangle is contractible: it is a nonempty convex set. -/
instance cutDisc_contractible : ContractibleSpace CutDisc :=
  (convex_stdSimplex ℝ (Fin 3)).contractibleSpace ⟨cutDiscCentre.val, cutDiscCentre.property⟩

/-- A space embedded in a real normed space is locally contractible when every point has a
radius within which the segments from nearby points to it stay in the space: the straight-line
homotopy contracts every small neighbourhood inside any given neighbourhood. -/
theorem locallyContractible_of_segment {Z E : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Z → E) (hι : Topology.IsEmbedding ι)
    (h : ∀ z : Z, ∃ r > 0, ∀ w : Z, dist (ι w) (ι z) < r → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • ι w + t • ι z ∈ Set.range ι) :
    LocallyContractibleSpace Z := by
  intro z U hU
  obtain ⟨r, hr, hseg⟩ := h z
  rw [hι.isInducing.nhds_eq_comap z, Filter.mem_comap] at hU
  obtain ⟨T, hT, hTU⟩ := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hT
  let ρ := min ε r
  have hρ : 0 < ρ := lt_min hε hr
  let V : Set Z := ι ⁻¹' Metric.ball (ι z) ρ
  have hVU : V ⊆ U := fun w hw =>
    hTU (hball (Metric.ball_subset_ball (min_le_left ε r) hw))
  have hVn : V ∈ 𝓝 z :=
    hι.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)
  refine ⟨V, hVU, hVn, ?_⟩
  have hmem : ∀ (t : unitInterval) (w : V),
      (1 - (t : ℝ)) • ι w.val + (t : ℝ) • ι z ∈ Set.range ι := fun t w =>
    hseg w.val (lt_of_lt_of_le w.property (min_le_right ε r)) t t.property
  let lift : unitInterval × V → Z := fun p => (hmem p.1 p.2).choose
  have hlift : ∀ p, ι (lift p) = (1 - (p.1 : ℝ)) • ι p.2.val + (p.1 : ℝ) • ι z := fun p =>
    (hmem p.1 p.2).choose_spec
  have hdist : ∀ p : unitInterval × V, dist (ι (lift p)) (ι z) < ρ := by
    intro p
    rw [hlift p, dist_eq_norm]
    have : (1 - (p.1 : ℝ)) • ι p.2.val + (p.1 : ℝ) • ι z - ι z =
        (1 - (p.1 : ℝ)) • (ι p.2.val - ι z) := by
      rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [p.1.2.2])]
    have hw : ‖ι p.2.val - ι z‖ < ρ := by
      have h2 : dist (ι p.2.val) (ι z) < ρ := p.2.property
      rwa [dist_eq_norm] at h2
    calc (1 - (p.1 : ℝ)) * ‖ι p.2.val - ι z‖ ≤ 1 * ‖ι p.2.val - ι z‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith [p.1.2.1]
      _ < ρ := by rw [one_mul]; exact hw
  have hcont : Continuous lift := by
    rw [hι.isInducing.continuous_iff]
    have : ι ∘ lift = fun p : unitInterval × V =>
        (1 - (p.1 : ℝ)) • ι p.2.val + (p.1 : ℝ) • ι z := funext hlift
    rw [this]
    have hι' : Continuous fun p : unitInterval × V => ι p.2.val :=
      hι.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous fun p : unitInterval × V => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul hι').add (ht.smul continuous_const)
  refine ⟨⟨z, hVU (by simp [V, hρ])⟩, ⟨{
    toFun := fun p => ⟨lift p, hVU (hdist p)⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun w => by
      apply Subtype.ext
      apply hι.injective
      change ι (lift (0, w)) = ι w.val
      rw [hlift]; simp
    map_one_left := fun w => by
      apply Subtype.ext
      apply hι.injective
      change ι (lift (1, w)) = ι z
      rw [hlift]; simp }⟩⟩

/-- The triangle is locally contractible: it is convex. -/
theorem cutDisc_locallyContractible : LocallyContractibleSpace CutDisc := by
  apply locallyContractible_of_segment (Subtype.val : CutDisc → (Fin 3 → ℝ))
    Topology.IsEmbedding.subtypeVal
  intro z
  refine ⟨1, one_pos, fun w _ t ht => ⟨⟨(1 - t) • w.val + t • z.val, ?_⟩, rfl⟩⟩
  exact (convex_stdSimplex ℝ (Fin 3)) w.property z.property (by linarith [ht.2]) ht.1
    (by ring)

/-- The perimeter is locally contractible: near a point, every point of the perimeter shares a
vanishing coordinate with it, so the segment between them stays on the perimeter. -/
theorem cutCircle_locallyContractible : LocallyContractibleSpace CutCircle := by
  apply locallyContractible_of_segment (fun z : CutCircle => z.val.val)
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  intro z
  let f : Fin 3 → ℝ := fun i => if z.val.val i = 0 then 1 else z.val.val i
  have hf : ∀ i, 0 < f i := fun i => by
    by_cases h : z.val.val i = 0
    · simp [f, h]
    · simp only [f, h, if_false]
      exact lt_of_le_of_ne (z.val.property.1 i) (Ne.symm h)
  let r := min (min (f 0) (f 1)) (f 2)
  have hr : 0 < r := lt_min (lt_min (hf 0) (hf 1)) (hf 2)
  have hrf : ∀ i, r ≤ f i := fun i => by
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  refine ⟨r, hr, fun w hw t ht => ?_⟩
  obtain ⟨j, hj⟩ := w.property
  have hzj : z.val.val j = 0 := by
    by_contra hne
    have h1 : |z.val.val j - w.val.val j| < r := by
      have := (dist_le_pi_dist w.val.val z.val.val j).trans_lt hw
      rwa [Real.dist_eq, abs_sub_comm] at this
    rw [hj, sub_zero, abs_of_nonneg (z.val.property.1 j)] at h1
    have := hrf j
    simp only [f, hne, if_false] at this
    linarith
  refine ⟨⟨⟨(1 - t) • w.val.val + t • z.val.val,
    (convex_stdSimplex ℝ (Fin 3)) w.val.property z.val.property (by linarith [ht.2]) ht.1
      (by ring)⟩, ⟨j, ?_⟩⟩, rfl⟩
  simp [hj, hzj]

/-- The radial segment from the barycentre to a point of the perimeter. -/
def cutRadial (z : CutCircle) : C(unitInterval, CutDisc) :=
  ⟨fun t => ⟨fun i => (1 - (t : ℝ)) / 3 + (t : ℝ) * z.val.val i, fun i => by
      have h0 : 0 ≤ (t : ℝ) := t.2.1
      have h1 : (t : ℝ) ≤ 1 := t.2.2
      have := z.val.property.1 i
      positivity, by
      have hs := z.val.property.2
      rw [Fin.sum_univ_three] at hs ⊢
      linear_combination (t : ℝ) * hs⟩, by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => by fun_prop⟩

/-! ## Constant cell sheaves -/

/-- The constant sheaf with coefficient group `M` on a cell. -/
def cellConstant (Y : TopCat.{0}) (M : AddCommGrpCat.{0}) :
    TopCat.Sheaf AddCommGrpCat.{0} Y :=
  (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).obj M

/-- The morphism of constant sheaves induced by a coefficient homomorphism. -/
def cellConstantMap (Y : TopCat.{0}) {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    cellConstant Y M ⟶ cellConstant Y N :=
  (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map f

/-- The extension by zero of the constant sheaf on the interior `V` of a cell. -/
def cellInteriorExtension {Y : TopCat.{0}} (V : Opens Y) (M : AddCommGrpCat.{0}) :
    TopCat.Sheaf AddCommGrpCat.{0} Y :=
  (TopCat.Sheaf.OpenRestriction.extension V).obj
    ((TopCat.Sheaf.OpenRestriction.restriction V).obj (cellConstant Y M))

/-- The morphism of interior extensions induced by a coefficient homomorphism. -/
def cellInteriorMap {Y : TopCat.{0}} (V : Opens Y) {M N : AddCommGrpCat.{0}}
    (f : M ⟶ N) : cellInteriorExtension V M ⟶ cellInteriorExtension V N :=
  (TopCat.Sheaf.OpenRestriction.extension V).map
    ((TopCat.Sheaf.OpenRestriction.restriction V).map (cellConstantMap Y f))

/-! ## Finitely supported sheaves and constant sections -/

/-- A global section of a sheaf whose germs vanish at the points of a set off which all stalks
vanish is zero. -/
theorem globalSection_eq_zero_of_germ {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    {s : Set X} (h : ∀ x, x ∉ s → IsZero (F.presheaf.stalk x))
    (t : F.obj.obj (op (⊤ : Opens X)))
    (ht : ∀ x : s, F.presheaf.germ ⊤ x.val True.intro t = 0) : t = 0 := by
  apply TopCat.Presheaf.section_ext F ⊤
  intro x hx
  rw [map_zero]
  by_cases hxs : x ∈ s
  · exact ht ⟨x, hxs⟩
  · exact (AddCommGrpCat.isZero_iff_subsingleton.mp (h x hxs)).elim _ _

/-- On a Hausdorff space, a sheaf whose stalks vanish off a finite set has a global section
with any prescribed germs at the points of that set. -/
theorem exists_globalSection_germ_eq {X : TopCat.{0}} [T2Space X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) {s : Set X} (hs : s.Finite)
    (h : ∀ x, x ∉ s → IsZero (F.presheaf.stalk x)) (c : ∀ x : s, F.presheaf.stalk x.val) :
    ∃ t : F.obj.obj (op (⊤ : Opens X)), ∀ x : s, F.presheaf.germ ⊤ x.val True.intro t = c x := by
  obtain ⟨U, hsU, u, hu⟩ := TopCat.FiniteClosedPushforward.exists_section_germ_eq_of_finite F hs c
  let W : Opens X := ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  let O : Bool → Opens X := fun b => if b then U else W
  let sf : ∀ b, F.obj.obj (op (O b)) := fun b =>
    match b with
    | true => u
    | false => 0
  have hcompat : TopCat.Presheaf.IsCompatible F.presheaf O sf := by
    intro i j
    rcases i with _ | _ <;> rcases j with _ | _
    · rfl
    · apply TopCat.Presheaf.section_ext F (O false ⊓ O true)
      intro x hx
      exact (AddCommGrpCat.isZero_iff_subsingleton.mp (h x hx.1)).elim _ _
    · apply TopCat.Presheaf.section_ext F (O true ⊓ O false)
      intro x hx
      exact (AddCommGrpCat.isZero_iff_subsingleton.mp (h x hx.2)).elim _ _
    · rfl
  have hcover : (⊤ : Opens X) ≤ iSup O := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hxs : x ∈ s
    · exact ⟨true, hsU hxs⟩
    · exact ⟨false, hxs⟩
  obtain ⟨t, ht, _⟩ := F.existsUnique_gluing' O ⊤ (fun _ => homOfLE le_top) hcover sf hcompat
  refine ⟨t, fun x => ?_⟩
  have htU : F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t = u := ht true
  rw [← hu x, ← htU, F.presheaf.germ_res_apply]

/-- A coefficient homomorphism sends a constant section to the constant section of the image
value. -/
theorem cellConstantMap_unit (Y : TopCat.{0}) {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (U : Opens Y) (m : M) :
    (cellConstantMap Y f).hom.app (op U) ((TopCat.ConstantSheaf.unit Y M).app (op U) m) =
      (TopCat.ConstantSheaf.unit Y N).app (op U) (f m) := by
  have h := toSheafify_naturality (Opens.grothendieckTopology Y)
    ((Functor.const (Opens Y)ᵒᵖ).map f)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) m).symm

/-- The stalk identification of constant sheaves is natural in the coefficient group. -/
theorem cellConstantMap_stalkEquiv (Y : TopCat.{0}) {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (y : Y) (a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (cellConstant Y M).obj y) :
    TopCat.ConstantSheaf.stalkEquiv Y N y
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (cellConstantMap Y f).hom a) =
      f (TopCat.ConstantSheaf.stalkEquiv Y M y a) := by
  obtain ⟨U, hyU, s, rfl⟩ := (cellConstant Y M).presheaf.exists_germ_eq a
  have hsurj : Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (TopCat.ConstantSheaf.unit Y M)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp (TopCat.ConstantSheaf.unit_stalk_isIso Y M y)).2
  obtain ⟨b, hb⟩ := hsurj ((cellConstant Y M).presheaf.germ U y hyU s)
  obtain ⟨V, hyV, m, rfl⟩ := (TopCat.ConstantSheaf.presheaf Y M).exists_germ_eq b
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hb
  rw [← hb]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, cellConstantMap_unit Y f V m,
    TopCat.ConstantSheaf.stalkEquiv_germ_unit, TopCat.ConstantSheaf.stalkEquiv_germ_unit]

/-- On a connected space every global section of a constant sheaf is constant. -/
theorem cellConstant_global_surjective (Y : TopCat.{0}) [ConnectedSpace Y] (M : AddCommGrpCat.{0}) :
    Function.Surjective ((TopCat.ConstantSheaf.unit Y M).app (op (⊤ : Opens Y))) :=
  TopCat.ConstantSheaf.unit_app_surjective Y M ⊤ (by simpa using isPreconnected_univ)

/-! ## Closed-complement endpoint values -/

/-- The value at a point `p` of the closed complement of a global section of `i_* i⁻¹ M_Y`:
its germ, transported along the stalk isomorphism of the restriction unit to the stalk of the
constant sheaf, which is `M`. -/
def closedComplementValue {Y : TopCat.{0}} (V : Opens Y) (M : AddCommGrpCat.{0}) (p : Y)
    (hp : p ∉ V) :
    ((closedComplementSequence V (cellConstant Y M)).X₃.obj.obj (op (⊤ : Opens Y))) →+ M :=
  have := closedComplementUnit_stalk_outside V (cellConstant Y M) p hp
  (TopCat.ConstantSheaf.stalkEquiv Y M p).toAddMonoidHom.comp
    ((inv ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
      (closedComplementUnit V (cellConstant Y M)).hom)).hom.comp
      ((closedComplementSequence V (cellConstant Y M)).X₃.presheaf.germ ⊤ p True.intro).hom)

/-- The restriction of a constant section takes its constant value at every point of the closed
complement. -/
theorem closedComplementValue_unit {Y : TopCat.{0}} (V : Opens Y) (M : AddCommGrpCat.{0}) (p : Y)
    (hp : p ∉ V) (m : M) :
    closedComplementValue V M p hp ((closedComplementUnit V (cellConstant Y M)).hom.app
      (op ⊤) ((TopCat.ConstantSheaf.unit Y M).app (op ⊤) m)) = m := by
  have := closedComplementUnit_stalk_outside V (cellConstant Y M) p hp
  let g := (closedComplementUnit V (cellConstant Y M)).hom
  let a := (TopCat.ConstantSheaf.unit Y M).app (op ⊤) m
  let G := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map g
  have h1 : G ((cellConstant Y M).presheaf.germ ⊤ p True.intro a) =
      (closedComplementSequence V (cellConstant Y M)).X₃.presheaf.germ ⊤ p True.intro
        (g.app (op ⊤) a) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens Y) p True.intro g a
  have h2 : inv G (G ((cellConstant Y M).presheaf.germ ⊤ p True.intro a)) =
      (cellConstant Y M).presheaf.germ ⊤ p True.intro a :=
    ConcreteCategory.congr_hom (IsIso.hom_inv_id G) _
  have h3 : TopCat.ConstantSheaf.stalkEquiv Y M p
      ((cellConstant Y M).presheaf.germ ⊤ p True.intro a) = m :=
    TopCat.ConstantSheaf.stalkEquiv_germ_unit Y M p ⊤ True.intro m
  change TopCat.ConstantSheaf.stalkEquiv Y M p (inv G
    ((closedComplementSequence V (cellConstant Y M)).X₃.presheaf.germ ⊤ p True.intro
      (g.app (op ⊤) a))) = m
  rw [← h1, h2, h3]

/-- In a commutative square with invertible vertical sides, the inverses form a commutative
square. -/
theorem comp_inv_eq_inv_comp_of_comm {C : Type*} [Category C] {a b c d : C} (g₁ : a ⟶ b)
    (τ : b ⟶ d) (k : a ⟶ c) (g₂ : c ⟶ d) [IsIso g₁] [IsIso g₂] (h : g₁ ≫ τ = k ≫ g₂) :
    τ ≫ inv g₂ = inv g₁ ≫ k := by
  rw [IsIso.comp_inv_eq, Category.assoc, ← h, IsIso.inv_hom_id_assoc]

/-- The closed-complement values are natural in the coefficient group. -/
theorem closedComplementValue_natural {Y : TopCat.{0}} (V : Opens Y) {M N : AddCommGrpCat.{0}}
    (f : M ⟶ N) (p : Y) (hp : p ∉ V)
    (t : (closedComplementSequence V (cellConstant Y M)).X₃.obj.obj (op (⊤ : Opens Y))) :
    closedComplementValue V N p hp
        ((closedComplementSequenceMap V (cellConstantMap Y f)).τ₃.hom.app (op ⊤) t) =
      f (closedComplementValue V M p hp t) := by
  have hM := closedComplementUnit_stalk_outside V (cellConstant Y M) p hp
  have hN := closedComplementUnit_stalk_outside V (cellConstant Y N) p hp
  have hcomm : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementUnit V (cellConstant Y M)).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementSequenceMap V (cellConstantMap Y f)).τ₃.hom =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map (cellConstantMap Y f).hom ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementUnit V (cellConstant Y N)).hom := by
    have h := congrArg (fun g => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map g.hom)
      (closedComplementSequenceMap V (cellConstantMap Y f)).comm₂₃.symm
    exact ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map_comp _ _).symm.trans
      (h.trans ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map_comp _ _))
  have hinv : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementSequenceMap V (cellConstantMap Y f)).τ₃.hom ≫
      @inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementUnit V (cellConstant Y N)).hom) hN =
      @inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
        (closedComplementUnit V (cellConstant Y M)).hom) hM ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map (cellConstantMap Y f).hom :=
    @comp_inv_eq_inv_comp_of_comm _ _ _ _ _ _ _ _ _ _ hM hN hcomm
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (⊤ : Opens Y) p True.intro
    (closedComplementSequenceMap V (cellConstantMap Y f)).τ₃.hom t
  have h2 := ConcreteCategory.congr_hom hinv
    ((closedComplementSequence V (cellConstant Y M)).X₃.presheaf.germ ⊤ p True.intro t)
  change TopCat.ConstantSheaf.stalkEquiv Y N p (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor
      AddCommGrpCat.{0} p).map (closedComplementUnit V (cellConstant Y N)).hom) hN
    ((closedComplementSequence V (cellConstant Y N)).X₃.presheaf.germ ⊤ p True.intro
      ((closedComplementSequenceMap V (cellConstantMap Y f)).τ₃.hom.app (op ⊤) t))) =
    f (TopCat.ConstantSheaf.stalkEquiv Y M p (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor
      AddCommGrpCat.{0} p).map (closedComplementUnit V (cellConstant Y M)).hom) hM
        ((closedComplementSequence V (cellConstant Y M)).X₃.presheaf.germ ⊤ p True.intro t)))
  exact (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv Y N p (@inv _ _ _ _
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} p).map
      (closedComplementUnit V (cellConstant Y N)).hom) hN z)) h1.symm).trans
    ((congrArg (TopCat.ConstantSheaf.stalkEquiv Y N p) h2).trans
      (cellConstantMap_stalkEquiv Y f p _))

/-! ## Exact-sequence algebra -/

section ExtAlgebra

open CategoryTheory.Abelian

variable {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]

/-- Exactness of the long exact sequence at the quotient term. -/
theorem ext_exact_three {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (x : Ext.{0} P S.X₃ n) (hx : x.comp hS.extClass rfl = 0) :
    ∃ y : Ext.{0} P S.X₂ n, y.comp (Ext.mk₀ S.g) (add_zero n) = x :=
  Ext.covariant_sequence_exact₃ P hS x rfl hx

/-- The quotient arrow followed by the connecting map is zero. -/
theorem ext_g_boundary {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (y : Ext.{0} P S.X₂ n) :
    (y.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0 := by
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]

/-- The two arrows compose to zero on Ext. -/
theorem ext_f_g {P : C} {S : ShortComplex C} {n : ℕ} (x : Ext.{0} P S.X₁ n) :
    (x.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, S.zero, Ext.mk₀_zero, Ext.comp_zero]

/-- A monomorphism is injective on `Ext⁰`. -/
theorem ext_zero_injective {P : C} {S : ShortComplex C} (hS : S.ShortExact) :
    Function.Injective fun x : Ext.{0} P S.X₁ 0 => x.comp (Ext.mk₀ S.f) (add_zero 0) :=
  have := hS.mono_f
  Ext.postcomp_mk₀_injective_of_mono P S.f

end ExtAlgebra

/-- Exactness of the cohomology sequence at `Hⁿ⁺¹(S₁)`. -/
theorem cohomology_exact_one {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) {n : ℕ}
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1))
    (hz : CategoryTheory.Sheaf.H.map S.f (n + 1) z = 0) :
    ∃ x : CategoryTheory.Sheaf.H.{0} S.X₃ n, cohomologyBoundary hS n x = z :=
  @ext_exact_one (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _
    hS n z hz

/-- Exactness of the cohomology sequence at `Hⁿ(S₃)`. -/
theorem cohomology_exact_three {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) {n : ℕ}
    (x : CategoryTheory.Sheaf.H.{0} S.X₃ n) (hx : cohomologyBoundary hS n x = 0) :
    ∃ y : CategoryTheory.Sheaf.H.{0} S.X₂ n, CategoryTheory.Sheaf.H.map S.g n y = x :=
  @ext_exact_three (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _
    hS n x hx

/-- The connecting map kills the image of the quotient arrow. -/
theorem cohomologyBoundary_map_g {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) {n : ℕ}
    (y : CategoryTheory.Sheaf.H.{0} S.X₂ n) :
    cohomologyBoundary hS n (CategoryTheory.Sheaf.H.map S.g n y) = 0 :=
  @ext_g_boundary (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _
    hS n y

/-- The two arrows of a short complex compose to zero on cohomology. -/
theorem cohomologyMap_f_g {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} {n : ℕ}
    (x : CategoryTheory.Sheaf.H.{0} S.X₁ n) :
    CategoryTheory.Sheaf.H.map S.g n (CategoryTheory.Sheaf.H.map S.f n x) = 0 :=
  @ext_f_g (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _ n x

/-- The subobject arrow is injective on `H⁰`. -/
theorem cohomologyMap_f_zero_injective {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) :
    Function.Injective (CategoryTheory.Sheaf.H.map S.f 0) :=
  @ext_zero_injective (TopCat.Sheaf AddCommGrpCat.{0} X) _ _ (IsGrothendieckAbelian.hasExt _) _ _
    hS

/-! ## The interval -/

/-- The interval is contractible. -/
theorem cutInterval_contractible : ContractibleSpace CutInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩

/-- The interval is locally contractible. -/
theorem cutInterval_locallyContractible : LocallyContractibleSpace CutInterval := by
  apply locallyContractible_of_segment (Subtype.val : CutInterval → ℝ)
    Topology.IsEmbedding.subtypeVal
  intro z
  refine ⟨1, one_pos, fun w _ t ht => ⟨⟨(1 - t) • w.val + t • z.val, ?_⟩, rfl⟩⟩
  exact (convex_Icc (0 : ℝ) 1) w.property z.property (by linarith [ht.2]) ht.1 (by ring)

/-- The two endpoints of the interval: `0` and `1`. -/
def cutIntervalEndpoint (i : Fin 2) : CutInterval := if i = 0 then 0 else 1

/-- The endpoints are not interior points. -/
theorem cutIntervalEndpoint_not_mem (i : Fin 2) : cutIntervalEndpoint i ∉ cutIntervalInterior := by
  intro h
  fin_cases i
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2

/-- A point of the interval which is not interior is an endpoint. -/
theorem cutInterval_eq_endpoint {x : CutInterval} (hx : x ∉ cutIntervalInterior) :
    ∃ i, x = cutIntervalEndpoint i := by
  by_cases h0 : (x : ℝ) = 0
  · exact ⟨0, Subtype.ext (by simp [cutIntervalEndpoint, h0])⟩
  · refine ⟨1, Subtype.ext ?_⟩
    have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm h0)
    have hx1 : ¬ (x : ℝ) < 1 := fun h => hx ⟨hx0, h⟩
    rw [show cutIntervalEndpoint 1 = 1 from rfl, Set.Icc.coe_one]
    exact le_antisymm x.2.2 (not_lt.mp hx1)

/-- The boundary sequence of the interval. -/
abbrev intervalSequence (M : AddCommGrpCat.{0}) :=
  closedComplementSequence cutIntervalInterior (cellConstant (TopCat.of CutInterval) M)

/-- The stalks of the endpoint sheaf vanish at interior points. -/
theorem intervalSequence_X₃_stalk (M : AddCommGrpCat.{0}) (x : CutInterval)
    (hx : x ∈ cutIntervalInterior) :
    IsZero ((intervalSequence M).X₃.presheaf.stalk x) :=
  closedComplement_pushforward_stalk_inside cutIntervalInterior
    ((closedComplementRestriction cutIntervalInterior).obj
      (cellConstant (TopCat.of CutInterval) M)) x hx

/-- The endpoint values of a global section of the endpoint sheaf. -/
def intervalEndpointValues (M : AddCommGrpCat.{0}) :
    (intervalSequence M).X₃.obj.obj (op (⊤ : Opens (TopCat.of CutInterval))) →+ (Fin 2 → M) :=
  AddMonoidHom.pi fun i => closedComplementValue cutIntervalInterior M (cutIntervalEndpoint i)
    (cutIntervalEndpoint_not_mem i)

/-- The endpoint values determine a global section of the endpoint sheaf, and take every pair of
values. -/
theorem intervalEndpointValues_bijective (M : AddCommGrpCat.{0}) :
    Function.Bijective (intervalEndpointValues M) := by
  let V := cutIntervalInterior
  let F := cellConstant (TopCat.of CutInterval) M
  have hiso : ∀ i : Fin 2, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
      (cutIntervalEndpoint i)).map (closedComplementUnit V F).hom) := fun i =>
    closedComplementUnit_stalk_outside V F _ (cutIntervalEndpoint_not_mem i)
  have hsupp : ∀ x, x ∉ {x : TopCat.of CutInterval | x ∉ V} →
      IsZero ((intervalSequence M).X₃.presheaf.stalk x) := fun x hx =>
    intervalSequence_X₃_stalk M x (not_not.mp hx)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro t ht
    apply globalSection_eq_zero_of_germ _ hsupp t
    rintro ⟨x, hx⟩
    obtain ⟨i, rfl⟩ := cutInterval_eq_endpoint hx
    have hi : closedComplementValue V M (cutIntervalEndpoint i)
        (cutIntervalEndpoint_not_mem i) t = 0 := congrFun ht i
    have hinj : Function.Injective (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor
        AddCommGrpCat.{0} (cutIntervalEndpoint i)).map (closedComplementUnit V F).hom) (hiso i)) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1
    apply hinj
    apply (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M _).injective
    refine hi.trans ?_
    exact ((congrArg (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M _)
      (map_zero _)).trans (map_zero _)).symm
  · intro a
    have hfin : {x : TopCat.of CutInterval | x ∉ V}.Finite := by
      apply (Set.toFinite ({cutIntervalEndpoint 0, cutIntervalEndpoint 1} : Set CutInterval)).subset
      intro x hx
      obtain ⟨i, rfl⟩ := cutInterval_eq_endpoint hx
      fin_cases i <;> simp
    let c : ∀ x : {x : TopCat.of CutInterval | x ∉ V}, (intervalSequence M).X₃.presheaf.stalk x.val :=
      fun x => (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.val).map
        (closedComplementUnit V F).hom
        ((TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M x.val).symm (if x.val = 0 then a 0 else a 1))
    obtain ⟨t, ht⟩ := exists_globalSection_germ_eq _ hfin hsupp c
    refine ⟨t, funext fun i => ?_⟩
    have hgerm := ht ⟨cutIntervalEndpoint i, cutIntervalEndpoint_not_mem i⟩
    change TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M (cutIntervalEndpoint i)
      (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (cutIntervalEndpoint i)).map (closedComplementUnit V F).hom) (hiso i)
        ((intervalSequence M).X₃.presheaf.germ ⊤ (cutIntervalEndpoint i) True.intro t)) = a i
    have h2 := ConcreteCategory.congr_hom (@IsIso.hom_inv_id _ _ _ _ _ (hiso i))
      ((TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M (cutIntervalEndpoint i)).symm
        (if cutIntervalEndpoint i = 0 then a 0 else a 1))
    refine (congrArg (fun z => TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M (cutIntervalEndpoint i)
      (@inv _ _ _ _ ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0}
        (cutIntervalEndpoint i)).map (closedComplementUnit V F).hom) (hiso i) z)) hgerm).trans ?_
    refine (congrArg (TopCat.ConstantSheaf.stalkEquiv (TopCat.of CutInterval) M (cutIntervalEndpoint i)) h2).trans ?_
    refine (AddEquiv.apply_symm_apply _ _).trans ?_
    fin_cases i
    · simp [cutIntervalEndpoint]
    · have : (1 : CutInterval) ≠ 0 := fun h => by
        have := congrArg Subtype.val h
        simp at this
      simp [cutIntervalEndpoint, this]

/-- The endpoint values as an equivalence. -/
def intervalEndpointEquiv (M : AddCommGrpCat.{0}) :
    (intervalSequence M).X₃.obj.obj (op (⊤ : Opens (TopCat.of CutInterval))) ≃+ (Fin 2 → M) :=
  AddEquiv.ofBijective _ (intervalEndpointValues_bijective M)

/-- The degree-zero class of the endpoint sheaf with prescribed endpoint values. -/
def intervalEndpointClass (M : AddCommGrpCat.{0}) :
    (Fin 2 → M) →+ CategoryTheory.Sheaf.H.{0}
      (closedComplementSequence cutIntervalInterior (cellConstant (TopCat.of CutInterval) M)).X₃ 0 :=
  (CategoryTheory.Sheaf.H.equiv₀ (intervalSequence M).X₃ isTerminalTop).symm.toAddMonoidHom.comp
    (intervalEndpointEquiv M).symm.toAddMonoidHom

/-- A constant section restricts to the constant pair at the endpoints. -/
theorem intervalEndpointValues_unit (M : AddCommGrpCat.{0}) (m : M) :
    intervalEndpointValues M ((closedComplementUnit cutIntervalInterior
      (cellConstant (TopCat.of CutInterval) M)).hom.app (op ⊤)
        ((TopCat.ConstantSheaf.unit (TopCat.of CutInterval) M).app (op ⊤) m)) = fun _ => m :=
  funext fun i => closedComplementValue_unit cutIntervalInterior M (cutIntervalEndpoint i)
    (cutIntervalEndpoint_not_mem i) m

/-- An endpoint class comes from a global class of the constant interval sheaf exactly when its
two endpoint values agree. -/
theorem intervalEndpointClass_mem_range (M : AddCommGrpCat.{0}) (a : Fin 2 → M) :
    (∃ y : CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₂ 0,
      CategoryTheory.Sheaf.H.map (intervalSequence M).g 0 y = intervalEndpointClass M a) ↔
      a 0 = a 1 := by
  let S := intervalSequence M
  have hconn : ConnectedSpace (TopCat.of CutInterval) := inferInstanceAs (ConnectedSpace unitInterval)
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := cellConstant_global_surjective (TopCat.of CutInterval) M
      (CategoryTheory.Sheaf.H.equiv₀ S.X₂ isTerminalTop y)
    have h1 : (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop)
        (CategoryTheory.Sheaf.H.map S.g 0 y) =
        S.g.hom.app (op ⊤) ((TopCat.ConstantSheaf.unit (TopCat.of CutInterval) M).app (op ⊤) m) :=
      (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop S.g y).symm.trans
        (congrArg (S.g.hom.app (op ⊤)) hm.symm)
    have h2 : (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop) (intervalEndpointClass M a) =
        (intervalEndpointEquiv M).symm a :=
      AddEquiv.apply_symm_apply _ _
    have h3 : a = fun _ => m := by
      have := congrArg (intervalEndpointValues M) ((h2.symm.trans (congrArg _ hy.symm)).trans h1)
      exact ((intervalEndpointEquiv M).apply_symm_apply a).symm.trans
        (this.trans (intervalEndpointValues_unit M m))
    rw [h3]
  · intro ha
    refine ⟨(CategoryTheory.Sheaf.H.equiv₀ S.X₂ isTerminalTop).symm
      ((TopCat.ConstantSheaf.unit (TopCat.of CutInterval) M).app (op ⊤) (a 0)), ?_⟩
    refine (CategoryTheory.Sheaf.H.equiv₀_symm_naturality isTerminalTop S.g _).trans ?_
    change (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop).symm _ =
      (CategoryTheory.Sheaf.H.equiv₀ S.X₃ isTerminalTop).symm ((intervalEndpointEquiv M).symm a)
    congr 1
    apply (intervalEndpointEquiv M).injective
    rw [AddEquiv.apply_symm_apply]
    refine (intervalEndpointValues_unit M (a 0)).trans (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact ha

/-- The composite of the endpoint class and the connecting map. -/
def intervalBoundaryMap (M : AddCommGrpCat.{0}) :
    (Fin 2 → M) →+ CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₁ 1 :=
  (cohomologyBoundary (closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)) 0).comp (intervalEndpointClass M)

/-- The endpoint-difference coordinate `(a, b) ↦ b − a`. -/
def intervalDifference (M : AddCommGrpCat.{0}) : (Fin 2 → M) →+ M :=
  Pi.evalAddMonoidHom (fun _ => M) 1 - Pi.evalAddMonoidHom (fun _ => M) 0

/-- The constant interval sheaf has no cohomology in positive degrees. -/
theorem intervalConstant_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₂ (n + 1)) :=
  have := cutInterval_contractible
  TopCat.SingularCochainSheaf.constantSheafCohomology_succ_subsingleton_of_contractible
    (TopCat.of CutInterval) M cutInterval_locallyContractible n

/-- The endpoint sheaf has no cohomology in positive degrees. -/
theorem intervalEndpoint_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : 0 < n) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₃ n) := by
  classical
  apply TopCat.Sheaf.FiniteSupport.cohomology_subsingleton _
    ({cutIntervalEndpoint 0, cutIntervalEndpoint 1} : Finset (TopCat.of CutInterval)) _ n hn
  intro x hx
  apply intervalSequence_X₃_stalk M x
  by_contra hV
  obtain ⟨i, rfl⟩ := cutInterval_eq_endpoint hV
  fin_cases i <;> simp at hx

/-- The connecting map from endpoint values is onto `H¹` of the interior extension. -/
theorem intervalBoundaryMap_surjective (M : AddCommGrpCat.{0}) :
    Function.Surjective (intervalBoundaryMap M) := by
  intro z
  have := intervalConstant_vanishing M 0
  obtain ⟨x, hx⟩ := cohomology_exact_one (closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)) z (Subsingleton.elim _ _)
  refine ⟨intervalEndpointEquiv M ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop) x), ?_⟩
  change cohomologyBoundary _ 0 ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm
    ((intervalEndpointEquiv M).symm (intervalEndpointEquiv M
      ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop) x)))) = z
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  exact hx

/-- The kernel of the connecting map from endpoint values is the diagonal. -/
theorem intervalBoundaryMap_ker (M : AddCommGrpCat.{0}) :
    (intervalBoundaryMap M).ker = (intervalDifference M).ker := by
  let hS := closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)
  ext a
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change cohomologyBoundary hS 0 (intervalEndpointClass M a) = 0 ↔ a 1 - a 0 = 0
  have key := intervalEndpointClass_mem_range M a
  constructor
  · intro h
    exact sub_eq_zero.mpr (key.mp (cohomology_exact_three hS _ h)).symm
  · intro h
    obtain ⟨y, hy⟩ := key.mpr (sub_eq_zero.mp h).symm
    exact (congrArg (cohomologyBoundary hS 0) hy).symm.trans (cohomologyBoundary_map_g hS y)

/-- The endpoint-difference coordinate is onto. -/
theorem intervalDifference_surjective (M : AddCommGrpCat.{0}) :
    Function.Surjective (intervalDifference M) := fun m =>
  ⟨fun i => if i = 1 then m else 0, by simp [intervalDifference]⟩

/-- The first cohomology of the interior extension on the interval, with coordinate given by the
endpoint difference `(a, b) ↦ b − a`. -/
def intervalInteriorCohomology (M : AddCommGrpCat.{0}) :
    CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutIntervalInterior M) 1 ≃+ M :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective _ (intervalBoundaryMap_surjective M)).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq (intervalBoundaryMap_ker M))).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (intervalDifference_surjective M))

/-- The boundary of the endpoint class with values `(a 0, a 1)` has coordinate `a 1 − a 0`. -/
theorem intervalInteriorCohomology_boundary (M : AddCommGrpCat.{0}) (a : Fin 2 → M) :
    intervalInteriorCohomology M
      (cohomologyBoundary (closedComplementSequence_shortExact cutIntervalInterior
        (cellConstant (TopCat.of CutInterval) M)) 0 (intervalEndpointClass M a)) = a 1 - a 0 := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _ (intervalBoundaryMap_surjective M)).symm
      (intervalBoundaryMap M a) = QuotientAddGroup.mk a :=
    (AddEquiv.symm_apply_eq _).mpr rfl
  change (QuotientAddGroup.quotientKerEquivOfSurjective _ (intervalDifference_surjective M))
    ((QuotientAddGroup.quotientAddEquivOfEq (intervalBoundaryMap_ker M))
      ((QuotientAddGroup.quotientKerEquivOfSurjective _ (intervalBoundaryMap_surjective M)).symm
        (intervalBoundaryMap M a))) = a 1 - a 0
  rw [h]
  rfl

/-- The interior extension on the interval has cohomology only in degree one. -/
theorem intervalInterior_vanishing (M : AddCommGrpCat.{0}) (n : ℕ) (hn : n ≠ 1) :
    Subsingleton (CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutIntervalInterior M) n) := by
  let hS := closedComplementSequence_shortExact cutIntervalInterior
    (cellConstant (TopCat.of CutInterval) M)
  rcases n with _ | _ | k
  · constructor
    intro x y
    apply cohomologyMap_f_zero_injective hS
    have hg : Function.Injective (CategoryTheory.Sheaf.H.map (intervalSequence M).g 0) := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have hconn : ConnectedSpace (TopCat.of CutInterval) :=
        inferInstanceAs (ConnectedSpace unitInterval)
      obtain ⟨m, hm⟩ := cellConstant_global_surjective (TopCat.of CutInterval) M
        (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop w)
      have e1 : (intervalSequence M).g.hom.app (op ⊤)
          ((TopCat.ConstantSheaf.unit (TopCat.of CutInterval) M).app (op ⊤) m) = 0 :=
        (congrArg ((intervalSequence M).g.hom.app (op ⊤)) hm).trans
          ((CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop (intervalSequence M).g w).trans
            ((congrArg (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop) hw).trans (map_zero _)))
      have e2 : (fun _ : Fin 2 => m) = 0 :=
        (intervalEndpointValues_unit M m).symm.trans
          ((congrArg (intervalEndpointValues M) e1).trans (map_zero _))
      have hm0 : m = 0 := congrFun e2 0
      apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
      refine hm.symm.trans ((congrArg _ hm0).trans ((map_zero _).trans (map_zero _).symm))
    apply hg
    exact (@cohomologyMap_f_g _ (intervalSequence M) 0 x).trans
      (@cohomologyMap_f_g _ (intervalSequence M) 0 y).symm
  · exact absurd rfl hn
  · constructor
    intro x y
    have hX₂ := intervalConstant_vanishing M (k + 1)
    have hX₃ := intervalEndpoint_vanishing M (k + 1) (Nat.succ_pos k)
    have hz : ∀ z : CategoryTheory.Sheaf.H.{0} (intervalSequence M).X₁ (k + 2), z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := cohomology_exact_one hS z (Subsingleton.elim _ _)
      rw [← hw, Subsingleton.elim w 0, map_zero]
    exact (hz x).trans (hz y).symm

/-- The coefficient map on the endpoint classes. -/
theorem intervalEndpointClass_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N) (a : Fin 2 → M) :
    CategoryTheory.Sheaf.H.map (closedComplementSequenceMap cutIntervalInterior
      (cellConstantMap (TopCat.of CutInterval) f)).τ₃ 0 (intervalEndpointClass M a) =
      intervalEndpointClass N (fun i => f (a i)) := by
  apply (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).injective
  refine (CategoryTheory.Sheaf.H.equiv₀_naturality isTerminalTop _ _).symm.trans ?_
  change _ = (CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop)
    ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm ((intervalEndpointEquiv N).symm
      (fun i => f (a i))))
  rw [AddEquiv.apply_symm_apply]
  apply (intervalEndpointEquiv N).injective
  rw [AddEquiv.apply_symm_apply]
  funext i
  change closedComplementValue cutIntervalInterior N (cutIntervalEndpoint i) (cutIntervalEndpoint_not_mem i) _ = _
  refine (closedComplementValue_natural cutIntervalInterior f _
    (cutIntervalEndpoint_not_mem i) _).trans ?_
  congr 1
  change closedComplementValue cutIntervalInterior M (cutIntervalEndpoint i) (cutIntervalEndpoint_not_mem i)
    ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop)
    ((CategoryTheory.Sheaf.H.equiv₀ _ isTerminalTop).symm ((intervalEndpointEquiv M).symm a))) = a i
  rw [AddEquiv.apply_symm_apply]
  exact congrFun ((intervalEndpointEquiv M).apply_symm_apply a) i

/-- The interval coordinate is natural in the coefficient group. -/
theorem intervalInteriorCohomology_natural {M N : AddCommGrpCat.{0}} (f : M ⟶ N)
    (z : CategoryTheory.Sheaf.H.{0} (cellInteriorExtension cutIntervalInterior M) 1) :
    intervalInteriorCohomology N (CategoryTheory.Sheaf.H.map (cellInteriorMap cutIntervalInterior f) 1 z) =
      f (intervalInteriorCohomology M z) := by
  obtain ⟨a, rfl⟩ := intervalBoundaryMap_surjective M z
  have hnat := cohomologyBoundary_natural
    (closedComplementSequence_shortExact cutIntervalInterior (cellConstant (TopCat.of CutInterval) M))
    (closedComplementSequence_shortExact cutIntervalInterior (cellConstant (TopCat.of CutInterval) N))
    (closedComplementSequenceMap cutIntervalInterior (cellConstantMap (TopCat.of CutInterval) f)) 0
    (intervalEndpointClass M a)
  rw [intervalEndpointClass_natural] at hnat
  change intervalInteriorCohomology N (CategoryTheory.Sheaf.H.map (cellInteriorMap cutIntervalInterior f) 1
    (cohomologyBoundary _ 0 (intervalEndpointClass M a))) = _
  have h1 : CategoryTheory.Sheaf.H.map (cellInteriorMap cutIntervalInterior f) 1
      (cohomologyBoundary _ 0 (intervalEndpointClass M a)) =
      cohomologyBoundary (closedComplementSequence_shortExact cutIntervalInterior
        (cellConstant (TopCat.of CutInterval) N)) 0 (intervalEndpointClass N (fun i => f (a i))) :=
    hnat.symm
  rw [h1, intervalInteriorCohomology_boundary]
  change _ = f (intervalInteriorCohomology M (cohomologyBoundary _ 0 (intervalEndpointClass M a)))
  rw [intervalInteriorCohomology_boundary, map_sub]

end TopCat.Sheaf.OrientedSurface
