/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodFamily
import Lib.Geometry.Complex.PeriodQuotient

/-!
# The holomorphic torus family

For a discrete subgroup `Λ ⊂ V` the translations of `B × V` by `Λ` are holomorphic for the period
structure, so the quotient `B × (V ⧸ Λ)` is a complex manifold (`torusAtlas`) for which the
covering `(b, v) ↦ (b, [v])` is holomorphic (`torus_cover_holomorphic`); the zero section, the
inverse and the fibrewise sum are holomorphic (`torus_operations`). The fibre torus over `b` is the
quotient of the fibre `V` by the translations of `Λ` (`fibreTorusAtlas`, `fibreTorusAtlas_quotient`),
which are holomorphic (`fibre_translation_holomorphic`). Every quotient frame identifies it
biholomorphically with `F ⧸ L_b Λ` (`fibre_uniformization`). For a lattice the projection to `B`
is a proper holomorphic submersion (`torus_projection`) whose fibres are compact connected complex
Lie groups, holomorphically embedded (`torus_fibres`). Across a change of quotient frame the
lattice translations read as the frame change plus the coordinate of the lattice vector
(`lattice_chart_transition`). The marked family collects the holomorphic projection, the
holomorphic constant sections `b ↦ (b, [x])` and the real smooth compatibility of the period
structure with the product structure (`Finite.marked_family`).
-/

noncomputable section
universe u v w uB uE uV uW uF
open Set Function Topology Manifold
open scoped ContDiff ComplexConjugate
set_option autoImplicit false

namespace ComplexGeometry

/-! ### Translation actions and their quotient coverings -/

section
variable {B : Type uB} [TopologicalSpace B]
variable {Y : Type uV} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
variable {X : Type uW} [TopologicalSpace X]

/-- The product of two quotient coverings by translations is the quotient covering by the
translations of the product subgroup. -/
theorem prodMap_isAddQuotientCoveringMap {Y₂ : Type uE} [AddCommGroup Y₂] [TopologicalSpace Y₂]
    [IsTopologicalAddGroup Y₂] {X₂ : Type uF} [TopologicalSpace X₂]
    (H : AddSubgroup Y) (H₂ : AddSubgroup Y₂) {f : Y → X} {f₂ : Y₂ → X₂}
    (hf : IsAddQuotientCoveringMap f H) (hf₂ : IsAddQuotientCoveringMap f₂ H₂) :
    IsAddQuotientCoveringMap (Prod.map f f₂) (H.prod H₂) := by
  have hopen : IsOpenQuotientMap f :=
    ⟨hf.surjective, hf.continuous, hf.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hopen₂ : IsOpenQuotientMap f₂ :=
    ⟨hf₂.surjective, hf₂.continuous, hf₂.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hvadd : ∀ (g : H) (y : Y), g +ᵥ y = (g : Y) + y := fun _ _ => rfl
  have hvadd₂ : ∀ (g : H₂) (y : Y₂), g +ᵥ y = (g : Y₂) + y := fun _ _ => rfl
  have hvaddp : ∀ (g : H.prod H₂) (y : Y × Y₂), g +ᵥ y = (g : Y × Y₂) + y := fun _ _ => rfl
  refine
    { toIsQuotientMap := (hopen.prodMap hopen₂).isQuotientMap
      continuous_const_vadd := fun g => continuous_const.add continuous_id
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (Prod.ext_iff.1 h).1
      obtain ⟨g₂, hg₂⟩ := hf₂.apply_eq_iff_mem_orbit.1 (Prod.ext_iff.1 h).2
      have hg : g +ᵥ e₂.1 = e₁.1 := hg
      have hg₂ : g₂ +ᵥ e₂.2 = e₁.2 := hg₂
      refine ⟨⟨((g : Y), (g₂ : Y₂)), AddSubgroup.mem_prod.2 ⟨g.2, g₂.2⟩⟩, ?_⟩
      show _ +ᵥ e₂ = e₁
      rw [hvaddp]
      refine Prod.ext ?_ ?_
      · rw [← hg, hvadd]; rfl
      · rw [← hg₂, hvadd₂]; rfl
    · rintro ⟨g, rfl⟩
      show Prod.map f f₂ (g +ᵥ e₂) = _
      rw [hvaddp]
      refine Prod.ext ?_ ?_
      · show f ((g : Y × Y₂).1 + e₂.1) = f e₂.1
        rw [← hvadd ⟨(g : Y × Y₂).1, (AddSubgroup.mem_prod.1 g.2).1⟩, hf.map_vadd]
      · show f₂ ((g : Y × Y₂).2 + e₂.2) = f₂ e₂.2
        rw [← hvadd₂ ⟨(g : Y × Y₂).2, (AddSubgroup.mem_prod.1 g.2).2⟩, hf₂.map_vadd]
  · intro e
    obtain ⟨U, hU, hdisj⟩ := hf.disjoint e.1
    obtain ⟨U₂, hU₂, hdisj₂⟩ := hf₂.disjoint e.2
    refine ⟨U ×ˢ U₂, prod_mem_nhds hU hU₂, ?_⟩
    rintro g ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    have hgx : g +ᵥ x ∈ U ×ˢ U₂ := hgx
    rw [hvaddp] at hgx
    have h := hdisj ⟨(g : Y × Y₂).1, (AddSubgroup.mem_prod.1 g.2).1⟩
      ⟨_, ⟨x.1, hx.1, rfl⟩, hgx.1⟩
    have h₂ := hdisj₂ ⟨(g : Y × Y₂).2, (AddSubgroup.mem_prod.1 g.2).2⟩
      ⟨_, ⟨x.2, hx.2, rfl⟩, hgx.2⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val h₂))

end

/-! ### Lattices -/

section
variable {B : Type uB} [TopologicalSpace B]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The quotient map of a discrete subgroup is a quotient covering by its translations. -/
theorem mkQ_isAddQuotientCoveringMap (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    IsAddQuotientCoveringMap (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup := by
  have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
  exact AddSubgroup.isAddQuotientCoveringMap_of_comm Λ.toAddSubgroup DiscreteTopology.isDiscrete

/-- The covering `B × V → B × (V ⧸ Λ)` of a discrete subgroup. -/
theorem lattice_isQuotientCoveringMap (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    letI := fibreTranslation (B := B) Λ.toAddSubgroup
    IsQuotientCoveringMap (fun p : B × V => (p.1, Λ.mkQ p.2))
      (Multiplicative Λ.toAddSubgroup) :=
  fibre_isQuotientCoveringMap _ (mkQ_isAddQuotientCoveringMap Λ)

/-- The covering `B × (V × V) → B × ((V ⧸ Λ) × (V ⧸ Λ))` of a discrete subgroup. -/
theorem latticePair_isQuotientCoveringMap (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
    IsQuotientCoveringMap (fun p : B × (V × V) => (p.1, (Λ.mkQ p.2.1, Λ.mkQ p.2.2)))
      (Multiplicative (Λ.toAddSubgroup.prod Λ.toAddSubgroup)) :=
  fibre_isQuotientCoveringMap (f := Prod.map Λ.mkQ Λ.mkQ) _
    (prodMap_isAddQuotientCoveringMap _ _ (mkQ_isAddQuotientCoveringMap Λ)
      (mkQ_isAddQuotientCoveringMap Λ))

end

/-! ### The doubled period family -/

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The real form `V × V ⊂ W × W` of a real form `V ⊂ W`. -/
def RealForm.pair (R : RealForm V W) : RealForm (V × V) (W × W) where
  embed := R.embed.prodMap R.embed
  re := R.re.prodMap R.re
  im := R.im.prodMap R.im
  re_embed v := Prod.ext (R.re_embed v.1) (R.re_embed v.2)
  im_embed v := Prod.ext (R.im_embed v.1) (R.im_embed v.2)
  re_I_embed v := Prod.ext (R.re_I_embed v.1) (R.re_I_embed v.2)
  im_I_embed v := Prod.ext (R.im_I_embed v.1) (R.im_I_embed v.2)
  decompose w := Prod.ext (R.decompose w.1) (R.decompose w.2)

theorem conjugate_pair (R : RealForm V W) (p : Submodule ℂ W) :
    conjugate R.pair (p.prod p) = (conjugate R p).prod (conjugate R p) := by
  ext w
  exact Iff.rfl

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

omit fdE fdV fdW fdF in
/-- The doubled family of a holomorphic family of maps is holomorphic. -/
theorem holOn_prodMap {X₁ : Type u} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    {X₂ : Type v} [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] {M : B → (X₁ →L[ℂ] X₂)}
    {U : Set B} (hM : HolOn a.charts (inferInstance : ChartedSpace (X₁ →L[ℂ] X₂) (X₁ →L[ℂ] X₂)) M U) :
    HolOn a.charts (inferInstance : ChartedSpace (X₁ × X₁ →L[ℂ] X₂ × X₂) (X₁ × X₁ →L[ℂ] X₂ × X₂))
      (fun z => (M z).prodMap (M z)) U := by
  let _i := a.charts
  have hM' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, X₁ →L[ℂ] X₂) 1 M U := hM
  exact (ContinuousLinearMap.prodMapL ℂ X₁ X₂ X₁ X₂).contDiff.contMDiff.comp_contMDiffOn
    (hM'.prodMk_space hM')

/-- The doubled period family `b ↦ P_b × P_b` in `W × W`. -/
def HolomorphicPeriodFamily.pair {B : Type uB} [TopologicalSpace B]
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R) :
    HolomorphicPeriodFamily (F × F) a R.pair where
  plane b := (P.plane b).prod (P.plane b)
  transverse b := by
    rw [conjugate_pair]
    refine isCompl_iff.2 ⟨disjoint_iff.2 ?_, codisjoint_iff.2 ?_⟩
    · rw [Submodule.prod_inf_prod, (P.transverse b).inf_eq_bot, Submodule.prod_bot]
    · rw [Submodule.prod_sup_prod, (P.transverse b).sup_eq_top, Submodule.prod_top]
  rank b := by
    have hι : Function.Injective ((P.plane b).subtype.prodMap (P.plane b).subtype) := by
      rw [LinearMap.coe_prodMap]
      exact (P.plane b).injective_subtype.prodMap (P.plane b).injective_subtype
    have hr : LinearMap.range ((P.plane b).subtype.prodMap (P.plane b).subtype) =
        (P.plane b).prod (P.plane b) := by
      rw [LinearMap.range_prodMap, Submodule.range_subtype]
    rw [← hr, LinearMap.finrank_range_of_inj hι, Module.finrank_prod, Module.finrank_prod,
      P.rank b]
  localQuotient b := by
    obtain ⟨U, hbU, L, hL, hLU⟩ := P.localQuotient b
    refine ⟨U, hbU, fun z => (L z).prodMap (L z), holOn_prodMap hL, fun z hz =>
      ⟨(hLU z hz).1.prodMap (hLU z hz).1, ?_⟩⟩
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.ker_prodMap, (hLU z hz).2]

/-- The diagonal quotient frame `L_b × L_b` of the doubled family. -/
def QuotientFrame.pair (Q : QuotientFrame P) : QuotientFrame P.pair where
  domain := Q.domain
  matrix b := (Q.matrix b).prodMap (Q.matrix b)
  holomorphic := holOn_prodMap Q.holomorphic
  surjective b hb := (Q.surjective b hb).prodMap (Q.surjective b hb)
  kernel b hb := by
    rw [ContinuousLinearMap.coe_prodMap, LinearMap.ker_prodMap, Q.kernel b hb]
    rfl

end

/-! ### Chart representations in maximal-atlas charts -/

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
variable {M : Type w} [TopologicalSpace M] [ChartedSpace X M]
variable {N : Type uB} [TopologicalSpace N] [ChartedSpace Y N]

/-- A map continuous at `x` whose representation in two maximal-atlas charts around `x` and its
image is holomorphic at the image of `x` is holomorphic at `x`. -/
theorem contMDiffAt_hol_of_charts [IsManifold 𝓘(ℂ, X) 1 M] [IsManifold 𝓘(ℂ, Y) 1 N]
    {f : M → N} {x : M} {e : OpenPartialHomeomorph M X} {e' : OpenPartialHomeomorph N Y}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, X) 1 M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, Y) 1 N)
    (hx : x ∈ e.source) (hfx : f x ∈ e'.source) (hc : ContinuousAt f x)
    (h : ContDiffAt ℂ 1 (e' ∘ f ∘ e.symm) (e x)) : ContMDiffAt 𝓘(ℂ, X) 𝓘(ℂ, Y) 1 f x := by
  rw [contMDiffAt_iff_of_mem_maximalAtlas he he' hx hfx]
  refine ⟨hc, ?_⟩
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq] using h

end

/-! ### Linear operations on the period structure -/

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF

/-- Fibrewise negation `(b, v) ↦ (b, -v)` is holomorphic for the period structure. -/
theorem negation_hol :
    Hol (vectorAtlas P).charts (vectorAtlas P).charts (fun p : B × V => (p.1, -p.2)) := by
  let _c := (vectorAtlas P).charts
  intro p
  refine ComplexManifold.contMDiffAt_of_chartRep (continuousAt_fst.prodMk continuousAt_snd.neg) ?_
  set e := baseChartAt P p.1
  set Q := frameAt P p.1
  have hU : IsOpen (e.target ×ˢ (univ : Set F)) := e.open_target.prod isOpen_univ
  have hmem : chartAt (E × F) p p ∈ e.target ×ˢ (univ : Set F) :=
    ⟨e.map_source (mem_baseChartAt_source P p.1), trivial⟩
  have hrep : ContDiffAt ℂ 1 (fun q : E × F => (q.1, -q.2)) (chartAt (E × F) p p) :=
    contDiffAt_fst.prodMk contDiffAt_snd.neg
  refine hrep.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hmem] with q hq
  have hq₁ : q.1 ∈ e.target := hq.1
  have hb : e.symm q.1 ∈ Q.domain := baseChartAt_source_subset P p.1 (e.map_target hq₁)
  show periodChart P Q e (baseChartAt_source_subset P p.1)
      (((periodChart P Q e (baseChartAt_source_subset P p.1)).symm q).1,
        -((periodChart P Q e (baseChartAt_source_subset P p.1)).symm q).2) = _
  rw [show q = (q.1, q.2) from rfl, periodChart_symm_apply P Q e _ q.1 hq₁ q.2, periodChart_apply,
    e.right_inv hq₁, map_neg, map_neg, ← frameRealEquiv_apply P Q _ hb,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The fibrewise sum `(b, (v, w)) ↦ (b, v + w)` is holomorphic from the doubled period
structure to the period structure. -/
theorem sum_hol :
    Hol (vectorAtlas P.pair).charts (vectorAtlas P).charts
      (fun p : B × (V × V) => (p.1, p.2.1 + p.2.2)) := by
  intro p
  let _i := a.charts
  have _j := a.manifold
  let _c₂ := (vectorAtlas P.pair).charts
  have _j₂ := (vectorAtlas P.pair).manifold
  let _c := (vectorAtlas P).charts
  have _jc := (vectorAtlas P).manifold
  set e := baseChartAt P p.1
  set Q := frameAt P p.1
  have he : e.source ⊆ Q.pair.domain := baseChartAt_source_subset P p.1
  have hm₂ := periodChart_mem_maximalAtlas P.pair Q.pair e he (baseChartAt_mem_maximalAtlas P p.1)
  have hm := periodChart_mem_maximalAtlas P Q e (baseChartAt_source_subset P p.1)
    (baseChartAt_mem_maximalAtlas P p.1)
  have hp : p ∈ (periodChart P.pair Q.pair e he).source := ⟨mem_baseChartAt_source P p.1, trivial⟩
  refine contMDiffAt_hol_of_charts hm₂ hm hp ⟨mem_baseChartAt_source P p.1, trivial⟩
    (continuousAt_fst.prodMk (continuousAt_snd.fst.add continuousAt_snd.snd)) ?_
  have hU : IsOpen (e.target ×ˢ (univ : Set (F × F))) := e.open_target.prod isOpen_univ
  have hmem : periodChart P.pair Q.pair e he p ∈ e.target ×ˢ (univ : Set (F × F)) :=
    ⟨e.map_source (mem_baseChartAt_source P p.1), trivial⟩
  have hrep : ContDiffAt ℂ 1 (fun q : E × (F × F) => (q.1, q.2.1 + q.2.2))
      (periodChart P.pair Q.pair e he p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.add contDiffAt_snd.snd)
  refine hrep.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hmem] with q hq
  have hq₁ : q.1 ∈ e.target := hq.1
  have hb : e.symm q.1 ∈ Q.domain := baseChartAt_source_subset P p.1 (e.map_target hq₁)
  have hinv := (frameRealEquiv_apply P.pair Q.pair (e.symm q.1) hb _).symm.trans
    ((frameRealEquiv P.pair Q.pair (e.symm q.1) hb).apply_symm_apply q.2)
  show periodChart P Q e (baseChartAt_source_subset P p.1)
      (((periodChart P.pair Q.pair e he).symm q).1,
        ((periodChart P.pair Q.pair e he).symm q).2.1 +
          ((periodChart P.pair Q.pair e he).symm q).2.2) = _
  rw [show q = (q.1, q.2) from rfl, periodChart_symm_apply P.pair Q.pair e he q.1 hq₁ q.2,
    periodChart_apply, e.right_inv hq₁, map_add, map_add]
  refine Prod.ext rfl ?_
  show Q.matrix (e.symm q.1) (R.embed _) + Q.matrix (e.symm q.1) (R.embed _) = q.2.1 + q.2.2
  rw [← congrArg Prod.fst hinv, ← congrArg Prod.snd hinv]
  rfl

end

/-! ### The torus family -/

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ]
include fdE fdV fdW fdF

/-- The complex structure on `B × (V ⧸ Λ)`: the quotient of the period structure on `B × V` by
the translations of `Λ`. -/
def torusAtlas (P : HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V)
    [DiscreteTopology Λ] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas (E × F) (B × (V ⧸ Λ)) :=
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  quotientAtlas (vectorAtlas P) (lattice_isQuotientCoveringMap Λ)
    fun g => (constant_translation P _).1

/-- The complex structure on the fibre square `B × ((V ⧸ Λ) × (V ⧸ Λ))`: the quotient of the
doubled period structure by the translations of `Λ × Λ`. -/
def torusPairAtlas (P : HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V)
    [DiscreteTopology Λ] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas (E × (F × F)) (B × ((V ⧸ Λ) × (V ⧸ Λ))) :=
  letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
  quotientAtlas (vectorAtlas P.pair) (latticePair_isQuotientCoveringMap Λ)
    fun g => (constant_translation P.pair _).1

/-- Translations of the fibre `V` over `b` are holomorphic for its complex structure: in the
fibre chart they are translations of `F`. -/
theorem fibre_translation_holomorphic (b : B) (t : V) :
    Hol (fibreAtlas P b).charts (fibreAtlas P b).charts (fun x => t + x) := by
  let χ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  intro x
  refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts V _
    (fibreAtlas P b).charts 1 (fun x => t + x) x (continuous_const.add continuous_id).continuousAt ?_
  have heq : ((@chartAt F _ V _ (fibreAtlas P b).charts (t + x)) ∘ (fun x => t + x) ∘
      (@chartAt F _ V _ (fibreAtlas P b).charts x).symm) = fun w => χ t + w := by
    funext w
    show χ (t + χ.symm w) = χ t + w
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq]
  exact (contDiff_const.add contDiff_id).contDiffAt

/-- The complex structure on the fibre torus `V ⧸ Λ` over `b`: the quotient of the fibre `V` by
the translations of `Λ`. -/
def fibreTorusAtlas (P : HolomorphicPeriodFamily F a R) (Λ : Submodule ℤ V)
    [DiscreteTopology Λ] (b : B) [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] : Atlas F (V ⧸ Λ) :=
  quotientAtlas (fibreAtlas P b)
    (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup (mkQ_isAddQuotientCoveringMap Λ))
    (fun g : Multiplicative Λ.toAddSubgroup => fibre_translation_holomorphic P b (Multiplicative.toAdd g).val)

/-- The charts of the fibre torus are the covering-quotient charts of the fibre. -/
theorem fibreTorusAtlas_quotient (b : B) :
    (fibreTorusAtlas P Λ b).charts =
      (letI := (fibreAtlas P b).charts
       CoveringQuotient.chartedSpace (E := F)
         (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup (mkQ_isAddQuotientCoveringMap Λ))) := rfl

/-- The quotient map of the fibre onto the fibre torus is holomorphic. -/
theorem fibreTorus_cover_holomorphic (b : B) :
    Hol (fibreAtlas P b).charts (fibreTorusAtlas P Λ b).charts (Λ.mkQ : V → V ⧸ Λ) :=
  (quotient_locally_biholomorphic (fibreAtlas P b)
    (IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup
      (mkQ_isAddQuotientCoveringMap Λ))
    (fun g : Multiplicative Λ.toAddSubgroup =>
      fibre_translation_holomorphic P b (Multiplicative.toAdd g).val)).1

/-- The covering `(b, v) ↦ (b, [v])` is holomorphic. -/
theorem torus_cover_holomorphic : Hol (vectorAtlas P).charts (torusAtlas P Λ).charts
    (fun p : B × V => (p.1,Λ.mkQ p.2)) := by
  letI := fibreTranslation (B := B) Λ.toAddSubgroup
  exact (quotient_locally_biholomorphic (vectorAtlas P) (lattice_isQuotientCoveringMap Λ)
    fun g => (constant_translation P _).1).1

/-- The zero section, the fibrewise inverse and the fibrewise sum of the torus family are
holomorphic. -/
theorem torus_operations :
    Hol a.charts (torusAtlas P Λ).charts (fun b => (b,0)) ∧
    Hol (torusAtlas P Λ).charts (torusAtlas P Λ).charts (fun p : B × (V ⧸ Λ) => (p.1,-p.2)) ∧
    Hol (torusPairAtlas P Λ).charts (torusAtlas P Λ).charts
      (fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1,p.2.1+p.2.2)) := by
  have hcov := torus_cover_holomorphic P Λ
  refine ⟨?_, ?_, ?_⟩
  · have h₀ := (vector_sections_fibres P).1 0
    let _i := a.charts
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun b : B => (b, (0 : V)))) := hcov.comp h₀
    show ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E × F) 1 (fun b : B => ((b, 0) : B × (V ⧸ Λ)))
    convert h using 1
    funext b
    simp
  · letI := fibreTranslation (B := B) Λ.toAddSubgroup
    refine (quotient_hol_iff (vectorAtlas P) (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P _).1) (torusAtlas P Λ) _).2 ?_
    have hn := negation_hol P
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have h : ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun p : B × V => (p.1, -p.2))) := hcov.comp hn
    show ContMDiff 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) 1
      ((fun p : B × (V ⧸ Λ) => (p.1, -p.2)) ∘ fun p : B × V => (p.1, Λ.mkQ p.2))
    convert h using 1
    funext p
    simp
  · letI := fibreTranslation (B := B) (Λ.toAddSubgroup.prod Λ.toAddSubgroup)
    refine (quotient_hol_iff (vectorAtlas P.pair) (latticePair_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P.pair _).1) (torusAtlas P Λ) _).2 ?_
    have hs := sum_hol P
    let _c₂ := (vectorAtlas P.pair).charts
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have h : ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘
          (fun p : B × (V × V) => (p.1, p.2.1 + p.2.2))) := hcov.comp hs
    show ContMDiff 𝓘(ℂ, E × (F × F)) 𝓘(ℂ, E × F) 1
      ((fun p : B × ((V ⧸ Λ) × (V ⧸ Λ)) => (p.1, p.2.1 + p.2.2)) ∘
        fun p : B × (V × V) => (p.1, (Λ.mkQ p.2.1, Λ.mkQ p.2.2)))
    convert h using 1
    funext p
    simp

/-- Translating by a lattice vector, read in two quotient frames: the frame change plus the
coordinate of the lattice vector. -/
theorem lattice_chart_transition (Q Q' : QuotientFrame P) (b : B)
    (hb : b ∈ (Q.domain : Set B) ∩ Q'.domain) (x : V) (ell : Λ) :
    Q'.matrix b (R.embed (x+ell.val)) =
      frameChange P Q Q' b hb (Q.matrix b (R.embed x)) + Q'.matrix b (R.embed ell.val) := by
  rw [map_add, map_add, frameChange_apply]

end

section
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quotient of a real vector space by a lattice is compact. -/
theorem lattice_compactSpace (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    CompactSpace (V ⧸ Λ) := by
  refine ⟨?_⟩
  rw [← (Submodule.mkQ_surjective Λ).range_eq]
  refine IsZLattice.isCompact_range_of_periodic Λ Λ.mkQ (Submodule.continuous_mkQ Λ) ?_
  intro z w hw
  rw [map_add, show Λ.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero Λ).2 hw, add_zero]

end

section

/-- Two points of `B × V` are related when they lie over the same base point and differ by an
element of `Λ`. -/
def latticeOrbitRel {B : Type uB} {V : Type uV} [AddCommGroup V]
    (Λ : Submodule ℤ V) : Setoid (B × V) where
  r p q := p.1 = q.1 ∧ p.2-q.2 ∈ Λ
  iseqv := by
    refine ⟨fun p => ⟨rfl, by rw [sub_self]; exact Λ.zero_mem⟩, fun h => ⟨h.1.symm, ?_⟩,
      fun h h' => ⟨h.1.trans h'.1, ?_⟩⟩
    · rw [← neg_sub]; exact Λ.neg_mem h.2
    · rw [← sub_add_sub_cancel]; exact Λ.add_mem h.2 h'.2

/-- The quotient of `B × V` by fibrewise translations of `Λ` is `B × (V ⧸ Λ)`. -/
def latticeOrbitHomeomorph {B : Type uB} [TopologicalSpace B]
    {V : Type uV} [NormedAddCommGroup V] (Λ : Submodule ℤ V) :
    Quotient (latticeOrbitRel (B := B) Λ) ≃ₜ (B × (V ⧸ Λ)) where
  toFun := Quotient.lift (fun p : B × V => (p.1, Λ.mkQ p.2))
    fun p q h => Prod.ext h.1 ((Submodule.Quotient.eq Λ).2 h.2)
  invFun y := Quotient.mk _ (y.1, Function.surjInv (Submodule.mkQ_surjective Λ) y.2)
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      refine Quotient.sound ⟨rfl, (Submodule.Quotient.eq Λ).1 ?_⟩
      exact Function.surjInv_eq (Submodule.mkQ_surjective Λ) (Λ.mkQ p.2)
  right_inv := by
    intro y
    exact Prod.ext rfl (Function.surjInv_eq (Submodule.mkQ_surjective Λ) y.2)
  continuous_toFun := Continuous.quotient_lift
    (continuous_fst.prodMk ((Submodule.continuous_mkQ Λ).comp continuous_snd)) _
  continuous_invFun := by
    refine (IsOpenQuotientMap.id.prodMap (Submodule.isOpenQuotientMap_mkQ Λ)).isQuotientMap.continuous_iff.2 ?_
    have h : (fun y : B × (V ⧸ Λ) =>
        (Quotient.mk _ (y.1, Function.surjInv (Submodule.mkQ_surjective Λ) y.2) :
          Quotient (latticeOrbitRel (B := B) Λ))) ∘ Prod.map id Λ.mkQ =
        Quotient.mk _ := by
      funext p
      refine Quotient.sound ⟨rfl, (Submodule.Quotient.eq Λ).1 ?_⟩
      exact Function.surjInv_eq (Submodule.mkQ_surjective Λ) (Λ.mkQ p.2)
    rw [h]
    exact continuous_quotient_mk'

theorem latticeOrbitHomeomorph_mk {B : Type uB} [TopologicalSpace B]
    {V : Type uV} [NormedAddCommGroup V] (Λ : Submodule ℤ V) (b : B) (v : V) :
    latticeOrbitHomeomorph Λ (Quotient.mk _ (b,v)) = (b,Λ.mkQ v) := rfl

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
include fdE fdV fdW fdF
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ]

/-- The lattice `L_b Λ ⊂ F` of a quotient frame at a point. -/
def frameLattice (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) : Submodule ℤ F :=
  Λ.map ((frameRealEquiv P Q b hb).toLinearEquiv.restrictScalars ℤ).toLinearMap

/-- The lattice of a quotient frame is discrete: it is the image of `Λ` under a real-linear
homeomorphism. -/
theorem frameLattice_discrete (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) :
    DiscreteTopology (frameLattice P Λ Q b hb) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun k : frameLattice P Λ Q b hb => (⟨(frameRealEquiv P Q b hb).symm k, ?_⟩ : Λ)) ?_ ?_
  · obtain ⟨l, hl, hk⟩ := k.2
    rw [← hk]
    simpa using hl
  · exact ((frameRealEquiv P Q b hb).symm.continuous.comp continuous_subtype_val).subtype_mk _
  · intro k k' h
    exact Subtype.ext ((frameRealEquiv P Q b hb).symm.injective (congrArg Subtype.val h))

end

section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W}

/-- The planes of the doubled family are the squares of the planes. -/
theorem HolomorphicPeriodFamily.pair_plane (P : HolomorphicPeriodFamily F a R) (b : B) :
    P.pair.plane b = (P.plane b).prod (P.plane b) := rfl

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF

/-- Every quotient frame identifies the fibre torus biholomorphically with `F ⧸ L_b Λ`: the
real isomorphism `χ = L_b` descends to the quotients, and it and its inverse are holomorphic
because their lifts `χ` and `χ⁻¹` are (in the fibre chart `χ` reads as a frame change). -/
theorem fibre_uniformization (Q : QuotientFrame P) (b : B) (hb : b ∈ Q.domain) :
    letI := frameLattice_discrete P Λ Q b hb
    ∃ e : (V ⧸ Λ) ≃ₜ (F ⧸ frameLattice P Λ Q b hb),
      Bihol (fibreTorusAtlas P Λ b).charts (DiscreteQuotient.chartedSpace (frameLattice P Λ Q b hb)) e ∧
      ∀ x, e (Λ.mkQ x) = (frameLattice P Λ Q b hb).mkQ (Q.matrix b (R.embed x)) := by
  letI := frameLattice_discrete P Λ Q b hb
  let χ₀ := frameRealEquiv P (frameAt P b) b (mem_frameAt_domain P b)
  let χ := frameRealEquiv P Q b hb
  let K := frameLattice P Λ Q b hb
  -- the quotient equivalence induced by `χ`
  let ε : (V ⧸ Λ) ≃ₗ[ℤ] (F ⧸ K) :=
    Submodule.Quotient.equiv Λ K (χ.toLinearEquiv.restrictScalars ℤ) rfl
  let e : (V ⧸ Λ) ≃ₜ (F ⧸ K) :=
    { toEquiv := ε.toEquiv
      continuous_toFun := by
        refine (Submodule.isQuotientMap_mkQ Λ).continuous_iff.2 ?_
        exact (Submodule.continuous_mkQ K).comp χ.continuous
      continuous_invFun := by
        refine (Submodule.isQuotientMap_mkQ K).continuous_iff.2 ?_
        exact (Submodule.continuous_mkQ Λ).comp χ.symm.continuous }
  have he : ∀ x, e (Λ.mkQ x) = K.mkQ (χ x) := fun x => rfl
  have hes : ∀ w, e.symm (K.mkQ w) = Λ.mkQ (χ.symm w) := fun w => by
    rw [Homeomorph.symm_apply_eq, he, ContinuousLinearEquiv.apply_symm_apply]
  -- in the fibre chart `χ₀`, the map `χ` is the frame change
  let C := frameChange P (frameAt P b) Q b ⟨mem_frameAt_domain P b, hb⟩
  have hC : ∀ w, χ (χ₀.symm w) = C w := by
    intro w
    have h₁ := χ₀.apply_symm_apply w
    have h₂ : χ₀ (χ₀.symm w) = (frameAt P b).matrix b (R.embed (χ₀.symm w)) :=
      frameRealEquiv_apply P (frameAt P b) b (mem_frameAt_domain P b) _
    have h₃ : χ (χ₀.symm w) = Q.matrix b (R.embed (χ₀.symm w)) :=
      frameRealEquiv_apply P Q b hb _
    rw [h₃, ← frameChange_apply P (frameAt P b) Q b ⟨mem_frameAt_domain P b, hb⟩, ← h₂, h₁]
  have hCs : ∀ w, χ₀ (χ.symm w) = C.symm w := by
    intro w
    rw [ContinuousLinearEquiv.eq_symm_apply, ← hC, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hχ : Hol (fibreAtlas P b).charts (chartedSpaceSelf F) χ := by
    intro x
    refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ V _ (fibreAtlas P b).charts F _
      (chartedSpaceSelf F) 1 χ x χ.continuous.continuousAt ?_
    have heq : ((@chartAt F _ F _ (chartedSpaceSelf F) (χ x)) ∘ χ ∘
        (@chartAt F _ V _ (fibreAtlas P b).charts x).symm) = C := by
      funext w
      exact hC w
    rw [heq]
    exact C.contDiff.contDiffAt
  have hχs : Hol (chartedSpaceSelf F) (fibreAtlas P b).charts χ.symm := by
    intro y
    refine @ComplexManifold.contMDiffAt_of_chartRep F _ _ F _ _ F _ (chartedSpaceSelf F) V _
      (fibreAtlas P b).charts 1 χ.symm y χ.symm.continuous.continuousAt ?_
    have heq : ((@chartAt F _ V _ (fibreAtlas P b).charts (χ.symm y)) ∘ χ.symm ∘
        (@chartAt F _ F _ (chartedSpaceSelf F) y).symm) = C.symm := by
      funext w
      exact hCs w
    rw [heq]
    exact C.symm.contDiff.contDiffAt
  have hq := IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup
    (mkQ_isAddQuotientCoveringMap Λ)
  have hG := fun g : Multiplicative Λ.toAddSubgroup =>
    fibre_translation_holomorphic P b (Multiplicative.toAdd g).val
  let dq : Atlas F (F ⧸ K) := ⟨DiscreteQuotient.chartedSpace K, inferInstance⟩
  refine ⟨e, ⟨?_, ?_⟩, fun x => ?_⟩
  · refine (quotient_hol_iff (fibreAtlas P b) hq hG dq e).2 ?_
    let _f := (fibreAtlas P b).charts
    have h₁ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (K.mkQ ∘ χ) :=
      (DiscreteQuotient.contMDiff_mkQ K 1).comp (hχ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 χ)
    show ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 (e ∘ Λ.mkQ)
    convert h₁ using 1
    funext x
    exact he x
  · let _t := (fibreTorusAtlas P Λ b).charts
    refine DiscreteQuotient.contMDiff_of_comp_mkQ K 𝓘(ℂ, F) 1 ?_
    have h₁ : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 ((Λ.mkQ : V → V ⧸ Λ) ∘ χ.symm) := by
      let _f := (fibreAtlas P b).charts
      exact (fibreTorus_cover_holomorphic P Λ b : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 _).comp
        (hχs : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 χ.symm)
    convert h₁ using 1
    funext w
    exact hes w
  · show K.mkQ (χ x) = _
    rw [frameRealEquiv_apply]

end

section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [fdE : FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [fdV : FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [fdW : FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [fdF : FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
include fdE fdV fdW fdF

/-- The projection of the torus family to the base is a proper holomorphic submersion. -/
theorem torus_projection : Hol (torusAtlas P Λ).charts a.charts Prod.fst ∧
    Submersive (torusAtlas P Λ).charts a.charts Prod.fst ∧
    IsProperMap (Prod.fst : B × (V ⧸ Λ) → B) := by
  have _ := lattice_compactSpace Λ
  refine ⟨?_, ?_, isProperMap_fst_of_compactSpace⟩
  · letI := fibreTranslation (B := B) Λ.toAddSubgroup
    exact (quotient_hol_iff (vectorAtlas P) (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P _).1) a Prod.fst).2 (vector_projection P).1
  · letI := fibreTranslation (B := B) Λ.toAddSubgroup
    have hq := lattice_isQuotientCoveringMap (B := B) Λ
    let _i := a.charts
    have _j := a.manifold
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    have _jt := (torusAtlas P Λ).manifold
    refine ⟨ULift.{uE} F, inferInstance, inferInstance, fun y => ?_⟩
    set r := CoveringQuotient.representative hq y
    have hr : (r.1, Λ.mkQ r.2) = y := CoveringQuotient.project_representative hq y
    have hr₁ : r.1 = y.1 := congrArg Prod.fst hr
    have hchart : chartAt (E × F) y = (CoveringQuotient.localInverse hq r).trans
        (periodChart P (frameAt P r.1) (baseChartAt P r.1) (baseChartAt_source_subset P _)) := rfl
    refine Manifold.IsSubmersionAtOfComplement.mk_of_charts
      (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℂ E)
        (ContinuousLinearEquiv.ulift (R₁ := ℂ) (M₁ := F)).symm)
      (chartAt (E × F) y) (chartAt E r.1) (mem_chart_source _ y) (by rw [hr₁]; exact mem_chart_source E y.1)
      (StructureGroupoid.chart_mem_maximalAtlas _ y)
      (StructureGroupoid.chart_mem_maximalAtlas _ r.1) (fun y' hy' => ?_) ?_
    · rw [hchart, OpenPartialHomeomorph.trans_source] at hy'
      have h₁ : (CoveringQuotient.localInverse hq r y').1 ∈ (baseChartAt P r.1).source := hy'.2.1
      have h₂ : y'.1 = (CoveringQuotient.localInverse hq r y').1 :=
        (congrArg Prod.fst (CoveringQuotient.project_localInverse hq r hy'.1)).symm
      have h₃ : ((chartAt E r.1).restr ((frameAt P r.1).domain : Set B)).source ⊆
          (chartAt E r.1).source := by
        rw [OpenPartialHomeomorph.restr_source]
        exact inter_subset_left
      show y'.1 ∈ (chartAt E r.1).source
      rw [h₂]
      exact h₃ h₁
    · intro z hz
      simp only [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe_symm,
        modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] at hz
      simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Function.comp_apply]
      rw [hchart, OpenPartialHomeomorph.trans_target] at hz
      have hz₁ : z.1 ∈ ((chartAt E r.1).restr ((frameAt P r.1).domain : Set B)).target := hz.1.1
      rw [OpenPartialHomeomorph.restr_target] at hz₁
      show chartAt E r.1 ((CoveringQuotient.localInverse hq r).symm
        ((periodChart P (frameAt P r.1) (baseChartAt P r.1)
          (baseChartAt_source_subset P _)).symm z)).1 = z.1
      rw [CoveringQuotient.localInverse_symm]
      exact (chartAt E r.1).right_inv hz₁.1

/-- The fibres of the torus family are compact connected complex Lie groups, holomorphically
embedded: the inclusion lifts to the holomorphic fibre inclusion of the vector family, and the
group operations correspond to those of `F ⧸ L_b Λ` under the uniformization. -/
theorem torus_fibres (b : B) : CompactSpace (V ⧸ Λ) ∧ ConnectedSpace (V ⧸ Λ) ∧
    (letI := (fibreTorusAtlas P Λ b).charts; LieAddGroup 𝓘(ℂ, F) 1 (V ⧸ Λ)) ∧
    Hol (fibreTorusAtlas P Λ b).charts (torusAtlas P Λ).charts (fun x => (b,x)) := by
  have hq := IsAddQuotientCoveringMap.toMultiplicative (Λ.mkQ : V → V ⧸ Λ) Λ.toAddSubgroup
    (mkQ_isAddQuotientCoveringMap Λ)
  have hG := fun g : Multiplicative Λ.toAddSubgroup =>
    fibre_translation_holomorphic P b (Multiplicative.toAdd g).val
  refine ⟨lattice_compactSpace Λ,
    (Submodule.mkQ_surjective Λ).connectedSpace (Submodule.continuous_mkQ Λ), ?_, ?_⟩
  · haveI := frameLattice_discrete P Λ (frameAt P b) b (mem_frameAt_domain P b)
    obtain ⟨e, ⟨he₁, he₂⟩, hmk⟩ :=
      fibre_uniformization P Λ (frameAt P b) b (mem_frameAt_domain P b)
    let K := frameLattice P Λ (frameAt P b) b (mem_frameAt_domain P b)
    have hadd : ∀ x y, e (x + y) = e x + e y := by
      intro x y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ x
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective Λ y
      rw [← map_add, hmk, hmk, hmk, map_add, map_add, map_add]
    have hneg : ∀ x, e (-x) = -e x := by
      intro x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ x
      rw [← map_neg, hmk, hmk, map_neg, map_neg, map_neg]
    let _f := (fibreTorusAtlas P Λ b).charts
    have _jf := (fibreTorusAtlas P Λ b).manifold
    have he : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e := he₁
    have hes : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) 1 e.symm := he₂
    refine { _jf with contMDiff_add := ?_, contMDiff_neg := ?_ }
    · have hfun : (fun p : (V ⧸ Λ) × (V ⧸ Λ) => p.1 + p.2) =
          e.symm ∘ (fun p : (F ⧸ K) × (F ⧸ K) => p.1 + p.2) ∘ Prod.map e e := by
        funext p
        show p.1 + p.2 = e.symm (e p.1 + e p.2)
        rw [← hadd, Homeomorph.symm_apply_apply]
      rw [hfun]
      exact hes.comp ((contMDiff_add 𝓘(ℂ, F) 1).comp (he.prodMap he))
    · have hfun : (fun x : V ⧸ Λ => -x) = e.symm ∘ (fun x : F ⧸ K => -x) ∘ e := by
        funext x
        show -x = e.symm (-e x)
        rw [← hneg, Homeomorph.symm_apply_apply]
      rw [hfun]
      exact hes.comp ((contMDiff_neg 𝓘(ℂ, F) 1).comp he)
  · refine (quotient_hol_iff (fibreAtlas P b) hq hG (torusAtlas P Λ) _).2 ?_
    have hcov := torus_cover_holomorphic P Λ
    have hι := (vector_sections_fibres P).2 b
    let _c := (vectorAtlas P).charts
    let _t := (torusAtlas P Λ).charts
    let _fa := (fibreAtlas P b).charts
    have h : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × F) 1
        ((fun p : B × V => (p.1, Λ.mkQ p.2)) ∘ (fun x : V => (b, x))) := hcov.comp hι
    exact h
end

end ComplexGeometry

end

/-! ### The marked torus family -/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Periods
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
/-- The marked torus family `B × (V ⧸ Λ)`: the projection to `B` and the constant sections
`b ↦ (b, [x])` are holomorphic, and the period structure on `B × V` is real smoothly compatible
with the real product structure. -/
theorem marked_family :
    Hol (torusAtlas P Λ).charts a.charts (Prod.fst : B × (V ⧸ Λ) → B) ∧
    (∀ x : V, Hol a.charts (torusAtlas P Λ).charts (fun b => (b,Λ.mkQ x))) ∧
    Smooth (vectorAtlas P).charts (realProductCharts (V := V) a) id ∧
    Smooth (realProductCharts (V := V) a) (vectorAtlas P).charts id := by
  refine ⟨(torus_projection P Λ).1, fun x => ?_, (vectorAtlas_real_compatible P).1,
    (vectorAtlas_real_compatible P).2⟩
  have h₁ := torus_cover_holomorphic P Λ
  have h₂ := (vector_sections_fibres P).1 x
  unfold Hol at h₁ h₂ ⊢
  let _i := a.charts
  let _c := (vectorAtlas P).charts
  let _t := (torusAtlas P Λ).charts
  exact h₁.comp h₂

end Periods
end ComplexGeometry.Finite
end
