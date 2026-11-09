/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.CategoryTheory.Abelian.Injective.Ext
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.ConstantPointFibre
import Lib.CategoryTheory.Sites.Leray.ResolutionCohomologyPresheaf
import Lib.Topology.Sheaves.OpenRestrictionStalk
import Lib.Topology.Sheaves.SingularCochainSheaf.ComparisonPositive
import Lib.Geometry.Toric.A2.LocalTopology
import Lib.Geometry.Toric.A2.Marking
import Lib.Geometry.Toric.A2.Model
import Lib.CategoryTheory.Sites.Leray.FibreStalkEvaluation.CofinalComparison
import Lib.Topology.Sheaves.SingularCochainSheaf.ZeroComparison

/-!
# The higher direct image of the height on the punctured disc

Over a sector `O` of the punctured disc the sector marking identifies `q⁻¹(O)` with `O × F`
(`sectorTrivialization`), so the fibre of the height over every `t ∈ O` is the four-torus
(`sectorFibreHomeo`), metrizable and locally contractible.  The all-degree normalization of the
higher direct image presheaf of an injective resolution (`allDegreeNormalization`) is built from
the natural identification of Ext with the cohomology of the Hom complex
(`resolutionHomologyExtIsoAll`), natural in the represented open set.

The all-degree comparison is the comparison of constant-sheaf cohomology with singular
cohomology, natural for every continuous map (`allDegreeComparison_eq_comparison`).  The cap over
a small disc about a point of a sector retracts onto the fibre (`sectorBallEquiv`), so the stalk
evaluation at every point of a sector is an isomorphism (`sectorStalkEvaluation_isIso`).  Pulling
classes of the torus back along the projection of the trivialization gives sections of `Rⁿq_*ℤ`
over the sector whose germs evaluate to the class itself; the adjoint morphism out of the constant
sheaf with value `Hⁿ(F)` is therefore an isomorphism on all stalks, and the restriction of `Rⁿq_*ℤ`
to the sector is constant (`sectorLocalSystemIso`, `sectorLocalSystemIso_stalk`).  On overlaps of
sectors whose arguments differ by `k` the stalk evaluations differ by the circuit matrix `M₀^{-k}`
(`sectorStalkEvaluation_overlap`).
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation
open CategoryTheory.Sheaf.Leray.FibreStalkEvaluation.ConstantPointFibre
attribute [local instance] HasDerivedCategory.standard

/-! ### The all-degree normalization -/

section Agreement
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{v} C]

omit [EnoughInjectives C] [HasExt C] in
/-- The cycle class of a cocycle in the short complex `sc' n (n+1) (n+2)` of the evaluated
resolution is the cycle class in the canonical short complex `sc (n+1)`. -/
theorem cyclesIsoSc'_inv_abCyclesIso_inv {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ)
    (z : P ⟶ I.cocomplex.X (n + 1)) (hz : z ≫ I.cocomplex.d (n + 1) (n + 1 + 1) = 0)
    (hz' : z ≫ I.cocomplex.d (n + 1) ((ComplexShape.up ℕ).next (n + 1)) = 0) :
    ((InjectiveResolution.evaluatedResolution I P).cyclesIsoSc' n (n + 1) (n + 1 + 1)
        (by simp) (by simp)).inv
      ((InjectiveResolution.positiveShortComplex I P n).abCyclesIso.inv ⟨z, hz⟩) =
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)).abCyclesIso.inv ⟨z, hz'⟩ := by
  apply (AddCommGrpCat.mono_iff_injective
    ((InjectiveResolution.evaluatedResolution I P).iCycles (n + 1))).mp inferInstance
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesIsoSc'_inv_iCycles]
  have h2 := ShortComplex.abCyclesIso_inv_apply_iCycles
    ((InjectiveResolution.evaluatedResolution I P).sc (n + 1)) ⟨z, hz'⟩
  have h1 := ShortComplex.abCyclesIso_inv_apply_iCycles
    (InjectiveResolution.positiveShortComplex I P n) ⟨z, hz⟩
  exact h1.trans h2.symm

/-- In positive degree the all-degree identification of Ext with the cohomology of the Hom
complex is the positive-degree one. -/
theorem extHomologyIso_symm_eq_positive {A : C} (I : InjectiveResolution A) (P : C) (n : ℕ) :
    (I.extHomologyIso P (n + 1)).symm = InjectiveResolution.positiveHomologyExtIso I P n := by
  refine Iso.ext ?_
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨z, rfl⟩ := InjectiveResolution.positiveCycleClass_surjective I P n x
  rw [InjectiveResolution.positiveHomologyExtIso_hom_cycleClass]
  apply (AddCommGrpCat.mono_iff_injective (I.extHomologyIso P (n + 1)).hom).mp inferInstance
  change (I.extHomologyIso P (n + 1)).hom ((I.extHomologyIso P (n + 1)).inv
      (InjectiveResolution.positiveCycleClass I P n z)) =
    (I.extHomologyIso P (n + 1)).hom (I.extMk (InjectiveResolution.positiveX₂AddEquiv I P n z.1)
      (n + 1 + 1) rfl (InjectiveResolution.positiveCycle_isCycle I P n z))
  rw [Iso.inv_hom_id_apply, InjectiveResolution.extHomologyIso_hom_extMk]
  show InjectiveResolution.positiveCycleClass I P n z = _
  unfold InjectiveResolution.positiveCycleClass ShortComplex.shortCycleClass
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.π_homologyIsoSc'_inv,
    ConcreteCategory.comp_apply]
  dsimp only
  exact congrArg ((InjectiveResolution.evaluatedResolution I P).homologyπ (n + 1))
    (cyclesIsoSc'_inv_abCyclesIso_inv I P n z.1 _ _)

end Agreement

def resolutionHomologyExtIsoAll {X : TopCat.{0}} {G : TopCat.Sheaf AddCommGrpCat X}
  (I : InjectiveResolution G) (n : ℕ) :
  CategoryTheory.InjectiveResolution.coyonedaHomologyFunctor I.cocomplex n ≅
    (CategoryTheory.Abelian.extFunctor (C := TopCat.Sheaf AddCommGrpCat X) n).flip.obj G :=
  NatIso.ofComponents (fun A => (I.extHomologyIso A.unop n).symm) (by
    intro A B a
    have h := I.extHomologyIso_hom_naturality_left n a.unop
    show (InjectiveResolution.coyonedaHomologyFunctor I.cocomplex n).map a ≫
      (I.extHomologyIso B.unop n).inv =
      (I.extHomologyIso A.unop n).inv ≫ ((Abelian.extFunctor n).flip.obj G).map a
    refine (Iso.comp_inv_eq (I.extHomologyIso B.unop n)).mpr ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Iso.eq_inv_comp (I.extHomologyIso A.unop n)).mpr ?_
    exact h)

def allDegreeNormalization {X Y : TopCat.{0}}
  (f : X ⟶ Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) :
  ConstantNormalization f Zcoeff I n :=
  CategoryTheory.Sheaf.Leray.homologyPresheafPushforwardIso f I.cocomplex n ≪≫
    Functor.isoWhiskerLeft (Opens.map f).op
      ((CategoryTheory.Sheaf.Leray.representedHomologyPresheafIso I.cocomplex n).symm ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.Sheaf.Leray.freeOpenFunctor X).op
          (resolutionHomologyExtIsoAll I n))

/-- The sheaf/singular comparison in every degree: degree zero through the degree-zero
comparison of the sheafified singular cochains, positive degrees through
`constantSheafCohomologyIsoSingular`. -/
def allDegreeComparison (X : TopCat.{0}) [MetrizableSpace X] (hLC : LocallyContractibleSpace X) (n : ℕ) :
  AddCommGrpCat.of (CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf X Zcoeff) n) ≅ Hco X n :=
  match n with
  | 0 => TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingularZero X Zcoeff hLC
  | n + 1 => TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular X Zcoeff hLC n

theorem allDegreeComparison_succ (X : TopCat.{0}) [MetrizableSpace X] (hLC : LocallyContractibleSpace X) (n : ℕ) :
  allDegreeComparison X hLC (n+1) = TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingular X Zcoeff hLC n := rfl

/-- In positive degree the all-degree identification is the positive-degree one. -/
theorem resolutionHomologyExtIsoAll_succ {X : TopCat.{0}} {G : TopCat.Sheaf AddCommGrpCat X}
    (I : InjectiveResolution G) (n : ℕ) :
    resolutionHomologyExtIsoAll I (n + 1) = InjectiveResolution.positiveHomologyExtNatIso I n := by
  refine Iso.ext (NatTrans.ext (funext fun A => ?_))
  exact congrArg Iso.hom (extHomologyIso_symm_eq_positive I A.unop n)

theorem allDegreeNormalization_succ {X Y : TopCat.{0}}
  (f : X ⟶ Y) (I : InjectiveResolution (TopCat.ConstantSheaf.sheaf X Zcoeff)) (n : ℕ) :
  allDegreeNormalization f I (n+1) = CategoryTheory.Sheaf.Leray.pushedResolutionCohomologyPresheafIsoPositive f I n := by
  unfold allDegreeNormalization CategoryTheory.Sheaf.Leray.pushedResolutionCohomologyPresheafIsoPositive
    CategoryTheory.Sheaf.Leray.resolutionCohomologyPresheafIsoPositive
  rw [resolutionHomologyExtIsoAll_succ]

/-- The value of a degree-zero singular cohomology class at a point. -/
def zeroCohomologyValue (X : Type) [TopologicalSpace X] (a : Hco X 0) (x : X) : ℤ :=
  (TopCat.SingularCochainSheaf.zeroCochainEvaluate X Zcoeff
    (((AlgebraicTopology.SingularCochains.complex X Zcoeff).iCycles 0).hom
      ((CochainComplex.isoHomologyπ₀ (AlgebraicTopology.SingularCochains.complex X Zcoeff)).inv.hom a)) x).down

/-- The higher direct image sheaves of the height of the cap. -/
abbrev modelDirectImage (n : ℕ) := CategoryTheory.Sheaf.Leray.higherDirectImageSheaf
  (TopCat.ofHom q) (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff) n

/-! ### The fibres over a sector -/

/-- Every point of a torus lies in the source of a chart to `ℝⁿ`. -/
theorem exists_torus_chart (n : ℕ) (x : Torus n) :
    ∃ e : OpenPartialHomeomorph (Torus n) (Fin n → ℝ), x ∈ e.source := by
  have h : ∀ i : Fin n, ∃ e : OpenPartialHomeomorph ℝ (AddCircle (1:ℝ)), x i ∈ e.target := by
    intro i
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (x i)
    obtain ⟨e, hze, he⟩ := AddCircle.isLocalHomeomorph_coe (1:ℝ) z
    refine ⟨e, ?_⟩
    rw [← hz, he]
    exact e.map_source hze
  choose e he using h
  refine ⟨(OpenPartialHomeomorph.pi e).symm, ?_⟩
  show x ∈ Set.pi Set.univ fun i => (e i).target
  exact fun i _ => he i

/-- The torus is locally contractible. -/
theorem torus_locallyContractible (n : ℕ) : LocallyContractibleSpace (Torus n) :=
  locallyContractibleSpace_of_charts (exists_torus_chart n)

def sectorFibreHomeo [ModelHypotheses] (O : Sector) (t : O.domain) :
  F ≃ₜ Fibre (TopCat.ofHom q) (t:ℂ) where
  toFun x := ⟨sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x, by
    show q (sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x) ∈ ({(t:ℂ)} : Set ℂ)
    rw [mem_singleton_iff, q_sectorMark]
    exact (O.polar t).symm⟩
  invFun p := ((sectorTrivialization O).symm ⟨p.1, by
    show q p.1 ∈ O.domain
    have hp : q p.1 = (t:ℂ) := p.2
    rw [hp]
    exact t.2⟩).2
  left_inv x := by
    have h : (⟨sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x, by
        show q (sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x) ∈ O.domain
        rw [q_sectorMark, ← O.polar t]
        exact t.2⟩ : {p : Cap // q p ∈ O.domain}) = sectorTrivialization O (t, x) := rfl
    show ((sectorTrivialization O).symm _).2 = x
    rw [h, Homeomorph.symm_apply_apply]
  right_inv p := by
    refine Subtype.ext ?_
    have hp : q p.1 = (t:ℂ) := p.2
    set y : {p : Cap // q p ∈ O.domain} := ⟨p.1, by
      show q p.1 ∈ O.domain
      rw [hp]
      exact t.2⟩ with hy
    have h1 : sectorTrivialization O ((sectorTrivialization O).symm y) = y :=
      (sectorTrivialization O).apply_symm_apply y
    have h2 : ((sectorTrivialization O).symm y).1 = t := by
      refine Subtype.ext ?_
      have := sectorTrivialization_base O ((sectorTrivialization O).symm y)
      rw [h1] at this
      exact this.symm.trans hp |>.symm ▸ rfl
    show sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) ((sectorTrivialization O).symm y).2 = p.1
    have h3 : (sectorTrivialization O ((sectorTrivialization O).symm y)).1 = p.1 := by rw [h1]
    rw [← h3]
    conv_rhs => rw [show (sectorTrivialization O).symm y =
      (((sectorTrivialization O).symm y).1, ((sectorTrivialization O).symm y).2) from rfl, h2]
    rfl
  continuous_toFun := by
    have h := continuous_sectorMark_uncurry (X := Unit) (r := fun _ => ‖(t:ℂ)‖)
      (s := fun _ => O.argument t) continuous_const (fun _ => O.radius t t.2) continuous_const
    exact (h.comp (continuous_const.prodMk continuous_id : Continuous fun x : F => ((), x))).subtype_mk _
  continuous_invFun :=
    continuous_snd.comp ((sectorTrivialization O).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem sectorFibreHomeo_val [ModelHypotheses] (O : Sector) (t : O.domain) (x : F) :
  (sectorFibreHomeo O t x).1 = sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) x := rfl

instance sectorFibre_metric [ModelHypotheses] (O : Sector) (t : O.domain) :
  MetrizableSpace (Fibre (TopCat.ofHom q) (t:ℂ)) :=
  (sectorFibreHomeo O t).symm.isEmbedding.metrizableSpace

theorem sectorFibre_lc [ModelHypotheses] (O : Sector) (t : O.domain) :
  LocallyContractibleSpace (Fibre (TopCat.ofHom q) (t:ℂ)) :=
  locallyContractibleSpace_of_homeomorph (sectorFibreHomeo O t) (torus_locallyContractible 4)

/-- The stalk of `Rⁿq_*ℤ` at a point of a sector evaluated on the fibre torus. -/
def sectorStalkEvaluation [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ) :
  TopCat.Presheaf.stalk (modelDirectImage n).obj (t:ℂ) ⟶ Hco F n :=
  stalkToFibre (TopCat.ofHom q) (t:ℂ) Zcoeff
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
    (allDegreeNormalization (TopCat.ofHom q) _ n) ≫
    (allDegreeComparison (TopCat.of (Fibre (TopCat.ofHom q) (t:ℂ))) (sectorFibre_lc O t) n).hom ≫
    (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff (sectorFibreHomeo O t).toHomotopyEquiv n).hom

/-- The circuit matrix `M₀^{-k}` for `k` turns. -/
def circuitMatrix (k : ℤ) : Matrix (Fin 4) (Fin 4) ℤ := if 0≤k then M0inv^k.natAbs else M0^k.natAbs

/-! ### Constancy over a sector and the circuit monodromy -/


/-- In a space with charts to a real normed space every point has arbitrarily small
contractible open neighbourhoods. -/
theorem exists_contractible_open_of_charts {X : Type} [TopologicalSpace X] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source) (x : X) (U : Set X)
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace V := by
  obtain ⟨e, he⟩ := h x
  have hopen : IsOpen (e.symm.source ∩ e.symm ⁻¹' U) := e.symm.isOpen_inter_preimage hU
  have hmem : e x ∈ e.symm.source ∩ e.symm ⁻¹' U := by
    refine ⟨e.map_source he, ?_⟩
    show e.symm (e x) ∈ U
    rw [e.left_inv he]
    exact hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hB : Metric.ball (e x) δ ⊆ e.target := fun w hw => (hball hw).1
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) δ, e.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨he, Metric.mem_ball_self hδ⟩, ?_, ?_⟩
  · rintro v ⟨hv1, hv2⟩
    have : e.symm (e v) ∈ U := (hball hv2).2
    rwa [e.left_inv hv1] at this
  · have hc : ContractibleSpace (Metric.ball (e x) δ : Set E) :=
      (convex_ball _ _).contractibleSpace ⟨_, Metric.mem_ball_self hδ⟩
    exact (chartSubsetHomeomorph e hB).contractibleSpace

/-- An open subset of the cap is locally contractible. -/
theorem cap_open_locallyContractible [ModelHypotheses] (Z : Set Cap) (hZ : IsOpen Z) :
    LocallyContractibleSpace Z := by
  refine locallyContractibleSpace_of_contractible_nhds fun p U hU => ?_
  obtain ⟨e, he, -⟩ := exists_chart_mem p.1
  set e' := e.restrOpen Z hZ with he'
  have hZ' : ∀ x ∈ e'.source, x ∈ Z ↔ e' x ∈ (univ : Set C3) := fun x hx => by
    rw [he', OpenPartialHomeomorph.restrOpen_source] at hx
    exact ⟨fun _ => mem_univ _, fun _ => hx.2⟩
  have he'p : p.1 ∈ e'.source := by
    rw [he', OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he, p.2⟩
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ :=
    exists_contractible_open_nhd e' hZ' p he'p (starConvex_univ _) U hU
  exact ⟨V, hVU, hVopen.mem_nhds hpV, hVc⟩

/-- Every point of an open subset of the cap has a basis of contractible open
neighbourhoods. -/
theorem cap_open_contractible_basis [ModelHypotheses] (Z : Set Cap) (hZ : IsOpen Z) (p : Z)
    (U : Opens Z) (hp : p ∈ U) : ∃ V : Opens Z, p ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  obtain ⟨e, he, -⟩ := exists_chart_mem p.1
  set e' := e.restrOpen Z hZ with he'
  have hZ' : ∀ x ∈ e'.source, x ∈ Z ↔ e' x ∈ (univ : Set C3) := fun x hx => by
    rw [he', OpenPartialHomeomorph.restrOpen_source] at hx
    exact ⟨fun _ => mem_univ _, fun _ => hx.2⟩
  have he'p : p.1 ∈ e'.source := by
    rw [he', OpenPartialHomeomorph.restrOpen_source]
    exact ⟨he, p.2⟩
  obtain ⟨V, hVopen, hpV, hVU, hVc⟩ :=
    exists_contractible_open_nhd e' hZ' p he'p (starConvex_univ _) (U : Set Z)
      (U.isOpen.mem_nhds hp)
  exact ⟨⟨V, hVopen⟩, hpV, hVU, hVc⟩

/-- The fibre over a point of a sector has a basis of contractible open neighbourhoods. -/
theorem sectorFibre_contractible_basis [ModelHypotheses] (O : Sector) (t : O.domain)
    (x : Fibre (TopCat.ofHom q) (t:ℂ)) (U : Opens (Fibre (TopCat.ofHom q) (t:ℂ))) (hx : x ∈ U) :
    ∃ V : Opens (Fibre (TopCat.ofHom q) (t:ℂ)), x ∈ V ∧ V ≤ U ∧ ContractibleSpace V := by
  let h := sectorFibreHomeo O t
  obtain ⟨V, hVo, hxV, hVU, hVc⟩ := exists_contractible_open_of_charts (exists_torus_chart 4)
    (h.symm x) (h ⁻¹' U) (U.isOpen.preimage h.continuous) (by simpa using hx)
  refine ⟨⟨h '' V, h.isOpenMap V hVo⟩, ⟨h.symm x, hxV, h.apply_symm_apply x⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hVU hv
  · exact (h.image V).symm.contractibleSpace

/-- The open disc of radius `δ` about `t` in the parameter plane. -/
def paramBall (t : ℂ) (δ : ℝ) : Opens (TopCat.of ℂ) := ⟨Metric.ball t δ, Metric.isOpen_ball⟩

theorem segment_mem_ball {t b : ℂ} {δ : ℝ} (hb : b ∈ Metric.ball t δ) (s : unitInterval) :
    t + (s:ℝ) • (b - t) ∈ Metric.ball t δ := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg s.2.1]
  rw [Metric.mem_ball, dist_eq_norm] at hb
  calc (s:ℝ) * ‖b - t‖ ≤ 1 * ‖b - t‖ := by gcongr; exact s.2.2
    _ < δ := by rw [one_mul]; exact hb

/-- The retraction of the cap over a disc in a sector onto the fibre over the centre. -/
def sectorBallRetraction [ModelHypotheses] (O : Sector) (t : O.domain) (δ : ℝ)
    (hδ : Metric.ball (t:ℂ) δ ⊆ O.domain) :
    C((Opens.map (TopCat.ofHom q)).obj (paramBall t δ), Fibre (TopCat.ofHom q) (t:ℂ)) :=
  ⟨fun p => sectorFibreHomeo O t ((sectorTrivialization O).symm ⟨p.1, hδ p.2⟩).2,
    (sectorFibreHomeo O t).continuous.comp (continuous_snd.comp
      ((sectorTrivialization O).symm.continuous.comp (continuous_subtype_val.subtype_mk _)))⟩

/-- The straight-line homotopy from the retraction to the identity of the cap over a disc. -/
def sectorBallHomotopy [ModelHypotheses] (O : Sector) (t : O.domain) (δ : ℝ)
    (hδ : Metric.ball (t:ℂ) δ ⊆ O.domain) :
    C(unitInterval × (Opens.map (TopCat.ofHom q)).obj (paramBall t δ),
      (Opens.map (TopCat.ofHom q)).obj (paramBall t δ)) where
  toFun z :=
    let y := (sectorTrivialization O).symm ⟨z.2.1, hδ z.2.2⟩
    ⟨(sectorTrivialization O (⟨(t:ℂ) + (z.1:ℝ) • ((y.1:ℂ) - t), hδ (segment_mem_ball (by
        have h1 : ((y.1 : ℂ)) = q z.2.1 := by
          rw [← sectorTrivialization_base O y, Homeomorph.apply_symm_apply]
        rw [h1]
        exact z.2.2) z.1)⟩, y.2)).1, by
      show q _ ∈ Metric.ball (t:ℂ) δ
      rw [sectorTrivialization_base]
      exact segment_mem_ball (by
        have h1 : ((y.1 : ℂ)) = q z.2.1 := by
          rw [← sectorTrivialization_base O y, Homeomorph.apply_symm_apply]
        rw [h1]
        exact z.2.2) z.1⟩
  continuous_toFun := by
    have hy : Continuous fun z : unitInterval × (Opens.map (TopCat.ofHom q)).obj (paramBall t δ) =>
        (sectorTrivialization O).symm ⟨z.2.1, hδ z.2.2⟩ :=
      (sectorTrivialization O).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.comp ((sectorTrivialization O).continuous.comp ?_)
    refine Continuous.prodMk ?_ (continuous_snd.comp hy)
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((continuous_subtype_val.comp (continuous_fst.comp hy)).sub continuous_const))

/-- The cap over a disc in a sector is homotopy equivalent to the fibre over the centre, with the
literal inclusion as homotopy inverse. -/
def sectorBallEquiv [ModelHypotheses] (O : Sector) (t : O.domain) (δ : ℝ) (hδpos : 0 < δ)
    (hδ : Metric.ball (t:ℂ) δ ⊆ O.domain) :
    ((Opens.map (TopCat.ofHom q)).obj (paramBall t δ)) ≃ₕ Fibre (TopCat.ofHom q) (t:ℂ) where
  toFun := sectorBallRetraction O t δ hδ
  invFun := (induced (fibreInclusion (TopCat.ofHom q) (t:ℂ))
    ((Opens.map (TopCat.ofHom q)).obj (paramBall t δ))
    (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (Metric.mem_ball_self hδpos))).hom
  left_inv := ⟨{ toContinuousMap := sectorBallHomotopy O t δ hδ
                 map_zero_left := fun x => by
                   refine Subtype.ext ?_
                   show (sectorTrivialization O (⟨_, _⟩, _)).1 = (sectorFibreHomeo O t _).1
                   rw [sectorFibreHomeo_val]
                   have key : ∀ (t' : O.domain) (z : F), t' = t →
                       (sectorTrivialization O (t', z)).1 =
                         sectorMark ‖(t:ℂ)‖ (O.radius t t.2) (O.argument t) z := by
                     rintro _ z rfl
                     rfl
                   exact key _ _ (Subtype.ext (by simp))
                 map_one_left := fun x => by
                   refine Subtype.ext ?_
                   let y := (sectorTrivialization O).symm ⟨x.1, hδ x.2⟩
                   have key : ∀ (t' : O.domain), t' = y.1 →
                       (sectorTrivialization O (t', y.2)).1 = x.1 := by
                     rintro _ rfl
                     rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
                   exact key _ (Subtype.ext (by simp; rfl)) }⟩
  right_inv := by
    have h : (sectorBallRetraction O t δ hδ).comp (induced (fibreInclusion (TopCat.ofHom q) (t:ℂ))
        ((Opens.map (TopCat.ofHom q)).obj (paramBall t δ))
        (fibre_mem_preimage _ _ _ (map_fibreInclusion _ _) _ (Metric.mem_ball_self hδpos))).hom =
        ContinuousMap.id _ := by
      ext w
      exact congrArg Subtype.val ((sectorFibreHomeo O t).apply_symm_apply w)
    rw [h]

/-- The height map has cofinal retractions onto the fibre over every point of a sector: the cap
over a small disc about the point retracts onto the fibre. -/
theorem sectorCofinalRetractions [ModelHypotheses] (O : Sector) (t : O.domain) :
    CofinalRetractions (TopCat.ofHom q) (t:ℂ) where
  fibre_lc := sectorFibre_lc O t
  fibre_metric := inferInstance
  fibre_contractible_basis := sectorFibre_contractible_basis O t
  cofinal U hU := by
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (U.isOpen.inter O.domain.isOpen) (t:ℂ)
      ⟨hU, t.2⟩
    have hδU : paramBall t δ ≤ U := fun z hz => (hball hz).1
    have hδO : Metric.ball (t:ℂ) δ ⊆ O.domain := fun z hz => (hball hz).2
    have hZ : IsOpen (((Opens.map (TopCat.ofHom q)).obj (paramBall t δ) : Opens Cap) : Set Cap) :=
      ((Opens.map (TopCat.ofHom q)).obj (paramBall t δ)).isOpen
    refine ⟨paramBall t δ, hδU, Metric.mem_ball_self hδpos, inferInstance,
      cap_open_locallyContractible _ hZ, cap_open_contractible_basis _ hZ,
      sectorBallEquiv O t δ hδpos hδO, rfl⟩

/-- The all-degree comparison is the comparison of constant-sheaf cohomology with singular
cohomology, natural for arbitrary continuous maps. -/
theorem allDegreeComparison_eq_comparison (X : TopCat.{0}) [MetrizableSpace X]
    (hLC : LocallyContractibleSpace X) (n : ℕ) :
    allDegreeComparison X hLC n = ConstantCohomologyNaturality.comparison X Zcoeff hLC n := by
  cases n with
  | zero => exact TopCat.SingularCochainSheaf.constantSheafCohomologyIsoSingularZero_eq X Zcoeff hLC
  | succ n => rfl

instance sectorStalkEvaluation_isIso [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ) :
    IsIso (sectorStalkEvaluation O t n) := by
  have := stalkToFibre_isIso_of_cofinalRetractions (TopCat.ofHom q) (t:ℂ) Zcoeff
    (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
    (allDegreeNormalization (TopCat.ofHom q) _ n) (sectorCofinalRetractions O t)
  unfold sectorStalkEvaluation
  infer_instance

/-- The normalization of open-cohomology classes as an additive equivalence. -/
def openIntrinsicEquiv {X : TopCat.{0}} (U : Opens X) [LocallyConnectedSpace (TopCat.of U)]
    (A : AddCommGrpCat.{0}) (n : ℕ) :
    CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X A) n U ≃+
      CategoryTheory.Sheaf.H (TopCat.ConstantSheaf.sheaf (TopCat.of U) A) n :=
  (TopCat.Sheaf.OpenRestriction.cohomologyEquiv U (TopCat.ConstantSheaf.sheaf X A) n).trans
    ((((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of U)) n).mapIso
      (@asIso _ _ _ _
        (CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.openConstantRestrictionHom
          U A)
        (CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.openConstantRestrictionHom_isIso
          U A))).symm).addCommGroupIsoToAddEquiv)

theorem openIntrinsicEquiv_apply {X : TopCat.{0}} (U : Opens X) [LocallyConnectedSpace (TopCat.of U)]
    (A : AddCommGrpCat.{0}) (n : ℕ)
    (x : CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf X A) n U) :
    openIntrinsicEquiv U A n x =
      CategoryTheory.Sheaf.Leray.ConstantFibreEvaluationNormalization.intrinsicOpenClass U A n x :=
  rfl

/-- The cap over a sector, as an open of the cap. -/
abbrev sectorCap (O : Sector) : Opens (TopCat.of Cap) := (Opens.map (TopCat.ofHom q)).obj O.domain

/-- The projection of the cap over a sector onto the fibre torus. -/
def sectorProjection [ModelHypotheses] (O : Sector) : C(sectorCap O, F) :=
  ⟨fun p => ((sectorTrivialization O).symm ⟨p.1, p.2⟩).2,
    continuous_snd.comp ((sectorTrivialization O).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))⟩

instance sectorCap_locallyConnected [ModelHypotheses] (O : Sector) :
    LocallyConnectedSpace (TopCat.of (sectorCap O)) :=
  locallyConnectedSpace_of_locallyContractible
    (cap_open_locallyContractible _ (sectorCap O).isOpen)

/-- The class on the cap over a sector of a class of the fibre torus, pulled back along the
projection of the trivialization. -/
def sectorClass [ModelHypotheses] (O : Sector) (n : ℕ) :
    Hco F n →+ CategoryTheory.Sheaf.H' (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff) n
      (sectorCap O) :=
  (openIntrinsicEquiv (sectorCap O) Zcoeff n).symm.toAddMonoidHom.comp
    (((ConstantCohomologyNaturality.comparison (TopCat.of (sectorCap O)) Zcoeff
      (cap_open_locallyContractible _ (sectorCap O).isOpen) n).inv.hom).comp
        (Hpull (sectorProjection O) n))

/-- The global section of the restriction of `Rⁿq_*ℤ` to a sector represented by a class of the
fibre torus. -/
def sectorSectionMap [ModelHypotheses] (O : Sector) (n : ℕ) :
    Hco F n ⟶ ((TopCat.Sheaf.OpenRestriction.restriction O.domain).obj
      (modelDirectImage n)).obj.obj (Opposite.op ⊤) :=
  AddCommGrpCat.ofHom (sectorClass O n) ≫
    derivedNeighborhoodSection (TopCat.ofHom q)
      (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
      (allDegreeNormalization (TopCat.ofHom q) _ n) O.domain ≫
    (modelDirectImage n).obj.map
      (homOfLE (TopCat.Sheaf.OpenRestriction.openImage_obj_le (X := TopCat.of ℂ) O.domain ⊤)).op

/-- The morphism from the constant sheaf with value `Hⁿ(F)` to the restriction of `Rⁿq_*ℤ` to a
sector adjoint to `sectorSectionMap`. -/
def sectorLocalSystemMap [ModelHypotheses] (O : Sector) (n : ℕ) :
    TopCat.ConstantSheaf.sheaf (TopCat.of O.domain) (Hco F n) ⟶
      (TopCat.Sheaf.OpenRestriction.restriction O.domain).obj (modelDirectImage n) :=
  ((ConstantCohomologyNaturality.constantAdjunction (TopCat.of O.domain)).homEquiv _ _).symm
    (sectorSectionMap O n)

theorem sectorLocalSystemMap_unit [ModelHypotheses] (O : Sector) (n : ℕ) (b : Hco F n) :
    (sectorLocalSystemMap O n).hom.app (Opposite.op ⊤)
      ((TopCat.ConstantSheaf.unit (TopCat.of O.domain) (Hco F n)).app (Opposite.op ⊤) b) =
      sectorSectionMap O n b := by
  have h := (ConstantCohomologyNaturality.constantAdjunction (TopCat.of O.domain)).homEquiv_unit
    (Hco F n) _ (sectorLocalSystemMap O n)
  rw [sectorLocalSystemMap, Equiv.apply_symm_apply,
    ConstantCohomologyNaturality.constantAdjunction_unit_app] at h
  exact (ConcreteCategory.congr_hom h b).symm

theorem sectorProjection_fibre [ModelHypotheses] (O : Sector) (t : O.domain) :
    (sectorProjection O).comp ((fibreToPreimage (TopCat.ofHom q) (t:ℂ) O.domain t.2).comp
      (sectorFibreHomeo O t).toHomotopyEquiv.toFun) = ContinuousMap.id F := by
  refine ContinuousMap.ext fun x => ?_
  show ((sectorTrivialization O).symm ⟨(sectorFibreHomeo O t x).1, _⟩).2 = x
  have h : (⟨(sectorFibreHomeo O t x).1, (sectorTrivialization O (t, x)).2⟩ :
      {p : Cap // q p ∈ O.domain}) = sectorTrivialization O (t, x) := rfl
  rw [h, Homeomorph.symm_apply_apply]

theorem sectorLocalSystemMap_stalk_evaluation [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ)
    (b : Hco F n) :
    (sectorStalkEvaluation O t n).hom
      ((TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom
          ((TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv b))) = b := by
  have h1 : (TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv b =
      TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf (TopCat.of O.domain) (Hco F n)).obj ⊤ t
        trivial ((TopCat.ConstantSheaf.unit (TopCat.of O.domain) (Hco F n)).app (Opposite.op ⊤) b) := by
    have h : (TopCat.ConstantSheaf.unit (TopCat.of O.domain) (Hco F n)).app (Opposite.op ⊤) ≫
        TopCat.Presheaf.germ (TopCat.ConstantSheaf.sheaf (TopCat.of O.domain) (Hco F n)).obj ⊤ t
          trivial = (TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv :=
      (Iso.comp_hom_eq_id _).mp (by
        rw [Category.assoc]
        exact TopCat.ConstantSheaf.unit_germ_stalkIso_hom (TopCat.of O.domain) (Hco F n) t ⊤ trivial)
    exact (ConcreteCategory.congr_hom h b).symm
  rw [h1]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  erw [sectorLocalSystemMap_unit]
  erw [TopCat.Sheaf.OpenRestriction.stalkIso_inv_germ]
  change (sectorStalkEvaluation O t n).hom
    ((TopCat.Sheaf.presheaf (modelDirectImage n)).germ _ _ _
      ((modelDirectImage n).obj.map
        (homOfLE (TopCat.Sheaf.OpenRestriction.openImage_obj_le (X := TopCat.of ℂ) O.domain ⊤)).op
        (derivedNeighborhoodSection (TopCat.ofHom q)
          (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
          (allDegreeNormalization (TopCat.ofHom q) _ n) O.domain (sectorClass O n b)))) = b
  erw [TopCat.Presheaf.germ_res_apply]
  erw [derivedNeighborhoodSection_germ (TopCat.ofHom q) (t:ℂ) _ n _ O.domain t.2]
  change (AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso Zcoeff
      (sectorFibreHomeo O t).toHomotopyEquiv n).hom.hom
    ((allDegreeComparison (TopCat.of (Fibre (TopCat.ofHom q) (t:ℂ))) (sectorFibre_lc O t) n).hom.hom
      (stalkToFibre (TopCat.ofHom q) (t:ℂ) Zcoeff
        (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
        (allDegreeNormalization (TopCat.ofHom q) _ n)
        (neighborhoodGerm (TopCat.ofHom q) (t:ℂ) Zcoeff
          (injectiveResolution (TopCat.ConstantSheaf.sheaf (TopCat.of Cap) Zcoeff)) n
          (allDegreeNormalization (TopCat.ofHom q) _ n) O.domain t.2 (sectorClass O n b)))) = b
  rw [allDegreeComparison_eq_comparison]
  rw [comparison_stalkToFibre_germ (TopCat.ofHom q) (t:ℂ) Zcoeff _ n _ O.domain t.2
    (cap_open_locallyContractible _ (sectorCap O).isOpen) (sectorFibre_lc O t)]
  rw [← openIntrinsicEquiv_apply]
  simp only [sectorClass, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
  erw [Iso.inv_hom_id_apply]
  rw [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← AlgebraicTopology.SingularCochains.pullback_comp,
    ← AlgebraicTopology.SingularCochains.pullback_comp,
    sectorProjection_fibre, AlgebraicTopology.SingularCochains.pullback_id,
    HomologicalComplex.homologyMap_id]
  rfl

theorem sectorLocalSystemMap_stalk [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ) :
    ((TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom ≫
        (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv) ≫
      sectorStalkEvaluation O t n = 𝟙 _ := by
  ext b
  exact sectorLocalSystemMap_stalk_evaluation O t n b

/-- The stalk of `sectorLocalSystemMap` at a point of the sector is the inverse of the stalk
evaluation, up to the stalk identifications. -/
theorem sectorLocalSystemMap_stalk_eq [ModelHypotheses] (O : Sector) (t : O.domain) (n : ℕ) :
    (TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom ≫
        (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv =
      inv (sectorStalkEvaluation O t n) := by
  have := sectorStalkEvaluation_isIso O t n
  exact IsIso.eq_inv_of_inv_hom_id (f := sectorStalkEvaluation O t n)
    (sectorLocalSystemMap_stalk O t n)

theorem sectorLocalSystemMap_stalk_isIso [ModelHypotheses] (O : Sector) (n : ℕ) (t : O.domain) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom) := by
  have h2 := sectorLocalSystemMap_stalk_eq O t n
  have hE := sectorStalkEvaluation_isIso O t n
  have hS : IsIso ((TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom ≫
        (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv) := by
    rw [h2]
    exact @IsIso.inv_isIso _ _ _ _ _ hE
  have hc : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat t).map (sectorLocalSystemMap O n).hom ≫
      (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv) :=
    @IsIso.of_isIso_comp_left _ _ _ _ _
      (TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).inv _ (Iso.isIso_inv _) hS
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).inv (Iso.isIso_inv _) hc

instance sectorLocalSystemMap_isIso [ModelHypotheses] (O : Sector) (n : ℕ) :
    IsIso (sectorLocalSystemMap O n) := by
  have := sectorLocalSystemMap_stalk_isIso O n
  exact TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _

set_option linter.unusedVariables false in
def sectorLocalSystemIso [ModelHypotheses] (O : Sector) (hO : ContractibleSpace O.domain) (n : ℕ) :
  (TopCat.Sheaf.OpenRestriction.restriction O.domain).obj (modelDirectImage n) ≅
    TopCat.ConstantSheaf.sheaf (TopCat.of O.domain) (Hco F n) :=
  (asIso (sectorLocalSystemMap O n)).symm

set_option linter.unusedVariables false in
theorem sectorLocalSystemIso_stalk [ModelHypotheses] (O : Sector) (hO : ContractibleSpace O.domain)
  (t : O.domain) (n : ℕ) :
  (TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t).hom ≫
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of O.domain) AddCommGrpCat t).map
      (sectorLocalSystemIso O hO n).hom.hom ≫
    (TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t).hom = sectorStalkEvaluation O t n := by
  let e : ((TopCat.Sheaf.OpenRestriction.restriction O.domain).obj
      (modelDirectImage n)).presheaf.stalk t ≅
      TopCat.Presheaf.stalk (C := AddCommGrpCat)
        (TopCat.ConstantSheaf.sheaf (TopCat.of O.domain) (Hco F n)).obj t :=
    (TopCat.Presheaf.stalkFunctor (X := TopCat.of O.domain) AddCommGrpCat t).mapIso
      ((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of O.domain)).mapIso
        (sectorLocalSystemIso O hO n))
  let K := TopCat.Sheaf.OpenRestriction.stalkIso O.domain (modelDirectImage n) t ≪≫ e ≪≫
    TopCat.ConstantSheaf.stalkIso (TopCat.of O.domain) (Hco F n) t
  have h : K.inv ≫ sectorStalkEvaluation O t n = 𝟙 _ := sectorLocalSystemMap_stalk O t n
  exact ((Iso.inv_comp_eq K).mp h).trans (Category.comp_id _) |>.symm

/-! ### Overlaps of sectors -/


theorem sectorMark_add_nat [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (m : ℕ) (x : F) :
    sectorMark r hr (s + m) x = sectorMark r hr s (PeriodTorusHigherHomology.torusMatrixMap (M0inv ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h := sectorMark_circuit r hr (s + m) (PeriodTorusHigherHomology.torusMatrixMap M0inv x)
    rw [torusMatrixMap_M0_M0inv] at h
    push_cast
    rw [← add_assoc, h, ih, pow_succ, PeriodTorusHigherHomology.torusMatrixMap_mul]
    rfl

theorem sectorMark_sub_nat [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (m : ℕ) (x : F) :
    sectorMark r hr (s - m) x = sectorMark r hr s (PeriodTorusHigherHomology.torusMatrixMap (M0 ^ m) x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have h := sectorMark_circuit r hr (s - (m + 1 : ℕ)) x
    rw [show s - ((m + 1 : ℕ) : ℝ) + 1 = s - m by push_cast; ring] at h
    rw [← h, ih, pow_succ, PeriodTorusHigherHomology.torusMatrixMap_mul]
    rfl

theorem sectorMark_add_int [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (k : ℤ) (x : F) :
    sectorMark r hr (s + k) x = sectorMark r hr s (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k) x) := by
  unfold circuitMatrix
  split_ifs with hk
  · have : (k : ℝ) = (k.natAbs : ℕ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg hk]
    rw [this, sectorMark_add_nat]
  · have : (k : ℝ) = -((k.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg (not_le.mp hk)]; push_cast; ring
    rw [this, ← sub_eq_add_neg, sectorMark_sub_nat]

theorem sectorStalkEvaluation_overlap [ModelHypotheses] (O O' : Sector) (t : ℂ)
  (ht : t∈O.domain) (ht' : t∈O'.domain) (k : ℤ)
  (hk : O'.argument ⟨t,ht'⟩ = O.argument ⟨t,ht⟩ + k) (n : ℕ)
  (a : (TopCat.Presheaf.stalk (modelDirectImage n).obj t : AddCommGrpCat)) :
  (sectorStalkEvaluation O' ⟨t,ht'⟩ n).hom a =
    Hpull (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) n
      ((sectorStalkEvaluation O ⟨t,ht⟩ n).hom a) := by
  have hmap : (sectorFibreHomeo O' ⟨t, ht'⟩).toHomotopyEquiv.toFun =
      (sectorFibreHomeo O ⟨t, ht⟩).toHomotopyEquiv.toFun.comp
        (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k)) := by
    ext x
    show sectorMark ‖t‖ (O'.radius t ht') (O'.argument ⟨t, ht'⟩) x =
      sectorMark ‖t‖ (O.radius t ht) (O.argument ⟨t, ht⟩) (PeriodTorusHigherHomology.torusMatrixMap (circuitMatrix k) x)
    rw [hk, sectorMark_add_int]
  unfold sectorStalkEvaluation
  simp only [AlgebraicTopology.SingularCochains.homotopyEquivCohomologyIso_hom]
  change HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff
      (sectorFibreHomeo O' ⟨t, ht'⟩).toHomotopyEquiv.toFun) n _ = _
  rw [hmap, AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

end Geometry.Toric.A2
