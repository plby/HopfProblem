/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.AffineGauge
import Lib.Geometry.Complex.Cusp.MarkedGerm
import Lib.Geometry.Complex.Cusp.MarkedInput
import Lib.Geometry.Complex.PeriodFamily
import Lib.Geometry.Complex.PeriodPlane.Alternating
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.GroupTheory.AffineLatticeExtension.Basic
import Lib.Topology.Covering.AffineRealization
import Lib.Geometry.Complex.AffineMap

/-!
# The open piece of the analytic assembly

For an input of the analytic assembly of a marked cusp datum the open piece is the diagonal
quotient `(S × T)/G` (`RealizationFunctor.AnalyticAssembly.Open`), written in the marked real
coordinates of the fibre (`openMk`), with its projection to the compact base
(`openProjection`). The deck group of the affine data acts on `S × ℝ²×ℝ²` freely, properly
discontinuously and, for the complex structure of the global period extension, by holomorphic
affine maps (the linear parts are covariant by the equivariance of the extension); the quotient
charts of this covering, read in the model `ℂ³`, make the open piece a Hausdorff second-countable
complex threefold for which the covering is a holomorphic local diffeomorphism and the projection
is holomorphic (`openAtlas`, `openAtlas_local`). Preimages of compact sets of the base avoiding the
cusp point are compact (`openProjection_truncation`), the torus being compact.
-/

set_option autoImplicit false
set_option maxRecDepth 3000
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace AnalyticAssembly

open MarkedLatticeExtension MarkedRealization ComplexGeometry ComplexGeometry.CuspFilling

/-- The open piece: the diagonal quotient of the input. -/
abbrev Open {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) := AffineQuotient.Orbit D.affine base.action

/-- The class `[z, [x]]` of the open piece, in the marked real coordinates of the fibre. -/
def openMk {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) (z : S) (x : RealFibre) : Open P :=
  AffineQuotient.orbitMk D.affine base.action z ((realCoordinates D).symm x)

/-- The projection of the open piece to the compact base. -/
def openProjection {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) : Open P → B :=
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  Quotient.lift (fun p : S × LatticeTorus K => base.projection p.1) (by
    rintro p q ⟨g, rfl⟩
    exact ((base.orbit_fibres _ _).mpr ⟨g, rfl⟩).symm)

theorem openProjection_mk {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B} (P : Input D base) (z : S) (x : RealFibre) :
    openProjection P (openMk P z x) = base.projection z := rfl

section Deck

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]

/-- The fibre coordinates `ℝ ⊗ K ≅ ℝ² × ℝ²` as a homeomorphism. -/
private def fibreHomeo (D : CuspDatum K ι) : RealSpace K ≃ₜ RealFibre where
  toEquiv := (realCoordinates D).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (realCoordinates D).toLinearMap
  continuous_invFun := LinearMap.continuous_of_finiteDimensional (realCoordinates D).symm.toLinearMap

/-- The real action of a free-product element in the cusp coordinates. -/
private def realLin (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order) :
    RealFibre →L[ℝ] RealFibre :=
  LinearMap.toContinuousLinearMap ((realCoordinates D).toLinearMap ∘ₗ
    (realAction D.affine g).toLinearMap ∘ₗ (realCoordinates D).symm.toLinearMap)

private theorem realLin_apply (D : CuspDatum K ι) (g : CyclicFreeProduct D.affine.order)
    (p : RealFibre) :
    realLin D g p = realCoordinates D (realAction D.affine g ((realCoordinates D).symm p)) := rfl

/-- The integer coordinates of a lattice vector. -/
private def intCoords (D : CuspDatum K ι) (k : K) : Fin 4 → ℤ :=
  ![(D.coordinates k).1 0, (D.coordinates k).1 1, (D.coordinates k).2 0, (D.coordinates k).2 1]

private theorem intCoords_injective (D : CuspDatum K ι) : Injective (intCoords D) := by
  intro k k' h
  apply D.coordinates.injective
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [intCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> assumption

/-- Integer vectors in a compact subset of `ℝⁿ` are finitely many. -/
private theorem int_compact_finite {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C) :
    {m : Fin n → ℤ | (fun i => (m i : ℝ)) ∈ C}.Finite := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hfin : (Set.pi Set.univ fun _ : Fin n => Set.Icc (-⌈R⌉) ⌈R⌉ : Set (Fin n → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset ?_
  intro m hm i _
  have hm' := hR hm
  rw [Metric.mem_closedBall, dist_zero_right] at hm'
  have hi : |(m i : ℝ)| ≤ R := by
    have := norm_le_pi_norm (fun i => (m i : ℝ)) i
    rw [Real.norm_eq_abs] at this
    linarith
  have hc : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
  rw [abs_le] at hi
  constructor
  · have : (-(⌈R⌉ : ℝ)) ≤ (m i : ℝ) := by linarith
    exact_mod_cast this
  · have : (m i : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
    exact_mod_cast this

/-- The flattening `ℝ² × ℝ² ≅ ℝ⁴`. -/
private def flatten : RealFibre →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ![p.1 0, p.1 1, p.2 0, p.2 1]
      map_add' := fun p q => by funext i; fin_cases i <;> rfl
      map_smul' := fun a p => by funext i; fin_cases i <;> rfl }

private theorem flatten_lattice (D : CuspDatum K ι) (k : K) :
    flatten (realCoordinates D (latticeInclusion k)) = fun i => ((intCoords D k i : ℤ) : ℝ) := by
  rw [realCoordinates_lattice]
  funext i
  fin_cases i <;> rfl

/-- Lattice vectors in a compact subset of `ℝ ⊗ K` are finitely many. -/
private theorem lattice_compact_finite (D : CuspDatum K ι) {C : Set (RealSpace K)}
    (hC : IsCompact C) : {k : K | latticeInclusion k ∈ C}.Finite := by
  have h := int_compact_finite ((hC.image (fibreHomeo D).continuous).image flatten.continuous)
  refine (h.preimage (intCoords_injective D).injOn).subset ?_
  intro k hk
  change (fun i => ((intCoords D k i : ℤ) : ℝ)) ∈ flatten '' (fibreHomeo D '' C)
  rw [← flatten_lattice]
  exact ⟨fibreHomeo D (latticeInclusion k), ⟨_, hk, rfl⟩, rfl⟩

private theorem base_proper (base : Base D.affine.order S B) :
    letI := MulAction.compHom S base.action
    ProperlyDiscontinuousSMul (CyclicFreeProduct D.affine.order) S := base.proper

private theorem action_continuous (base : Base D.affine.order S B)
    (g : CyclicFreeProduct D.affine.order) : Continuous (base.action g) := by
  letI := base.coverAtlas.charts
  exact (base.holomorphic g).continuous

private theorem realAction_continuous (A : FiniteAffineData K) (g : CyclicFreeProduct A.order) :
    Continuous (realAction A g) :=
  IsModuleTopology.continuous_of_linearMap (realAction A g).toLinearMap

private theorem affineTorusAction_mk' (A : FiniteAffineData K) (g : CyclicFreeProduct A.order)
    (x : RealSpace K) :
    affineTorusAction A g (torusMk x) = torusMk (realAction A g x) + affineCocycle A g := by
  rw [MarkedLatticeExtension.affineTorusAction_apply, torusLinearAction_mk]

/-- A free-product element fixing a point of `S × T` is trivial. -/
private theorem diagonal_eq_one (base : Base D.affine.order S B)
    (g : CyclicFreeProduct D.affine.order) (z : S) (t : LatticeTorus K)
    (hz : base.action g z = z) (ht : affineTorusAction D.affine g t = t) : g = 1 := by
  letI := MulAction.compHom S base.action
  haveI := base_proper base
  have hfin : ((MulAction.stabilizer (CyclicFreeProduct D.affine.order) z :
      Subgroup _) : Set (CyclicFreeProduct D.affine.order)).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := CyclicFreeProduct D.affine.order)
      isCompact_singleton isCompact_singleton).subset fun γ hγ => ⟨z, ⟨z, rfl, hγ⟩, rfl⟩
  have := hfin.to_subtype
  have hord : IsOfFinOrder g :=
    MonoidHom.isOfFinOrder (MulAction.stabilizer (CyclicFreeProduct D.affine.order) z).subtype
      (isOfFinOrder_of_finite
        (⟨g, hz⟩ : MulAction.stabilizer (CyclicFreeProduct D.affine.order) z))
  by_contra hne
  obtain ⟨i, c, u, hc, rfl⟩ := Monoid.CoprodI.nontrivial_torsion_conjugate_factor g hord hne
  haveI : NeZero (D.affine.order i) := ⟨by have := D.affine.order_ge_two i; omega⟩
  have hfix : affineTorusAction D.affine (Monoid.CoprodI.of c)
      (affineTorusAction D.affine u⁻¹ t) = affineTorusAction D.affine u⁻¹ t := by
    have : affineTorusAction D.affine (u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹)) t =
        affineTorusAction D.affine u⁻¹ t := by
      rw [map_mul, Equiv.Perm.mul_apply, ht]
    rw [show u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹) = Monoid.CoprodI.of c * u⁻¹ by group,
      map_mul, Equiv.Perm.mul_apply] at this
    exact this
  rw [of_eq_cyclicGenerator_pow, map_pow, affineTorusAction_generator] at hfix
  have hval : (Multiplicative.toAdd c).val = 0 := by
    by_contra h0
    exact D.factor_free i _ (Nat.pos_of_ne_zero h0) (ZMod.val_lt _) _ hfix
  apply hc
  rw [ZMod.val_eq_zero] at hval
  exact congrArg Multiplicative.ofAdd hval

private theorem deck_smul_apply (base : Base D.affine.order S B) (d : Deck D.affine)
    (p : S × RealSpace K) :
    (letI := deckMulAction D.affine base.action; d • p) =
      (base.action d.base p.1, realAction D.affine d.base p.2 + d.shift) := rfl

/-- The deck group acts freely on `S × (ℝ ⊗ K)`. -/
private theorem deck_free (base : Base D.affine.order S B) (d : Deck D.affine)
    (p : S × RealSpace K)
    (hd : (letI := deckMulAction D.affine base.action; d • p) = p) : d = 1 := by
  rw [deck_smul_apply] at hd
  have h1 : base.action d.base p.1 = p.1 := congrArg Prod.fst hd
  have h2 : realAction D.affine d.base p.2 + d.shift = p.2 := congrArg Prod.snd hd
  have hb : d.base = 1 := by
    refine diagonal_eq_one base d.base p.1 (torusMk p.2) h1 ?_
    rw [affineTorusAction_mk', ← d.compatible, ← map_add, h2]
  have hs : d.shift = 0 := by
    rw [hb, realAction_one_apply] at h2
    exact add_eq_left.1 h2
  exact deck_ext hb hs

/-- The deck group acts properly discontinuously on `S × (ℝ ⊗ K)`. -/
private theorem deck_proper (base : Base D.affine.order S B) :
    letI := deckMulAction D.affine base.action
    ProperlyDiscontinuousSMul (Deck D.affine) (S × RealSpace K) := by
  letI := deckMulAction D.affine base.action
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  letI := MulAction.compHom S base.action
  haveI := base_proper base
  have hG₀ := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := CyclicFreeProduct D.affine.order) (hK₁.image continuous_fst)
    (hK₂.image continuous_fst)
  let C : CyclicFreeProduct D.affine.order → Set (RealSpace K) := fun g =>
    (fun q : RealSpace K × RealSpace K => q.1 - realAction D.affine g q.2) ''
      ((Prod.snd '' K₂) ×ˢ (Prod.snd '' K₁))
  have hC : ∀ g, IsCompact (C g) := fun g =>
    ((hK₂.image continuous_snd).prod (hK₁.image continuous_snd)).image
      (continuous_fst.sub ((realAction_continuous D.affine g).comp continuous_snd))
  have hfib : ∀ g, {d : Deck D.affine | d.base = g ∧ d.shift ∈ C g}.Finite := by
    intro g
    obtain ⟨c₀, hc₀⟩ := torusMk_surjective (affineCocycle D.affine g)
    let C' : Set (RealSpace K) := (fun y => y - c₀) '' C g
    have hC' : IsCompact C' := (hC g).image (continuous_id.sub continuous_const)
    refine ((lattice_compact_finite D hC').image
      (fun k => (⟨g, c₀ + latticeInclusion k, by
        rw [map_add, torusMk_latticeInclusion, add_zero, hc₀]⟩ : Deck D.affine))).subset ?_
    rintro d ⟨rfl, hd⟩
    have h0 : torusMk (d.shift - c₀) = 0 := by rw [map_sub, d.compatible, hc₀, sub_self]
    obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
    refine ⟨k, ⟨d.shift, hd, ?_⟩, deck_ext rfl ?_⟩
    · exact hk.symm
    · change c₀ + latticeInclusion k = d.shift
      rw [hk]
      abel
  refine ((hG₀.biUnion fun g _ => hfib g)).subset ?_
  rintro d ⟨_, ⟨p, hp, rfl⟩, hdp⟩
  change (base.action d.base p.1, realAction D.affine d.base p.2 + d.shift) ∈ K₂ at hdp
  refine Set.mem_biUnion (x := d.base) ⟨base.action d.base p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩,
    ⟨_, hdp, rfl⟩⟩ ⟨rfl, ?_⟩
  refine ⟨(realAction D.affine d.base p.2 + d.shift, p.2), ⟨⟨_, hdp, rfl⟩, ⟨p, hp, rfl⟩⟩, ?_⟩
  change realAction D.affine d.base p.2 + d.shift - realAction D.affine d.base p.2 = d.shift
  abel

/-- The coordinates `S × (ℝ ⊗ K) ≅ S × ℝ² × ℝ²`. -/
private def totalHomeo (D : CuspDatum K ι) : (S × RealFibre) ≃ₜ (S × RealSpace K) :=
  (Homeomorph.refl S).prodCongr (fibreHomeo D).symm

/-- The deck group acting on `S × ℝ² × ℝ²` through the fibre coordinates. -/
@[instance_reducible]
private def totalAction (base : Base D.affine.order S B) :
    MulAction (Deck D.affine) (S × RealFibre) where
  smul d p := (totalHomeo D).symm (letI := deckMulAction D.affine base.action; d • totalHomeo D p)
  one_smul p := by
    letI := deckMulAction D.affine base.action
    change (totalHomeo D).symm ((1 : Deck D.affine) • totalHomeo D p) = p
    rw [one_smul, Homeomorph.symm_apply_apply]
  mul_smul d e p := by
    letI := deckMulAction D.affine base.action
    change (totalHomeo D).symm ((d * e) • totalHomeo D p) =
      (totalHomeo D).symm (d • totalHomeo D ((totalHomeo D).symm (e • totalHomeo D p)))
    rw [Homeomorph.apply_symm_apply, mul_smul]

private theorem totalHomeo_smul (base : Base D.affine.order S B) (d : Deck D.affine)
    (p : S × RealFibre) :
    totalHomeo D (letI := totalAction base; d • p) =
      (letI := deckMulAction D.affine base.action; d • totalHomeo D p) :=
  (totalHomeo D).apply_symm_apply _

private theorem totalAction_apply (base : Base D.affine.order S B) (d : Deck D.affine)
    (p : S × RealFibre) :
    (letI := totalAction base; d • p) =
      (base.action d.base p.1, realLin D d.base p.2 + realCoordinates D d.shift) := by
  have h : (letI := totalAction base; d • p) = (base.action d.base p.1,
      realCoordinates D (realAction D.affine d.base ((realCoordinates D).symm p.2) + d.shift)) := rfl
  rw [h, map_add]
  rfl

private theorem totalAction_continuous (base : Base D.affine.order S B) :
    letI := totalAction base
    ContinuousConstSMul (Deck D.affine) (S × RealFibre) := by
  letI := totalAction base
  refine ⟨fun d => ?_⟩
  have h : Continuous (fun p : S × RealSpace K =>
      (letI := deckMulAction D.affine base.action; d • p)) :=
    ((action_continuous base d.base).comp continuous_fst).prodMk
      (((realAction_continuous _ d.base).comp continuous_snd).add continuous_const)
  exact (totalHomeo D).symm.continuous.comp (h.comp (totalHomeo D).continuous)

private theorem totalAction_proper (base : Base D.affine.order S B) :
    letI := totalAction base
    ProperlyDiscontinuousSMul (Deck D.affine) (S × RealFibre) := by
  letI := totalAction base
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  letI := deckMulAction D.affine base.action
  haveI := deck_proper base
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Deck D.affine)
    (hK₁.image (totalHomeo D).continuous) (hK₂.image (totalHomeo D).continuous)).subset ?_
  intro d hd
  obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hd
  refine ⟨totalHomeo D (letI := totalAction base; d • p), ⟨totalHomeo D p, ⟨p, hp, rfl⟩, ?_⟩,
    ⟨_, hq, rfl⟩⟩
  exact (totalHomeo_smul base d p).symm

private theorem totalAction_free (base : Base D.affine.order S B) :
    letI := totalAction base
    IsCancelSMul (Deck D.affine) (S × RealFibre) := by
  letI := totalAction base
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun d p hd => deck_free base d (totalHomeo D p) ?_
  rw [← totalHomeo_smul, hd]

private theorem total_covering [T2Space S] [LocallyCompactSpace S]
    (base : Base D.affine.order S B) :
    letI := totalAction base
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Deck D.affine) (S × RealFibre)))
      (Deck D.affine) := by
  letI := totalAction base
  haveI := totalAction_continuous base
  haveI := totalAction_proper base
  haveI := totalAction_free base
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit space of `S × ℝ² × ℝ²` is the open piece. -/
private def orbitEquiv (base : Base D.affine.order S B) :
    (letI := totalAction base; MulAction.orbitRel.Quotient (Deck D.affine) (S × RealFibre)) ≃ₜ
      AffineQuotient.Orbit D.affine base.action :=
  letI := totalAction base
  letI := deckMulAction D.affine base.action
  (Homeomorph.Quotient.congr (totalHomeo D) fun x y => by
    change (∃ g : Deck D.affine, g • y = x) ↔
      (∃ g : Deck D.affine, g • totalHomeo D y = totalHomeo D x)
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (totalHomeo_smul base g y).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, (totalHomeo D).injective ?_⟩
      rw [totalHomeo_smul, hg]).trans
    (RealizationFunctor.AffineQuotient.quotientInStages D.affine base.action)

end Deck

section Charts

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B}

/-- The covering `S × ℝ² × ℝ² → (S × T)/G`. -/
private def openProj (P : Input D base) (p : S × RealFibre) : Open P := openMk P p.1 p.2

private theorem openProj_eq (P : Input D base) :
    openProj P = (letI := totalAction base;
      ⇑(orbitEquiv base) ∘ Quotient.mk (MulAction.orbitRel (Deck D.affine) (S × RealFibre))) := by
  letI := totalAction base
  funext p
  exact (RealizationFunctor.AffineQuotient.quotientInStages_mk D.affine base.action p.1
    ((realCoordinates D).symm p.2)).symm

private theorem open_covering [T2Space S] [LocallyCompactSpace S] (P : Input D base) :
    letI := totalAction base
    IsQuotientCoveringMap (openProj P) (Deck D.affine) := by
  letI := totalAction base
  rw [openProj_eq]
  exact (total_covering base).homeomorph_comp (orbitEquiv base)

/-- The model change `ℂ × ℂ² ≅ ℂ³`. -/
private def modelEquiv : (ℂ × (Fin 2 → ℂ)) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![p.1, p.2 0, p.2 1]
      invFun := fun w => (w 0, ![w 1, w 2])
      map_add' := fun p q => by funext i; fin_cases i <;> rfl
      map_smul' := fun c p => by funext i; fin_cases i <;> rfl
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        funext i; fin_cases i <;> rfl
      right_inv := fun w => by funext i; fin_cases i <;> rfl }

/-- The complex charts of `S × ℝ² × ℝ²` in the model `ℂ³`. -/
@[instance_reducible]
private def coverCharts (P : Input D base) : ChartedSpace (Fin 3 → ℂ) (S × RealFibre) :=
  letI := (vectorAtlas P.extension.periods).charts
  ComplexManifold.modelChange modelEquiv

private theorem coverCharts_manifold (P : Input D base) :
    letI := coverCharts P
    IsManifold 𝓘(ℂ, Fin 3 → ℂ) 1 (S × RealFibre) := by
  letI := (vectorAtlas P.extension.periods).charts
  haveI := (vectorAtlas P.extension.periods).manifold
  exact ComplexManifold.modelChange_isManifold modelEquiv

/-- The identity of `S × ℝ² × ℝ²` from the period charts to the charts in the model `ℂ³`. -/
private theorem cover_identity (P : Input D base) :
    letI := (vectorAtlas P.extension.periods).charts
    letI := coverCharts P
    ∃ e : Diffeomorph 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, Fin 3 → ℂ) (S × RealFibre) (S × RealFibre) 1,
      e.toHomeomorph = Homeomorph.refl _ := by
  letI := (vectorAtlas P.extension.periods).charts
  haveI := (vectorAtlas P.extension.periods).manifold
  exact ComplexManifold.modelChange_identity modelEquiv

/-- The deck transformations of `S × ℝ² × ℝ²` are holomorphic for the period charts. -/
private theorem deck_holomorphic_vector (P : Input D base) (d : Deck D.affine) :
    letI := totalAction base
    Hol (vectorAtlas P.extension.periods).charts (vectorAtlas P.extension.periods).charts
      (fun p : S × RealFibre => d • p) := by
  letI := totalAction base
  have hfun : (fun p : S × RealFibre => d • p) =
      fun p => (base.action d.base p.1, realLin D d.base p.2 + (fun _ => realCoordinates D d.shift) p.1) :=
    funext fun p => totalAction_apply base d p
  rw [hfun]
  have hcov : Covariant P.extension.periods P.extension.periods (fun z => base.action d.base z)
      (realLin D d.base) := by
    intro z
    rintro _ ⟨w, hw, rfl⟩
    exact (P.equivariant d.base z w).mp hw
  exact (affine_hol_iff P.extension.periods P.extension.periods (fun z => base.action d.base z)
    (base.holomorphic d.base) (realLin D d.base) hcov _).2
    (affineSection_constant (V := RealFibre) (W := ComplexFibre) (F := Fin 2 → ℂ)
      (a := base.coverAtlas) P.extension.periods
      (fun z => base.action d.base z) (base.holomorphic d.base) (realCoordinates D d.shift))

private theorem deck_holomorphic (P : Input D base) (d : Deck D.affine) :
    letI := totalAction base
    letI := coverCharts P
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (fun p : S × RealFibre => d • p) := by
  letI := totalAction base
  letI := (vectorAtlas P.extension.periods).charts
  letI := coverCharts P
  obtain ⟨e, he⟩ := cover_identity P
  have he' : ∀ p, e p = p := fun p => congrFun (congrArg (⇑) he) p
  have hes : ∀ p, e.symm p = p := fun p => by
    calc e.symm p = e.symm (e p) := by rw [he' p]
      _ = p := e.symm_apply_apply p
  have h1 : ContMDiff 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 1
      (fun p : S × RealFibre => d • p) := deck_holomorphic_vector P d
  have h2 := e.contMDiff.comp (h1.comp e.symm.contMDiff)
  refine h2.congr fun p => ?_
  simp only [Function.comp_apply, he', hes]

/-- The orbit map of a quotient covering by holomorphic deck transformations is a holomorphic
local diffeomorphism for the quotient charts. -/
private theorem covering_project_holomorphic {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    [IsManifold 𝓘(ℂ,E) 1 M]
    (hG : ∀ g : G, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) 1 q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  let Φ : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) M Q 1 :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) 1 (CoveringQuotient.localInverse hq x).symm
          (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq 1 hG).contMDiffOn
      contMDiffOn_invFun := CoveringQuotient.localInverse_holomorphic hq 1 hG x }
  refine ⟨Φ, hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target, ?_⟩
  intro y _
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

end Charts

/-- The complex structure of the open piece: the quotient charts of `S × ℝ² × ℝ²`. -/
def openAtlas {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} (P : Input D base) : Atlas (Fin 3 → ℂ) (Open P) :=
  letI := totalAction base
  letI := coverCharts P
  haveI := coverCharts_manifold P
  ⟨CoveringQuotient.chartedSpace (E := Fin 3 → ℂ) (open_covering P),
    CoveringQuotient.isManifold (open_covering P) 1 (deck_holomorphic P)⟩

theorem openAtlas_local {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {base : Base D.affine.order S B} (P : Input D base) :
    letI := (vectorAtlas P.extension.periods).charts
    letI := (openAtlas P).charts
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × (Fin 2 → ℂ)) 𝓘(ℂ,Fin 3 → ℂ) 1
      (fun p : S × RealFibre => openMk P p.1 p.2) ∧
    Hol (openAtlas P).charts base.compactAtlas.charts (openProjection P) ∧
    T2Space (Open P) ∧ SecondCountableTopology (Open P) := by
  letI := totalAction base
  haveI := coverCharts_manifold P
  have hq := open_covering P
  have hloc : letI := coverCharts P; letI := (openAtlas P).charts
      IsLocalDiffeomorph 𝓘(ℂ,Fin 3 → ℂ) 𝓘(ℂ,Fin 3 → ℂ) 1 (openProj P) := by
    letI := coverCharts P
    haveI := coverCharts_manifold P
    exact covering_project_holomorphic hq (deck_holomorphic P)
  letI := (vectorAtlas P.extension.periods).charts
  letI := coverCharts P
  obtain ⟨e, he⟩ := cover_identity P
  have he' : ∀ p, e p = p := fun p => congrFun (congrArg (⇑) he) p
  have hes : ∀ p, e.symm p = p := fun p => by
    calc e.symm p = e.symm (e p) := by rw [he' p]
      _ = p := e.symm_apply_apply p
  refine ⟨?_, ?_, ?_, ?_⟩
  · letI := (openAtlas P).charts
    have hf : (fun p : S × RealFibre => openMk P p.1 p.2) = openProj P ∘ e :=
      funext fun p => by rw [Function.comp_apply, he']; rfl
    rw [hf]
    intro p
    exact (e.isLocalDiffeomorph p).comp (hg := hloc (e p))
  · letI := (openAtlas P).charts
    letI := base.compactAtlas.charts
    letI := base.coverAtlas.charts
    haveI := base.coverAtlas.manifold
    haveI := (vectorAtlas P.extension.periods).manifold
    have hv : ContMDiff 𝓘(ℂ, ℂ × (Fin 2 → ℂ)) 𝓘(ℂ, ℂ) 1
        (fun p : S × RealFibre => base.projection p.1) :=
      (base.projection_holomorphic : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) 1 base.projection).comp
        (vector_projection P.extension.periods).1
    have hc : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, ℂ) 1
        (fun p : S × RealFibre => base.projection p.1) :=
      (hv.comp e.symm.contMDiff).congr fun p => by simp only [Function.comp_apply, hes]
    refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
      𝓘(ℂ, ℂ) hloc hq.surjective ?_
    exact hc.congr fun p => rfl
  · haveI := totalAction_continuous base
    haveI := totalAction_proper base
    haveI : T2Space (MulAction.orbitRel.Quotient (Deck D.affine) (S × RealFibre)) :=
      t2Space_of_properlyDiscontinuousSMul_of_t2Space
    exact (orbitEquiv base).symm.isEmbedding.t2Space
  · exact hq.toIsQuotientMap.secondCountableTopology hq.isCoveringMap.isLocalHomeomorph.isOpenMap

section Truncation

variable {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    {base : Base D.affine.order S B}

private theorem openProjection_continuous (P : Input D base) : Continuous (openProjection P) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  letI := base.coverAtlas.charts
  letI := base.compactAtlas.charts
  exact continuous_quot_lift _ ((base.projection_holomorphic.continuous).comp continuous_fst)

private theorem openMk_continuous (P : Input D base) :
    Continuous (fun p : S × RealFibre => openMk P p.1 p.2) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  exact (DiagonalQuotient.quotient_continuous _ _ _).comp (continuous_fst.prodMk
    (QuotientAddGroup.continuous_mk.comp ((fibreHomeo D).symm.continuous.comp continuous_snd)))

private theorem openMk_base (P : Input D base) (g : CyclicFreeProduct D.affine.order) (z : S)
    (x : RealFibre) : ∃ x', openMk P z x = openMk P (base.action g z) x' := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D.affine g)
  refine ⟨realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c), ?_⟩
  have : (base.action g z, torusMk ((realCoordinates D).symm
      (realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c)))) =
      g • (z, torusMk ((realCoordinates D).symm x)) := by
    refine Prod.ext rfl ?_
    change _ = affineTorusAction D.affine g (torusMk ((realCoordinates D).symm x))
    rw [LinearEquiv.symm_apply_apply, affineTorusAction_mk', map_add, hc]
  change _ = DiagonalQuotient.quotient _ _ _ (base.action g z, torusMk ((realCoordinates D).symm
    (realCoordinates D (realAction D.affine g ((realCoordinates D).symm x) + c))))
  rw [this, DiagonalQuotient.quotient_smul]
  rfl

private theorem openMk_lattice (P : Input D base) (z : S) (x : RealFibre) (k : K) :
    openMk P z (x + realCoordinates D (latticeInclusion k)) = openMk P z x := by
  unfold openMk AffineQuotient.orbitMk
  rw [map_add, LinearEquiv.symm_apply_apply, map_add, torusMk_latticeInclusion, add_zero]

/-- The unit cube of the fibre. -/
private def unitCube : Set RealFibre :=
  {p | ∀ i, p.1 i ∈ Set.Icc (0:ℝ) 1 ∧ p.2 i ∈ Set.Icc (0:ℝ) 1}

private theorem isCompact_unitCube : IsCompact unitCube := by
  have h : unitCube = (Set.pi Set.univ fun _ => Set.Icc (0:ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ => Set.Icc (0:ℝ) 1) := by
    ext p
    simp only [unitCube, Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem exists_lattice_unitCube (D : CuspDatum K ι) (x : RealFibre) :
    ∃ k : K, x + realCoordinates D (latticeInclusion k) ∈ unitCube := by
  refine ⟨D.coordinates.symm (fun i => -⌊x.1 i⌋, fun i => -⌊x.2 i⌋), fun i => ?_⟩
  rw [realCoordinates_lattice, AddEquiv.apply_symm_apply]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_neg]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (x.1 i)]
  · linarith [Int.lt_floor_add_one (x.1 i)]
  · linarith [Int.floor_le (x.2 i)]
  · linarith [Int.lt_floor_add_one (x.2 i)]

end Truncation

theorem openProjection_truncation {K : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type v} {D : CuspDatum K ι} {S B : Type u} [TopologicalSpace S] [TopologicalSpace B]
    [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S] [T2Space B]
    {base : Base D.affine.order S B} (P : Input D base) (A : Set B)
    (hA : IsCompact A) (hcusp : base.cuspPoint ∉ A) : IsCompact (openProjection P ⁻¹' A) := by
  letI := MulAction.compHom S base.action
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.affine)
  rcases isEmpty_or_nonempty S with hS | hS
  · have hE : IsEmpty (Open P) := ⟨fun y => by
      induction y using Quotient.inductionOn with
      | h p => exact isEmptyElim p.1⟩
    rw [Set.eq_empty_of_isEmpty (openProjection P ⁻¹' A)]
    exact isCompact_empty
  -- a compact set of the cover surjecting onto `A`
  have hpre : ∀ a ∈ A, ∃ z : S, base.projection z = a := by
    intro a ha
    have : a ∈ Set.range base.projection := by
      rw [base.range_projection]
      exact fun h => hcusp (h ▸ ha)
    exact this
  choose! zf hzf using hpre
  have hKa : ∀ a ∈ A, ∃ Ka : Set S, IsCompact Ka ∧ Ka ∈ 𝓝 (zf a) := fun a _ =>
    let ⟨Ka, hKc, hKn⟩ := exists_compact_mem_nhds (zf a)
    ⟨Ka, hKc, hKn⟩
  choose! Kf hKfc hKfn using hKa
  have hcover : A ⊆ ⋃ a ∈ A, base.projection '' interior (Kf a) := by
    intro a ha
    exact Set.mem_biUnion ha ⟨zf a, mem_interior_iff_mem_nhds.mpr (hKfn a ha), hzf a ha⟩
  obtain ⟨t, htA, htfin, hAt⟩ := hA.elim_finite_subcover_image
    (fun a _ => base.projection_open _ isOpen_interior) hcover
  set Kc : Set S := ⋃ a ∈ t, Kf a with hKc
  have hKcc : IsCompact Kc := htfin.isCompact_biUnion fun a ha => hKfc a (htA ha)
  have himg : IsCompact ((fun p : S × RealFibre => openMk P p.1 p.2) '' (Kc ×ˢ unitCube)) :=
    (hKcc.prod isCompact_unitCube).image (openMk_continuous P)
  have hclosed : IsClosed (openProjection P ⁻¹' A) :=
    hA.isClosed.preimage (openProjection_continuous P)
  refine himg.of_isClosed_subset hclosed ?_
  intro y hy
  obtain ⟨⟨z, τ⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ y
  obtain ⟨x0, rfl⟩ := torusMk_surjective τ
  have hy' : openMk P z (realCoordinates D x0) =
      DiagonalQuotient.quotient (CyclicFreeProduct D.affine.order) S (LatticeTorus K)
        (z, torusMk x0) := by
    unfold openMk AffineQuotient.orbitMk
    rw [LinearEquiv.symm_apply_apply]
  have hpz : base.projection z ∈ A := hy
  obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (hAt hpz)
  obtain ⟨k, hk, hkz⟩ := hza
  obtain ⟨g, hg⟩ := (base.orbit_fibres z k).mp hkz.symm
  obtain ⟨x', hx'⟩ := openMk_base P g z (realCoordinates D x0)
  obtain ⟨l, hl⟩ := exists_lattice_unitCube D x'
  refine ⟨(k, x' + realCoordinates D (latticeInclusion l)),
    ⟨Set.mem_biUnion ha (interior_subset hk), hl⟩, ?_⟩
  change openMk P k (x' + realCoordinates D (latticeInclusion l)) = _
  rw [openMk_lattice, ← hg, ← hx', hy']

end AnalyticAssembly

end RealizationFunctor
