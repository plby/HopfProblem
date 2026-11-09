/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Classification
import Lib.Topology.Covering.AffineRealization
import Lib.Topology.Covering.StabilizerNeighborhood

/-!
# Smooth structures on the quotients of finite affine torus data

A basis of the lattice `K` gives linear coordinates `ℝ ⊗ K ≃ ℝⁿ` (`realCoordinatesOfBasis`), one
global chart on `ℝ ⊗ K` and quotient charts on the torus `T = (ℝ ⊗ K)/K` for which the projection
is a local diffeomorphism (`torusCharts_local`).

Over a smooth base `S` with a smooth properly discontinuous `G`-action, and factor-free affine
data, the deck group acts freely, properly discontinuously and smoothly on `S × (ℝ ⊗ K)`; its
quotient charts give the deck quotient and the diagonal quotient `(S × T)/G` smooth structures for
which the projections from `S × (ℝ ⊗ K)` are local diffeomorphisms (`orbitCharts_local`), the
two-stage comparison is a diffeomorphism (`twoStage_smooth_actual`), and the maps induced by
isomorphisms of affine data and equivariant diffeomorphisms of bases are diffeomorphisms
(`orbitMap_smooth`, `deckOrbitMap_smooth`). The finite stabilizer charts are local
diffeomorphisms for any smooth structures making the relevant projections local diffeomorphisms
(`finiteChart_smooth_specialization`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff TensorProduct

universe u v w

namespace RealizationFunctor

namespace AffineQuotient

open MarkedLatticeExtension

/-! ### Linear coordinates -/

/-- The linear coordinates `ℝ ⊗ K ≃ ℝⁿ` of a basis of `K`. -/
def realCoordinatesOfBasis {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) :
    RealSpace K ≃ₜ (Fin n → ℝ) where
  toEquiv := (b.baseChange ℝ).equivFun.toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (b.baseChange ℝ).equivFun.toLinearMap
  continuous_invFun :=
    IsModuleTopology.continuous_of_linearMap (b.baseChange ℝ).equivFun.symm.toLinearMap

theorem realCoordinatesOfBasis_apply {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) (x : RealSpace K) :
    realCoordinatesOfBasis b x = (b.baseChange ℝ).equivFun x := rfl

/-- The global chart of `ℝ ⊗ K` given by the coordinates of a basis. -/
@[instance_reducible]
def realCharts {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) :
    ChartedSpace (Fin n → ℝ) (RealSpace K) :=
  (realCoordinatesOfBasis b).toOpenPartialHomeomorph.singletonChartedSpace (by simp)

theorem realCharts_chart {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) (x : RealSpace K) :
    letI := realCharts b
    chartAt (Fin n → ℝ) x = (realCoordinatesOfBasis b).toOpenPartialHomeomorph := rfl

section Coordinates

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
  [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] {n : ℕ}

/-- A map between spaces with global coordinate charts is smooth when its coordinate expression
is. -/
private theorem contMDiff_of_coordinates {M N E F : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (φ : M ≃ₜ E) (ψ : N ≃ₜ F) {f : M → N}
    (hf : ContDiff ℝ ∞ (ψ ∘ f ∘ φ.symm)) :
    letI := φ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    letI := ψ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  letI := φ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  letI := ψ.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  haveI := φ.toOpenPartialHomeomorph.isManifold_singleton (I := 𝓘(ℝ,E)) (n := ∞) (by simp)
  haveI := ψ.toOpenPartialHomeomorph.isManifold_singleton (I := 𝓘(ℝ,F)) (n := ∞) (by simp)
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · have : f = ψ.symm ∘ (ψ ∘ f ∘ φ.symm) ∘ φ := by funext x; simp
    rw [this]
    exact ψ.symm.continuous.comp (hf.continuous.comp φ.continuous)
  · simp only [extChartAt, OpenPartialHomeomorph.extend,
      OpenPartialHomeomorph.singletonChartedSpace_chartAt_eq]
    simp
    exact hf.contDiffOn

/-- Affine maps `x ↦ A x + c` between real spaces of lattices are smooth for the basis charts. -/
private theorem affine_contMDiff (bK : Module.Basis (Fin n) ℤ K) {m : ℕ}
    (bL : Module.Basis (Fin m) ℤ L) (A : RealSpace K →ₗ[ℝ] RealSpace L) (c : RealSpace L) :
    letI := realCharts bK; letI := realCharts bL
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin m → ℝ) ∞ (fun x => A x + c) := by
  apply contMDiff_of_coordinates
  let A' : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    (bL.baseChange ℝ).equivFun.toLinearMap ∘ₗ A ∘ₗ (bK.baseChange ℝ).equivFun.symm.toLinearMap
  have h : (realCoordinatesOfBasis bL ∘ (fun x => A x + c) ∘ (realCoordinatesOfBasis bK).symm) =
      fun y => A'.toContinuousLinearMap y + realCoordinatesOfBasis bL c := by
    funext y
    simp only [Function.comp_apply, realCoordinatesOfBasis_apply, map_add]
    rfl
  rw [h]
  exact A'.toContinuousLinearMap.contDiff.add contDiff_const

/-- The coordinates of a lattice vector are its integral coordinates. -/
private theorem coordinates_lattice (b : Module.Basis (Fin n) ℤ K) (k : K) :
    realCoordinatesOfBasis b (latticeInclusion k) = fun i => (b.repr k i : ℝ) := by
  funext i
  rw [realCoordinatesOfBasis_apply, latticeInclusion_apply, Module.Basis.equivFun_apply,
    Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]

/-- The space `ℝ ⊗ K` is Hausdorff. -/
private theorem realSpace_t2 (b : Module.Basis (Fin n) ℤ K) : T2Space (RealSpace K) :=
  (realCoordinatesOfBasis b).symm.t2Space

/-- The space `ℝ ⊗ K` is locally compact. -/
private theorem realSpace_locallyCompact (b : Module.Basis (Fin n) ℤ K) :
    LocallyCompactSpace (RealSpace K) :=
  (realCoordinatesOfBasis b).isOpenEmbedding.locallyCompactSpace

/-- Lattice vectors in a compact subset of `ℝ ⊗ K` are finitely many. -/
private theorem lattice_compact_finite (b : Module.Basis (Fin n) ℤ K) {C : Set (RealSpace K)}
    (hC : IsCompact C) : {k : K | latticeInclusion k ∈ C}.Finite := by
  obtain ⟨R, hR⟩ := (hC.image (realCoordinatesOfBasis b).continuous).isBounded.subset_closedBall 0
  have hfin : (Set.pi Set.univ fun _ : Fin n => Set.Icc (-⌈R⌉) ⌈R⌉ : Set (Fin n → ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun k : K => fun i => b.repr k i) ?_).subset ?_
  · intro k _ k' _ h
    exact b.repr.injective (Finsupp.ext fun i => congrFun h i)
  · intro k hk
    have hk' := hR ⟨_, hk, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, coordinates_lattice] at hk'
    intro i _
    have hi : |(b.repr k i : ℝ)| ≤ R := by
      have := norm_le_pi_norm (fun i => (b.repr k i : ℝ)) i
      rw [Real.norm_eq_abs] at this
      linarith
    have hc : R ≤ (⌈R⌉ : ℝ) := Int.le_ceil R
    rw [abs_le] at hi
    constructor
    · have : (-(⌈R⌉ : ℝ)) ≤ (b.repr k i : ℝ) := by linarith
      exact_mod_cast this
    · have : (b.repr k i : ℝ) ≤ (⌈R⌉ : ℝ) := by linarith
      exact_mod_cast this

/-- The lattice is a discrete subgroup of `ℝ ⊗ K`. -/
private theorem lattice_isDiscrete (b : Module.Basis (Fin n) ℤ K) :
    IsDiscrete ((latticeInclusion (K := K)).range : Set (RealSpace K)) := by
  haveI := realSpace_t2 b
  haveI := realSpace_locallyCompact b
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro _ ⟨k₀, rfl⟩
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (latticeInclusion k₀)
  have hfin := lattice_compact_finite b hVc
  let F : Set (RealSpace K) := latticeInclusion '' ({k : K | latticeInclusion k ∈ V} \ {k₀})
  have hF : IsClosed F := ((hfin.subset Set.sdiff_subset).image _).isClosed
  refine ⟨interior V ∩ Fᶜ, isOpen_interior.inter hF.isOpen_compl, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff, SetLike.mem_coe,
    AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨hzV, hzF⟩, k, rfl⟩
    by_contra hk
    exact hzF ⟨k, ⟨(interior_subset hzV : latticeInclusion k ∈ V), fun h => hk (by rw [Set.mem_singleton_iff.1 h])⟩, rfl⟩
  · rintro rfl
    refine ⟨⟨mem_interior_iff_mem_nhds.2 hV, ?_⟩, k₀, rfl⟩
    rintro ⟨k, ⟨_, hk⟩, hkk⟩
    exact hk (Set.mem_singleton_iff.2 (latticeInclusion_injective hkk))

/-- The torus projection is a quotient covering map for the lattice translations. -/
private theorem torusMk_covering (b : Module.Basis (Fin n) ℤ K) :
    IsQuotientCoveringMap (QuotientAddGroup.mk (s := (latticeInclusion (K := K)).range))
      (Multiplicative (latticeInclusion (K := K)).range) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm _ (lattice_isDiscrete b)).toMultiplicative _

/-- Lattice translations are smooth for the basis chart. -/
private theorem translation_contMDiff (b : Module.Basis (Fin n) ℤ K)
    (g : Multiplicative (latticeInclusion (K := K)).range) :
    letI := realCharts b
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) ∞ (fun x : RealSpace K => g • x) := by
  letI := realCharts b
  have h := affine_contMDiff b b LinearMap.id ((Multiplicative.toAdd g : (latticeInclusion (K := K)).range) : RealSpace K)
  refine h.congr fun x => ?_
  change ((Multiplicative.toAdd g : (latticeInclusion (K := K)).range) : RealSpace K) + x = x + _
  exact add_comm _ _

end Coordinates

/-- The quotient charts of the torus `(ℝ ⊗ K)/K` for the basis chart of `ℝ ⊗ K`. -/
@[instance_reducible]
def torusCharts {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) :
    ChartedSpace (Fin n → ℝ) (LatticeTorus K) :=
  letI := realCharts b
  CoveringQuotient.chartedSpace (E := Fin n → ℝ) (torusMk_covering b)

/-- The orbit map of a quotient covering by smooth deck transformations is a local
diffeomorphism for the quotient charts. -/
private theorem covering_project_isLocalDiffeomorph {E M Q G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Q] [Group G]
    [MulAction G M] {q : M → Q} (hq : IsQuotientCoveringMap q G)
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : M => g • x)) :
    letI := CoveringQuotient.chartedSpace (E := E) hq
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q := by
  let := CoveringQuotient.chartedSpace (E := E) hq
  intro x
  let Φ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M Q ∞ :=
    { toPartialEquiv := (CoveringQuotient.localInverse hq x).symm.toPartialEquiv
      open_source := (CoveringQuotient.localInverse hq x).open_target
      open_target := (CoveringQuotient.localInverse hq x).open_source
      contMDiffOn_toFun := by
        change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (CoveringQuotient.localInverse hq x).symm
          (CoveringQuotient.localInverse hq x).target
        rw [CoveringQuotient.localInverse_symm]
        exact (CoveringQuotient.contMDiff_project hq ∞ hG).contMDiffOn
      contMDiffOn_invFun :=
        CoveringQuotient.contMDiffOn_of_comp hq 𝓘(ℝ,E) ∞
          (CoveringQuotient.localInverse hq x).open_source
          (CoveringQuotient.contMDiffOn_lift hq ∞ hG x) }
  refine IsLocalDiffeomorphAt.of_eqOn Φ
    hq.isCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target ?_
  intro y _
  change q y = (CoveringQuotient.localInverse hq x).symm y
  rw [CoveringQuotient.localInverse_symm]

/-- The basis charts make `ℝ ⊗ K` and its torus manifolds, with the projection a local
diffeomorphism. -/
theorem torusCharts_local {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {n : ℕ} (b : Module.Basis (Fin n) ℤ K) :
    letI := realCharts b; letI := torusCharts b
    IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ (RealSpace K) ∧
    IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ (LatticeTorus K) ∧
    IsLocalDiffeomorph 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) ∞ (torusMk (K := K)) := by
  letI := realCharts b
  haveI : IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ (RealSpace K) :=
    (realCoordinatesOfBasis b).toOpenPartialHomeomorph.isManifold_singleton (by simp)
  exact ⟨inferInstance, CoveringQuotient.isManifold (torusMk_covering b) ∞ (translation_contMDiff b),
    covering_project_isLocalDiffeomorph (torusMk_covering b) (translation_contMDiff b)⟩

/-- A smooth base for finite affine data: a manifold structure on `S` for which the action is
smooth and properly discontinuous, and factor-freeness of the affine generators. -/
structure SmoothBase {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (a : ChartedSpace E S) : Prop where
  manifold : letI := a; IsManifold 𝓘(ℝ,E) ∞ S
  smooth : letI := a; ∀ g, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ρ g)
  proper : letI := MulAction.compHom S ρ; ProperlyDiscontinuousSMul (CyclicFreeProduct D.order) S
  free : ∀ i (j : ℕ), 0 < j → j < D.order i → ∀ x : LatticeTorus K,
    (affineGenerator D i ^ j) x ≠ x

section Deck

variable {K S : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem realAction_continuous (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) :
    Continuous (realAction D g) :=
  IsModuleTopology.continuous_of_linearMap (realAction D g).toLinearMap

private theorem deck_smul_apply (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (d : Deck D) (p : S × RealSpace K) :
    (letI := deckMulAction D ρ; d • p) = (ρ d.base p.1, realAction D d.base p.2 + d.shift) := rfl

private theorem affineTorusAction_mk' (D : FiniteAffineData K) (g : CyclicFreeProduct D.order)
    (x : RealSpace K) :
    affineTorusAction D g (torusMk x) = torusMk (realAction D g x) + affineCocycle D g := by
  rw [affineTorusAction_apply, torusLinearAction_mk]

/-- A free-product element fixing a point of `S × T` is trivial: it fixes a base point, so has
finite order, so is conjugate into a cyclic factor, whose nonidentity elements act freely on
the torus. -/
private theorem diagonal_eq_one (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a)
    (g : CyclicFreeProduct D.order) (z : S) (t : LatticeTorus K)
    (hz : ρ g z = z) (ht : affineTorusAction D g t = t) : g = 1 := by
  letI := MulAction.compHom S ρ
  haveI := h.proper
  have hfin : ((MulAction.stabilizer (CyclicFreeProduct D.order) z :
      Subgroup _) : Set (CyclicFreeProduct D.order)).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := CyclicFreeProduct D.order)
      isCompact_singleton isCompact_singleton).subset fun γ hγ => ⟨z, ⟨z, rfl, hγ⟩, rfl⟩
  have := hfin.to_subtype
  have hord : IsOfFinOrder g :=
    MonoidHom.isOfFinOrder (MulAction.stabilizer (CyclicFreeProduct D.order) z).subtype
      (isOfFinOrder_of_finite (⟨g, hz⟩ : MulAction.stabilizer (CyclicFreeProduct D.order) z))
  by_contra hne
  obtain ⟨i, c, u, hc, rfl⟩ := Monoid.CoprodI.nontrivial_torsion_conjugate_factor g hord hne
  haveI : NeZero (D.order i) := ⟨by have := D.order_ge_two i; omega⟩
  have hfix : affineTorusAction D (Monoid.CoprodI.of c) (affineTorusAction D u⁻¹ t) =
      affineTorusAction D u⁻¹ t := by
    have : affineTorusAction D (u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹)) t =
        affineTorusAction D u⁻¹ t := by
      rw [map_mul, Equiv.Perm.mul_apply, ht]
    rw [show u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹) = Monoid.CoprodI.of c * u⁻¹ by group,
      map_mul, Equiv.Perm.mul_apply] at this
    exact this
  rw [of_eq_cyclicGenerator_pow, map_pow, affineTorusAction_generator] at hfix
  have hval : (Multiplicative.toAdd c).val = 0 := by
    by_contra h0
    exact h.free i _ (Nat.pos_of_ne_zero h0) (ZMod.val_lt _) _ hfix
  apply hc
  rw [ZMod.val_eq_zero] at hval
  exact congrArg Multiplicative.ofAdd hval

/-- The deck group acts freely on `S × (ℝ ⊗ K)`. -/
private theorem deck_free (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a)
    (d : Deck D) (p : S × RealSpace K) (hd : (letI := deckMulAction D ρ; d • p) = p) : d = 1 := by
  rw [deck_smul_apply] at hd
  have h1 : ρ d.base p.1 = p.1 := congrArg Prod.fst hd
  have h2 : realAction D d.base p.2 + d.shift = p.2 := congrArg Prod.snd hd
  have hb : d.base = 1 := by
    refine diagonal_eq_one D ρ a h d.base p.1 (torusMk p.2) h1 ?_
    rw [affineTorusAction_mk', ← d.compatible, ← map_add, h2]
  have hs : d.shift = 0 := by
    rw [hb, realAction_one_apply] at h2
    exact add_eq_left.1 h2
  exact deck_ext hb hs

/-- The deck group acts properly discontinuously on `S × (ℝ ⊗ K)`. -/
private theorem deck_proper (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a) :
    letI := deckMulAction D ρ
    ProperlyDiscontinuousSMul (Deck D) (S × RealSpace K) := by
  letI := deckMulAction D ρ
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  letI := MulAction.compHom S ρ
  haveI := h.proper
  have hG₀ := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := CyclicFreeProduct D.order) (hK₁.image continuous_fst) (hK₂.image continuous_fst)
  let C : CyclicFreeProduct D.order → Set (RealSpace K) := fun g =>
    (fun q : RealSpace K × RealSpace K => q.1 - realAction D g q.2) ''
      ((Prod.snd '' K₂) ×ˢ (Prod.snd '' K₁))
  have hC : ∀ g, IsCompact (C g) := fun g =>
    ((hK₂.image continuous_snd).prod (hK₁.image continuous_snd)).image
      (continuous_fst.sub ((realAction_continuous D g).comp continuous_snd))
  have hfib : ∀ g, {d : Deck D | d.base = g ∧ d.shift ∈ C g}.Finite := by
    intro g
    obtain ⟨c₀, hc₀⟩ := torusMk_surjective (affineCocycle D g)
    let C' : Set (RealSpace K) := (fun y => y - c₀) '' C g
    have hC' : IsCompact C' := (hC g).image (continuous_id.sub continuous_const)
    refine ((lattice_compact_finite b hC').image
      (fun k => (⟨g, c₀ + latticeInclusion k, by
        rw [map_add, torusMk_latticeInclusion, add_zero, hc₀]⟩ : Deck D))).subset ?_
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
  change (ρ d.base p.1, realAction D d.base p.2 + d.shift) ∈ K₂ at hdp
  refine Set.mem_biUnion (x := d.base) ⟨ρ d.base p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩,
    ⟨_, hdp, rfl⟩⟩ ⟨rfl, ?_⟩
  refine ⟨(realAction D d.base p.2 + d.shift, p.2), ⟨⟨_, hdp, rfl⟩, ⟨p, hp, rfl⟩⟩, ?_⟩
  change realAction D d.base p.2 + d.shift - realAction D d.base p.2 = d.shift
  abel

/-- The deck group acts by continuous maps. -/
private theorem deck_continuousConstSMul (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a) :
    letI := deckMulAction D ρ
    ContinuousConstSMul (Deck D) (S × RealSpace K) := by
  letI := deckMulAction D ρ
  refine ⟨fun d => ?_⟩
  have hρ : Continuous (ρ d.base) := by
    letI := a
    exact (h.smooth d.base).continuous
  exact (hρ.comp continuous_fst).prodMk
    (((realAction_continuous D d.base).comp continuous_snd).add continuous_const)

/-- The deck quotient map is a quotient covering map. -/
private theorem deck_covering (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a) :
    letI := deckMulAction D ρ
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) (Deck D) := by
  letI := deckMulAction D ρ
  haveI := deck_continuousConstSMul D ρ a h
  haveI := deck_proper b D ρ a h
  haveI := realSpace_t2 b
  haveI := realSpace_locallyCompact b
  haveI : IsCancelSMul (Deck D) (S × RealSpace K) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun d p hd => deck_free D ρ a h d p hd
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The covering of the diagonal quotient by `S × (ℝ ⊗ K)`. -/
private theorem orbit_covering (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a) :
    letI := deckMulAction D ρ
    IsQuotientCoveringMap (⇑(quotientInStages D ρ) ∘
      Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) (Deck D) :=
  letI := deckMulAction D ρ
  (deck_covering b D ρ a h).homeomorph_comp (quotientInStages D ρ)

/-- The product of a manifold and a real lattice space is a manifold. -/
private theorem product_manifold (b : Module.Basis (Fin n) ℤ K) (a : ChartedSpace E S)
    (ha : letI := a; IsManifold 𝓘(ℝ,E) ∞ S) :
    letI := a; letI := realCharts b
    letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
    IsManifold 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (S × RealSpace K) := by
  letI := a; letI := realCharts b
  haveI : IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ (RealSpace K) :=
    (realCoordinatesOfBasis b).toOpenPartialHomeomorph.isManifold_singleton (by simp)
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,Fin n → ℝ)) S (RealSpace K)

/-- Deck transformations are smooth on `S × (ℝ ⊗ K)`. -/
private theorem deck_smooth (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S) (h : SmoothBase D ρ a)
    (d : Deck D) :
    letI := a; letI := realCharts b
    letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
    letI := deckMulAction D ρ
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (fun p : S × RealSpace K => d • p) := by
  letI := a; letI := realCharts b
  letI := deckMulAction D ρ
  rw [modelWithCornersSelf_prod]
  exact (h.smooth d.base).prodMap (affine_contMDiff b b (realAction D d.base).toLinearMap d.shift)

end Deck

/-- The quotient charts of the diagonal quotient `(S × T)/G`, through its covering by
`S × (ℝ ⊗ K)`. -/
@[instance_reducible]
def orbitCharts {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S)
    (h : SmoothBase D ρ a) : ChartedSpace (E × (Fin n → ℝ)) (Orbit D ρ) :=
  letI := a; letI := realCharts b
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  letI := deckMulAction D ρ
  CoveringQuotient.chartedSpace (E := E × (Fin n → ℝ)) (orbit_covering b D ρ a h)

private theorem orbitMk_eq {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :
    letI := deckMulAction D ρ
    (fun p : S × RealSpace K => orbitMk D ρ p.1 p.2) =
      ⇑(quotientInStages D ρ) ∘ Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) := by
  letI := deckMulAction D ρ
  funext p
  exact (quotientInStages_mk D ρ p.1 p.2).symm

/-- The diagonal quotient is a manifold whose projection from `S × (ℝ ⊗ K)` is a local
diffeomorphism. -/
theorem orbitCharts_local {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S)
    (h : SmoothBase D ρ a) :
    letI := a; letI := realCharts b; letI := orbitCharts b D ρ a h
    letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
    IsManifold 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (Orbit D ρ) ∧
    IsLocalDiffeomorph 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (fun p : S × RealSpace K => orbitMk D ρ p.1 p.2) := by
  letI := a; letI := realCharts b
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  haveI := product_manifold b a h.manifold
  letI := deckMulAction D ρ
  rw [orbitMk_eq]
  exact ⟨CoveringQuotient.isManifold (orbit_covering b D ρ a h) ∞ (deck_smooth b D ρ a h),
    covering_project_isLocalDiffeomorph (orbit_covering b D ρ a h) (deck_smooth b D ρ a h)⟩

private theorem orbitMk_surjective {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :
    Function.Surjective (fun p : S × RealSpace K => orbitMk D ρ p.1 p.2) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨x, hx⟩ := torusMk_surjective a.2
    exact ⟨(a.1, x), by change Quotient.mk _ (a.1, torusMk x) = Quotient.mk _ a; rw [hx]⟩

private theorem realEquiv_symm_apply_apply' {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    (e : K ≃+ L) (y : RealSpace L) : realEquiv e (realEquiv e.symm y) = y := by
  rw [← realEquiv_trans_apply, AddEquiv.symm_trans_self]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

/-- The product of a smooth base map and the real-linear extension of a lattice isomorphism is
smooth. -/
private theorem prodMap_contMDiff {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (bK : Module.Basis (Fin n) ℤ K) (bL : Module.Basis (Fin n) ℤ L)
    (aS : ChartedSpace E S) (aT : ChartedSpace F T) (e : K ≃+ L) (c : S → T)
    (hc : letI := aS; letI := aT; ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ c) :
    letI := aS; letI := aT; letI := realCharts bK; letI := realCharts bL
    letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
    letI : ChartedSpace (F × (Fin n → ℝ)) (T × RealSpace L) := prodChartedSpace _ _ _ _
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,F × (Fin n → ℝ)) ∞
      (Prod.map c (realEquiv e)) := by
  letI := aS; letI := aT; letI := realCharts bK; letI := realCharts bL
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  refine hc.prodMap ((affine_contMDiff bK bL (realEquiv e).toLinearMap 0).congr fun x => ?_)
  exact (add_zero _).symm

/-- The homeomorphism of diagonal quotients induced by an isomorphism of affine data and an
equivariant diffeomorphism of bases is a diffeomorphism. -/
theorem orbitMap_smooth {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (bK : Module.Basis (Fin n) ℤ K) (bL : Module.Basis (Fin n) ℤ L)
    {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D')
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T)
    (aS : ChartedSpace E S) (aT : ChartedSpace F T)
    (hS : SmoothBase D ρ aS) (hT : SmoothBase D' ρ' aT)
    (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z))
    (hbs : letI := aS; letI := aT; ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ b)
    (hbi : letI := aS; letI := aT; ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ b.symm) :
    letI := orbitCharts bK D ρ aS hS; letI := orbitCharts bL D' ρ' aT hT
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,F × (Fin n → ℝ)) ∞ (orbitMap f ρ ρ' b hb) ∧
    ContMDiff 𝓘(ℝ,F × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (orbitMap f ρ ρ' b hb).symm := by
  letI := aS; letI := aT; letI := realCharts bK; letI := realCharts bL
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  letI : ChartedSpace (F × (Fin n → ℝ)) (T × RealSpace L) := prodChartedSpace _ _ _ _
  letI := orbitCharts bK D ρ aS hS; letI := orbitCharts bL D' ρ' aT hT
  have hK := (orbitCharts_local bK D ρ aS hS).2
  have hL := (orbitCharts_local bL D' ρ' aT hT).2
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph _ _ _ hK (orbitMk_surjective D ρ) ?_
    have : (orbitMap f ρ ρ' b hb) ∘ (fun p : S × RealSpace K => orbitMk D ρ p.1 p.2) =
        (fun p : T × RealSpace L => orbitMk D' ρ' p.1 p.2) ∘
          Prod.map b (realEquiv f.lattice) := rfl
    rw [this]
    exact hL.contMDiff.comp (prodMap_contMDiff bK bL aS aT f.lattice b hbs)
  · refine contMDiff_of_comp_surjective_localDiffeomorph _ _ _ hL (orbitMk_surjective D' ρ') ?_
    have : (orbitMap f ρ ρ' b hb).symm ∘ (fun p : T × RealSpace L => orbitMk D' ρ' p.1 p.2) =
        (fun p : S × RealSpace K => orbitMk D ρ p.1 p.2) ∘
          Prod.map b.symm (realEquiv f.lattice.symm) := by
      funext p
      rw [Function.comp_apply, Homeomorph.symm_apply_eq]
      change orbitMk D' ρ' p.1 p.2 = orbitMk D' ρ' (b (b.symm p.1))
        (realEquiv f.lattice (realEquiv f.lattice.symm p.2))
      rw [b.apply_symm_apply, realEquiv_symm_apply_apply']
    rw [this]
    exact hK.contMDiff.comp (prodMap_contMDiff bL bK aT aS f.lattice.symm b.symm hbi)

/-- The deck quotient `(S × (ℝ ⊗ K))/Deck`. -/
abbrev DeckOrbit {K S : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :=
  letI := deckMulAction D ρ
  MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K)

/-- The quotient charts of the deck quotient. -/
@[instance_reducible]
def deckCharts {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S)
    (h : SmoothBase D ρ a) : ChartedSpace (E × (Fin n → ℝ)) (DeckOrbit D ρ) :=
  letI := a; letI := realCharts b
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  letI := deckMulAction D ρ
  CoveringQuotient.chartedSpace (E := E × (Fin n → ℝ)) (deck_covering b D ρ a h)

/-- For the quotient charts, the two-stage comparison is a diffeomorphism and the deck quotient
map is a local diffeomorphism. -/
theorem twoStage_smooth_actual {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℤ K) (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a : ChartedSpace E S)
    (h : SmoothBase D ρ a) :
    letI := deckCharts b D ρ a h; letI := orbitCharts b D ρ a h
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (quotientInStages D ρ) ∧
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (quotientInStages D ρ).symm ∧
    letI := a; letI := realCharts b
    letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
    letI := deckMulAction D ρ
    IsLocalDiffeomorph 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) := by
  letI := a; letI := realCharts b
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  letI := deckMulAction D ρ
  letI := deckCharts b D ρ a h; letI := orbitCharts b D ρ a h
  haveI := product_manifold b a h.manifold
  have hdeck : IsLocalDiffeomorph 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) :=
    covering_project_isLocalDiffeomorph (deck_covering b D ρ a h) (deck_smooth b D ρ a h)
  have horbit : IsLocalDiffeomorph 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (⇑(quotientInStages D ρ) ∘ Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) :=
    covering_project_isLocalDiffeomorph (orbit_covering b D ρ a h) (deck_smooth b D ρ a h)
  refine ⟨?_, ?_, hdeck⟩
  · exact contMDiff_of_comp_surjective_localDiffeomorph _ _ _ hdeck Quotient.mk_surjective
      horbit.contMDiff
  · refine contMDiff_of_comp_surjective_localDiffeomorph _ _ _ horbit
      ((quotientInStages D ρ).surjective.comp Quotient.mk_surjective) ?_
    have : (quotientInStages D ρ).symm ∘
        (⇑(quotientInStages D ρ) ∘ Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) =
        Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) := by
      funext p
      simp
    rw [this]
    exact hdeck.contMDiff

/-- The homeomorphism of deck quotients induced by an isomorphism of affine data and an
equivariant diffeomorphism of bases is a diffeomorphism. -/
theorem deckOrbitMap_smooth {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [LocallyCompactSpace S]
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (bK : Module.Basis (Fin n) ℤ K) (bL : Module.Basis (Fin n) ℤ L)
    {D : FiniteAffineData K} {D' : FiniteAffineData L} (f : AffineDataIso D D')
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T)
    (aS : ChartedSpace E S) (aT : ChartedSpace F T)
    (hS : SmoothBase D ρ aS) (hT : SmoothBase D' ρ' aT)
    (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z))
    (hbs : letI := aS; letI := aT; ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ b)
    (hbi : letI := aS; letI := aT; ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ b.symm) :
    letI := deckCharts bK D ρ aS hS; letI := deckCharts bL D' ρ' aT hT
    ContMDiff 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,F × (Fin n → ℝ)) ∞ (deckOrbitMap f ρ ρ' b hb) ∧
    ContMDiff 𝓘(ℝ,F × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞ (deckOrbitMap f ρ ρ' b hb).symm := by
  letI := aS; letI := aT; letI := realCharts bK; letI := realCharts bL
  letI : ChartedSpace (E × (Fin n → ℝ)) (S × RealSpace K) := prodChartedSpace _ _ _ _
  letI : ChartedSpace (F × (Fin n → ℝ)) (T × RealSpace L) := prodChartedSpace _ _ _ _
  letI := deckMulAction D ρ
  letI := deckMulAction D' ρ'
  letI := deckCharts bK D ρ aS hS; letI := deckCharts bL D' ρ' aT hT
  haveI := product_manifold bK aS hS.manifold
  haveI := product_manifold bL aT hT.manifold
  have hK : IsLocalDiffeomorph 𝓘(ℝ,E × (Fin n → ℝ)) 𝓘(ℝ,E × (Fin n → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) :=
    covering_project_isLocalDiffeomorph (deck_covering bK D ρ aS hS) (deck_smooth bK D ρ aS hS)
  have hL : IsLocalDiffeomorph 𝓘(ℝ,F × (Fin n → ℝ)) 𝓘(ℝ,F × (Fin n → ℝ)) ∞
      (Quotient.mk (MulAction.orbitRel (Deck D') (T × RealSpace L))) :=
    covering_project_isLocalDiffeomorph (deck_covering bL D' ρ' aT hT) (deck_smooth bL D' ρ' aT hT)
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph _ _ _ hK Quotient.mk_surjective ?_
    have : (deckOrbitMap f ρ ρ' b hb) ∘ Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) =
        Quotient.mk (MulAction.orbitRel (Deck D') (T × RealSpace L)) ∘
          Prod.map b (realEquiv f.lattice) := rfl
    rw [this]
    exact hL.contMDiff.comp (prodMap_contMDiff bK bL aS aT f.lattice b hbs)
  · refine contMDiff_of_comp_surjective_localDiffeomorph _ _ _ hL Quotient.mk_surjective ?_
    have : (deckOrbitMap f ρ ρ' b hb).symm ∘
        Quotient.mk (MulAction.orbitRel (Deck D') (T × RealSpace L)) =
        Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) ∘
          Prod.map b.symm (realEquiv f.lattice.symm) := by
      funext p
      rw [Function.comp_apply, Homeomorph.symm_apply_eq]
      change Quotient.mk _ p = Quotient.mk _ (b (b.symm p.1),
        realEquiv f.lattice (realEquiv f.lattice.symm p.2))
      rw [b.apply_symm_apply, realEquiv_symm_apply_apply']
    rw [this]
    exact hK.contMDiff.comp (prodMap_contMDiff bL bK aT aS f.lattice.symm b.symm hbi)

/-- A map which agrees near a point with a local diffeomorphism at that point is a local
diffeomorphism there. -/
private theorem isLocalDiffeomorphAt_of_eventuallyEq {E F M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N] {f g : M → N} {y : M}
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g y) (hfg : f =ᶠ[𝓝 y] g) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f y := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := hg.exists_partialDiffeomorph
  obtain ⟨O, hOf, hO, hyO⟩ := eventually_nhds_iff.1 hfg
  let Ψ : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M N ∞ :=
    { toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen O hO).toPartialEquiv
      open_source := (Φ.toOpenPartialHomeomorph.restrOpen O hO).open_source
      open_target := (Φ.toOpenPartialHomeomorph.restrOpen O hO).open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun z hz => hz.1
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun z hz => hz.1 }
  exact IsLocalDiffeomorphAt.of_eqOn Ψ ⟨hyΦ, hyO⟩ fun z hz => (hOf z hz.2).trans (hΦ hz.1)

/-- The finite stabilizer chart `(U × F)/H → (B × F)/G` is a local diffeomorphism for any smooth
structures making the inclusion and both quotient maps local diffeomorphisms: locally it is
`q_G ∘ incl ∘ q_H⁻¹`. -/
theorem finiteChart_smooth_specialization {G B F : Type u} [Group G]
    [TopologicalSpace B] [TopologicalSpace F] [MulAction G B] [MulAction G F]
    [ContinuousConstSMul G B] [ContinuousConstSMul G F]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : B) (U : StabilizerNeighborhood.Neighborhood G B p)
    (a : ChartedSpace E (B × F)) (c : ChartedSpace E (DiagonalQuotient.Space G B F))
    (b : ChartedSpace E (U.domain × F))
    (d : ChartedSpace E (DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F)) :
    letI := a; letI := b; letI := c; letI := d
    letI : ContinuousConstSMul (MulAction.stabilizer G p) F := ⟨fun g => continuous_const_smul g.val⟩
    IsManifold 𝓘(ℝ,E) ∞ (B × F) → IsManifold 𝓘(ℝ,E) ∞ (U.domain × F) →
    IsManifold 𝓘(ℝ,E) ∞ (DiagonalQuotient.Space G B F) →
    IsManifold 𝓘(ℝ,E) ∞ (DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : U.domain × F => (x.1.val,x.2)) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (DiagonalQuotient.quotient G B F) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun x => ((StabilizerNeighborhood.chart G B p U F) x).val) := by
  letI := a; letI := b; letI := c; letI := d
  intro _ _ _ _ hu hq hp y
  obtain ⟨x, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ y
  let pinv := (hp x).localInverse
  have hinv : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ pinv
      (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F x) :=
    (hp x).localInverse_isLocalDiffeomorphAt
  have hx : pinv (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F x) = x :=
    (hp x).localInverse_left_inv (hp x).localInverse_mem_target
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (DiagonalQuotient.quotient G B F ∘ fun x : U.domain × F => (x.1.val,x.2))
      (pinv (DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F x)) := by
    rw [hx]
    exact (hu x).comp (hg := hq _)
  refine isLocalDiffeomorphAt_of_eventuallyEq (hinv.comp (hg := h2)) ?_
  filter_upwards [(hp x).localInverse_eventuallyEq_right] with z hz
  change ((StabilizerNeighborhood.chart G B p U F) z).val =
    DiagonalQuotient.quotient G B F ((pinv z).1.val, (pinv z).2)
  have hz' : DiagonalQuotient.quotient (MulAction.stabilizer G p) U.domain F (pinv z) = z := hz
  conv_lhs => rw [← hz']
  rfl

end AffineQuotient

end RealizationFunctor
