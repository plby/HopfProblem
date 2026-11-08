/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.GroupTheory.AffineLatticeExtension.Classification
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.Topology.Covering.FreeProductDiagonal
import Lib.Geometry.Manifold.LocalDiffeomorph
import Lib.Geometry.Manifold.ContMDiff.Descent

/-!
# Quotients of finite affine torus data

Let `D` be finite affine data on a lattice `K`: automorphisms `A_i` of order dividing `m_i` with
invariant vectors `v_i`, so that `g_i [x] = [A_i x + v_i / m_i]` define an action of
`G = C_{m_1} * C_{m_2}` on the torus `T = (ℝ ⊗ K)/K`.

* If an `A_i`-invariant integral character takes a value prime to `m_i` on `v_i`, the nonidentity
  powers of `g_i` below `m_i` act freely (`finiteAffine_factor_free`).
* A free product acting properly discontinuously on a locally compact Hausdorff base, and freely
  factor by factor on a smooth manifold over it, has a smooth quotient manifold with local
  diffeomorphic orbit map (`affine_quotient_manifold`).
* The quotient of `S × (ℝ ⊗ K)` by the deck group is the quotient of `S × T` by `G`
  (`quotientInStages`), compatibly with projections and smooth structures.
* Isomorphisms of affine data together with equivariant base homeomorphisms induce homeomorphisms
  of these quotients, functorially and naturally for the two-stage comparison and for the
  finite stabilizer charts (`orbitMap`, `deckOrbitMap`, `diagonalFibreMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff

universe u v w

namespace RealizationFunctor

namespace AffineQuotient

open MarkedLatticeExtension

/-! ### Freeness of the cyclic factors -/

private theorem character_pow_invariant {K : Type u} [AddCommGroup K] {χ : K →+ ℤ} {A : Aut K}
    (hA : ∀ k, χ (A k) = χ k) (j : ℕ) (k : K) : χ ((A ^ j) k) = χ k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', LinearEquiv.mul_apply, hA, ih]

/-- If an `A_i`-invariant integral character takes a value prime to `m_i` on `v_i`, then
`g_i^j` has no fixed point on the torus for `0 < j < m_i`. -/
theorem finiteAffine_factor_free {K : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (D : FiniteAffineData K)
    (hcharge : ∀ i : Fin 2, ∃ χ : K →+ ℤ,
      (∀ x : K, χ (D.linear i x) = χ x) ∧ Int.gcd (χ (D.vector i)) (D.order i) = 1)
    (i : Fin 2) (j : ℕ) (hj : 0 < j) (hjm : j < D.order i)
    (x : LatticeTorus K) : (affineGenerator D i ^ j) x ≠ x := by
  obtain ⟨χ, hinv, hcop⟩ := hcharge i
  intro hx
  have h0 : (D.order i : ℝ) ≠ 0 := by have := D.order_ge_two i; positivity
  obtain ⟨y, rfl⟩ := torusMk_surjective x
  rw [affineGenerator_pow_mk] at hx
  have hmem : torusMk (realEquiv (D.linear i ^ j).toAddEquiv y + (j : ℝ) • affineShift D i - y)
      = 0 := by
    rw [map_sub, hx, sub_self]
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff _).1 hmem
  have hc := congrArg (realCharacter χ) hk
  rw [map_sub, map_add, map_smul,
    realCharacter_realEquiv χ _ (character_pow_invariant hinv j), affineShift, map_smul] at hc
  simp only [latticeInclusion_apply, realCharacter_tmul, one_mul, smul_eq_mul,
    add_sub_cancel_left] at hc
  have hz : ((D.order i : ℤ) * χ k : ℤ) = (j : ℤ) * χ (D.vector i) := by
    have : ((D.order i : ℤ) * χ k : ℝ) = ((j : ℤ) * χ (D.vector i) : ℝ) := by
      push_cast
      rw [hc]
      field_simp
    exact_mod_cast this
  have hd : (D.order i : ℤ) ∣ χ (D.vector i) * j := ⟨χ k, by rw [mul_comm _ (j : ℤ), ← hz]⟩
  have hdj := Int.dvd_of_dvd_mul_right_of_gcd_one hd (by rw [Int.gcd_comm]; exact hcop)
  have hdj' : D.order i ∣ j := by exact_mod_cast hdj
  exact absurd (Nat.le_of_dvd hj hdj') (by omega)

/-! ### Quotient manifolds of free products acting over a base -/

section Separation

variable {G : Type u} [Group G] {B X : Type w} [TopologicalSpace B] [TopologicalSpace X]
  [MulAction G B] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyCompactSpace B] [ProperlyDiscontinuousSMul G B] [T2Space X]

/-- The orbit space of an action on a Hausdorff space is Hausdorff when the action covers a
properly discontinuous action on a locally compact space: two points in different orbits are
separated by excluding the finitely many group elements moving a compact neighbourhood of one
image to meet a compact neighbourhood of the other. -/
private theorem t2_orbit_of_proper_base (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : G) (x : X), p (g • x) = g • p x) :
    T2Space (MulAction.orbitRel.Quotient G X) := by
  rw [t2Space_iff_nhds]
  intro qx qy hne
  induction qx using Quotient.inductionOn with
  | h x =>
  induction qy using Quotient.inductionOn with
  | h y =>
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds (p x)
  obtain ⟨V', hV'c, hV'⟩ := exists_compact_mem_nhds (p y)
  let Γ₀ := {γ : G | ((γ • ·) '' V ∩ V').Nonempty}
  have hfin : Γ₀.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hVc hV'c
  have : Finite Γ₀ := hfin.to_subtype
  have hsep : ∀ γ : Γ₀, γ.1 • x ≠ y := fun γ h =>
    hne (Quotient.sound ⟨γ.1⁻¹, by subst h; exact inv_smul_smul γ.1 x⟩)
  choose U W hU hW hUW using fun γ : Γ₀ => t2_separation_nhds (hsep γ)
  let U₀ : Set X := p ⁻¹' V ∩ ⋂ γ : Γ₀, (γ.1 • ·) ⁻¹' U γ
  let W₀ : Set X := p ⁻¹' V' ∩ ⋂ γ : Γ₀, W γ
  have hU₀ : U₀ ∈ 𝓝 x := Filter.inter_mem (hp.continuousAt hV)
    (Filter.iInter_mem.2 fun γ => (continuous_const_smul γ.1).continuousAt (hU γ))
  have hW₀ : W₀ ∈ 𝓝 y := Filter.inter_mem (hp.continuousAt hV')
    (Filter.iInter_mem.2 fun γ => hW γ)
  have hdisj : Disjoint (Quotient.mk (MulAction.orbitRel G X) '' U₀)
      (Quotient.mk (MulAction.orbitRel G X) '' W₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
    obtain ⟨γ, hγ⟩ := Quotient.exact hwu
    change γ • u = w at hγ
    have hγ₀ : γ ∈ Γ₀ := ⟨p w, ⟨p u, hu.1, by show γ • p u = p w; rw [← heq, hγ]⟩, hw.1⟩
    have h1 : γ • u ∈ U ⟨γ, hγ₀⟩ := (Set.mem_iInter.1 hu.2) ⟨γ, hγ₀⟩
    have h2 : w ∈ W ⟨γ, hγ₀⟩ := (Set.mem_iInter.1 hw.2) ⟨γ, hγ₀⟩
    rw [hγ] at h1
    exact (hUW ⟨γ, hγ₀⟩).le_bot ⟨h1, h2⟩
  have ho := (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := X)).isOpenMap
  exact ⟨_, ho.image_mem_nhds hU₀, _, ho.image_mem_nhds hW₀, hdisj⟩

end Separation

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

/-- A free product acting properly discontinuously on a locally compact Hausdorff base `B`, and
by smooth maps on a Hausdorff second-countable manifold `X` over `B` with every factor acting
freely, has a Hausdorff second-countable smooth quotient manifold `X/G` whose orbit map is a
local diffeomorphism. -/
theorem affine_quotient_manifold
    {ι : Type u} {H : ι → Type v} [∀ i, Group (H i)]
    {B X : Type w} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MulAction (Monoid.CoprodI H) B] [MulAction (Monoid.CoprodI H) X]
    [ContinuousConstSMul (Monoid.CoprodI H) B]
    [ContinuousConstSMul (Monoid.CoprodI H) X]
    [ProperlyDiscontinuousSMul (Monoid.CoprodI H) B]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (p : X → B) (hp : Continuous p)
    (heq : ∀ (g : Monoid.CoprodI H) (x : X), p (g • x) = g • p x)
    (hfactor : ∀ i (h : H i) (x : X), Monoid.CoprodI.of (M := H) h • x = x → h = 1)
    (hsmooth : ∀ g : Monoid.CoprodI H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : X => g • x)) :
    ∃ c : ChartedSpace E (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X),
      letI := c
      IsManifold 𝓘(ℝ,E) ∞ (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X) ∧
      T2Space (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X) ∧
      SecondCountableTopology (MulAction.orbitRel.Quotient (Monoid.CoprodI H) X) ∧
      IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Quotient.mk (MulAction.orbitRel (Monoid.CoprodI H) X)) := by
  have hq := FreeProductDiagonal.quotient_cover p hp heq hfactor
  refine ⟨CoveringQuotient.chartedSpace (E := E) hq, CoveringQuotient.isManifold hq ∞ hsmooth,
    t2_orbit_of_proper_base p hp heq, ?_, covering_project_isLocalDiffeomorph hq hsmooth⟩
  exact (MulAction.isOpenQuotientMap_quotientMk (Γ := Monoid.CoprodI H) (T := X)).isQuotientMap
    |>.secondCountableTopology
      (MulAction.isOpenQuotientMap_quotientMk (Γ := Monoid.CoprodI H) (T := X)).isOpenMap

/-! ### The quotient in two stages -/

/-- Two quotient maps out of one space with the same fibres give a homeomorphism of their
targets compatible with the two maps. -/
private def quotientComparison {X Q₁ Q₂ : Type*} [TopologicalSpace X] [TopologicalSpace Q₁]
    [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂} (h₁ : IsQuotientMap q₁)
    (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c) : Q₁ ≃ₜ Q₂ where
  toFun y := q₂ (surjInv h₁.surjective y)
  invFun y := q₁ (surjInv h₂.surjective y)
  left_inv y := by
    change q₁ (surjInv h₂.surjective (q₂ (surjInv h₁.surjective y))) = y
    rw [(h _ _).2 (surjInv_eq h₂.surjective _), surjInv_eq h₁.surjective]
  right_inv y := by
    change q₂ (surjInv h₁.surjective (q₁ (surjInv h₂.surjective y))) = y
    rw [(h _ _).1 (surjInv_eq h₁.surjective _), surjInv_eq h₂.surjective]
  continuous_toFun := by
    rw [h₁.continuous_iff]
    refine h₂.continuous.congr fun x => ?_
    exact ((h _ _).1 (surjInv_eq h₁.surjective (q₁ x))).symm
  continuous_invFun := by
    rw [h₂.continuous_iff]
    refine h₁.continuous.congr fun x => ?_
    exact ((h _ _).2 (surjInv_eq h₂.surjective (q₂ x))).symm

private theorem quotientComparison_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : quotientComparison h₁ h₂ h (q₁ x) = q₂ x :=
  (h _ _).1 (surjInv_eq h₁.surjective (q₁ x))

private theorem quotientComparison_symm_apply {X Q₁ Q₂ : Type*} [TopologicalSpace X]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] {q₁ : X → Q₁} {q₂ : X → Q₂}
    (h₁ : IsQuotientMap q₁) (h₂ : IsQuotientMap q₂) (h : ∀ a c, q₁ a = q₁ c ↔ q₂ a = q₂ c)
    (x : X) : (quotientComparison h₁ h₂ h).symm (q₂ x) = q₁ x :=
  (h _ _).2 (surjInv_eq h₂.surjective (q₂ x))

section TwoStage

variable {K S : Type u} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
  [TopologicalSpace S]

/-- The torus projection `ℝ ⊗ K → T` is an open quotient map. -/
private theorem torusMk_isOpenQuotientMap :
    IsOpenQuotientMap (torusMk (K := K)) :=
  QuotientAddGroup.isOpenQuotientMap_mk

/-- The map `S × (ℝ ⊗ K) → (S × T)/G`, `(z, x) ↦ [z, [x]]`. -/
private def stageMap (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :
    S × RealSpace K →
      (letI := MulAction.compHom S ρ
       letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
       DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K)) :=
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  fun p => DiagonalQuotient.quotient (CyclicFreeProduct D.order) S (LatticeTorus K)
    (p.1, torusMk p.2)

private theorem affineTorusAction_mk (D : FiniteAffineData K) (g : CyclicFreeProduct D.order)
    (x : RealSpace K) :
    affineTorusAction D g (torusMk x) = torusMk (realAction D g x) + affineCocycle D g := by
  rw [affineTorusAction_apply, torusLinearAction_mk]

/-- Two points of `S × (ℝ ⊗ K)` have the same image in `(S × T)/G` exactly when they lie in
one deck orbit. -/
private theorem stageMap_eq_iff (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) (a c : S × RealSpace K) :
    stageMap D ρ a = stageMap D ρ c ↔
      (letI := deckMulAction D ρ; ∃ d : Deck D, d • c = a) := by
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  letI := deckMulAction D ρ
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (DiagonalQuotient.quotient_eq_iff _ _ _ _ _).1 h
    have h1 : ρ g c.1 = a.1 := congrArg Prod.fst hg
    have h2 : affineTorusAction D g (torusMk c.2) = torusMk a.2 := congrArg Prod.snd hg
    rw [affineTorusAction_mk] at h2
    refine ⟨⟨g, a.2 - realAction D g c.2, ?_⟩, ?_⟩
    · rw [map_sub, ← h2]
      abel
    · change (ρ g c.1, realAction D g c.2 + (a.2 - realAction D g c.2)) = a
      rw [h1, add_sub_cancel]
  · rintro ⟨d, rfl⟩
    apply (DiagonalQuotient.quotient_eq_iff _ _ _ _ _).2
    refine ⟨d.base, ?_⟩
    change (ρ d.base c.1, affineTorusAction D d.base (torusMk c.2)) =
      (ρ d.base c.1, torusMk (realAction D d.base c.2 + d.shift))
    rw [affineTorusAction_mk, map_add, d.compatible]

private theorem stageMap_continuous (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) : Continuous (stageMap D ρ) :=
  continuous_quot_mk.comp (continuous_fst.prodMk
    ((QuotientAddGroup.continuous_mk).comp continuous_snd))

private theorem stageMap_isQuotientMap (D : FiniteAffineData K)
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) : IsQuotientMap (stageMap D ρ) := by
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  have h1 : IsOpenQuotientMap (Prod.map (id : S → S) (torusMk (K := K))) :=
    IsOpenQuotientMap.id.prodMap torusMk_isOpenQuotientMap
  have h2 : IsQuotientMap (DiagonalQuotient.quotient (CyclicFreeProduct D.order) S
      (LatticeTorus K)) := DiagonalQuotient.quotient_isQuotientMap _ _ _
  exact h2.comp h1.isQuotientMap

end TwoStage

/-- The deck quotient of `S × (ℝ ⊗ K)` is the diagonal quotient of `S × T` by `G`,
`[z, x] ↦ [z, [x]]`. -/
def quotientInStages {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :
    letI := deckMulAction D ρ
    letI := MulAction.compHom S ρ
    letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
    MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K) ≃ₜ
      DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K) :=
  letI := deckMulAction D ρ
  quotientComparison isQuotientMap_quotient_mk' (stageMap_isQuotientMap D ρ) (fun a c => by
    change Quotient.mk _ a = Quotient.mk _ c ↔ _
    rw [Quotient.eq, stageMap_eq_iff]
    rfl)

theorem quotientInStages_mk {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (z : S) (x : RealSpace K) :
    letI := deckMulAction D ρ
    letI := MulAction.compHom S ρ
    letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
    quotientInStages D ρ (Quotient.mk _ (z,x)) =
      DiagonalQuotient.quotient (CyclicFreeProduct D.order) S (LatticeTorus K) (z,torusMk x) :=
  quotientComparison_apply _ _ _ (z, x)

theorem quotientInStages_over {K S B : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S] [TopologicalSpace B]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (p : S → B) (h : ∀ g z, p (ρ g z) = p z)
    (p₁ : letI := deckMulAction D ρ
      MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K) → B)
    (p₂ : letI := MulAction.compHom S ρ
      letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
      DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K) → B)
    (h₁ : ∀ z x, p₁ (Quotient.mk _ (z,x)) = p z)
    (h₂ : ∀ z x, p₂ (Quotient.mk _ (z,torusMk x)) = p z) :
    p₂ ∘ quotientInStages D ρ = p₁ := by
  letI := deckMulAction D ρ
  funext q
  induction q using Quotient.inductionOn with
  | h a =>
    rw [Function.comp_apply, quotientInStages_mk]
    exact (h₂ a.1 a.2).trans (h₁ a.1 a.2).symm

/-- The two-stage comparison is a diffeomorphism for any smooth structures making the two
quotient maps and the torus projection local diffeomorphisms. -/
theorem quotientInStages_smooth {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI := deckMulAction D ρ
    letI := MulAction.compHom S ρ
    letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
    ∀ (a : ChartedSpace E (S × RealSpace K)) (b : ChartedSpace E (S × LatticeTorus K))
      (c : ChartedSpace E (MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K)))
      (d : ChartedSpace E (DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K))),
    letI := a; letI := b; letI := c; letI := d
    IsManifold 𝓘(ℝ,E) ∞ (S × RealSpace K) → IsManifold 𝓘(ℝ,E) ∞ (S × LatticeTorus K) →
    IsManifold 𝓘(ℝ,E) ∞ (MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K)) →
    IsManifold 𝓘(ℝ,E) ∞ (DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K)) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K))) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (DiagonalQuotient.quotient (CyclicFreeProduct D.order) S (LatticeTorus K)) →
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun p : S × RealSpace K => (p.1,torusMk p.2)) →
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (quotientInStages D ρ) ∧
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (quotientInStages D ρ).symm := by
  letI := deckMulAction D ρ
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  intro a b c d _ _ _ _ hdeck hdiag htorus
  have hcomp : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (stageMap D ρ) := fun x =>
    (htorus x).comp (hg := hdiag _)
  have hsurj : Function.Surjective (stageMap D ρ) := (stageMap_isQuotientMap D ρ).surjective
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) 𝓘(ℝ,E) hdeck
      Quotient.mk_surjective ?_
    have : (quotientInStages D ρ) ∘ Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) =
        stageMap D ρ := funext fun x => quotientInStages_mk D ρ x.1 x.2
    rw [this]
    exact hcomp.contMDiff
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) 𝓘(ℝ,E) hcomp hsurj ?_
    have : (quotientInStages D ρ).symm ∘ stageMap D ρ =
        Quotient.mk (MulAction.orbitRel (Deck D) (S × RealSpace K)) :=
      funext fun x => quotientComparison_symm_apply _ _ _ x
    rw [this]
    exact hdeck.contMDiff

/-! ### Functoriality -/

/-- The orbit spaces of two actions are homeomorphic through an equivariant homeomorphism along
a group isomorphism. -/
private def orbitHomeomorph {G G' X X' : Type*} [Group G] [Group G'] [MulAction G X]
    [MulAction G' X'] [TopologicalSpace X] [TopologicalSpace X'] (φ : G ≃* G') (h : X ≃ₜ X')
    (comm : ∀ (g : G) (x : X), h (g • x) = φ g • h x) :
    MulAction.orbitRel.Quotient G X ≃ₜ MulAction.orbitRel.Quotient G' X' :=
  Homeomorph.Quotient.congr h fun x y => by
    change (∃ g : G, g • y = x) ↔ (∃ g' : G', g' • h y = h x)
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨φ g, (comm g y).symm⟩
    · rintro ⟨g', hg'⟩
      refine ⟨φ.symm g', h.injective ?_⟩
      rw [comm, MulEquiv.apply_symm_apply, hg']

private theorem orbitHomeomorph_mk {G G' X X' : Type*} [Group G] [Group G'] [MulAction G X]
    [MulAction G' X'] [TopologicalSpace X] [TopologicalSpace X'] (φ : G ≃* G') (h : X ≃ₜ X')
    (comm : ∀ (g : G) (x : X), h (g • x) = φ g • h x) (x : X) :
    orbitHomeomorph φ h comm (Quotient.mk _ x) = Quotient.mk _ (h x) := rfl

/-- The homeomorphism of tori induced by a lattice isomorphism. -/
private def torusHomeomorph {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (e : K ≃+ L) :
    LatticeTorus K ≃ₜ LatticeTorus L :=
  Homeomorph.Quotient.congr (realHomeomorph e) fun x y => by
    rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    change -x + y ∈ (latticeInclusion (K := K)).range ↔
      -(realEquiv e x) + realEquiv e y ∈ (latticeInclusion (K := L)).range
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨e k, ?_⟩
      rw [← realEquiv_latticeInclusion, hk, map_add, map_neg]
    · rintro ⟨l, hl⟩
      refine ⟨e.symm l, (realEquiv e).injective ?_⟩
      rw [realEquiv_latticeInclusion, AddEquiv.apply_symm_apply, hl, map_add, map_neg]

private theorem torusHomeomorph_mk {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L] (e : K ≃+ L)
    (x : RealSpace K) : torusHomeomorph e (torusMk x) = torusMk (realEquiv e x) := rfl

private theorem realEquiv_refl_apply' {K : Type u} [AddCommGroup K] (x : RealSpace K) :
    realEquiv (AddEquiv.refl K) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k => simp [realEquiv_apply_tmul]
  | add x y hx hy => rw [map_add, hx, hy]

private theorem cast_cyclicGenerator' {m m' : Fin 2 → ℕ} (h : m = m') (i : Fin 2) :
    MulEquiv.cast (M := CyclicFreeProduct) h (cyclicGenerator m i) = cyclicGenerator m' i := by
  subst h; rfl

section Iso

variable {K L : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {D : FiniteAffineData K} {D' : FiniteAffineData L}

private theorem latticeAction_comm (f : AffineDataIso D D') (g : CyclicFreeProduct D.order)
    (k : K) :
    f.lattice (latticeAction D g k) =
      latticeAction D' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (f.lattice k) := by
  induction g using cyclicFreeProduct_induction D.order_ge_two generalizing k with
  | h1 => rw [map_one, map_one, map_one]; rfl
  | hgen i =>
    rw [latticeAction_generator, cast_cyclicGenerator' f.order_eq, latticeAction_generator,
      f.linear_comm]
  | hmul a b ha hb =>
    rw [map_mul, map_mul, map_mul, LinearEquiv.mul_apply, ha, hb, LinearEquiv.mul_apply]

private theorem realAction_comm (f : AffineDataIso D D') (g : CyclicFreeProduct D.order)
    (x : RealSpace K) :
    realEquiv f.lattice (realAction D g x) =
      realAction D' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g)
        (realEquiv f.lattice x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    simp only [realAction, realEquiv_apply_tmul, LinearEquiv.coe_toAddEquiv]
    exact congrArg (r ⊗ₜ[ℤ] ·) (latticeAction_comm f g k)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The torus map of an isomorphism of affine data intertwines the two affine actions. -/
private theorem torusHomeomorph_equivariant (f : AffineDataIso D D')
    (g : CyclicFreeProduct D.order) (t : LatticeTorus K) :
    torusHomeomorph f.lattice (affineTorusAction D g t) =
      affineTorusAction D' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g)
        (torusHomeomorph f.lattice t) := by
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D g)
  let d : Deck D := ⟨g, c, hc⟩
  have hd : torusMk (realEquiv f.lattice c) =
      affineCocycle D' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) := by
    have := (deckMap f d).compatible
    rw [(deckMap_coordinates f d).1] at this
    exact this
  rw [affineTorusAction_mk, ← hc, ← map_add, torusHomeomorph_mk, torusHomeomorph_mk,
    affineTorusAction_mk, map_add, realAction_comm, map_add, hd]

end Iso

/-- The diagonal quotient `(S × T)/G` of finite affine data. -/
abbrev Orbit {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :=
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  DiagonalQuotient.Space (CyclicFreeProduct D.order) S (LatticeTorus K)

/-- The class `[z, [x]]` in the diagonal quotient. -/
def orbitMk {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (z : S) (x : RealSpace K) : Orbit D ρ :=
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  DiagonalQuotient.quotient (CyclicFreeProduct D.order) S (LatticeTorus K) (z,torusMk x)

/-- An isomorphism of affine data and an equivariant base homeomorphism induce a homeomorphism
of diagonal quotients, `[z, [x]] ↦ [b z, [u x]]`. -/
def orbitMap {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T) (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z)) :
    Orbit D ρ ≃ₜ Orbit D' ρ' :=
  letI := MulAction.compHom S ρ
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D)
  letI := MulAction.compHom T ρ'
  letI := MulAction.compHom (LatticeTorus L) (affineTorusAction D')
  orbitHomeomorph (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq)
    (b.prodCongr (torusHomeomorph f.lattice)) fun g p =>
      Prod.ext (hb g p.1) (torusHomeomorph_equivariant f g p.2)

theorem orbitMap_mk {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T) (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z))
    (z : S) (x : RealSpace K) :
    orbitMap f ρ ρ' b hb (orbitMk D ρ z x) = orbitMk D' ρ' (b z) (realEquiv f.lattice x) := rfl

theorem orbitMap_identity {K S : Type u} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] [TopologicalSpace S]
    (D : FiniteAffineData K) (ρ : CyclicFreeProduct D.order →* Equiv.Perm S) :
    orbitMap (AffineDataIso.refl D) ρ ρ (Homeomorph.refl S) (fun _ _ => rfl) =
      Homeomorph.refl (Orbit D ρ) := by
  ext q
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨z, t⟩ := a
    obtain ⟨x, rfl⟩ := torusMk_surjective t
    change orbitMk D ρ z (realEquiv (AddEquiv.refl K) x) = orbitMk D ρ z x
    rw [realEquiv_refl_apply']

/-- An isomorphism of affine data and an equivariant base homeomorphism induce a homeomorphism
of deck quotients, `[z, x] ↦ [b z, u x]`. -/
def deckOrbitMap {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T) (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z)) :
    letI := deckMulAction D ρ
    letI := deckMulAction D' ρ'
    MulAction.orbitRel.Quotient (Deck D) (S × RealSpace K) ≃ₜ
    MulAction.orbitRel.Quotient (Deck D') (T × RealSpace L) :=
  letI := deckMulAction D ρ
  letI := deckMulAction D' ρ'
  orbitHomeomorph (deckMap f) (b.prodCongr (realHomeomorph f.lattice)) fun d p => by
    change (b (ρ d.base p.1), realEquiv f.lattice (realAction D d.base p.2 + d.shift)) =
      (ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq d.base) (b p.1),
        realAction D' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq d.base)
          (realEquiv f.lattice p.2) + (deckMap f d).shift)
    rw [(deckMap_coordinates f d).1, hb, map_add, realAction_comm]

theorem deckOrbitMap_mk {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T) (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z)) (z : S) (x : RealSpace K) :
    deckOrbitMap f ρ ρ' b hb (Quotient.mk _ (z,x)) =
      Quotient.mk _ (b z,realEquiv f.lattice x) := rfl

/-- The two-stage comparison is natural for isomorphisms of affine data. -/
theorem quotientInStages_natural {K L S T : Type u} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [TopologicalSpace S] [TopologicalSpace T] {D : FiniteAffineData K} {D' : FiniteAffineData L}
    (f : AffineDataIso D D') (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T) (b : S ≃ₜ T)
    (hb : ∀ g z, b (ρ g z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq g) (b z)) :
    (deckOrbitMap f ρ ρ' b hb).trans (quotientInStages D' ρ') =
      (quotientInStages D ρ).trans (orbitMap f ρ ρ' b hb) := by
  letI := deckMulAction D ρ
  ext q
  induction q using Quotient.inductionOn with
  | h a =>
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, deckOrbitMap_mk, quotientInStages_mk,
      quotientInStages_mk]
    exact (orbitMap_mk f ρ ρ' b hb a.1 a.2).symm

theorem orbitMap_composition {K L M S T U : Type u}
    [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M]
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    {D : FiniteAffineData K} {D' : FiniteAffineData L} {D'' : FiniteAffineData M}
    (f : AffineDataIso D D') (g : AffineDataIso D' D'')
    (ρ : CyclicFreeProduct D.order →* Equiv.Perm S)
    (ρ' : CyclicFreeProduct D'.order →* Equiv.Perm T)
    (ρ'' : CyclicFreeProduct D''.order →* Equiv.Perm U)
    (b : S ≃ₜ T) (c : T ≃ₜ U)
    (hb : ∀ h z, b (ρ h z) = ρ' (MulEquiv.cast (M := CyclicFreeProduct) f.order_eq h) (b z))
    (hc : ∀ h z, c (ρ' h z) = ρ'' (MulEquiv.cast (M := CyclicFreeProduct) g.order_eq h) (c z))
    (hbc : ∀ h z, c (b (ρ h z)) =
      ρ'' (MulEquiv.cast (M := CyclicFreeProduct) (f.trans g).order_eq h) (c (b z))) :
    (orbitMap f ρ ρ' b hb).trans (orbitMap g ρ' ρ'' c hc) =
      orbitMap (f.trans g) ρ ρ'' (b.trans c) hbc := by
  ext q
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨z, t⟩ := a
    obtain ⟨x, rfl⟩ := torusMk_surjective t
    change orbitMk D'' ρ'' (c (b z)) (realEquiv g.lattice (realEquiv f.lattice x)) =
      orbitMk D'' ρ'' (c (b z)) (realEquiv (f.lattice.trans g.lattice) x)
    rw [realEquiv_trans_apply]

/-- An equivariant homeomorphism of fibres induces a homeomorphism of diagonal quotients. -/
def diagonalFibreMap {G B F F' : Type u} [Group G] [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace F'] [MulAction G B] [MulAction G F] [MulAction G F']
    [ContinuousConstSMul G B] [ContinuousConstSMul G F] [ContinuousConstSMul G F']
    (f : F ≃ₜ F') (hf : ∀ (g : G) (x : F), f (g • x) = g • f x) :
    DiagonalQuotient.Space G B F ≃ₜ DiagonalQuotient.Space G B F' :=
  orbitHomeomorph (MulEquiv.refl G) ((Homeomorph.refl B).prodCongr f) fun g p =>
    Prod.ext rfl (hf g p.2)

theorem diagonalFibreMap_mk {G B F F' : Type u} [Group G] [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace F'] [MulAction G B] [MulAction G F] [MulAction G F']
    [ContinuousConstSMul G B] [ContinuousConstSMul G F] [ContinuousConstSMul G F']
    (f : F ≃ₜ F') (hf : ∀ (g : G) (x : F), f (g • x) = g • f x) (b : B) (x : F) :
    diagonalFibreMap (B := B) f hf (DiagonalQuotient.quotient G B F (b,x)) =
      DiagonalQuotient.quotient G B F' (b,f x) := rfl

/-- The fibre map commutes with the finite stabilizer charts. -/
theorem finiteChart_natural {G B F F' : Type u} [Group G] [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace F'] [MulAction G B] [MulAction G F] [MulAction G F']
    [ContinuousConstSMul G B] [ContinuousConstSMul G F] [ContinuousConstSMul G F']
    (p : B) (U : StabilizerNeighborhood.Neighborhood G B p)
    (f : F ≃ₜ F') (hf : ∀ (g : G) (x : F), f (g • x) = g • f x)
    (x : DiagonalQuotient.Space (MulAction.stabilizer G p) U.domain F) :
    letI : ContinuousConstSMul (MulAction.stabilizer G p) F := ⟨fun g => continuous_const_smul g.val⟩
    letI : ContinuousConstSMul (MulAction.stabilizer G p) F' := ⟨fun g => continuous_const_smul g.val⟩
    diagonalFibreMap (B := B) f hf ((StabilizerNeighborhood.chart G B p U F) x).val =
      ((StabilizerNeighborhood.chart G B p U F')
        (diagonalFibreMap (G := MulAction.stabilizer G p) (B := U.domain) f
          (fun g y => hf g.val y) x)).val := by
  induction x using Quotient.inductionOn with
  | h a => rfl

end AffineQuotient

end RealizationFunctor
