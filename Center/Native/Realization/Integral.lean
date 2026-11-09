/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Coherence
import Center.Native.Algebra.NoetherComplement.SmoothComparison
import Center.Native.Complex.CuspAttachment
import Lib.Geometry.Complex.Cusp.BlockSignReindex
import Lib.Geometry.Complex.Cusp.LogarithmicEstimate
import Lib.Geometry.Manifold.Toric.MarkedRealization
import Lib.Topology.Gluing.CompactCompletion
import Center.Native.Complex.FilledCuspComparison

/-!
# The integral assembly of a marked cusp datum and its native evaluation

An assembly datum is a marked cusp datum whose affine data has the native orders `(3, 4)`. The
free product then acts on `ℍ` through the native triangle group (`baseRepresentation`), and the
open piece is the diagonal quotient `(ℍ × T)/G` (`OpenAssembly`). Its end
`([x, s], r) ↦ [z(s, r), [x]]`, with `z(s, r)` the horocyclic point of height `1/(2r)`, is an open
embedding of the boundary mapping torus times `(0, 1)` (`integralEnd`); gluing the pure cap along
the sheared pure collar gives the integral assembly (`IntegralAssembly`), a compact Hausdorff
second-countable smooth six-manifold with a continuous projection to the compactified base
(`integralAssembly_properties`). Isomorphisms of marked cusp data act functorially
(`integralMap`).

For the native datum (`nativeDatum`) the open piece is the open center
(`nativeOpenEvaluation`), the pure cap is the toric cap (`nativeCapEvaluation`), the boundary is
the cusp mapping torus (`nativeBoundaryEvaluation`), both collar squares commute, and the
integral assembly is the toric closed center (`nativeIntegralEvaluation`), diffeomorphically at
framing zero. Composing with the Noether reconstructions gives the splitting evaluations.
-/

set_option autoImplicit false
set_option maxRecDepth 3000
set_option linter.style.haveILetI false

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff
open scoped Matrix

universe u v w

namespace RealizationFunctor

namespace Native

open ComplexGeometry ComplexGeometry.CuspFilling
open Center.Native Center.Native.Complex Center.Native.Complex.CuspFilling
open MarkedLatticeExtension MarkedRealization

attribute [local instance] C5CorrectedFilling.topology

/-- An assembly datum: a marked cusp datum with the native orders. -/
structure AssemblyDatum (K : Type) [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] (ι : Type) where
  cusp : CuspDatum K ι
  order_eq : cusp.affine.order = Center.Native.Algebra.nativeAffineData.order

section Base

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The identification of the free product with the triangle group. -/
private def groupEquiv (D : AssemblyDatum K ι) : CyclicFreeProduct D.cusp.affine.order ≃* Γ :=
  (MulEquiv.cast (M := CyclicFreeProduct) D.order_eq).trans Center.Native.Algebra.nativeCFPEquiv

private theorem cast_cyclicGenerator {m m' : Fin 2 → ℕ} (h : m = m') (i : Fin 2) :
    MulEquiv.cast (M := CyclicFreeProduct) h (cyclicGenerator m i) = cyclicGenerator m' i := by
  subst h; rfl

private theorem groupEquiv_generator_zero (D : AssemblyDatum K ι) :
    groupEquiv D (cyclicGenerator D.cusp.affine.order 0) = a₁ := by
  rw [groupEquiv, MulEquiv.trans_apply, cast_cyclicGenerator,
    Center.Native.Algebra.nativeCFPEquiv_gen_zero]

private theorem groupEquiv_generator_one (D : AssemblyDatum K ι) :
    groupEquiv D (cyclicGenerator D.cusp.affine.order 1) = a₂ := by
  rw [groupEquiv, MulEquiv.trans_apply, cast_cyclicGenerator,
    Center.Native.Algebra.nativeCFPEquiv_gen_one]

/-- The peripheral element `(g₁ g₂)⁻¹` of the free product. -/
private abbrev peripheral (D : AssemblyDatum K ι) : CyclicFreeProduct D.cusp.affine.order :=
  (cyclicGenerator D.cusp.affine.order 0 * cyclicGenerator D.cusp.affine.order 1)⁻¹

private theorem groupEquiv_peripheral (D : AssemblyDatum K ι) :
    groupEquiv D (peripheral D) = a₀ := by
  rw [map_inv, map_mul, groupEquiv_generator_zero, groupEquiv_generator_one]
  rfl

end Base

/-- The action of the free product on `ℍ` through the triangle group. -/
def baseRepresentation {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :
    CyclicFreeProduct D.cusp.affine.order →* Equiv.Perm UpperHalfPlane :=
  Center.Native.Algebra.nativeBasePerm.comp
    (MulEquiv.cast (M := CyclicFreeProduct) D.order_eq).toMonoidHom

section Base

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem baseRepresentation_apply (D : AssemblyDatum K ι)
    (g : CyclicFreeProduct D.cusp.affine.order) (z : UpperHalfPlane) :
    baseRepresentation D g z = baseAction (groupEquiv D g) z := rfl

private theorem baseRepresentation_peripheral_zpow (D : AssemblyDatum K ι) (k : ℤ)
    (z : UpperHalfPlane) :
    baseRepresentation D (peripheral D ^ k) z = baseAction (a₀ ^ k) z := by
  rw [baseRepresentation_apply, map_zpow, groupEquiv_peripheral]

end Base

theorem baseRepresentation_generators {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (z : UpperHalfPlane) :
    baseRepresentation D (cyclicGenerator D.cusp.affine.order 0) z = baseAction a₁ z ∧
    baseRepresentation D (cyclicGenerator D.cusp.affine.order 1) z = baseAction a₂ z := by
  rw [baseRepresentation_apply, baseRepresentation_apply, groupEquiv_generator_zero,
    groupEquiv_generator_one]
  exact ⟨rfl, rfl⟩

/-- The open piece: the diagonal quotient `(ℍ × T)/G`. -/
abbrev OpenAssembly {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :=
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  DiagonalQuotient.Space (CyclicFreeProduct D.cusp.affine.order) UpperHalfPlane (LatticeTorus K)

/-- The class `[z, [x]]` of the open piece. -/
def openMk {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (z : UpperHalfPlane) (x : RealSpace K) : OpenAssembly D :=
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  DiagonalQuotient.quotient (CyclicFreeProduct D.cusp.affine.order) UpperHalfPlane (LatticeTorus K)
    (z,torusMk x)


section OpenPiece

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The splitting `ℝ⁴ ≅ ℝ² × ℝ²`, `v ↦ ((v₀, v₁), (v₂, v₃))`. -/
private def splitEquiv : E 4 ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 2 → ℝ)) where
  toFun v := (![v 0, v 1], ![v 2, v 3])
  invFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  map_add' v w := by ext i <;> fin_cases i <;> rfl
  map_smul' a v := by ext i <;> fin_cases i <;> rfl
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl

/-- The fibre coordinates `ℝ⁴ ≅ ℝ ⊗ K` of the cusp coordinates. -/
private def fibreLinear (D : AssemblyDatum K ι) : E 4 ≃ₗ[ℝ] RealSpace K :=
  splitEquiv.trans (realCoordinates D.cusp).symm

private theorem fibreLinear_apply (D : AssemblyDatum K ι) (v : E 4) :
    fibreLinear D v = (realCoordinates D.cusp).symm (![v 0,v 1],![v 2,v 3]) := rfl

private def fibreHomeo (D : AssemblyDatum K ι) : E 4 ≃ₜ RealSpace K where
  toEquiv := (fibreLinear D).toEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap (fibreLinear D).toLinearMap
  continuous_invFun := IsModuleTopology.continuous_of_linearMap (fibreLinear D).symm.toLinearMap

private def totalHomeo (D : AssemblyDatum K ι) : Total 4 ≃ₜ (UpperHalfPlane × RealSpace K) :=
  (Homeomorph.refl _).prodCongr (fibreHomeo D)

/-- The integer coordinates of a lattice vector. -/
private def intCoords (D : AssemblyDatum K ι) (k : K) : Fin 4 → ℤ :=
  ![(D.cusp.coordinates k).1 0, (D.cusp.coordinates k).1 1, (D.cusp.coordinates k).2 0,
    (D.cusp.coordinates k).2 1]

private theorem intCoords_injective (D : AssemblyDatum K ι) : Injective (intCoords D) := by
  intro k k' h
  apply D.cusp.coordinates.injective
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [intCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> assumption

private theorem fibreHomeo_symm_lattice (D : AssemblyDatum K ι) (k : K) :
    (fibreHomeo D).symm (latticeInclusion k) = fun i => ((intCoords D k i : ℤ) : ℝ) := by
  change splitEquiv.symm (realCoordinates D.cusp (latticeInclusion k)) = _
  rw [realCoordinates_lattice]
  funext i
  fin_cases i <;> rfl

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

/-- Lattice vectors in a compact subset of `ℝ ⊗ K` are finitely many. -/
private theorem lattice_compact_finite (D : AssemblyDatum K ι) {C : Set (RealSpace K)}
    (hC : IsCompact C) : {k : K | latticeInclusion k ∈ C}.Finite := by
  have h := int_compact_finite (hC.image (fibreHomeo D).symm.continuous)
  refine (h.preimage (intCoords_injective D).injOn).subset ?_
  intro k hk
  change (fun i => ((intCoords D k i : ℤ) : ℝ)) ∈ (fibreHomeo D).symm '' C
  rw [← fibreHomeo_symm_lattice]
  exact ⟨_, hk, rfl⟩

/-- The free product acts properly discontinuously on `ℍ`. -/
private theorem base_proper (D : AssemblyDatum K ι) :
    letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
    ProperlyDiscontinuousSMul (CyclicFreeProduct D.cusp.affine.order) UpperHalfPlane := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK₁ hK₂
  refine (h.preimage (groupEquiv D).injective.injOn).subset ?_
  intro g hg
  exact hg

private theorem baseRepresentation_continuous (D : AssemblyDatum K ι)
    (g : CyclicFreeProduct D.cusp.affine.order) : Continuous (baseRepresentation D g) :=
  (baseAction (groupEquiv D g)).continuous

private theorem realAction_continuous (D : FiniteAffineData K) (g : CyclicFreeProduct D.order) :
    Continuous (realAction D g) :=
  IsModuleTopology.continuous_of_linearMap (realAction D g).toLinearMap

private theorem deck_smul_apply (D : AssemblyDatum K ι) (d : Deck D.cusp.affine)
    (p : UpperHalfPlane × RealSpace K) :
    (letI := deckMulAction D.cusp.affine (baseRepresentation D); d • p) =
      (baseRepresentation D d.base p.1, realAction D.cusp.affine d.base p.2 + d.shift) := rfl

private theorem affineTorusAction_mk' (D : FiniteAffineData K) (g : CyclicFreeProduct D.order)
    (x : RealSpace K) :
    affineTorusAction D g (torusMk x) = torusMk (realAction D g x) + affineCocycle D g := by
  rw [MarkedLatticeExtension.affineTorusAction_apply, torusLinearAction_mk]

/-- A free-product element fixing a point of `ℍ × T` is trivial. -/
private theorem diagonal_eq_one (D : AssemblyDatum K ι)
    (g : CyclicFreeProduct D.cusp.affine.order) (z : UpperHalfPlane) (t : LatticeTorus K)
    (hz : baseRepresentation D g z = z) (ht : affineTorusAction D.cusp.affine g t = t) : g = 1 := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  haveI := base_proper D
  have hfin : ((MulAction.stabilizer (CyclicFreeProduct D.cusp.affine.order) z :
      Subgroup _) : Set (CyclicFreeProduct D.cusp.affine.order)).Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (Γ := CyclicFreeProduct D.cusp.affine.order)
      isCompact_singleton isCompact_singleton).subset fun γ hγ => ⟨z, ⟨z, rfl, hγ⟩, rfl⟩
  have := hfin.to_subtype
  have hord : IsOfFinOrder g :=
    MonoidHom.isOfFinOrder (MulAction.stabilizer (CyclicFreeProduct D.cusp.affine.order) z).subtype
      (isOfFinOrder_of_finite
        (⟨g, hz⟩ : MulAction.stabilizer (CyclicFreeProduct D.cusp.affine.order) z))
  by_contra hne
  obtain ⟨i, c, u, hc, rfl⟩ := Monoid.CoprodI.nontrivial_torsion_conjugate_factor g hord hne
  haveI : NeZero (D.cusp.affine.order i) := ⟨by have := D.cusp.affine.order_ge_two i; omega⟩
  have hfix : affineTorusAction D.cusp.affine (Monoid.CoprodI.of c)
      (affineTorusAction D.cusp.affine u⁻¹ t) = affineTorusAction D.cusp.affine u⁻¹ t := by
    have : affineTorusAction D.cusp.affine (u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹)) t =
        affineTorusAction D.cusp.affine u⁻¹ t := by
      rw [map_mul, Equiv.Perm.mul_apply, ht]
    rw [show u⁻¹ * (u * Monoid.CoprodI.of c * u⁻¹) = Monoid.CoprodI.of c * u⁻¹ by group,
      map_mul, Equiv.Perm.mul_apply] at this
    exact this
  rw [of_eq_cyclicGenerator_pow, map_pow, affineTorusAction_generator] at hfix
  have hval : (Multiplicative.toAdd c).val = 0 := by
    by_contra h0
    exact D.cusp.factor_free i _ (Nat.pos_of_ne_zero h0) (ZMod.val_lt _) _ hfix
  apply hc
  rw [ZMod.val_eq_zero] at hval
  exact congrArg Multiplicative.ofAdd hval

/-- The deck group acts freely on `ℍ × (ℝ ⊗ K)`. -/
private theorem deck_free (D : AssemblyDatum K ι) (d : Deck D.cusp.affine)
    (p : UpperHalfPlane × RealSpace K)
    (hd : (letI := deckMulAction D.cusp.affine (baseRepresentation D); d • p) = p) : d = 1 := by
  rw [deck_smul_apply] at hd
  have h1 : baseRepresentation D d.base p.1 = p.1 := congrArg Prod.fst hd
  have h2 : realAction D.cusp.affine d.base p.2 + d.shift = p.2 := congrArg Prod.snd hd
  have hb : d.base = 1 := by
    refine diagonal_eq_one D d.base p.1 (torusMk p.2) h1 ?_
    rw [affineTorusAction_mk', ← d.compatible, ← map_add, h2]
  have hs : d.shift = 0 := by
    rw [hb, realAction_one_apply] at h2
    exact add_eq_left.1 h2
  exact deck_ext hb hs

/-- The deck group acts properly discontinuously on `ℍ × (ℝ ⊗ K)`. -/
private theorem deck_proper (D : AssemblyDatum K ι) :
    letI := deckMulAction D.cusp.affine (baseRepresentation D)
    ProperlyDiscontinuousSMul (Deck D.cusp.affine) (UpperHalfPlane × RealSpace K) := by
  letI := deckMulAction D.cusp.affine (baseRepresentation D)
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  haveI := base_proper D
  have hG₀ := ProperlyDiscontinuousSMul.finite_disjoint_inter_image
    (Γ := CyclicFreeProduct D.cusp.affine.order) (hK₁.image continuous_fst)
    (hK₂.image continuous_fst)
  let C : CyclicFreeProduct D.cusp.affine.order → Set (RealSpace K) := fun g =>
    (fun q : RealSpace K × RealSpace K => q.1 - realAction D.cusp.affine g q.2) ''
      ((Prod.snd '' K₂) ×ˢ (Prod.snd '' K₁))
  have hC : ∀ g, IsCompact (C g) := fun g =>
    ((hK₂.image continuous_snd).prod (hK₁.image continuous_snd)).image
      (continuous_fst.sub ((realAction_continuous D.cusp.affine g).comp continuous_snd))
  have hfib : ∀ g, {d : Deck D.cusp.affine | d.base = g ∧ d.shift ∈ C g}.Finite := by
    intro g
    obtain ⟨c₀, hc₀⟩ := torusMk_surjective (affineCocycle D.cusp.affine g)
    let C' : Set (RealSpace K) := (fun y => y - c₀) '' C g
    have hC' : IsCompact C' := (hC g).image (continuous_id.sub continuous_const)
    refine ((lattice_compact_finite D hC').image
      (fun k => (⟨g, c₀ + latticeInclusion k, by
        rw [map_add, torusMk_latticeInclusion, add_zero, hc₀]⟩ : Deck D.cusp.affine))).subset ?_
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
  change (baseRepresentation D d.base p.1, realAction D.cusp.affine d.base p.2 + d.shift) ∈ K₂
    at hdp
  refine Set.mem_biUnion (x := d.base) ⟨baseRepresentation D d.base p.1, ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩,
    ⟨_, hdp, rfl⟩⟩ ⟨rfl, ?_⟩
  refine ⟨(realAction D.cusp.affine d.base p.2 + d.shift, p.2), ⟨⟨_, hdp, rfl⟩, ⟨p, hp, rfl⟩⟩, ?_⟩
  change realAction D.cusp.affine d.base p.2 + d.shift - realAction D.cusp.affine d.base p.2 =
    d.shift
  abel

end OpenPiece


section OpenCharts

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The deck group acting on `ℍ × ℝ⁴` through the fibre coordinates. -/
@[instance_reducible]
private def totalAction (D : AssemblyDatum K ι) : MulAction (Deck D.cusp.affine) (Total 4) where
  smul d p := (totalHomeo D).symm
    (letI := deckMulAction D.cusp.affine (baseRepresentation D); d • totalHomeo D p)
  one_smul p := by
    letI := deckMulAction D.cusp.affine (baseRepresentation D)
    change (totalHomeo D).symm ((1 : Deck D.cusp.affine) • totalHomeo D p) = p
    rw [one_smul, Homeomorph.symm_apply_apply]
  mul_smul d e p := by
    letI := deckMulAction D.cusp.affine (baseRepresentation D)
    change (totalHomeo D).symm ((d * e) • totalHomeo D p) =
      (totalHomeo D).symm (d • totalHomeo D ((totalHomeo D).symm (e • totalHomeo D p)))
    rw [Homeomorph.apply_symm_apply, mul_smul]

private theorem totalHomeo_smul (D : AssemblyDatum K ι) (d : Deck D.cusp.affine) (p : Total 4) :
    totalHomeo D (letI := totalAction D; d • p) =
      (letI := deckMulAction D.cusp.affine (baseRepresentation D); d • totalHomeo D p) :=
  (totalHomeo D).apply_symm_apply _

private theorem totalAction_continuous (D : AssemblyDatum K ι) :
    letI := totalAction D
    ContinuousConstSMul (Deck D.cusp.affine) (Total 4) := by
  letI := totalAction D
  refine ⟨fun d => ?_⟩
  have h : Continuous (fun p : UpperHalfPlane × RealSpace K =>
      (letI := deckMulAction D.cusp.affine (baseRepresentation D); d • p)) :=
    ((baseRepresentation_continuous D d.base).comp continuous_fst).prodMk
      (((realAction_continuous _ d.base).comp continuous_snd).add continuous_const)
  exact (totalHomeo D).symm.continuous.comp (h.comp (totalHomeo D).continuous)

private theorem totalAction_proper (D : AssemblyDatum K ι) :
    letI := totalAction D
    ProperlyDiscontinuousSMul (Deck D.cusp.affine) (Total 4) := by
  letI := totalAction D
  refine ⟨fun {K₁ K₂} hK₁ hK₂ => ?_⟩
  letI := deckMulAction D.cusp.affine (baseRepresentation D)
  haveI := deck_proper D
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Deck D.cusp.affine)
    (hK₁.image (totalHomeo D).continuous) (hK₂.image (totalHomeo D).continuous)).subset ?_
  intro d hd
  obtain ⟨_, ⟨p, hp, rfl⟩, hq⟩ := hd
  refine ⟨totalHomeo D (letI := totalAction D; d • p), ⟨totalHomeo D p, ⟨p, hp, rfl⟩, ?_⟩,
    ⟨_, hq, rfl⟩⟩
  exact (totalHomeo_smul D d p).symm

private theorem totalAction_free (D : AssemblyDatum K ι) :
    letI := totalAction D
    IsCancelSMul (Deck D.cusp.affine) (Total 4) := by
  letI := totalAction D
  refine isCancelSMul_iff_eq_one_of_smul_eq.2 fun d p hd => deck_free D d (totalHomeo D p) ?_
  rw [← totalHomeo_smul, hd]

private theorem total_covering (D : AssemblyDatum K ι) :
    letI := totalAction D
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (Deck D.cusp.affine) (Total 4)))
      (Deck D.cusp.affine) := by
  letI := totalAction D
  haveI := totalAction_continuous D
  haveI := totalAction_proper D
  haveI := totalAction_free D
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The orbit space of `ℍ × ℝ⁴` is the open piece. -/
private def orbitEquiv (D : AssemblyDatum K ι) :
    (letI := totalAction D; MulAction.orbitRel.Quotient (Deck D.cusp.affine) (Total 4)) ≃ₜ
      OpenAssembly D :=
  letI := totalAction D
  letI := deckMulAction D.cusp.affine (baseRepresentation D)
  (Homeomorph.Quotient.congr (totalHomeo D) fun x y => by
    change (∃ g : Deck D.cusp.affine, g • y = x) ↔
      (∃ g : Deck D.cusp.affine, g • totalHomeo D y = totalHomeo D x)
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, (totalHomeo_smul D g y).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, (totalHomeo D).injective ?_⟩
      rw [totalHomeo_smul, hg]).trans
    (RealizationFunctor.AffineQuotient.quotientInStages D.cusp.affine (baseRepresentation D))

/-- The projection `ℍ × ℝ⁴ → (ℍ × T)/G`. -/
private def openProj (D : AssemblyDatum K ι) (p : Total 4) : OpenAssembly D :=
  openMk D p.1 ((realCoordinates D.cusp).symm (![p.2 0,p.2 1],![p.2 2,p.2 3]))

private theorem openProj_eq (D : AssemblyDatum K ι) :
    openProj D = (letI := totalAction D;
      ⇑(orbitEquiv D) ∘ Quotient.mk (MulAction.orbitRel (Deck D.cusp.affine) (Total 4))) := by
  letI := totalAction D
  funext p
  exact (RealizationFunctor.AffineQuotient.quotientInStages_mk D.cusp.affine
    (baseRepresentation D) p.1 (fibreHomeo D p.2)).symm

private theorem open_covering (D : AssemblyDatum K ι) :
    letI := totalAction D
    IsQuotientCoveringMap (openProj D) (Deck D.cusp.affine) := by
  letI := totalAction D
  rw [openProj_eq]
  exact (total_covering D).homeomorph_comp (orbitEquiv D)

/-- The real linear part of a deck element in the fibre coordinates, as a matrix. -/
private def deckMatrix (D : AssemblyDatum K ι) (g : CyclicFreeProduct D.cusp.affine.order) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' ((fibreLinear D).symm.toLinearMap ∘ₗ
    (realAction D.cusp.affine g).toLinearMap ∘ₗ (fibreLinear D).toLinearMap)

private theorem totalAction_apply (D : AssemblyDatum K ι) (d : Deck D.cusp.affine) (p : Total 4) :
    (letI := totalAction D; d • p) =
      (baseRepresentation D d.base p.1,
        (deckMatrix D d.base).mulVec p.2 + (fibreLinear D).symm d.shift) := by
  refine Prod.ext rfl ?_
  change (fibreLinear D).symm (realAction D.cusp.affine d.base (fibreLinear D p.2) + d.shift) = _
  rw [deckMatrix, LinearMap.toMatrix'_mulVec, map_add]
  rfl

private theorem totalAction_smooth (D : AssemblyDatum K ι) (d : Deck D.cusp.affine) :
    letI := totalAction D
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (fun p : Total 4 => d • p) := by
  letI := totalAction D
  obtain ⟨m, hm⟩ := exists_sl_baseAction (groupEquiv D d.base)
  rw [contMDiff_into_total_iff]
  refine contMDiff_of_total 𝓘(ℝ,ModelSpace)
    (G := affineChart m (deckMatrix D d.base) ((fibreLinear D).symm d.shift))
    (contDiffOn_affineChart m _ _).contMDiffOn fun p => ?_
  rw [Function.comp_apply, totalAction_apply, baseRepresentation_apply]
  change totalChart (baseAction (groupEquiv D d.base) p.1, _) = _
  rw [hm]
  simp only [affineChart, totalChart, tripleEquiv_apply, slToHomeo_apply,
    UpperHalfPlane.coe_sl_smul]
  congr 2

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

private theorem open_t2 (D : AssemblyDatum K ι) : T2Space (OpenAssembly D) := by
  letI := totalAction D
  haveI := totalAction_continuous D
  haveI := totalAction_proper D
  haveI : T2Space (MulAction.orbitRel.Quotient (Deck D.cusp.affine) (Total 4)) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  exact (orbitEquiv D).symm.isEmbedding.t2Space

private theorem open_secondCountable (D : AssemblyDatum K ι) :
    SecondCountableTopology (OpenAssembly D) := by
  letI := totalAction D
  have hq := open_covering D
  exact hq.toIsQuotientMap.secondCountableTopology
    hq.isCoveringMap.isLocalHomeomorph.isOpenMap

end OpenCharts

/-- The charts of the open piece: the quotient charts of `ℍ × ℝ⁴`. -/
@[instance_reducible]
def integralOpenCharts {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    ChartedSpace ModelSpace (OpenAssembly D) :=
  letI := totalAction D
  CoveringQuotient.chartedSpace (E := ModelSpace) (open_covering D)

theorem integralOpenCharts_quotient {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralOpenCharts D
    IsLocalDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞
      (fun p : Total 4 => openMk D p.1 ((realCoordinates D.cusp).symm
        (![p.2 0,p.2 1],![p.2 2,p.2 3]))) := by
  letI := totalAction D
  exact covering_project_isLocalDiffeomorph (open_covering D) (totalAction_smooth D)

section OpenCharts

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem open_manifold [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralOpenCharts D
    IsManifold 𝓘(ℝ,ModelSpace) ∞ (OpenAssembly D) := by
  letI := totalAction D
  exact CoveringQuotient.isManifold (open_covering D) ∞ (totalAction_smooth D)

end OpenCharts


section End

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem horoPoint_a₀_zpow (k : ℤ) (s : ℝ) (r : Collar) :
    baseAction (a₀ ^ k) (horoPoint (1/2) (by norm_num) s r) =
      horoPoint (1/2) (by norm_num) (s + k) r := by
  apply cuspCoord.injective
  apply UpperHalfPlane.ext
  rw [cuspCoord_a₀_zpow, cuspCoord_horoPoint, cuspCoord_horoPoint]
  push_cast
  ring

private theorem horoPoint_inj {s s' : ℝ} {r r' : Collar}
    (h : horoPoint (1/2) (by norm_num) s r = horoPoint (1/2) (by norm_num) s' r') :
    s = s' ∧ r = r' := by
  have h1 := re_cuspCoord_horoPoint (1/2) (by norm_num) s r
  have h2 := im_cuspCoord_horoPoint (1/2) (by norm_num) s r
  rw [h, re_cuspCoord_horoPoint] at h1
  rw [h, im_cuspCoord_horoPoint] at h2
  refine ⟨by linarith, Subtype.ext ?_⟩
  have hr := r.2.1
  have hr' := r'.2.1
  rw [div_eq_div_iff hr'.ne' hr.ne'] at h2
  linarith

/-- The horocyclic point map `(s, r) ↦ z(s, r)` is open. -/
private theorem horoPoint_isOpenMap :
    IsOpenMap (fun q : ℝ × Collar => horoPoint (1/2) (by norm_num) q.1 q.2) := by
  intro U hU
  set W : Set ((E 4 × ℝ) × Collar) := {q | (q.1.2, q.2) ∈ U}
  have hW : IsOpen W := hU.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h1 := (horoCoord (1/2) (by norm_num)).symm.isOpenMap W hW
  have h2 := (isOpen_horoTotal (1/2)).isOpenMap_subtype_val _ h1
  have h3 := isOpenMap_fst _ h2
  convert h3 using 1
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, ⟨_, ⟨((0, q.1), q.2), hq, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(q.1.2, q.2), hq, rfl⟩

/-- Homeomorphisms as permutations. -/
private def toPermHom (X : Type) [TopologicalSpace X] : (X ≃ₜ X) →* Equiv.Perm X where
  toFun f := f.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem toPermHom_peripheral (D : AssemblyDatum K ι) :
    toPermHom _ (peripheralHomeomorph D.cusp.affine) = affineTorusAction D.cusp.affine (peripheral D) :=
  Equiv.ext fun _ => rfl

private theorem peripheral_zpow_apply (D : AssemblyDatum K ι) (n : ℤ) (t : LatticeTorus K) :
    affineTorusAction D.cusp.affine (peripheral D ^ n) t = (peripheralHomeomorph D.cusp.affine ^ n) t := by
  rw [map_zpow, ← toPermHom_peripheral, ← map_zpow]
  rfl

private theorem periph_symm_zpow (D : FiniteAffineData K) (n : ℤ) :
    ((peripheralHomeomorph D).symm ^ (-n)) = (peripheralHomeomorph D) ^ n := by
  rw [show (peripheralHomeomorph D).symm = (peripheralHomeomorph D)⁻¹ from rfl, inv_zpow',
    neg_neg]

/-- The end on representatives. -/
private def endRep (D : AssemblyDatum K ι) (r : Collar) (p : ℝ × LatticeTorus K) :
    OpenAssembly D :=
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  DiagonalQuotient.quotient (CyclicFreeProduct D.cusp.affine.order) UpperHalfPlane (LatticeTorus K)
    (horoPoint (1/2) (by norm_num) p.1 r, p.2)

private theorem endRep_zpow (D : AssemblyDatum K ι) (r : Collar) (n : ℤ)
    (p : ℝ × LatticeTorus K) :
    endRep D r (p.1 + n, (peripheralHomeomorph D.cusp.affine ^ n) p.2) = endRep D r p := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  apply (DiagonalQuotient.quotient_eq_iff _ _ _ _ _).mpr
  refine ⟨peripheral D ^ n, Prod.ext ?_ ?_⟩
  · change baseRepresentation D (peripheral D ^ n) (horoPoint (1/2) (by norm_num) p.1 r) =
      horoPoint (1/2) (by norm_num) (p.1 + n) r
    rw [baseRepresentation_peripheral_zpow, horoPoint_a₀_zpow]
  · exact peripheral_zpow_apply D n p.2

end End

/-- The end of the open piece, `([x, s], r) ↦ [z(s, r), [x]]`. -/
def integralEnd {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :
    Boundary D.cusp.affine × Collar → OpenAssembly D := fun a =>
  Quotient.lift (s := MappingTorus.orbitSetoid (peripheralHomeomorph D.cusp.affine).symm)
    (endRep D a.2) (by
      rintro p q ⟨n, rfl⟩
      change _ = endRep D a.2 (p.1 + n, ((peripheralHomeomorph D.cusp.affine).symm ^ (-n)) p.2)
      rw [periph_symm_zpow, endRep_zpow]) a.1

theorem integralEnd_mk {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (x : RealSpace K) (s : ℝ) (r : Collar) :
    integralEnd D (boundaryMk D.cusp.affine x s,r) =
      openMk D (horoPoint (1/2) (by norm_num) s r) x := rfl

section End

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The boundary parametrization `(x, s, r) ↦ ([x, s], r)`. -/
private def boundaryParam (D : FiniteAffineData K) (p : (RealSpace K × ℝ) × Collar) :
    Boundary D × Collar :=
  (boundaryMk D p.1.1 p.1.2, p.2)

private theorem boundaryParam_isOpenQuotientMap (D : FiniteAffineData K) :
    IsOpenQuotientMap (boundaryParam D) := by
  have h₁ : IsOpenQuotientMap (fun p : RealSpace K × ℝ => (p.2, torusMk p.1)) := by
    have ht : IsOpenQuotientMap (torusMk (K := K)) := QuotientAddGroup.isOpenQuotientMap_mk
    have := (ht.prodMap IsOpenQuotientMap.id (f := torusMk (K := K)) (g := (id : ℝ → ℝ)))
    exact (Homeomorph.prodComm _ _).isOpenQuotientMap.comp this
  have h₂ : IsOpenQuotientMap (MappingTorus.mk (peripheralHomeomorph D).symm) :=
    ⟨MappingTorus.mk_surjective _, MappingTorus.mk_continuous _, MappingTorus.mk_open _⟩
  exact (h₂.comp h₁).prodMap IsOpenQuotientMap.id

/-- Every affine torus transformation is continuous. -/
private theorem affineTorusAction_continuous (D : FiniteAffineData K)
    (g : CyclicFreeProduct D.order) : Continuous (affineTorusAction D g) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (latticeInclusion (K := K)).range).continuous_iff]
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D g)
  have h : (affineTorusAction D g ∘ QuotientAddGroup.mk) =
      (fun x : RealSpace K => torusMk (realAction D g x + c)) := by
    funext x
    change affineTorusAction D g (torusMk x) = _
    rw [affineTorusAction_mk', map_add, hc]
  rw [h]
  exact QuotientAddGroup.continuous_mk.comp
    ((IsModuleTopology.continuous_of_linearMap (realAction D g).toLinearMap).add continuous_const)

private theorem diagonal_isOpenQuotientMap (D : AssemblyDatum K ι) :
    letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
    letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
    IsOpenQuotientMap (DiagonalQuotient.quotient (CyclicFreeProduct D.cusp.affine.order)
      UpperHalfPlane (LatticeTorus K)) := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  haveI : ContinuousConstSMul (CyclicFreeProduct D.cusp.affine.order) UpperHalfPlane :=
    ⟨fun g => baseRepresentation_continuous D g⟩
  haveI : ContinuousConstSMul (CyclicFreeProduct D.cusp.affine.order) (LatticeTorus K) :=
    ⟨fun g => affineTorusAction_continuous D.cusp.affine g⟩
  exact MulAction.isOpenQuotientMap_quotientMk

private theorem integralEnd_param (D : AssemblyDatum K ι) :
    integralEnd D ∘ boundaryParam D.cusp.affine =
      fun p => openMk D (horoPoint (1/2) (by norm_num) p.1.2 p.2) p.1.1 := rfl

private theorem integralEnd_param_continuous (D : AssemblyDatum K ι) :
    Continuous (fun p : (RealSpace K × ℝ) × Collar =>
      openMk D (horoPoint (1/2) (by norm_num) p.1.2 p.2) p.1.1) := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  exact (DiagonalQuotient.quotient_continuous _ _ _).comp
    ((Continuous.horoPoint (1/2) (by norm_num) (continuous_snd.comp continuous_fst)
      continuous_snd).prodMk (QuotientAddGroup.continuous_mk.comp
        (continuous_fst.comp continuous_fst)))

private theorem integralEnd_continuous (D : AssemblyDatum K ι) : Continuous (integralEnd D) := by
  rw [(boundaryParam_isOpenQuotientMap D.cusp.affine).isQuotientMap.continuous_iff,
    integralEnd_param]
  exact integralEnd_param_continuous D

private theorem integralEnd_isOpenMap (D : AssemblyDatum K ι) : IsOpenMap (integralEnd D) := by
  have hH : IsOpenMap (fun p : (RealSpace K × ℝ) × Collar =>
      (horoPoint (1/2) (by norm_num) p.1.2 p.2, torusMk p.1.1)) := by
    let e : ((RealSpace K × ℝ) × Collar) ≃ₜ ((ℝ × Collar) × RealSpace K) :=
      { toFun := fun p => ((p.1.2, p.2), p.1.1)
        invFun := fun q => ((q.2, q.1.1), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have ht : IsOpenMap (torusMk (K := K)) := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
    have h1 := (horoPoint_isOpenMap.prodMap ht).comp e.isOpenMap
    exact h1
  have hcomp : IsOpenMap (integralEnd D ∘ boundaryParam D.cusp.affine) := by
    rw [integralEnd_param]
    exact (diagonal_isOpenQuotientMap D).isOpenMap.comp hH
  intro U hU
  have := hcomp _ (hU.preimage (boundaryParam_isOpenQuotientMap D.cusp.affine).continuous)
  rwa [Set.image_comp, Set.image_preimage_eq U
    (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective] at this

private theorem integralEnd_injective (D : AssemblyDatum K ι) : Injective (integralEnd D) := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  have hs := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective
  intro a b hab
  obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ := hs a
  obtain ⟨⟨⟨x', s'⟩, r'⟩, rfl⟩ := hs b
  change openMk D (horoPoint (1/2) (by norm_num) s r) x =
    openMk D (horoPoint (1/2) (by norm_num) s' r') x' at hab
  obtain ⟨g, hg⟩ := (DiagonalQuotient.quotient_eq_iff _ _ _ _ _).mp hab
  have hb : baseAction (groupEquiv D g) (horoPoint (1/2) (by norm_num) s' r') =
      horoPoint (1/2) (by norm_num) s r := congrArg Prod.fst hg
  have ht : affineTorusAction D.cusp.affine g (torusMk x') = torusMk x := congrArg Prod.snd hg
  have hP : HoroballPreciselyInvariant (1/2) := by
    have := CuspData.preciselyInvariant toricCusp
    rwa [toricCusp_R] at this
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hP _ _ (horoPoint_mem_horoball _ _ s' r')
    (hb ▸ horoPoint_mem_horoball _ _ s r))
  have hgk : g = peripheral D ^ k := by
    apply (groupEquiv D).injective
    rw [map_zpow, groupEquiv_peripheral, hk]
  rw [← hk, horoPoint_a₀_zpow] at hb
  obtain ⟨hss, hrr⟩ := horoPoint_inj hb
  rw [hgk, peripheral_zpow_apply] at ht
  refine Prod.ext ?_ hrr.symm
  change MappingTorus.mk _ (s, torusMk x) = MappingTorus.mk _ (s', torusMk x')
  refine ((MappingTorus.mk_eq_mk_iff _ _ _).mpr ⟨k, hss.symm, ?_⟩).symm
  rw [periph_symm_zpow]
  exact ht.symm

private theorem integralEnd_isOpenEmbedding (D : AssemblyDatum K ι) :
    IsOpenEmbedding (integralEnd D) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (integralEnd_continuous D)
    (integralEnd_injective D) (integralEnd_isOpenMap D)

end End


/-- The attachment of the pure cap along the sheared pure collar. -/
def integralAttachment {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (a : Boundary D.cusp.affine × Collar) : PureCap D.cusp.fan :=
  (pureCollar D.cusp ((boundaryShear D.cusp D.cusp.attachment).symm a.1,a.2)).val

/-- The integral assembly: the open piece and the pure cap glued along the collar. -/
abbrev IntegralAssembly {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :=
  _root_.Glue (integralEnd D) (integralAttachment D)

/-- The projection of the open piece to the compactified base. -/
def integralOpenProjection {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :
    OpenAssembly D → CompactBase :=
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  Quotient.lift (fun p : UpperHalfPlane × LatticeTorus K => ((baseMk p.1 : BaseOrbifold) : CompactBase))
    (by
      rintro p q ⟨g, rfl⟩
      exact congrArg (fun b : BaseOrbifold => (b : CompactBase)) (baseMk_smul (groupEquiv D g) q.1))

theorem integralOpenProjection_mk {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (z : UpperHalfPlane) (x : RealSpace K) :
    integralOpenProjection D (openMk D z x) = (baseMk z : CompactBase) := rfl

open scoped Classical in
/-- The projection of the pure cap to the compactified base: the angle and modulus of the height,
and the cusp point at height zero. -/
def integralCapProjection {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (x : PureCap D.cusp.fan) : CompactBase :=
  if h : pureHeight D.cusp.fan x = 0 then cuspPoint
  else (baseCuspEnd (1/2) (by norm_num)
    (ToricCap.angle (pureHeight D.cusp.fan x),
      ⟨‖pureHeight D.cusp.fan x‖,norm_pos_iff.mpr h,pureHeight_lt_one D.cusp.fan x⟩) : CompactBase)

section Overlap

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem pureHeight_attachment (D : AssemblyDatum K ι) (x : RealSpace K) (s : ℝ)
    (r : Collar) :
    pureHeight D.cusp.fan (integralAttachment D (boundaryMk D.cusp.affine x s, r)) =
      (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s) := by
  letI := pureAction D.cusp.fan 1
  obtain ⟨t, ht, hct⟩ := pureCollar_formula D.cusp
    (x + shearPolynomial D.cusp.affine (-D.cusp.attachment) s) s r
  change pureHeight D.cusp.fan (pureCollar D.cusp
    ((boundaryShear D.cusp D.cusp.attachment).symm (boundaryMk D.cusp.affine x s), r)).val = _
  rw [boundaryShear_inverse, boundaryShear_mk, hct, pureHeight_mk, toricHeight_dense, ht]

private theorem exp_logHeight (s : ℝ) (r : Collar) :
    Complex.exp (ToricCap.logHeight s r.val) = (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s) := by
  rw [ToricCap.logHeight, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log r.2.1]
  congr 2
  ring

private theorem norm_collarHeight (s : ℝ) (r : Collar) :
    ‖(r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s)‖ = r.val := by
  rw [← exp_logHeight, ToricCap.logHeight, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log r.2.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1]
  have : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := by
    rw [show (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, mul_one]

private theorem angle_collarHeight (s : ℝ) (r : Collar) :
    ToricCap.angle ((r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s)) = (s : Circle₁) := by
  rw [← exp_logHeight]
  exact ToricCap.angle_exp_logHeight s r.2.1

private theorem collarHeight_ne_zero (s : ℝ) (r : Collar) :
    (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr r.2.1.ne') (Complex.exp_ne_zero _)

private theorem capProjection_attachment (D : AssemblyDatum K ι) (x : RealSpace K) (s : ℝ)
    (r : Collar) :
    integralCapProjection D (integralAttachment D (boundaryMk D.cusp.affine x s, r)) =
      ((baseMk (horoPoint (1/2) (by norm_num) s r) : BaseOrbifold) : CompactBase) := by
  have hq := pureHeight_attachment D x s r
  have hne : pureHeight D.cusp.fan (integralAttachment D (boundaryMk D.cusp.affine x s, r)) ≠ 0 := by
    rw [hq]; exact collarHeight_ne_zero s r
  rw [integralCapProjection, dif_neg hne]
  have h1 : ToricCap.angle (pureHeight D.cusp.fan
      (integralAttachment D (boundaryMk D.cusp.affine x s, r))) = (s : Circle₁) := by
    rw [hq]; exact angle_collarHeight s r
  have h2 : (⟨‖pureHeight D.cusp.fan (integralAttachment D (boundaryMk D.cusp.affine x s, r))‖,
      norm_pos_iff.mpr hne, pureHeight_lt_one D.cusp.fan _⟩ : Collar) = r := by
    apply Subtype.ext
    change ‖pureHeight D.cusp.fan _‖ = r.val
    rw [hq, norm_collarHeight]
  rw [h1, h2, baseCuspEnd_coe]

end Overlap

theorem integralProjection_overlap {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι)
    (a : Boundary D.cusp.affine × Collar) :
    integralOpenProjection D (integralEnd D a) =
      integralCapProjection D (integralAttachment D a) := by
  obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective a
  exact (capProjection_attachment D x s r).symm

/-- The projection of the integral assembly to the compactified base. -/
def integralProjection {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} (D : AssemblyDatum K ι) :
    IntegralAssembly D → CompactBase :=
  _root_.Glue.lift (integralOpenProjection D) (integralCapProjection D)
    (integralProjection_overlap D)


section Geometry

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem pureHeight_continuous [Countable ι] (P : PeriodicFan 2 ι) :
    Continuous (pureHeight P) := by
  obtain ⟨-, -, -, -, h, -⟩ := pure_wholeTube P
  let _ := (pureAtlas P).charts
  exact ContMDiff.continuous h

private theorem integralOpenProjection_continuous (D : AssemblyDatum K ι) :
    Continuous (integralOpenProjection D) := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  exact continuous_quot_lift _
    (OnePoint.continuous_coe.comp (continuous_baseMk.comp continuous_fst))

private theorem integralCapProjection_of_ne (D : AssemblyDatum K ι) {x : PureCap D.cusp.fan}
    (h : pureHeight D.cusp.fan x ≠ 0) :
    integralCapProjection D x = (baseCuspEnd (1/2) (by norm_num)
      (ToricCap.angle (pureHeight D.cusp.fan x),
        ⟨‖pureHeight D.cusp.fan x‖,norm_pos_iff.mpr h,pureHeight_lt_one D.cusp.fan x⟩) :
          CompactBase) := by
  rw [integralCapProjection, dif_neg h]

private theorem integralCapProjection_of_eq (D : AssemblyDatum K ι) {x : PureCap D.cusp.fan}
    (h : pureHeight D.cusp.fan x = 0) : integralCapProjection D x = cuspPoint := by
  rw [integralCapProjection, dif_pos h]

private theorem integralCapProjection_continuous [Countable ι] (D : AssemblyDatum K ι) :
    Continuous (integralCapProjection D) := by
  have hc := pureHeight_continuous D.cusp.fan
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h : pureHeight D.cusp.fan p = 0
  · rw [ContinuousAt, integralCapProjection_of_eq D h, cuspPoint,
      OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro Kb ⟨-, hKc⟩
    obtain ⟨δ, hδ, -, hmiss⟩ := ToricCap.exists_depth_of_isCompact (R := 1/2) le_rfl hKc
    have hmem : {p' : PureCap D.cusp.fan | ‖pureHeight D.cusp.fan p'‖ < δ} ∈ 𝓝 p :=
      (isOpen_lt hc.norm continuous_const).mem_nhds (by simp [h, hδ])
    filter_upwards [hmem] with p' hp'
    by_cases h' : pureHeight D.cusp.fan p' = 0
    · rw [integralCapProjection_of_eq D h']; exact Or.inr rfl
    · rw [integralCapProjection_of_ne D h']
      exact Or.inl ⟨_, hmiss _ _ hp', rfl⟩
  · have hU : {p' : PureCap D.cusp.fan | pureHeight D.cusp.fan p' ≠ 0} ∈ 𝓝 p :=
      (isOpen_ne_fun hc continuous_const).mem_nhds h
    let dep : {p' : PureCap D.cusp.fan | pureHeight D.cusp.fan p' ≠ 0} → Collar := fun p' =>
      ⟨‖pureHeight D.cusp.fan p'.1‖, norm_pos_iff.mpr p'.2, pureHeight_lt_one D.cusp.fan p'.1⟩
    have hdep : Continuous dep :=
      Continuous.subtype_mk (hc.comp continuous_subtype_val).norm _
    have hcont : ContinuousOn (integralCapProjection D)
        {p' : PureCap D.cusp.fan | pureHeight D.cusp.fan p' ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict {p' : PureCap D.cusp.fan | pureHeight D.cusp.fan p' ≠ 0}
          (integralCapProjection D) = fun p' => (baseCuspEnd (1/2) (by norm_num)
            (ToricCap.angle (pureHeight D.cusp.fan p'.1), dep p') : CompactBase) :=
        funext fun p' => integralCapProjection_of_ne D p'.2
      rw [this]
      refine OnePoint.continuous_coe.comp ((continuous_baseCuspEnd (1/2) (by norm_num)).comp
        (Continuous.prodMk ?_ hdep))
      exact ToricCap.continuousOn_angle.comp_continuous (hc.comp continuous_subtype_val)
        (fun p' => p'.2)
    exact hcont.continuousAt hU

private theorem norm_pureHeight_attachment (D : AssemblyDatum K ι)
    (a : Boundary D.cusp.affine × Collar) :
    ‖pureHeight D.cusp.fan (integralAttachment D a)‖ = a.2 := by
  obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective a
  change ‖pureHeight D.cusp.fan (integralAttachment D (boundaryMk D.cusp.affine x s, r))‖ = r
  rw [pureHeight_attachment, norm_collarHeight]

private theorem integralAttachment_isOpenEmbedding [Countable ι] (D : AssemblyDatum K ι) :
    IsOpenEmbedding (integralAttachment D) := by
  have hU : IsOpen {q : PureCap D.cusp.fan | pureHeight D.cusp.fan q ≠ 0} :=
    isOpen_ne_fun (pureHeight_continuous D.cusp.fan) continuous_const
  exact hU.isOpenEmbedding_subtypeVal.comp ((pureCollar D.cusp).isOpenEmbedding.comp
    ((boundaryShear D.cusp D.cusp.attachment).symm.prodCongr (Homeomorph.refl Collar)).isOpenEmbedding)

private theorem integralAttachment_range (D : AssemblyDatum K ι) :
    Set.range (integralAttachment D) = {x | ‖pureHeight D.cusp.fan x‖ ≠ 0} := by
  have h : integralAttachment D = Subtype.val ∘ (pureCollar D.cusp) ∘
      ((boundaryShear D.cusp D.cusp.attachment).symm.prodCongr (Homeomorph.refl Collar)) := rfl
  rw [h, Set.range_comp, Set.range_comp, Homeomorph.range_coe, Set.image_univ,
    Homeomorph.range_coe, Set.image_univ]
  ext y
  simp only [Subtype.range_coe_subtype, Set.mem_ofPred_eq, norm_ne_zero_iff]

/-- Two points of the open piece in one orbit of the base. -/
private theorem openMk_base (D : AssemblyDatum K ι) (g : CyclicFreeProduct D.cusp.affine.order)
    (z : UpperHalfPlane) (x : RealSpace K) :
    ∃ x', openMk D z x = openMk D (baseRepresentation D g z) x' := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  obtain ⟨c, hc⟩ := torusMk_surjective (affineCocycle D.cusp.affine g)
  refine ⟨realAction D.cusp.affine g x + c, ?_⟩
  have : (baseRepresentation D g z, torusMk (realAction D.cusp.affine g x + c)) =
      g • (z, torusMk x) := by
    refine Prod.ext rfl ?_
    change _ = affineTorusAction D.cusp.affine g (torusMk x)
    rw [affineTorusAction_mk', map_add, hc]
  change _ = DiagonalQuotient.quotient _ _ _ (baseRepresentation D g z,
    torusMk (realAction D.cusp.affine g x + c))
  rw [this, DiagonalQuotient.quotient_smul]
  rfl

private theorem openMk_lattice (D : AssemblyDatum K ι) (z : UpperHalfPlane) (x : RealSpace K)
    (k : K) : openMk D z (x + latticeInclusion k) = openMk D z x := by
  unfold openMk
  rw [map_add, torusMk_latticeInclusion, add_zero]

private theorem openMk_continuous (D : AssemblyDatum K ι) :
    Continuous (fun p : UpperHalfPlane × RealSpace K => openMk D p.1 p.2) := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  exact (DiagonalQuotient.quotient_continuous _ _ _).comp
    (continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd))

private theorem exists_lattice_unitCube (D : AssemblyDatum K ι) (x : RealSpace K) :
    ∃ k : K, (fibreHomeo D).symm (x + latticeInclusion k) ∈ unitCube := by
  obtain ⟨l, hl⟩ := exists_translation_mem_unitCube ((fibreHomeo D).symm x)
  refine ⟨D.cusp.coordinates.symm (![l 0, l 1], ![l 2, l 3]), ?_⟩
  have h : (fibreHomeo D).symm (x + latticeInclusion (D.cusp.coordinates.symm (![l 0, l 1], ![l 2, l 3]))) =
      (fibreHomeo D).symm x + realVec l := by
    change (fibreLinear D).symm (x + _) = _
    rw [map_add]
    congr 1
    change (fibreHomeo D).symm _ = _
    rw [fibreHomeo_symm_lattice]
    funext i
    simp only [intCoords, AddEquiv.apply_symm_apply, realVec]
    fin_cases i <;> rfl
  rw [h]
  exact hl

/-- Over a deep horoball the open piece is in the image of the end. -/
private theorem openMk_mem_end (D : AssemblyDatum K ι) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2)
    {z : UpperHalfPlane} (hz : z ∈ horoball (1 / (2 * r))) (x : RealSpace K) :
    openMk D z x ∈ integralEnd D '' {a | ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r} := by
  have hzim : 1 / (2 * r) < (cuspCoord z).im := hz
  have h1 : (1:ℝ) ≤ 1 / (2 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hz' : z ∈ horoball (1/2) := by
    rw [mem_horoball_iff]; linarith
  let p : HoroTotal (1/2) := ⟨(z, 0), hz'⟩
  have hp := horoCoordInv_horoCoordFun (1/2) (by norm_num) p
  set q := horoCoordFun (1/2) (by norm_num) p with hq
  have hzq : horoPoint (1/2) (by norm_num) q.1.2 q.2 = z := congrArg (fun w => w.1.1) hp
  refine ⟨(boundaryMk D.cusp.affine x q.1.2, q.2), ?_, ?_⟩
  · change ‖pureHeight D.cusp.fan _‖ < r
    rw [norm_pureHeight_attachment]
    change (1/2) / (cuspCoord z).im < r
    rw [div_lt_iff₀ (UpperHalfPlane.im_pos _)]
    rw [div_lt_iff₀ (by positivity)] at hzim
    nlinarith
  · rw [integralEnd_mk, hzq]

private theorem core_compact (D : AssemblyDatum K ι) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1/2) :
    IsCompact (Set.univ \ (integralEnd D ''
      {a | ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r})) := by
  set S := integralEnd D '' {a | ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r}
  set R : ℝ := 1 / (4 * r) with hR
  have hR2 : 2 * R = 1 / (2 * r) := by rw [hR]; field_simp; ring
  have hRh : 1 / 2 ≤ R := by rw [hR, le_div_iff₀ (by positivity)]; linarith
  set ε : ℝ := 1 / (6 * R) with hε
  have hεpos : 0 < ε := by positivity
  have hset : {a : Boundary D.cusp.affine × Collar |
      ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r} = {a | (a.2 : ℝ) < r} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_pureHeight_attachment]
  have hopen : IsOpen S := by
    change IsOpen (integralEnd D '' _)
    rw [hset]
    exact integralEnd_isOpenMap D _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const)
  have hclosed : IsClosed (Set.univ \ S) := by
    rw [← Set.compl_eq_univ_sdiff]; exact hopen.isClosed_compl
  refine (((isCompact_coreTile hεpos).prod (isCompact_unitCube.image (fibreHomeo D).continuous)).image
    (openMk_continuous D)).of_isClosed_subset hclosed ?_
  rintro q ⟨-, hq⟩
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  obtain ⟨⟨z, t⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ q
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  change openMk D z x ∉ S at hq
  obtain ⟨γ, hγ⟩ := exists_baseAction_mem_closedTile z
  obtain ⟨x₁, hx₁⟩ := openMk_base D ((groupEquiv D).symm γ) z x
  rw [baseRepresentation_apply, MulEquiv.apply_symm_apply] at hx₁
  set w := baseAction γ z
  have hcore : w ∈ coreTile ε := by
    refine ⟨hγ, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases mem_horoball_of_im_lt hRh hγ hlt with h | h
    · rw [hR2] at h
      exact hq (hx₁ ▸ openMk_mem_end D hr hr1 h x₁)
    · rw [hR2] at h
      obtain ⟨x₂, hx₂⟩ := openMk_base D ((groupEquiv D).symm (a₂ ^ 3)) w x₁
      rw [baseRepresentation_apply, MulEquiv.apply_symm_apply] at hx₂
      exact hq (hx₁ ▸ hx₂ ▸ openMk_mem_end D hr hr1 h x₂)
  obtain ⟨k, hk⟩ := exists_lattice_unitCube D x₁
  refine ⟨(w, x₁ + latticeInclusion k), ⟨hcore, ⟨_, hk, (fibreHomeo D).apply_symm_apply _⟩⟩, ?_⟩
  change openMk D w (x₁ + latticeInclusion k) = openMk D z x
  rw [openMk_lattice, ← hx₁]

end Geometry


section LocalDiffeo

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

/-- If `g ∘ f` is a local diffeomorphism and `f` a surjective local diffeomorphism, then `g` is a
local diffeomorphism. -/
private theorem isLocalDiffeomorph_of_comp {E F G M N P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    [ChartedSpace F N] [TopologicalSpace P] [ChartedSpace G P] {f : M → N} {g : N → P}
    (hf : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (hsurj : Surjective f)
    (hgf : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ (g ∘ f)) :
    IsLocalDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ g := by
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  have hx := hf x
  have hL := hx.localInverse_isLocalDiffeomorphAt
  have hLx : hx.localInverse (f x) = x := hx.localInverse_left_inv (hx.localInverse_mem_target)
  have hcomp : IsLocalDiffeomorphAt 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ ((g ∘ f) ∘ hx.localInverse) (f x) := by
    have := hgf (hx.localInverse (f x))
    exact hL.comp (hg := this)
  refine isLocalDiffeomorphAt_of_eventuallyEq hcomp ?_
  filter_upwards [hx.localInverse_eventuallyEq_right] with y hy
  exact congrArg g hy.symm

/-- The product of two local diffeomorphisms is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_prodMap {E E' F F' M M' N N' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace M]
    [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M'] [TopologicalSpace N]
    [ChartedSpace F N] [TopologicalSpace N'] [ChartedSpace F' N'] {f : M → N} {g : M' → N'}
    (hf : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) (hg : IsLocalDiffeomorph 𝓘(ℝ,E') 𝓘(ℝ,F') ∞ g) :
    letI : ChartedSpace (E × E') (M × M') := prodChartedSpace E M E' M'
    letI : ChartedSpace (F × F') (N × N') := prodChartedSpace F N F' N'
    IsLocalDiffeomorph 𝓘(ℝ,E × E') 𝓘(ℝ,F × F') ∞ (Prod.map f g) := by
  letI : ChartedSpace (E × E') (M × M') := prodChartedSpace E M E' M'
  letI : ChartedSpace (F × F') (N × N') := prodChartedSpace F N F' N'
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
  intro x
  obtain ⟨Φ, hxΦ, hfΦ⟩ := hf x.1
  obtain ⟨Ψ, hxΨ, hgΨ⟩ := hg x.2
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv.prod Ψ.toPartialEquiv
            open_source := Φ.open_source.prod Ψ.open_source
            open_target := Φ.open_target.prod Ψ.open_target
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun },
    ⟨hxΦ, hxΨ⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  exact Prod.ext (hfΦ ha) (hgΨ hb)

end LocalDiffeo

section EndSmooth

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The boundary chart model `ℝ² × ℝ² × ℝ`. -/
private abbrev BModel := (Fin 2 → ℝ) × (Fin 2 → ℝ) × ℝ

/-- The open interval `(0, 1)` as an open subset of `ℝ`. -/
private def collarOpens : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0:ℝ) 1, isOpen_Ioo⟩

@[instance_reducible]
private def collarCharts : ChartedSpace ℝ Collar :=
  inferInstanceAs (ChartedSpace ℝ collarOpens)

/-- The charts of the parameter space `ℝ² × ℝ² × ℝ × (0, 1)`. -/
@[instance_reducible]
private def paramCharts : ChartedSpace (BModel × ℝ) (BModel × Collar) :=
  letI := collarCharts
  prodChartedSpace _ _ _ _

private theorem collar_manifold :
    letI := collarCharts
    IsManifold 𝓘(ℝ,ℝ) ∞ Collar :=
  inferInstanceAs (IsManifold 𝓘(ℝ,ℝ) ∞ collarOpens)

/-- The charts of the boundary times `(0, 1)`. -/
@[instance_reducible]
private def endCharts (D : AssemblyDatum K ι) :
    ChartedSpace (BModel × ℝ) (Boundary D.cusp.affine × Collar) :=
  letI := boundaryCharts D.cusp
  letI := collarCharts
  prodChartedSpace _ _ _ _

/-- The parametrization `((z, y, s), r) ↦ ([x(z, y), s], r)` of the boundary times `(0, 1)`. -/
private def endParam (D : AssemblyDatum K ι) (q : BModel × Collar) :
    Boundary D.cusp.affine × Collar :=
  (boundaryMk D.cusp.affine ((realCoordinates D.cusp).symm (q.1.1, q.1.2.1)) q.1.2.2, q.2)

private theorem endParam_surjective (D : AssemblyDatum K ι) : Surjective (endParam D) := by
  rintro ⟨b, r⟩
  obtain ⟨⟨⟨x, s⟩, r'⟩, h⟩ := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective (b, r)
  obtain ⟨hb, hr⟩ := Prod.mk.inj h
  refine ⟨(((realCoordinates D.cusp x).1, (realCoordinates D.cusp x).2, s), r), ?_⟩
  refine Prod.ext ?_ rfl
  rw [← hb]
  change boundaryMk _ ((realCoordinates D.cusp).symm (realCoordinates D.cusp x)) s = _
  rw [LinearEquiv.symm_apply_apply]

private theorem endParam_localDiffeo (D : AssemblyDatum K ι) :
    letI := paramCharts
    letI := endCharts D
    IsLocalDiffeomorph 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,BModel × ℝ) ∞ (endParam D) := by
  letI := collarCharts
  letI := boundaryCharts D.cusp
  haveI := collar_manifold
  have h1 := (boundaryCharts_local D.cusp).2
  have h2 : IsLocalDiffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (id : Collar → Collar) :=
    (Diffeomorph.refl 𝓘(ℝ,ℝ) Collar ∞).isLocalDiffeomorph
  exact isLocalDiffeomorph_prodMap h1 h2

/-- The horocyclic embedding `((z, y, s), r) ↦ (z(s, r), (z, y))` of the parameters into
`ℍ × ℝ⁴`. -/
private def horoEmbed (q : BModel × Collar) : Total 4 :=
  (horoPoint (1/2) (by norm_num) q.1.2.2 q.2, splitEquiv.symm (q.1.1, q.1.2.1))

private def paramHomeo : (BModel × Collar) ≃ₜ ((E 4 × ℝ) × Collar) where
  toFun q := ((splitEquiv.symm (q.1.1, q.1.2.1), q.1.2.2), q.2)
  invFun q := (((splitEquiv q.1.1).1, (splitEquiv q.1.1).2, q.1.2), q.2)
  left_inv q := by
    simp only [LinearEquiv.apply_symm_apply]
  right_inv q := by
    simp only [Prod.mk.eta, LinearEquiv.symm_apply_apply]
  continuous_toFun := by
    have : Continuous (splitEquiv.symm : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → E 4) :=
      splitEquiv.symm.toLinearMap.continuous_of_finiteDimensional
    fun_prop
  continuous_invFun := by
    have : Continuous (splitEquiv : E 4 → ((Fin 2 → ℝ) × (Fin 2 → ℝ))) :=
      splitEquiv.toLinearMap.continuous_of_finiteDimensional
    fun_prop

private theorem horoEmbed_eq : horoEmbed = Subtype.val ∘ (horoCoord (1/2) (by norm_num)).symm ∘
    paramHomeo := rfl

private theorem horoEmbed_isOpenEmbedding : IsOpenEmbedding horoEmbed := by
  rw [horoEmbed_eq]
  exact (isOpen_horoTotal (1/2)).isOpenEmbedding_subtypeVal.comp
    ((horoCoord (1/2) (by norm_num)).symm.isOpenEmbedding.comp paramHomeo.isOpenEmbedding)

private theorem horoEmbed_range : Set.range horoEmbed = {p : Total 4 | p.1 ∈ horoball (1/2)} := by
  rw [horoEmbed_eq, Set.range_comp, Set.range_comp, Homeomorph.range_coe, Set.image_univ,
    Homeomorph.range_coe, Set.image_univ, Subtype.range_coe_subtype]

private theorem horoEmbed_smooth :
    letI := paramCharts
    ContMDiff 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,ModelSpace) ∞ horoEmbed := by
  letI := collarCharts
  letI := paramCharts
  haveI := collar_manifold
  rw [contMDiff_into_total_iff]
  set F : BModel × ℝ → ModelSpace := fun q => tripleEquiv
    (UpperHalfPlane.mobius cuspCoordMat⁻¹ (((q.1.2.2 / 2 : ℝ) : ℂ) + (((1/2) / q.2 : ℝ) : ℂ) * Complex.I),
      fibreEquiv (splitEquiv.symm (q.1.1, q.1.2.1)))
  have hF : ContDiffOn ℝ ∞ F {q | 0 < q.2} := by
    have harg : ContDiffOn ℝ ∞ (fun q : BModel × ℝ => ((q.1.2.2 / 2 : ℝ) : ℂ) +
        (((1/2) / q.2 : ℝ) : ℂ) * Complex.I) {q | 0 < q.2} := by
      refine ContDiffOn.add ?_ (ContDiffOn.mul ?_ contDiffOn_const)
      · exact (Complex.ofRealCLM.contDiff.comp
          ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).div_const _)).contDiffOn
      · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
          (contDiffOn_const.div contDiff_snd.contDiffOn fun q hq => (ne_of_gt hq))
    refine tripleEquiv.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
    · refine (UpperHalfPlane.contDiffOn_mobius cuspCoordMat⁻¹).comp harg ?_
      intro q hq
      change 0 < ((((q.1.2.2 / 2 : ℝ) : ℂ) + (((1/2) / q.2 : ℝ) : ℂ) * Complex.I)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact div_pos (by norm_num) hq
    · refine (fibreEquiv.contDiff.comp ?_).contDiffOn
      exact (splitEquiv.symm.toContinuousLinearEquiv).contDiff.comp
        (contDiff_fst.comp contDiff_fst |>.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)))
  have hval : ContMDiff 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,BModel × ℝ) ∞
      (fun q : BModel × Collar => (q.1, (q.2 : ℝ))) := by
    have h : ContMDiff (𝓘(ℝ,BModel).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,BModel × ℝ) ∞
        (fun q : BModel × Collar => (q.1, (q.2 : ℝ))) :=
      contMDiff_fst.prodMk_space ((contMDiff_subtype_val (U := collarOpens)).comp contMDiff_snd)
    rwa [← modelWithCornersSelf_prod] at h
  refine (hF.contMDiffOn.comp_contMDiff hval fun q => q.2.2.1).congr fun q => ?_
  simp only [Function.comp_apply, totalChart, horoEmbed, F]
  rw [ToricCap.coe_horoPoint]

private theorem horoEmbed_inverse :
    letI := paramCharts
    ContMDiffOn 𝓘(ℝ,ModelSpace) 𝓘(ℝ,BModel × ℝ) ∞
      (horoEmbed_isOpenEmbedding.toOpenPartialHomeomorph horoEmbed).symm (Set.range horoEmbed) := by
  letI := collarCharts
  letI := paramCharts
  haveI := collar_manifold
  intro p hp
  have hp' : p.1 ∈ horoball (1/2) := by rw [horoEmbed_range] at hp; exact hp
  apply ContMDiffAt.contMDiffWithinAt
  classical
  let κ : Total 4 → BModel × Collar := fun p' =>
    if h : p'.1 ∈ horoball (1/2) then paramHomeo.symm (horoCoord (1/2) (by norm_num) ⟨p', h⟩)
    else ((0, 0, 0), ⟨1/2, by norm_num, by norm_num⟩)
  have hev : (horoEmbed_isOpenEmbedding.toOpenPartialHomeomorph horoEmbed).symm =ᶠ[𝓝 p] κ := by
    filter_upwards [(isOpen_horoTotal (1/2)).mem_nhds hp'] with p' hp''
    have hp3 : p' ∈ Set.range horoEmbed := by rw [horoEmbed_range]; exact hp''
    obtain ⟨q, rfl⟩ := hp3
    rw [horoEmbed_isOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    simp only [κ, dif_pos hp'']
    rw [Homeomorph.eq_symm_apply]
    have h : (⟨horoEmbed q, hp''⟩ : HoroTotal (1/2)) =
        (horoCoord (1/2) (by norm_num)).symm (paramHomeo q) := Subtype.ext rfl
    rw [h, Homeomorph.apply_symm_apply]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hH := ToricCap.contMDiff_horoParam (1/2) (by norm_num)
  have hκ1 : (fun p' => (κ p').1) =ᶠ[𝓝 p] fun p' => ((splitEquiv (ToricCap.horoParam (1/2) p').1).1,
      (splitEquiv (ToricCap.horoParam (1/2) p').1).2, (ToricCap.horoParam (1/2) p').2.1) := by
    filter_upwards [(isOpen_horoTotal (1/2)).mem_nhds hp'] with p' hp''
    simp only [κ, dif_pos hp'']
    rfl
  have hκ2 : (fun p' => ((κ p').2 : ℝ)) =ᶠ[𝓝 p] fun p' => (ToricCap.horoParam (1/2) p').2.2 := by
    filter_upwards [(isOpen_horoTotal (1/2)).mem_nhds hp'] with p' hp''
    simp only [κ, dif_pos hp'']
    rfl
  have hL : ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,BModel) ∞ (fun p' =>
      ((splitEquiv (ToricCap.horoParam (1/2) p').1).1,
        (splitEquiv (ToricCap.horoParam (1/2) p').1).2, (ToricCap.horoParam (1/2) p').2.1)) := by
    have hl : ContDiff ℝ ∞ (fun w : (Fin 4 → ℝ) × ℝ × ℝ =>
        ((splitEquiv w.1).1, (splitEquiv w.1).2, w.2.1)) := by
      have : ContDiff ℝ ∞ (splitEquiv : E 4 → _) := splitEquiv.toContinuousLinearEquiv.contDiff
      exact (contDiff_fst.comp (this.comp contDiff_fst)).prodMk
        ((contDiff_snd.comp (this.comp contDiff_fst)).prodMk (contDiff_fst.comp contDiff_snd))
    exact hl.contMDiff.comp hH
  have h1 : ContMDiffAt 𝓘(ℝ,ModelSpace) 𝓘(ℝ,BModel) ∞ (fun p' => (κ p').1) p :=
    hL.contMDiffAt.congr_of_eventuallyEq hκ1
  have h2 : ContMDiffAt 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ℝ) ∞ (fun p' => (κ p').2) p := by
    have h3 : ContMDiffAt 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ℝ) ∞
        (Subtype.val ∘ (fun p' => ((κ p').2 : collarOpens))) p :=
      (((contDiff_snd.comp contDiff_snd).contMDiff.comp hH).contMDiffAt).congr_of_eventuallyEq hκ2
    exact (ContMDiffAt.subtypeVal_comp_iff collarOpens _ p).mp h3
  rw [modelWithCornersSelf_prod]
  exact h1.prodMk h2

private theorem horoEmbed_localDiffeo :
    letI := paramCharts
    IsLocalDiffeomorph 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,ModelSpace) ∞ horoEmbed := by
  letI := paramCharts
  haveI : Nonempty (BModel × Collar) := ⟨((0, 0, 0), ⟨1/2, by norm_num, by norm_num⟩)⟩
  exact Glue.isLocalDiffeomorph_of_isOpenEmbedding horoEmbed_isOpenEmbedding horoEmbed_smooth
    horoEmbed_inverse

private theorem integralEnd_endParam (D : AssemblyDatum K ι) :
    integralEnd D ∘ endParam D = openProj D ∘ horoEmbed := by
  funext q
  change openMk D _ _ = openMk D _ _
  congr 1
  change _ = (realCoordinates D.cusp).symm (splitEquiv (splitEquiv.symm (q.1.1, q.1.2.1)))
  rw [LinearEquiv.apply_symm_apply]

private theorem integralEnd_localDiffeo [Countable ι] (D : AssemblyDatum K ι) :
    letI := endCharts D
    letI := integralOpenCharts D
    IsLocalDiffeomorph 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,ModelSpace) ∞ (integralEnd D) := by
  letI := paramCharts
  letI := endCharts D
  letI := integralOpenCharts D
  refine isLocalDiffeomorph_of_comp (endParam_localDiffeo D) (endParam_surjective D) ?_
  rw [integralEnd_endParam]
  intro q
  exact (horoEmbed_localDiffeo q).comp (hg := integralOpenCharts_quotient D (horoEmbed q))

end EndSmooth


section Geometry

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem truncation_compact (D : AssemblyDatum K ι) (r : ℝ) (hr : 0 < r) (_hr1 : r < 1) :
    IsCompact (Set.univ \ (integralEnd D ''
      {a | ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r})) := by
  by_cases h : r ≤ 1/2
  · exact core_compact D hr h
  · push Not at h
    refine (core_compact D (by norm_num : (0:ℝ) < 1/2) le_rfl).of_isClosed_subset ?_ ?_
    · have hset : {a : Boundary D.cusp.affine × Collar |
          ‖pureHeight D.cusp.fan (integralAttachment D a)‖ < r} = {a | (a.2 : ℝ) < r} := by
        ext a
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_pureHeight_attachment]
      rw [← Set.compl_eq_univ_sdiff, hset]
      exact (integralEnd_isOpenMap D _ (isOpen_lt (continuous_subtype_val.comp continuous_snd)
        continuous_const)).isClosed_compl
    · refine Set.sdiff_subset_sdiff_right (Set.image_mono fun a ha => ?_)
      change _ < r
      exact lt_trans ha h

private theorem open_avoids (D : AssemblyDatum K ι) (x : OpenAssembly D) :
    integralOpenProjection D x ≠ cuspPoint := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  induction x using Quotient.inductionOn with
  | h p => exact OnePoint.coe_ne_infty _

end Geometry

/-- The completion datum of the integral assembly. -/
def integralGeometry {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    Completion.Datum (Boundary D.cusp.affine × Collar) (OpenAssembly D)
      (PureCap D.cusp.fan) CompactBase where
  e := integralEnd D
  j := integralAttachment D
  e_open := integralEnd_isOpenEmbedding D
  j_open := integralAttachment_isOpenEmbedding D
  height := fun x => ‖pureHeight D.cusp.fan x‖
  height_continuous := (pureHeight_continuous D.cusp.fan).norm
  height_nonnegative := fun _ => norm_nonneg _
  height_lt_one := pureHeight_lt_one D.cusp.fan
  range_j := integralAttachment_range D
  cusp := cuspPoint
  openProjection := integralOpenProjection D
  capProjection := integralCapProjection D
  open_continuous := integralOpenProjection_continuous D
  cap_continuous := integralCapProjection_continuous D
  overlap := integralProjection_overlap D
  open_avoids := open_avoids D
  cap_zero := fun _ hx => integralCapProjection_of_eq D (norm_eq_zero.mp hx)
  cap_compact := fun r hr hr1 => (pure_wholeTube D.cusp.fan).2.2.2.2.2.1 r hr.le hr1
  truncation_compact := truncation_compact D

theorem integralGeometry_values {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    (integralGeometry D).e = integralEnd D ∧
    (integralGeometry D).j = integralAttachment D ∧
    (integralGeometry D).height = (fun x => ‖pureHeight D.cusp.fan x‖) ∧
    (integralGeometry D).openProjection = integralOpenProjection D ∧
    (integralGeometry D).capProjection = integralCapProjection D :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


section AttachSmooth

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

/-- The boundary parametrization of the boundary charts. -/
private def bParam (D : AssemblyDatum K ι) (p : BModel) : Boundary D.cusp.affine :=
  boundaryMk D.cusp.affine ((realCoordinates D.cusp).symm (p.1, p.2.1)) p.2.2

private theorem bParam_surjective (D : AssemblyDatum K ι) : Surjective (bParam D) := by
  intro b
  obtain ⟨⟨⟨x, s⟩, r'⟩, h⟩ := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective
    (b, (⟨1/2, by norm_num, by norm_num⟩ : Collar))
  refine ⟨((realCoordinates D.cusp x).1, (realCoordinates D.cusp x).2, s), ?_⟩
  rw [← (Prod.mk.inj h).1]
  change boundaryMk _ ((realCoordinates D.cusp).symm (realCoordinates D.cusp x)) s = _
  rw [LinearEquiv.symm_apply_apply]

/-- The attachment shear in the cusp coordinates of the torus factor. -/
private def shearPart (D : AssemblyDatum K ι) (ν : K) (p : BModel) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (p.1, p.2.1) + p.2.2 • realCoordinates D.cusp (latticeInclusion ν) +
    (p.2.2 * (p.2.2 - 1) / 2) • realCoordinates D.cusp
      (realEquiv ((D.cusp.affine.linear 0 * D.cusp.affine.linear 1)⁻¹).toAddEquiv
        (latticeInclusion ν) - latticeInclusion ν)

/-- The attachment shear in boundary coordinates. -/
private def shearCoord (D : AssemblyDatum K ι) (ν : K) (p : BModel) : BModel :=
  ((shearPart D ν p).1, (shearPart D ν p).2, p.2.2)

private theorem shearCoord_contDiff (D : AssemblyDatum K ι) (ν : K) :
    ContDiff ℝ ∞ (shearCoord D ν) := by
  have hs : ContDiff ℝ ∞ (fun p : BModel => p.2.2) := contDiff_snd.comp contDiff_snd
  have hw : ContDiff ℝ ∞ (shearPart D ν) := by
    unfold shearPart
    refine ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).add
      (hs.smul contDiff_const)).add ?_
    exact ((hs.mul (hs.sub contDiff_const)).div_const _).smul contDiff_const
  exact (contDiff_fst.comp hw).prodMk ((contDiff_snd.comp hw).prodMk hs)

private theorem shear_bParam (D : AssemblyDatum K ι) (ν : K) :
    boundaryShear D.cusp ν ∘ bParam D = bParam D ∘ shearCoord D ν := by
  funext p
  simp only [Function.comp_apply, bParam]
  rw [boundaryShear_mk]
  congr 1
  rw [LinearEquiv.eq_symm_apply]
  simp only [shearCoord, shearPart, map_add, LinearEquiv.apply_symm_apply, shearPolynomial,
    map_smul, map_sub]
  rw [Prod.mk.eta]
  abel

private theorem shear_smooth (D : AssemblyDatum K ι) (ν : K) :
    letI := boundaryCharts D.cusp
    ContMDiff 𝓘(ℝ,BModel) 𝓘(ℝ,BModel) ∞ (boundaryShear D.cusp ν) := by
  letI := boundaryCharts D.cusp
  have h := (boundaryCharts_local D.cusp).2
  refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,BModel) 𝓘(ℝ,BModel) 𝓘(ℝ,BModel) h
    (bParam_surjective D) ?_
  have : (⇑(boundaryShear D.cusp ν) ∘ fun p : BModel =>
      boundaryMk D.cusp.affine ((realCoordinates D.cusp).symm (p.1, p.2.1)) p.2.2) =
      bParam D ∘ shearCoord D ν := shear_bParam D ν
  rw [this]
  exact h.contMDiff.comp (shearCoord_contDiff D ν).contMDiff

private theorem attachShear_smooth (D : AssemblyDatum K ι) (ν : K) :
    letI := endCharts D
    ContMDiff 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,BModel × ℝ) ∞
      (fun a : Boundary D.cusp.affine × Collar => (boundaryShear D.cusp ν a.1, a.2)) := by
  letI := collarCharts
  letI := boundaryCharts D.cusp
  letI := endCharts D
  rw [modelWithCornersSelf_prod]
  exact (shear_smooth D ν).prodMap contMDiff_id

private theorem nonempty_end (D : AssemblyDatum K ι) : Nonempty (Boundary D.cusp.affine × Collar) :=
  ⟨(boundaryMk D.cusp.affine 0 0, ⟨1/2, by norm_num, by norm_num⟩)⟩

private instance nonemptyEnd (D : AssemblyDatum K ι) :
    Nonempty (Boundary D.cusp.affine × Collar) := nonempty_end D

private instance nonemptyOpen (D : AssemblyDatum K ι) : Nonempty (OpenAssembly D) :=
  (nonempty_end D).map (integralEnd D)

private instance nonemptyCap (D : AssemblyDatum K ι) : Nonempty (PureCap D.cusp.fan) :=
  (nonempty_end D).map (integralAttachment D)

private theorem integralAttachment_localDiffeo [Countable ι] (D : AssemblyDatum K ι) :
    letI := endCharts D
    letI := (pureAtlas D.cusp.fan).charts
    IsLocalDiffeomorph 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,Fin 3 → ℂ) ∞ (integralAttachment D) := by
  letI := collarCharts
  letI := boundaryCharts D.cusp
  letI := endCharts D
  letI := (pureAtlas D.cusp.fan).charts
  haveI := nonempty_end D
  obtain ⟨hcol, hinv⟩ := pureCollar_smooth D.cusp
  have hsh := attachShear_smooth D (-D.cusp.attachment)
  have hj : integralAttachment D = (fun p => (pureCollar D.cusp p).val) ∘
      (fun a : Boundary D.cusp.affine × Collar => (boundaryShear D.cusp (-D.cusp.attachment) a.1, a.2)) := by
    funext a
    simp only [integralAttachment, Function.comp_apply, boundaryShear_inverse]
  have hs : ContMDiff 𝓘(ℝ,BModel × ℝ) 𝓘(ℝ,Fin 3 → ℂ) ∞ (integralAttachment D) := by
    rw [hj]; exact hcol.comp hsh
  refine Glue.isLocalDiffeomorph_of_isOpenEmbedding (integralAttachment_isOpenEmbedding D) hs ?_
  classical
  let U : TopologicalSpace.Opens (PureCap D.cusp.fan) :=
    ⟨{x | pureHeight D.cusp.fan x ≠ 0}, isOpen_ne_fun (pureHeight_continuous _) continuous_const⟩
  let colinv : PureCap D.cusp.fan → Boundary D.cusp.affine × Collar := fun y =>
    if h : pureHeight D.cusp.fan y ≠ 0 then (pureCollar D.cusp).symm ⟨y, h⟩
    else Classical.arbitrary _
  have hU := hinv U rfl
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  have hyU : y ∈ U := by
    have : y ∈ Set.range (integralAttachment D) := hy
    rw [integralAttachment_range] at this
    exact norm_ne_zero_iff.mp this
  have hcolinv : ContMDiffAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,BModel × ℝ) ∞ colinv y := by
    have h1 : ContMDiffAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,BModel × ℝ) ∞ (fun x : U => colinv x) ⟨y, hyU⟩ := by
      refine (hU ⟨y, hyU⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      have hx : pureHeight D.cusp.fan x ≠ 0 := x.2
      simp only [colinv]
      rw [dif_pos hx]
    exact contMDiffAt_subtype_iff.mp h1
  have hg : ContMDiffAt 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,BModel × ℝ) ∞
      (fun y => (boundaryShear D.cusp D.cusp.attachment (colinv y).1, (colinv y).2)) y :=
    (attachShear_smooth D D.cusp.attachment).contMDiffAt.comp y hcolinv
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds hyU] with y' hy'
  have hy'r : y' ∈ Set.range (integralAttachment D) := by
    rw [integralAttachment_range]; exact norm_ne_zero_iff.mpr hy'
  obtain ⟨a, rfl⟩ := hy'r
  rw [(integralAttachment_isOpenEmbedding D).toOpenPartialHomeomorph_left_inv]
  have hca : colinv (integralAttachment D a) =
      ((boundaryShear D.cusp D.cusp.attachment).symm a.1, a.2) := by
    have hne : pureHeight D.cusp.fan (integralAttachment D a) ≠ 0 := hy'
    simp only [colinv]
    rw [dif_pos hne, Homeomorph.symm_apply_eq]
    rfl
  rw [hca, Homeomorph.apply_symm_apply]

end AttachSmooth

section GluingSmooth

/-- The inverse of an open embedding which is a local diffeomorphism is smooth on the image. -/
private theorem contMDiffAt_openEmbedding_symm {E F B C : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
    [ChartedSpace E B] [TopologicalSpace C] [ChartedSpace F C] [Nonempty B] (i : B → C)
    (hi : IsOpenEmbedding i) (his : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ i) (b : B) :
    ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (hi.toOpenPartialHomeomorph i).symm (i b) := by
  have hloc := his b
  apply hloc.localInverse_contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  have h1 : i (hloc.localInverse y) = y := hloc.localInverse_right_inv hy
  conv_lhs => rw [← h1]
  exact hi.toOpenPartialHomeomorph_left_inv

/-- The transition of a gluing along two open embeddings which are local diffeomorphisms is
smooth. -/
private theorem transition_smooth {E F G A X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace E A] [TopologicalSpace X]
    [ChartedSpace F X] [TopologicalSpace Y] [ChartedSpace G Y] [Nonempty A]
    {e : A → X} {j : A → Y} (he : IsOpenEmbedding e)
    (hes : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e) (hjs : IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,G) ∞ j) :
    ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,G) ∞ (_root_.Glue.transitionLR he j) (Set.range e) := by
  rintro _ ⟨a, rfl⟩
  exact ((hjs.contMDiff _).comp _ (contMDiffAt_openEmbedding_symm e he hes a)).contMDiffWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace E X] [ChartedSpace E Y]
  [Nonempty A] [Nonempty X] [Nonempty Y] {e : A → X} {f : A → Y}

private theorem glue_inl_localDiffeo
    [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hLR : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.transitionLR he f) (Set.range e))
    (hRL : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.transitionRL hf e) (Set.range f)) :
    letI := _root_.Glue.chartedSpace (E := E) he hf
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inl e f) := by
  let _i := _root_.Glue.chartedSpace (E := E) he hf
  have hman : IsManifold 𝓘(ℝ, E) ∞ (_root_.Glue e f) := _root_.Glue.isManifold he hf ∞ hLR hRL
  intro x
  have hL : ∀ x : X, _root_.Glue.chartL (E := E) he hf x ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (_root_.Glue e f) :=
    fun x => IsManifold.subset_maximalAtlas (Or.inl ⟨x, rfl⟩)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inl e f) := by
    intro x
    rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (hL x)
      (mem_chart_source E x)
      ((_root_.Glue.inl_mem_chartL_source_iff he hf x x).2 (mem_chart_source E x))]
    refine ⟨(_root_.Glue.continuous_inl e f).continuousAt, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show chartAt E x ((_root_.Glue.inlHomeo he hf).symm
      (_root_.Glue.inl e f ((chartAt E x).symm z))) = z
    rw [_root_.Glue.inlHomeo_symm_inl, (chartAt E x).right_inv hz]
  have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inlHomeo he hf).symm
      (_root_.Glue.inlHomeo he hf).target := by
    intro y hy
    have hy' : y ∈ range (_root_.Glue.inl e f) := by
      rwa [_root_.Glue.inlHomeo, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
    obtain ⟨x, rfl⟩ := hy'
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_of_mem_maximalAtlas (hL x) (IsManifold.chart_mem_maximalAtlas x)
      ((_root_.Glue.inl_mem_chartL_source_iff he hf x x).2 (mem_chart_source E x))
      (by rw [_root_.Glue.inlHomeo_symm_inl]; exact mem_chart_source E x)]
    refine ⟨(_root_.Glue.inlHomeo he hf).continuousAt_symm hy, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    have hpt : _root_.Glue.chartL (E := E) he hf x (_root_.Glue.inl e f x) = chartAt E x x := by
      rw [_root_.Glue.chartL_apply, _root_.Glue.inlHomeo_symm_inl]
    rw [hpt]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with z hz
    show chartAt E x ((_root_.Glue.inlHomeo he hf).symm
      ((_root_.Glue.chartL (E := E) he hf x).symm z)) = z
    rw [_root_.Glue.chartL_symm_apply, _root_.Glue.inlHomeo_symm_inl, (chartAt E x).right_inv hz]
  refine ⟨{ toPartialEquiv := (_root_.Glue.inlHomeo he hf).toPartialEquiv
            open_source := (_root_.Glue.inlHomeo he hf).open_source
            open_target := (_root_.Glue.inlHomeo he hf).open_target
            contMDiffOn_toFun := hsm.contMDiffOn
            contMDiffOn_invFun := hinv }, by simp [_root_.Glue.inlHomeo], fun _ _ => rfl⟩

private theorem glue_inr_localDiffeo
    [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (hLR : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.transitionLR he f) (Set.range e))
    (hRL : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.transitionRL hf e) (Set.range f)) :
    letI := _root_.Glue.chartedSpace (E := E) he hf
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inr e f) := by
  let _i := _root_.Glue.chartedSpace (E := E) he hf
  have hman : IsManifold 𝓘(ℝ, E) ∞ (_root_.Glue e f) := _root_.Glue.isManifold he hf ∞ hLR hRL
  intro y
  have hR : ∀ y : Y, _root_.Glue.chartR (E := E) he hf y ∈
      IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ (_root_.Glue e f) :=
    fun y => IsManifold.subset_maximalAtlas (Or.inr ⟨y, rfl⟩)
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inr e f) := by
    intro y
    rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) (hR y)
      (mem_chart_source E y)
      ((_root_.Glue.inr_mem_chartR_source_iff he hf y y).2 (mem_chart_source E y))]
    refine ⟨(_root_.Glue.continuous_inr e f).continuousAt, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with z hz
    show chartAt E y ((_root_.Glue.inrHomeo he hf).symm
      (_root_.Glue.inr e f ((chartAt E y).symm z))) = z
    rw [_root_.Glue.inrHomeo_symm_inr, (chartAt E y).right_inv hz]
  have hinv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (_root_.Glue.inrHomeo he hf).symm
      (_root_.Glue.inrHomeo he hf).target := by
    intro z hz
    have hz' : z ∈ range (_root_.Glue.inr e f) := by
      rwa [_root_.Glue.inrHomeo, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
    obtain ⟨y, rfl⟩ := hz'
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff_of_mem_maximalAtlas (hR y) (IsManifold.chart_mem_maximalAtlas y)
      ((_root_.Glue.inr_mem_chartR_source_iff he hf y y).2 (mem_chart_source E y))
      (by rw [_root_.Glue.inrHomeo_symm_inr]; exact mem_chart_source E y)]
    refine ⟨(_root_.Glue.inrHomeo he hf).continuousAt_symm hz, ?_⟩
    simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      range_id, contDiffWithinAt_univ, Function.comp_apply, id_eq]
    have hpt : _root_.Glue.chartR (E := E) he hf y (_root_.Glue.inr e f y) = chartAt E y y := by
      rw [_root_.Glue.chartR_apply, _root_.Glue.inrHomeo_symm_inr]
    rw [hpt]
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E y).open_target.mem_nhds (mem_chart_target E y)] with w hw
    show chartAt E y ((_root_.Glue.inrHomeo he hf).symm
      ((_root_.Glue.chartR (E := E) he hf y).symm w)) = w
    rw [_root_.Glue.chartR_symm_apply, _root_.Glue.inrHomeo_symm_inr, (chartAt E y).right_inv hw]
  refine ⟨{ toPartialEquiv := (_root_.Glue.inrHomeo he hf).toPartialEquiv
            open_source := (_root_.Glue.inrHomeo he hf).open_source
            open_target := (_root_.Glue.inrHomeo he hf).open_target
            contMDiffOn_toFun := hsm.contMDiffOn
            contMDiffOn_invFun := hinv }, by simp [_root_.Glue.inrHomeo], fun _ _ => rfl⟩

end GluingSmooth

/-- The charts of the integral assembly: the charts of the open piece and of the pure cap. -/
@[instance_reducible]
def integralCharts {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    ChartedSpace ModelSpace (IntegralAssembly D) :=
  letI := integralOpenCharts D
  letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
  _root_.Glue.gluingCharts (H := ModelSpace) (integralEnd D) (integralAttachment D)
    (integralEnd_isOpenEmbedding D) (integralAttachment_isOpenEmbedding D)

section GluingSmooth

variable {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type}

private theorem integral_transitions [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralOpenCharts D
    letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
    ContMDiffOn 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞
      (_root_.Glue.transitionLR (integralEnd_isOpenEmbedding D) (integralAttachment D))
      (Set.range (integralEnd D)) ∧
    ContMDiffOn 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞
      (_root_.Glue.transitionRL (integralAttachment_isOpenEmbedding D) (integralEnd D))
      (Set.range (integralAttachment D)) := by
  letI := endCharts D
  letI := integralOpenCharts D
  letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
  haveI := nonempty_end D
  exact ⟨transition_smooth (integralEnd_isOpenEmbedding D) (integralEnd_localDiffeo D)
      (integralAttachment_localDiffeo D),
    transition_smooth (integralAttachment_isOpenEmbedding D) (integralAttachment_localDiffeo D)
      (integralEnd_localDiffeo D)⟩

private theorem pure_real_manifold [Countable ι] (P : PeriodicFan 2 ι) :
    letI : ChartedSpace ModelSpace (PureCap P) := (pureAtlas P).charts
    IsManifold 𝓘(ℝ,ModelSpace) ∞ (PureCap P) := by
  letI : ChartedSpace ModelSpace (PureCap P) := (pureAtlas P).charts
  haveI := (pureAtlas P).manifold
  exact ComplexManifold.induced_real_isManifold

private theorem integralCharts_eq [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralOpenCharts D
    letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
    integralCharts D = _root_.Glue.chartedSpace (E := ModelSpace) (integralEnd_isOpenEmbedding D)
      (integralAttachment_isOpenEmbedding D) := by
  unfold integralCharts _root_.Glue.gluingCharts
  rw [dif_pos (nonempty_end D)]

end GluingSmooth

theorem integralCharts_local {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralCharts D
    letI := integralOpenCharts D
    letI := (pureAtlas D.cusp.fan).charts
    IsLocalDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞
      (_root_.Glue.inl (integralEnd D) (integralAttachment D)) ∧
    IsLocalDiffeomorph 𝓘(ℝ,Fin 3 → ℂ) 𝓘(ℝ,ModelSpace) ∞
      (_root_.Glue.inr (integralEnd D) (integralAttachment D)) := by
  haveI := nonempty_end D
  haveI : Nonempty (OpenAssembly D) := (nonempty_end D).map (integralEnd D)
  haveI : Nonempty (PureCap D.cusp.fan) := (nonempty_end D).map (integralAttachment D)
  letI := integralOpenCharts D
  letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
  haveI := open_manifold D
  haveI := pure_real_manifold D.cusp.fan
  obtain ⟨hLR, hRL⟩ := integral_transitions D
  rw [integralCharts_eq]
  exact ⟨glue_inl_localDiffeo _ _ hLR hRL, glue_inr_localDiffeo _ _ hLR hRL⟩

theorem integralAssembly_properties {K : Type} [AddCommGroup K]
    [Module.Free ℤ K] [Module.Finite ℤ K] {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    letI := integralCharts D
    IsOpenEmbedding (integralEnd D) ∧ IsOpenEmbedding (integralAttachment D) ∧
    CompactSpace (IntegralAssembly D) ∧ T2Space (IntegralAssembly D) ∧
    SecondCountableTopology (IntegralAssembly D) ∧
    IsManifold 𝓘(ℝ,ModelSpace) ∞ (IntegralAssembly D) ∧ Continuous (integralProjection D) := by
  haveI := nonempty_end D
  haveI : Nonempty (OpenAssembly D) := (nonempty_end D).map (integralEnd D)
  haveI : Nonempty (PureCap D.cusp.fan) := (nonempty_end D).map (integralAttachment D)
  haveI := open_t2 D
  haveI := open_secondCountable D
  obtain ⟨-, -, hT2C, hSCC, -⟩ := pure_wholeTube D.cusp.fan
  obtain ⟨hT2, hSC, hC, hcont, -, -⟩ := Completion.compact_completion (integralGeometry D)
  refine ⟨integralEnd_isOpenEmbedding D, integralAttachment_isOpenEmbedding D, hC, hT2, hSC,
    ?_, hcont⟩
  letI := integralOpenCharts D
  letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
  haveI := open_manifold D
  haveI := pure_real_manifold D.cusp.fan
  obtain ⟨hLR, hRL⟩ := integral_transitions D
  rw [integralCharts_eq]
  exact _root_.Glue.isManifold _ _ ∞ hLR hRL


section Functor

variable {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type}

private theorem cast_cast {m m' m'' : Fin 2 → ℕ} (h₁ : m = m') (h₂ : m' = m'')
    (g : CyclicFreeProduct m) :
    MulEquiv.cast (M := CyclicFreeProduct) h₂ (MulEquiv.cast (M := CyclicFreeProduct) h₁ g) =
      MulEquiv.cast (M := CyclicFreeProduct) (h₁.trans h₂) g := by
  subst h₁; subst h₂; rfl

private theorem base_equivariant {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) (g : CyclicFreeProduct D.cusp.affine.order)
    (z : UpperHalfPlane) :
    (Homeomorph.refl UpperHalfPlane) (baseRepresentation D g z) =
      baseRepresentation D' (MulEquiv.cast (M := CyclicFreeProduct) f.affine.order_eq g)
        ((Homeomorph.refl UpperHalfPlane) z) := by
  change Center.Native.Algebra.nativeBasePerm (MulEquiv.cast (M := CyclicFreeProduct) D.order_eq g) z =
    Center.Native.Algebra.nativeBasePerm (MulEquiv.cast (M := CyclicFreeProduct) D'.order_eq
      (MulEquiv.cast (M := CyclicFreeProduct) f.affine.order_eq g)) z
  rw [cast_cast]

/-- The map of open pieces of an isomorphism, `[z, [x]] ↦ [z, [u x]]`. -/
private def openMap {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) : OpenAssembly D ≃ₜ OpenAssembly D' :=
  RealizationFunctor.AffineQuotient.orbitMap f.affine (baseRepresentation D) (baseRepresentation D')
    (Homeomorph.refl UpperHalfPlane) (base_equivariant f)

private theorem openMap_mk {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) (z : UpperHalfPlane) (x : RealSpace K) :
    openMap f (openMk D z x) = openMk D' z (realEquiv f.affine.lattice x) := rfl

private theorem openMk_induction (D : AssemblyDatum K ι) {P : OpenAssembly D → Prop}
    (h : ∀ z x, P (openMk D z x)) (q : OpenAssembly D) : P q := by
  letI := MulAction.compHom UpperHalfPlane (baseRepresentation D)
  letI := MulAction.compHom (LatticeTorus K) (affineTorusAction D.cusp.affine)
  obtain ⟨⟨z, t⟩, rfl⟩ := DiagonalQuotient.quotient_surjective _ _ _ q
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  exact h z x

/-- The transport of pure caps along an equality of fans. -/
private def fanCast {P P' : PeriodicFan 2 ι} (h : P = P') : PureCap P ≃ₜ PureCap P' :=
  h ▸ Homeomorph.refl (PureCap P)

private theorem capMap_eq {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) : MarkedFunctor.capMap f = fanCast f.fan := rfl

private theorem fanCast_trans {P P' P'' : PeriodicFan 2 ι} (h₁ : P = P') (h₂ : P' = P'')
    (y : PureCap P) : fanCast h₂ (fanCast h₁ y) = fanCast (h₁.trans h₂) y := by
  subst h₁; subst h₂; rfl

private theorem fanCast_rfl {P : PeriodicFan 2 ι} (y : PureCap P) : fanCast rfl y = y := rfl

/-- The cap projection, as a function of the fan. -/
private def capProj (P : PeriodicFan 2 ι) (x : PureCap P) : CompactBase := by
  classical
  exact if h : pureHeight P x = 0 then cuspPoint
  else (baseCuspEnd (1/2) (by norm_num)
    (ToricCap.angle (pureHeight P x),
      ⟨‖pureHeight P x‖,norm_pos_iff.mpr h,pureHeight_lt_one P x⟩) : CompactBase)

private theorem capProj_eq (D : AssemblyDatum K ι) :
    integralCapProjection D = capProj D.cusp.fan := by
  funext x
  unfold integralCapProjection capProj
  congr 1

private theorem capProj_fanCast {P P' : PeriodicFan 2 ι} (h : P = P') (y : PureCap P) :
    capProj P' (fanCast h y) = capProj P y := by
  subst h; rfl

private theorem fanCast_smooth [Countable ι] {P P' : PeriodicFan 2 ι} (h : P = P') :
    letI := (pureAtlas P).charts
    letI := (pureAtlas P').charts
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (fanCast h) := by
  subst h
  letI := (pureAtlas P).charts
  exact contMDiff_id

/-- The real cusp coordinates are preserved by an isomorphism. -/
private theorem iso_realCoordinates {D : CuspDatum K ι} {D' : CuspDatum L ι}
    (f : MarkedFunctor.Iso D D') (y : RealSpace K) :
    realCoordinates D' (realEquiv f.affine.lattice y) = realCoordinates D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul r k =>
    have h1 : (r ⊗ₜ[ℤ] k : RealSpace K) = r • latticeInclusion k := by
      rw [latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [realEquiv_apply_tmul, h1]
    have h2 : (r ⊗ₜ[ℤ] f.affine.lattice k : RealSpace L) =
        r • latticeInclusion (f.affine.lattice k) := by
      rw [latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h2, map_smul, map_smul, realCoordinates_lattice, realCoordinates_lattice, f.coordinates]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem openMap_openProj [Countable ι] {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) : openMap f ∘ openProj D = openProj D' := by
  funext p
  change openMk D' p.1 (realEquiv f.affine.lattice ((realCoordinates D.cusp).symm _)) =
    openMk D' p.1 ((realCoordinates D'.cusp).symm _)
  congr 1
  rw [LinearEquiv.eq_symm_apply, iso_realCoordinates, LinearEquiv.apply_symm_apply]

private theorem openProj_surjective (D : AssemblyDatum K ι) : Surjective (openProj D) := by
  letI := totalAction D
  exact (open_covering D).surjective

private theorem openMap_smooth [Countable ι] {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) :
    letI := integralOpenCharts D
    letI := integralOpenCharts D'
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (openMap f) ∧
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (openMap f).symm := by
  letI := integralOpenCharts D
  letI := integralOpenCharts D'
  have h := integralOpenCharts_quotient D
  have h' := integralOpenCharts_quotient D'
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace)
      𝓘(ℝ,ModelSpace) h (openProj_surjective D) ?_
    have : (⇑(openMap f) ∘ fun p : Total 4 => openMk D p.1 ((realCoordinates D.cusp).symm
        (![p.2 0,p.2 1],![p.2 2,p.2 3]))) = openProj D' := openMap_openProj f
    rw [this]
    exact h'.contMDiff
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace)
      𝓘(ℝ,ModelSpace) h' (openProj_surjective D') ?_
    have : (⇑(openMap f).symm ∘ fun p : Total 4 => openMk D' p.1 ((realCoordinates D'.cusp).symm
        (![p.2 0,p.2 1],![p.2 2,p.2 3]))) = openProj D := by
      funext p
      simp only [Function.comp_apply]
      rw [Homeomorph.symm_apply_eq]
      exact (congrFun (openMap_openProj f) p).symm
    rw [this]
    exact h.contMDiff

private theorem end_square {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) (a : Boundary D.cusp.affine × Collar) :
    openMap f (integralEnd D a) =
      integralEnd D' (((MarkedFunctor.boundaryMap f).prodCongr (Homeomorph.refl Collar)).toEquiv a) := by
  obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ := (boundaryParam_isOpenQuotientMap D.cusp.affine).surjective a
  rfl

private theorem cap_square {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) (a : Boundary D.cusp.affine × Collar) :
    MarkedFunctor.capMap f (integralAttachment D a) =
      integralAttachment D' (((MarkedFunctor.boundaryMap f).prodCongr (Homeomorph.refl Collar)).toEquiv a) :=
  MarkedFunctor.collar_square f a.1 a.2

end Functor

/-- The homeomorphism of integral assemblies of an isomorphism of marked cusp data. -/
def integralMap {K L : Type} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type} [Countable ι] {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) : IntegralAssembly D ≃ₜ IntegralAssembly D' :=
  _root_.Glue.diagramHomeomorph (integralEnd D) (integralAttachment D) (integralEnd D')
    (integralAttachment D') ((MarkedFunctor.boundaryMap f).prodCongr (Homeomorph.refl Collar)).toEquiv
    (openMap f) (MarkedFunctor.capMap f) (end_square f) (cap_square f)

theorem integralMap_values {K L : Type} [AddCommGroup K] [AddCommGroup L]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    {ι : Type} [Countable ι] {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) :
    (∀ z x, integralMap f (_root_.Glue.inl _ _ (openMk D z x)) =
      _root_.Glue.inl _ _ (openMk D' z (realEquiv f.affine.lattice x))) ∧
    (∀ x, integralMap f (_root_.Glue.inr _ _ x) = _root_.Glue.inr _ _ (MarkedFunctor.capMap f x)) ∧
    integralProjection D' ∘ integralMap f = integralProjection D ∧
    (letI := integralCharts D; letI := integralCharts D'
      ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (integralMap f) ∧
      ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (integralMap f).symm) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
  · funext w
    induction w using Quot.ind with
    | mk w =>
      rcases w with x | y
      · change integralOpenProjection D' (openMap f x) = integralOpenProjection D x
        induction x using openMk_induction D with
        | h z x => rfl
      · change integralCapProjection D' (MarkedFunctor.capMap f y) = integralCapProjection D y
        rw [capProj_eq, capProj_eq, capMap_eq, capProj_fanCast]
  · letI := integralOpenCharts D
    letI := integralOpenCharts D'
    letI : ChartedSpace ModelSpace (PureCap D.cusp.fan) := (pureAtlas D.cusp.fan).charts
    letI : ChartedSpace ModelSpace (PureCap D'.cusp.fan) := (pureAtlas D'.cusp.fan).charts
    obtain ⟨ho, hoi⟩ := openMap_smooth f
    have hc : ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (MarkedFunctor.capMap f) := by
      rw [capMap_eq]; exact fanCast_smooth f.fan
    have hci : ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (MarkedFunctor.capMap f).symm := by
      have : (MarkedFunctor.capMap f).symm = fanCast f.fan.symm := by
        ext y
        rw [Homeomorph.symm_apply_eq, capMap_eq, fanCast_trans]
        rfl
      rw [this]; exact fanCast_smooth f.fan.symm
    exact Glue.diagramHomeomorph_smooth _ _ _ _ _ _ _ _
      (integralAssembly_properties D).2.2.2.2.2.1 (integralAssembly_properties D').2.2.2.2.2.1
      _ _ _ _ _ ho hoi hc hci

theorem integralMap_identity {K : Type} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    {ι : Type} [Countable ι] (D : AssemblyDatum K ι) :
    integralMap (D := D) (D' := D) (MarkedFunctor.identity D.cusp) = Homeomorph.refl _ := by
  have hO : openMap (D := D) (D' := D) (MarkedFunctor.identity D.cusp) = Homeomorph.refl _ :=
    RealizationFunctor.AffineQuotient.orbitMap_identity D.cusp.affine (baseRepresentation D)
  ext w
  induction w using Quot.ind with
  | mk w =>
    rcases w with x | y
    · change _root_.Glue.inl _ _ (openMap (MarkedFunctor.identity D.cusp) x) = _
      rw [hO]; rfl
    · rfl

theorem integralMap_composition {K L M : Type} [AddCommGroup K] [AddCommGroup L] [AddCommGroup M]
    [Module.Free ℤ K] [Module.Finite ℤ K] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Module.Free ℤ M] [Module.Finite ℤ M] {ι : Type} [Countable ι]
    {D : AssemblyDatum K ι} {D' : AssemblyDatum L ι} {D'' : AssemblyDatum M ι}
    (f : MarkedFunctor.Iso D.cusp D'.cusp) (g : MarkedFunctor.Iso D'.cusp D''.cusp) :
    (integralMap (D := D) (D' := D') f).trans (integralMap (D := D') (D' := D'') g) =
      integralMap (D := D) (D' := D'') (MarkedFunctor.comp f g) := by
  ext w
  induction w using Quot.ind with
  | mk w =>
    rcases w with x | y
    · change _root_.Glue.inl _ _ (openMap g (openMap f x)) =
        _root_.Glue.inl _ _ (openMap (MarkedFunctor.comp f g) x)
      congr 1
      induction x using openMk_induction D with
      | h z x =>
        change openMk D'' z (realEquiv g.affine.lattice (realEquiv f.affine.lattice x)) =
          openMk D'' z (realEquiv (f.affine.lattice.trans g.affine.lattice) x)
        rw [realEquiv_trans_apply]
    · change _root_.Glue.inr _ _ (MarkedFunctor.capMap g (MarkedFunctor.capMap f y)) =
        _root_.Glue.inr _ _ (MarkedFunctor.capMap (MarkedFunctor.comp f g) y)
      rw [capMap_eq, capMap_eq, capMap_eq, fanCast_trans]


section NativeDatum

/-- The cusp coordinates `x ↦ ((x₀, x₁), (x₂, x₃))` of the native lattice. -/
private def nativeCoordinates : Λ ≃+ ((Fin 2 → ℤ) × (Fin 2 → ℤ)) where
  toFun x := (![x 0, x 1], ![x 2, x 3])
  invFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by ext i <;> fin_cases i <;> rfl
  map_add' x y := by ext i <;> fin_cases i <;> rfl

private theorem native_factor_free (i : Fin 2) (j : ℕ) (hj : 0 < j)
    (hjm : j < Center.Native.Algebra.nativeAffineData.order i)
    (x : LatticeTorus Λ) :
    (affineGenerator Center.Native.Algebra.nativeAffineData i ^ j) x ≠ x := by
  refine RealizationFunctor.AffineQuotient.finiteAffine_factor_free _ (fun i => ⟨γ.toAddMonoidHom, fun x => ?_, ?_⟩) i j hj hjm x
  · fin_cases i
    · exact Center.Native.Algebra.γ_nativeAction a₁ x
    · exact Center.Native.Algebra.γ_nativeAction a₂ x
  · fin_cases i
    · change Int.gcd (γ v₁) 3 = 1
      rw [γ_v₁]; rfl
    · change Int.gcd (γ v₂) 4 = 1
      rw [γ_v₂]; rfl

private theorem native_monodromy_block (z y : Fin 2 → ℤ) :
    nativeCoordinates ((Center.Native.Algebra.nativeAffineData.linear 0 *
      Center.Native.Algebra.nativeAffineData.linear 1)⁻¹ (nativeCoordinates.symm (z,y))) =
      (z,y + B₀.mulVec z) := by
  have h : (Center.Native.Algebra.nativeAffineData.linear 0 *
      Center.Native.Algebra.nativeAffineData.linear 1)⁻¹ =
      Center.Native.Algebra.nativeAction a₀ := by
    change (Center.Native.Algebra.nativeAction a₁ * Center.Native.Algebra.nativeAction a₂)⁻¹ = _
    rw [← map_mul, ← map_inv]
    rfl
  rw [h, Center.Native.Algebra.nativeAction_apply, homologyRep_a₀]
  ext i <;> fin_cases i <;>
    simp [nativeCoordinates, M₀, B₀, dotProduct, Fin.sum_univ_two] <;> ring

end NativeDatum

/-- The native marked cusp datum with attachment `ℓ eγ`. -/
def nativeDatum (ell : ℤ) : MarkedRealization.CuspDatum Λ NativeFanIndex where
  affine := Center.Native.Algebra.nativeAffineData
  factor_free := native_factor_free
  coordinates := nativeCoordinates
  block := B₀
  unimodular := by
    rw [show B₀.det = 1 by simp [B₀, Matrix.det_fin_two]]
    exact isUnit_one
  monodromy_block := native_monodromy_block
  fan := BlockSignReindex.negBlock nativePeriodicFan
  fan_block := rfl
  attachment := ell • eγ

theorem nativeDatum_spec (ell : ℤ) :
    (nativeDatum ell).affine = Center.Native.Algebra.nativeAffineData ∧
    (nativeDatum ell).block = B₀ ∧
    (nativeDatum ell).fan = BlockSignReindex.negBlock nativePeriodicFan ∧
    (nativeDatum ell).attachment = ell • eγ ∧
    ∀ x : Λ, (nativeDatum ell).coordinates x = (![x 0,x 1],![x 2,x 3]) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The native assembly datum. -/
def nativeAssemblyDatum (ell : ℤ) : AssemblyDatum Λ NativeFanIndex :=
  ⟨nativeDatum ell, rfl⟩

theorem nativeAssemblyDatum_cusp (ell : ℤ) : (nativeAssemblyDatum ell).cusp = nativeDatum ell :=
  rfl

/-- The deck quotient as the orbit quotient of the deck realization. -/
private def orbitBridge (ell : ℤ) :
    (letI := deckMulAction (nativeAssemblyDatum ell).cusp.affine
      (baseRepresentation (nativeAssemblyDatum ell))
    MulAction.orbitRel.Quotient (Deck (nativeAssemblyDatum ell).cusp.affine)
      (UpperHalfPlane × RealSpace Λ)) ≃ₜ
    Quotient (orbitRelation (deckRealization Center.Native.Algebra.nativeAffineData
      Center.Native.Algebra.nativeBasePerm)) :=
  letI := deckMulAction (nativeAssemblyDatum ell).cusp.affine
    (baseRepresentation (nativeAssemblyDatum ell))
  Homeomorph.Quotient.congr (Homeomorph.refl _) fun x y => by
    change (∃ g : Deck (nativeAssemblyDatum ell).cusp.affine, g • y = x) ↔
      (∃ g, deckRealization Center.Native.Algebra.nativeAffineData
        Center.Native.Algebra.nativeBasePerm g x = y)
    have hr : ∀ (g : Deck (nativeAssemblyDatum ell).cusp.affine) (p : UpperHalfPlane × RealSpace Λ),
        deckRealization Center.Native.Algebra.nativeAffineData
          Center.Native.Algebra.nativeBasePerm g p = g • p := fun _ _ => rfl
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g⁻¹, (hr g⁻¹ (g • y)).trans (inv_smul_smul g y)⟩
    · rintro ⟨g, rfl⟩
      let g' : Deck (nativeAssemblyDatum ell).cusp.affine := g
      exact ⟨g'⁻¹, inv_smul_smul g' x⟩

/-- The native open piece is the open center. -/
def nativeOpenEvaluation (ell : ℤ) : OpenAssembly (nativeAssemblyDatum ell) ≃ₜ OpenCenter :=
  (RealizationFunctor.AffineQuotient.quotientInStages (nativeAssemblyDatum ell).cusp.affine
    (baseRepresentation (nativeAssemblyDatum ell))).symm.trans
    ((orbitBridge ell).trans Center.Native.Algebra.nativeOrbitHomeomorph)

theorem nativeOpenEvaluation_mk (ell : ℤ) (z : UpperHalfPlane) (x : RealSpace Λ) :
    nativeOpenEvaluation ell (openMk (nativeAssemblyDatum ell) z x) =
      openCenterMk (z,Center.Native.Algebra.nativeRealEquiv x) := by
  letI := deckMulAction (nativeAssemblyDatum ell).cusp.affine
    (baseRepresentation (nativeAssemblyDatum ell))
  have h := RealizationFunctor.AffineQuotient.quotientInStages_mk
    (nativeAssemblyDatum ell).cusp.affine (baseRepresentation (nativeAssemblyDatum ell)) z x
  have h2 : (RealizationFunctor.AffineQuotient.quotientInStages
      (nativeAssemblyDatum ell).cusp.affine (baseRepresentation (nativeAssemblyDatum ell))).symm
      (openMk (nativeAssemblyDatum ell) z x) = Quotient.mk _ (z, x) := by
    exact (Homeomorph.symm_apply_eq _).mpr h.symm
  calc nativeOpenEvaluation ell (openMk (nativeAssemblyDatum ell) z x)
      = ((orbitBridge ell).trans Center.Native.Algebra.nativeOrbitHomeomorph)
          ((RealizationFunctor.AffineQuotient.quotientInStages
            (nativeAssemblyDatum ell).cusp.affine (baseRepresentation (nativeAssemblyDatum ell))).symm
          (openMk (nativeAssemblyDatum ell) z x)) := rfl
    _ = _ := by rw [h2]; rfl


section NativeBoundary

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

private theorem nativeRealEquiv_lattice (k : Λ) :
    Center.Native.Algebra.nativeRealEquiv (latticeInclusion k) = realVec k := by
  rw [latticeInclusion_apply, Center.Native.Algebra.nativeRealEquiv_tmul, one_smul]

private theorem toTorus_isQuotientMap : IsQuotientMap (fun x : RealSpace Λ =>
    toTorus (Center.Native.Algebra.nativeRealEquiv x)) := by
  have h : IsOpenQuotientMap (toTorus : E 4 → Torus 4) :=
    ⟨toTorus_surjective, continuous_toTorus, isOpenMap_toTorus⟩
  exact (h.comp Center.Native.Algebra.nativeRealHomeomorph.isOpenQuotientMap).isQuotientMap

/-- The torus of the native lattice is the standard torus. -/
private def torusEquiv : LatticeTorus Λ ≃ₜ Torus 4 :=
  quotientComparison (QuotientAddGroup.isQuotientMap_mk _) toTorus_isQuotientMap (fun a c => by
    change torusMk a = torusMk c ↔ _
    constructor
    · intro h
      obtain ⟨k, hk⟩ := (QuotientAddGroup.eq).mp h
      have hc : c = a + latticeInclusion k := by rw [hk]; abel
      rw [hc, map_add, toTorus_add, nativeRealEquiv_lattice]
      have h0 : toTorus (realVec k) = 0 := toTorus_intCast k
      rw [h0, add_zero]
    · intro h
      obtain ⟨m, hm⟩ := exists_int_of_toTorus_eq h
      have hc : c = a + latticeInclusion (-m) := by
        apply Center.Native.Algebra.nativeRealEquiv.injective
        rw [map_add, nativeRealEquiv_lattice, hm]
        funext i
        simp [realVec]
      rw [hc, map_add, torusMk_latticeInclusion, add_zero])

private theorem torusEquiv_mk (x : RealSpace Λ) :
    torusEquiv (torusMk x) = toTorus (Center.Native.Algebra.nativeRealEquiv x) :=
  quotientComparison_apply _ _ _ x

/-- The peripheral transformation on representatives. -/
private theorem peripheral_mk (A : FiniteAffineData Λ) (x : RealSpace Λ) :
    peripheralHomeomorph A (torusMk x) =
      torusMk (realEquiv ((A.linear 0 * A.linear 1)⁻¹).toAddEquiv x + peripheralShift A) := by
  rw [peripheralHomeomorph_apply, affineTorusAction_mk', map_add]
  have hP := ((finiteLift A 0 * finiteLift A 1)⁻¹).compatible
  rw [peripheral_shift] at hP
  have hb : ((finiteLift A 0 * finiteLift A 1)⁻¹).base =
      (cyclicGenerator A.order 0 * cyclicGenerator A.order 1)⁻¹ := rfl
  rw [hb] at hP
  have hra : realAction A ((cyclicGenerator A.order 0 * cyclicGenerator A.order 1)⁻¹) =
      realEquiv ((A.linear 0 * A.linear 1)⁻¹).toAddEquiv := by
    rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]
  rw [← hP, hra]
  rfl

private theorem native_peripheral_linear (y : RealSpace Λ) :
    Center.Native.Algebra.nativeRealEquiv (realEquiv ((Center.Native.Algebra.nativeAffineData.linear 0 *
      Center.Native.Algebra.nativeAffineData.linear 1)⁻¹).toAddEquiv y) =
      M₀ℝ.mulVec (Center.Native.Algebra.nativeRealEquiv y) := by
  have hra : realAction Center.Native.Algebra.nativeAffineData
      ((cyclicGenerator Center.Native.Algebra.nativeAffineData.order 0 *
        cyclicGenerator Center.Native.Algebra.nativeAffineData.order 1)⁻¹) =
      realEquiv ((Center.Native.Algebra.nativeAffineData.linear 0 *
        Center.Native.Algebra.nativeAffineData.linear 1)⁻¹).toAddEquiv := by
    rw [realAction, map_inv, map_mul, latticeAction_generator, latticeAction_generator]
  rw [← hra, Center.Native.Algebra.nativeRealEquiv_realAction]
  have hg : Center.Native.Algebra.nativeCFPEquiv
      ((cyclicGenerator Center.Native.Algebra.nativeAffineData.order 0 *
        cyclicGenerator Center.Native.Algebra.nativeAffineData.order 1)⁻¹) = a₀ := by
    rw [map_inv, map_mul, Center.Native.Algebra.nativeCFPEquiv_gen_zero,
      Center.Native.Algebra.nativeCFPEquiv_gen_one]
    rfl
  rw [Center.Native.Algebra.nativeMatrix, hg, homologyRep_a₀]
  rfl

private theorem native_generator_linear (y : RealSpace Λ) :
    Center.Native.Algebra.nativeRealEquiv
      (realEquiv (Center.Native.Algebra.nativeAffineData.linear 0).toAddEquiv y) =
      (realMat A₁).mulVec (Center.Native.Algebra.nativeRealEquiv y) := by
  rw [← realAction_generator, Center.Native.Algebra.nativeRealEquiv_realAction,
    Center.Native.Algebra.nativeMatrix, Center.Native.Algebra.nativeCFPEquiv_gen_zero,
    homologyRep_a₁, A₁gl_val]

private theorem native_peripheralShift :
    Center.Native.Algebra.nativeRealEquiv (peripheralShift Center.Native.Algebra.nativeAffineData) =
      paperData.cuspShift := by
  obtain ⟨-, -, -, -, -, h₁, h₂⟩ := Center.Native.Algebra.native_deck_comparisons
  rw [peripheralShift, map_neg, native_peripheral_linear, map_add, native_generator_linear, h₁, h₂,
    LatticeData.cuspShift, LatticeData.productShift, paperData_linRepReal_a₀, paperData_A₁,
    add_comm]

private theorem torusEquiv_peripheral (t : LatticeTorus Λ) :
    torusEquiv (peripheralHomeomorph Center.Native.Algebra.nativeAffineData t) =
      cuspMap (torusEquiv t) := by
  obtain ⟨x, rfl⟩ := torusMk_surjective t
  rw [peripheral_mk, torusEquiv_mk, torusEquiv_mk, ToricCap.cuspMap_toTorus, map_add,
    native_peripheral_linear, native_peripheralShift]

/-- The parametrization `(s, t) ↦ (t, s)` of the mapping tori. -/
private def thetaHomeo : (ℝ × LatticeTorus Λ) ≃ₜ (Torus 4 × ℝ) :=
  (Homeomorph.prodComm _ _).trans (torusEquiv.prodCongr (Homeomorph.refl ℝ))

private theorem theta_deck (n : ℤ) (p : ℝ × LatticeTorus Λ) :
    thetaHomeo (MappingTorus.deck
      (peripheralHomeomorph Center.Native.Algebra.nativeAffineData).symm n p) =
      (glueHomeo ^ n) (thetaHomeo p) := by
  set φ := peripheralHomeomorph Center.Native.Algebra.nativeAffineData
  have h1 : ∀ q : ℝ × LatticeTorus Λ, thetaHomeo (MappingTorus.deck φ.symm 1 q) =
      glueHomeo (thetaHomeo q) := by
    intro q
    change (torusEquiv ((φ.symm ^ (-(1:ℤ))) q.2), q.1 + ((1:ℤ):ℝ)) =
      (cuspMap (torusEquiv q.2), q.1 + 1)
    rw [periph_symm_zpow, zpow_one, torusEquiv_peripheral]
    simp
  have hm1 : ∀ q : ℝ × LatticeTorus Λ, thetaHomeo (MappingTorus.deck φ.symm (-1) q) =
      glueHomeo.symm (thetaHomeo q) := by
    intro q
    rw [Homeomorph.eq_symm_apply, ← h1, ← MappingTorus.deck_add]
    simp
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [add_comm, MappingTorus.deck_add, h1, ih, zpow_add, zpow_one]
    rfl
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, MappingTorus.deck_add, hm1, ih, zpow_add, zpow_neg_one]
    rfl

end NativeBoundary

/-- The native boundary is the cusp mapping torus. -/
def nativeBoundaryEvaluation (ell : ℤ) : Boundary (nativeAssemblyDatum ell).cusp.affine ≃ₜ
    Center.Native.MappingTorus :=
  Homeomorph.Quotient.congr thetaHomeo fun p q => by
    have key : ∀ (n : ℤ) (p : ℝ × LatticeTorus Λ), thetaHomeo (MappingTorus.deck
        (peripheralHomeomorph (nativeAssemblyDatum ell).cusp.affine).symm n p) =
        (glueHomeo ^ n) (thetaHomeo p) := theta_deck
    change (∃ n : ℤ, MappingTorus.deck _ n p = q) ↔
      (∃ g : MonoidHom.range glueAction, (g : Torus 4 × ℝ ≃ₜ Torus 4 × ℝ) (thetaHomeo q) =
        thetaHomeo p)
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨⟨glueHomeo ^ (-n), Multiplicative.ofAdd (-n), by simp [glueAction]⟩, ?_⟩
      change (glueHomeo ^ (-n)) (thetaHomeo (MappingTorus.deck _ n p)) = _
      rw [key]
      change (glueHomeo ^ (-n) * glueHomeo ^ n) (thetaHomeo p) = _
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    · rintro ⟨⟨g, m, rfl⟩, hg⟩
      refine ⟨-m.toAdd, thetaHomeo.injective ?_⟩
      change (glueHomeo ^ m.toAdd) (thetaHomeo q) = thetaHomeo p at hg
      rw [key, ← hg]
      change (glueHomeo ^ (-m.toAdd) * glueHomeo ^ m.toAdd) (thetaHomeo q) = _
      rw [← zpow_add, neg_add_cancel, zpow_zero]
      rfl


section NativeCap

open Center.Native.ToricCap

private theorem coneIndex_val (σ : Tri) :
    (nativeConeIndex σ).val = nativeRayCone σ Finset.univ := by
  obtain ⟨a, b, d⟩ := σ
  change nativeFaceCone a b (!d) Finset.univ = _
  rw [← nativeRayCone_faceCone, Bool.not_not]

private theorem perm_coneIndex (ell : Fin 2 → ℤ) (σ : Tri) :
    nativeFanShears.permutation (Multiplicative.ofAdd ell) (nativeConeIndex σ) =
      nativeConeIndex (shift (ell 1, -ell 0) σ) := by
  apply Subtype.ext
  change realLatticeShear Center.Native.B₀ ell '' (nativeConeIndex σ).val = _
  rw [coneIndex_val, coneIndex_val, nativeRayCone_shear]

private theorem dot_shearCharacter (ell : Fin 2 → ℤ) (m v : Fin 3 → ℤ) :
    dotProduct (shearCharacter Center.Native.B₀ ell m) v =
      dotProduct m (latticeShift (ell 1, -ell 0) v) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, shearCharacter, Fin.lastCases_castSucc,
    Fin.lastCases_last]
  simp [latticeShift, Center.Native.B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem negShear_character (ell : Fin 2 → ℤ) (m : Fin 3 → ℤ) :
    shearCharacter (-Center.Native.B₀) ell m = shearCharacter Center.Native.B₀ (-ell) m := by
  unfold shearCharacter
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- The fan of the native datum. -/
private abbrev NP : PeriodicFan 2 NativeFanIndex := BlockSignReindex.negBlock nativePeriodicFan

/-- The pure action of `m` for the negated native block is the deck translation by
`(-m₁, m₀)` in the native chart. -/
private theorem pure_action_chart (ell : Fin 2 → ℤ) (σ : Tri) (z : Fin 3 → ℂ)
    (hp : ‖toricHeight NP.fan NP.heightOne
      (toricChartMap NP.fan (nativeConeIndex σ) (nativeChartCharacter σ z))‖ < 1) :
    (correctedToricAction NP.fan NP.heightOne NP.block NP.shears 1 (pureUnits 2 1) ell
      ⟨_, hp⟩).val =
      toricChartMap NP.fan (nativeConeIndex (shift (-ell 1, ell 0) σ))
        (nativeChartCharacter (shift (-ell 1, ell 0) σ) z) := by
  refine (correctedToricAction_chart NP.fan NP.heightOne NP.block NP.shears 1 (pureUnits 2 1)
    ell _ _ hp).trans ?_
  have hperm : NP.shears.permutation (Multiplicative.ofAdd ell) (nativeConeIndex σ) =
      nativeConeIndex (shift (-ell 1, ell 0) σ) := by
    have := perm_coneIndex (-ell) σ
    simp only [Pi.neg_apply, neg_neg] at this
    exact this
  apply toricChartMap_eq_of_characters NP.fan hperm
  intro m hm hm'
  refine (correctedChartAction_character NP.fan NP.heightOne NP.block NP.shears 1 (pureUnits 2 1)
    ell _ _ hp ⟨m, hm⟩).trans ?_
  simp only [pureUnits, one_zpow, Finset.prod_const_one, one_mul]
  change ∏ j, z j ^ dotProduct (shearCharacter (-Center.Native.B₀) ell m) (ray σ j) =
    ∏ j, z j ^ dotProduct m (ray (shift (-ell 1, ell 0) σ) j)
  simp only [negShear_character, dot_shearCharacter, ray_shift, Pi.neg_apply, neg_neg]

private theorem pure_native_action (m : Multiplicative (Fin 2 → ℤ))
    (x : ToricTube NP.fan NP.heightOne 1) :
    nativeFanHomeomorph (letI := pureAction NP 1; m • x).val =
      deckAct (-m.toAdd 1, m.toAdd 0) (nativeFanHomeomorph x.val) := by
  obtain ⟨⟨σ, z⟩, hz⟩ := toric_surjective (nativeFanHomeomorph x.val)
  have hx : toricChartMap NP.fan (nativeConeIndex σ) (nativeChartCharacter σ z) = x.val :=
    nativeFanHomeomorph.injective ((nativeFanHomeomorph_chart σ z).trans hz)
  obtain ⟨xv, hxv⟩ := x
  subst hx
  change nativeFanHomeomorph (correctedToricAction NP.fan NP.heightOne NP.block NP.shears 1
    (pureUnits 2 1) m.toAdd ⟨_, hxv⟩).val = _
  rw [pure_action_chart]
  exact (nativeFanHomeomorph_chart _ z).trans ((deckAct_chart _ σ z).symm.trans
    (congrArg _ (nativeFanHomeomorph_chart σ z).symm))

/-- The tube of the native fan is the native tube. -/
private def tubeHomeo : ToricTube NP.fan NP.heightOne 1 ≃ₜ Tube :=
  nativeFanHomeomorph.subtype fun x => by
    change _ ↔ ‖height (nativeFanHomeomorph x)‖ < 1
    rw [nativeFanHomeomorph_height]
    rfl

private theorem tubeHomeo_val (x : ToricTube NP.fan NP.heightOne 1) :
    (tubeHomeo x).val = nativeFanHomeomorph x.val := rfl

private theorem capMk_tube_isQuotientMap : IsQuotientMap (capMk ∘ tubeHomeo) :=
  ((⟨capMk_surjective, continuous_capMk, isOpenMap_capMk⟩ : IsOpenQuotientMap capMk).comp
    tubeHomeo.isOpenQuotientMap).isQuotientMap

private theorem pure_fibres (a c : ToricTube NP.fan NP.heightOne 1) :
    (letI := pureAction NP 1;
      (Quotient.mk _ a : PureCap NP) = Quotient.mk _ c) ↔
      (capMk ∘ tubeHomeo) a = (capMk ∘ tubeHomeo) c := by
  letI := pureAction NP 1
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Quotient.exact h
    change m • c = a at hm
    simp only [Function.comp_apply]
    rw [← hm]
    refine ((capMk_eq_iff _ _).mpr ⟨Multiplicative.ofAdd (-m.toAdd 1, m.toAdd 0), ?_⟩)
    apply Subtype.ext
    rw [tube_smul_val, tubeHomeo_val, tubeHomeo_val, pure_native_action]
    rfl
  · intro h
    obtain ⟨g, hg⟩ := (capMk_eq_iff _ _).mp h
    let v : Fin 2 → ℤ := ![(Multiplicative.toAdd g).2, -(Multiplicative.toAdd g).1]
    refine Quotient.sound ⟨Multiplicative.ofAdd v, ?_⟩
    apply tubeHomeo.injective
    apply Subtype.ext
    rw [tubeHomeo_val, pure_native_action, ← hg, tube_smul_val]
    change _ = deckAct (Multiplicative.toAdd g) _
    congr 1
    simp [v]

end NativeCap

/-- The native pure cap is the toric cap. -/
def nativeCapEvaluation (ell : ℤ) : PureCap (nativeAssemblyDatum ell).cusp.fan ≃ₜ ToricCap.Cap :=
  quotientComparison (q₁ := fun a : ToricTube NP.fan NP.heightOne 1 =>
    (letI := pureAction NP 1; (Quotient.mk _ a : PureCap NP))) isQuotientMap_quotient_mk'
    capMk_tube_isQuotientMap pure_fibres

theorem nativeCapEvaluation_dense (ell : ℤ) (t : ToricOpen 2 1) :
    let P := (nativeAssemblyDatum ell).cusp.fan
    letI := pureAction P 1
    ∃ ht : ToricCap.torusMk ![t.val.1 0,t.val.1 1,t.val.2] ∈ ToricCap.tubeSet,
      nativeCapEvaluation ell (Quotient.mk _ (denseTorusPoint P 1 t)) =
        ToricCap.capMk ⟨ToricCap.torusMk ![t.val.1 0,t.val.1 1,t.val.2],ht⟩ := by
  intro P
  letI := pureAction P 1
  have hd := nativeFanHomeomorph_dense P rfl 1 t
  have hmem : nativeFanHomeomorph (denseTorusPoint P 1 t).val ∈ ToricCap.tubeSet :=
    (tubeHomeo (denseTorusPoint P 1 t)).property
  refine ⟨hd ▸ hmem, ?_⟩
  have h1 := quotientComparison_apply (q₁ := fun a : ToricTube NP.fan NP.heightOne 1 =>
    (letI := pureAction NP 1; (Quotient.mk _ a : PureCap NP))) isQuotientMap_quotient_mk'
    capMk_tube_isQuotientMap pure_fibres (denseTorusPoint P 1 t)
  refine h1.trans ?_
  change ToricCap.capMk (tubeHomeo _) = _
  congr 1
  apply Subtype.ext
  exact hd


section NativeSquares

private theorem nativeBoundary_mk (ell : ℤ) (x : RealSpace Λ) (s : ℝ) :
    nativeBoundaryEvaluation ell (boundaryMk (nativeAssemblyDatum ell).cusp.affine x s) =
      (Quotient.mk'' (toTorus (Center.Native.Algebra.nativeRealEquiv x), s) : MappingTorus) := by
  change (Quotient.mk'' (torusEquiv (torusMk x), s) : MappingTorus) = _
  rw [torusEquiv_mk]

private theorem cuspEnd_mk (v : E 4) (s : ℝ) (r : Collar) :
    cuspEnd (1/2) (by norm_num) ((Quotient.mk'' (toTorus v, s) : MappingTorus), r) =
      openCenterMk (horoPoint (1/2) (by norm_num) s r, v) := by
  have h := cuspEnd_cuspEndHomeo (1/2) (by norm_num) (horoCoordInv (1/2) (by norm_num) ((v, s), r))
  have h2 : cuspEndHomeo (1/2) (by norm_num)
      (cuspEndMk (1/2) (horoCoordInv (1/2) (by norm_num) ((v, s), r))) =
      ((Quotient.mk'' (toTorus v, s) : MappingTorus), r) := by
    rw [cuspEndHomeo_apply, cuspEndParamQuot_mk]
    change torusProj (horoCoordFun (1/2) (by norm_num) (horoCoordInv (1/2) (by norm_num) ((v, s), r))) = _
    rw [horoCoordFun_horoCoordInv]
    rfl
  rw [h2] at h
  exact h

private theorem realCoordinates_native (ell : ℤ) (v : RealSpace Λ) :
    realCoordinates (nativeDatum ell) v =
      (![Center.Native.Algebra.nativeRealEquiv v 0, Center.Native.Algebra.nativeRealEquiv v 1],
        ![Center.Native.Algebra.nativeRealEquiv v 2, Center.Native.Algebra.nativeRealEquiv v 3]) := by
  induction v using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    ext i <;> fin_cases i <;> rfl
  | tmul r k =>
    have h1 : (r ⊗ₜ[ℤ] k : RealSpace Λ) = r • latticeInclusion k := by
      rw [latticeInclusion_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, realCoordinates_lattice, map_smul, nativeRealEquiv_lattice]
    ext i <;> fin_cases i <;> simp [realVec, nativeDatum, nativeCoordinates]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    ext i <;> fin_cases i <;> simp

private theorem native_positivePolynomial (s : ℝ) :
    Center.Native.Algebra.nativeRealEquiv
      (positivePolynomial Center.Native.Algebra.nativeAffineData s) =
      Center.Native.Algebra.NoetherComplement.cuspPolynomial s := by
  rw [positivePolynomial, Center.Native.Algebra.NoetherComplement.cuspPolynomial, map_add, map_smul,
    map_smul, map_sub, native_peripheral_linear, native_peripheralShift, Matrix.sub_mulVec,
    Matrix.one_mulVec]

private theorem native_shearPolynomial (ell : ℤ) (s : ℝ) :
    Center.Native.Algebra.nativeRealEquiv
      (shearPolynomial Center.Native.Algebra.nativeAffineData (-(ell • eγ)) s) =
      shearVector (-ell) s := by
  rw [shearPolynomial, map_add, map_smul, map_smul, map_sub, native_peripheral_linear,
    nativeRealEquiv_lattice, M₀ℝ_mulVec]
  have hv : Center.Native.realVec (-(ell • eγ)) = ![-(ell : ℝ), 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [Center.Native.realVec, eγ]
  rw [hv]
  funext i
  fin_cases i <;> simp [shearVector] <;> ring

end NativeSquares

theorem nativeEvaluation_collar_squares (ell : ℤ) :
    (∀ a : Boundary (nativeAssemblyDatum ell).cusp.affine × Collar,
      nativeOpenEvaluation ell (integralEnd (nativeAssemblyDatum ell) a) =
        cuspEnd (1/2) (by norm_num) (nativeBoundaryEvaluation ell a.1,a.2)) ∧
    (∀ a : Boundary (nativeAssemblyDatum ell).cusp.affine × Collar,
      nativeCapEvaluation ell (integralAttachment (nativeAssemblyDatum ell) a) =
        toricCuspCap.shearedCollar ell (nativeBoundaryEvaluation ell a.1,a.2)) := by
  constructor
  · intro a
    obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ :=
      (boundaryParam_isOpenQuotientMap (nativeAssemblyDatum ell).cusp.affine).surjective a
    change nativeOpenEvaluation ell (openMk (nativeAssemblyDatum ell) _ x) =
      cuspEnd (1/2) _ (nativeBoundaryEvaluation ell (boundaryMk _ x s), r)
    rw [nativeOpenEvaluation_mk, nativeBoundary_mk, cuspEnd_mk]
    rfl
  · intro a
    obtain ⟨⟨⟨x, s⟩, r⟩, rfl⟩ :=
      (boundaryParam_isOpenQuotientMap (nativeAssemblyDatum ell).cusp.affine).surjective a
    set D := nativeAssemblyDatum ell
    letI := pureAction D.cusp.fan 1
    set x' := x + shearPolynomial D.cusp.affine (-D.cusp.attachment) s with hx'
    obtain ⟨t, ht, hct⟩ := pureCollar_formula D.cusp x' s r
    obtain ⟨hmem, hcap⟩ := nativeCapEvaluation_dense ell t
    have hL : integralAttachment D (boundaryMk D.cusp.affine x s, r) =
        (Quotient.mk _ (denseTorusPoint D.cusp.fan 1 t) : PureCap D.cusp.fan) := by
      change (pureCollar D.cusp ((boundaryShear D.cusp D.cusp.attachment).symm
        (boundaryMk D.cusp.affine x s), r)).val = _
      rw [boundaryShear_inverse, boundaryShear_mk]
      exact hct
    change nativeCapEvaluation ell (integralAttachment D (boundaryMk D.cusp.affine x s, r)) =
      ToricCap.collar ((cuspShearHomeo ell).symm (nativeBoundaryEvaluation ell
        (boundaryMk D.cusp.affine x s)), r)
    rw [hL, hcap, nativeBoundary_mk]
    change _ = ToricCap.collar (cuspShear (-ell) (Quotient.mk'' _), r)
    rw [cuspShear_mk, shearHomeo_apply, ← toTorus_add, ToricCap.collar_mk_toTorus]
    unfold ToricCap.collarLift
    congr 1
    apply Subtype.ext
    rw [Center.Native.Algebra.NoetherComplement.collar_formula]
    change ToricCap.torusMk ![t.val.1 0, t.val.1 1, t.val.2] = _
    rw [ht]
    have hy : Center.Native.Algebra.nativeRealEquiv (x' - positivePolynomial D.cusp.affine s) =
        Center.Native.Algebra.nativeRealEquiv x + shearVector (-ell) s -
          Center.Native.Algebra.NoetherComplement.cuspPolynomial s := by
      rw [hx', map_sub, map_add]
      change _ + Center.Native.Algebra.nativeRealEquiv (shearPolynomial
        Center.Native.Algebra.nativeAffineData (-(ell • eγ)) s) -
          Center.Native.Algebra.nativeRealEquiv (positivePolynomial
            Center.Native.Algebra.nativeAffineData s) = _
      rw [native_shearPolynomial, native_positivePolynomial]
    have hzy := realCoordinates_native ell (x' - positivePolynomial D.cusp.affine s)
    rw [hy] at hzy
    change ToricCap.torusMk ![_, _, _] = _
    congr 1
    funext k
    fin_cases k
    · change Complex.exp (-((Real.log r.val : ℂ) + 2*Real.pi*Complex.I*s) *
          ((B₀.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates (nativeDatum ell)
            (x' - positivePolynomial D.cusp.affine s)).1 0) +
          2*Real.pi*Complex.I*((realCoordinates (nativeDatum ell)
            (x' - positivePolynomial D.cusp.affine s)).2 0)) = _
      rw [hzy]
      simp [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ToricCap.logHeight]
      ring_nf
    · change Complex.exp (-((Real.log r.val : ℂ) + 2*Real.pi*Complex.I*s) *
          ((B₀.map (Int.cast : ℤ → ℝ)).mulVec (realCoordinates (nativeDatum ell)
            (x' - positivePolynomial D.cusp.affine s)).1 1) +
          2*Real.pi*Complex.I*((realCoordinates (nativeDatum ell)
            (x' - positivePolynomial D.cusp.affine s)).2 1)) = _
      rw [hzy]
      simp [B₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ToricCap.logHeight]
      ring_nf
    · change (r.val : ℂ) * Complex.exp (2*Real.pi*Complex.I*s) = _
      rw [← exp_logHeight]
      rfl


/-- The native integral assembly is the toric closed center. -/
def nativeIntegralEvaluation (ell : ℤ) : IntegralAssembly (nativeAssemblyDatum ell) ≃ₜ ToricClosed ell :=
  _root_.Glue.diagramHomeomorph (integralEnd (nativeAssemblyDatum ell))
    (integralAttachment (nativeAssemblyDatum ell)) toricCuspCap.cuspEnd (toricCuspCap.shearedCollar ell)
    ((nativeBoundaryEvaluation ell).prodCongr (Homeomorph.refl Collar)).toEquiv
    (nativeOpenEvaluation ell) (nativeCapEvaluation ell)
    (nativeEvaluation_collar_squares ell).1 (nativeEvaluation_collar_squares ell).2

section NativeValues

private theorem capHeight_nativeCap (ell : ℤ) (y : PureCap (nativeAssemblyDatum ell).cusp.fan) :
    ToricCap.capHeight (nativeCapEvaluation ell y) = pureHeight (nativeAssemblyDatum ell).cusp.fan y := by
  letI := pureAction NP 1
  induction y using Quotient.inductionOn with
  | h w =>
    have h1 := quotientComparison_apply (q₁ := fun a : ToricTube NP.fan NP.heightOne 1 =>
      (letI := pureAction NP 1; (Quotient.mk _ a : PureCap NP))) isQuotientMap_quotient_mk'
      capMk_tube_isQuotientMap pure_fibres w
    exact (congrArg ToricCap.capHeight h1).trans (nativeFanHomeomorph_height w.val)

end NativeValues

theorem nativeIntegralEvaluation_values (ell : ℤ) :
    (∀ x, nativeIntegralEvaluation ell (_root_.Glue.inl _ _ x) =
      toricCuspCap.inclusion ell (nativeOpenEvaluation ell x)) ∧
    (∀ x, nativeIntegralEvaluation ell (_root_.Glue.inr _ _ x) =
      toricCuspCap.capInclusion ell (nativeCapEvaluation ell x)) ∧
    (∀ x, toricProjection ell (nativeIntegralEvaluation ell x) = integralProjection (nativeAssemblyDatum ell) x) ∧
    (∀ h : IntegralAssembly (nativeAssemblyDatum ell) → ToricClosed ell,
      (∀ x, h (_root_.Glue.inl _ _ x) = toricCuspCap.inclusion ell (nativeOpenEvaluation ell x)) →
      (∀ x, h (_root_.Glue.inr _ _ x) = toricCuspCap.capInclusion ell (nativeCapEvaluation ell x)) →
      h = nativeIntegralEvaluation ell) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun w => ?_, fun h hl hr =>
    _root_.Glue.diagramHomeomorph_unique _ _ _ _ _ _ _ _ _ h hl hr⟩
  induction w using Quot.ind with
  | mk w =>
    rcases w with x | y
    · change toricCuspCap.projection ell (toricCuspCap.inclusion ell (nativeOpenEvaluation ell x)) =
        integralOpenProjection (nativeAssemblyDatum ell) x
      rw [CuspCapData.projection_inclusion]
      induction x using openMk_induction (nativeAssemblyDatum ell) with
      | h z x =>
        rw [nativeOpenEvaluation_mk, integralOpenProjection_mk]
        rfl
    · change toricCuspCap.projection ell (toricCuspCap.capInclusion ell (nativeCapEvaluation ell y)) =
        integralCapProjection (nativeAssemblyDatum ell) y
      change ToricCap.capProjection (1/2) (by norm_num) (nativeCapEvaluation ell y) = _
      by_cases hy : pureHeight (nativeAssemblyDatum ell).cusp.fan y = 0
      · rw [ToricCap.capProjection_of_eq _ (by rw [capHeight_nativeCap]; exact hy),
          integralCapProjection_of_eq _ hy]
      · rw [ToricCap.capProjection_of_ne _ (by rw [capHeight_nativeCap]; exact hy),
          integralCapProjection_of_ne _ hy]
        congr 2
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ToricCap.angle (ToricCap.capHeight _) = _
          rw [capHeight_nativeCap]
        · change (ToricCap.depth _ : ℝ) = _
          rw [ToricCap.depth_val (by rw [capHeight_nativeCap]; exact hy), capHeight_nativeCap]

section NativeSmooth

private theorem nativeReal_coordinates (ell : ℤ) (w : E 4) :
    Center.Native.Algebra.nativeRealEquiv
      ((realCoordinates (nativeDatum ell)).symm (![w 0,w 1],![w 2,w 3])) = w := by
  set v := (realCoordinates (nativeDatum ell)).symm (![w 0,w 1],![w 2,w 3])
  have h := realCoordinates_native ell v
  rw [LinearEquiv.apply_symm_apply] at h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h1 := congrFun (congrArg Prod.fst h) 1
  have h2 := congrFun (congrArg Prod.snd h) 0
  have h3 := congrFun (congrArg Prod.snd h) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2 h3
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

private theorem nativeOpen_openProj (ell : ℤ) :
    nativeOpenEvaluation ell ∘ openProj (nativeAssemblyDatum ell) = openCenterMk := by
  funext p
  change nativeOpenEvaluation ell (openMk (nativeAssemblyDatum ell) p.1 _) = _
  rw [nativeOpenEvaluation_mk]
  change openCenterMk (p.1, Center.Native.Algebra.nativeRealEquiv
    ((realCoordinates (nativeDatum ell)).symm (![p.2 0,p.2 1],![p.2 2,p.2 3]))) = _
  rw [nativeReal_coordinates]

private theorem nativeOpen_smooth (ell : ℤ) :
    letI := integralOpenCharts (nativeAssemblyDatum ell)
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeOpenEvaluation ell) ∧
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeOpenEvaluation ell).symm := by
  letI := integralOpenCharts (nativeAssemblyDatum ell)
  have h := integralOpenCharts_quotient (nativeAssemblyDatum ell)
  have hc : IsLocalDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ openCenterMk :=
    covering_project_isLocalDiffeomorph isQuotientCoveringMap_openCenterMk contMDiff_deck_smul
  constructor
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace)
      𝓘(ℝ,ModelSpace) h (openProj_surjective _) ?_
    have : (⇑(nativeOpenEvaluation ell) ∘ fun p : Total 4 => openMk (nativeAssemblyDatum ell) p.1
        ((realCoordinates (nativeAssemblyDatum ell).cusp).symm
          (![p.2 0,p.2 1],![p.2 2,p.2 3]))) = openCenterMk := nativeOpen_openProj ell
    rw [this]
    exact contMDiff_openCenterMk
  · refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace)
      𝓘(ℝ,ModelSpace) hc Quotient.mk_surjective ?_
    have : (⇑(nativeOpenEvaluation ell).symm ∘ openCenterMk) =
        openProj (nativeAssemblyDatum ell) := by
      funext p
      rw [Function.comp_apply, Homeomorph.symm_apply_eq]
      exact (congrFun (nativeOpen_openProj ell) p).symm
    rw [this]
    exact h.contMDiff

private theorem tubeHomeo_holomorphic :
    letI := (toricTubeAtlas NP.fan NP.heightOne 1).charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 tubeHomeo := by
  let _ := (toricFanAtlas nativeSmoothFan).charts
  have _ := (toricFanAtlas nativeSmoothFan).manifold
  let _ := (toricFanAtlas NP.fan).charts
  have _ := (toricFanAtlas NP.fan).manifold
  let _ := (toricTubeAtlas NP.fan NP.heightOne 1).charts
  have _ := native_natural_complex.1
  refine (ComplexManifold.holomorphic_into_open_iff ToricCap.tubeOpens tubeHomeo).mpr ?_
  exact nativeFanHomeomorph_holomorphic.1.comp
    (toricTube_inclusion_localBiholomorphic NP.fan NP.heightOne 1).contMDiff

private theorem tubeHomeo_symm_holomorphic :
    letI := (toricTubeAtlas NP.fan NP.heightOne 1).charts
    ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 tubeHomeo.symm := by
  let _ := (toricFanAtlas nativeSmoothFan).charts
  have _ := (toricFanAtlas nativeSmoothFan).manifold
  let _ := (toricFanAtlas NP.fan).charts
  have _ := (toricFanAtlas NP.fan).manifold
  let _ := (toricTubeAtlas NP.fan NP.heightOne 1).charts
  have _ := native_natural_complex.1
  unfold toricTubeAtlas
  refine (ComplexManifold.holomorphic_into_open_iff (toricTubeOpen NP.fan NP.heightOne 1)
    tubeHomeo.symm).mpr ?_
  exact nativeFanHomeomorph_holomorphic.2.comp (contMDiff_subtype_val (U := ToricCap.tubeOpens))

private theorem nativeCap_real (ell : ℤ) :
    letI : ChartedSpace ModelSpace (PureCap (nativeAssemblyDatum ell).cusp.fan) :=
      (pureAtlas (nativeAssemblyDatum ell).cusp.fan).charts
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeCapEvaluation ell) ∧
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeCapEvaluation ell).symm := by
  letI := pureAction NP 1
  letI : ChartedSpace ModelSpace (PureCap NP) := (pureAtlas NP).charts
  letI : ChartedSpace ModelSpace (PureCap (nativeAssemblyDatum ell).cusp.fan) := (pureAtlas NP).charts
  letI := (toricTubeAtlas NP.fan NP.heightOne 1).charts
  obtain ⟨-, -, -, -, -, -, hq⟩ := pure_wholeTube NP
  have heq : ∀ a : ToricTube NP.fan NP.heightOne 1,
      nativeCapEvaluation ell (Quotient.mk _ a) = ToricCap.capMk (tubeHomeo a) := fun a =>
    quotientComparison_apply (q₁ := fun a : ToricTube NP.fan NP.heightOne 1 =>
      (letI := pureAction NP 1; (Quotient.mk _ a : PureCap NP))) isQuotientMap_quotient_mk'
      capMk_tube_isQuotientMap pure_fibres a
  haveI : IsManifold 𝓘(ℂ, ModelSpace) 1 (PureCap (nativeAssemblyDatum ell).cusp.fan) :=
    (pureAtlas NP).manifold
  constructor
  · have hhol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1 (nativeCapEvaluation ell) := by
      refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ)
        𝓘(ℂ, Fin 3 → ℂ) hq Quotient.mk_surjective ?_
      exact (native_natural_complex.2.2.2.2.2.1.comp tubeHomeo_holomorphic).congr
        (fun x => heq x)
    exact fun x => ComplexManifold.contMDiffAt_real_of_holomorphic (hhol x)
  · have hcap : IsLocalDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ ToricCap.capMk :=
      covering_project_isLocalDiffeomorph ToricCap.isQuotientCoveringMap_capMk
        ToricCap.contMDiff_tube_smul
    refine contMDiff_of_comp_surjective_localDiffeomorph 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace)
      𝓘(ℝ,ModelSpace) hcap ToricCap.capMk_surjective ?_
    have hpt : ∀ y : ToricCap.Tube, (nativeCapEvaluation ell).symm (ToricCap.capMk y) =
        (Quotient.mk _ (tubeHomeo.symm y) : PureCap (nativeAssemblyDatum ell).cusp.fan) := by
      intro y
      refine (Homeomorph.symm_apply_eq _).mpr ?_
      rw [heq, Homeomorph.apply_symm_apply]
    have hhol : ContMDiff 𝓘(ℂ, Fin 3 → ℂ) 𝓘(ℂ, Fin 3 → ℂ) 1
        (fun y : ToricCap.Tube =>
          (Quotient.mk _ (tubeHomeo.symm y) : PureCap (nativeAssemblyDatum ell).cusp.fan)) :=
      hq.contMDiff.comp tubeHomeo_symm_holomorphic
    have hreal : ContMDiff 𝓘(ℝ, ModelSpace) 𝓘(ℝ, ModelSpace) ∞
        (fun y : ToricCap.Tube =>
          (Quotient.mk _ (tubeHomeo.symm y) : PureCap (nativeAssemblyDatum ell).cusp.fan)) :=
      fun y => ComplexManifold.contMDiffAt_real_of_holomorphic (hhol y)
    exact hreal.congr (fun y => hpt y)

end NativeSmooth

theorem nativeIntegralEvaluation_smooth :
    letI := integralCharts (nativeAssemblyDatum 0)
    letI : ChartedSpace ModelSpace (ToricClosed 0) := ToricCap.gluedChartedSpace (1/2) le_rfl
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeIntegralEvaluation 0) ∧
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (nativeIntegralEvaluation 0).symm := by
  letI := integralOpenCharts (nativeAssemblyDatum 0)
  letI : ChartedSpace ModelSpace (PureCap (nativeAssemblyDatum 0).cusp.fan) :=
    (pureAtlas (nativeAssemblyDatum 0).cusp.fan).charts
  letI : ChartedSpace ModelSpace toricCuspCap.Cap := ToricCap.Cap.instChartedSpace
  have hT : ToricCap.gluedChartedSpace (1/2) le_rfl = _root_.Glue.gluingCharts (H := ModelSpace)
      toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0) toricCuspCap.cuspEnd_isOpenEmbedding
      (toricCuspCap.shearedCollar_isOpenEmbedding 0) := by
    unfold _root_.Glue.gluingCharts
    rw [dif_pos (inferInstance : Nonempty (MappingTorus × Collar))]
    rfl
  have hsrc := (integralAssembly_properties (nativeAssemblyDatum 0)).2.2.2.2.2.1
  have htgt := ToricCap.gluedIsManifold (1/2) le_rfl
  rw [hT] at htgt
  obtain ⟨ho, hoi⟩ := nativeOpen_smooth 0
  obtain ⟨hc, hci⟩ := nativeCap_real 0
  have := Glue.diagramHomeomorph_smooth (integralEnd (nativeAssemblyDatum 0))
    (integralAttachment (nativeAssemblyDatum 0)) toricCuspCap.cuspEnd (toricCuspCap.shearedCollar 0)
    (integralEnd_isOpenEmbedding _) (integralAttachment_isOpenEmbedding _)
    toricCuspCap.cuspEnd_isOpenEmbedding (toricCuspCap.shearedCollar_isOpenEmbedding 0) hsrc htgt
    ((nativeBoundaryEvaluation 0).prodCongr (Homeomorph.refl Collar)).toEquiv
    (nativeOpenEvaluation 0) (nativeCapEvaluation 0) (nativeEvaluation_collar_squares 0).1
    (nativeEvaluation_collar_squares 0).2 ho hoi hc hci
  rw [← hT] at this
  exact this

/-- The splitting evaluation: the Noether reconstruction followed by the inverse native
evaluation. -/
def splittingEvaluation (s : Λ) (hs : γ s = 1) (ell : ℤ) :
    Center.Native.Algebra.NoetherComplement.Reconstructed s hs ell ≃ₜ
      IntegralAssembly (nativeAssemblyDatum ell) :=
    (Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs ell).trans
      (nativeIntegralEvaluation ell).symm

theorem splittingEvaluation_coherence (s t : Λ) (hs : γ s = 1) (ht : γ t = 1) (ell : ℤ) :
    (splittingEvaluation s hs ell).trans (nativeIntegralEvaluation ell) =
      Center.Native.Algebra.NoetherComplement.reconstructionHomeomorph s hs ell ∧
    (splittingEvaluation s hs ell).trans (splittingEvaluation t ht ell).symm =
      Center.Native.Algebra.NoetherComplement.splittingComparison s t hs ht ell := by
  constructor
  · ext x
    simp [splittingEvaluation]
  · ext x
    simp [splittingEvaluation, Center.Native.Algebra.NoetherComplement.splittingComparison]

theorem splittingEvaluation_smooth (s : Λ) (hs : γ s = 1) :
    letI := Center.Native.Algebra.NoetherComplement.reconstructedZeroCharts s hs
    letI := integralCharts (nativeAssemblyDatum 0)
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (splittingEvaluation s hs 0) ∧
    ContMDiff 𝓘(ℝ,ModelSpace) 𝓘(ℝ,ModelSpace) ∞ (splittingEvaluation s hs 0).symm := by
  letI := Center.Native.Algebra.NoetherComplement.reconstructedZeroCharts s hs
  letI := integralCharts (nativeAssemblyDatum 0)
  letI : ChartedSpace ModelSpace (ToricClosed 0) := ToricCap.gluedChartedSpace (1/2) le_rfl
  obtain ⟨hr, hri⟩ := Center.Native.Algebra.NoetherComplement.reconstructed_zero_smooth s hs
  obtain ⟨hn, hni⟩ := nativeIntegralEvaluation_smooth
  exact ⟨hni.comp hr, hri.comp hn⟩

end Native

end RealizationFunctor
