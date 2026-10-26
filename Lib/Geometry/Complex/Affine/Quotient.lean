/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Affine.PeriodMap

/-! # Quotients of constant affine period actions -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
universe uB uE uV uW uF uG uY uH
section
variable {B : Type uB} [TopologicalSpace B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {a : Atlas E B} {G : Type uG} [Group G] [MulAction G B]
variable (D : ConstantAffineAction a V G)
def ConstantAffineQuotient : Type (max uB uV) :=
  letI := D.action
  MulAction.orbitRel.Quotient G (B × V)
instance constantAffineQuotientTopology : TopologicalSpace (ConstantAffineQuotient D) := by
  unfold ConstantAffineQuotient
  letI := D.action
  infer_instance
def constantAffineMk (p : B × V) : ConstantAffineQuotient D :=
  letI := D.action
  Quotient.mk _ p

/-- The affine map on the real vector space associated with a group element. -/
def extensionAffine (g : G) (v : V) : V := D.linear g v + D.shift g

/-- The identity acts as the identity affine map. -/
theorem extensionAffine_one (v : V) : extensionAffine D 1 v = v := by
  simp [extensionAffine, D.shift_one]
  rfl

/-- The affine maps compose as the group multiplies. -/
theorem extensionAffine_mul (g h : G) (v : V) :
    extensionAffine D (g*h) v = extensionAffine D g (extensionAffine D h v) := by
  simp only [extensionAffine, D.shift_mul, map_mul, map_add]
  change D.linear g (D.linear h v) + (D.linear g (D.shift h) + D.shift g) =
    (D.linear g (D.linear h v) + D.linear g (D.shift h)) + D.shift g
  abel

/-- Equality in the total affine quotient is equality up to an affine element. -/
theorem constantAffineMk_eq_iff (b c : B) (v w : V) :
    constantAffineMk D (b,v) = constantAffineMk D (c,w) ↔
      ∃ g : G, g • c = b ∧ extensionAffine D g w = v := by
  change Quotient.mk _ (b,v) = Quotient.mk _ (c,w) ↔ _
  rw [Quotient.eq]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩
  · rintro ⟨g,hb,hv⟩
    exact ⟨g,Prod.ext hb hv⟩
end
section
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W}
variable {G : Type uG} [Group G] [MulAction G B]
variable (D : ConstantAffineAction a V G)
variable (totalFree : letI := D.action; IsCancelSMul G (B × V))
variable (totalProper : letI := D.action; ProperlyDiscontinuousSMul G (B × V))
include totalFree totalProper

theorem constantAffineQuotient_topology :
    letI := D.action
    IsQuotientCoveringMap (constantAffineMk D) G ∧
      T2Space (ConstantAffineQuotient D) ∧ SecondCountableTopology (ConstantAffineQuotient D) := by
  let _i := D.action
  let _f := totalFree
  let _p := totalProper
  let _c : ContinuousConstSMul G (B × V) := ⟨fun g => (constantAffineHomeomorph D g).continuous⟩
  exact free_quotient_topology (G := G) (M := B × V)

variable (P : HolomorphicPeriodFamily F a R)
variable (hP : ∀ g : G, Covariant P P (fun b => g • b) (D.linear g).toContinuousLinearMap)
def constantAffineQuotientAtlas : Atlas (E × F) (ConstantAffineQuotient D) :=
  letI := D.action
  quotientAtlas (vectorAtlas P) (constantAffineQuotient_topology D totalFree totalProper).1
    (constantAffine_holomorphic D P hP)

theorem constantAffineQuotientAtlas_projection :
    Hol (vectorAtlas P).charts (constantAffineQuotientAtlas D totalFree totalProper P hP).charts (constantAffineMk D) := by
  let _i := D.action
  exact (quotient_locally_biholomorphic (vectorAtlas P)
    (constantAffineQuotient_topology D totalFree totalProper).1 (constantAffine_holomorphic D P hP)).1

theorem constantAffineQuotientAtlas_smooth (c : ChartedSpace (E × V) (ConstantAffineQuotient D))
    (hc : letI := realProductCharts (V := V) a; letI := c;
      IsLocalDiffeomorph 𝓘(ℝ, E × V) 𝓘(ℝ, E × V) ∞ (constantAffineMk D)) :
    Smooth (constantAffineQuotientAtlas D totalFree totalProper P hP).charts c id ∧
      Smooth c (constantAffineQuotientAtlas D totalFree totalProper P hP).charts id := by
  let _i := D.action
  let cv := (vectorAtlas P).charts
  let cr := realProductCharts (V := V) a
  let cq := (constantAffineQuotientAtlas D totalFree totalProper P hP).charts
  have hq := (constantAffineQuotient_topology D totalFree totalProper).1
  have hv := vectorAtlas_real_compatible P
  have hp : Smooth cr cq (constantAffineMk D) :=
    ComplexManifold.real_contMDiff_comp cr cv cq
      (hol_real _ _ (constantAffineQuotientAtlas_projection D totalFree totalProper P hP)) hv.2
  constructor
  · have hp' : Smooth cv c (constantAffineMk D) := by
      let _r := cr
      let _c := c
      exact ComplexManifold.real_contMDiff_comp cv cr c hc.contMDiff hv.1
    let _v := cv
    have _m := (vectorAtlas P).manifold
    have _r : IsManifold 𝓘(ℝ, E × F) ∞ (B × V) := ComplexManifold.induced_real_isManifold
    let _c := c
    exact CoveringQuotient.contMDiff_of_comp hq 𝓘(ℝ, E × V) ∞ (f := id) hp'
  · intro q
    obtain ⟨p, rfl⟩ := hq.surjective q
    let _r := cr
    let _c := c
    have hi := (hc p).localInverse_contMDiffAt
    have he := (hc p).localInverse_eventuallyEq_right
    have h := ComplexManifold.real_contMDiffAt_comp c cr cq
      (hp ((hc p).localInverse (constantAffineMk D p))) hi
    exact h.congr_of_eventuallyEq he.symm

theorem constantAffineQuotientAtlas_descent
    {Y : Type uY} [TopologicalSpace Y]
    {H : Type uH} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (b : Atlas H Y) (f : B → Y) (hf : Hol a.charts b.charts f)
    (hi : ∀ g : G, ∀ z, f (g • z) = f z) :
    ∃! fbar : ConstantAffineQuotient D → Y,
      Hol (constantAffineQuotientAtlas D totalFree totalProper P hP).charts b.charts fbar ∧
      ∀ z x, fbar (constantAffineMk D (z,x)) = f z := by
  let _i := D.action
  let _a := a.charts
  let _v := (vectorAtlas P).charts
  have _m := (vectorAtlas P).manifold
  let _b := b.charts
  have hproj : Hol (vectorAtlas P).charts b.charts (f ∘ Prod.fst) :=
    hf.comp (vector_projection P).1
  obtain ⟨fbar, hh, hu⟩ := ComplexManifold.holomorphic_descent
    (constantAffineQuotient_topology D totalFree totalProper).1
    (constantAffine_holomorphic D P hP) (f ∘ Prod.fst) hproj (fun g p => hi g p.1)
  refine ⟨fbar, ⟨hh.1, fun z x => hh.2 (z,x)⟩, ?_⟩
  intro fbar' hfbar'
  exact hu fbar' ⟨hfbar'.1, fun p => hfbar'.2 p.1 p.2⟩
end
end ComplexGeometry
end
