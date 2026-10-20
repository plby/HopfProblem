/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.CrossProduct.Chain
import Lib.AlgebraicTopology.SingularHomology.Sum
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.RelativePairs

/-!
# The relative suspension `(I × T, ∂I × T)`

For a compact Hausdorff space `T`, the connecting map of the pair `(I × T, ∂I × T)` followed by
the component at the endpoint `1` of `H_n(∂I × T) ≅ H_n(T) ⊕ H_n(T)` is an isomorphism
`H_{n+1}(I × T, ∂I × T) ≅ H_n(T)`: the inclusions of the two ends are homotopic homotopy
equivalences `T → I × T`, so the kernel of `H_n(∂I × T) → H_n(I × T)` is the antidiagonal, and
`H_{n+1}(∂I × T) → H_{n+1}(I × T)` is onto.  The class of `I × a` goes to `a` since
`∂(I × a) = {1} × a - {0} × a` for a cycle `a`.  The collapse `(I × T)/(∂I × T)` is a compact
Hausdorff space whose basepoint has a contractible neighbourhood, and the good-pair comparison
transports everything to its reduced homology.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

def intervalBoundary (T : Type) [TopologicalSpace T] : Set (unitInterval × T) := {x | x.1=0 ∨ x.1=1}

section IntervalHelpers

variable (T : Type) [TopologicalSpace T]

/-- The end `{t} × T` of the cylinder. -/
def intervalEnd (t : unitInterval) : C(T, unitInterval × T) := ⟨fun y => (t, y), by fun_prop⟩

/-- The two ends into the boundary of the cylinder. -/
def boundaryEnd (t : unitInterval) (ht : t = 0 ∨ t = 1) : C(T, intervalBoundary T) :=
  ⟨fun y => ⟨(t, y), ht⟩, by fun_prop⟩

theorem inclusion_comp_boundaryEnd (t : unitInterval) (ht : t = 0 ∨ t = 1) :
    (inclusion (intervalBoundary T)).comp (boundaryEnd T t ht) = intervalEnd T t := rfl

/-- The contraction of the cylinder onto its end at `0`. -/
def intervalContraction : ((intervalEnd T 0).comp ContinuousMap.snd).Homotopy (ContinuousMap.id (unitInterval × T)) where
  toFun p := (⟨p.1.1 * p.2.1.1, unitInterval.mul_mem p.1.2 p.2.1.2⟩, p.2.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp continuous_snd)
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  map_zero_left x := by ext <;> simp [intervalEnd]
  map_one_left x := by ext <;> simp

/-- The end at `0` is a homotopy equivalence. -/
def intervalEndHomotopyEquiv : T ≃ₕ unitInterval × T where
  toFun := intervalEnd T 0
  invFun := ContinuousMap.snd
  left_inv := by
    have : (ContinuousMap.snd : C(unitInterval × T, T)).comp (intervalEnd T 0) = ContinuousMap.id T := rfl
    rw [this]
  right_inv := ⟨intervalContraction T⟩

/-- The two ends are homotopic. -/
def intervalEndHomotopy : (intervalEnd T 0).Homotopy (intervalEnd T 1) where
  toFun p := (p.1, p.2)
  continuous_toFun := by fun_prop
  map_zero_left _ := rfl
  map_one_left _ := rfl

theorem intervalEnd_homology_eq (n : ℕ) :
    SingularMayerVietoris.singularHomologyMap (intervalEnd T 1) n =
      SingularMayerVietoris.singularHomologyMap (intervalEnd T 0) n :=
  (SingularHomology.homotopy_homologyMap (intervalEndHomotopy T) n).symm

theorem intervalEnd_bijective (t : unitInterval) (ht : t = 0 ∨ t = 1) (n : ℕ) :
    Function.Bijective (Hmap (intervalEnd T t) n) := by
  have h0 : Function.Bijective (Hmap (intervalEnd T 0) n) :=
    (SingularHomology.homotopyEquivHomologyEquiv (intervalEndHomotopyEquiv T) n).bijective
  rcases ht with rfl | rfl
  · exact h0
  · show Function.Bijective (SingularMayerVietoris.singularHomologyMap (intervalEnd T 1) n)
    rw [intervalEnd_homology_eq]; exact h0

end IntervalHelpers

section RelativeSuspension

variable (T : Type) [TopologicalSpace T]

/-- `T ⊔ T → ∂I × T`. -/
def boundarySumMap : C(T ⊕ T, intervalBoundary T) :=
  SingularHomology.sumElimMap (boundaryEnd T 0 (Or.inl rfl)) (boundaryEnd T 1 (Or.inr rfl))

theorem boundarySumMap_bijective : Function.Bijective (boundarySumMap T) := by
  refine ⟨?_, fun a => ?_⟩
  · have h01 : (0 : unitInterval) ≠ 1 := by
      intro h; have := congrArg Subtype.val h; simp at this
    rintro (y | y) (y' | y') e
    · exact congrArg Sum.inl (congrArg (fun a : intervalBoundary T => a.1.2) e)
    · exact absurd (congrArg (fun a : intervalBoundary T => a.1.1) e) h01
    · exact absurd (congrArg (fun a : intervalBoundary T => a.1.1) e).symm h01
    · exact congrArg Sum.inr (congrArg (fun a : intervalBoundary T => a.1.2) e)
  · rcases a.2 with h | h
    · exact ⟨Sum.inl a.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩
    · exact ⟨Sum.inr a.1.2, Subtype.ext (Prod.ext h.symm rfl)⟩

variable [CompactSpace T] [T2Space T]

/-- `T ⊔ T ≅ ∂I × T`. -/
def boundarySumHomeo : (T ⊕ T) ≃ₜ intervalBoundary T :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (boundarySumMap_bijective T))
    (boundarySumMap T).continuous

theorem boundarySumHomeo_inl :
    ((boundarySumHomeo T : C(T ⊕ T, intervalBoundary T))).comp (SingularHomology.sumInlMap T T) =
      boundaryEnd T 0 (Or.inl rfl) := rfl

theorem boundarySumHomeo_inr :
    ((boundarySumHomeo T : C(T ⊕ T, intervalBoundary T))).comp (SingularHomology.sumInrMap T T) =
      boundaryEnd T 1 (Or.inr rfl) := rfl

/-- `H_n(∂I × T) ≅ H_n(T) × H_n(T)`, the components at `0` and at `1`. -/
def boundarySplit (n : ℕ) : H (intervalBoundary T) n ≃ₗ[ℤ] H T n × H T n :=
  (SingularHomology.homeomorphHomologyEquiv (boundarySumHomeo T) n).symm.trans
    (SingularHomology.sumHomologyEquiv T T n)

theorem boundarySplit_symm_apply (n : ℕ) (a b : H T n) :
    (boundarySplit T n).symm (a, b) =
      Hmap (boundaryEnd T 0 (Or.inl rfl)) n a + Hmap (boundaryEnd T 1 (Or.inr rfl)) n b := by
  show SingularHomology.homeomorphHomologyEquiv (boundarySumHomeo T) n
    ((SingularHomology.sumHomologyEquiv T T n).symm (a, b)) = _
  rw [SingularHomology.sumHomologyEquiv_symm_apply, map_add,
    SingularHomology.homeomorphHomologyEquiv_apply, SingularHomology.homeomorphHomologyEquiv_apply,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp,
    ← SingularHomology.singularHomologyMap_comp, boundarySumHomeo_inl, boundarySumHomeo_inr]

theorem boundarySplit_end_zero (n : ℕ) (a : H T n) :
    boundarySplit T n (Hmap (boundaryEnd T 0 (Or.inl rfl)) n a) = (a, 0) := by
  rw [← LinearEquiv.eq_symm_apply, boundarySplit_symm_apply, map_zero, add_zero]

theorem boundarySplit_end_one (n : ℕ) (a : H T n) :
    boundarySplit T n (Hmap (boundaryEnd T 1 (Or.inr rfl)) n a) = (0, a) := by
  rw [← LinearEquiv.eq_symm_apply, boundarySplit_symm_apply, map_zero, zero_add]

theorem inclusion_boundarySplit_symm (n : ℕ) (a b : H T n) :
    Hmap (inclusion (intervalBoundary T)) n ((boundarySplit T n).symm (a, b)) =
      Hmap (intervalEnd T 0) n (a + b) := by
  rw [boundarySplit_symm_apply, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← SingularHomology.singularHomologyMap_comp, ← SingularHomology.singularHomologyMap_comp,
    inclusion_comp_boundaryEnd, inclusion_comp_boundaryEnd, intervalEnd_homology_eq, map_add]

theorem inclusion_boundary_surjective (n : ℕ) :
    Function.Surjective (Hmap (inclusion (intervalBoundary T)) n) := by
  intro x
  obtain ⟨a, rfl⟩ := (intervalEnd_bijective T 0 (Or.inl rfl) n).2 x
  refine ⟨(boundarySplit T n).symm (a, 0), ?_⟩
  rw [inclusion_boundarySplit_symm, add_zero]

/-- The relative suspension map `H_{n+1}(I × T, ∂I × T) → H_n(T)`. -/
def intervalRelativeMap (n : ℕ) : HR (intervalBoundary T) (n+1) →ₗ[ℤ] H T n where
  toFun x := (boundarySplit T n (relativeBoundary _ n x)).2
  map_add' x y := by simp only [map_add, Prod.snd_add]
  map_smul' c x := by
    rw [(relativeBoundary _ n).map_smul, (boundarySplit T n).map_smul, RingHom.id_apply]
    simp only [Prod.smul_snd]
    exact (int_smul_eq_zsmul (inferInstance : Module ℤ (H T n)) c _).symm

theorem intervalRelativeMap_bijective (n : ℕ) : Function.Bijective (intervalRelativeMap T n) := by
  have hS := relativeSequence_shortExact (intervalBoundary T)
  have e1 : LinearMap.range (relativeBoundary (intervalBoundary T) n) =
      LinearMap.ker (Hmap (inclusion (intervalBoundary T)) n) := exact_at_leftHomology hS n
  have e3 : LinearMap.range (homologyLinearMap (relativeSequence (intervalBoundary T)).g (n + 1)) =
      LinearMap.ker (relativeBoundary (intervalBoundary T) n) := exact_at_rightHomology hS (n := n)
  have e2 : LinearMap.range (Hmap (inclusion (intervalBoundary T)) (n + 1)) =
      LinearMap.ker (homologyLinearMap (relativeSequence (intervalBoundary T)).g (n + 1)) :=
    exact_at_middleHomology hS (n + 1)
  have hJ := intervalEnd_bijective T 0 (Or.inl rfl) n
  refine ⟨?_, fun b => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    set y := relativeBoundary (intervalBoundary T) n x with hy
    have hyr : y ∈ LinearMap.ker (Hmap (inclusion (intervalBoundary T)) n) := e1 ▸ ⟨x, rfl⟩
    have h2 : (boundarySplit T n y).2 = 0 := hx
    have hy' : y = (boundarySplit T n).symm ((boundarySplit T n y).1, 0) := by
      rw [← h2, Prod.mk.eta, LinearEquiv.symm_apply_apply]
    rw [LinearMap.mem_ker, hy', inclusion_boundarySplit_symm, add_zero] at hyr
    have h1 : (boundarySplit T n y).1 = 0 := hJ.1 (by rw [hyr, map_zero])
    have hy0 : y = 0 := by rw [hy', h1]; simp
    have hxk : x ∈ LinearMap.ker (relativeBoundary (intervalBoundary T) n) := hy0
    rw [← e3] at hxk
    obtain ⟨z, rfl⟩ := hxk
    obtain ⟨w, rfl⟩ := inclusion_boundary_surjective T (n + 1) z
    have : Hmap (inclusion (intervalBoundary T)) (n + 1) w ∈
        LinearMap.ker (homologyLinearMap (relativeSequence (intervalBoundary T)).g (n + 1)) :=
      e2 ▸ ⟨w, rfl⟩
    exact this
  · have hy : (boundarySplit T n).symm (-b, b) ∈
        LinearMap.ker (Hmap (inclusion (intervalBoundary T)) n) := by
      rw [LinearMap.mem_ker, inclusion_boundarySplit_symm, neg_add_cancel, map_zero]
    rw [← e1] at hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, ?_⟩
    show (boundarySplit T n (relativeBoundary (intervalBoundary T) n x)).2 = b
    rw [hx, LinearEquiv.apply_symm_apply]

end RelativeSuspension

def intervalRelativeEquiv (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (n : ℕ) :
  HR (intervalBoundary T) (n+1) ≃ₗ[ℤ] H T n :=
  LinearEquiv.ofBijective _ (intervalRelativeMap_bijective T n)

def orientedInterval : Path (0 : unitInterval) 1 where
  toFun := id
  continuous_toFun := continuous_id
  source' := rfl
  target' := rfl

def intervalProductChain (T : Type) [TopologicalSpace T] (n : ℕ) :
  SingularChains.Chains T n →ₗ[ℤ] SingularChains.Chains (unitInterval × T) (n+1) :=
  SingularHomology.crossProductEdge unitInterval T n (SingularChains.pathChain orientedInterval)

section Generator

variable (T : Type) [TopologicalSpace T]

/-- `∂(I × a) = {1} × a - {0} × a` for a cycle `a`. -/
theorem intervalProductChain_boundary (n : ℕ) (a : Chains T n)
    (ha : ((singularComplex T).d n (n - 1)).hom a = 0) :
    ((singularComplex (unitInterval × T)).d (n + 1) n).hom (intervalProductChain T n a) =
      inducedChain (intervalEnd T 1) n a - inducedChain (intervalEnd T 0) n a := by
  have hp : boundaryOne unitInterval (pathChain orientedInterval) = pointChain 1 - pointChain 0 :=
    boundaryOne_pathChain orientedInterval
  cases n with
  | zero =>
    rw [intervalProductChain, SingularHomology.crossProductEdge_boundary_zero]
    show SingularHomology.crossProductZeroLeft unitInterval T 0
      (boundaryOne unitInterval (pathChain orientedInterval)) a = _
    rw [hp, map_sub, LinearMap.sub_apply, SingularHomology.crossProductZeroLeft_pointChain,
      SingularHomology.crossProductZeroLeft_pointChain]
    rfl
  | succ k =>
    have hk : ((singularComplex T).d (k + 1) k).hom a = 0 := ha
    rw [intervalProductChain, SingularHomology.crossProductEdge_boundary, hk, map_zero, sub_zero]
    show SingularHomology.crossProductZeroLeft unitInterval T (k + 1)
      (boundaryOne unitInterval (pathChain orientedInterval)) a = _
    rw [hp, map_sub, LinearMap.sub_apply, SingularHomology.crossProductZeroLeft_pointChain,
      SingularHomology.crossProductZeroLeft_pointChain]
    rfl

/-- A chain whose boundary comes from `A` gives a relative cycle. -/
theorem relative_cycle_of_boundary {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains X (n + 1)) (z : Chains A n)
    (hz : ((singularChainMap (inclusion A)).f n).hom z = ((singularComplex X).d (n + 1) n).hom c) :
    ((RelativeComplex A).d (n + 1) n).hom
      (((cokernel.π (singularChainMap (inclusion A))).f (n + 1)).hom c) = 0 := by
  have h1 := congrArg (fun g => g.hom c) ((cokernel.π (singularChainMap (inclusion A))).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  have h2 : ((cokernel.π (singularChainMap (inclusion A))).f n).hom
      (((singularChainMap (inclusion A)).f n).hom z) = 0 := by
    have := congrArg (fun g : singularComplex A ⟶ RelativeComplex A => (g.f n).hom z)
      (cokernel.condition (singularChainMap (inclusion A)))
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply] at this
    exact this
  rw [h1, ← hz]
  exact h2

end Generator

theorem intervalRelative_generator (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (n : ℕ)
  (a : SingularMayerVietoris.ModuleHomology.Cycle (SingularChains.singularComplex T) n) :
  ∃ ha, intervalRelativeEquiv T n (relativeClass (intervalBoundary T) (n+1) (intervalProductChain T n a.1) ha) =
    SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex T) n a := by
  have hcyc := ModuleHomology.cycle_condition _ n a
  have hb := intervalProductChain_boundary T n a.1 hcyc
  let z₁ : ModuleHomology.Cycle (singularComplex (intervalBoundary T)) n :=
    ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 1 (Or.inr rfl))) n a -
      ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 0 (Or.inl rfl))) n a
  have hz₁ : ((singularChainMap (inclusion (intervalBoundary T))).f n).hom z₁.1 =
      ((singularComplex (unitInterval × T)).d (n + 1) n).hom (intervalProductChain T n a.1) := by
    rw [hb]
    show inducedChain (inclusion (intervalBoundary T)) n
      ((ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 1 (Or.inr rfl))) n a).1 -
        (ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 0 (Or.inl rfl))) n a).1) = _
    rw [ModuleHomology.mapCycles_val, ModuleHomology.mapCycles_val, map_sub]
    show inducedChain _ n (inducedChain _ n a.1) - inducedChain _ n (inducedChain _ n a.1) = _
    rw [← LinearMap.comp_apply, ← inducedChain_comp, ← LinearMap.comp_apply, ← inducedChain_comp]
    rfl
  have ha := relative_cycle_of_boundary (intervalBoundary T) n _ _ hz₁
  refine ⟨ha, ?_⟩
  have hδ := SingularHomology.connectingMap_cycleClass (relativeSequence_shortExact (intervalBoundary T)) n
    (ModuleHomology.mkCycle (RelativeComplex (intervalBoundary T)) (n + 1) _ ha)
    (intervalProductChain T n a.1) rfl z₁ hz₁
  show (boundarySplit T n (connectingMap (relativeSequence_shortExact (intervalBoundary T)) n
    (ModuleHomology.cycleClass _ (n + 1) _))).2 = _
  rw [hδ]
  show (boundarySplit T n (ModuleHomology.cycleClass (singularComplex (intervalBoundary T)) n
    (ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 1 (Or.inr rfl))) n a -
      ModuleHomology.mapCycles (singularChainMap (boundaryEnd T 0 (Or.inl rfl))) n a))).2 = _
  rw [map_sub, ← ModuleHomology.homologyMap_cycleClass, ← ModuleHomology.homologyMap_cycleClass]
  show (boundarySplit T n (Hmap (boundaryEnd T 1 (Or.inr rfl)) n _ -
    Hmap (boundaryEnd T 0 (Or.inl rfl)) n _)).2 = _
  rw [map_sub, boundarySplit_end_one, boundarySplit_end_zero]
  simp

theorem intervalRelative_zero (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] : Subsingleton (HR (intervalBoundary T) 0) := by
  have hS := relativeSequence_shortExact (intervalBoundary T)
  have hsurj := homologyLinearMap_second_zero_surjective hS
  have e2 := exact_at_middleHomology hS 0
  have hker : LinearMap.ker (homologyLinearMap (relativeSequence (intervalBoundary T)).g 0) = ⊤ := by
    rw [← e2, LinearMap.range_eq_top]
    exact inclusion_boundary_surjective T 0
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hsurj a
  obtain ⟨b', rfl⟩ := hsurj b
  have ha : a' ∈ LinearMap.ker (homologyLinearMap (relativeSequence (intervalBoundary T)).g 0) := by
    rw [hker]; trivial
  have hb : b' ∈ LinearMap.ker (homologyLinearMap (relativeSequence (intervalBoundary T)).g 0) := by
    rw [hker]; trivial
  rw [LinearMap.mem_ker] at ha hb
  rw [ha, hb]

theorem relativeClass_congr {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) {c c' : Chains X n}
    (e : c = c') (hc) (hc') : relativeClass A n c hc = relativeClass A n c' hc' := by
  subst e; rfl

theorem relativeMap_relativeClass {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (A : Set X) (B : Set Y) (h : Set.MapsTo f A B) (n : ℕ) (c : Chains X n) (hc) :
    ∃ hc', relativeMap f A B h n (relativeClass A n c hc) =
      relativeClass B n (inducedChain f n c) hc' := by
  have hv : ((relativeComplexMap f A B h).f n).hom
      (((cokernel.π (singularChainMap (inclusion A))).f n).hom c) =
      ((cokernel.π (singularChainMap (inclusion B))).f n).hom (inducedChain f n c) := by
    have := congrArg (fun g : singularComplex X ⟶ RelativeComplex B => (g.f n).hom c)
      (relativeComplexMap_quotient f A B h)
    simpa only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] using this
  let m := ModuleHomology.mapCycles (relativeComplexMap f A B h) n
    (ModuleHomology.mkCycle (RelativeComplex A) n _ hc)
  have hm : m.1 = ((cokernel.π (singularChainMap (inclusion B))).f n).hom (inducedChain f n c) := by
    rw [ModuleHomology.mapCycles_val]; exact hv
  have hc' := ModuleHomology.cycle_condition _ n m
  rw [hm] at hc'
  refine ⟨hc', ?_⟩
  show (HomologicalComplex.homologyMap (relativeComplexMap f A B h) n).hom
    (ModuleHomology.cycleClass _ n _) = _
  rw [ModuleHomology.homologyMap_cycleClass]
  exact congrArg _ (Subtype.ext hm)

theorem intervalRelative_natural {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  [CompactSpace T] [CompactSpace T'] [T2Space T] [T2Space T'] (f : C(T,T')) (n : ℕ) (a : HR (intervalBoundary T) (n+1)) :
  intervalRelativeEquiv T' n (relativeMap ((ContinuousMap.id unitInterval).prodMap f)
    (intervalBoundary T) (intervalBoundary T') (fun _ hx => hx) (n+1) a) = Hmap f n (intervalRelativeEquiv T n a) := by
  obtain ⟨z, hz⟩ := ModuleHomology.cycleClass_surjective _ n (intervalRelativeEquiv T n a)
  obtain ⟨ha, hga⟩ := intervalRelative_generator T n z
  have hae : a = relativeClass (intervalBoundary T) (n+1) (intervalProductChain T n z.1) ha :=
    (intervalRelativeEquiv T n).injective (hga.trans hz).symm
  subst hae
  obtain ⟨hc', hrel⟩ := relativeMap_relativeClass ((ContinuousMap.id unitInterval).prodMap f)
    (intervalBoundary T) (intervalBoundary T') (fun _ hx => hx) (n + 1) _ ha
  rw [hrel, hga]
  let z' := ModuleHomology.mapCycles (singularChainMap f) n z
  have hchain : inducedChain ((ContinuousMap.id unitInterval).prodMap f) (n + 1)
      (intervalProductChain T n z.1) = intervalProductChain T' n z'.1 := by
    rw [ModuleHomology.mapCycles_val, intervalProductChain, intervalProductChain,
      SingularHomology.crossProductEdge_natural, inducedChain_id]
    rfl
  obtain ⟨ha', hg'⟩ := intervalRelative_generator T' n z'
  rw [relativeClass_congr _ _ hchain hc' ha', hg']
  exact (ModuleHomology.homologyMap_cycleClass _ n z).symm

abbrev IntervalQuotient (T : Type) [TopologicalSpace T] := QuotientPair (intervalBoundary T)
def intervalBasepoint (T : Type) [TopologicalSpace T] [Nonempty T] : IntervalQuotient T :=
  quotientPoint (intervalBoundary T) ⟨(0,Classical.choice inferInstance),Or.inl rfl⟩

section IntervalCollar

variable (T : Type) [TopologicalSpace T]

/-- The collar `[0, 1/3) ∪ (2/3, 1]` of the ends. -/
def intervalCollarSet : Set (unitInterval × T) := {x | x.1.1 < 1 / 3 ∨ 2 / 3 < x.1.1}

/-- The squeeze of the interval onto its ends, `t ↦ clamp((3 - 2s)(t - 1/2) + 1/2)`. -/
def intervalSqueeze (s t : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((3 - 2 * s.1) * (t.1 - 1 / 2) + 1 / 2)

theorem continuous_intervalSqueeze : Continuous fun p : unitInterval × unitInterval => intervalSqueeze p.1 p.2 :=
  continuous_projIcc.comp (by fun_prop)

omit [TopologicalSpace T] in
theorem intervalSqueeze_mem (s : unitInterval) (x : intervalCollarSet T) :
    (intervalSqueeze s x.1.1, x.1.2) ∈ intervalCollarSet T := by
  have hs0 := s.2.1; have hs1 := s.2.2
  have ht0 := x.1.1.2.1; have ht1 := x.1.1.2.2
  show (intervalSqueeze s x.1.1).1 < 1 / 3 ∨ 2 / 3 < (intervalSqueeze s x.1.1).1
  rw [intervalSqueeze, Set.coe_projIcc]
  rcases x.2 with h | h
  · left
    refine max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) ?_)
    nlinarith
  · right
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    refine lt_min (by norm_num) ?_
    nlinarith

/-- The deformation of the collar onto the ends. -/
def intervalCollar (p : unitInterval × intervalCollarSet T) : intervalCollarSet T :=
  ⟨(intervalSqueeze p.1 p.2.1.1, p.2.1.2), intervalSqueeze_mem T p.1 p.2⟩

theorem intervalSqueeze_one (t : unitInterval) : intervalSqueeze 1 t = t := by
  have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
  have e : (3 - 2 * ((1 : unitInterval) : ℝ)) * (t.1 - 1 / 2) + 1 / 2 = t.1 := by rw [h1]; ring
  rw [intervalSqueeze, e, Set.projIcc_of_mem _ t.2]

theorem intervalSqueeze_zero_end (s : unitInterval) : intervalSqueeze s 0 = 0 := by
  rw [intervalSqueeze, Set.projIcc_of_le_left]
  · rfl
  · show (3 - 2 * s.1) * ((0 : ℝ) - 1 / 2) + 1 / 2 ≤ 0; nlinarith [s.2.2]

theorem intervalSqueeze_one_end (s : unitInterval) : intervalSqueeze s 1 = 1 := by
  rw [intervalSqueeze, Set.projIcc_of_right_le]
  · rfl
  · show (1 : ℝ) ≤ (3 - 2 * s.1) * ((1 : ℝ) - 1 / 2) + 1 / 2; nlinarith [s.2.2]

theorem isCollar_interval : IsCollar (intervalBoundary T) (intervalCollarSet T) (intervalCollar T) := by
  refine ⟨?_, fun x hx => ?_, ?_, fun u => ?_, fun u => ?_, fun t u hu => ?_⟩
  · exact (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
  · rcases hx with h | h
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_intervalSqueeze.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  · apply Subtype.ext
    show (intervalSqueeze 1 u.1.1, u.1.2) = u.1
    rw [intervalSqueeze_one]
  · show intervalSqueeze 0 u.1.1 = 0 ∨ intervalSqueeze 0 u.1.1 = 1
    rcases u.2 with h | h
    · left
      rw [intervalSqueeze, Set.projIcc_of_le_left]
      · rfl
      · show (3 - 2 * (0 : ℝ)) * (u.1.1.1 - 1 / 2) + 1 / 2 ≤ 0; nlinarith
    · right
      rw [intervalSqueeze, Set.projIcc_of_right_le]
      · rfl
      · show (1 : ℝ) ≤ (3 - 2 * (0 : ℝ)) * (u.1.1.1 - 1 / 2) + 1 / 2; nlinarith
  · apply Subtype.ext
    show (intervalSqueeze t u.1.1, u.1.2) = u.1
    rcases hu with h | h
    · rw [h, intervalSqueeze_zero_end]; exact Prod.ext h.symm rfl
    · rw [h, intervalSqueeze_one_end]; exact Prod.ext h.symm rfl

theorem isClosed_intervalBoundary : IsClosed (intervalBoundary T) :=
  (isClosed_singleton.preimage continuous_fst).union (isClosed_singleton.preimage continuous_fst)

end IntervalCollar

theorem intervalBoundary_goodPair (T : Type) [TopologicalSpace T] [Nonempty T] : GoodPair (intervalBoundary T) :=
  goodPair_of_collar (isClosed_intervalBoundary T) ⟨(0, Classical.choice inferInstance), Or.inl rfl⟩
    (isCollar_interval T)

instance intervalQuotient_compact (T : Type) [TopologicalSpace T] [CompactSpace T] : CompactSpace (IntervalQuotient T) :=
  compactSpace_quotientPair _

instance intervalQuotient_t2 (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] : T2Space (IntervalQuotient T) :=
  haveI : Fact (IsClosed (intervalBoundary T)) := ⟨isClosed_intervalBoundary T⟩
  t2Space_quotientPair

theorem intervalBasepoint_collar (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] :
  GoodPair ({intervalBasepoint T} : Set (IntervalQuotient T)) ∧
  ∃ U : Opens (IntervalQuotient T), intervalBasepoint T∈U ∧ ContractibleSpace U := by
  have hne : (intervalBoundary T).Nonempty := ⟨(0, Classical.choice inferInstance), Or.inl rfl⟩
  have hB : quotientProjection (intervalBoundary T) ⁻¹' {intervalBasepoint T} = intervalBoundary T := by
    ext x; exact quotientProjection_eq_point_iff hne x
  obtain ⟨U, G, hG⟩ := collar_descend isQuotientMap_quotientProjection hB (isCollar_interval T)
    fun z z' e => by
      rcases (quotientProjection_eq_iff z z').mp e with h | ⟨hz, -⟩
      · exact Or.inl h
      · exact Or.inr (quotientProjection_eq_point hne hz)
  refine ⟨goodPair_of_collar isClosed_singleton ⟨_, rfl⟩ hG, ⟨U, hG.1⟩, hG.2.1 rfl, ?_⟩
  obtain ⟨hUo, hpU, hc, h1, h0, -⟩ := hG
  have : Nonempty (⟨U, hUo⟩ : Opens (IntervalQuotient T)) := ⟨⟨_, hpU rfl⟩⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, hpU rfl⟩, ⟨(ContinuousMap.Homotopy.symm
    { toFun := G, continuous_toFun := hc, map_zero_left := fun u => ?_, map_one_left := h1 })⟩⟩
  exact Subtype.ext (h0 u)


def intervalReducedEquiv (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] (n : ℕ) :
  RH (IntervalQuotient T) (n+1) ≃ₗ[ℤ] H T n :=
  (goodPairReducedEquiv (intervalBoundary T) (intervalBoundary_goodPair T) (n+1)).symm.trans (intervalRelativeEquiv T n)

theorem intervalReduced_zero (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] :
  Subsingleton (RH (IntervalQuotient T) 0) := by
  have := intervalRelative_zero T
  exact (goodPairReducedEquiv (intervalBoundary T) (intervalBoundary_goodPair T) 0).symm.injective.subsingleton

theorem intervalReduced_generator (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] [Nonempty T] (n : ℕ)
  (a : SingularMayerVietoris.ModuleHomology.Cycle (SingularChains.singularComplex T) n) :
  ∃ ha, intervalReducedEquiv T n (goodPairReducedEquiv (intervalBoundary T) (intervalBoundary_goodPair T) (n+1)
    (relativeClass (intervalBoundary T) (n+1) (intervalProductChain T n a.1) ha)) =
    SingularMayerVietoris.ModuleHomology.cycleClass (SingularChains.singularComplex T) n a := by
  obtain ⟨ha, h⟩ := intervalRelative_generator T n a
  refine ⟨ha, ?_⟩
  rw [intervalReducedEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h]

theorem intervalReduced_natural {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  [CompactSpace T] [CompactSpace T'] [T2Space T] [T2Space T'] [Nonempty T] [Nonempty T'] (f : C(T,T')) (n : ℕ)
  (a : RH (IntervalQuotient T) (n+1)) :
  intervalReducedEquiv T' n (RHmap (quotientPairMap ((ContinuousMap.id unitInterval).prodMap f)
    (intervalBoundary T) (intervalBoundary T') (fun _ hx => hx)) (n+1) a) = Hmap f n (intervalReducedEquiv T n a) := by
  obtain ⟨x, rfl⟩ := (goodPairReducedEquiv (intervalBoundary T) (intervalBoundary_goodPair T) (n+1)).surjective a
  rw [← goodPairReducedEquiv_natural ((ContinuousMap.id unitInterval).prodMap f) _ _
    (intervalBoundary_goodPair T) (intervalBoundary_goodPair T') (fun _ hx => hx)]
  simp only [intervalReducedEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact intervalRelative_natural f n x

end Geometry.Toric.A2
