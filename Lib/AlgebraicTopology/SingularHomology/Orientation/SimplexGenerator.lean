/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularHomology.Orientation.AllDimensions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Lib.AlgebraicTopology.SingularHomology.PathComponents

/-!
# The standard simplex generates local homology

Let `Tₖ : Δᵏ → ℝᵏ` be the affine simplex with vertices `0, e₁, …, eₖ` and `bₖ` its barycentre.
Its boundary avoids `bₖ`, so `Tₖ` is a relative cycle of `(ℝᵏ, ℝᵏ ∖ bₖ)`, and its class generates
`Hₖ(ℝᵏ, ℝᵏ ∖ bₖ) ≅ ℤ` (`span_stdClass`; compare Hatcher, *Algebraic Topology*, Example 2.23).

The proof is by induction on `k`.  In dimension one the boundary `[e₁] - [0]` of the segment
spans the kernel of `H₀(ℝ ∖ b) → H₀(ℝ)`.  In dimension `k + 1` the connecting map, the radial
retraction onto the unit sphere `Sᵏ` and the restriction to the point `q` of `Sᵏ` over the
barycentre of the zeroth face are injective; they carry the class of `Tₖ₊₁` to the local class
of the radially projected zeroth face, the other faces missing `q`.  The radial projection of
the hyperplane of that face is a chart of `Sᵏ` near `q`, and the face is `Tₖ` in this chart, so
the induction hypothesis applies.
-/

noncomputable section
attribute [local instance] Classical.propDecidable
open Topology TopologicalSpace

namespace SimplexGenerator

open CategoryTheory.Limits RelativeSingularHomology SingularMayerVietoris SingularChains
open ManifoldOrientation

/-! ### Algebra -/

/-- An injective map out of a group isomorphic to `ℤ`: an element whose image spans the target
spans the source. -/
theorem span_eq_top_of_injective {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B]
    [Module ℤ B] (e : A ≃ₗ[ℤ] ℤ) (f : A →ₗ[ℤ] B) (hf : Function.Injective f) (x : A)
    (hx : Submodule.span ℤ {f x} = ⊤) : Submodule.span ℤ {x} = ⊤ := by
  set g : ℤ →ₗ[ℤ] B := f.comp e.symm.toLinearMap
  have hg : Function.Injective g := hf.comp e.symm.injective
  have hgx : g (e x) = f x := by simp [g]
  have ha : g 1 ∈ Submodule.span ℤ {f x} := hx ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha
  rw [← hgx, ← LinearMap.map_smul, smul_eq_mul] at hc
  have h1 : c * e x = 1 := hg hc
  rw [eq_top_iff]
  intro y _
  rw [Submodule.mem_span_singleton]
  refine ⟨e y * c, ?_⟩
  apply e.injective
  rw [LinearEquiv.map_smul, smul_eq_mul, mul_assoc, h1, mul_one]

/-- Spanning transfers along a linear equivalence. -/
theorem span_map_equiv {A B : Type} [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (e : A ≃ₗ[ℤ] B) (x : A) (hx : Submodule.span ℤ {x} = ⊤) : Submodule.span ℤ {e x} = ⊤ :=
  (span_singleton_eq_top_iff_of_linearEquiv e x).mpr hx

/-! ### The standard simplex -/

/-- Euclidean space `ℝᵏ`. -/
abbrev E (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- The affine simplex `Δᵏ → ℝᵏ` with vertices `0, e₁, …, eₖ`: `s ↦ (s₁, …, sₖ)`. -/
def stdMap (k : ℕ) : C(SingularChains.Simplex k, E k) :=
  ⟨fun s => (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j => (s : Fin (k + 1) → ℝ) j.succ),
    (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp
      (continuous_pi fun j => (continuous_apply j.succ).comp continuous_subtype_val)⟩

theorem stdMap_apply (k : ℕ) (s : SingularChains.Simplex k) (j : Fin k) :
    stdMap k s j = s j.succ :=
  rfl

/-- The barycentre of the standard simplex. -/
def bary (k : ℕ) : E k := (EuclideanSpace.equiv (Fin k) ℝ).symm (fun _ => 1 / (k + 1))

theorem bary_apply (k : ℕ) (j : Fin k) : bary k j = 1 / (k + 1) :=
  rfl

/-- The faces of the standard simplex avoid the barycentre. -/
theorem stdMap_face_ne (k : ℕ) (i : Fin (k + 2)) (t : SingularChains.Simplex k) :
    stdMap (k + 1) (simplexFace k i t) ≠ bary (k + 1) := by
  intro h
  have hk : (0 : ℝ) < k + 2 := by positivity
  cases i using Fin.cases with
  | zero =>
    have hsum : ∑ j : Fin (k + 1), stdMap (k + 1) (simplexFace k 0 t) j = 1 := by
      simp only [stdMap_apply]
      have h1 := stdSimplex.sum_eq_one (simplexFace k 0 t)
      rw [Fin.sum_univ_succ, simplexFace_apply_self] at h1
      simpa using h1
    rw [h] at hsum
    simp only [bary_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    push_cast at hsum
    field_simp at hsum
    linarith
  | succ l =>
    have hl := congrArg (fun z : E (k + 1) => z l) h
    simp only [stdMap_apply, bary_apply, simplexFace_apply_self] at hl
    push_cast at hl
    have : (0 : ℝ) < 1 / (k + 1 + 1) := by positivity
    linarith

/-- The boundary of the standard simplex lies in the complement of the barycentre. -/
theorem stdBoundary_mem (k : ℕ) :
    ((singularComplex (E (k + 1))).d (k + 1) (k + 1 - 1)).hom
        (simplexChain (E (k + 1)) (k + 1) (stdMap (k + 1))) ∈
      supportedChainSubmodule ({bary (k + 1)}ᶜ : Set (E (k + 1))) (k + 1 - 1) := by
  change ((singularComplex (E (k + 1))).d (k + 1) k).hom _ ∈ supportedChainSubmodule _ k
  rw [boundary_simplex]
  refine Submodule.sum_mem _ fun i _ => ?_
  apply (supportedChainSubmodule _ k).toAddSubgroup.zsmul_mem
  apply simplexChain_mem_supported
  rintro _ ⟨t, rfl⟩
  exact stdMap_face_ne k i t

/-- The class of the standard simplex in the local homology at its barycentre. -/
def stdClass (k : ℕ) : RelativeHomology (E (k + 1)) ({bary (k + 1)}ᶜ) (k + 1) :=
  relativeHomologyClass _ (k + 1) (simplexChain (E (k + 1)) (k + 1) (stdMap (k + 1)))
    (stdBoundary_mem k)

/-! ### Relative classes -/

theorem relativeHomologyClass_congr {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c c' : Chains X n} (hc) (hc') (h : c - c' ∈ supportedChainSubmodule A n) :
    relativeHomologyClass A n c hc = relativeHomologyClass A n c' hc' := by
  unfold relativeHomologyClass
  congr 1
  apply Subtype.ext
  show relativeClass A n c = relativeClass A n c'
  exact (Submodule.Quotient.eq _).mpr h

/-- The connecting map of a pair on the class of a relative cycle: the boundary, lifted to the
subspace. -/
theorem pairConnecting_relativeHomologyClass {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains X (n + 1)) (hc)
    (z : ModuleHomology.Cycle (singularComplex A) n)
    (hz : inducedChain (subtypeInclusion A) n z.1 = ((singularComplex X).d (n + 1) n).hom c) :
    pairConnecting X A n (relativeHomologyClass A (n + 1) c hc) =
      ModuleHomology.cycleClass (singularComplex A) n z :=
  SingularHomology.connectingMap_cycleClass (pairSequence_shortExact A) n
    (relativeCycle A (n + 1) c hc) c rfl z hz

/-- The restriction of the class of a cycle to the local homology at a point. -/
theorem absoluteRestriction_cycleClass {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (z : ModuleHomology.Cycle (singularComplex X) n) :
    absoluteRestriction x n (ModuleHomology.cycleClass _ n z) =
      relativeHomologyClass ({x}ᶜ) n z.1 (by
        rw [ModuleHomology.cycle_condition]
        exact Submodule.zero_mem _) := by
  rw [absoluteRestriction_apply, relativeHomologyEquivOfEmpty_apply,
    relativeProjectionHomologyMap_cycleClass]
  exact restriction_relativeHomologyClass _ n z.1 _

/-! ### The radial retraction -/

/-- The radial retraction `ℝᵏ⁺¹ ∖ b → Sᵏ`, `z ↦ (z - b)/‖z - b‖`. -/
def radial (k : ℕ) (b : E (k + 1)) : C(({b}ᶜ : Set (E (k + 1))), SphereHomology.UnitSphere k) :=
  ⟨fun z => ⟨‖(z : E (k + 1)) - b‖⁻¹ • ((z : E (k + 1)) - b), by
    have hz : (z : E (k + 1)) - b ≠ 0 := sub_ne_zero.mpr z.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun z : ({b}ᶜ : Set (E (k + 1))) => (z : E (k + 1)) - b :=
      continuous_subtype_val.sub continuous_const
    refine (hc.norm.inv₀ fun z => ?_).smul hc
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr z.2)⟩

theorem radial_apply (k : ℕ) (b : E (k + 1)) (z : ({b}ᶜ : Set (E (k + 1)))) :
    (radial k b z : E (k + 1)) = ‖(z : E (k + 1)) - b‖⁻¹ • ((z : E (k + 1)) - b) :=
  rfl

theorem puncturedHomotopyEquiv_invFun (m : ℕ) (b : E (m + 2)) :
    (puncturedHomotopyEquiv m b).invFun = radial (m + 1) b := by
  ext z
  simp [puncturedHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans, puncturedTranslate,
    ConvexComplement.sphereHomotopyEquiv, ConvexComplement.sphereRetraction,
    ConvexComplement.flow_one, radial_apply, div_eq_inv_mul]
  rfl

/-- The radial retraction induces isomorphisms on homology. -/
theorem radial_bijective (m : ℕ) (b : E (m + 2)) (n : ℕ) :
    Function.Bijective (singularHomologyMap (radial (m + 1) b) n) := by
  have h : ⇑(singularHomologyMap (radial (m + 1) b) n) =
      ⇑(SingularHomology.homotopyEquivHomologyEquiv (puncturedHomotopyEquiv m b) n).symm := by
    funext a
    rw [SingularHomology.homotopyEquivHomologyEquiv_symm_apply, ← puncturedHomotopyEquiv_invFun]
    rfl
  rw [h]
  exact LinearEquiv.bijective _

/-! ### Chain maps on classes -/

theorem singularHomologyMap_cycleClass' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (z : ModuleHomology.Cycle (singularComplex X) n) :
    singularHomologyMap f n (ModuleHomology.cycleClass _ n z) =
      ModuleHomology.cycleClass _ n (ModuleHomology.mapCycles (singularChainMap f) n z) :=
  ModuleHomology.homologyMap_cycleClass _ n z

theorem inducedChain_boundary {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : Chains X (n + 1)) :
    inducedChain f n (((singularComplex X).d (n + 1) n).hom c) =
      ((singularComplex Y).d (n + 1) n).hom (inducedChain f (n + 1) c) :=
  (congrArg (fun g : Chains X (n + 1) ⟶ Chains Y n => g.hom c)
    ((singularChainMap f).comm (n + 1) n)).symm

/-! ### The boundary of the standard simplex in the punctured space -/

/-- The `i`-th face of the standard simplex as a simplex of the punctured space. -/
def faceIn (k : ℕ) (i : Fin (k + 2)) :
    C(SingularChains.Simplex k, ({bary (k + 1)}ᶜ : Set (E (k + 1)))) :=
  ⟨fun t => ⟨stdMap (k + 1) (simplexFace k i t), stdMap_face_ne k i t⟩,
    ((stdMap (k + 1)).continuous.comp (simplexFace k i).continuous).subtype_mk _⟩

theorem subtypeInclusion_comp_faceIn (k : ℕ) (i : Fin (k + 2)) :
    (subtypeInclusion _).comp (faceIn k i) = (stdMap (k + 1)).comp (simplexFace k i) :=
  rfl

/-- The boundary of the standard simplex, as a chain of the punctured space. -/
def liftedBoundary (k : ℕ) : Chains ({bary (k + 1)}ᶜ : Set (E (k + 1))) k :=
  ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • simplexChain _ k (faceIn k i)

theorem inducedChain_liftedBoundary (k : ℕ) :
    inducedChain (subtypeInclusion _) k (liftedBoundary k) =
      ((singularComplex (E (k + 1))).d (k + 1) k).hom
        (simplexChain (E (k + 1)) (k + 1) (stdMap (k + 1))) := by
  rw [liftedBoundary, map_sum, boundary_simplex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, inducedChain_simplex, subtypeInclusion_comp_faceIn]

theorem liftedBoundary_cycle (k : ℕ) :
    ((singularComplex ({bary (k + 1)}ᶜ : Set (E (k + 1)))).d k (k - 1)).hom (liftedBoundary k) = 0 := by
  cases k with
  | zero =>
    rw [(singularComplex _).shape 0 (0 - 1) (by simp)]
    rfl
  | succ j =>
    apply subtypeInclusion_chain_injective _ j
    rw [map_zero]
    change inducedChain (subtypeInclusion _) j
      (((singularComplex _).d (j + 1) j).hom (liftedBoundary (j + 1))) = 0
    rw [inducedChain_boundary, inducedChain_liftedBoundary]
    exact congrArg (fun g => ModuleCat.Hom.hom g _) ((singularComplex (E (j + 2))).d_comp_d _ _ _)

/-- The lifted boundary as a cycle. -/
def liftedCycle (k : ℕ) : ModuleHomology.Cycle (singularComplex ({bary (k + 1)}ᶜ : Set (E (k + 1)))) k :=
  ModuleHomology.mkCycle _ k (liftedBoundary k) (liftedBoundary_cycle k)

theorem pairConnecting_stdClass (k : ℕ) :
    pairConnecting (E (k + 1)) ({bary (k + 1)}ᶜ) k (stdClass k) =
      ModuleHomology.cycleClass _ k (liftedCycle k) :=
  pairConnecting_relativeHomologyClass _ k _ _ (liftedCycle k) (inducedChain_liftedBoundary k)

/-! ### The chart of the sphere at the zeroth face -/

theorem sum_bary (n : ℕ) : ∑ j, bary n j = n / (n + 1) := by
  simp only [bary_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The parametrization `y ↦ (1 - Σ yⱼ, y₁, …, yₖ₊₁)` of the hyperplane `Σ zᵢ = 1`. -/
def hyperplaneMap (k : ℕ) (y : E (k + 1)) : E (k + 2) :=
  (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm (Fin.cons (1 - ∑ j, y j) fun j => y j)

theorem hyperplaneMap_zero (k : ℕ) (y : E (k + 1)) : hyperplaneMap k y 0 = 1 - ∑ j, y j :=
  rfl

theorem hyperplaneMap_succ (k : ℕ) (y : E (k + 1)) (j : Fin (k + 1)) :
    hyperplaneMap k y j.succ = y j :=
  rfl

theorem sum_hyperplaneMap (k : ℕ) (y : E (k + 1)) : ∑ j, hyperplaneMap k y j = 1 := by
  rw [Fin.sum_univ_succ, hyperplaneMap_zero]
  simp only [hyperplaneMap_succ]
  ring

theorem continuous_hyperplaneMap (k : ℕ) : Continuous (hyperplaneMap k) := by
  refine (EuclideanSpace.equiv (Fin (k + 2)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  cases i using Fin.cases with
  | zero =>
    exact continuous_const.sub (continuous_finsetSum _ fun j _ =>
      (EuclideanSpace.proj j : E (k + 1) →L[ℝ] ℝ).continuous)
  | succ j => exact (EuclideanSpace.proj j : E (k + 1) →L[ℝ] ℝ).continuous

/-- The coordinates `(z₁, …, zₖ₊₁)`, inverse to `hyperplaneMap` on the hyperplane. -/
def dropFirst (k : ℕ) (z : E (k + 2)) : E (k + 1) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm fun j => z j.succ

theorem dropFirst_hyperplaneMap (k : ℕ) (y : E (k + 1)) : dropFirst k (hyperplaneMap k y) = y :=
  rfl

theorem hyperplaneMap_dropFirst (k : ℕ) (z : E (k + 2)) (hz : ∑ j, z j = 1) :
    hyperplaneMap k (dropFirst k z) = z := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [hyperplaneMap_zero]
    rw [Fin.sum_univ_succ] at hz
    change 1 - ∑ j : Fin (k + 1), z j.succ = z 0
    linarith
  | succ j => rfl

theorem continuous_dropFirst (k : ℕ) : Continuous (dropFirst k) :=
  (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp
    (continuous_pi fun j => (EuclideanSpace.proj j.succ : E (k + 2) →L[ℝ] ℝ).continuous)

theorem hyperplaneMap_ne (k : ℕ) (y : E (k + 1)) : hyperplaneMap k y ≠ bary (k + 2) := by
  intro h
  have h1 := sum_hyperplaneMap k y
  rw [h, sum_bary] at h1
  push_cast at h1
  have : (0 : ℝ) < k + 2 + 1 := by positivity
  field_simp at h1
  linarith

theorem sum_sub_bary (k : ℕ) (y : E (k + 1)) :
    ∑ j, (hyperplaneMap k y - bary (k + 2)) j = 1 / (k + 3) := by
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, sum_hyperplaneMap, sum_bary]
  push_cast
  have : (0 : ℝ) < k + 2 + 1 := by positivity
  field_simp
  ring

/-- The open hemisphere `Σ uᵢ > 0`. -/
def hemisphere (k : ℕ) : Set (SphereHomology.UnitSphere (k + 1)) :=
  {u | 0 < ∑ j, (u : E (k + 2)) j}

theorem isOpen_hemisphere (k : ℕ) : IsOpen (hemisphere k) :=
  isOpen_lt continuous_const (continuous_finsetSum _ fun j _ =>
    (EuclideanSpace.proj j : E (k + 2) →L[ℝ] ℝ).continuous.comp continuous_subtype_val)

/-- The radial projection from the barycentre of the hyperplane `Σ zᵢ = 1`. -/
def chartFun (k : ℕ) (y : E (k + 1)) : SphereHomology.UnitSphere (k + 1) :=
  radial (k + 1) (bary (k + 2)) ⟨hyperplaneMap k y, hyperplaneMap_ne k y⟩

theorem chartFun_val (k : ℕ) (y : E (k + 1)) :
    (chartFun k y : E (k + 2)) = ‖hyperplaneMap k y - bary (k + 2)‖⁻¹ •
      (hyperplaneMap k y - bary (k + 2)) :=
  rfl

theorem chartFun_mem (k : ℕ) (y : E (k + 1)) : chartFun k y ∈ hemisphere k := by
  show 0 < ∑ j, (chartFun k y : E (k + 2)) j
  rw [chartFun_val]
  simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [sum_sub_bary]
  have hne : hyperplaneMap k y - bary (k + 2) ≠ 0 := sub_ne_zero.mpr (hyperplaneMap_ne k y)
  have : 0 < ‖hyperplaneMap k y - bary (k + 2)‖ := norm_pos_iff.mpr hne
  positivity

/-- The inverse of the chart on the hemisphere: `u ↦ b + t u` with `Σ (b + t u)ᵢ = 1`. -/
def chartInvFun (k : ℕ) (u : hemisphere k) : E (k + 1) :=
  dropFirst k (bary (k + 2) + ((1 / (k + 3)) / ∑ j, (u.1 : E (k + 2)) j) • (u.1 : E (k + 2)))

theorem sum_chartInv (k : ℕ) (u : hemisphere k) :
    ∑ j, (bary (k + 2) + ((1 / (k + 3)) / ∑ j, (u.1 : E (k + 2)) j) • (u.1 : E (k + 2))) j = 1 := by
  have hu : (0 : ℝ) < ∑ j, (u.1 : E (k + 2)) j := u.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_bary]
  push_cast
  have : (0 : ℝ) < k + 2 + 1 := by positivity
  field_simp
  ring

/-- **The chart**: radial projection identifies `ℝᵏ⁺¹` with the open hemisphere. -/
def chartHomeo (k : ℕ) : E (k + 1) ≃ₜ hemisphere k where
  toFun y := ⟨chartFun k y, chartFun_mem k y⟩
  invFun := chartInvFun k
  left_inv y := by
    set w := hyperplaneMap k y - bary (k + 2) with hw
    have hne : w ≠ 0 := sub_ne_zero.mpr (hyperplaneMap_ne k y)
    have hρ : 0 < ‖w‖ := norm_pos_iff.mpr hne
    have hsum : ∑ j, (chartFun k y : E (k + 2)) j = ‖w‖⁻¹ * (1 / (k + 3)) := by
      rw [chartFun_val]
      simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [sum_sub_bary]
    show dropFirst k (bary (k + 2) + ((1 / (k + 3)) / ∑ j, (chartFun k y : E (k + 2)) j) •
      (chartFun k y : E (k + 2))) = y
    rw [hsum, chartFun_val, smul_smul]
    have hk : (1 / (k + 3 : ℝ)) ≠ 0 := by positivity
    have : (1 / (k + 3 : ℝ)) / (‖w‖⁻¹ * (1 / (k + 3))) * ‖w‖⁻¹ = 1 := by
      field_simp
    rw [← hw, this, one_smul, hw, add_sub_cancel]
    exact dropFirst_hyperplaneMap k y
  right_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    have hu : (0 : ℝ) < ∑ j, (u.1 : E (k + 2)) j := u.2
    set t : ℝ := (1 / (k + 3)) / ∑ j, (u.1 : E (k + 2)) j with ht
    have htpos : 0 < t := by positivity
    show (chartFun k (chartInvFun k u) : E (k + 2)) = u.1
    rw [chartFun_val, chartInvFun, hyperplaneMap_dropFirst k _ (sum_chartInv k u), ← ht,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos,
      (mem_sphere_zero_iff_norm.mp u.1.2), mul_one, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (radial (k + 1) (bary (k + 2))).continuous.comp
      ((continuous_hyperplaneMap k).subtype_mk _)
  continuous_invFun := by
    have hs : Continuous fun u : hemisphere k => ∑ j, (u.1 : E (k + 2)) j :=
      continuous_finsetSum _ fun j _ =>
        (EuclideanSpace.proj j : E (k + 2) →L[ℝ] ℝ).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)
    have hd : Continuous fun u : hemisphere k => (1 / (k + 3 : ℝ)) / ∑ j, (u.1 : E (k + 2)) j :=
      continuous_const.div hs fun u => u.2.ne'
    have hv : Continuous fun u : hemisphere k => (u.1 : E (k + 2)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_dropFirst k).comp (continuous_const.add (hd.smul hv))

/-! ### The inductive step -/

section Step

variable (k : ℕ)

/-- The point of the sphere over the barycentre of the zeroth face. -/
def facePoint : SphereHomology.UnitSphere (k + 1) := chartFun k (bary (k + 1))

theorem hyperplaneMap_stdMap (t : SingularChains.Simplex (k + 1)) :
    hyperplaneMap k (stdMap (k + 1) t) = stdMap (k + 2) (simplexFace (k + 1) 0 t) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [hyperplaneMap_zero, stdMap_apply]
    simp only [stdMap_apply]
    have h1 := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succ] at h1
    rw [show (Fin.succ (0 : Fin (k + 2))) = (0 : Fin (k + 3)).succAbove 0 from rfl,
      simplexFace_apply_succAbove]
    linarith
  | succ j =>
    rw [hyperplaneMap_succ, stdMap_apply, stdMap_apply,
      show j.succ.succ = (0 : Fin (k + 3)).succAbove j.succ from rfl, simplexFace_apply_succAbove]

/-- The chart composed with the standard simplex is the radially projected zeroth face. -/
theorem chart_comp_stdMap :
    ((subtypeInclusion (hemisphere k)).comp (chartHomeo k : C(E (k + 1), hemisphere k))).comp
        (stdMap (k + 1)) = (radial (k + 1) (bary (k + 2))).comp (faceIn (k + 1) 0) := by
  ext t : 1
  apply Subtype.ext
  show (chartFun k (stdMap (k + 1) t) : E (k + 2)) = ‖stdMap (k + 2) (simplexFace (k + 1) 0 t) - bary (k + 2)‖⁻¹ •
    (stdMap (k + 2) (simplexFace (k + 1) 0 t) - bary (k + 2))
  rw [chartFun_val, hyperplaneMap_stdMap]

/-- The other faces miss the point over the barycentre of the zeroth face. -/
theorem radial_face_ne (l : Fin (k + 2)) (t : SingularChains.Simplex (k + 1)) :
    radial (k + 1) (bary (k + 2)) (faceIn (k + 1) l.succ t) ≠ facePoint k := by
  intro h
  have h' := congrArg (fun u : SphereHomology.UnitSphere (k + 1) => (u : E (k + 2)) l) h
  simp only [radial_apply, facePoint, chartFun_val, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] at h'
  have hx : (stdMap (k + 2) (simplexFace (k + 1) l.succ t) : E (k + 2)) l = 0 := by
    rw [stdMap_apply, simplexFace_apply_self]
  change ‖(stdMap (k + 2) (simplexFace (k + 1) l.succ t) : E (k + 2)) - bary (k + 2)‖⁻¹ *
      ((stdMap (k + 2) (simplexFace (k + 1) l.succ t) : E (k + 2)) l - bary (k + 2) l) = _ at h'
  rw [hx, bary_apply] at h'
  have hc : hyperplaneMap k (bary (k + 1)) l = 1 / (k + 2) := by
    cases l using Fin.cases with
    | zero =>
      rw [hyperplaneMap_zero, sum_bary]
      push_cast
      field_simp
      ring
    | succ j => rw [hyperplaneMap_succ, bary_apply]; push_cast; ring
  rw [hc] at h'
  have hn1 : 0 < ‖(stdMap (k + 2) (simplexFace (k + 1) l.succ t) : E (k + 2)) - bary (k + 2)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (stdMap_face_ne (k + 1) l.succ t))
  have hn2 : 0 < ‖hyperplaneMap k (bary (k + 1)) - bary (k + 2)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hyperplaneMap_ne k _))
  have hl : ‖(stdMap (k + 2) (simplexFace (k + 1) l.succ t) : E (k + 2)) - bary (k + 2)‖⁻¹ *
      (0 - 1 / ((k + 2 : ℕ) + 1)) < 0 := by
    apply mul_neg_of_pos_of_neg (inv_pos.mpr hn1)
    have : (0 : ℝ) < 1 / ((k + 2 : ℕ) + 1) := by positivity
    linarith
  have hr : 0 < ‖hyperplaneMap k (bary (k + 1)) - bary (k + 2)‖⁻¹ *
      (1 / (k + 2) - 1 / ((k + 2 : ℕ) + 1)) := by
    apply mul_pos (inv_pos.mpr hn2)
    push_cast
    rw [sub_pos]
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith


/-- The chart as a map of pairs `(ℝᵏ⁺¹, ℝᵏ⁺¹ ∖ b) → (Sᵏ⁺¹, Sᵏ⁺¹ ∖ q)`. -/
def chartMap : C(E (k + 1), SphereHomology.UnitSphere (k + 1)) :=
  (subtypeInclusion (hemisphere k)).comp (chartHomeo k : C(E (k + 1), hemisphere k))

theorem chartMap_mapsTo :
    Set.MapsTo (chartMap k) ({bary (k + 1)}ᶜ) ({facePoint k}ᶜ) := by
  intro y hy h
  apply hy
  have h' : chartHomeo k y = chartHomeo k (bary (k + 1)) := Subtype.ext h
  exact (chartHomeo k).injective h'

theorem chartMap_bijective (n : ℕ) :
    Function.Bijective (relativeHomologyMap (chartMap k) (chartMap_mapsTo k) n) := by
  have hf := relativeHomologyMap_bijective_of_homeomorph (chartHomeo k)
    (A := ({bary (k + 1)}ᶜ : Set (E (k + 1)))) (B := {chartHomeo k (bary (k + 1))}ᶜ)
    (homeomorph_mem_compl_singleton_iff (chartHomeo k) (bary (k + 1))) n
  have hg := localHomology_subtypeInclusion_bijective (isOpen_hemisphere k)
    (chartHomeo k (bary (k + 1))) n
  have h := relativeHomologyMap_comp (chartHomeo k : C(E (k + 1), hemisphere k))
    (subtypeInclusion (hemisphere k))
    (fun x hx => (homeomorph_mem_compl_singleton_iff (chartHomeo k) (bary (k + 1)) x).mp hx)
    (mapsTo_subtypeInclusion_compl_singleton (chartHomeo k (bary (k + 1)))) (chartMap_mapsTo k) n
  have h' : ⇑(relativeHomologyMap (chartMap k) (chartMap_mapsTo k) n) =
      ⇑(relativeHomologyMap (subtypeInclusion (hemisphere k))
        (mapsTo_subtypeInclusion_compl_singleton (chartHomeo k (bary (k + 1)))) n) ∘
      ⇑(relativeHomologyMap (chartHomeo k : C(E (k + 1), hemisphere k))
        (fun x hx => (homeomorph_mem_compl_singleton_iff (chartHomeo k) (bary (k + 1)) x).mp hx) n) := by
    rw [← LinearMap.coe_comp, h]
    rfl
  rw [h']
  exact hg.comp hf

theorem faceChain_eq :
    simplexChain _ (k + 1) ((radial (k + 1) (bary (k + 2))).comp (faceIn (k + 1) 0)) =
      inducedChain (chartMap k) (k + 1) (simplexChain _ (k + 1) (stdMap (k + 1))) := by
  rw [inducedChain_simplex]
  exact congrArg _ (chart_comp_stdMap k).symm

theorem faceBoundary_mem :
    ((singularComplex (SphereHomology.UnitSphere (k + 1))).d (k + 1) (k + 1 - 1)).hom
        (simplexChain _ (k + 1) ((radial (k + 1) (bary (k + 2))).comp (faceIn (k + 1) 0))) ∈
      supportedChainSubmodule ({facePoint k}ᶜ) (k + 1 - 1) := by
  rw [faceChain_eq]
  change ((singularComplex _).d (k + 1) k).hom _ ∈ _
  rw [← inducedChain_boundary]
  exact inducedChain_mem_supported_of_mapsTo _ (chartMap_mapsTo k) k _ (stdBoundary_mem k)

/-- The local class of the projected zeroth face. -/
def faceClass : RelativeHomology (SphereHomology.UnitSphere (k + 1)) ({facePoint k}ᶜ) (k + 1) :=
  relativeHomologyClass _ (k + 1)
    (simplexChain _ (k + 1) ((radial (k + 1) (bary (k + 2))).comp (faceIn (k + 1) 0)))
    (faceBoundary_mem k)

theorem chartMap_stdClass :
    relativeHomologyMap (chartMap k) (chartMap_mapsTo k) (k + 1) (stdClass k) = faceClass k := by
  rw [stdClass, relativeHomologyMap_relativeHomologyClass]
  exact relativeHomologyClass_congr _ _ (by rw [faceChain_eq, sub_self]; exact Submodule.zero_mem _)

end Step

instance sphere_finrank_fact (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = k + 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

instance sphere_preconnected (k : ℕ) : PreconnectedSpace (SphereHomology.UnitSphere (k + 1)) :=
  isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere (one_lt_rank_euclidean k) 0 1)

theorem restriction_liftedCycle (k : ℕ) :
    absoluteRestriction (facePoint k) (k + 1)
        (singularHomologyMap (radial (k + 1) (bary (k + 2))) (k + 1)
          (ModuleHomology.cycleClass _ (k + 1) (liftedCycle (k + 1)))) = faceClass k := by
  rw [singularHomologyMap_cycleClass', absoluteRestriction_cycleClass]
  apply relativeHomologyClass_congr
  rw [ModuleHomology.mapCycles_val]
  change inducedChain (radial (k + 1) (bary (k + 2))) (k + 1) (liftedBoundary (k + 1)) - _ ∈ _
  rw [liftedBoundary, map_sum, Fin.sum_univ_succ, map_zsmul, inducedChain_simplex, Fin.val_zero,
    pow_zero, one_smul, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_zsmul, inducedChain_simplex]
  apply (supportedChainSubmodule _ (k + 1)).toAddSubgroup.zsmul_mem
  apply simplexChain_mem_supported
  rintro _ ⟨t, rfl⟩
  exact radial_face_ne k l t

/-- The inductive step. -/
theorem span_stdClass_succ (k : ℕ) (ih : Submodule.span ℤ {stdClass k} = ⊤) :
    Submodule.span ℤ {stdClass (k + 1)} = ⊤ := by
  set F := (absoluteRestriction (facePoint k) (k + 1)).comp
    ((singularHomologyMap (radial (k + 1) (bary (k + 2))) (k + 1)).comp
      (pairConnecting (E (k + 2)) ({bary (k + 2)}ᶜ) (k + 1)))
  have h₁ := pairConnecting_injective ({bary (k + 2)}ᶜ : Set (E (k + 2))) (k + 1)
    (SingularHomology.contractible_homology_subsingleton (E (k + 2)) (k + 1 + 1) (by omega))
  have h₂ := (radial_bijective k (bary (k + 2)) (k + 1)).injective
  have h₃ := OrientedManifoldCohomology.absoluteRestriction_injective_all (n := k + 1)
    (M := SphereHomology.UnitSphere (k + 1)) (facePoint k)
  have hF : Function.Injective F := h₃.comp (h₂.comp h₁)
  apply span_eq_top_of_injective (localHomologyEuclideanEquiv k (bary (k + 2))) F hF
  have hval : F (stdClass (k + 1)) = faceClass k := by
    show absoluteRestriction (facePoint k) (k + 1)
      (singularHomologyMap (radial (k + 1) (bary (k + 2))) (k + 1)
        (pairConnecting (E (k + 2)) ({bary (k + 2)}ᶜ) (k + 1) (stdClass (k + 1)))) = _
    rw [pairConnecting_stdClass, restriction_liftedCycle]
  rw [hval, ← chartMap_stdClass]
  exact span_map_equiv (LinearEquiv.ofBijective _ (chartMap_bijective k (k + 1))) _ ih

/-! ### Dimension one -/

section One

/-- The punctured line `ℝ ∖ {1/2}`. -/
abbrev Punctured : Type := ({bary 1}ᶜ : Set (E 1))

/-- The endpoint `1` of the segment. -/
def rightPoint : Punctured := faceIn 0 0 (stdSimplex.vertex 0)

/-- The endpoint `0` of the segment. -/
def leftPoint : Punctured := faceIn 0 1 (stdSimplex.vertex 0)

theorem rightPoint_val : (rightPoint : E 1) 0 = 1 := by
  show stdMap 1 (simplexFace 0 0 (stdSimplex.vertex 0)) 0 = 1
  rw [stdMap_apply, show (Fin.succ (0 : Fin 1)) = (0 : Fin 2).succAbove 0 from rfl,
    simplexFace_apply_succAbove]
  simp

theorem leftPoint_val : (leftPoint : E 1) 0 = 0 := by
  show stdMap 1 (simplexFace 0 1 (stdSimplex.vertex 0)) 0 = 0
  rw [stdMap_apply]
  exact simplexFace_apply_self 0 1 _

theorem faceIn_zero_eq (i : Fin 2) :
    faceIn 0 i = ContinuousMap.const _ (faceIn 0 i (stdSimplex.vertex 0)) := by
  ext t : 1
  exact congrArg (faceIn 0 i) (simplexZero_eq_vertex t)

theorem cycleClass_liftedCycle_zero :
    ModuleHomology.cycleClass _ 0 (liftedCycle 0) =
      SingularHomology.pointClass rightPoint - SingularHomology.pointClass leftPoint := by
  rw [SingularHomology.pointClass, SingularHomology.pointClass, ← map_sub]
  congr 1
  apply Subtype.ext
  show liftedBoundary 0 = _
  rw [liftedBoundary, Fin.sum_univ_two, Submodule.coe_sub, SingularHomology.pointCycle_val,
    SingularHomology.pointCycle_val, faceIn_zero_eq 0, faceIn_zero_eq 1]
  simp [rightPoint, leftPoint, sub_eq_add_neg]

/-- The weight of a degree-zero class at the path component of a point. -/
def componentWeight {X : Type} [TopologicalSpace X] (x : X) :
    SingularHomology X 0 →ₗ[ℤ] ℤ :=
  SingularHomology.homologyDesc (singularComplex X) 0
    ((MorseCancellation.componentChainWeight x).comp (ModuleHomology.Cycle _ 0).subtype)
    (fun b => by exact MorseCancellation.componentChainWeight_boundary x b)

theorem componentWeight_pointClass {X : Type} [TopologicalSpace X] (x y : X) :
    componentWeight x (SingularHomology.pointClass y) = if Joined x y then 1 else 0 :=
  (SingularHomology.homologyDesc_cycleClass _ 0 _ _ _).trans
    (MorseCancellation.componentChainWeight_point x y)

theorem joined_of_lt {z w : Punctured} (hz : 1 / 2 < (z : E 1) 0) (hw : 1 / 2 < (w : E 1) 0) :
    Joined z w := by
  have hW : Convex ℝ {x : E 1 | 1 / 2 < x 0} :=
    (convex_Ioi (1 / 2 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).toLinearMap
  have hJ := (hW.isPathConnected ⟨z, hz⟩).joinedIn z hz w hw
  have hsub : {x : E 1 | 1 / 2 < x 0} ⊆ ({bary 1}ᶜ : Set (E 1)) := by
    intro x hx h
    rw [Set.mem_singleton_iff] at h
    have := congrArg (fun y : E 1 => y 0) h
    simp only [bary_apply] at this
    simp only [Set.mem_ofPred_eq] at hx
    norm_num at this
    linarith
  exact (hJ.mono hsub).joined_subtype

theorem joined_of_gt {z w : Punctured} (hz : (z : E 1) 0 < 1 / 2) (hw : (w : E 1) 0 < 1 / 2) :
    Joined z w := by
  have hW : Convex ℝ {x : E 1 | x 0 < 1 / 2} :=
    (convex_Iio (1 / 2 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).toLinearMap
  have hJ := (hW.isPathConnected ⟨z, hz⟩).joinedIn z hz w hw
  have hsub : {x : E 1 | x 0 < 1 / 2} ⊆ ({bary 1}ᶜ : Set (E 1)) := by
    intro x hx h
    rw [Set.mem_singleton_iff] at h
    have := congrArg (fun y : E 1 => y 0) h
    simp only [bary_apply] at this
    simp only [Set.mem_ofPred_eq] at hx
    norm_num at this
    linarith
  exact (hJ.mono hsub).joined_subtype

theorem not_joined {z w : Punctured} (hz : 1 / 2 < (z : E 1) 0) (hw : (w : E 1) 0 < 1 / 2) :
    ¬ Joined z w := by
  rintro ⟨γ⟩
  have hc : Continuous fun t => ((γ t : Punctured) : E 1) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : E 1 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp γ.continuous)
  obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hc
    (show (1 / 2 : ℝ) ∈ Set.Icc ((γ 1 : E 1) 0) ((γ 0 : E 1) 0) by
      rw [γ.source, γ.target]
      exact ⟨hw.le, hz.le⟩)
  apply (γ t).2
  rw [Set.mem_singleton_iff]
  ext i
  rw [Subsingleton.elim i 0]
  simp only [bary_apply] at *
  rw [ht]
  norm_num

theorem toSpanSingleton_one' {M : Type} [AddCommGroup M] [Module ℤ M] (v : M) :
    LinearMap.toSpanSingleton ℤ M v 1 = v := by
  rw [LinearMap.toSpanSingleton_apply]
  exact (int_smul_eq_zsmul ‹Module ℤ M› 1 v).trans (one_zsmul v)

theorem pointClass_eq_combination (z : Punctured) :
    SingularHomology.pointClass z =
      LinearMap.toSpanSingleton ℤ _
          (SingularHomology.pointClass rightPoint - SingularHomology.pointClass leftPoint)
          (componentWeight rightPoint (SingularHomology.pointClass z)) +
        LinearMap.toSpanSingleton ℤ _ (SingularHomology.pointClass leftPoint)
          (componentWeight ((rightPoint : Punctured) : E 1)
            (subspaceHomologyMap _ 0 (SingularHomology.pointClass z))) := by
  have hr : 1 / 2 < (rightPoint : E 1) 0 := by rw [rightPoint_val]; norm_num
  have hl : (leftPoint : E 1) 0 < 1 / 2 := by rw [leftPoint_val]; norm_num
  rw [subspaceHomologyMap, SingularHomology.singularHomologyMap_pointClass, componentWeight_pointClass,
    componentWeight_pointClass, if_pos (PathConnectedSpace.joined ((rightPoint : Punctured) : E 1) _),
    toSpanSingleton_one']
  rcases lt_or_gt_of_ne (show (z : E 1) 0 ≠ 1 / 2 from fun h => z.2 (by
    rw [Set.mem_singleton_iff]
    ext i
    rw [Subsingleton.elim i 0, h, bary_apply]
    norm_num)) with h | h
  · rw [if_neg (not_joined hr h), map_zero, zero_add]
    exact ((MorseCancellation.pointClass_eq_iff_joined _ _).mpr (joined_of_gt h hl))
  · rw [if_pos (joined_of_lt hr h), toSpanSingleton_one', sub_add_cancel]
    exact ((MorseCancellation.pointClass_eq_iff_joined _ _).mpr (joined_of_lt h hr))

/-- The base case: the segment generates `H₁(ℝ, ℝ ∖ {1/2})`. -/
theorem span_stdClass_zero : Submodule.span ℤ {stdClass 0} = ⊤ := by
  set Θ : SingularHomology Punctured 0 →ₗ[ℤ] SingularHomology Punctured 0 :=
    (LinearMap.toSpanSingleton ℤ _
        (SingularHomology.pointClass rightPoint - SingularHomology.pointClass leftPoint)).comp
        (componentWeight rightPoint) +
      (LinearMap.toSpanSingleton ℤ _ (SingularHomology.pointClass leftPoint)).comp
        ((componentWeight ((rightPoint : Punctured) : E 1)).comp (subspaceHomologyMap _ 0))
  have hΘ : Θ = LinearMap.id := by
    apply MorseCancellation.homologyZero_linearMap_ext
    intro z
    rw [LinearMap.id_apply]
    exact (pointClass_eq_combination z).symm
  rw [eq_top_iff]
  intro x _
  have hinj := pairConnecting_injective ({bary 1}ᶜ : Set (E 1)) 0
    (SingularHomology.contractible_homology_subsingleton (E 1) (0 + 1) (by omega))
  set y := pairConnecting (E 1) ({bary 1}ᶜ) 0 x
  have hy : subspaceHomologyMap _ 0 y = 0 := by
    have : y ∈ LinearMap.range (pairConnecting (E 1) ({bary 1}ᶜ) 0) := ⟨x, rfl⟩
    rw [pair_exact_at_subspace] at this
    exact this
  have hy' : y = LinearMap.toSpanSingleton ℤ _
      (pairConnecting (E 1) ({bary 1}ᶜ) 0 (stdClass 0)) (componentWeight rightPoint y) := by
    have := LinearMap.congr_fun hΘ y
    simp only [Θ, LinearMap.add_apply, LinearMap.comp_apply, hy, map_zero, add_zero,
      LinearMap.id_apply] at this
    rw [pairConnecting_stdClass, cycleClass_liftedCycle_zero]
    exact this.symm
  have hsm : pairConnecting (E 1) ({bary 1}ᶜ) 0
      (LinearMap.toSpanSingleton ℤ _ (stdClass 0) (componentWeight rightPoint y)) = y := by
    conv_rhs => rw [hy']
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, LinearMap.map_smul]
  rw [Submodule.mem_span_singleton]
  exact ⟨componentWeight rightPoint y, hinj hsm⟩

end One

/-- **The standard simplex generates local homology at its barycentre.** -/
theorem span_stdClass (k : ℕ) : Submodule.span ℤ {stdClass k} = ⊤ := by
  induction k with
  | zero => exact span_stdClass_zero
  | succ k ih => exact span_stdClass_succ k ih

/-! ### The identity simplex generates `H_k(Δᵏ, ∂Δᵏ)` -/

section IdentitySimplex

open Set

/-- The boundary `∂Δⁿ` of the standard simplex: the points with a vanishing coordinate. -/
def simplexBoundary (n : ℕ) : Set (Simplex n) := {x | ∃ i : Fin (n + 1), x i = 0}

/-- The faces of the standard simplex lie in its boundary. -/
theorem simplexFace_mem_simplexBoundary (n : ℕ) (i : Fin (n + 2)) (t : Simplex n) :
    simplexFace n i t ∈ simplexBoundary (n + 1) :=
  ⟨i, simplexFace_apply_self n i t⟩

/-- The boundary of the identity simplex lies in `∂Δⁿ⁺²`. -/
theorem identitySimplex_boundary (n : ℕ) :
    ((singularComplex (Simplex (n + 2))).d (n + 2) (n + 1)).hom
        (simplexChain (Simplex (n + 2)) (n + 2) (ContinuousMap.id (Simplex (n + 2)))) ∈
      supportedChainSubmodule (simplexBoundary (n + 2)) (n + 1) := by
  rw [boundary_simplex]
  refine Submodule.sum_mem _ fun i _ => ?_
  apply (supportedChainSubmodule _ (n + 1)).toAddSubgroup.zsmul_mem
  apply simplexChain_mem_supported
  rintro _ ⟨t, rfl⟩
  exact simplexFace_mem_simplexBoundary (n + 1) i t

/-- The class of the identity simplex in `H_{n+2}(Δⁿ⁺², ∂Δⁿ⁺²)`. -/
def identitySimplexClass (n : ℕ) :
    RelativeHomology (Simplex (n + 2)) (simplexBoundary (n + 2)) (n + 2) :=
  relativeHomologyClass (simplexBoundary (n + 2)) (n + 2)
    (simplexChain (Simplex (n + 2)) (n + 2) (ContinuousMap.id (Simplex (n + 2))))
    (identitySimplex_boundary n)

/-- The affine simplex carries `∂Δᵏ` off the barycentre. -/
theorem simplexBoundary_mapsTo_std (n : ℕ) :
    MapsTo (stdMap (n + 2)) (simplexBoundary (n + 2)) ({bary (n + 2)}ᶜ) := by
  rintro x ⟨i, hi⟩ h
  have hk : (0 : ℝ) < n + 2 + 1 := by positivity
  cases i using Fin.cases with
  | zero =>
    have hsum : ∑ j : Fin (n + 2), stdMap (n + 2) x j = 1 := by
      simp only [stdMap_apply]
      have h1 := stdSimplex.sum_eq_one x
      rw [Fin.sum_univ_succ, hi] at h1
      simpa using h1
    rw [show stdMap (n + 2) x = bary (n + 2) from h] at hsum
    simp only [bary_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    push_cast at hsum
    field_simp at hsum
    linarith
  | succ l =>
    have hl := congrArg (fun z : E (n + 2) => z l) (show stdMap (n + 2) x = bary (n + 2) from h)
    simp only [stdMap_apply, bary_apply, hi] at hl
    push_cast at hl
    have : (0 : ℝ) < 1 / (n + 2 + 1) := by positivity
    linarith

theorem identitySimplexClass_to_stdClass (n : ℕ) :
    relativeHomologyMap (stdMap (n + 2)) (simplexBoundary_mapsTo_std n) (n + 2)
        (identitySimplexClass n) = stdClass (n + 1) := by
  rw [identitySimplexClass, relativeHomologyMap_relativeHomologyClass]
  apply relativeHomologyClass_congr
  rw [inducedChain_simplex, ContinuousMap.comp_id, sub_self]
  exact Submodule.zero_mem _

/-! ### The comparison `(Δᵏ, ∂Δᵏ) → (ℝᵏ, ℝᵏ ∖ b)` -/

/-- A map between contractible spaces induces isomorphisms on homology. -/
theorem singularHomologyMap_bijective_of_contractible {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) (k : ℕ) :
    Function.Bijective (singularHomologyMap f k) := by
  let eX : ContinuousMap.HomotopyEquiv X Unit := Classical.choice (ContractibleSpace.hequiv_unit X)
  let eY : ContinuousMap.HomotopyEquiv Y Unit := Classical.choice (ContractibleSpace.hequiv_unit Y)
  have hcomp : eY.toFun.comp f = eX.toFun := by ext
  have h1 : Function.Bijective (singularHomologyMap eX.toFun k) :=
    (SingularHomology.homotopyEquivHomologyEquiv eX k).bijective
  have h2 : Function.Bijective (singularHomologyMap eY.toFun k) :=
    (SingularHomology.homotopyEquivHomologyEquiv eY k).bijective
  rw [← hcomp, SingularHomology.singularHomologyMap_comp, LinearMap.coe_comp] at h1
  exact (Function.Bijective.of_comp_iff' h2 _).mp h1

instance simplex_contractibleSpace (k : ℕ) : ContractibleSpace (Simplex k) :=
  (convex_stdSimplex ℝ (Fin (k + 1))).contractibleSpace
    ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))).2⟩

theorem isClosed_simplexBoundary (k : ℕ) : IsClosed (simplexBoundary k) := by
  have : simplexBoundary k = ⋃ i : Fin (k + 1), {x : Simplex k | x i = 0} := by
    ext x
    simp [simplexBoundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

instance simplexBoundary_compactSpace (k : ℕ) : CompactSpace (simplexBoundary k) :=
  isCompact_iff_compactSpace.mp (isClosed_simplexBoundary k).isCompact

/-- The radial projection of the boundary of the simplex from its barycentre. -/
def boundaryRadial (n : ℕ) : C(simplexBoundary (n + 2), SphereHomology.UnitSphere (n + 1)) :=
  (radial (n + 1) (bary (n + 2))).comp
    (pairRestrict (stdMap (n + 2)) (simplexBoundary_mapsTo_std n))

theorem stdMap_sub_bary_apply (k : ℕ) (x : Simplex k) (j : Fin k) :
    (stdMap k x - bary k) j = x j.succ - 1 / (k + 1) := by
  rw [PiLp.sub_apply, stdMap_apply, bary_apply]

theorem boundaryRadial_apply (n : ℕ) (x : simplexBoundary (n + 2)) :
    (boundaryRadial n x : E (n + 2)) =
      ‖stdMap (n + 2) x - bary (n + 2)‖⁻¹ • (stdMap (n + 2) x - bary (n + 2)) :=
  rfl

/-- Coordinates relative to the barycentre sum to zero. -/
theorem sum_sub_bary_coord (k : ℕ) (x : Simplex k) :
    ∑ i : Fin (k + 1), (x i - 1 / ((k : ℝ) + 1)) = 0 := by
  rw [Finset.sum_sub_distrib, stdSimplex.sum_eq_one x, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Two points of the simplex whose differences from the barycentre are proportional by `s`
in the last `k` coordinates are proportional by `s` in all coordinates. -/
theorem coord_sub_bary_of_succ (k : ℕ) (x x' : Simplex k) (s : ℝ)
    (h : ∀ j : Fin k, x j.succ - 1 / ((k : ℝ) + 1) = s * (x' j.succ - 1 / ((k : ℝ) + 1))) :
    ∀ i : Fin (k + 1), x i - 1 / ((k : ℝ) + 1) = s * (x' i - 1 / ((k : ℝ) + 1)) := by
  have h1 := sum_sub_bary_coord k x
  have h2 := sum_sub_bary_coord k x'
  rw [Fin.sum_univ_succ] at h1 h2
  intro i
  cases i using Fin.cases with
  | zero =>
    have : ∑ j : Fin k, (x j.succ - 1 / ((k : ℝ) + 1)) =
        s * ∑ j : Fin k, (x' j.succ - 1 / ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => h j
    have h3 : s * (x' 0 - 1 / ((k : ℝ) + 1)) +
        s * ∑ j : Fin k, (x' j.succ - 1 / ((k : ℝ) + 1)) = 0 := by
      rw [← mul_add, h2, mul_zero]
    linarith
  | succ j => exact h j

/-- The radial projection of `∂Δᵏ` is injective. -/
theorem boundaryRadial_injective (n : ℕ) : Function.Injective (boundaryRadial n) := by
  intro x x' h
  set c : ℝ := 1 / ((n + 2 : ℕ) + 1) with hc
  have hc0 : 0 < c := by positivity
  set v := stdMap (n + 2) x - bary (n + 2)
  set v' := stdMap (n + 2) x' - bary (n + 2)
  have hv : v ≠ 0 := sub_ne_zero.mpr (simplexBoundary_mapsTo_std n x.2)
  have hv' : v' ≠ 0 := sub_ne_zero.mpr (simplexBoundary_mapsTo_std n x'.2)
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnv' : 0 < ‖v'‖ := norm_pos_iff.mpr hv'
  have h' : ‖v‖⁻¹ • v = ‖v'‖⁻¹ • v' := by
    have := congrArg (fun z : SphereHomology.UnitSphere (n + 1) => (z : E (n + 2))) h
    simpa only [boundaryRadial_apply] using this
  set s := ‖v‖ / ‖v'‖ with hsdef
  have hs : 0 < s := div_pos hnv hnv'
  have hvs : v = s • v' := by
    have := congrArg (fun z => ‖v‖ • z) h'
    simp only [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul] at this
    rw [this, hsdef, div_eq_mul_inv]
  have hj : ∀ j : Fin (n + 2), (x : Simplex (n + 2)) j.succ - c =
      s * ((x' : Simplex (n + 2)) j.succ - c) := by
    intro j
    have := congrArg (fun z : E (n + 2) => z j) hvs
    simp only [v, v', PiLp.smul_apply, smul_eq_mul, stdMap_sub_bary_apply] at this
    exact this
  have hall := coord_sub_bary_of_succ (n + 2) x x' s hj
  obtain ⟨i₀, hi₀⟩ := x.2
  obtain ⟨i₁, hi₁⟩ := x'.2
  have e0 := hall i₀
  have e1 := hall i₁
  rw [hi₀] at e0
  rw [hi₁] at e1
  have hx0 : 0 ≤ (x' : Simplex (n + 2)) i₀ := ((x' : Simplex (n + 2)).2.1 i₀)
  have hx1 : 0 ≤ (x : Simplex (n + 2)) i₁ := ((x : Simplex (n + 2)).2.1 i₁)
  have hs1 : s = 1 := by
    apply le_antisymm
    · nlinarith
    · nlinarith
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have := hall i
  rw [hs1, one_mul] at this
  exact sub_left_injective this

/-- The radial projection of `∂Δᵏ` is surjective: the ray from the barycentre in each
direction leaves the simplex through its boundary. -/
theorem boundaryRadial_surjective (n : ℕ) : Function.Surjective (boundaryRadial n) := by
  intro u
  set c : ℝ := 1 / ((n + 2 : ℕ) + 1) with hc
  have hc0 : 0 < c := by positivity
  let a : Fin (n + 2 + 1) → ℝ := Fin.cons (-(∑ j, (u : E (n + 2)) j)) fun j => (u : E (n + 2)) j
  have ha0 : a 0 = -(∑ j, (u : E (n + 2)) j) := rfl
  have has : ∀ j : Fin (n + 2), a j.succ = (u : E (n + 2)) j := fun j => rfl
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_succ, ha0]
    simp only [has]
    ring
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => -a i) Finset.univ_nonempty
  set m := -a i₀ with hm
  have hm0 : 0 < m := by
    by_contra hle
    push Not at hle
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ a i := fun i hi => by linarith [hi₀ i hi]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    have hu0 : (u : E (n + 2)) = 0 := by
      ext j
      have := hz j.succ (Finset.mem_univ _)
      rw [has] at this
      simp at this
      exact this
    have hu1 : ‖(u : E (n + 2))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [hu0, norm_zero] at hu1
    exact zero_ne_one hu1
  set t := c / m with ht
  have ht0 : 0 < t := div_pos hc0 hm0
  have hnonneg : ∀ i, 0 ≤ c + t * a i := by
    intro i
    have h1 : -a i ≤ m := hi₀ i (Finset.mem_univ _)
    have h2 : t * m = c := by rw [ht]; field_simp
    nlinarith
  have hsum1 : ∑ i, (c + t * a i) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
    push_cast
    field_simp
  let x : Simplex (n + 2) := ⟨fun i => c + t * a i, hnonneg, hsum1⟩
  have hxb : x ∈ simplexBoundary (n + 2) := by
    refine ⟨i₀, ?_⟩
    change c + t * a i₀ = 0
    have h2 : t * m = c := by rw [ht]; field_simp
    rw [hm] at h2
    linarith
  refine ⟨⟨x, hxb⟩, ?_⟩
  have hv : stdMap (n + 2) x - bary (n + 2) = t • (u : E (n + 2)) := by
    ext j
    rw [stdMap_sub_bary_apply, PiLp.smul_apply, smul_eq_mul]
    change c + t * a j.succ - _ = _
    rw [has, hc]
    push_cast
    ring
  have hu1 : ‖(u : E (n + 2))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  apply Subtype.ext
  rw [boundaryRadial_apply]
  change ‖stdMap (n + 2) x - bary (n + 2)‖⁻¹ • (stdMap (n + 2) x - bary (n + 2)) = _
  rw [hv, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos ht0, smul_smul,
    inv_mul_cancel₀ ht0.ne', one_smul]

/-- The radial projection of `∂Δᵏ` is a homeomorphism onto the sphere, hence induces
isomorphisms on homology. -/
theorem boundaryRadial_homology_bijective (n k : ℕ) :
    Function.Bijective (singularHomologyMap (boundaryRadial n) k) := by
  let h := (boundaryRadial n).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨boundaryRadial_injective n, boundaryRadial_surjective n⟩)
  have hh : (h : C(simplexBoundary (n + 2), SphereHomology.UnitSphere (n + 1))) =
      boundaryRadial n := by
    ext
    rfl
  rw [← hh]
  exact (SingularHomology.homeomorphHomologyEquiv h k).bijective

/-- **The comparison `H_{n+2}(Δ, ∂Δ) → H_{n+2}(ℝⁿ⁺², ℝⁿ⁺² ∖ b)` is bijective** (five lemma:
both spaces are contractible, and `∂Δ → ℝⁿ⁺² ∖ b` is a homology isomorphism because its
composite with the radial retraction is a homeomorphism `∂Δ ≅ Sⁿ⁺¹`). -/
theorem simplexLocalComparison_bijective (n : ℕ) :
    Function.Bijective
      (relativeHomologyMap (stdMap (n + 2)) (simplexBoundary_mapsTo_std n) (n + 2)) := by
  refine relativeHomologyMap_bijective_of_bijective _ _
    (fun k => singularHomologyMap_bijective_of_contractible _ k) (fun k => ?_) (n + 2)
  have h := boundaryRadial_homology_bijective n k
  rw [boundaryRadial, SingularHomology.singularHomologyMap_comp, LinearMap.coe_comp] at h
  exact (Function.Bijective.of_comp_iff' (radial_bijective n (bary (n + 2)) k) _).mp h

/-- **The identity simplex generates `H_{n+2}(Δⁿ⁺², ∂Δⁿ⁺²) ≅ ℤ`.** -/
theorem span_identitySimplexClass (n : ℕ) :
    Submodule.span ℤ {identitySimplexClass n} = ⊤ := by
  have h := span_stdClass (n + 1)
  rw [← identitySimplexClass_to_stdClass n] at h
  exact (span_singleton_eq_top_iff_of_linearEquiv
    (LinearEquiv.ofBijective _ (simplexLocalComparison_bijective n)) _).mp h

end IdentitySimplex

end SimplexGenerator

end
