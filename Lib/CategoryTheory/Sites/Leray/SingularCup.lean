/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SingularCechCup
public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The total singular Čech complex and its cup product

For `f : X → Y` and an indexed family `U` of opens of `Y`, the total singular Čech cochains are
the direct sum over all bidegrees `(a, b)` of the full Čech cochains
`C^{a,b}(U) = ∏ C^b(f⁻¹(U_{i₀} ∩ ⋯ ∩ U_{iₐ}); ℤ)`, with the total differential
`D = δ + (-1)^a d`.  The signed Čech–singular cup product extends bilinearly to the total
cochains; `D² = 0`, and on homogeneous elements of total degrees `n` and `m`

`D(u ⋆ v) = Du ⋆ v + (-1)^n u ⋆ Dv`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped DirectSum
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

/-- The total singular Čech cochains: the direct sum over all bidegrees `(a, b)` of the full Čech
`a`-cochains with values in singular `b`-cochains of inverse images. -/
abbrev totalCochains {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : Type :=
  ⨁ ab : ℕ × ℕ, _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1)

/-- The inclusion of the cochains of bidegree `(a, b)` into the total cochains. -/
def totalCochainInclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b : ℕ) : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a) →ₗ[ℤ] totalCochains f U :=
  DirectSum.lof ℤ (ℕ × ℕ) (fun ab : ℕ × ℕ => _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1)) (a, b)

/-- The total differential `D = δ + (-1)^a d` on the total singular Čech cochains. -/
def totalCochainDifferential {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : totalCochains f U →ₗ[ℤ] totalCochains f U :=
  DirectSum.toModule ℤ (ℕ × ℕ) (totalCochains f U) (fun ab =>
    (totalCochainInclusion f U (ab.1 + 1) ab.2).comp
      (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X ab.2) ab.1).toIntLinearMap +
    (-1 : ℤ) ^ ab.1 • (totalCochainInclusion f U ab.1 (ab.2 + 1)).comp
      (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d ab.2 (ab.2 + 1)) ab.1).toIntLinearMap)

/-- The bilinear extension of the signed Čech–singular cup product to the total cochains. -/
def totalCochainCup {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) : totalCochains f U →ₗ[ℤ] totalCochains f U →ₗ[ℤ] totalCochains f U :=
  DirectSum.toModule ℤ (ℕ × ℕ) (totalCochains f U →ₗ[ℤ] totalCochains f U) (fun ab =>
    (DirectSum.toModule ℤ (ℕ × ℕ) (_root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (ab.2)) (ab.1) →ₗ[ℤ] totalCochains f U) (fun cd =>
      ((cechCup f U ab.1 ab.2 cd.1 cd.2).compr₂
        (totalCochainInclusion f U (ab.1 + cd.1) (ab.2 + cd.2))).flip)).flip)

/-- On homogeneous components the total cup product is the signed cup product. -/
theorem totalCochainCup_components {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (a b c d : ℕ)
    (u : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b)) (a)) (v : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (d)) (c)) :
    totalCochainCup f U (totalCochainInclusion f U a b u) (totalCochainInclusion f U c d v) =
    totalCochainInclusion f U (a + c) (b + d) (cechCup f U a b c d u v) := by
  simp only [totalCochainCup, totalCochainInclusion, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.compr₂_apply]

/-- The total differential on a homogeneous component. -/
private theorem totalCochainDifferential_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) (a b : ℕ)
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a) :
    totalCochainDifferential f U (totalCochainInclusion f U a b x) =
      totalCochainInclusion f U (a + 1) b
          (_root_.TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X b) a x) +
        (-1 : ℤ) ^ a • totalCochainInclusion f U a (b + 1)
          (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
            ((singularPresheafComplex f).d b (b + 1)) a x) := by
  simp only [totalCochainDifferential, totalCochainInclusion, DirectSum.toModule_lof]
  rfl

/-- Inclusions in equal bidegrees agree after transport. -/
private theorem totalCochainInclusion_cast {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (H : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a =
      _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b') a')
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a) :
    totalCochainInclusion f U a' b' (cast H x) = totalCochainInclusion f U a b x := by
  subst ha hb
  rfl

/-- The square of the total differential vanishes. -/
theorem totalCochainDifferential_square {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (z : totalCochains f U) :
    totalCochainDifferential f U (totalCochainDifferential f U z) = 0 := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]
  | of ab x =>
    obtain ⟨a, b⟩ := ab
    change totalCochainDifferential f U (totalCochainDifferential f U
      (totalCochainInclusion f U a b x)) = 0
    rw [totalCochainDifferential_inclusion, map_add, map_zsmul, totalCochainDifferential_inclusion,
      totalCochainDifferential_inclusion]
    have e1 := TopologicalSpace.OpenCover.FullCech.differential_differential U
      ((singularPresheafComplex f).X b) a x
    have e2 : _root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (b + 1) (b + 1 + 1)) a
          (_root_.TopologicalSpace.OpenCover.FullCech.coefficientMap U
            ((singularPresheafComplex f).d b (b + 1)) a x) = 0 := by
      rw [← TopologicalSpace.OpenCover.FullCech.coefficientMap_comp, HomologicalComplex.d_comp_d,
        TopologicalSpace.OpenCover.FullCech.coefficientMap_zero]
    have e3 := TopologicalSpace.OpenCover.FullCech.coefficientMap_differential U
      ((singularPresheafComplex f).d b (b + 1)) a x
    rw [e1, e3, e2, map_zero, map_zero, smul_zero, add_zero, zero_add, pow_succ, mul_neg_one,
      neg_smul, neg_add_cancel]

/-- The Leibniz rule of the total cup product on bihomogeneous elements. -/
private theorem totalCochainCup_leibniz_inclusion {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type}
    (U : ι → Opens Y) (a b c d : ℕ)
    (x : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (y : _root_.TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c) :
    totalCochainDifferential f U (totalCochainCup f U (totalCochainInclusion f U a b x)
        (totalCochainInclusion f U c d y)) =
      totalCochainCup f U (totalCochainDifferential f U (totalCochainInclusion f U a b x))
          (totalCochainInclusion f U c d y) +
        (-1 : ℤ) ^ (a + b) • totalCochainCup f U (totalCochainInclusion f U a b x)
          (totalCochainDifferential f U (totalCochainInclusion f U c d y)) := by
  rw [totalCochainCup_components, totalCochainDifferential_inclusion,
    totalCochainDifferential_inclusion, totalCochainDifferential_inclusion, map_add, map_zsmul,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul, totalCochainCup_components,
    totalCochainCup_components, totalCochainCup_components, totalCochainCup_components,
    cechCup_horizontal_differential, map_add, map_zsmul,
    totalCochainInclusion_cast f U (show a + 1 + c = a + c + 1 by omega) rfl,
    totalCochainInclusion_cast f U (show a + (c + 1) = a + c + 1 by omega) rfl,
    ← map_zsmul (totalCochainInclusion f U (a + c) (b + d + 1)) ((-1 : ℤ) ^ (a + c)),
    cechCup_vertical_differential, map_add, map_zsmul, map_zsmul,
    totalCochainInclusion_cast f U rfl (show b + 1 + d = b + d + 1 by omega),
    totalCochainInclusion_cast f U rfl (show b + (d + 1) = b + d + 1 by omega),
    smul_add, smul_smul, ← pow_add]
  abel

set_option linter.unusedVariables false in
/-- The Leibniz rule of the total cup product on homogeneous elements: for `u` of total degree
`n`, `D(u ⋆ v) = Du ⋆ v + (-1)^n u ⋆ Dv`. -/
theorem totalCochainCup_leibniz {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (n m : ℕ) (u v : totalCochains f U)
    (hu : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≠ n → u ab = 0)
    (hv : ∀ ab : ℕ × ℕ, ab.1 + ab.2 ≠ m → v ab = 0) :
    totalCochainDifferential f U (totalCochainCup f U u v) =
      totalCochainCup f U (totalCochainDifferential f U u) v +
      (-1 : ℤ) ^ n • totalCochainCup f U u (totalCochainDifferential f U v) := by
  classical
  rw [← DirectSum.sum_support_of u, ← DirectSum.sum_support_of v]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p hp => ?_
  have hpn : p.1 + p.2 = n := by
    by_contra h
    exact (DFinsupp.mem_support_iff.1 hp) (hu p h)
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  subst hpn
  exact totalCochainCup_leibniz_inclusion f U a b c d (u (a, b)) (v (c, d))

end CategoryTheory.Sheaf.Leray.SingularComparison
