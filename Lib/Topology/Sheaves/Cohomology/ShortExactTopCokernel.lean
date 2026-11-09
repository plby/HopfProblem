/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoefficients
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Homotopy.Lifting
public import Lib.Topology.Sheaves.Cohomology.SurfacePairing
public import Lib.Topology.Sheaves.FiniteClosedPushforward.Cohomology
public import Lib.Topology.Sheaves.Cohomology.ShortExactAcyclicQuotient
public import Lib.Topology.Sheaves.Cohomology.MayerVietorisVanishing
public import Lib.Topology.Sheaves.SingularCochainSheaf.Pullback.FiniteClosedPositive
public import Lib.AlgebraicTopology.SingularCochains.Vanishing
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The top cokernel of a short exact sequence of sheaves

For a short exact sequence `S : 0 → S₁ → S₂ → S₃ → 0` of sheaves of abelian groups, the
connecting map `δ : Hⁿ(S₃) → Hⁿ⁺¹(S₁)` sends an Ext class `x` to `x` composed with the extension
class of `S`.  If `H²(S₃) = 0`, exactness of the long exact sequence at `H²(S₁)` and at `H²(S₂)`
identifies `H²(S₁) / im(δ₁)` with `H²(S₂)`, sending `[z]` to the image of `z` under the first
arrow.  A morphism of short exact sequences commutes with `δ` and with this equivalence.

The higher-degree version `cokernelEquiv` is stated for every degree `n + 1` with vanishing
`Hⁿ⁺¹(S₃)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace CategoryTheory.Abelian
open scoped ContinuousMap Topology Matrix TensorProduct ZeroObject DirectSum

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace TopCat.Sheaf.OrientedSurface

section ExtAlgebra

variable {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]

private theorem ext_boundary_natural {P : C} {S T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) {n : ℕ} (x : Ext.{0} P S.X₃ n) :
    (x.comp (Ext.mk₀ f.τ₃) (add_zero n)).comp hT.extClass rfl =
      (x.comp hS.extClass rfl).comp (Ext.mk₀ f.τ₁) (add_zero (n + 1)) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    ShortComplex.ShortExact.extClass_naturality hS hT f]

private theorem ext_boundary_comp_f {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (x : Ext.{0} P S.X₃ n) :
    (x.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp, Ext.comp_zero]

/-- Exactness of the long exact sequence at the subobject term, in degree `n + 1`. -/
theorem ext_exact_one {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (z : Ext.{0} P S.X₁ (n + 1)) (hz : z.comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0) :
    ∃ x : Ext.{0} P S.X₃ n, x.comp hS.extClass rfl = z :=
  Ext.covariant_sequence_exact₁ P hS z hz rfl

/-- Exactness of the long exact sequence at the middle term. -/
theorem ext_exact_two {P : C} {S : ShortComplex C} (hS : S.ShortExact) {n : ℕ}
    (y : Ext.{0} P S.X₂ n) (hy : y.comp (Ext.mk₀ S.g) (add_zero n) = 0) :
    ∃ x : Ext.{0} P S.X₁ n, x.comp (Ext.mk₀ S.f) (add_zero n) = y :=
  Ext.covariant_sequence_exact₂ P hS y hy

end ExtAlgebra

/-- The connecting map `Hⁿ(S₃) → Hⁿ⁺¹(S₁)` of a short exact sequence of sheaves: composition with
the extension class. -/
def cohomologyBoundary {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ) :
    CategoryTheory.Sheaf.H.{0} S.X₃ n →+ CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1) :=
  hS.extClass.postcomp _ rfl

/-- The connecting map is composition with the extension class. -/
theorem cohomologyBoundary_apply {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ)
    (x : CategoryTheory.Sheaf.H.{0} S.X₃ n) :
    cohomologyBoundary hS n x = x.comp hS.extClass rfl :=
  rfl

/-- The connecting map is natural for morphisms of short exact sequences. -/
theorem cohomologyBoundary_natural {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) (n : ℕ)
    (x : CategoryTheory.Sheaf.H.{0} S.X₃ n) :
    cohomologyBoundary hT n (CategoryTheory.Sheaf.H.map f.τ₃ n x) =
      CategoryTheory.Sheaf.H.map f.τ₁ (n + 1) (cohomologyBoundary hS n x) := by
  exact @ext_boundary_natural (TopCat.Sheaf AddCommGrpCat.{0} X) _ _
        (IsGrothendieckAbelian.hasExt _) _ _ _ hS hT f n x

/-- Cohomology maps compose. -/
theorem cohomologyMap_comp {X : TopCat.{0}} {F G K : TopCat.Sheaf AddCommGrpCat.{0} X}
    (f : F ⟶ G) (g : G ⟶ K) (n : ℕ) (x : CategoryTheory.Sheaf.H.{0} F n) :
    CategoryTheory.Sheaf.H.map (f ≫ g) n x =
      CategoryTheory.Sheaf.H.map g n (CategoryTheory.Sheaf.H.map f n x) :=
  CategoryTheory.Sheaf.H.map_comp_apply f g x

/-- The first arrow kills the image of the connecting map, and exactness says its kernel is
exactly that image. -/
theorem cohomologyBoundary_range_eq_ker {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ) :
    (cohomologyBoundary hS n).range = (CategoryTheory.Sheaf.H.map S.f (n + 1)).ker := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact @ext_boundary_comp_f (TopCat.Sheaf AddCommGrpCat.{0} X) _ _
        (IsGrothendieckAbelian.hasExt _) _ _ hS n x
  · intro hz
    change z.comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 at hz
    obtain ⟨x, hx⟩ := @ext_exact_one (TopCat.Sheaf AddCommGrpCat.{0} X) _ _
        (IsGrothendieckAbelian.hasExt _) _ _ hS n z hz
    exact ⟨x, hx⟩

/-- The second arrow is onto in degree `n` when `Hⁿ(S₃)` vanishes. -/
theorem cohomologyMap_f_surjective {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ)
    (h : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ n)) :
    Function.Surjective (CategoryTheory.Sheaf.H.map S.f n) := by
  intro y
  obtain ⟨x, hx⟩ := @ext_exact_two (TopCat.Sheaf AddCommGrpCat.{0} X) _ _
        (IsGrothendieckAbelian.hasExt _) _ _ hS n y (@Subsingleton.elim _ h _ _)
  exact ⟨x, hx⟩

/-- In any degree `n + 1` with `Hⁿ⁺¹(S₃) = 0`, the first arrow induces
`Hⁿ⁺¹(S₁) / im(δₙ) ≃ Hⁿ⁺¹(S₂)`. -/
def cokernelEquiv {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ)
    (h : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ (n + 1))) :
    (CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1) ⧸ (cohomologyBoundary hS n).range) ≃+
      CategoryTheory.Sheaf.H.{0} S.X₂ (n + 1) :=
  (QuotientAddGroup.quotientAddEquivOfEq (cohomologyBoundary_range_eq_ker hS n)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (cohomologyMap_f_surjective hS (n + 1) h))

/-- The cokernel equivalence sends a class to the image of a representative. -/
theorem cokernelEquiv_mk {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact) (n : ℕ)
    (h : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ (n + 1)))
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1)) :
    cokernelEquiv hS n h (QuotientAddGroup.mk z) = CategoryTheory.Sheaf.H.map S.f (n + 1) z :=
  rfl

/-- The top cokernel equivalence `H²(S₁) / im(δ₁) ≃ H²(S₂)` when `H²(S₃) = 0`. -/
def topCokernelEquiv {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact)
    (h₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ 2)) :
    (CategoryTheory.Sheaf.H.{0} S.X₁ 2 ⧸ (cohomologyBoundary hS 1).range) ≃+
      CategoryTheory.Sheaf.H.{0} S.X₂ 2 :=
  cokernelEquiv hS 1 h₂

/-- The top cokernel equivalence sends `[z]` to the image of `z` under the first arrow. -/
theorem topCokernelEquiv_mk {X : TopCat.{0}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)} (hS : S.ShortExact)
    (h₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ 2))
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ 2) :
    topCokernelEquiv hS h₂ (QuotientAddGroup.mk z) = CategoryTheory.Sheaf.H.map S.f 2 z :=
  cokernelEquiv_mk hS 1 h₂ z

/-- A morphism of short exact sequences maps the cokernels of the connecting maps in degree
`n + 1`. -/
def cokernelMap {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) (n : ℕ) :
    (CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1) ⧸ (cohomologyBoundary hS n).range) →+
      (CategoryTheory.Sheaf.H.{0} T.X₁ (n + 1) ⧸ (cohomologyBoundary hT n).range) :=
  QuotientAddGroup.map _ _ (CategoryTheory.Sheaf.H.map f.τ₁ (n + 1)) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨CategoryTheory.Sheaf.H.map f.τ₃ n x, cohomologyBoundary_natural hS hT f n x⟩)

/-- The induced map of top cokernels: degree two. -/
def topCokernelMap {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    (CategoryTheory.Sheaf.H.{0} S.X₁ 2 ⧸ (cohomologyBoundary hS 1).range) →+
      (CategoryTheory.Sheaf.H.{0} T.X₁ 2 ⧸ (cohomologyBoundary hT 1).range) :=
  cokernelMap hS hT f 1

/-- The induced map of top cokernels is induced by the first component. -/
theorem topCokernelMap_mk {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T)
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ 2) :
    topCokernelMap hS hT f (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (CategoryTheory.Sheaf.H.map f.τ₁ 2 z) :=
  rfl

/-- The cokernel equivalence is natural for morphisms of short exact sequences. -/
theorem cokernelEquiv_natural {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) (n : ℕ)
    (hS₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ (n + 1)))
    (hT₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} T.X₃ (n + 1)))
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ (n + 1) ⧸ (cohomologyBoundary hS n).range) :
    cokernelEquiv hT n hT₂ (cokernelMap hS hT f n z) =
      CategoryTheory.Sheaf.H.map f.τ₂ (n + 1) (cokernelEquiv hS n hS₂ z) := by
  induction z using QuotientAddGroup.induction_on with
  | H z =>
    change CategoryTheory.Sheaf.H.map T.f (n + 1) (CategoryTheory.Sheaf.H.map f.τ₁ (n + 1) z) =
      CategoryTheory.Sheaf.H.map f.τ₂ (n + 1) (CategoryTheory.Sheaf.H.map S.f (n + 1) z)
    rw [← cohomologyMap_comp, ← cohomologyMap_comp]
    exact congrArg (fun φ => CategoryTheory.Sheaf.H.map φ (n + 1) z) f.comm₁₂

/-- The top cokernel equivalence is natural for morphisms of short exact sequences. -/
theorem topCokernelEquiv_natural {X : TopCat.{0}}
    {S T : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}
    (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T)
    (hS₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} S.X₃ 2))
    (hT₂ : Subsingleton (CategoryTheory.Sheaf.H.{0} T.X₃ 2))
    (z : CategoryTheory.Sheaf.H.{0} S.X₁ 2 ⧸ (cohomologyBoundary hS 1).range) :
    topCokernelEquiv hT hT₂ (topCokernelMap hS hT f z) =
      CategoryTheory.Sheaf.H.map f.τ₂ 2 (topCokernelEquiv hS hS₂ z) :=
  cokernelEquiv_natural hS hT f 1 hS₂ hT₂ z

end TopCat.Sheaf.OrientedSurface
