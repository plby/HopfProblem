/- leanprover/lean4:v4.33.0  mathlib v4.33.0 -/
/-
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

This file is a formalization of the claim that the six-sphere admits a complex
manifold structure compatible with its standard topology.

The mathematical content is drawn from "A compact complex threefold fibred by
tori over the projective line, and the six-sphere" (https://alpo.ge/s6.pdf),
originally shared by Levent Alpöge on X:
https://x.com/__alpoge__/status/2091639597193368014

The majority of the Lean code in this formalization is written by Codex.

The statement of the final result is adapted from the Formal Conjectures
formalization of MathOverflow question 1973:
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Mathoverflow/1973.lean

Parts of the complex-analysis development, including the Riemann mapping
theorem, Hurwitz's theorem, analytic factorization, normal-family arguments,
and unit-disc automorphisms, were adapted from Yury Kudryashov's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/33505
Source commit: d43061d911b1aeae0788591da437a3b115098962
Upstream files:
  Mathlib/Analysis/Complex/RiemannMapping.lean
  Mathlib/Analysis/Complex/UnitDisc/Shift.lean

Additional preliminary Riemann-mapping lemmas were adapted from
Mathlib/Analysis/Complex/RiemannMapping.lean in Mathlib v4.33.0:
https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/Analysis/Complex/RiemannMapping.lean

Parts of the topology development, including simple connectedness of spheres,
the path-factorization portion of the van Kampen development, and associated
compatibility lemmas, were adapted from Sebastian Kumar's Mathlib work:
https://github.com/leanprover-community/mathlib4/pull/28246
Source commit: 037ad801e1e5a5b7aa1750957c07f7769812effc
Upstream files:
  Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnectedSphere.lean
  Mathlib/AlgebraicTopology/FundamentalGroupoid/VanKampen.lean
  Mathlib/Topology/Path.lean
  Mathlib/Logic/Equiv/PartialEquiv.lean

The reused upstream materials were released under the Apache License,
Version 2.0. They were modified, reorganized, and adapted for this
formalization; some results were also strengthened. Their copyright
and author notices are retained below.

Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Authors: Yury Kudryashov

Copyright (c) 2026 Sebastian Kumar. All rights reserved.
Authors: Sebastian Kumar

Copyright 2025 The Formal Conjectures Authors.
-/

/-
Move-only extraction from HopfProblem Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809.
Original source lines 237525--248758; see PROVENANCE.md.
-/

import Shared.Proof.LibShims
import Hopf.Recognition
import Lib.Geometry.Manifold.Morse.Recognition.OrderedCancellation.MiddleIndexBlocks
import Lib.Geometry.Manifold.Morse.Recognition.SurgeryCollapse.MiddleFamilies
import Lib.Geometry.Manifold.Morse.Recognition.SurgeryCollapse.MiddlePresentation
import Hopf.Proof.LCP.IntegralHomology
import Lib.Geometry.Manifold.Morse.Handle
import Lib.Geometry.Manifold.Flow.Compact
import Lib.Geometry.Manifold.RegularLevel
import Lib.Geometry.Manifold.Morse.HandleAttachment
import Lib.Analysis.ODE.SmoothFlow
import Lib.Geometry.Manifold.WhitneyEmbedding
import Lib.Geometry.Manifold.VectorBundle.ProjectionBundle
import Lib.Geometry.Manifold.Transversality.Basic
import Mathlib
import Lib.Topology.Homotopy.HandleRetraction
import Lib.Algebra.Homology.MayerVietorisShortExact
import Lib.AlgebraicTopology.SingularHomology.Chains
import Lib.AlgebraicTopology.SingularHomology.ModuleHomology
import Lib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Lib.AlgebraicTopology.SingularHomology.LocalDegree
import Lib.AlgebraicTopology.SingularHomology.LinearSphereAction
import Lib.Topology.Homotopy.LoopSubdivision
import Lib.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedSphere
import Lib.Geometry.Manifold.Whitney.BigonModel
import Lib.Geometry.Manifold.Morse.Recognition.MinimalSystem
import Lib.Topology.Homotopy.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sphere
import Lib.AlgebraicTopology.SingularHomology.Suspension
import Lib.AlgebraicTopology.SingularHomology.Sum
import Lib.AlgebraicTopology.SingularHomology.CircleProduct
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.AlgebraicTopology.SingularHomology.Coproduct
import Lib.AlgebraicTopology.SingularHomology.LocalContributions
import Lib.Topology.OnePointCollapse
import Lib.AlgebraicTopology.SingularHomology.Naturality
import Lib.Geometry.Manifold.Morse.SublevelSets
import Lib.Geometry.Manifold.Morse.Index
import Lib.Geometry.Manifold.Morse.RearrangementTheorem
import Lib.Geometry.Manifold.Morse.Birth
import Lib.AlgebraicTopology.SingularHomology.CrossInsert
import Lib.AlgebraicTopology.Hurewicz.SimplexCube
import Lib.AlgebraicTopology.Hurewicz.HomotopyExtension
import Lib.AlgebraicTopology.Hurewicz.CubeTriangulation
import Lib.AlgebraicTopology.Hurewicz.CubeGluing
import Lib.AlgebraicTopology.Hurewicz.Degree
import Lib.AlgebraicTopology.Hurewicz.HopfDegree
import Lib.AlgebraicTopology.FundamentalGroup.SimplyConnectedCover
import Lib.AlgebraicTopology.FundamentalGroup.TwoSimplyConnectedCover
import Lib.AlgebraicTopology.FundamentalGroup.VanKampen.Surjectivity
import Lib.Topology.Homeomorph.DiskCube
import Lib.Topology.Homotopy.BasedDiskLifting
import Lib.Topology.Homotopy.RelativeDiskLifting
import Lib.LinearAlgebra.SquareZero
import Lib.Topology.MappingTorus.Basic
import Lib.Topology.Covering.Quotient
import Lib.Topology.Homotopy.SublevelRetraction
import Lib.AlgebraicTopology.SingularHomology.PathClass
import Lib.AlgebraicTopology.SingularHomology.Torus
import Lib.Topology.Homotopy.LocalCollapse
import Lib.Topology.Covering.InvariantSubset
import Lib.AlgebraicTopology.SingularHomology.Pontryagin
import Lib.LinearAlgebra.ExteriorPower.MinorCoordinates
import Lib.Topology.Algebra.FreeActionLocus
import Lib.Geometry.Manifold.Quotient.LocalOrbit
import Lib.Geometry.Manifold.Quotient.Atlas
import Lib.Geometry.Manifold.Instances.RiemannSphere
import Lib.Analysis.Complex.Cousin
import Lib.Analysis.Complex.SquareRoot
import Lib.Analysis.Complex.Mobius
import Lib.Analysis.Complex.SchwarzReflection
import Lib.Analysis.Complex.RiemannMapping.Steps
import Lib.Geometry.Manifold.Complex.Biholomorph
import Lib.Topology.Covering.DiagonalQuotient
import Lib.GroupTheory.Abelianization.SemidirectProduct
import Lib.Topology.MappingTorus.HomologyCover
import Lib.GroupTheory.SplitExtension
import Lib.Topology.FiberBundle.TwoOpenTransition
import S6.TwoExceptionalGluing
import S6Shortcuts
import Lib.AlgebraicTopology.Hurewicz.Straightening
import Lib.Topology.Homotopy.CellAttachment
import Lib.AlgebraicTopology.Hurewicz.CubeSphere
import Lib.AlgebraicTopology.Hurewicz.Naturality
import Shared.Proof.AlgebraicTopology.Hurewicz.SphereGenerator
import Lib.Topology.Homotopy.CellFilling
import Shared.Proof.Recognition.SixSphere
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Lib.Topology.Homotopy.CylinderHEP
import Lib.Geometry.Manifold.Morse.CellStructure
import Lib.Geometry.Manifold.Morse.Reeb
import Lib.LinearAlgebra.Matrix.TransvectionReduction
import Lib.Algebra.Module.IntegerPresentation

/-! Proof-specific part of `Hopf.Recognition` (split by lean-agent-ide `split_module`); the stock part that is
still to be moved into `Lib/` stays in `Hopf/Recognition.lean`. Declarations, names and namespaces are unchanged. -/

set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane

universe u v

noncomputable section

local infixr:80 " ≫ₚ " => Path.trans

local notation:100 f " ∣[" k "] " a:100 => SlashAction.map k a f

theorem SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton
    (x : SpecialPeriods.Threefold.Space) : Subsingleton (π_ 3 SpecialPeriods.Threefold.Space x) :=
  by
  have := SpecialPeriods.Threefold.space_simplyConnected
  have := SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton x
  have := ThreefoldHomology.ThirdDegree.homologyThree_subsingleton
  exact (ThirdHurewicz.hurewiczPi3Equiv x).injective.subsingleton

theorem SpecialPeriods.Threefold.HomotopyFour.piFour_subsingleton
    (x : SpecialPeriods.Threefold.Space) : Subsingleton (π_ 4 SpecialPeriods.Threefold.Space x) :=
  by
  have := SpecialPeriods.Threefold.space_simplyConnected
  have := SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton x
  have := SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton x
  have := ThreefoldHomology.FourthDegree.homologyFour_subsingleton
  exact (FourthHurewicz.hurewiczPi4Equiv x).injective.subsingleton

theorem SpecialPeriods.Threefold.HomotopyFive.piFive_subsingleton
    (x : SpecialPeriods.Threefold.Space) : Subsingleton (π_ 5 SpecialPeriods.Threefold.Space x) :=
  by
  have := SpecialPeriods.Threefold.space_simplyConnected
  have := SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton x
  have := SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton x
  have := SpecialPeriods.Threefold.HomotopyFour.piFour_subsingleton x
  have := ThreefoldHomology.FifthDegree.homologyFive_subsingleton
  exact (FifthHurewicz.hurewiczPi5Equiv x).injective.subsingleton


def SpecialPeriods.Threefold.HomotopySix.hurewiczEquiv (x : SpecialPeriods.Threefold.Space) :
    Additive (π_ 6 SpecialPeriods.Threefold.Space x) ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space 6 := by
  letI := SpecialPeriods.Threefold.space_simplyConnected
  letI := SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton x
  letI := SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton x
  letI := SpecialPeriods.Threefold.HomotopyFour.piFour_subsingleton x
  letI := SpecialPeriods.Threefold.HomotopyFive.piFive_subsingleton x
  exact SixthHurewicz.hurewiczLinearEquiv x

@[simp]
theorem SpecialPeriods.Threefold.HomotopySix.hurewiczEquiv_mk (x : SpecialPeriods.Threefold.Space)
    (p : GenLoop (Fin 6) SpecialPeriods.Threefold.Space x) :
    hurewiczEquiv x (Additive.ofMul (⟦p⟧ : π_ 6 SpecialPeriods.Threefold.Space x)) =
      SixthHurewicz.cubeHomologyClass p :=
  rfl

def SpecialPeriods.Threefold.HomotopySix.piSixEquiv (x : SpecialPeriods.Threefold.Space) :
    Additive (π_ 6 SpecialPeriods.Threefold.Space x) ≃ₗ[ℤ] ℤ :=
  (hurewiczEquiv x).trans ThreefoldHomology.TopDegree.homologySixEquiv

def SpecialPeriods.Threefold.HomotopySix.generator (x : SpecialPeriods.Threefold.Space) :
    Additive (π_ 6 SpecialPeriods.Threefold.Space x) :=
  (hurewiczEquiv x).symm ThreefoldHomology.TopDegree.topClass

@[simp]
theorem SpecialPeriods.Threefold.HomotopySix.hurewiczEquiv_generator
    (x : SpecialPeriods.Threefold.Space) :
    hurewiczEquiv x (generator x) = ThreefoldHomology.TopDegree.topClass :=
  (hurewiczEquiv x).apply_symm_apply _

theorem SpecialPeriods.Threefold.HomotopySix.exists_cube_topClass
    (x : SpecialPeriods.Threefold.Space) :
    ∃ p : GenLoop (Fin 6) SpecialPeriods.Threefold.Space x,
      SixthHurewicz.cubeHomologyClass p = ThreefoldHomology.TopDegree.topClass := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul (generator x))
  have hclass : Additive.ofMul (⟦p⟧ : π_ 6 SpecialPeriods.Threefold.Space x) = generator x :=
    congrArg Additive.ofMul hp
  exact
    ⟨p,
      (hurewiczEquiv_mk x p).symm.trans
        ((congrArg (hurewiczEquiv x) hclass).trans (hurewiczEquiv_generator x))⟩

def SpecialPeriods.Threefold.HomotopySix.generatingCube (x : SpecialPeriods.Threefold.Space) :
    GenLoop (Fin 6) SpecialPeriods.Threefold.Space x :=
  Classical.choose (exists_cube_topClass x)

@[simp]
theorem SpecialPeriods.Threefold.HomotopySix.generatingCube_homologyClass
    (x : SpecialPeriods.Threefold.Space) :
    SixthHurewicz.cubeHomologyClass (generatingCube x) = ThreefoldHomology.TopDegree.topClass :=
  Classical.choose_spec (exists_cube_topClass x)

def SixSphereHomology.homologyZeroEquiv :
    SingularMayerVietoris.SingularHomology MetricSixSphere 0 ≃ₗ[ℤ] ℤ :=
  SphereHomology.unitSphereHomologyZeroEquiv 5

def SixSphereHomology.homologySixEquiv :
    SingularMayerVietoris.SingularHomology MetricSixSphere 6 ≃ₗ[ℤ] ℤ :=
  SphereHomology.unitSphereHomologyTopEquiv 5

theorem SixSphereHomology.homology_subsingleton (k : ℕ) (hk : k ≠ 0) (hk6 : k ≠ 6) :
    Subsingleton (SingularMayerVietoris.SingularHomology MetricSixSphere k) :=
  SphereHomology.unitSphere_homology_subsingleton 5 k hk hk6

theorem SpecialPeriods.Threefold.HomologySphere.homology_subsingleton (n : ℕ) (hn0 : n ≠ 0)
    (hn6 : n ≠ 6) :
    Subsingleton (SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space n) := by
  by_cases hn : 6 < n
  · exact ThreefoldHomology.Finiteness.homology_subsingleton_of_lt hn
  have hn' : n ≤ 6 := Nat.le_of_not_gt hn
  interval_cases n
  · exact (hn0 rfl).elim
  · exact SpecialPeriods.Threefold.LowDegrees.singularH1_subsingleton
  · exact ThreefoldHomology.SecondDegree.homologyTwo_subsingleton
  · exact ThreefoldHomology.ThirdDegree.homologyThree_subsingleton
  · exact ThreefoldHomology.FourthDegree.homologyFour_subsingleton
  · exact ThreefoldHomology.FifthDegree.homologyFive_subsingleton
  · exact (hn6 rfl).elim

def SpecialPeriods.Threefold.HomologySphere.homologyZeroEquivSixSphere :
    SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space 0 ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology MetricSixSphere 0 :=
  SpecialPeriods.Threefold.LowDegrees.singularH0Equiv.trans
    SixSphereHomology.homologyZeroEquiv.symm

def SpecialPeriods.Threefold.HomologySphere.homologySixEquivSixSphere :
    SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space 6 ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology MetricSixSphere 6 :=
  ThreefoldHomology.TopDegree.homologySixEquiv.trans SixSphereHomology.homologySixEquiv.symm

theorem SpecialPeriods.Threefold.SphereHomologyMap.six_surjective_of_topClass_preimage
    (f : C(MetricSixSphere, SpecialPeriods.Threefold.Space))
    (a : SingularMayerVietoris.SingularHomology MetricSixSphere 6)
    (ha :
      SingularMayerVietoris.singularHomologyMap f 6 a = ThreefoldHomology.TopDegree.topClass) :
    Function.Surjective (SingularMayerVietoris.singularHomologyMap f 6) := by
  intro b
  refine ⟨ThreefoldHomology.TopDegree.homologySixEquiv b • a, ?_⟩
  rw [map_zsmul, ha]
  exact (ThreefoldHomology.TopDegree.eq_smul_topClass b).symm

theorem SpecialPeriods.Threefold.SphereHomologyMap.six_bijective_of_topClass_preimage
    (f : C(MetricSixSphere, SpecialPeriods.Threefold.Space))
    (a : SingularMayerVietoris.SingularHomology MetricSixSphere 6)
    (ha :
      SingularMayerVietoris.singularHomologyMap f 6 a = ThreefoldHomology.TopDegree.topClass) :
    Function.Bijective (SingularMayerVietoris.singularHomologyMap f 6) := by
  let :
    IsNoetherian ℤ (SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space 6) :=
    isNoetherian_of_injective ThreefoldHomology.TopDegree.homologySixEquiv.toLinearMap
      ThreefoldHomology.TopDegree.homologySixEquiv.injective
  have hsurj := six_surjective_of_topClass_preimage f a ha
  refine ⟨?_, hsurj⟩
  exact
    IsNoetherian.injective_of_surjective_of_injective
      SpecialPeriods.Threefold.HomologySphere.homologySixEquivSixSphere.symm.toLinearMap
      (SingularMayerVietoris.singularHomologyMap f 6)
      SpecialPeriods.Threefold.HomologySphere.homologySixEquivSixSphere.symm.injective hsurj

theorem SpecialPeriods.Threefold.SphereHomologyMap.homologyMap_bijective_of_topClass_preimage
    (f : C(MetricSixSphere, SpecialPeriods.Threefold.Space))
    (a : SingularMayerVietoris.SingularHomology MetricSixSphere 6)
    (ha : SingularMayerVietoris.singularHomologyMap f 6 a = ThreefoldHomology.TopDegree.topClass)
    (n : ℕ) : Function.Bijective (SingularMayerVietoris.singularHomologyMap f n) := by
  by_cases hn0 : n = 0
  · subst n
    let := SpecialPeriods.Threefold.space_pathConnected
    exact SphereHomology.singularHomologyMap_zero_bijective f
  by_cases hn6 : n = 6
  · subst n
    exact six_bijective_of_topClass_preimage f a ha
  let := SpecialPeriods.Threefold.HomologySphere.homology_subsingleton n hn0 hn6
  let := SixSphereHomology.homology_subsingleton n hn0 hn6
  exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩

def SpecialPeriods.Threefold.SphereHomologyMap.homologyEquivOfTopClassPreimage
    (f : C(MetricSixSphere, SpecialPeriods.Threefold.Space))
    (a : SingularMayerVietoris.SingularHomology MetricSixSphere 6)
    (ha : SingularMayerVietoris.singularHomologyMap f 6 a = ThreefoldHomology.TopDegree.topClass)
    (n : ℕ) :
    SingularMayerVietoris.SingularHomology MetricSixSphere n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space n :=
  LinearEquiv.ofBijective (SingularMayerVietoris.singularHomologyMap f n)
    (homologyMap_bijective_of_topClass_preimage f a ha n)


def SpecialPeriods.Threefold.SphereHomologyEquivalence.sourceCubeClass :
    SingularMayerVietoris.SingularHomology MetricSixSphere 6 :=
  SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop

def SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap
    (x : SpecialPeriods.Threefold.Space) : C(MetricSixSphere, SpecialPeriods.Threefold.Space) :=
  SixSphereCube.factorMap (SpecialPeriods.Threefold.HomotopySix.generatingCube x)

@[simp]
theorem SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap_sourceCubeClass
    (x : SpecialPeriods.Threefold.Space) :
    SingularMayerVietoris.singularHomologyMap (sphereMap x) 6 sourceCubeClass =
      ThreefoldHomology.TopDegree.topClass :=
  (SixSphereCube.factor_cubeHomologyClass
        (SpecialPeriods.Threefold.HomotopySix.generatingCube x)).trans
    (SpecialPeriods.Threefold.HomotopySix.generatingCube_homologyClass x)

theorem SpecialPeriods.Threefold.SphereHomologyEquivalence.homologyMap_bijective
    (x : SpecialPeriods.Threefold.Space) (n : ℕ) :
    Function.Bijective (SingularMayerVietoris.singularHomologyMap (sphereMap x) n) :=
  SpecialPeriods.Threefold.SphereHomologyMap.homologyMap_bijective_of_topClass_preimage
    (sphereMap x) sourceCubeClass (sphereMap_sourceCubeClass x) n

def SpecialPeriods.Threefold.SphereHomologyEquivalence.homologyEquiv
    (x : SpecialPeriods.Threefold.Space) (n : ℕ) :
    SingularMayerVietoris.SingularHomology MetricSixSphere n ≃ₗ[ℤ]
      SingularMayerVietoris.SingularHomology SpecialPeriods.Threefold.Space n :=
  SpecialPeriods.Threefold.SphereHomologyMap.homologyEquivOfTopClassPreimage (sphereMap x)
    sourceCubeClass (sphereMap_sourceCubeClass x) n

theorem sphereMap_piSix_bijective (x : SpecialPeriods.Threefold.Space) :
    Function.Bijective
      (SixthHurewicz.homotopyMap (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
        SixSphereCube.sphereBasePoint) := by
  let := SpecialPeriods.Threefold.space_simplyConnected
  apply SixthHurewicz.homotopyMap_bijective_of_homologyMap_bijective
    (fun k hk hk6 y => ?_)
    (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
    (SpecialPeriods.Threefold.SphereHomologyEquivalence.homologyMap_bijective x 6)
  interval_cases k
  · exact SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton y
  · exact SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton y
  · exact SpecialPeriods.Threefold.HomotopyFour.piFour_subsingleton y
  · exact SpecialPeriods.Threefold.HomotopyFive.piFive_subsingleton y

theorem BasedDiskLifting.exists_based_disk_lift {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (x : SpecialPeriods.Threefold.Space)
    (L : V ≃L[ℝ] (Fin 6 → ℝ))
    (u : C(DiskCylinder.Disk (E := V), SpecialPeriods.Threefold.Space))
    (hu :
      ∀ z : DiskCylinder.Disk (E := V),
        ‖(z : V)‖ = 1 →
          u z =
            SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x
              SixSphereCube.sphereBasePoint) :
    ∃ v : C(DiskCylinder.Disk (E := V), SixSphereCube.StandardSphere),
      (∀ z : DiskCylinder.Disk (E := V),
          ‖(z : V)‖ = 1 → v z = SixSphereCube.sphereBasePoint) ∧
        ((SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x).comp v).HomotopicRel u
          {z : DiskCylinder.Disk (E := V) | ‖(z : V)‖ = 1} := by
  exact BasedDiskLifting.exists_based_disk_lift_of_surjective
    (n := 6) (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
    SixSphereCube.sphereBasePoint (sphereMap_piSix_bijective x).2 L u hu

theorem Sphere.pi_subsingleton {n : ℕ} (hn : 0 < n) (hn6 : n < 6)
    (x : SixSphereCube.StandardSphere) : Subsingleton (π_ n SixSphereCube.StandardSphere x) := by
  have hn5 : n ≤ 5 := by omega
  interval_cases n
  · exact (HomotopyGroup.pi1EquivFundamentalGroup).injective.subsingleton
  · exact piTwo_subsingleton x
  · exact piThree_subsingleton x
  · exact piFour_subsingleton x
  · exact piFive_subsingleton x

theorem Sphere.boundary_homotopic_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V ≤ 6)
    (u : C(DiskCylinder.Sphere (E := V), SixSphereCube.StandardSphere))
    (x : SixSphereCube.StandardSphere) : u.Homotopic (ContinuousMap.const _ x) :=
  boundary_homotopic_const_of_pi (fun _ hn hn6 => pi_subsingleton hn hn6) hd u x

theorem Sphere.exists_boundary_extension {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V ≤ 6)
    (u : C(DiskCylinder.Sphere (E := V), SixSphereCube.StandardSphere))
    (x : SixSphereCube.StandardSphere) :
    ∃ v : C(DiskCylinder.Disk (E := V), SixSphereCube.StandardSphere),
      (∀ s, v (DiskCylinder.boundaryToDisk s) = u s) ∧ v ⟨0, by simp⟩ = x :=
  exists_boundary_extension_of_pi (fun _ hn hn6 => pi_subsingleton hn hn6) hd u x

theorem LowCellLifting.relativeDiskLifting_five {Y : Type} [TopologicalSpace Y]
    [PathConnectedSpace Y] (F : C(SixSphereCube.StandardSphere, Y))
    (hpi : ∀ n, 0 < n → n < 6 → ∀ y : Y, Subsingleton (π_ n Y y)) :
    FiniteCells.RelativeDiskLifting F 5 := by
  exact LowCellLifting.relativeDiskLifting_of_pi_vanishing
    F SixSphereCube.sphereBasePoint
    (fun k hk hkd => Sphere.pi_subsingleton hk (by omega)) hpi

attribute [local instance] SpecialPeriods.Threefold.space_simplyConnected in
theorem LowCellLifting.threefold_pi_subsingleton {n : ℕ} (hn : 0 < n) (hn6 : n < 6)
    (x : SpecialPeriods.Threefold.Space) : Subsingleton (π_ n SpecialPeriods.Threefold.Space x) :=
  by
  have hn5 : n ≤ 5 := by omega
  interval_cases n
  · exact (HomotopyGroup.pi1EquivFundamentalGroup).injective.subsingleton
  · exact SpecialPeriods.Threefold.HomotopyTwo.piTwo_subsingleton x
  · exact SpecialPeriods.Threefold.HomotopyThree.piThree_subsingleton x
  · exact SpecialPeriods.Threefold.HomotopyFour.piFour_subsingleton x
  · exact SpecialPeriods.Threefold.HomotopyFive.piFive_subsingleton x

attribute [local instance] SpecialPeriods.Threefold.space_simplyConnected in
theorem LowCellLifting.sphereMap_relativeDiskLifting_five
    (x : SpecialPeriods.Threefold.Space) :
    FiniteCells.RelativeDiskLifting
      (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x) 5 :=
  relativeDiskLifting_five _ (fun _ hn hn6 => threefold_pi_subsingleton hn hn6)

theorem TopCellLifting.exists_top_disk_lift {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (x : SpecialPeriods.Threefold.Space)
    (L : V ≃L[ℝ] (Fin 6 → ℝ)) (hd : Module.finrank ℝ V ≤ 6)
    (a : C(DiskCylinder.Sphere (E := V), SixSphereCube.StandardSphere))
    (u : C(DiskCylinder.Disk (E := V), SpecialPeriods.Threefold.Space))
    (H : C((unitInterval) × DiskCylinder.Sphere (E := V), SpecialPeriods.Threefold.Space))
    (h0 : ∀ s, H (0, s) = SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x (a s))
    (h1 : ∀ s, H (1, s) = u (DiskCylinder.boundaryToDisk s)) :
    ∃ (v : C(DiskCylinder.Disk (E := V), SixSphereCube.StandardSphere)) (G :
      C((unitInterval) × DiskCylinder.Disk (E := V), SpecialPeriods.Threefold.Space)),
      (∀ s, v (DiskCylinder.boundaryToDisk s) = a s) ∧
        (∀ z, G (0, z) = SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x (v z)) ∧
          (∀ z, G (1, z) = u z) ∧ ∀ t s, G (t, DiskCylinder.boundaryToDisk s) = H (t, s) :=
  by
  exact TopCellLifting.exists_disk_lift_of_boundary_nullhomotopic
    (n := 6) (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
    SixSphereCube.sphereBasePoint (sphereMap_piSix_bijective x).2 L a
    (Sphere.boundary_homotopic_const hd a SixSphereCube.sphereBasePoint) u H h0 h1

theorem TopCellLifting.sphereMap_relativeDiskLifting_six
    (x : SpecialPeriods.Threefold.Space) :
    FiniteCells.RelativeDiskLifting
      (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x) 6 := by
  letI := SpecialPeriods.Threefold.space_simplyConnected
  exact TopCellLifting.relativeDiskLifting_of_pi_vanishing_of_surjective
    (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
    SixSphereCube.sphereBasePoint
    (fun k hk hkn => Sphere.pi_subsingleton hk hkn)
    (fun k hk hkn => LowCellLifting.threefold_pi_subsingleton hk hkn)
    (sphereMap_piSix_bijective x).2

attribute [local instance] SpecialPeriods.Threefold.chartedSpace
    SpecialPeriods.Threefold.space_compact SpecialPeriods.Threefold.space_t2Space
    SpecialPeriods.Threefold.space_isSmoothRealManifold in
theorem Threefold.finite_homotopy_cells :
    FiniteCells.Built 6 SpecialPeriods.Threefold.Space := by
  simpa only [SpecialPeriods.Threefold.real_dimension] using
    (MorseCells.built_of_compact_smooth_manifold (E := ℂ × ComplexPlane₂) (M :=
      SpecialPeriods.Threefold.Space))

theorem exists_right_homotopy_inverse (x : SpecialPeriods.Threefold.Space) :
    ∃ g : C(SpecialPeriods.Threefold.Space, SixSphereCube.StandardSphere),
      ((SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x).comp g).Homotopic
        (ContinuousMap.id SpecialPeriods.Threefold.Space) :=
  FiniteCells.mapsLift_of_built (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)
    (TopCellLifting.sphereMap_relativeDiskLifting_six x) Threefold.finite_homotopy_cells
    (ContinuousMap.id SpecialPeriods.Threefold.Space)


theorem Sphere.based_homotopicRel_id_of_topClass
    (g : C(SixSphereCube.StandardSphere, SixSphereCube.StandardSphere))
    (hg : g SixSphereCube.sphereBasePoint = SixSphereCube.sphereBasePoint)
    (hd :
      SingularMayerVietoris.singularHomologyMap g 6
          (SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) =
        SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) :
    g.HomotopicRel (ContinuousMap.id SixSphereCube.StandardSphere)
      { SixSphereCube.sphereBasePoint } := by
  let := piTwo_subsingleton SixSphereCube.sphereBasePoint
  let := piThree_subsingleton SixSphereCube.sphereBasePoint
  let := piFour_subsingleton SixSphereCube.sphereBasePoint
  let := piFive_subsingleton SixSphereCube.sphereBasePoint
  apply
    sphere_homotopicRel_of_topClass_eq g (ContinuousMap.id SixSphereCube.StandardSphere) hg
      rfl
  simpa only [PeriodTorusHigherHomology.singularHomologyMap_id, LinearMap.id_apply] using hd


theorem right_inverse_is_left_inverse (x : SpecialPeriods.Threefold.Space)
    (g : C(SpecialPeriods.Threefold.Space, SixSphereCube.StandardSphere))
    (hfg :
      ((SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x).comp g).Homotopic
        (ContinuousMap.id SpecialPeriods.Threefold.Space)) :
    (g.comp (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x)).Homotopic
      (ContinuousMap.id SixSphereCube.StandardSphere) :=
  HigherHurewicz.right_inverse_is_left_inverse
    (SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x) g
    (SpecialPeriods.Threefold.SphereHomologyEquivalence.homologyMap_bijective x 6).1 hfg

def sphereHomotopyEquiv (x : SpecialPeriods.Threefold.Space) :
    SixSphereCube.StandardSphere ≃ₕ SpecialPeriods.Threefold.Space := by
  let g := Classical.choose (exists_right_homotopy_inverse x)
  have hfg := Classical.choose_spec (exists_right_homotopy_inverse x)
  exact
    { toFun := SpecialPeriods.Threefold.SphereHomologyEquivalence.sphereMap x
      invFun := g
      left_inv := right_inverse_is_left_inverse x g hfg
      right_inv := hfg }

def threefoldHomotopyEquiv :
    SpecialPeriods.Threefold.Space ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 :=
  (sphereHomotopyEquiv (Classical.choice SpecialPeriods.Threefold.space_nonempty)).symm

end
