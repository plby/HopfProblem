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
import Hopf.LCP.IntegralHomology
import Lib.Geometry.Manifold.Morse.Recognition.OrderedCancellation.MiddleIndexBlocks
import Lib.Geometry.Manifold.Morse.Recognition.SurgeryCollapse.BeltIntersections
import Lib.Geometry.Manifold.Morse.Recognition.SurgeryCollapse.MiddleFamilies
import Lib.Geometry.Manifold.Morse.Recognition.SurgeryCollapse.MiddlePresentation
import Lib.Geometry.Manifold.Morse.Handle
import Lib.Geometry.Manifold.Flow.Compact
import Lib.Geometry.Manifold.RegularLevel
import Lib.Geometry.Manifold.Morse.HandleAttachment
import Lib.Analysis.ODE.SmoothFlow
import Lib.Geometry.Manifold.WhitneyEmbedding
import Lib.Geometry.Manifold.VectorBundle.ProjectionBundle
import Lib.Geometry.Manifold.Transversality.Basic
import Lib.Geometry.Manifold.Morse.Recognition.Rearrangement.MiddleLevel
import Mathlib
import Lib.Combinatorics.IndexDisorder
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
import Lib.Topology.Homotopy.CellFilling
import Lib.Geometry.Manifold.ChartedSpace.Transport
import Lib.Topology.Homotopy.CylinderHEP
import Lib.Geometry.Manifold.Morse.CellStructure
import Lib.Geometry.Manifold.Morse.Reeb
import Lib.LinearAlgebra.Matrix.TransvectionReduction
import Lib.Algebra.Module.IntegerPresentation
import Hopf.Proof.AlgebraicTopology.Hurewicz.DegreeSix
import Lib.AlgebraicTopology.SingularHomology.LocalContributionsNaturality
import Lib.Geometry.Manifold.Morse.CutTransport
import Lib.Geometry.Manifold.Morse.Recognition.BeltCancellation
import Lib.Geometry.Manifold.Morse.Recognition.CutTransport
import Lib.Geometry.Manifold.Morse.Recognition.MiddleBlocks

set_option maxSynthPendingDepth 3

open Set Function Filter Manifold Topology

open scoped BigOperators CategoryTheory Complex.UnitDisc ComplexConjugate ContDiff ContinuousMap
  Convolution ENNReal EuclideanSpace Fin.NatCast InnerProductSpace Interval Matrix MatrixGroups
  Modular NNReal Pointwise RealInnerProductSpace TensorProduct UniformConvergence Uniformity
  UpperHalfPlane

universe u v

noncomputable section


abbrev SixSphereCube.CubeInterior :=
  CubeInteriorN 6

theorem SixSphereCube.isClosed_cubeBoundary : IsClosed (Cube.boundary (Fin 6)) :=
  isClosed_cubeBoundaryN 6

abbrev SixSphereCube.cubeInteriorHomeomorph : CubeInterior ≃ₜ EuclideanSpace ℝ (Fin 6) :=
  cubeInteriorEuclideanHomeomorph 6

@[simp]
theorem SixSphereCube.zero_mem_cubeBoundary :
    (0 : Fin 6 → (unitInterval)) ∈ Cube.boundary (Fin 6) :=
  ⟨0, Or.inl rfl⟩

theorem SixSphereCube.cubeBoundary_nonempty : (Cube.boundary (Fin 6)).Nonempty :=
  ⟨0, zero_mem_cubeBoundary⟩

def SixSphereCube.cubeInteriorSphereHomeomorph : OnePoint CubeInterior ≃ₜ StandardSphere :=
  SphereCube.compactification 6

@[simp]
theorem SixSphereCube.cubeInteriorSphereHomeomorph_infty :
    cubeInteriorSphereHomeomorph (OnePoint.infty) = sphereBasePoint :=
  rfl

def SixSphereCube.cubeSphereMap : C(Fin 6 → (unitInterval), StandardSphere) :=
  SphereCube.quotient 6

@[simp]
theorem SixSphereCube.cubeSphereMap_apply (u : Fin 6 → (unitInterval)) :
    cubeSphereMap u = cubeInteriorSphereHomeomorph (collapse (Cube.boundary (Fin 6)) u) :=
  rfl

theorem SixSphereCube.cubeSphereMap_boundary (u : Fin 6 → (unitInterval))
    (hu : u ∈ Cube.boundary (Fin 6)) : cubeSphereMap u = sphereBasePoint :=
  SphereCube.quotient_boundary 6 u hu

theorem SixSphereCube.cubeSphereMap_eq_iff (u v : Fin 6 → (unitInterval)) :
    cubeSphereMap u = cubeSphereMap v ↔
      u = v ∨ u ∈ Cube.boundary (Fin 6) ∧ v ∈ Cube.boundary (Fin 6) :=
  SphereCube.quotient_eq_iff 6 u v

theorem SixSphereCube.cubeSphereMap_surjective : Function.Surjective cubeSphereMap :=
  SphereCube.quotient_surjective (by decide)

def SixSphereCube.cubeSphereLoop : GenLoop (Fin 6) StandardSphere sphereBasePoint :=
  SphereCube.quotientLoop 6

@[simp]
theorem SixSphereCube.cubeSphereLoop_val : cubeSphereLoop.val = cubeSphereMap :=
  rfl

def SixSphereCube.factorMap {X : Type*} [TopologicalSpace X] {x : X} (p : GenLoop (Fin 6) X x) :
    C(StandardSphere, X) :=
  SphereCube.factorMap (by decide) p

@[simp]
theorem SixSphereCube.factorMap_cubeSphereMap {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) (u : Fin 6 → (unitInterval)) :
    factorMap p (cubeSphereMap u) = p u :=
  SphereCube.factorMap_quotient (by decide) p u

@[simp]
theorem SixSphereCube.factorMap_comp_cubeSphereMap {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) : (factorMap p).comp cubeSphereMap = p.val :=
  SphereCube.factorMap_comp_quotient (by decide) p

theorem SixSphereCube.factorMap_unique {X : Type*} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) (f : C(StandardSphere, X)) (hf : f.comp cubeSphereMap = p.val) :
    f = factorMap p :=
  SphereCube.factorMap_unique (by decide) p f hf


theorem SixSphereCube.factor_cubeChain {X : Type} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) :
    FirstHurewicz.inducedChain (factorMap p) 6 (SixthHurewicz.cubeChain cubeSphereLoop) =
      SixthHurewicz.cubeChain p := by
  calc
    _ =
        FirstHurewicz.inducedChain ((factorMap p).comp cubeSphereMap) 6
          SixthHurewicz.fundamentalCubeChain := by
      rw [SixthHurewicz.cubeChain_eq_induced, cubeSphereLoop_val, FirstHurewicz.inducedChain_comp,
        LinearMap.comp_apply]
    _ = _ := by rw [factorMap_comp_cubeSphereMap, SixthHurewicz.cubeChain_eq_induced]

theorem SixSphereCube.factor_cubeCycle {X : Type} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) :
    SingularMayerVietoris.ModuleHomology.mapCycles (FirstHurewicz.singularChainMap (factorMap p))
        6 (SixthHurewicz.cubeCycle cubeSphereLoop) =
      SixthHurewicz.cubeCycle p := by
  apply Subtype.ext
  rw [SingularMayerVietoris.ModuleHomology.mapCycles_val, SixthHurewicz.cubeCycle_val,
    SixthHurewicz.cubeCycle_val]
  exact factor_cubeChain p

theorem SixSphereCube.factor_cubeHomologyClass {X : Type} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 6) X x) :
    SingularMayerVietoris.singularHomologyMap (factorMap p) 6
        (SixthHurewicz.cubeHomologyClass cubeSphereLoop) =
      SixthHurewicz.cubeHomologyClass p := by
  change
    (HomologicalComplex.homologyMap (FirstHurewicz.singularChainMap (factorMap p)) 6).hom
        (SingularMayerVietoris.ModuleHomology.cycleClass
          (FirstHurewicz.singularComplex StandardSphere) 6
          (SixthHurewicz.cubeCycle cubeSphereLoop)) =
      _
  rw [SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass, factor_cubeCycle]
  rfl


def cylinderQuotient :
    C((unitInterval) × (Fin 6 → (unitInterval)), (unitInterval) × SixSphereCube.StandardSphere) :=
  (ContinuousMap.id (unitInterval)).prodMap SixSphereCube.cubeSphereMap

theorem cylinderQuotient_surjective : Function.Surjective cylinderQuotient := by
  rintro ⟨t, z⟩
  obtain ⟨u, rfl⟩ := SixSphereCube.cubeSphereMap_surjective z
  exact ⟨(t, u), rfl⟩

theorem cylinderQuotient_isQuotientMap : Topology.IsQuotientMap cylinderQuotient :=
  .of_surjective_continuous cylinderQuotient_surjective cylinderQuotient.continuous

theorem cubeHomotopy_constant_on_cylinderFibres {X : Type*} [TopologicalSpace X] {x : X}
    {p q : GenLoop (Fin 6) X x} (H : p.val.HomotopyRel q.val (Cube.boundary (Fin 6)))
    (a b : (unitInterval) × (Fin 6 → (unitInterval)))
    (h : cylinderQuotient a = cylinderQuotient b) : H a = H b := by
  rcases a with ⟨t, u⟩
  rcases b with ⟨s, v⟩
  have ht : t = s := congrArg Prod.fst h
  subst s
  have huv : SixSphereCube.cubeSphereMap u = SixSphereCube.cubeSphereMap v := congrArg Prod.snd h
  rcases (SixSphereCube.cubeSphereMap_eq_iff u v).mp huv with rfl | ⟨hu, hv⟩
  · rfl
  · exact
      ((H.eq_fst t hu).trans (p.property u hu)).trans
        ((H.eq_fst t hv).trans (p.property v hv)).symm

def cubeHomotopyLift {X : Type*} [TopologicalSpace X] {x : X} {p q : GenLoop (Fin 6) X x}
    (H : p.val.HomotopyRel q.val (Cube.boundary (Fin 6))) :
    C((unitInterval) × SixSphereCube.StandardSphere, X) :=
  cylinderQuotient_isQuotientMap.lift H.toHomotopy.toContinuousMap
    (cubeHomotopy_constant_on_cylinderFibres H)

@[simp]
theorem cubeHomotopyLift_apply {X : Type*} [TopologicalSpace X] {x : X}
    {p q : GenLoop (Fin 6) X x} (H : p.val.HomotopyRel q.val (Cube.boundary (Fin 6)))
    (t : (unitInterval)) (u : Fin 6 → (unitInterval)) :
    cubeHomotopyLift H (t, SixSphereCube.cubeSphereMap u) = H (t, u) :=
  ContinuousMap.congr_fun
    (cylinderQuotient_isQuotientMap.lift_comp H.toHomotopy.toContinuousMap
      (cubeHomotopy_constant_on_cylinderFibres H))
    (t, u)

def factorHomotopy {X : Type*} [TopologicalSpace X] {x : X} {p q : GenLoop (Fin 6) X x}
    (H : p.val.HomotopyRel q.val (Cube.boundary (Fin 6))) :
    (SixSphereCube.factorMap p).HomotopyRel (SixSphereCube.factorMap q)
      { SixSphereCube.sphereBasePoint } :=
  HigherHurewicz.factorMap_homotopyRel (by decide) H

theorem factorMap_homotopicRel {X : Type*} [TopologicalSpace X] {x : X}
    {p q : GenLoop (Fin 6) X x} (h : GenLoop.Homotopic p q) :
    (SixSphereCube.factorMap p).HomotopicRel (SixSphereCube.factorMap q)
      { SixSphereCube.sphereBasePoint } := by
  obtain ⟨H⟩ := h
  exact ⟨factorHomotopy H⟩

theorem SphereBasepoint.exists_adjustment {Y : Type*} [TopologicalSpace Y] {y : Y}
    (u : C(SixSphereCube.StandardSphere, Y)) (P : Path (u SixSphereCube.sphereBasePoint) y) :
    ∃ v : C(SixSphereCube.StandardSphere, Y),
      v SixSphereCube.sphereBasePoint = y ∧ u.Homotopic v :=
  HigherHurewicz.exists_basepoint_adjustment (by decide) u P

def basedSphereCube {X : Type} [TopologicalSpace X] {x : X}
    (f : C(SixSphereCube.StandardSphere, X)) (hf : f SixSphereCube.sphereBasePoint = x) :
    GenLoop (Fin 6) X x :=
  HigherHurewicz.basedSphereCube f hf

@[simp]
theorem factorMap_basedSphereCube {X : Type} [TopologicalSpace X] {x : X}
    (f : C(SixSphereCube.StandardSphere, X)) (hf : f SixSphereCube.sphereBasePoint = x) :
    SixSphereCube.factorMap (basedSphereCube f hf) = f :=
  HigherHurewicz.factorMap_basedSphereCube (by decide) f hf

theorem basedSphereCube_homologyClass {X : Type} [TopologicalSpace X] {x : X}
    (f : C(SixSphereCube.StandardSphere, X)) (hf : f SixSphereCube.sphereBasePoint = x) :
    SixthHurewicz.cubeHomologyClass (basedSphereCube f hf) =
      SingularMayerVietoris.singularHomologyMap f 6
        (SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) :=
  HigherHurewicz.basedSphereCube_homologyClass f hf

theorem sphere_homotopicRel_of_topClass_eq {X : Type} [TopologicalSpace X] {x : X}
    [SimplyConnectedSpace X] [Subsingleton (π_ 2 X x)] [Subsingleton (π_ 3 X x)]
    [Subsingleton (π_ 4 X x)] [Subsingleton (π_ 5 X x)] (f g : C(SixSphereCube.StandardSphere, X))
    (hf : f SixSphereCube.sphereBasePoint = x) (hg : g SixSphereCube.sphereBasePoint = x)
    (h :
      SingularMayerVietoris.singularHomologyMap f 6
          (SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) =
        SingularMayerVietoris.singularHomologyMap g 6
          (SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop)) :
    f.HomotopicRel g { SixSphereCube.sphereBasePoint } :=
  Hurewicz.sphere_homotopicRel_of_topClass_eq
    (by intro j hj hjn; interval_cases j <;> infer_instance) f g hf hg h


theorem Sphere.homotopic_id_of_topClass
    (g : C(SixSphereCube.StandardSphere, SixSphereCube.StandardSphere))
    (hd :
      SingularMayerVietoris.singularHomologyMap g 6
          (SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) =
        SixthHurewicz.cubeHomologyClass SixSphereCube.cubeSphereLoop) :
    g.Homotopic (ContinuousMap.id SixSphereCube.StandardSphere) :=
  Hurewicz.sphere_homotopic_id_of_topClass g hd

end
