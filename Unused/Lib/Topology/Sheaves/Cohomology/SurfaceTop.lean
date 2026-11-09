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

/-!
# A triangulated core of an oriented surface and its dual graph

A *surface core* of a surface `U` is a finite geometric simplicial complex `K` of dimension two in
`ℝ³` with a subcomplex `B` of dimension at most one, embedded in `U` so that the image of `B` is the
frontier of the image of `K`, the interior of the image is homeomorphic to `U`, and the
inclusion of that interior is homotopic to the identity of `U`.  Its triangles are enumerated with
an ordering of their vertices, its interior edges (those not in `B`) with an ordering of their two
endpoints, and every interior edge comes with the ordered pair of triangles containing it, in
which it has incidence `-1` and `+1`: the triangles are coherently oriented.

The dual graph has the triangles as vertices and the interior edges as edges.  Its edge from the
first to the second adjacent triangle is realised in `U` by the barycentric crossing: the segment
from the centre of the first triangle to the centre of the edge, followed by the segment to the
centre of the second triangle.  Given paths from a base point to the centres of the triangles,
every dual edge closes up to a loop, and its monodromy in a quotient covering `E → U` with group
`G` is the label of the edge (Hatcher, *Algebraic Topology*, 1.3; the dual cell decomposition of
a triangulated surface).  Following a breadth-first spanning tree of the dual graph gives a
choice of paths in which the edges of the tree have trivial labels.

Moved verbatim from `Lib.Topology.Sheaves.Cohomology.SurfaceTop`: the top comparison of a surface
is computed through a three-puncture cut instead (`Lib.Topology.Sheaves.Cohomology.CutTop`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open scoped ContinuousMap Topology

universe u v w

namespace TopCat.Sheaf.OrientedSurface

/-! ## Oriented triangles and surface cores -/

/-- The incidence number of an oriented edge `e 0 → e 1` in an oriented triangle
`σ 0 → σ 1 → σ 2 → σ 0`: `1` if the edge is a side of the triangle with the induced orientation,
`-1` if it is a side with the opposite orientation, and `0` otherwise. -/
def triangleIncidence (σ : Fin 3 → (Fin 3 → ℝ)) (e : Fin 2 → (Fin 3 → ℝ)) : ℤ :=
  ∑ j : Fin 3,
    if σ (j + 1) = e 0 ∧ σ (j + 2) = e 1 then 1
    else if σ (j + 1) = e 1 ∧ σ (j + 2) = e 0 then -1 else 0

/-- The barycentre of a simplex of a geometric simplicial complex, as a point of its space. -/
def simplexCentre (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (σ : Finset (Fin 3 → ℝ)) (hσ : σ ∈ K.faces) : K.space :=
  ⟨(σ.card : ℝ)⁻¹ • ∑ v ∈ σ, v, by
    refine K.convexHull_subset_space hσ ?_
    have h := Finset.centerMass_mem_convexHull (R := ℝ) σ (w := fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) (by simpa using K.nonempty_of_mem_faces hσ) (fun v hv => hv)
    simpa [Finset.centerMass] using h⟩

/-- A triangulated compact core of a surface `U`: a finite two-dimensional geometric simplicial
complex with a subcomplex of dimension at most one, an enumeration of its triangles and of its
interior edges with orderings of their vertices, the ordered pair of triangles adjacent to each
interior edge in which the edge has incidence `-1` and `1`, and an embedding into `U` whose image
has frontier the image of the subcomplex and interior homeomorphic to `U`, the inclusion of the
interior being homotopic to the identity. -/
structure SurfaceCore (U : Type) [TopologicalSpace U] where
  hausdorff : T2Space U
  locallyEuclidean : ∀ x : U, ∃ e : OpenPartialHomeomorph U (Fin 2 → ℝ), x ∈ e.source
  complex : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)
  boundary : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)
  boundary_le : boundary ≤ complex
  finite_faces : complex.faces.Finite
  dimension : ∀ σ ∈ complex.faces, σ.card ≤ 3
  boundary_dimension : ∀ σ ∈ boundary.faces, σ.card ≤ 2
  faceCount : ℕ
  face_nonempty : 0 < faceCount
  faces : Fin faceCount ≃ {σ : Finset (Fin 3 → ℝ) // σ ∈ complex.faces ∧ σ.card = 3}
  faceOrder : ∀ i : Fin faceCount, Fin 3 ≃ (faces i).val
  edgeCount : ℕ
  edges : Fin edgeCount ≃ {e : Finset (Fin 3 → ℝ) // e ∈ complex.faces ∧ e.card = 2 ∧ e ∉ boundary.faces}
  edgeOrder : ∀ j : Fin edgeCount, Fin 2 ≃ (edges j).val
  adjacent : Fin edgeCount → Fin faceCount × Fin faceCount
  adjacent_ne : ∀ j : Fin edgeCount, (adjacent j).1 ≠ (adjacent j).2
  coherent : ∀ (j : Fin edgeCount) (i : Fin faceCount),
    triangleIncidence (fun k => (faceOrder i k).val) (fun k => (edgeOrder j k).val) =
      (if i = (adjacent j).2 then 1 else 0) - (if i = (adjacent j).1 then 1 else 0)
  inclusion : C(complex.space, U)
  embedding : Topology.IsEmbedding inclusion
  boundary_eq : inclusion '' {x : complex.space | x.val ∈ boundary.space} = frontier (Set.range inclusion)
  interiorHomeomorph : U ≃ₜ interior (Set.range inclusion)
  interior_homotopy : ContinuousMap.Homotopic
    ⟨fun x => (interiorHomeomorph x).val, continuous_subtype_val.comp interiorHomeomorph.continuous⟩
    (ContinuousMap.id U)

/-- The image in the surface of the barycentre of a triangle of a surface core. -/
def coreFaceCentre {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (i : Fin C.faceCount) : U :=
  C.inclusion (simplexCentre C.complex (C.faces i).val (C.faces i).property.1)

/-- The image in the surface of the barycentre of an interior edge of a surface core. -/
def coreEdgeCentre {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) : U :=
  C.inclusion (simplexCentre C.complex (C.edges j).val (C.edges j).property.1)

/-- The source of a dual edge: the adjacent triangle in which the interior edge has incidence
`-1`. -/
def dualSource {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) : Fin C.faceCount :=
  (C.adjacent j).1

/-- The target of a dual edge: the adjacent triangle in which the interior edge has incidence
`1`. -/
def dualTarget {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) : Fin C.faceCount :=
  (C.adjacent j).2

/-- The incidence of an interior edge in a triangle is `1` at the target of its dual edge, `-1`
at its source, and `0` otherwise. -/
theorem dualIncidence {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) (i : Fin C.faceCount) :
    triangleIncidence (fun k => (C.faceOrder i k).val) (fun k => (C.edgeOrder j k).val) =
      (if i = dualTarget C j then 1 else 0) - (if i = dualSource C j then 1 else 0) :=
  C.coherent j i

/-! ## The barycentric crossing of an interior edge -/

/-- Both endpoints of an edge with nonzero incidence in a triangle are vertices of the
triangle. -/
theorem triangleIncidence_ne_zero {σ : Fin 3 → (Fin 3 → ℝ)} {e : Fin 2 → (Fin 3 → ℝ)}
    (h : triangleIncidence σ e ≠ 0) : ∀ k, e k ∈ Set.range σ := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm' : (σ (m + 1) = e 0 ∧ σ (m + 2) = e 1) ∨ (σ (m + 1) = e 1 ∧ σ (m + 2) = e 0) := by
    by_contra hc
    push Not at hc
    exact hm (by rw [if_neg (fun h' => hc.1 h'.1 h'.2), if_neg (fun h' => hc.2 h'.1 h'.2)])
  intro k
  fin_cases k
  · rcases hm' with ⟨h0, -⟩ | ⟨-, h0⟩
    exacts [⟨_, h0⟩, ⟨_, h0⟩]
  · rcases hm' with ⟨-, h1⟩ | ⟨h1, -⟩
    exacts [⟨_, h1⟩, ⟨_, h1⟩]

/-- An interior edge of a surface core is a side of each of its two adjacent triangles. -/
theorem SurfaceCore.edge_subset_face {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (j : Fin C.edgeCount) (i : Fin C.faceCount) (hi : i = dualSource C j ∨ i = dualTarget C j) :
    (C.edges j).val ⊆ (C.faces i).val := by
  have hne : triangleIncidence (fun k => (C.faceOrder i k).val) (fun k => (C.edgeOrder j k).val) ≠ 0 := by
    rw [dualIncidence]
    have h := C.adjacent_ne j
    rcases hi with rfl | rfl
    · simp [dualSource, dualTarget, h]
    · simp [dualSource, dualTarget, Ne.symm h]
  intro v hv
  obtain ⟨k, hk⟩ := (C.edgeOrder j).surjective ⟨v, hv⟩
  obtain ⟨m, hm⟩ := triangleIncidence_ne_zero hne k
  have : v = (C.faceOrder i m).val := by
    have h' : ((C.edgeOrder j k).val : Fin 3 → ℝ) = v := by rw [hk]
    rw [← h']
    exact hm.symm
  rw [this]
  exact (C.faceOrder i m).property

/-- The barycentre of an interior edge lies in each adjacent triangle. -/
theorem SurfaceCore.edgeCentre_mem_face {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (j : Fin C.edgeCount) (i : Fin C.faceCount) (hi : i = dualSource C j ∨ i = dualTarget C j) :
    (simplexCentre C.complex (C.edges j).val (C.edges j).property.1).val ∈
      convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) := by
  refine convexHull_mono (by exact_mod_cast C.edge_subset_face j i hi) ?_
  have h := Finset.centerMass_mem_convexHull (R := ℝ) (C.edges j).val (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one)
    (by simpa using C.complex.nonempty_of_mem_faces (C.edges j).property.1) (fun v hv => hv)
  simpa [Finset.centerMass, simplexCentre] using h

/-- The barycentre of a triangle lies in the triangle. -/
theorem SurfaceCore.faceCentre_mem_face {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (i : Fin C.faceCount) :
    (simplexCentre C.complex (C.faces i).val (C.faces i).property.1).val ∈
      convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) := by
  have h := Finset.centerMass_mem_convexHull (R := ℝ) (C.faces i).val (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one)
    (by simpa using C.complex.nonempty_of_mem_faces (C.faces i).property.1) (fun v hv => hv)
  simpa [Finset.centerMass, simplexCentre] using h

/-- The straight segment between two points of the space of a geometric simplicial complex lying
in a common simplex, as a path in that space. -/
def simplexSegment (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (σ : Finset (Fin 3 → ℝ))
    (hσ : σ ∈ K.faces) (a b : K.space) (ha : a.val ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hb : b.val ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) • a.val + (t : ℝ) • b.val, K.convexHull_subset_space hσ
    (convex_convexHull ℝ _ ha hb (by linarith [t.2.2]) t.2.1 (by ring))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := by ext1; simp
  target' := by ext1; simp

/-- Every point of a simplex segment lies in the simplex. -/
theorem simplexSegment_mem (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (σ : Finset (Fin 3 → ℝ))
    (hσ : σ ∈ K.faces) (a b : K.space) (ha : a.val ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hb : b.val ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) (t : unitInterval) :
    (simplexSegment K σ hσ a b ha hb t).val ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) :=
  convex_convexHull ℝ _ ha hb (by linarith [t.2.2]) t.2.1 (by ring)

/-- The barycentric crossing of an interior edge, in the space of the complex: the segment from
the centre of the source triangle to the centre of the edge, followed by the segment to the centre
of the target triangle. -/
def SurfaceCore.crossing {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) :
    Path (simplexCentre C.complex (C.faces (dualSource C j)).val (C.faces (dualSource C j)).property.1)
      (simplexCentre C.complex (C.faces (dualTarget C j)).val (C.faces (dualTarget C j)).property.1) :=
  (simplexSegment C.complex _ (C.faces (dualSource C j)).property.1 _ _
      (C.faceCentre_mem_face (dualSource C j)) (C.edgeCentre_mem_face j _ (Or.inl rfl))).trans
    (simplexSegment C.complex _ (C.faces (dualTarget C j)).property.1 _ _
      (C.edgeCentre_mem_face j _ (Or.inr rfl)) (C.faceCentre_mem_face (dualTarget C j)))

/-- The dual edge of an interior edge, realised in the surface: the barycentric path from the
centre of its source triangle through the centre of the edge to the centre of its target
triangle. -/
def dualCrossing {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) : Path (coreFaceCentre C (dualSource C j)) (coreFaceCentre C (dualTarget C j)) :=
  (C.crossing j).map C.inclusion.continuous

/-- The dual edge passes through the centre of the interior edge at time `1 / 2`. -/
theorem dualCrossing_midpoint {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) :
    dualCrossing C j (⟨1 / 2, by norm_num⟩ : unitInterval) = coreEdgeCentre C j := by
  change C.inclusion (C.crossing j ⟨1 / 2, _⟩) = _
  rw [SurfaceCore.crossing, Path.trans_apply, dif_pos (by norm_num)]
  have h : (⟨2 * (1 / 2 : ℝ), by norm_num⟩ : unitInterval) = 1 := by ext1; norm_num
  simp only [h, Path.target]
  rfl

/-- The first half of the dual edge runs in its source triangle and the second half in its target
triangle. -/
theorem dualCrossing_halves {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (j : Fin C.edgeCount) (t : unitInterval) :
    (t.val ≤ 1 / 2 → ∃ x : C.complex.space,
      x.val ∈ convexHull ℝ ((C.faces (dualSource C j)).val : Set (Fin 3 → ℝ)) ∧ C.inclusion x = dualCrossing C j t) ∧
    (1 / 2 ≤ t.val → ∃ x : C.complex.space,
      x.val ∈ convexHull ℝ ((C.faces (dualTarget C j)).val : Set (Fin 3 → ℝ)) ∧ C.inclusion x = dualCrossing C j t) := by
  refine ⟨fun ht => ⟨C.crossing j t, ?_, rfl⟩, fun ht => ⟨C.crossing j t, ?_, rfl⟩⟩
  · rw [SurfaceCore.crossing, Path.trans_apply, dif_pos ht]
    exact simplexSegment_mem _ _ _ _ _ _ _ _
  · rw [SurfaceCore.crossing, Path.trans_apply]
    split_ifs with h
    · have h2 : (⟨2 * (t : ℝ), by constructor <;> nlinarith [t.2.1, t.2.2]⟩ : unitInterval) = 1 := by
        ext1; change 2 * (t : ℝ) = 1; linarith
      simp only [h2, Path.target]
      exact C.edgeCentre_mem_face j _ (Or.inr rfl)
    · exact simplexSegment_mem _ _ _ _ _ _ _ _

/-! ## The dual graph and its breadth-first spanning tree -/

/-- The dual graph of a surface core: two triangles are adjacent when an interior edge joins
them. -/
def dualGraph {U : Type} [TopologicalSpace U] (C : SurfaceCore U) : SimpleGraph (Fin C.faceCount) :=
  SimpleGraph.fromRel fun a b => ∃ j, dualSource C j = a ∧ dualTarget C j = b

/-- The root of the breadth-first spanning tree of the dual graph. -/
def dualRoot {U : Type} [TopologicalSpace U] (C : SurfaceCore U) : Fin C.faceCount :=
  ⟨0, C.face_nonempty⟩

/-- A triangle at distance `n + 1` from the root in the dual graph is joined by an interior edge to
a triangle at distance `n`. -/
theorem exists_dualParent {U : Type} [TopologicalSpace U] (C : SurfaceCore U) (i : Fin C.faceCount)
    (hr : (dualGraph C).Reachable (dualRoot C) i) (n : ℕ)
    (hd : (dualGraph C).dist (dualRoot C) i = n + 1) :
    ∃ q : Fin C.edgeCount × Fin C.faceCount, (dualGraph C).Reachable (dualRoot C) q.2 ∧
      (dualGraph C).dist (dualRoot C) q.2 = n ∧
      ((dualSource C q.1 = q.2 ∧ dualTarget C q.1 = i) ∨
        (dualSource C q.1 = i ∧ dualTarget C q.1 = q.2)) := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : w.reverse.length = n + 1 := by rw [SimpleGraph.Walk.length_reverse, hw, hd]
  generalize hrev : w.reverse = w' at hlen
  cases w' with
  | nil => simp at hlen
  | @cons _ i' _ hadj w'' =>
    have hlen' : w''.length = n := by simpa using hlen
    have hr' : (dualGraph C).Reachable (dualRoot C) i' := ⟨w''.reverse⟩
    have hle : (dualGraph C).dist (dualRoot C) i' ≤ n := by
      have := SimpleGraph.dist_le w''.reverse
      rwa [SimpleGraph.Walk.length_reverse, hlen'] at this
    have hge : n ≤ (dualGraph C).dist (dualRoot C) i' := by
      obtain ⟨w₁, hw₁⟩ := hr'.exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (w₁.concat hadj.symm)
      rw [SimpleGraph.Walk.length_concat, hw₁, hd] at this
      omega
    simp only [dualGraph, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨j, hj⟩ : ∃ j, (dualSource C j = i' ∧ dualTarget C j = i) ∨
        (dualSource C j = i ∧ dualTarget C j = i') := by
      rcases hadj.2 with ⟨j, hj⟩ | ⟨j, hj⟩
      exacts [⟨j, Or.inr hj⟩, ⟨j, Or.inl hj⟩]
    exact ⟨(j, i'), hr', le_antisymm hle hge, hj⟩

/-- Paths from `x` to the centres of the triangles at distance `n` from the root, following the
breadth-first spanning tree of the dual graph: a path to the root, and then the dual edges from
each triangle to its parent, reversed where necessary. -/
def dualTreePathAux {U : Type} [TopologicalSpace U] (C : SurfaceCore U) [PathConnectedSpace U] (x : U) :
    (n : ℕ) → ∀ i : Fin C.faceCount, (dualGraph C).Reachable (dualRoot C) i →
      (dualGraph C).dist (dualRoot C) i = n → Path x (coreFaceCentre C i)
  | 0, i, hr, hd => (PathConnectedSpace.somePath x (coreFaceCentre C (dualRoot C))).cast rfl
      (by rw [hr.dist_eq_zero_iff.1 hd])
  | n + 1, i, hr, hd =>
    if h : dualSource C (exists_dualParent C i hr n hd).choose.1 =
        (exists_dualParent C i hr n hd).choose.2 ∧
        dualTarget C (exists_dualParent C i hr n hd).choose.1 = i then
      (dualTreePathAux C x n _ (exists_dualParent C i hr n hd).choose_spec.1
        (exists_dualParent C i hr n hd).choose_spec.2.1).trans
        ((dualCrossing C (exists_dualParent C i hr n hd).choose.1).cast (by rw [h.1]) (by rw [h.2]))
    else
      (dualTreePathAux C x n _ (exists_dualParent C i hr n hd).choose_spec.1
        (exists_dualParent C i hr n hd).choose_spec.2.1).trans
        ((dualCrossing C (exists_dualParent C i hr n hd).choose.1).symm.cast
          (by rw [((exists_dualParent C i hr n hd).choose_spec.2.2.resolve_left h).2])
          (by rw [((exists_dualParent C i hr n hd).choose_spec.2.2.resolve_left h).1]))

open Classical in
/-- Paths from a point to the centres of the triangles along the breadth-first spanning tree of
the dual graph, rooted at the first triangle; a triangle not reachable in the dual graph receives
an arbitrary path. -/
def dualTreePaths {U : Type} [TopologicalSpace U] (C : SurfaceCore U) [PathConnectedSpace U] (x : U) : ∀ i : Fin C.faceCount, Path x (coreFaceCentre C i) :=
  fun i => if h : (dualGraph C).Reachable (dualRoot C) i then
      dualTreePathAux C x _ i h rfl
    else PathConnectedSpace.somePath x (coreFaceCentre C i)

/-! ## Dual loops and their monodromy labels -/

set_option linter.unusedVariables false in
/-- The loop at the base point of a dual edge: the path to its source triangle, the barycentric
crossing, and the path back from its target triangle. -/
def dualLoop {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E) (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i))
    (j : Fin C.edgeCount) : Path (p e₀) (p e₀) :=
  ((paths (dualSource C j)).trans (dualCrossing C j)).trans (paths (dualTarget C j)).symm

set_option linter.unusedVariables false in
/-- The monodromy label of a dual edge: the lift of its dual loop starting at `e₀` ends at the
inverse of the label applied to `e₀`. -/
def dualLabel {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E) (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i))
    (j : Fin C.edgeCount) : G :=
  (hp.fiberEquivGroup (x := p e₀) ⟨e₀, rfl⟩
    ⟨hp.isCoveringMap.liftPath (dualLoop U C p hp e₀ paths j) e₀ (by simp) 1,
      (congrFun (hp.isCoveringMap.liftPath_lifts (dualLoop U C p hp e₀ paths j) e₀ (by simp)) 1).trans
        (Path.target _)⟩)⁻¹

/-- The lift of a dual loop starting at `e₀` ends at the inverse of its label applied to
`e₀`. -/
theorem dualLabel_lift_endpoint {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E) (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i))
    (j : Fin C.edgeCount) :
    hp.isCoveringMap.liftPath (dualLoop U C p hp e₀ paths j) e₀ (by simp) 1 =
      (dualLabel U C p hp e₀ paths j)⁻¹ • e₀ := by
  rw [dualLabel, inv_inv]
  exact (hp.fiberEquivGroup_smul_self (x := p e₀) ⟨e₀, rfl⟩ (e' := ⟨_, _⟩)).symm

/-! ## Path lifting along the dual loops -/

section Lifting

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] {q : E → Y}

private theorem liftPath_congr (cov : IsCoveringMap q) {γ₁ γ₂ : C(unitInterval, Y)} (h : γ₁ = γ₂)
    (e : E) (h₁ : γ₁ 0 = q e) (h₂ : γ₂ 0 = q e) :
    cov.liftPath γ₁ e h₁ = cov.liftPath γ₂ e h₂ := by
  subst h; rfl

private theorem liftPath_point_congr (cov : IsCoveringMap q) (γ : C(unitInterval, Y)) {e e' : E}
    (he : e = e') (h : γ 0 = q e) (h' : γ 0 = q e') :
    cov.liftPath γ e h = cov.liftPath γ e' h' := by
  subst he; rfl

omit [TopologicalSpace E] in
private theorem path_zero_eq {y z : Y} (γ : Path y z) {a : E} (h : y = q a) :
    (γ : C(unitInterval, Y)) 0 = q a :=
  γ.source.trans h

private theorem liftPath_apply_one (cov : IsCoveringMap q) {x y : Y} (γ : Path x y) (e : E)
    (h : (γ : C(unitInterval, Y)) 0 = q e) : q (cov.liftPath γ e h 1) = y :=
  (congrFun (cov.liftPath_lifts γ e h) 1).trans γ.target

private theorem liftPath_trans_one (cov : IsCoveringMap q) {x y z : Y} (γ : Path x y)
    (γ' : Path y z) (e : E) (h₀ : ((γ.trans γ' : Path x z) : C(unitInterval, Y)) 0 = q e)
    (h₁ : (γ : C(unitInterval, Y)) 0 = q e)
    (h₂ : (γ' : C(unitInterval, Y)) 0 = q (cov.liftPath γ e h₁ 1)) :
    cov.liftPath (γ.trans γ') e h₀ 1 = cov.liftPath γ' (cov.liftPath γ e h₁ 1) h₂ 1 := by
  have h := congrArg (fun F : C(unitInterval, E) => F 1)
    (cov.liftPath_trans (x := x) (e := e) (by simpa using h₁) γ γ')
  simpa using h

private theorem liftPath_symm_one (cov : IsCoveringMap q) {x y : Y} (γ : Path x y) (e : E)
    (h₁ : (γ : C(unitInterval, Y)) 0 = q e)
    (h₂ : (γ.symm : C(unitInterval, Y)) 0 = q (cov.liftPath γ e h₁ 1)) :
    cov.liftPath γ.symm (cov.liftPath γ e h₁ 1) h₂ 1 = e := by
  let Γ : Path e (cov.liftPath γ e h₁ 1) := ⟨cov.liftPath γ e h₁, cov.liftPath_zero .., rfl⟩
  have hΓ : (Γ.symm : C(unitInterval, E)) = cov.liftPath γ.symm (cov.liftPath γ e h₁ 1) h₂ := by
    refine (cov.eq_liftPath_iff' _).2 ⟨?_, by simp⟩
    funext t
    change q (cov.liftPath γ e h₁ (unitInterval.symm t)) = γ (unitInterval.symm t)
    exact congrFun (cov.liftPath_lifts γ e h₁) _
  rw [← hΓ]
  simp

private theorem liftPath_smul_one {G : Type} [Group G] [MulAction G E]
    (hp : IsQuotientCoveringMap q G) (γ : C(unitInterval, Y)) (e : E) (g : G)
    (h₁ : γ 0 = q e) (h₂ : γ 0 = q (g • e)) :
    hp.isCoveringMap.liftPath γ (g • e) h₂ 1 = g • hp.isCoveringMap.liftPath γ e h₁ 1 := by
  have hΓ : (fun t => g • hp.isCoveringMap.liftPath γ e h₁ t) =
      hp.isCoveringMap.liftPath γ (g • e) h₂ := by
    refine (hp.isCoveringMap.eq_liftPath_iff _).2 ⟨?_, ?_, ?_⟩
    · exact (hp.continuous_const_smul g).comp (ContinuousMap.continuous _)
    · funext t
      simp only [Function.comp_apply, hp.map_smul]
      exact congrFun (hp.isCoveringMap.liftPath_lifts γ e h₁) t
    · exact congrArg (g • ·) (hp.isCoveringMap.liftPath_zero γ e h₁)
  rw [← hΓ]

end Lifting

/-- Lifting the dual edge from the end of the lifted path to its source triangle ends at the
inverse of the label applied to the end of the lifted path to its target triangle. -/
private theorem dualCrossing_lift {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i)) (j : Fin C.edgeCount)
    (h₁ : (paths (dualSource C j) : C(unitInterval, U)) 0 = p e₀)
    (h₂ : (dualCrossing C j : C(unitInterval, U)) 0 =
      p (hp.isCoveringMap.liftPath (paths (dualSource C j)) e₀ h₁ 1))
    (h₃ : (paths (dualTarget C j) : C(unitInterval, U)) 0 = p e₀) :
    hp.isCoveringMap.liftPath (dualCrossing C j)
        (hp.isCoveringMap.liftPath (paths (dualSource C j)) e₀ h₁ 1) h₂ 1 =
      (dualLabel U C p hp e₀ paths j)⁻¹ •
        hp.isCoveringMap.liftPath (paths (dualTarget C j)) e₀ h₃ 1 := by
  have cov := hp.isCoveringMap
  set A := hp.isCoveringMap.liftPath (dualCrossing C j)
    (hp.isCoveringMap.liftPath (paths (dualSource C j)) e₀ h₁ 1) h₂ 1 with hA
  set F := hp.isCoveringMap.liftPath (paths (dualTarget C j)) e₀ h₃ 1 with hF
  have hAF : p A = p F := by
    rw [hA, hF, liftPath_apply_one hp.isCoveringMap, liftPath_apply_one hp.isCoveringMap]
  obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 hAF
  change k • F = A at hk
  have hF1 : p F = coreFaceCentre C (dualTarget C j) := liftPath_apply_one hp.isCoveringMap _ _ _
  have hsc : hp.isCoveringMap.liftPath ((paths (dualSource C j)).trans (dualCrossing C j)) e₀
      (path_zero_eq _ rfl) 1 = A :=
    liftPath_trans_one hp.isCoveringMap _ _ _ _ h₁ h₂
  have hloop : hp.isCoveringMap.liftPath (dualLoop U C p hp e₀ paths j) e₀ (by simp) 1 =
      k • e₀ := calc
    _ = hp.isCoveringMap.liftPath (paths (dualTarget C j)).symm
          (hp.isCoveringMap.liftPath ((paths (dualSource C j)).trans (dualCrossing C j)) e₀
            (path_zero_eq _ rfl) 1)
          (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 :=
        liftPath_trans_one hp.isCoveringMap _ _ _ _ _ _
    _ = hp.isCoveringMap.liftPath (paths (dualTarget C j)).symm (k • F)
          (path_zero_eq _ (by rw [hp.map_smul, hF1])) 1 := by
        rw [liftPath_point_congr hp.isCoveringMap _ (hsc.trans hk.symm)]
    _ = k • hp.isCoveringMap.liftPath (paths (dualTarget C j)).symm F
          (path_zero_eq _ hF1.symm) 1 :=
        liftPath_smul_one hp _ _ _ _ _
    _ = k • e₀ := congrArg (k • ·) (liftPath_symm_one hp.isCoveringMap _ e₀ h₃ _)
  have hend := dualLabel_lift_endpoint U C p hp e₀ paths j
  have hcancel : (dualLabel U C p hp e₀ paths j)⁻¹ = k := by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ e₀ (hend.symm.trans hloop)
  rw [hcancel, hk]

/-- Changing the paths to the triangle centres changes the labels by the coordinate change
`h (target) * label * (h (source))⁻¹`, where `h i` carries the end of the old lifted path to the
end of the new one. -/
theorem dualLabel_path_change {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths paths' : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i)) :
    ∃ h : Fin C.faceCount → G, ∀ j : Fin C.edgeCount,
      dualLabel U C p hp e₀ paths' j =
        h (dualTarget C j) * dualLabel U C p hp e₀ paths j * (h (dualSource C j))⁻¹ := by
  have hz : ∀ i, (paths i : C(unitInterval, U)) 0 = p e₀ := fun i => path_zero_eq _ rfl
  have hz' : ∀ i, (paths' i : C(unitInterval, U)) 0 = p e₀ := fun i => path_zero_eq _ rfl
  have hfib : ∀ i, ∃ k : G, k • hp.isCoveringMap.liftPath (paths i) e₀ (hz i) 1 =
      hp.isCoveringMap.liftPath (paths' i) e₀ (hz' i) 1 := fun i =>
    hp.apply_eq_iff_mem_orbit.1
      (by rw [liftPath_apply_one hp.isCoveringMap, liftPath_apply_one hp.isCoveringMap])
  choose h hh using hfib
  refine ⟨h, fun j => ?_⟩
  set s := dualSource C j
  set t := dualTarget C j
  set F := hp.isCoveringMap.liftPath (paths t) e₀ (hz t) 1
  have key := dualCrossing_lift U C p hp e₀ paths j (hz _)
    (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) (hz _)
  have key' := dualCrossing_lift U C p hp e₀ paths' j (hz' _)
    (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) (hz' _)
  have hs1 : p (hp.isCoveringMap.liftPath (paths s) e₀ (hz s) 1) = coreFaceCentre C s :=
    liftPath_apply_one hp.isCoveringMap _ _ _
  have hchain : (dualLabel U C p hp e₀ paths' j)⁻¹ • (h t • F) =
      (h s * (dualLabel U C p hp e₀ paths j)⁻¹) • F := calc
    _ = (dualLabel U C p hp e₀ paths' j)⁻¹ •
          hp.isCoveringMap.liftPath (paths' t) e₀ (hz' t) 1 := by rw [hh t]
    _ = hp.isCoveringMap.liftPath (dualCrossing C j)
          (hp.isCoveringMap.liftPath (paths' s) e₀ (hz' s) 1)
          (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 := key'.symm
    _ = hp.isCoveringMap.liftPath (dualCrossing C j)
          (h s • hp.isCoveringMap.liftPath (paths s) e₀ (hz s) 1)
          (path_zero_eq _ (by rw [hp.map_smul, hs1])) 1 := by
        rw [liftPath_point_congr hp.isCoveringMap _ (hh s).symm]
    _ = h s • hp.isCoveringMap.liftPath (dualCrossing C j)
          (hp.isCoveringMap.liftPath (paths s) e₀ (hz s) 1)
          (path_zero_eq _ hs1.symm) 1 :=
        liftPath_smul_one hp _ _ _ _ _
    _ = (h s * (dualLabel U C p hp e₀ paths j)⁻¹) • F := by
        rw [key, mul_smul]
  have hrel : (dualLabel U C p hp e₀ paths' j)⁻¹ * h t =
      h s * (dualLabel U C p hp e₀ paths j)⁻¹ := by
    have := hp.isCancelSMul
    refine IsCancelSMul.right_cancel _ _ F ?_
    rw [mul_smul]
    exact hchain
  calc dualLabel U C p hp e₀ paths' j
      = ((dualLabel U C p hp e₀ paths' j)⁻¹ * h t * (h t)⁻¹)⁻¹ := by group
    _ = h t * dualLabel U C p hp e₀ paths j * (h s)⁻¹ := by rw [hrel]; group

/-! ## The geometry of a surface core -/

/-- An edge whose two endpoints are distinct vertices of a triangle has nonzero incidence in
it. -/
private theorem triangleIncidence_ne_zero_of_mem {σ : Fin 3 → (Fin 3 → ℝ)} {e : Fin 2 → (Fin 3 → ℝ)}
    (hσ : Function.Injective σ) (he : e 0 ≠ e 1) (h0 : e 0 ∈ Set.range σ)
    (h1 : e 1 ∈ Set.range σ) : triangleIncidence σ e ≠ 0 := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have hab : a ≠ b := fun h => he (by rw [← ha, ← hb, h])
  have key : triangleIncidence σ e = ∑ j : Fin 3,
      (if j + 1 = a ∧ j + 2 = b then (1 : ℤ) else if j + 1 = b ∧ j + 2 = a then -1 else 0) := by
    unfold triangleIncidence
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← ha, ← hb, hσ.eq_iff]
  rw [key]
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

/-- A triangle containing an interior edge is one of its two adjacent triangles. -/
private theorem SurfaceCore.adjacent_of_edge_subset {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (j : Fin C.edgeCount) (i : Fin C.faceCount)
    (h : (C.edges j).val ⊆ (C.faces i).val) : i = dualSource C j ∨ i = dualTarget C j := by
  by_contra hne
  push Not at hne
  have hinc := dualIncidence C j i
  rw [if_neg hne.2, if_neg hne.1, sub_zero] at hinc
  refine triangleIncidence_ne_zero_of_mem ?_ ?_ ?_ ?_ hinc
  · intro a b hab
    exact (C.faceOrder i).injective (Subtype.ext hab)
  · intro h01
    exact absurd ((C.edgeOrder j).injective (Subtype.ext h01)) (by decide)
  · obtain ⟨m, hm⟩ := (C.faceOrder i).surjective ⟨_, h (C.edgeOrder j 0).property⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  · obtain ⟨m, hm⟩ := (C.faceOrder i).surjective ⟨_, h (C.edgeOrder j 1).property⟩
    exact ⟨m, congrArg Subtype.val hm⟩

/-- A point with positive barycentric weights in a simplex lies in the convex hull of another
simplex only if the first simplex is a face of the second. -/
private theorem subset_of_pos_weights {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {σ τ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces) (w : (Fin 3 → ℝ) → ℝ)
    (hw : ∀ v ∈ σ, 0 < w v) (hw1 : ∑ v ∈ σ, w v = 1)
    (hx : ∑ v ∈ σ, w v • v ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) : σ ⊆ τ := by
  classical
  have hx' : ∑ v ∈ σ, w v • v ∈ convexHull ℝ ((σ ∩ τ : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hσ hτ]
    refine ⟨?_, hx⟩
    rw [Finset.mem_convexHull']
    exact ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩
  obtain ⟨μ, hμ0, hμ1, hμx⟩ := Finset.mem_convexHull'.1 hx'
  let μ' : (Fin 3 → ℝ) → ℝ := fun v => if v ∈ σ ∩ τ then μ v else 0
  have hsub : σ ∩ τ ⊆ σ := Finset.inter_subset_left
  have hsum : ∑ v ∈ σ, μ' v = ∑ v ∈ σ ∩ τ, μ v := by
    rw [← Finset.sum_subset hsub (fun v _ hv => by simp only [μ', if_neg hv])]
    exact Finset.sum_congr rfl fun v hv => by simp only [μ', if_pos hv]
  have hsmul : ∑ v ∈ σ, μ' v • v = ∑ v ∈ σ ∩ τ, μ v • v := by
    rw [← Finset.sum_subset hsub (fun v _ hv => by simp only [μ', if_neg hv, zero_smul])]
    exact Finset.sum_congr rfl fun v hv => by simp only [μ', if_pos hv]
  have heq := (K.indep hσ).eq_of_sum_eq_sum_subtype (w₁ := w) (w₂ := μ')
    (by rw [hw1, hsum, hμ1]) (by rw [hsmul, hμx])
  intro v hv
  by_contra hvτ
  have := heq v hv
  have hv' : v ∉ σ ∩ τ := fun h => hvτ (Finset.mem_inter.1 h).2
  simp only [μ', if_neg hv'] at this
  exact (hw v hv).ne' this

/-- The points `(1 - t) v + t c` of a triangle with vertex `v` and barycentre `c`, `0 < t ≤ 1`,
lie in the convex hull of a simplex only if the triangle is a face of it. -/
private theorem subset_of_mem_ray {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {σ τ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K.faces) (hσ3 : σ.card = 3) (hτ : τ ∈ K.faces)
    {v : Fin 3 → ℝ} (hv : v ∈ σ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hx : (1 - t) • v + t • ((σ.card : ℝ)⁻¹ • ∑ u ∈ σ, u) ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) :
    σ ⊆ τ := by
  classical
  refine subset_of_pos_weights hσ hτ (fun u => (1 - t) * (if u = v then 1 else 0) + t / 3)
    (fun u _ => by positivity) ?_ ?_
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' σ v, if_pos hv,
      Finset.sum_const, hσ3]
    simp
    ring
  · convert hx using 1
    rw [hσ3]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq' σ v, if_pos hv]
    congr 1
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul]
    norm_num [div_eq_mul_inv]

/-- The space of a surface core is compact. -/
private theorem SurfaceCore.isCompact_space {U : Type} [TopologicalSpace U] (C : SurfaceCore U) :
    IsCompact C.complex.space := by
  have h : C.complex.space = ⋃ σ ∈ C.complex.faces, convexHull ℝ (σ : Set (Fin 3 → ℝ)) := rfl
  rw [h]
  exact C.finite_faces.isCompact_biUnion fun σ _ => Set.Finite.isCompact_convexHull ℝ σ.finite_toSet

/-- The image of a surface core is closed. -/
private theorem SurfaceCore.isClosed_range {U : Type} [TopologicalSpace U] (C : SurfaceCore U) :
    IsClosed (Set.range C.inclusion) := by
  have := C.hausdorff
  have : CompactSpace C.complex.space := isCompact_iff_compactSpace.1 C.isCompact_space
  exact (isCompact_range C.inclusion.continuous).isClosed

/-- A point of a surface core lies in the interior of its image exactly when it is not in the
boundary subcomplex. -/
private theorem SurfaceCore.mem_interior_iff {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (x : C.complex.space) :
    C.inclusion x ∈ interior (Set.range C.inclusion) ↔ x.val ∉ C.boundary.space := by
  have hint : interior (Set.range C.inclusion) =
      Set.range C.inclusion \ frontier (Set.range C.inclusion) := by
    rw [frontier, C.isClosed_range.closure_eq, Set.sdiff_sdiff_cancel_left interior_subset]
  rw [hint, ← C.boundary_eq]
  constructor
  · rintro ⟨-, hx⟩ hb
    exact hx ⟨x, hb, rfl⟩
  · intro hx
    refine ⟨⟨x, rfl⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    exact hx (C.embedding.injective hyx ▸ hy)

/-- Every point of the interior of the image of a surface core is the image of a point outside
the boundary subcomplex. -/
private theorem SurfaceCore.exists_of_mem_interior {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) {y : U} (hy : y ∈ interior (Set.range C.inclusion)) :
    ∃ x : C.complex.space, C.inclusion x = y ∧ x.val ∉ C.boundary.space := by
  obtain ⟨x, rfl⟩ := interior_subset hy
  exact ⟨x, rfl, (C.mem_interior_iff x).1 hy⟩

/-- Near a point of the space of a simplicial complex with finitely many faces, every point of the
space lies in a simplex containing the given point. -/
private theorem SurfaceCore.exists_open_star {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (x : Fin 3 → ℝ) : ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ C.complex.space →
      ∃ τ ∈ C.complex.faces, x ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∧
        y ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)) := by
  let F := ⋃ τ ∈ {τ ∈ C.complex.faces | x ∉ convexHull ℝ (τ : Set (Fin 3 → ℝ))},
    convexHull ℝ (τ : Set (Fin 3 → ℝ))
  have hF : IsClosed F :=
    (C.finite_faces.subset fun τ hτ => hτ.1).isClosed_biUnion fun τ _ =>
      (Set.Finite.isCompact_convexHull ℝ τ.finite_toSet).isClosed
  refine ⟨Fᶜ, hF.isOpen_compl, ?_, fun y hyO hy => ?_⟩
  · simp only [F, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    exact fun τ hτ hx => hτ.2 hx
  · obtain ⟨τ, hτ, hyτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
    refine ⟨τ, hτ, ?_, hyτ⟩
    by_contra hxτ
    exact hyO (Set.mem_biUnion (x := τ) ⟨hτ, hxτ⟩ hyτ)

/-- A simplex of a surface core with at least two vertices, not in the boundary subcomplex, is a
side of a triangle. -/
private theorem SurfaceCore.exists_face_of_card {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ C.complex.faces)
    (hτB : τ ∉ C.boundary.faces) (h2 : 2 ≤ τ.card) : ∃ i, τ ⊆ (C.faces i).val := by
  have h3 := C.dimension τ hτ
  rcases (show τ.card = 2 ∨ τ.card = 3 by omega) with h | h
  · let j := C.edges.symm ⟨τ, hτ, h, hτB⟩
    have hj : (C.edges j).val = τ := by simp [j]
    refine ⟨dualSource C j, ?_⟩
    rw [← hj]
    exact C.edge_subset_face j _ (Or.inl rfl)
  · refine ⟨C.faces.symm ⟨τ, hτ, h⟩, ?_⟩
    simp

/-- A punctured ball in the plane is preconnected: it is the image of the product of the unit
circle with an interval under polar coordinates. -/
private theorem isPreconnected_ball_diff (c : Fin 2 → ℝ) (r : ℝ) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
    rw [rank_fin_fun]
    norm_num
  have himg : Metric.ball c r \ {c} = (fun q : (Fin 2 → ℝ) × ℝ => c + q.2 • q.1) ''
      (Metric.sphere 0 1 ×ˢ Set.Ioo 0 r) := by
    ext y
    constructor
    · rintro ⟨hy, hyc⟩
      have hne : y - c ≠ 0 := sub_ne_zero.2 hyc
      have hpos : 0 < ‖y - c‖ := norm_pos_iff.2 hne
      refine ⟨(‖y - c‖⁻¹ • (y - c), ‖y - c‖), ⟨?_, hpos, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · rwa [Metric.mem_ball, dist_eq_norm] at hy
      · simp only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
    · rintro ⟨⟨v, s⟩, ⟨hv, hs0, hsr⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_of_pos hs0]
        exact hsr
      · intro h
        have h' : s • v = 0 := by simpa using h
        rcases smul_eq_zero.1 h' with h0 | h0
        · exact hs0.ne' h0
        · rw [h0, norm_zero] at hv
          exact zero_ne_one hv
  rw [himg]
  exact ((isPreconnected_sphere hrank 0 1).prod isPreconnected_Ioo).image _
    (by fun_prop : Continuous fun q : (Fin 2 → ℝ) × ℝ => c + q.2 • q.1).continuousOn

/-- In a space locally homeomorphic to the plane, every neighbourhood of a point contains a
neighbourhood whose complement of the point is preconnected and nonempty. -/
private theorem exists_punctured_nhds {U : Type} [TopologicalSpace U]
    (hU : ∀ x : U, ∃ e : OpenPartialHomeomorph U (Fin 2 → ℝ), x ∈ e.source) (u : U)
    {N : Set U} (hN : N ∈ 𝓝 u) :
    ∃ V ⊆ N, V ∈ 𝓝 u ∧ IsPreconnected (V \ {u}) ∧ (V \ {u}).Nonempty := by
  obtain ⟨e, he⟩ := hU u
  have heu : e u ∈ e.target := e.map_source he
  have h1 : e.symm ⁻¹' N ∩ e.target ∈ 𝓝 (e u) := by
    refine Filter.inter_mem ?_ (e.open_target.mem_nhds heu)
    apply e.continuousAt_symm heu
    rw [e.left_inv he]
    exact hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
  have heq : e.symm '' Metric.ball (e u) r \ {u} =
      e.symm '' (Metric.ball (e u) r \ {e u}) := by
    ext z
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      refine ⟨y, ⟨hy, fun hyu => hz ?_⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hyu ⊢
      rw [hyu, e.left_inv he]
    · rintro ⟨y, ⟨hy, hyu⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun hz => hyu ?_⟩
      rw [Set.mem_singleton_iff] at hz ⊢
      rw [← e.right_inv (hball hy).2, hz]
  refine ⟨e.symm '' Metric.ball (e u) r, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).1
  · have := e.symm.image_mem_nhds (x := e u) heu (Metric.ball_mem_nhds _ hr)
    rwa [e.left_inv he] at this
  · rw [heq]
    exact (isPreconnected_ball_diff _ _).image _
      (e.continuousOn_symm.mono fun y hy => (hball hy.1).2)
  · rw [heq]
    refine ⟨e.symm (e u + (r / 2) • (Pi.single 0 1 : Fin 2 → ℝ)), _, ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      have : ‖(Pi.single 0 1 : Fin 2 → ℝ)‖ = 1 := by
        rw [Pi.norm_single]
        simp
      rw [this]
      linarith
    · intro h
      rw [Set.mem_singleton_iff, add_eq_left, smul_eq_zero] at h
      rcases h with h | h
      · exact (half_pos hr).ne' h
      · have := congrFun h 0
        simp at this

/-- A point of a simplex of the boundary subcomplex is not of the form `(1 - t) v + t c` inside
a triangle. -/
private theorem SurfaceCore.ray_not_mem_boundary {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (i : Fin C.faceCount) {v : Fin 3 → ℝ} (hv : v ∈ (C.faces i).val)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • v + t • (((C.faces i).val.card : ℝ)⁻¹ • ∑ u ∈ (C.faces i).val, u) ∉
      C.boundary.space := by
  intro hB
  obtain ⟨τ, hτ, hyτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hB
  have hsub := subset_of_mem_ray (C.faces i).property.1 (C.faces i).property.2
    (C.boundary_le hτ) hv ht0 ht1 hyτ
  have := Finset.card_le_card hsub
  have := C.boundary_dimension τ hτ
  rw [(C.faces i).property.2] at *
  omega

/-- The points `(1 - t) v + t c` inside a triangle, `0 < t ≤ 1`, differ from the vertex `v`. -/
private theorem SurfaceCore.ray_ne_vertex {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (i : Fin C.faceCount) {v : Fin 3 → ℝ} (hv : v ∈ (C.faces i).val)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • v + t • (((C.faces i).val.card : ℝ)⁻¹ • ∑ u ∈ (C.faces i).val, u) ≠ v := by
  intro h
  have hvK : ({v} : Finset (Fin 3 → ℝ)) ∈ C.complex.faces :=
    C.complex.down_closed (C.faces i).property.1 (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v)
  have hmem : (1 - t) • v + t • (((C.faces i).val.card : ℝ)⁻¹ • ∑ u ∈ (C.faces i).val, u) ∈
      convexHull ℝ (({v} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [h]
    exact subset_convexHull ℝ _ (by simp)
  have hsub := subset_of_mem_ray (C.faces i).property.1 (C.faces i).property.2 hvK hv ht0 ht1 hmem
  have := Finset.card_le_card hsub
  rw [(C.faces i).property.2, Finset.card_singleton] at this
  omega

/-- The images of neighbourhoods in the core of points outside the boundary subcomplex contain
neighbourhoods in the surface, lying in the interior of the image. -/
private theorem SurfaceCore.exists_nhds_of_open {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (x : C.complex.space) (hx : x.val ∉ C.boundary.space)
    {S : Set C.complex.space} (hS : IsOpen S) (hxS : x ∈ S) :
    ∃ Ω ∈ 𝓝 (C.inclusion x), Ω ⊆ interior (Set.range C.inclusion) ∧
      ∀ z ∈ Ω, ∃ y ∈ S, C.inclusion y = z := by
  obtain ⟨Ω, hΩ, hΩS⟩ := C.embedding.isInducing.isOpen_iff.1 hS
  refine ⟨Ω ∩ interior (Set.range C.inclusion), Filter.inter_mem (hΩ.mem_nhds ?_)
    (isOpen_interior.mem_nhds ((C.mem_interior_iff x).2 hx)), Set.inter_subset_right, ?_⟩
  · rw [← Set.mem_preimage, hΩS]
    exact hxS
  · rintro z ⟨hzΩ, hzW⟩
    obtain ⟨y, rfl, -⟩ := C.exists_of_mem_interior hzW
    refine ⟨y, ?_, rfl⟩
    rw [← hΩS]
    exact hzΩ

/-- Every point of the core outside the boundary subcomplex lies in a triangle, and a point near
it outside the boundary lies in a triangle containing it. -/
private theorem SurfaceCore.exists_face_near {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (x : Fin 3 → ℝ) {y : Fin 3 → ℝ} (hyB : y ∉ C.boundary.space)
    (hxy : x ≠ y) (τ : Finset (Fin 3 → ℝ)) (hτ : τ ∈ C.complex.faces)
    (hxτ : x ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) (hyτ : y ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) :
    ∃ i, x ∈ convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) ∧
      y ∈ convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) := by
  have hτB : τ ∉ C.boundary.faces := fun h => hyB (C.boundary.convexHull_subset_space h hyτ)
  have h2 : 2 ≤ τ.card := by
    by_contra h
    obtain ⟨w, rfl⟩ : ∃ w, τ = {w} := by
      rw [← Finset.card_eq_one]
      have := (C.complex.nonempty_of_mem_faces hτ).card_pos
      omega
    simp only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hxτ hyτ
    exact hxy (hxτ.trans hyτ.symm)
  obtain ⟨i, hi⟩ := C.exists_face_of_card hτ hτB h2
  exact ⟨i, convexHull_mono (by exact_mod_cast hi) hxτ, convexHull_mono (by exact_mod_cast hi) hyτ⟩

/-- Every point of the core outside the boundary subcomplex lies in a triangle. -/
private theorem SurfaceCore.exists_face {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (x : C.complex.space) (hx : x.val ∉ C.boundary.space) :
    ∃ i, x.val ∈ convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) := by
  obtain ⟨O, hO, hxO, hstar⟩ := C.exists_open_star x.val
  obtain ⟨Ω, hΩ, hΩW, hΩS⟩ :=
    C.exists_nhds_of_open x hx (hO.preimage continuous_subtype_val) hxO
  obtain ⟨V, hVΩ, -, -, z, hzV, hzx⟩ := exists_punctured_nhds C.locallyEuclidean _ hΩ
  obtain ⟨y, hyO, rfl⟩ := hΩS z (hVΩ hzV)
  have hyB : y.val ∉ C.boundary.space := (C.mem_interior_iff y).1 (hΩW (hVΩ hzV))
  have hxy : x.val ≠ y.val := fun h => hzx (by rw [Subtype.ext h]; rfl)
  obtain ⟨τ, hτ, hxτ, hyτ⟩ := hstar y.val hyO y.property
  obtain ⟨i, hi, -⟩ := C.exists_face_near x.val hyB hxy τ hτ hxτ hyτ
  exact ⟨i, hi⟩

/-- The image in the surface of the union of a set of triangles is closed. -/
private theorem SurfaceCore.isClosed_image_faces {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (A : Set (Fin C.faceCount)) :
    IsClosed (C.inclusion '' {y : C.complex.space | ∃ a ∈ A,
      y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}) := by
  have := C.hausdorff
  have : CompactSpace C.complex.space := isCompact_iff_compactSpace.1 C.isCompact_space
  have hT : IsClosed {y : C.complex.space | ∃ a ∈ A,
      y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))} := by
    have h : {y : C.complex.space | ∃ a ∈ A,
        y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))} =
        ⋃ a ∈ A, Subtype.val ⁻¹' convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ)) := by
      ext y
      simp
    rw [h]
    exact (Set.toFinite A).isClosed_biUnion fun a _ =>
      (Set.Finite.isCompact_convexHull ℝ (C.faces a).val.finite_toSet).isClosed.preimage
        continuous_subtype_val
  exact (hT.isCompact.image C.inclusion.continuous).isClosed

/-- Two distinct triangles sharing a point outside the boundary subcomplex, other than a given
common vertex, are the two triangles adjacent to an interior edge containing that point. -/
private theorem SurfaceCore.exists_edge_of_inter {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) {a b : Fin C.faceCount} (hab : a ≠ b) {y : Fin 3 → ℝ}
    (hyB : y ∉ C.boundary.space)
    (hya : y ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ)))
    (hyb : y ∈ convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ)))
    (hvert : ∀ w, (C.faces a).val ∩ (C.faces b).val = {w} → w ≠ y) :
    ∃ j : Fin C.edgeCount, (C.edges j).val = (C.faces a).val ∩ (C.faces b).val ∧
      ((dualSource C j = a ∧ dualTarget C j = b) ∨ (dualSource C j = b ∧ dualTarget C j = a)) := by
  classical
  set ρ := (C.faces a).val ∩ (C.faces b).val with hρ
  have hyρ : y ∈ convexHull ℝ (ρ : Set (Fin 3 → ℝ)) := by
    rw [hρ, Finset.coe_inter, ← C.complex.convexHull_inter_convexHull (C.faces a).property.1
      (C.faces b).property.1]
    exact ⟨hya, hyb⟩
  have hρne : ρ.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, convexHull_empty] at hyρ
    exact hyρ
  have hρK : ρ ∈ C.complex.faces :=
    C.complex.down_closed (C.faces a).property.1 Finset.inter_subset_left hρne
  have hρB : ρ ∉ C.boundary.faces := fun h => hyB (C.boundary.convexHull_subset_space h hyρ)
  have hcard3 : ρ.card ≠ 3 := by
    intro h3
    have h1 : ρ = (C.faces a).val := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [h3, (C.faces a).property.2])
    have h2 : ρ = (C.faces b).val := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      (by rw [h3, (C.faces b).property.2])
    exact hab (C.faces.injective (Subtype.ext (h1.symm.trans h2)))
  have hcard1 : ρ.card ≠ 1 := by
    intro h1
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    refine hvert w hw ?_
    rw [hw, Finset.coe_singleton, convexHull_singleton] at hyρ
    exact hyρ.symm
  have hcard2 : ρ.card = 2 := by
    have := C.dimension ρ hρK
    have := hρne.card_pos
    omega
  let j := C.edges.symm ⟨ρ, hρK, hcard2, hρB⟩
  have hj : (C.edges j).val = ρ := by simp [j]
  refine ⟨j, hj, ?_⟩
  have ha := C.adjacent_of_edge_subset j a (hj ▸ Finset.inter_subset_left)
  have hb := C.adjacent_of_edge_subset j b (hj ▸ Finset.inter_subset_right)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr ⟨hb.symm, ha.symm⟩
  · exact absurd (ha.trans hb.symm) hab

/-- A point of the surface near the image of a vertex, approached along the ray from the vertex to
the centre of a triangle containing it, inside a given neighbourhood. -/
private theorem SurfaceCore.exists_ray_mem {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (i : Fin C.faceCount) {v : Fin 3 → ℝ} (hv : v ∈ (C.faces i).val)
    {V : Set U} (hV : V ∈ 𝓝 (C.inclusion ⟨v, C.complex.subset_space (C.faces i).property.1 hv⟩)) :
    ∃ y : C.complex.space, C.inclusion y ∈ V ∧ y.val ≠ v ∧ y.val ∉ C.boundary.space ∧
      y.val ∈ convexHull ℝ ((C.faces i).val : Set (Fin 3 → ℝ)) := by
  let γ := (simplexSegment C.complex _ (C.faces i).property.1
    ⟨v, C.complex.subset_space (C.faces i).property.1 hv⟩
    (simplexCentre C.complex (C.faces i).val (C.faces i).property.1)
    (subset_convexHull ℝ _ hv) (C.faceCentre_mem_face i)).map C.inclusion.continuous
  have hγ : γ ⁻¹' V ∈ 𝓝 (0 : unitInterval) := by
    apply γ.continuous.continuousAt.preimage_mem_nhds
    simpa [γ] using hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hγ
  set t : ℝ := min (ε / 2) 1 with ht
  have ht0 : 0 < t := lt_min (half_pos hε) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  let tI : unitInterval := ⟨t, ht0.le, ht1⟩
  have htV : γ tI ∈ V := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    change |t - 0| < ε
    rw [sub_zero, abs_of_pos ht0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨simplexSegment C.complex _ (C.faces i).property.1 _ _ (subset_convexHull ℝ _ hv)
    (C.faceCentre_mem_face i) tI, htV, ?_, ?_, simplexSegment_mem _ _ _ _ _ _ _ _⟩
  · exact C.ray_ne_vertex i hv ht0 ht1
  · exact C.ray_not_mem_boundary i hv ht0 ht1

/-- The triangles around a vertex outside the boundary subcomplex are connected through the
interior edges at that vertex: a set of triangles at the vertex closed under crossing these
edges contains every triangle at the vertex.  This is where the surface is used: a punctured
neighbourhood of the vertex is connected. -/
private theorem SurfaceCore.vertex_star_connected {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) {v : Fin 3 → ℝ} (hvK : ({v} : Finset (Fin 3 → ℝ)) ∈ C.complex.faces)
    (hvB : v ∉ C.boundary.space) (A : Set (Fin C.faceCount))
    (hA : ∀ a ∈ A, v ∈ (C.faces a).val) {a₀ : Fin C.faceCount} (ha₀ : a₀ ∈ A)
    (hclosed : ∀ j : Fin C.edgeCount, v ∈ (C.edges j).val →
      (dualSource C j ∈ A ↔ dualTarget C j ∈ A))
    {b : Fin C.faceCount} (hb : v ∈ (C.faces b).val) : b ∈ A := by
  classical
  by_contra hbA
  have := C.hausdorff
  let x : C.complex.space := ⟨v, C.complex.vertices_subset_space hvK⟩
  have hvert : ∀ τ ∈ C.complex.faces, v ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)) → v ∈ τ :=
    fun τ hτ h => (C.complex.vertex_mem_convexHull_iff hvK hτ).1 h
  obtain ⟨O, hO, hxO, hstar⟩ := C.exists_open_star v
  obtain ⟨Ω, hΩ, hΩW, hΩS⟩ :=
    C.exists_nhds_of_open x hvB (hO.preimage continuous_subtype_val) hxO
  obtain ⟨V, hVΩ, hV, hVconn, -⟩ := exists_punctured_nhds C.locallyEuclidean _ hΩ
  let P := C.inclusion '' {y : C.complex.space | ∃ a ∈ A,
    y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}
  let Q := C.inclusion '' {y : C.complex.space | ∃ a ∈ {a | a ∉ A ∧ v ∈ (C.faces a).val},
    y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}
  have hpoint : ∀ z ∈ V \ {C.inclusion x}, ∃ y : C.complex.space, C.inclusion y = z ∧
      y.val ≠ v ∧ y.val ∉ C.boundary.space ∧ y.val ∈ O := by
    rintro z ⟨hzV, hzx⟩
    obtain ⟨y, hyO, rfl⟩ := hΩS z (hVΩ hzV)
    refine ⟨y, rfl, fun h => hzx (by rw [show y = x from Subtype.ext h]; exact rfl), ?_, hyO⟩
    exact (C.mem_interior_iff y).1 (hΩW (hVΩ hzV))
  have hcover : V \ {C.inclusion x} ⊆ P ∪ Q := by
    intro z hz
    obtain ⟨y, rfl, hyv, hyB, hyO⟩ := hpoint z hz
    obtain ⟨τ, hτ, hxτ, hyτ⟩ := hstar y.val hyO y.property
    obtain ⟨i, hvi, hyi⟩ := C.exists_face_near v hyB (Ne.symm hyv) τ hτ hxτ hyτ
    have hvi' : v ∈ (C.faces i).val :=
      (C.complex.vertex_mem_convexHull_iff hvK (C.faces i).property.1).1 hvi
    by_cases hiA : i ∈ A
    · exact Or.inl ⟨y, ⟨i, hiA, hyi⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨i, ⟨hiA, hvi'⟩, hyi⟩, rfl⟩
  have hP : (V \ {C.inclusion x} ∩ P).Nonempty := by
    obtain ⟨y, hyV, hyv, hyB, hyi⟩ := C.exists_ray_mem a₀ (hA a₀ ha₀) hV
    exact ⟨C.inclusion y, ⟨hyV, fun h => hyv (congrArg Subtype.val
      (C.embedding.injective h))⟩, y, ⟨a₀, ha₀, hyi⟩, rfl⟩
  have hQ : (V \ {C.inclusion x} ∩ Q).Nonempty := by
    obtain ⟨y, hyV, hyv, hyB, hyi⟩ := C.exists_ray_mem b hb hV
    exact ⟨C.inclusion y, ⟨hyV, fun h => hyv (congrArg Subtype.val
      (C.embedding.injective h))⟩, y, ⟨b, ⟨hbA, hb⟩, hyi⟩, rfl⟩
  obtain ⟨z, hz, ⟨y₁, ⟨a, haA, hya⟩, rfl⟩, ⟨y₂, ⟨b', ⟨hb'A, hvb'⟩, hyb'⟩, hy₂⟩⟩ :=
    isPreconnected_closed_iff.1 hVconn P Q (C.isClosed_image_faces _) (C.isClosed_image_faces _)
      hcover hP hQ
  obtain rfl := C.embedding.injective hy₂
  have hyB : y₂.val ∉ C.boundary.space := (C.mem_interior_iff y₂).1 (hΩW (hVΩ hz.1))
  have hyv : y₂.val ≠ v := fun h => hz.2 (by rw [show y₂ = x from Subtype.ext h]; exact rfl)
  have hab : a ≠ b' := fun h => hb'A (h ▸ haA)
  obtain ⟨j, hj, hjab⟩ := C.exists_edge_of_inter hab hyB hya hyb' (by
    intro w hw hwy
    refine hyv (hwy.symm.trans ?_)
    have : v ∈ (C.faces a).val ∩ (C.faces b').val := Finset.mem_inter.2 ⟨hA a haA, hvb'⟩
    rw [hw, Finset.mem_singleton] at this
    exact this.symm)
  have hvj : v ∈ (C.edges j).val := by
    rw [hj]
    exact Finset.mem_inter.2 ⟨hA a haA, hvb'⟩
  have := hclosed j hvj
  rcases hjab with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht] at this
    exact hb'A (this.1 haA)
  · rw [hs, ht] at this
    exact hb'A (this.2 haA)

/-- The barycentre of a triangle is not in the boundary subcomplex. -/
private theorem SurfaceCore.faceCentre_not_mem_boundary {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) (i : Fin C.faceCount) :
    (simplexCentre C.complex (C.faces i).val (C.faces i).property.1).val ∉ C.boundary.space := by
  obtain ⟨v, hv⟩ := C.complex.nonempty_of_mem_faces (C.faces i).property.1
  have h := C.ray_not_mem_boundary i hv one_pos le_rfl
  simpa [simplexCentre] using h

/-- The two triangles adjacent to an interior edge are adjacent in the dual graph. -/
private theorem dualGraph_adj {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (j : Fin C.edgeCount) : (dualGraph C).Adj (dualSource C j) (dualTarget C j) := by
  simp only [dualGraph, SimpleGraph.fromRel_adj]
  exact ⟨C.adjacent_ne j, Or.inl ⟨j, rfl, rfl⟩⟩

/-- The interior of the image of a surface core is preconnected when the surface is. -/
private theorem SurfaceCore.isPreconnected_interior {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) [PreconnectedSpace U] :
    IsPreconnected (interior (Set.range C.inclusion)) := by
  have h : interior (Set.range C.inclusion) =
      Set.range fun x : U => (C.interiorHomeomorph x).val := by
    ext y
    constructor
    · intro hy
      exact ⟨C.interiorHomeomorph.symm ⟨y, hy⟩, by simp⟩
    · rintro ⟨x, rfl⟩
      exact (C.interiorHomeomorph x).property
  rw [h]
  exact isPreconnected_range (continuous_subtype_val.comp C.interiorHomeomorph.continuous)

/-- The dual graph of a surface core of a connected surface is connected: the triangles
reachable from the root and the others would cover the interior of the core by two disjoint
closed sets, since two triangles meet outside the boundary only along an interior edge or at a
vertex, around which the triangles are connected through interior edges. -/
private theorem SurfaceCore.dualGraph_reachable {U : Type} [TopologicalSpace U]
    (C : SurfaceCore U) [PreconnectedSpace U] (i : Fin C.faceCount) :
    (dualGraph C).Reachable (dualRoot C) i := by
  classical
  by_contra hi
  let A : Set (Fin C.faceCount) := {a | (dualGraph C).Reachable (dualRoot C) a}
  let P := C.inclusion '' {y : C.complex.space | ∃ a ∈ A,
    y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}
  let Q := C.inclusion '' {y : C.complex.space | ∃ a ∈ Aᶜ,
    y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}
  have hcover : interior (Set.range C.inclusion) ⊆ P ∪ Q := by
    intro z hz
    obtain ⟨y, rfl, hyB⟩ := C.exists_of_mem_interior hz
    obtain ⟨a, ha⟩ := C.exists_face y hyB
    by_cases haA : a ∈ A
    · exact Or.inl ⟨y, ⟨a, haA, ha⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨a, haA, ha⟩, rfl⟩
  have hcentre : ∀ a, C.inclusion (simplexCentre C.complex (C.faces a).val
      (C.faces a).property.1) ∈ interior (Set.range C.inclusion) := fun a =>
    (C.mem_interior_iff _).2 (C.faceCentre_not_mem_boundary a)
  have hP : (interior (Set.range C.inclusion) ∩ P).Nonempty :=
    ⟨_, hcentre (dualRoot C), _, ⟨dualRoot C, SimpleGraph.Reachable.refl _,
      C.faceCentre_mem_face _⟩, rfl⟩
  have hQ : (interior (Set.range C.inclusion) ∩ Q).Nonempty :=
    ⟨_, hcentre i, _, ⟨i, hi, C.faceCentre_mem_face _⟩, rfl⟩
  obtain ⟨z, hz, ⟨y₁, ⟨a, haA, hya⟩, rfl⟩, ⟨y₂, ⟨b, hbA, hyb⟩, hy₂⟩⟩ :=
    isPreconnected_closed_iff.1 C.isPreconnected_interior P Q (C.isClosed_image_faces _)
      (C.isClosed_image_faces _) hcover hP hQ
  obtain rfl := C.embedding.injective hy₂
  have hyB : y₂.val ∉ C.boundary.space := (C.mem_interior_iff y₂).1 hz
  have hab : a ≠ b := fun h => hbA (h ▸ haA)
  by_cases hvert : ∃ w, (C.faces a).val ∩ (C.faces b).val = {w} ∧ w = y₂.val
  · obtain ⟨w, hw, hwy⟩ := hvert
    have hwab : w ∈ (C.faces a).val ∩ (C.faces b).val := by rw [hw]; exact Finset.mem_singleton_self w
    have hwK : ({w} : Finset (Fin 3 → ℝ)) ∈ C.complex.faces :=
      C.complex.down_closed (C.faces a).property.1
        (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hwab).1) (Finset.singleton_nonempty w)
    have hwB : w ∉ C.boundary.space := hwy ▸ hyB
    have := C.vertex_star_connected hwK hwB {a' | a' ∈ A ∧ w ∈ (C.faces a').val}
      (fun a' ha' => ha'.2) ⟨haA, (Finset.mem_inter.1 hwab).1⟩ (fun j hj => by
        have hs := C.edge_subset_face j (dualSource C j) (Or.inl rfl) hj
        have ht := C.edge_subset_face j (dualTarget C j) (Or.inr rfl) hj
        constructor
        · rintro ⟨hA, -⟩
          exact ⟨hA.trans (dualGraph_adj C j).reachable, ht⟩
        · rintro ⟨hA, -⟩
          exact ⟨hA.trans (dualGraph_adj C j).symm.reachable, hs⟩)
      (Finset.mem_inter.1 hwab).2
    exact hbA this.1
  · push Not at hvert
    obtain ⟨j, -, hjab⟩ := C.exists_edge_of_inter hab hyB hya hyb hvert
    rcases hjab with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact hbA (haA.trans (hs ▸ ht ▸ (dualGraph_adj C j).reachable))
    · exact hbA (haA.trans (hs ▸ ht ▸ (dualGraph_adj C j).symm.reachable))

/-! ## Trivial labels along the dual tree and connectivity -/

private theorem dualTreePathAux_eq {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    [PathConnectedSpace U] (x : U) (n : ℕ) (i : Fin C.faceCount)
    (hr : (dualGraph C).Reachable (dualRoot C) i) (hd : (dualGraph C).dist (dualRoot C) i = n) :
    dualTreePathAux C x n i hr hd = dualTreePaths C x i := by
  subst hd
  simp only [dualTreePaths, dif_pos hr]

private theorem trans_coe_eq {Y : Type} [TopologicalSpace Y] {a b c a' b' c' : Y}
    (γ : Path a b) (δ : Path b c) (γ' : Path a' b') (δ' : Path b' c')
    (h1 : (γ : C(unitInterval, Y)) = γ') (h2 : (δ : C(unitInterval, Y)) = δ') :
    ((γ.trans δ : Path a c) : C(unitInterval, Y)) = ((γ'.trans δ' : Path a' c') : C(unitInterval, Y)) := by
  ext t
  change (γ.trans δ) t = (γ'.trans δ') t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact congrArg (fun f : C(unitInterval, Y) => f _) h1
  · exact congrArg (fun f : C(unitInterval, Y) => f _) h2

/-- A dual edge whose target path is the source path followed by the dual crossing has trivial
label. -/
private theorem dualLabel_eq_one_of_trans {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i)) (j : Fin C.edgeCount)
    (h : (paths (dualTarget C j) : C(unitInterval, U)) =
      ((paths (dualSource C j)).trans (dualCrossing C j) : C(unitInterval, U))) :
    dualLabel U C p hp e₀ paths j = 1 := by
  have key := dualCrossing_lift U C p hp e₀ paths j (path_zero_eq _ rfl)
    (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) (path_zero_eq _ rfl)
  have hF : hp.isCoveringMap.liftPath (paths (dualTarget C j)) e₀ (path_zero_eq _ rfl) 1 =
      hp.isCoveringMap.liftPath (dualCrossing C j)
        (hp.isCoveringMap.liftPath (paths (dualSource C j)) e₀ (path_zero_eq _ rfl) 1)
        (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 := by
    rw [liftPath_congr hp.isCoveringMap h e₀ _ (path_zero_eq _ rfl)]
    exact liftPath_trans_one hp.isCoveringMap _ _ _ _ _ _
  rw [← hF] at key
  have := hp.isCancelSMul
  have h1 : (dualLabel U C p hp e₀ paths j)⁻¹ = 1 :=
    IsCancelSMul.right_cancel _ _ _ (key.symm.trans (one_smul G _).symm)
  rw [inv_eq_one] at h1
  exact h1

/-- A dual edge whose source path is the target path followed by the reversed dual crossing has
trivial label. -/
private theorem dualLabel_eq_one_of_symm {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i)) (j : Fin C.edgeCount)
    (h : (paths (dualSource C j) : C(unitInterval, U)) =
      ((paths (dualTarget C j)).trans (dualCrossing C j).symm : C(unitInterval, U))) :
    dualLabel U C p hp e₀ paths j = 1 := by
  have key := dualCrossing_lift U C p hp e₀ paths j (path_zero_eq _ rfl)
    (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) (path_zero_eq _ rfl)
  set F := hp.isCoveringMap.liftPath (paths (dualTarget C j)) e₀ (path_zero_eq _ rfl) 1 with hFdef
  have hS : hp.isCoveringMap.liftPath (paths (dualSource C j)) e₀ (path_zero_eq _ rfl) 1 =
      hp.isCoveringMap.liftPath (dualCrossing C j).symm F
        (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 := by
    rw [liftPath_congr hp.isCoveringMap h e₀ _ (path_zero_eq _ rfl)]
    exact liftPath_trans_one hp.isCoveringMap _ _ _ _ _ _
  have hback : hp.isCoveringMap.liftPath (dualCrossing C j)
      (hp.isCoveringMap.liftPath (dualCrossing C j).symm F
        (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1)
      (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 = F := by
    have := liftPath_symm_one hp.isCoveringMap (dualCrossing C j).symm F
      (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm)
      (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm)
    exact (congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      (liftPath_congr hp.isCoveringMap (by rw [Path.symm_symm]) _ _ _)).trans this
  have hF : F = (dualLabel U C p hp e₀ paths j)⁻¹ • F :=
    hback.symm.trans ((congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      (liftPath_point_congr hp.isCoveringMap _ hS.symm _ _)).trans key)
  have := hp.isCancelSMul
  have h1 : (dualLabel U C p hp e₀ paths j)⁻¹ = 1 :=
    IsCancelSMul.right_cancel _ _ _ (hF.symm.trans (one_smul G _).symm)
  rw [inv_eq_one] at h1
  exact h1

/-- The edge to the parent of a triangle in the breadth-first dual tree has trivial label for the
tree paths. -/
private theorem dualTreeParent_label {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    [PathConnectedSpace U] (i : Fin C.faceCount) (hr : (dualGraph C).Reachable (dualRoot C) i)
    (n : ℕ) (hd : (dualGraph C).dist (dualRoot C) i = n + 1) :
    dualLabel U C p hp e₀ (dualTreePaths C (p e₀)) (exists_dualParent C i hr n hd).choose.1 = 1 := by
  have hspec := (exists_dualParent C i hr n hd).choose_spec
  have hPi : dualTreePaths C (p e₀) i = dualTreePathAux C (p e₀) (n + 1) i hr hd :=
    (dualTreePathAux_eq C (p e₀) (n + 1) i hr hd).symm
  rw [dualTreePathAux] at hPi
  split_ifs at hPi with h
  · rw [dualTreePathAux_eq] at hPi
    apply dualLabel_eq_one_of_trans
    have e1 : (dualTreePaths C (p e₀) (dualTarget C (exists_dualParent C i hr n hd).choose.1) :
        C(unitInterval, U)) = (dualTreePaths C (p e₀) i : C(unitInterval, U)) := by
      rw [h.2]
    rw [e1, hPi]
    exact trans_coe_eq _ _ _ _ (by rw [h.1]) rfl
  · rw [dualTreePathAux_eq] at hPi
    have h' := hspec.2.2.resolve_left h
    apply dualLabel_eq_one_of_symm
    have e1 : (dualTreePaths C (p e₀) (dualSource C (exists_dualParent C i hr n hd).choose.1) :
        C(unitInterval, U)) = (dualTreePaths C (p e₀) i : C(unitInterval, U)) := by
      rw [h'.1]
    rw [e1, hPi]
    exact trans_coe_eq _ _ _ _ (by rw [h'.2]) rfl

/-- For the paths along the breadth-first dual tree, the edges of trivial label connect all the
triangles: the dual graph is connected, and every triangle is joined to its parent by an edge of
trivial label. -/
theorem dualTreeLabel_connected {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E) :
    letI : PathConnectedSpace U :=
      hp.toIsQuotientMap.surjective.pathConnectedSpace hp.toIsQuotientMap.continuous
    let label := dualLabel U C p hp e₀ (dualTreePaths C (p e₀))
    ∀ i j : Fin C.faceCount, Relation.ReflTransGen
      (fun a b => ∃ e : Fin C.edgeCount, label e = 1 ∧
        ((dualSource C e = a ∧ dualTarget C e = b) ∨
         (dualSource C e = b ∧ dualTarget C e = a))) i j := by
  let _ : PathConnectedSpace U :=
    hp.toIsQuotientMap.surjective.pathConnectedSpace hp.toIsQuotientMap.continuous
  intro label
  set R := fun a b => ∃ e : Fin C.edgeCount, label e = 1 ∧
    ((dualSource C e = a ∧ dualTarget C e = b) ∨ (dualSource C e = b ∧ dualTarget C e = a))
  have hsymm : ∀ a b, R a b → R b a := by
    rintro a b ⟨e, he, h | h⟩
    exacts [⟨e, he, Or.inr h⟩, ⟨e, he, Or.inl h⟩]
  have hroot : ∀ n i (hr : (dualGraph C).Reachable (dualRoot C) i),
      (dualGraph C).dist (dualRoot C) i = n → Relation.ReflTransGen R (dualRoot C) i := by
    intro n
    induction n with
    | zero =>
      intro i hr hd
      rw [hr.dist_eq_zero_iff.1 hd]
    | succ n ih =>
      intro i hr hd
      have hspec := (exists_dualParent C i hr n hd).choose_spec
      refine (ih _ hspec.1 hspec.2.1).tail ⟨_, dualTreeParent_label U C p hp e₀ i hr n hd, ?_⟩
      rcases hspec.2.2 with h | h
      exacts [Or.inl h, Or.inr h]
  have hsymm' : ∀ a b, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm _ _ hbc) ih
  intro i j
  have hi := hroot _ i (C.dualGraph_reachable i) rfl
  have hj := hroot _ j (C.dualGraph_reachable j) rfl
  exact (hsymm' _ _ hi).trans hj

/-! ## The labels generate the deck group -/

section Generation

variable {X : TopCat.{0}} {U : Opens X} (C : SurfaceCore U)
  {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
  {p : E → U} (hp : IsQuotientCoveringMap p G) (e₀ : E)
  (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i))

/-- The points of the space of a surface core lying in a given triangle. -/
private abbrev FaceSpace (a : Fin C.faceCount) :=
  {y : C.complex.space // y.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ))}

/-- The radial contraction of a triangle onto its centre, mapped into the surface. -/
private def triangleHomotopy (a : Fin C.faceCount) : C(unitInterval × FaceSpace C a, U) where
  toFun q := C.inclusion ⟨(1 - (q.1 : ℝ)) •
      (simplexCentre C.complex (C.faces a).val (C.faces a).property.1).val + (q.1 : ℝ) • q.2.val.val,
    C.complex.convexHull_subset_space (C.faces a).property.1
      (convex_convexHull ℝ _ (C.faceCentre_mem_face a) q.2.property (by linarith [q.1.2.2])
        q.1.2.1 (by ring))⟩
  continuous_toFun := by
    refine C.inclusion.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop

/-- The end of the lifted path to the centre of a triangle. -/
private def faceLift (a : Fin C.faceCount) : E :=
  hp.isCoveringMap.liftPath (paths a) e₀ (path_zero_eq _ rfl) 1

private theorem faceLift_proj (a : Fin C.faceCount) :
    p (faceLift C hp e₀ paths a) = coreFaceCentre C a :=
  liftPath_apply_one hp.isCoveringMap _ _ _

private theorem triangleHomotopy_zero (a : Fin C.faceCount) (y : FaceSpace C a) :
    triangleHomotopy C a (0, y) =
      p ((ContinuousMap.const (FaceSpace C a) (faceLift C hp e₀ paths a)) y) := by
  change _ = p (faceLift C hp e₀ paths a)
  rw [faceLift_proj C hp e₀ paths a]
  change C.inclusion _ = C.inclusion _
  congr 1
  ext1
  simp

/-- The lift of a triangle through the covering, through the end of the lifted path to its
centre: the end of the lift of the radial segment from the centre. -/
private def triLift (a : Fin C.faceCount) (y : FaceSpace C a) : E :=
  hp.isCoveringMap.liftHomotopy (triangleHomotopy C a)
    (ContinuousMap.const _ (faceLift C hp e₀ paths a))
    (triangleHomotopy_zero C hp e₀ paths a) (1, y)

private theorem continuous_triLift (a : Fin C.faceCount) :
    Continuous (triLift C hp e₀ paths a) :=
  (ContinuousMap.continuous _).comp (Continuous.prodMk_right 1)

private theorem triLift_proj (a : Fin C.faceCount) (y : FaceSpace C a) :
    p (triLift C hp e₀ paths a y) = C.inclusion y.val := by
  have h := congrFun (hp.isCoveringMap.liftHomotopy_lifts (triangleHomotopy C a)
    (ContinuousMap.const _ (faceLift C hp e₀ paths a)) (triangleHomotopy_zero C hp e₀ paths a)) (1, y)
  refine h.trans ?_
  change C.inclusion _ = C.inclusion _
  congr 1
  ext1
  simp

/-- A path in a triangle lifts, from the lift of the triangle at its start, to the lift of the
triangle along it. -/
private theorem triLift_path (a : Fin C.faceCount) {y₁ y₂ : C.complex.space} (γ : Path y₁ y₂)
    (hγ : ∀ t, (γ t).val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ)))
    (h₀ : ((γ.map C.inclusion.continuous : Path _ _) : C(unitInterval, U)) 0 =
      p (triLift C hp e₀ paths a ⟨y₁, γ.source ▸ hγ 0⟩)) :
    hp.isCoveringMap.liftPath (γ.map C.inclusion.continuous)
      (triLift C hp e₀ paths a ⟨y₁, γ.source ▸ hγ 0⟩) h₀ 1 =
      triLift C hp e₀ paths a ⟨y₂, γ.target ▸ hγ 1⟩ := by
  have hΓ : (fun t => triLift C hp e₀ paths a ⟨γ t, hγ t⟩) =
      hp.isCoveringMap.liftPath (γ.map C.inclusion.continuous)
        (triLift C hp e₀ paths a ⟨y₁, γ.source ▸ hγ 0⟩) h₀ := by
    refine (hp.isCoveringMap.eq_liftPath_iff _).2 ⟨?_, ?_, ?_⟩
    · exact (continuous_triLift C hp e₀ paths a).comp
        (Continuous.subtype_mk γ.continuous _)
    · funext t
      exact triLift_proj C hp e₀ paths a _
    · simp only [Path.source]
  rw [← hΓ]
  simp only [Path.target]

/-- The lift of a triangle at its centre is the end of the lifted path to the centre. -/
private theorem triLift_centre (a : Fin C.faceCount) :
    triLift C hp e₀ paths a ⟨simplexCentre C.complex (C.faces a).val (C.faces a).property.1,
      C.faceCentre_mem_face a⟩ = faceLift C hp e₀ paths a := by
  have hconst : hp.isCoveringMap.liftPath (ContinuousMap.const unitInterval (coreFaceCentre C a))
      (faceLift C hp e₀ paths a) (faceLift_proj C hp e₀ paths a).symm 1 =
      faceLift C hp e₀ paths a := by
    rw [hp.isCoveringMap.liftPath_const (faceLift_proj C hp e₀ paths a).symm]
    rfl
  refine Eq.trans ?_ hconst
  exact congrArg (fun Γ : C(unitInterval, E) => Γ 1) (liftPath_congr hp.isCoveringMap
    (by
      refine ContinuousMap.ext fun t => ?_
      change C.inclusion _ = C.inclusion _
      congr 1
      ext1
      change (1 - (t : ℝ)) • (simplexCentre C.complex (C.faces a).val (C.faces a).property.1).val +
        (t : ℝ) • (simplexCentre C.complex (C.faces a).val (C.faces a).property.1).val = _
      rw [← add_smul, sub_add_cancel, one_smul]) _ _ _)

/-- The barycentre of an interior edge lies in the edge. -/
private theorem SurfaceCore.edgeCentre_mem_edge {U : Type} [TopologicalSpace U] (C : SurfaceCore U)
    (j : Fin C.edgeCount) :
    (simplexCentre C.complex (C.edges j).val (C.edges j).property.1).val ∈
      convexHull ℝ ((C.edges j).val : Set (Fin 3 → ℝ)) := by
  have h := Finset.centerMass_mem_convexHull (R := ℝ) (C.edges j).val (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one)
    (by simpa using C.complex.nonempty_of_mem_faces (C.edges j).property.1) (fun v hv => hv)
  simpa [Finset.centerMass, simplexCentre] using h

/-- The lifts of the two triangles adjacent to an interior edge agree on the edge up to the
inverse of its label. -/
private theorem triLift_edge [PathConnectedSpace E] (j : Fin C.edgeCount) (y : C.complex.space)
    (hy : y.val ∈ convexHull ℝ ((C.edges j).val : Set (Fin 3 → ℝ))) :
    triLift C hp e₀ paths (dualSource C j)
        ⟨y, convexHull_mono (by exact_mod_cast C.edge_subset_face j _ (Or.inl rfl)) hy⟩ =
      (dualLabel U C p hp e₀ paths j)⁻¹ • triLift C hp e₀ paths (dualTarget C j)
        ⟨y, convexHull_mono (by exact_mod_cast C.edge_subset_face j _ (Or.inr rfl)) hy⟩ := by
  have cov := hp.isCoveringMap
  set s := dualSource C j
  set t := dualTarget C j
  set m := simplexCentre C.complex (C.edges j).val (C.edges j).property.1
  have hms : m.val ∈ convexHull ℝ ((C.faces s).val : Set (Fin 3 → ℝ)) :=
    C.edgeCentre_mem_face j s (Or.inl rfl)
  have hmt : m.val ∈ convexHull ℝ ((C.faces t).val : Set (Fin 3 → ℝ)) :=
    C.edgeCentre_mem_face j t (Or.inr rfl)
  set seg_s := simplexSegment C.complex _ (C.faces s).property.1 _ m (C.faceCentre_mem_face s) hms
  set seg_t := simplexSegment C.complex _ (C.faces t).property.1 m _ hmt (C.faceCentre_mem_face t)
  have hcross : dualCrossing C j = (seg_s.map C.inclusion.continuous).trans
      (seg_t.map C.inclusion.continuous) := Path.map_trans _ _ _
  -- the lift of the first half of the crossing ends at the lift of the source triangle at `m`
  have hfirst : hp.isCoveringMap.liftPath (seg_s.map C.inclusion.continuous)
      (faceLift C hp e₀ paths s) (path_zero_eq _ (faceLift_proj C hp e₀ paths s).symm) 1 =
      triLift C hp e₀ paths s ⟨m, hms⟩ := by
    rw [liftPath_point_congr hp.isCoveringMap _ (triLift_centre C hp e₀ paths s).symm _
      (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths]))]
    exact triLift_path C hp e₀ paths s seg_s (simplexSegment_mem _ _ _ _ _ _ _) _
  obtain ⟨k, hk⟩ := hp.apply_eq_iff_mem_orbit.1 (show p (triLift C hp e₀ paths s ⟨m, hms⟩) =
      p (triLift C hp e₀ paths t ⟨m, hmt⟩) by rw [triLift_proj C hp e₀ paths, triLift_proj C hp e₀ paths])
  change k • triLift C hp e₀ paths t ⟨m, hmt⟩ = triLift C hp e₀ paths s ⟨m, hms⟩ at hk
  have hsecond : hp.isCoveringMap.liftPath (seg_t.map C.inclusion.continuous)
      (triLift C hp e₀ paths s ⟨m, hms⟩) (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths])) 1 =
      k • faceLift C hp e₀ paths t := by
    rw [liftPath_point_congr hp.isCoveringMap _ hk.symm _
      (path_zero_eq _ (by rw [hp.map_smul, triLift_proj C hp e₀ paths])),
      liftPath_smul_one hp _ _ _ (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths])),
      triLift_path C hp e₀ paths t seg_t (simplexSegment_mem _ _ _ _ _ _ _) _,
      triLift_centre]
  have hcrossing := dualCrossing_lift U C p hp e₀ paths j (path_zero_eq _ rfl)
    (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) (path_zero_eq _ rfl)
  have hlift : hp.isCoveringMap.liftPath (dualCrossing C j)
      (hp.isCoveringMap.liftPath (paths s) e₀ (path_zero_eq _ rfl) 1)
      (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm) 1 =
      k • faceLift C hp e₀ paths t := by
    refine (congrArg (fun Γ : C(unitInterval, E) => Γ 1) (liftPath_congr hp.isCoveringMap
      (congrArg (fun γ : Path _ _ => (γ : C(unitInterval, U))) hcross) _ _
      (path_zero_eq _ (faceLift_proj C hp e₀ paths s).symm))).trans ?_
    refine (liftPath_trans_one hp.isCoveringMap _ _ _ _
      (path_zero_eq _ (faceLift_proj C hp e₀ paths s).symm)
      (path_zero_eq _ (liftPath_apply_one hp.isCoveringMap _ _ _).symm)).trans ?_
    exact (congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      (liftPath_point_congr hp.isCoveringMap _ hfirst _ _)).trans hsecond
  have hkl : k = (dualLabel U C p hp e₀ paths j)⁻¹ := by
    have := hp.isCancelSMul
    exact IsCancelSMul.right_cancel _ _ (faceLift C hp e₀ paths t)
      (hlift.symm.trans hcrossing)
  -- along the edge both lifts follow the lifts of the segment from `m`
  set δ := simplexSegment C.complex _ (C.edges j).property.1 m y
    (C.edgeCentre_mem_edge j) hy
  have hδ : ∀ τ, (δ τ).val ∈ convexHull ℝ ((C.edges j).val : Set (Fin 3 → ℝ)) :=
    simplexSegment_mem _ _ _ _ _ _ _
  have hδs : ∀ τ, (δ τ).val ∈ convexHull ℝ ((C.faces s).val : Set (Fin 3 → ℝ)) := fun τ =>
    convexHull_mono (by exact_mod_cast C.edge_subset_face j _ (Or.inl rfl)) (hδ τ)
  have hδt : ∀ τ, (δ τ).val ∈ convexHull ℝ ((C.faces t).val : Set (Fin 3 → ℝ)) := fun τ =>
    convexHull_mono (by exact_mod_cast C.edge_subset_face j _ (Or.inr rfl)) (hδ τ)
  have h1 := triLift_path C hp e₀ paths s δ hδs (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths]))
  have h2 := triLift_path C hp e₀ paths t δ hδt (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths]))
  rw [← hkl]
  refine h1.symm.trans ?_
  rw [liftPath_point_congr hp.isCoveringMap _ hk.symm _
    (path_zero_eq _ (by rw [hp.map_smul, triLift_proj C hp e₀ paths])),
    liftPath_smul_one hp _ _ _ (path_zero_eq _ (by rw [triLift_proj C hp e₀ paths])), h2]

/-- At a point outside the boundary subcomplex, the lifts of any two triangles containing it
differ by an element of the subgroup generated by the labels. -/
private theorem triLift_consistent [PathConnectedSpace E] (x : C.complex.space)
    (hxB : x.val ∉ C.boundary.space) (a b : Fin C.faceCount)
    (ha : x.val ∈ convexHull ℝ ((C.faces a).val : Set (Fin 3 → ℝ)))
    (hb : x.val ∈ convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ))) :
    ∃ h ∈ Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths)),
      triLift C hp e₀ paths a ⟨x, ha⟩ = h • triLift C hp e₀ paths b ⟨x, hb⟩ := by
  classical
  set H := Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths))
  have hlab : ∀ j, dualLabel U C p hp e₀ paths j ∈ H := fun j =>
    Subgroup.subset_closure ⟨j, rfl⟩
  by_cases hab : a = b
  · subst hab
    exact ⟨1, H.one_mem, (one_smul G _).symm⟩
  by_cases hvert : ∃ w, (C.faces a).val ∩ (C.faces b).val = {w} ∧ w = x.val
  · obtain ⟨w, hw, rfl⟩ := hvert
    have hwab : x.val ∈ (C.faces a).val ∩ (C.faces b).val := by
      rw [hw]
      exact Finset.mem_singleton_self _
    have hwK : ({x.val} : Finset (Fin 3 → ℝ)) ∈ C.complex.faces :=
      C.complex.down_closed (C.faces a).property.1
        (Finset.singleton_subset_iff.2 (Finset.mem_inter.1 hwab).1) (Finset.singleton_nonempty _)
    let A : Set (Fin C.faceCount) := {a' | ∃ ha' : x.val ∈ (C.faces a').val, ∃ h ∈ H,
      triLift C hp e₀ paths a' ⟨x, subset_convexHull ℝ _ ha'⟩ = h • triLift C hp e₀ paths b ⟨x, hb⟩}
    have hbA : b ∈ A := ⟨(Finset.mem_inter.1 hwab).2, 1, H.one_mem, (one_smul G _).symm⟩
    have hmem := C.vertex_star_connected hwK hxB A (fun a' ha' => ha'.1) hbA (fun j hj => by
      have hxe : x.val ∈ convexHull ℝ ((C.edges j).val : Set (Fin 3 → ℝ)) :=
        subset_convexHull ℝ _ hj
      have hedge := triLift_edge C hp e₀ paths j x hxe
      have hs := C.edge_subset_face j (dualSource C j) (Or.inl rfl) hj
      have ht := C.edge_subset_face j (dualTarget C j) (Or.inr rfl) hj
      constructor
      · intro hA
        obtain ⟨_, h, hH, hh⟩ := (id hA : dualSource C j ∈ A)
        refine ⟨ht, dualLabel U C p hp e₀ paths j * h, H.mul_mem (hlab j) hH, ?_⟩
        rw [mul_smul, ← hh, hedge, smul_inv_smul]
      · intro hA
        obtain ⟨_, h, hH, hh⟩ := (id hA : dualTarget C j ∈ A)
        refine ⟨hs, (dualLabel U C p hp e₀ paths j)⁻¹ * h, H.mul_mem (H.inv_mem (hlab j)) hH, ?_⟩
        rw [mul_smul, ← hh]
        exact hedge) (Finset.mem_inter.1 hwab).1
    obtain ⟨_, h, hH, hh⟩ := (id hmem : a ∈ A)
    exact ⟨h, hH, hh⟩
  · push Not at hvert
    obtain ⟨j, hj, hjab⟩ := C.exists_edge_of_inter hab hxB ha hb hvert
    have hxe : x.val ∈ convexHull ℝ ((C.edges j).val : Set (Fin 3 → ℝ)) := by
      rw [hj, Finset.coe_inter, ← C.complex.convexHull_inter_convexHull (C.faces a).property.1
        (C.faces b).property.1]
      exact ⟨ha, hb⟩
    have hedge := triLift_edge C hp e₀ paths j x hxe
    rcases hjab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, H.inv_mem (hlab j), hedge⟩
    · refine ⟨dualLabel U C p hp e₀ paths j, hlab j, ?_⟩
      rw [hedge, smul_inv_smul]

/-- The coset, modulo the subgroup generated by the labels, of the deck element carrying a lift
of a triangle to a point of the total space over the interior of the core. -/
private def coreCoset [PathConnectedSpace E] (e : E) :
    G ⧸ Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths)) :=
  open Classical in
  if h : ∃ q : Fin C.faceCount × G, ∃ x : FaceSpace C q.1, x.val.val ∉ C.boundary.space ∧
      e = q.2 • triLift C hp e₀ paths q.1 x then
    (h.choose.2 : G ⧸ _)
  else ((1 : G) : G ⧸ _)

private theorem coset_unique [PathConnectedSpace E] (a : Fin C.faceCount) (x : FaceSpace C a)
    (g : G) (b : Fin C.faceCount) (k : G) (x' : FaceSpace C b)
    (hx'B : x'.val.val ∉ C.boundary.space)
    (hx' : g • triLift C hp e₀ paths a x = k • triLift C hp e₀ paths b x') :
    ((k : G) : G ⧸ Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths))) = (g : G ⧸ _) := by
  have hproj : C.inclusion x.val = C.inclusion x'.val := by
    have := congrArg p hx'
    rwa [hp.map_smul, hp.map_smul, triLift_proj C hp e₀ paths,
      triLift_proj C hp e₀ paths] at this
  have hxx' : x.val = x'.val := C.embedding.injective hproj
  obtain ⟨h, hH, hh⟩ := triLift_consistent C hp e₀ paths x'.val hx'B b a x'.property
    (hxx' ▸ x.property)
  have hT : triLift C hp e₀ paths a ⟨x'.val, hxx' ▸ x.property⟩ = triLift C hp e₀ paths a x := by
    congr 1
    exact Subtype.ext hxx'.symm
  have hx'' : triLift C hp e₀ paths b x' = h • triLift C hp e₀ paths a x := by
    rw [← hT]
    exact hh
  have hcancel : g = k * h := by
    have := hp.isCancelSMul
    refine IsCancelSMul.right_cancel _ _ (triLift C hp e₀ paths a x) ?_
    rw [mul_smul, ← hx'']
    exact hx'
  rw [QuotientGroup.eq, hcancel, inv_mul_cancel_left]
  exact hH

private theorem coreCoset_eq [PathConnectedSpace E] (a : Fin C.faceCount) (x : FaceSpace C a)
    (hxB : x.val.val ∉ C.boundary.space) (g : G) :
    coreCoset C hp e₀ paths (g • triLift C hp e₀ paths a x) = (g : G ⧸ _) := by
  have hex : ∃ q : Fin C.faceCount × G, ∃ x' : FaceSpace C q.1, x'.val.val ∉ C.boundary.space ∧
      g • triLift C hp e₀ paths a x = q.2 • triLift C hp e₀ paths q.1 x' := ⟨(a, g), x, hxB, rfl⟩
  rw [coreCoset, dif_pos hex]
  obtain ⟨x', hx'B, hx'⟩ := hex.choose_spec
  exact coset_unique C hp e₀ paths a x g _ _ x' hx'B hx'

private theorem coreCoset_locally [PathConnectedSpace E] (a : Fin C.faceCount) (x : FaceSpace C a)
    (hxB : x.val.val ∉ C.boundary.space) (g : G) :
    ∃ V ∈ 𝓝 (g • triLift C hp e₀ paths a x), ∀ e' ∈ V,
      p e' ∈ interior (Set.range C.inclusion) →
        coreCoset C hp e₀ paths e' = coreCoset C hp e₀ paths (g • triLift C hp e₀ paths a x) := by
  classical
  set H := Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths))
  set e := g • triLift C hp e₀ paths a x with he
  obtain ⟨D, hD, hDdisj⟩ := hp.disjoint e
  have hu : ∀ b : Fin C.faceCount, ∃ u ∈ 𝓝 x.val, ∀ y : FaceSpace C b, y.val ∈ u →
      ∃ k : G, (k : G ⧸ H) = (g : G ⧸ H) ∧ k • triLift C hp e₀ paths b y ∈ D := by
    intro b
    by_cases hb : x.val.val ∈ convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ))
    · obtain ⟨h, hH, hh⟩ := triLift_consistent C hp e₀ paths x.val hxB a b x.property hb
      have hcont : Continuous fun y : FaceSpace C b => (g * h) • triLift C hp e₀ paths b y :=
        (hp.continuous_const_smul (g * h)).comp (continuous_triLift C hp e₀ paths b)
      have hval : (g * h) • triLift C hp e₀ paths b ⟨x.val, hb⟩ = e := by
        rw [mul_smul, ← hh]
      have hmem : (fun y : FaceSpace C b => (g * h) • triLift C hp e₀ paths b y) ⁻¹' D ∈
          𝓝 (⟨x.val, hb⟩ : FaceSpace C b) :=
        hcont.continuousAt.preimage_mem_nhds (hval ▸ hD)
      obtain ⟨u, hu, husub⟩ := (mem_nhds_subtype _ _ _).1 hmem
      refine ⟨u, hu, fun y hy => ⟨g * h, ?_, husub hy⟩⟩
      rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact H.inv_mem hH
    · refine ⟨(Subtype.val ⁻¹' convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ)))ᶜ,
        ((Set.Finite.isCompact_convexHull ℝ (C.faces b).val.finite_toSet).isClosed.preimage
          continuous_subtype_val).isOpen_compl.mem_nhds hb, fun y hy => absurd y.property hy⟩
  choose u hu hu' using hu
  obtain ⟨O, hO, hxO, hstar⟩ := C.exists_open_star x.val.val
  set N := (⋂ b, u b) ∩ Subtype.val ⁻¹' O
  have hN : N ∈ 𝓝 x.val := Filter.inter_mem (Filter.iInter_mem.2 hu)
    ((hO.preimage continuous_subtype_val).mem_nhds hxO)
  obtain ⟨Ω, hΩ, hΩW, hΩS⟩ := C.exists_nhds_of_open x.val hxB isOpen_interior
    (mem_interior_iff_mem_nhds.2 hN)
  have hpe : p e = C.inclusion x.val := by rw [he, hp.map_smul, triLift_proj C hp e₀ paths]
  refine ⟨D ∩ p ⁻¹' Ω, Filter.inter_mem hD
    (hp.continuous.continuousAt.preimage_mem_nhds (hpe ▸ hΩ)), ?_⟩
  rintro e' ⟨he'D, he'Ω⟩ -
  obtain ⟨y, hyN, hye'⟩ := hΩS _ he'Ω
  have hyN' := interior_subset hyN
  have hyB : y.val ∉ C.boundary.space := (C.mem_interior_iff y).1 (hye' ▸ hΩW he'Ω)
  obtain ⟨b, hxb, hyb⟩ : ∃ b, x.val.val ∈ convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ)) ∧
      y.val ∈ convexHull ℝ ((C.faces b).val : Set (Fin 3 → ℝ)) := by
    by_cases hxy : x.val.val = y.val
    · exact ⟨a, x.property, hxy ▸ x.property⟩
    · obtain ⟨τ, hτ, hxτ, hyτ⟩ := hstar y.val hyN'.2 y.property
      exact C.exists_face_near x.val.val hyB hxy τ hτ hxτ hyτ
  obtain ⟨k, hkg, hkD⟩ := hu' b ⟨y, hyb⟩ (Set.mem_iInter.1 hyN'.1 b)
  have hproj : p e' = p (k • triLift C hp e₀ paths b ⟨y, hyb⟩) := by
    rw [hp.map_smul, triLift_proj C hp e₀ paths, ← hye']
  obtain ⟨k', hk'⟩ := hp.apply_eq_iff_mem_orbit.1 hproj
  change k' • (k • triLift C hp e₀ paths b ⟨y, hyb⟩) = e' at hk'
  have hk'1 : k' = 1 := hDdisj k' ⟨e', ⟨_, hkD, hk'⟩, he'D⟩
  rw [hk'1, one_smul] at hk'
  rw [← hk', coreCoset_eq C hp e₀ paths b _ hyB, he, coreCoset_eq C hp e₀ paths a x hxB, hkg]

/-- For any choice of paths to the triangle centres, the labels of the dual edges generate the
deck group.  The cosets modulo the generated subgroup of the deck elements carrying the lifted
triangles to the points over the interior of the core glue, across interior edges and around
interior vertices, to a locally constant function; following the deformation of the surface
into the interior of the core it extends to a locally constant equivariant function on the
connected total space, which forces the subgroup to be everything. -/
private theorem dualLabel_generates [PathConnectedSpace E] :
    Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths)) = ⊤ := by
  classical
  set H := Subgroup.closure (Set.range (dualLabel U C p hp e₀ paths))
  obtain ⟨F⟩ := C.interior_homotopy
  let track : E → C(unitInterval, U) := fun e =>
    ⟨fun t => F (unitInterval.symm t, p e),
      F.continuous.comp ((unitInterval.continuous_symm).prodMk continuous_const)⟩
  have htrack0 : ∀ e, track e 0 = p e := fun e => by
    change F (unitInterval.symm 0, p e) = p e
    rw [unitInterval.symm_zero, F.apply_one]
    rfl
  let endpoint : E → E := fun e => hp.isCoveringMap.liftPath (track e) e (htrack0 e) 1
  let Hm : C(unitInterval × E, U) :=
    ⟨fun q => F (unitInterval.symm q.1, p q.2),
      F.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (hp.continuous.comp continuous_snd))⟩
  have hHm0 : ∀ e, Hm (0, e) = p ((ContinuousMap.id E) e) := fun e => htrack0 e
  have hendpoint : endpoint = fun e => hp.isCoveringMap.liftHomotopy Hm (ContinuousMap.id E) hHm0 (1, e) := by
    funext e
    exact congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      (liftPath_congr hp.isCoveringMap (by ext t; rfl) _ _ _)
  have hcont : Continuous endpoint := by
    rw [hendpoint]
    exact (ContinuousMap.continuous _).comp (Continuous.prodMk_right 1)
  have hproj : ∀ e, p (endpoint e) ∈ interior (Set.range C.inclusion) := fun e => by
    change p (hp.isCoveringMap.liftPath (track e) e (htrack0 e) 1) ∈ _
    have h1 : p (hp.isCoveringMap.liftPath (track e) e (htrack0 e) 1) = track e 1 :=
      congrFun (hp.isCoveringMap.liftPath_lifts (track e) e (htrack0 e)) 1
    rw [h1]
    change F (unitInterval.symm 1, p e) ∈ _
    rw [unitInterval.symm_one, F.apply_zero]
    exact (C.interiorHomeomorph (p e)).property
  have hsmul : ∀ (g : G) e, endpoint (g • e) = g • endpoint e := fun g e => by
    have htr : track (g • e) = track e := by
      refine ContinuousMap.ext fun t => ?_
      change F (unitInterval.symm t, p (g • e)) = F (unitInterval.symm t, p e)
      rw [hp.map_smul]
    refine (congrArg (fun Γ : C(unitInterval, E) => Γ 1)
      (liftPath_congr hp.isCoveringMap htr _ _ (by rw [htrack0, hp.map_smul]))).trans ?_
    exact liftPath_smul_one hp _ _ _ _ _
  -- every point over the interior of the core is a translate of a lifted triangle
  have hrep : ∀ e', p e' ∈ interior (Set.range C.inclusion) → ∃ (a : Fin C.faceCount)
      (x : FaceSpace C a) (g : G), x.val.val ∉ C.boundary.space ∧
        e' = g • triLift C hp e₀ paths a x := by
    intro e' he'
    obtain ⟨x0, hx0, hx0B⟩ := C.exists_of_mem_interior he'
    obtain ⟨a, ha⟩ := C.exists_face x0 hx0B
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
      (show p e' = p (triLift C hp e₀ paths a ⟨x0, ha⟩) by rw [triLift_proj C hp e₀ paths, hx0])
    exact ⟨a, ⟨x0, ha⟩, g, hx0B, hg.symm⟩
  let Ψ : E → G ⧸ H := fun e => coreCoset C hp e₀ paths (endpoint e)
  have hΨ : IsLocallyConstant Ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro e
    obtain ⟨a, x, g, hxB, hx⟩ := hrep _ (hproj e)
    obtain ⟨V, hV, hVc⟩ := coreCoset_locally C hp e₀ paths a x hxB g
    have hV' : endpoint ⁻¹' V ∈ 𝓝 e := hcont.continuousAt.preimage_mem_nhds (hx ▸ hV)
    filter_upwards [hV'] with e' he'
    change coreCoset C hp e₀ paths (endpoint e') = coreCoset C hp e₀ paths (endpoint e)
    rw [hx]
    exact hVc _ he' (hproj e')
  obtain ⟨a, x, g₀, hxB, hx⟩ := hrep _ (hproj e₀)
  have hall : ∀ g : G, ((g * g₀ : G) : G ⧸ H) = (g₀ : G ⧸ H) := fun g => by
    have h1 := hΨ.apply_eq_of_preconnectedSpace (g • e₀) e₀
    change coreCoset C hp e₀ paths (endpoint (g • e₀)) =
      coreCoset C hp e₀ paths (endpoint e₀) at h1
    rw [hsmul, hx, ← mul_smul, coreCoset_eq C hp e₀ paths a x hxB,
      coreCoset_eq C hp e₀ paths a x hxB] at h1
    exact h1
  rw [eq_top_iff]
  intro g' _
  have := QuotientGroup.eq.1 (hall (g₀ * g'⁻¹ * g₀⁻¹))
  have heq : (g₀ * g'⁻¹ * g₀⁻¹ * g₀)⁻¹ * g₀ = g' := by group
  rw [heq] at this
  exact this

end Generation

/-- For the paths along the breadth-first dual tree, the labels generate the deck group. -/
theorem dualTreeLabel_generates {X : TopCat.{0}} (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E) :
    letI : PathConnectedSpace U :=
      hp.toIsQuotientMap.surjective.pathConnectedSpace hp.toIsQuotientMap.continuous
    Subgroup.closure (Set.range (dualLabel U C p hp e₀ (dualTreePaths C (p e₀)))) = ⊤ :=
  dualLabel_generates C hp e₀ _

set_option linter.unusedVariables false in
/-- The top transport sum of the dual graph of a surface core is bijective, for any choice of paths
to the triangle centres: for the tree paths the edges of trivial label connect the triangles and
the labels generate the deck group, and a change of paths re-twists the top cellular group without
changing the transport sum. -/
theorem geometricTopQuotientSum_bijective {X : TopCat.{0}} [CompactSpace X] [T2Space X] (U : Opens X) (C : SurfaceCore U)
    {G E : Type} [Group G] [TopologicalSpace E] [MulAction G E]
    (p : E → U) (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E] (e₀ : E)
    {M : Type} [AddCommGroup M] [DistribMulAction G M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (marking : L ≅ PrincipalCoverLocalSystem.sheaf (M := M) p hp)
    (paths : ∀ i : Fin C.faceCount, Path (p e₀) (coreFaceCentre C i)) :
    Function.Bijective (topQuotientSum (DistribMulAction.toAddAut G M)
      (dualSource C) (dualTarget C) (dualLabel U C p hp e₀ paths)) := by
  let _ : PathConnectedSpace U :=
    hp.toIsQuotientMap.surjective.pathConnectedSpace hp.toIsQuotientMap.continuous
  have : Nonempty (Fin C.faceCount) := ⟨⟨0, C.face_nonempty⟩⟩
  obtain ⟨h, hh⟩ := dualLabel_path_change U C p hp e₀ (dualTreePaths C (p e₀)) paths
  have hlabel : dualLabel U C p hp e₀ paths = fun j => h (dualTarget C j) *
      dualLabel U C p hp e₀ (dualTreePaths C (p e₀)) j * (h (dualSource C j))⁻¹ := funext hh
  have htree := topQuotientSum_bijective (DistribMulAction.toAddAut G M) (dualSource C)
    (dualTarget C) (dualLabel U C p hp e₀ (dualTreePaths C (p e₀)))
    (dualTreeLabel_connected U C p hp e₀) (dualTreeLabel_generates U C p hp e₀)
  rw [hlabel]
  set ret := cellularTopRetwist (DistribMulAction.toAddAut G M) (dualSource C) (dualTarget C)
    (dualLabel U C p hp e₀ (dualTreePaths C (p e₀))) h
  have hcomp : ⇑(topQuotientSum (DistribMulAction.toAddAut G M) (dualSource C) (dualTarget C)
      (fun j => h (dualTarget C j) * dualLabel U C p hp e₀ (dualTreePaths C (p e₀)) j *
        (h (dualSource C j))⁻¹)) =
      ⇑(topQuotientSum (DistribMulAction.toAddAut G M) (dualSource C) (dualTarget C)
        (dualLabel U C p hp e₀ (dualTreePaths C (p e₀)))) ∘ ret.symm := by
    funext y
    obtain ⟨x, rfl⟩ := ret.surjective y
    simp only [Function.comp_apply, AddEquiv.symm_apply_apply]
    exact topQuotientSum_retwist _ _ _ _ _ x
  rw [hcomp]
  exact htree.comp ret.symm.bijective

end TopCat.Sheaf.OrientedSurface

#check @TopCat.Sheaf.OrientedSurface.triangleIncidence
#print axioms TopCat.Sheaf.OrientedSurface.triangleIncidence
#check @TopCat.Sheaf.OrientedSurface.simplexCentre
#print axioms TopCat.Sheaf.OrientedSurface.simplexCentre
#check @TopCat.Sheaf.OrientedSurface.SurfaceCore
#print axioms TopCat.Sheaf.OrientedSurface.SurfaceCore
#check @TopCat.Sheaf.OrientedSurface.coreFaceCentre
#print axioms TopCat.Sheaf.OrientedSurface.coreFaceCentre
#check @TopCat.Sheaf.OrientedSurface.coreEdgeCentre
#print axioms TopCat.Sheaf.OrientedSurface.coreEdgeCentre
#check @TopCat.Sheaf.OrientedSurface.dualSource
#print axioms TopCat.Sheaf.OrientedSurface.dualSource
#check @TopCat.Sheaf.OrientedSurface.dualTarget
#print axioms TopCat.Sheaf.OrientedSurface.dualTarget
#check @TopCat.Sheaf.OrientedSurface.dualIncidence
#print axioms TopCat.Sheaf.OrientedSurface.dualIncidence
#check @TopCat.Sheaf.OrientedSurface.dualCrossing
#print axioms TopCat.Sheaf.OrientedSurface.dualCrossing
#check @TopCat.Sheaf.OrientedSurface.dualCrossing_midpoint
#print axioms TopCat.Sheaf.OrientedSurface.dualCrossing_midpoint
#check @TopCat.Sheaf.OrientedSurface.dualCrossing_halves
#print axioms TopCat.Sheaf.OrientedSurface.dualCrossing_halves
#check @TopCat.Sheaf.OrientedSurface.dualGraph
#print axioms TopCat.Sheaf.OrientedSurface.dualGraph
#check @TopCat.Sheaf.OrientedSurface.dualRoot
#print axioms TopCat.Sheaf.OrientedSurface.dualRoot
#check @TopCat.Sheaf.OrientedSurface.exists_dualParent
#print axioms TopCat.Sheaf.OrientedSurface.exists_dualParent
#check @TopCat.Sheaf.OrientedSurface.dualTreePathAux
#print axioms TopCat.Sheaf.OrientedSurface.dualTreePathAux
#check @TopCat.Sheaf.OrientedSurface.dualTreePaths
#print axioms TopCat.Sheaf.OrientedSurface.dualTreePaths
#check @TopCat.Sheaf.OrientedSurface.dualLoop
#print axioms TopCat.Sheaf.OrientedSurface.dualLoop
#check @TopCat.Sheaf.OrientedSurface.dualLabel
#print axioms TopCat.Sheaf.OrientedSurface.dualLabel
#check @TopCat.Sheaf.OrientedSurface.dualLabel_lift_endpoint
#print axioms TopCat.Sheaf.OrientedSurface.dualLabel_lift_endpoint
#check @TopCat.Sheaf.OrientedSurface.dualLabel_path_change
#print axioms TopCat.Sheaf.OrientedSurface.dualLabel_path_change
#check @TopCat.Sheaf.OrientedSurface.dualTreeLabel_connected
#print axioms TopCat.Sheaf.OrientedSurface.dualTreeLabel_connected
#check @TopCat.Sheaf.OrientedSurface.dualTreeLabel_generates
#print axioms TopCat.Sheaf.OrientedSurface.dualTreeLabel_generates
#check @TopCat.Sheaf.OrientedSurface.geometricTopQuotientSum_bijective
#print axioms TopCat.Sheaf.OrientedSurface.geometricTopQuotientSum_bijective
