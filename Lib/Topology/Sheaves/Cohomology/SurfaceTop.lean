/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.AddCommGroup
public import Lib.Topology.Sheaves.Cohomology.SurfaceCoinvariants
public import Lib.Topology.Sheaves.OpenRestriction
public import Lib.Topology.Sheaves.PrincipalCoverLocalSystem
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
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
centre of the second triangle.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open scoped ContinuousMap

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

end TopCat.Sheaf.OrientedSurface
