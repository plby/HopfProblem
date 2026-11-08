/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Connected inverse images under closed maps with connected fibres

Let `f : E → Y` be a closed surjection whose fibres are connected.  Then the inverse image of a
connected set is connected: a separation of `f ⁻¹' s` by two closed sets cannot separate a fibre,
and the images of the two pieces are closed sets covering `s`, which must meet because `s` is
connected; a fibre over a common point then meets both pieces.  If `E` is locally path connected,
connected open inverse images are path connected.  This applies in particular to proper
surjections, which are closed.

Local contractibility in the classical sense (every neighbourhood `U` of a point contains a
neighbourhood `V` whose inclusion into `U` is null-homotopic) implies local path connectedness: the
null-homotopy joins every point of `V` inside `U` to one common point, so the path component of
the point in `U` is a neighbourhood.

## Main results

* `Topology.isConnected_preimage_of_closed_connectedFibres`
* `Topology.connectedSpace_of_closed_surjective_connectedFibres`
* `Topology.pathConnectedSpace_of_closed_surjective_connectedFibres`
* `Topology.locallyPathConnectedSpace_of_locallyContractible`
* `Topology.isPathConnected_preimage_open_of_proper_connectedFibres`
-/

@[expose] public noncomputable section

set_option warningAsError true
set_option autoImplicit false

universe u v w

open Set

namespace Topology

set_option linter.unusedVariables false in
/-- Under a closed surjection with connected fibres, the inverse image of a connected set is
connected (continuity of `f` is not used). -/
theorem isConnected_preimage_of_closed_connectedFibres
    {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y]
    (f : E → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y}))
    (s : Set Y) (hsc : IsConnected s) : IsConnected (f ⁻¹' s) := by
  refine ⟨hsc.nonempty.preimage hs, isPreconnected_closed_iff.2 ?_⟩
  intro a b ha hb hab ⟨x, hxs, hxa⟩ ⟨z, hzs, hzb⟩
  have hcover : s ⊆ f '' a ∪ f '' b := by
    intro y hy
    obtain ⟨e, rfl⟩ := hs y
    rcases hab hy with h | h
    · exact Or.inl ⟨e, h, rfl⟩
    · exact Or.inr ⟨e, h, rfl⟩
  obtain ⟨y, hys, ⟨p, hpa, hpy⟩, ⟨q, hqb, hqy⟩⟩ :=
    isPreconnected_closed_iff.1 hsc.isPreconnected (f '' a) (f '' b) (hc a ha) (hc b hb) hcover
      ⟨f x, hxs, x, hxa, rfl⟩ ⟨f z, hzs, z, hzb, rfl⟩
  have hfibre : f ⁻¹' {y} ⊆ a ∪ b := fun e he => hab (show f e ∈ s from (he : f e = y) ▸ hys)
  obtain ⟨e, he, hea, heb⟩ :=
    isPreconnected_closed_iff.1 (hfib y).isPreconnected a b ha hb hfibre
      ⟨p, (hpy : f p = y), hpa⟩ ⟨q, (hqy : f q = y), hqb⟩
  exact ⟨e, show f e ∈ s from (he : f e = y) ▸ hys, hea, heb⟩

/-- A closed surjection with connected fibres onto a connected space has connected source. -/
theorem connectedSpace_of_closed_surjective_connectedFibres
    {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y]
    [ConnectedSpace Y] (f : E → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y})) :
    ConnectedSpace E := by
  rw [connectedSpace_iff_univ]
  simpa using isConnected_preimage_of_closed_connectedFibres f hf hc hs hfib univ isConnected_univ

/-- A closed surjection with connected fibres from a locally path-connected space onto a connected
space has path-connected source. -/
theorem pathConnectedSpace_of_closed_surjective_connectedFibres
    {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y]
    [LocallyPathConnectedSpace E] [ConnectedSpace Y]
    (f : E → Y) (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y})) :
    PathConnectedSpace E := by
  have := connectedSpace_of_closed_surjective_connectedFibres f hf hc hs hfib
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- A locally contractible space (null-homotopic inclusions of small neighbourhoods) is locally
path connected. -/
theorem locallyPathConnectedSpace_of_locallyContractible
    {E : Type u} [TopologicalSpace E] (hLC : LocallyContractibleSpace E) :
    LocallyPathConnectedSpace E := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x U hU hxU
  obtain ⟨V, hVU, hV, c, ⟨H⟩⟩ := hLC x U (hU.mem_nhds hxU)
  have hjoin : ∀ v (hv : v ∈ V), JoinedIn U v c := fun v hv =>
    (joinedIn_iff_joined (hVU hv) c.2).2 ⟨H.evalAt ⟨v, hv⟩⟩
  refine Filter.mem_of_superset hV fun v hv => ?_
  exact (hjoin x (mem_of_mem_nhds hV)).trans (hjoin v hv).symm

/-- Under a proper surjection with connected fibres from a locally path-connected space, the
inverse image of a connected open set is path connected. -/
theorem isPathConnected_preimage_open_of_proper_connectedFibres
    {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space E] [T2Space Y] [LocallyCompactSpace Y] [LocallyPathConnectedSpace E]
    (f : E → Y) (hf : IsProperMap f) (hs : Function.Surjective f)
    (hfib : ∀ y : Y, IsConnected (f ⁻¹' {y}))
    (s : Set Y) (hso : IsOpen s) (hsc : IsConnected s) :
    IsPathConnected (f ⁻¹' s) :=
  (hso.preimage hf.continuous).isConnected_iff_isPathConnected.1
    (isConnected_preimage_of_closed_connectedFibres f hf.continuous hf.isClosedMap hs hfib s hsc)

end Topology
