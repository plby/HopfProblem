/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth partitions of unity and compact cutoffs

On a Hausdorff second-countable smooth manifold modelled on a finite-dimensional real space, every
open cover has a subordinate smooth partition of unity, and every compact subset `K` of an open set
`U` has a smooth cutoff with values in `[0, 1]`, equal to one near `K`, with compact support inside
`U` (Lee, *Introduction to Smooth Manifolds*, second edition, Theorem 2.23 and Proposition 2.25).
-/

universe u v w

@[expose] public noncomputable section

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff Manifold BigOperators Matrix

namespace SmoothLocalization

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]

/-- Every open cover of a Hausdorff second-countable smooth manifold has a subordinate smooth
partition of unity. -/
theorem partition {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
  ∃ f : SmoothPartitionOfUnity ι I M Set.univ, f.IsSubordinate U := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
    (fun x _ => Set.mem_iUnion.2 (hcover x))

/-- A compact subset of an open set has a smooth cutoff with values in `[0, 1]`, equal to one on
a neighbourhood of the compact set, with compact support inside the open set. -/
theorem cutoff (K U : Set M) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
  ∃ f : M → ℝ, ContMDiff I (𝓘(ℝ,ℝ)) ∞ f ∧
    (∀ᶠ x in nhdsSet K, f x = 1) ∧ tsupport f ⊆ U ∧
    HasCompactSupport f ∧ ∀ x, f x ∈ Set.Icc 0 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hK.isClosed (hVo.interior_eq.symm ▸ hKV)
  have hsupp : tsupport f ⊆ closure V := by
    refine closure_mono fun x hx => ?_
    by_contra hxV
    exact hx (hf0 x hxV)
  exact ⟨f, f.contMDiff, hf1, hsupp.trans hVU,
    HasCompactSupport.intro' hVc isClosed_closure fun x hx => hf0 x fun h => hx (subset_closure h),
    hf⟩

end SmoothLocalization
