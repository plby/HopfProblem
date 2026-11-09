/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Gluing.OpenEmbedding

/-!
# Completion of an open piece by a cap

A completion datum (`RealizationFunctor.Completion.Datum`) is an open gluing `O ← A → C` of an
open piece and a cap with a height `C → [0, 1)` whose nonzero part is the overlap, together with
projections to a base agreeing on the overlap, where the open piece avoids a cusp point and the
zero height maps to the cusp. When the inner cap sublevels and the truncations of the open piece
are compact, the glued space is a compact Hausdorff second-countable space with a continuous
projection to the base (`RealizationFunctor.Completion.compact_completion`): points of the open
piece outside the overlap and points of zero height are separated through the base, and one
compact cap sublevel together with one compact truncation cover.
-/

set_option autoImplicit false

noncomputable section

open Set Function Topology

universe u v w

namespace RealizationFunctor

namespace Completion

/-- An open piece and a cap glued along the nonzero-height part of the cap, with projections to a
base sending the zero height to a cusp avoided by the open piece. -/
structure Datum (A O C B : Type u) [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] where
  e : A → O
  j : A → C
  e_open : IsOpenEmbedding e
  j_open : IsOpenEmbedding j
  height : C → ℝ
  height_continuous : Continuous height
  height_nonnegative : ∀ x, 0 ≤ height x
  height_lt_one : ∀ x, height x < 1
  range_j : Set.range j = {x | height x ≠ 0}
  cusp : B
  openProjection : O → B
  capProjection : C → B
  open_continuous : Continuous openProjection
  cap_continuous : Continuous capProjection
  overlap : ∀ a, openProjection (e a) = capProjection (j a)
  open_avoids : ∀ x, openProjection x ≠ cusp
  cap_zero : ∀ x, height x = 0 → capProjection x = cusp
  cap_compact : ∀ r : ℝ, 0 < r → r < 1 → IsCompact {x | height x ≤ r}
  truncation_compact : ∀ r : ℝ, 0 < r → r < 1 →
    IsCompact (Set.univ \ (e '' {a | height (j a) < r}))

/-- The completed space. -/
abbrev Space {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] (D : Datum A O C B) := _root_.Glue D.e D.j

/-- The projection of the completed space to the base. -/
def projection {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] (D : Datum A O C B) : Space D → B :=
    _root_.Glue.lift D.openProjection D.capProjection D.overlap

/-- The completion is a compact Hausdorff second-countable space with a continuous projection
restricting to the two given projections. -/
theorem compact_completion {A O C B : Type u} [TopologicalSpace A] [TopologicalSpace O]
    [TopologicalSpace C] [TopologicalSpace B] [T2Space O] [T2Space C] [T2Space B]
    [SecondCountableTopology O] [SecondCountableTopology C] (D : Datum A O C B) :
    T2Space (Space D) ∧ SecondCountableTopology (Space D) ∧ CompactSpace (Space D) ∧
    Continuous (projection D) ∧
    (∀ x, projection D (_root_.Glue.inl D.e D.j x) = D.openProjection x) ∧
    (∀ x, projection D (_root_.Glue.inr D.e D.j x) = D.capProjection x) := by
  have hsep : _root_.Glue.Separated D.e D.j := by
    intro x _ y hy
    have hy0 : D.height y = 0 := by
      by_contra h
      exact hy (D.range_j ▸ (show y ∈ {x | D.height x ≠ 0} from h))
    obtain ⟨U, V, hU, hV, hxU, hcV, hUV⟩ :=
      t2_separation (D.open_avoids x)
    refine ⟨D.openProjection ⁻¹' U, hU.preimage D.open_continuous, hxU,
      D.capProjection ⁻¹' V, hV.preimage D.cap_continuous, ?_, fun q hqU hqV => ?_⟩
    · show D.capProjection y ∈ V
      rw [D.cap_zero y hy0]; exact hcV
    · have : D.openProjection (D.e q) ∈ V := by
        change D.capProjection (D.j q) ∈ V at hqV
        rw [D.overlap]; exact hqV
      exact Set.disjoint_left.mp hUV hqU this
  have hT2 : T2Space (Space D) := _root_.Glue.t2Space D.e_open D.j_open hsep
  have hSC : SecondCountableTopology (Space D) :=
    _root_.Glue.secondCountableTopology D.e_open D.j_open
  have hC : CompactSpace (Space D) := by
    have hdisj : Disjoint {a | D.height (D.j a) < 1/2} {a | 1/2 < D.height (D.j a)} :=
      Set.disjoint_left.mpr fun a h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2; linarith
    refine _root_.Glue.compactSpace D.e_open D.j_open hdisj ?_ ?_
    · have := D.truncation_compact (1/2) (by norm_num) (by norm_num)
      rwa [← Set.compl_eq_univ_sdiff] at this
    · have hset : (D.j '' {a | 1/2 < D.height (D.j a)})ᶜ = {x | D.height x ≤ 1/2} := by
        ext y
        simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
        constructor
        · intro h
          by_contra hy
          replace hy := lt_of_not_ge hy
          have hy0 : D.height y ≠ 0 := by linarith
          have hmem : y ∈ Set.range D.j := D.range_j ▸ (show y ∈ {x | D.height x ≠ 0} from hy0)
          obtain ⟨a, rfl⟩ := hmem
          exact h a hy rfl
        · rintro hy a ha rfl
          linarith
      rw [hset]
      exact D.cap_compact (1/2) (by norm_num) (by norm_num)
  exact ⟨hT2, hSC, hC, _root_.Glue.continuous_lift _ _ _ D.open_continuous D.cap_continuous,
    fun _ => rfl, fun _ => rfl⟩

end Completion

end RealizationFunctor
