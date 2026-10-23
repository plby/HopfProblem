/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.UnitInterval

/-!
# The unit interval and its powers are contractible

The unit interval is a convex subset of `ℝ`, hence contractible. Every power `ι → [0, 1]` contracts
to its centre `(1/2, …, 1/2)` along the straight-line homotopy `(1 - s) x + s/2`, computed
coordinatewise.

## Main results

* `unitInterval.contractibleSpace`: `ContractibleSpace unitInterval`.
* `unitInterval.pi_contractibleSpace`: `ContractibleSpace (ι → unitInterval)`.

## References

* A. Hatcher, *Algebraic Topology*, §0 (the straight-line homotopy)
-/

@[expose] public section

namespace unitInterval

instance contractibleSpace : ContractibleSpace unitInterval :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

instance pi_contractibleSpace (ι : Type*) : ContractibleSpace (ι → unitInterval) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - p.1.1) * (p.2 i).1 + p.1.1 * (1 / 2), ?_⟩
      continuous_toFun := by
        refine continuous_pi fun i => Continuous.subtype_mk ?_ _
        fun_prop
      map_zero_left := fun x => by funext i; apply Subtype.ext; simp
      map_one_left := fun x => by funext i; apply Subtype.ext; simp }
  have h1 := p.1.2.1; have h2 := p.1.2.2; have h3 := (p.2 i).2.1; have h4 := (p.2 i).2.2
  constructor <;> nlinarith

end unitInterval
