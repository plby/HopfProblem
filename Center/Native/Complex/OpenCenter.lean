/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
import Lib.Geometry.Complex.Quotient
import Center.Native.CuspEndFundamentalGroup

/-!
# The native open center as a holomorphic quotient

For a complex structure on the total space `ℍ × ℝ⁴` the open center `X° = (ℍ × ℝ⁴) / Γ̃` carries
the covering-quotient complex structure (`openAtlas`); when the total space is a complex
manifold and the deck group acts holomorphically, the open center is a complex manifold and the
quotient map is a holomorphic local diffeomorphism (`open_isManifold`).
-/

open Set Function Filter Manifold Topology
open scoped ContDiff

noncomputable section
universe u v w a b c d

namespace Center.Native.Complex

section N19
open _root_.Center.Native
local notation "E₃" => EuclideanSpace ℂ (Fin 3)

/-- The complex structure of the open center: the covering-quotient structure of a complex
structure on the total space. -/
@[instance_reducible]
def openAtlas (cTotal : ChartedSpace E₃ (Total 4)) : ChartedSpace E₃ OpenCenter :=
  letI := cTotal
  CoveringQuotient.chartedSpace (E := E₃) isQuotientCoveringMap_openCenterMk

/-- The open center is a complex manifold with a holomorphic local-diffeomorphic quotient map
when the total space is a complex manifold on which the deck group acts holomorphically. -/
theorem open_isManifold (cTotal : ChartedSpace E₃ (Total 4))
    (hTotal : letI := cTotal; IsManifold 𝓘(ℂ, E₃) 1 (Total 4))
    (hG : letI := cTotal; ∀ g : DeckGroup,
      ContMDiff 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 (fun p : Total 4 => g • p)) :
    letI := cTotal
    letI := openAtlas cTotal
    IsManifold 𝓘(ℂ, E₃) 1 OpenCenter ∧
      IsLocalDiffeomorph 𝓘(ℂ, E₃) 𝓘(ℂ, E₃) 1 openCenterMk := by
  let _ := cTotal
  have _ : IsManifold 𝓘(ℂ, E₃) 1 (Total 4) := hTotal
  exact ComplexManifold.quotient_isManifold isQuotientCoveringMap_openCenterMk hG
end N19

end Center.Native.Complex

end
