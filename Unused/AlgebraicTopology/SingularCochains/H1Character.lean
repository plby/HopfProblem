/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.SingularCochains.H1Character

/-!
# An unused unfolding lemma for degree-one Kronecker evaluation

The forward map of `h1EvaluationIso` is `cohomologyEvaluationLinear (chains X) 0`
(`h1EvaluationIso_hom`).  Moved verbatim from `Lib.AlgebraicTopology.SingularCochains.H1Character`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
open scoped ContinuousMap
universe u v w

namespace AlgebraicTopology.SingularCochains

open DualEvaluation DualEvaluation.LocalUCT

@[simp]
theorem h1EvaluationIso_hom (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    (h1EvaluationIso X).hom = cohomologyEvaluationLinear (chains X) 0 := rfl

end AlgebraicTopology.SingularCochains

end

#print axioms AlgebraicTopology.SingularCochains.h1EvaluationIso_hom
