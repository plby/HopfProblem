/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module
public import Lib.RepresentationTheory.CyclicFreeProduct

/-!
# Cocycles on a free product of two cyclic groups of positive order

For positive orders `m₀, m₁`, assignments of triangular automorphisms `(k, n) ↦ (R_i k + n η_i, n)`
to the generators of `ℤ/m₀ * ℤ/m₁` extend uniquely to a representation exactly when
`R_i^{m_i} = 1` and the finite norms `∑_{j<m_i} R_i^j η_i` vanish. Order one is allowed: the
factor is trivial and the conditions say `R_i = 1`, `η_i = 0`.

Nothing in the project uses these declarations; the file is moved verbatim from `Lib.RepresentationTheory.CyclicFreeProductPositive`
(receipt `Lib/reports/algebra-K4/ALGEBRA-K4-STAGE6.md`, "Amendment 2026-10-27").
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace MarkedLatticeExtension.PositiveOrder
section
universe u
open _root_.MarkedLatticeExtension
open scoped BigOperators TensorProduct
variable {K : Type u} [AddCommGroup K]
set_option linter.unusedVariables false in
/-- The finite presentation criterion for positive orders. -/
theorem finite_presentation_criterion (m : Fin 2 → ℕ) (hm : ∀ i, 0 < m i)
    (R : Fin 2 → Aut K) (eta : Fin 2 → K) :
    (∃! A : CyclicFreeProduct m →* Aut (K × ℤ),
      ∀ i, A (cyclicGenerator m i) = triangular (R i) (eta i)) ↔
      ∀ i, R i ^ m i = 1 ∧ norm (R i) (m i) (eta i) = 0 :=
  _root_.MarkedLatticeExtension.finite_presentation_criterion m R eta
end
end MarkedLatticeExtension.PositiveOrder

#print axioms MarkedLatticeExtension.PositiveOrder.finite_presentation_criterion
