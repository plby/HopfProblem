/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ClosedCenterData
import Center.Native.Algebra.NoetherComplement.SmoothComparison
import Center.Native.Algebra.NoetherComplement.SignedCharge
import Center.Native.Algebra.NoetherComplement.Coherence
import Center.Native.Algebra.NoetherComplement.Nonfactorization
import Center.Native.Algebra.NoetherComplement.Residues

/-!
# The retained carrier

The retained closed center is the toric closed family (`retained_carrier`), and its zero member
has the signed charge `p(0) = -1` (`retained_zero_signed`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open _root_.MarkedLatticeExtension
open scoped BigOperators ContDiff Manifold

theorem retained_carrier (ell : ℤ) : closedCenter.Space ell = ToricClosed ell :=
  rfl

theorem retained_zero_signed : p 0 = -1 :=
  signed_unit_framing.2.2.1

end
end Center.Native.Algebra.NoetherComplement
