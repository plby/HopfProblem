/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Unused positivity of the imaginary part under negative inversion

For `0 < T.im`, also `0 < (-1/T).im`; no proof of the modular transformations of the odd theta
function uses it. Moved verbatim from
`Lib.Analysis.SpecialFunctions.JacobiTheta.Modular` (receipt
`Lib/reports/algebra-K8/ALGEBRA-K8-STAGE6.md`, "Hygiene packet 2026-10-30").
-/

@[expose] public noncomputable section

namespace JacobiTheta

private lemma inv_im_pos (T : ℂ) (hT : 0 < T.im) : 0 < (-1/T).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hT (Complex.normSq_pos.mpr (fun h => by simp [h] at hT))

end JacobiTheta

end
