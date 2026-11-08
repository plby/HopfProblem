/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Complex.PeriodicFan
import Center.Native.Complex.MarkedCompactBase
import Center.Native.Complex.FilledCuspComparison

/-!
# The common-height attachment of the constructed pair

For an admissible constant `c` one common-height comparison of the natural cap with the corrected
filling is chosen once; its attachment of the native end to the punctured filling is the attachment
used for the analytic center.
-/

noncomputable section
open Set Function _root_.Topology Manifold
open scoped ContDiff Matrix

namespace Center.Native.Complex.FixedCarrier
open Center.Native
open ComplexGeometry

/-- The chosen common-height comparison of the natural cap with the corrected filling, together
with the puncture compatibility of its filling. -/
def initialPunctureComparison
    (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    {D : Center.Native.Complex.CuspFilling.NativeFilledComparison c hc //
      D.attachment.filling.PunctureCompatible} :=
  Classical.choice
    (Center.Native.Complex.CuspFilling.native_filled_comparison_puncture_exists c hc)

/-- The chosen common-height comparison of the natural cap with the corrected filling. -/
def initialComparison (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    Center.Native.Complex.CuspFilling.NativeFilledComparison c hc :=
  (initialPunctureComparison c hc).val

/-- The filling of the chosen comparison is puncture compatible. -/
theorem initialComparison_punctureCompatible
    (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    (initialComparison c hc).attachment.filling.PunctureCompatible :=
  (initialPunctureComparison c hc).property

/-- The attachment of the native end to the punctured filling carried by the chosen comparison. -/
def initialAttachment (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    Center.Native.Complex.CuspFilling.NativeAttachment c hc := (initialComparison c hc).attachment

/-- The chosen attachment is the attachment of the chosen comparison. -/
theorem initialAttachment_eq (c : ℂ) (hc : Center.Native.Complex.AdmissibleConstant c) :
    initialAttachment c hc=(initialComparison c hc).attachment := rfl

end Center.Native.Complex.FixedCarrier
end
