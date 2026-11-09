/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ForwardPageGeometry
import Center.Native.ForwardSections
import Lib.CategoryTheory.Sites.Leray.MultiplicativeD2

/-!
# Products on the second page of the forward Leray spectral sequence

For the projection `f : X_ℓ → B` the literal page product
`m_{a,b;c,d} : E₂^{a,b} × E₂^{c,d} → E₂^{a+c,b+d}` (textbook P032a, P039a) is the singular page
product of the resolution Leray spectral sequence transported along the page-two comparison;
it is defined under the topological input C1, which supplies local contractibility, Hausdorffness
and hereditary paracompactness of `X_ℓ` (`pageProduct`).
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Center.Native
universe u v w

namespace Center.Native.ForwardPage

/-- The literal page product `m_{a,b;c,d} : E₂^{a,b} × E₂^{c,d} → E₂^{e,g}` for `a + c = e`,
`b + d = g` of the Leray spectral sequence of `f : X_ℓ → B` (textbook P032a, P039a). -/
def pageProduct (ℓ : ℤ) (C1 : ProjectionTopology ℓ)
    (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g) :
    (((toricCuspCap.spectralSequence ℓ).page 2).X (a, b)) →ₗ[ℤ] (((toricCuspCap.spectralSequence ℓ).page 2).X (c, d)) →ₗ[ℤ] (((toricCuspCap.spectralSequence ℓ).page 2).X (e, g)) :=
  by
  letI : T2Space (ToricClosed ℓ) := C1.2.2.2.2.2.2
  letI : ∀ V : Opens (ToricClosed ℓ), ParacompactSpace V := C1.2.2.2.2.2.1
  exact CategoryTheory.Sheaf.Leray.SingularComparison.literalPageProduct
    (toricCuspCap.projectionHom ℓ) C1.2.2.2.2.1 (toricCuspCap.Resolution ℓ) a b c d e g ha hb

end Center.Native.ForwardPage
