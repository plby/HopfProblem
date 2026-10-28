/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.Algebra.NoetherComplement.Cusp
import Center.Native.ToricCap.Collar

/-!
# The toric collar in cusp coordinates

The collar of the toric cap is `[x, s, r] ↦ exp(2πi y₂ - y₁ L, 2πi y₃ + y₀ L, L)` with
`y = x - P(s)` and `L = log r + 2πi s` (`collar_formula`); integer translations of `x` act by the
torus twists `(-l₁, l₀)` (`collar_deck_label`), and the two triangle types of the retained fan
have the stated rays (`retained_fan_rays`).
-/

noncomputable section
set_option autoImplicit false
open Set

namespace Center.Native.Algebra.NoetherComplement
section
open _root_.Center.Native _root_.Center.Native.Algebra Module
open scoped BigOperators ContDiff Manifold

/-- The toric collar in terms of the cusp polynomial. -/
theorem collar_formula (x : E 4) (s : ℝ) (r : Collar) :
    (ToricCap.collarTube x s r).1 = ToricCap.torusMk
      ![Complex.exp (2 * Real.pi * (x-cuspPolynomial s) 2 * Complex.I -
          (x-cuspPolynomial s) 1 * ToricCap.logHeight s r),
        Complex.exp (2 * Real.pi * (x-cuspPolynomial s) 3 * Complex.I +
          (x-cuspPolynomial s) 0 * ToricCap.logHeight s r),
        Complex.exp (ToricCap.logHeight s r)] := by
  rw [ToricCap.collarTube_val, ToricCap.affineParam, negative_native_isotopy, ← sub_eq_add_neg]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Integer translations act on the collar by torus twists. -/
theorem collar_deck_label (x : E 4) (l : Λ) (s r : ℝ) :
    ToricCap.affineParam (x + realVec l,s,r) =
      ToricCap.twist (-l 1,l 0) (ToricCap.affineParam (x,s,r)) :=
  ToricCap.affineParam_add_int x l s r

/-- The rays of the two triangle types of the retained fan. -/
theorem retained_fan_rays (a b : ℤ) :
    ToricCap.ray (a,b,true) = ![![a,b,1],![a+1,b,1],![a,b+1,1]] ∧
    ToricCap.ray (a,b,false) = ![![a+1,b,1],![a,b+1,1],![a+1,b+1,1]] :=
  ⟨rfl, rfl⟩

end
end Center.Native.Algebra.NoetherComplement
