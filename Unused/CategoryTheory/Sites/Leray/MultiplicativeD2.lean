/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.MultiplicativeD2

/-!
# Unused transport lemmas for the multiplicative page-two differential

Additivity and integer linearity of transport along an equality of Čech degrees
(`cast_add_cech`, `cast_zsmul_cech`), and the compatibility of the signed cup product, vertical
classes, singular cocycles and refinement-limit classes with transport (`cechCupTo_eq_cast`,
`verticalClass_castS`, `castS_isVerticalCocycle`, `classToRefined_castS`); the proofs of
`Lib.CategoryTheory.Sites.Leray.MultiplicativeD2` use the `castC` forms instead.  Moved verbatim
from that module.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

section ClassCup

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- Transport along an equality of Čech degrees is additive. -/
private theorem cast_add_cech {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a')
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U P a) :
    cast H (x + y) = cast H x + cast H y := by
  subst h
  rfl

/-- Transport along an equality of Čech degrees commutes with integer multiples. -/
private theorem cast_zsmul_cech {P : TopCat.Presheaf AddCommGrpCat.{0} Y} {a a' : ℕ} (h : a = a')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U P a =
      TopologicalSpace.OpenCover.FullCech.cochains U P a') (k : ℤ)
    (x : TopologicalSpace.OpenCover.FullCech.cochains U P a) :
    cast H (k • x) = k • cast H x := by
  subst h
  rfl

end ClassCup

section Derivation

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

/-- The signed cup product into a prescribed bidegree is the transported signed cup product. -/
private theorem cechCupTo_eq_cast {ι : Type} (U : ι → Opens Y) (a b c d e g : ℕ) (ha : a + c = e)
    (hb : b + d = g)
    (u : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (v : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (b + d)) (a + c) =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X g) e) :
    cechCupTo f U a b c d e g ha hb u v = cast H (cechCup f U a b c d u v) := by
  subst ha hb
  rfl

/-- Vertical classes commute with transport along an equality of singular degrees. -/
private theorem verticalClass_castS {ι : Type} (U : ι → Opens Y) {a n n' : ℕ} (h : n = n')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a z = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a)
    (H' : TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U (preCohomology f n') a)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a (cast H z) = 0) :
    verticalClass f U a n' (cast H z) hz' = cast H' (verticalClass f U a n z hz) := by
  subst h
  rfl

/-- Transport along an equality of singular degrees preserves cochains of singular cocycles. -/
private theorem castS_isVerticalCocycle {ι : Type} (U : ι → Opens Y) {a n n' : ℕ} (h : n = n')
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a)
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a z = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a (cast H z) = 0 := by
  subst h
  exact hz

/-- Classes in the refinement limit commute with transport along an equality of singular
degrees. -/
private theorem classToRefined_castS (U : TopologicalSpace.OpenCover.SetOpenCover Y) {a n n' : ℕ} (h : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n) a)
    (hx : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n) a x = 0)
    (H : TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U.family (preCohomology f n') a)
    (hx' : TopologicalSpace.OpenCover.FullCech.differential U.family (preCohomology f n') a (cast H x) = 0) :
    TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n') U a (cast H x) hx' =
      cast (congrArg (fun k => (singularPageTwo f a k : Type)) h)
        (TopologicalSpace.OpenCover.FullCech.classToRefined (preCohomology f n) U a x hx) := by
  subst h
  rfl

#print axioms cast_add_cech
#print axioms cast_zsmul_cech
#print axioms cechCupTo_eq_cast
#print axioms verticalClass_castS
#print axioms castS_isVerticalCocycle
#print axioms classToRefined_castS

end Derivation

end CategoryTheory.Sheaf.Leray.SingularComparison

end
