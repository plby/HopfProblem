/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.CategoryTheory.Sites.Leray.SignedCechCup
public import Lib.CategoryTheory.Sites.Leray.SingularComparison
public import Lib.Topology.Sheaves.Cohomology.Cech.FullRefinement
public import Lib.Topology.Sheaves.Cohomology.Cech.Refinement
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Abelian

/-!
# The filtration-two derivation identity for refined representatives

Let `X = z + h` and `Y = z' + h'` be corrected total cochains of bidegrees `(0, q + 1) + (1, q)` and
`(0, r + 1) + (1, r)`, so `δz = dh` and `δz' = dh'`.  In filtration two the total differential of
the signed product `X ⋆ Y` is

`[D(X ⋆ Y)]₂ = [DX]₂ ⋆ z' + (-1)^{q+1} z ⋆ [DY]₂`,

where `[DX]₂ = δh` and `[DY]₂ = δh'`: the two terms `dh ⋆ h'` and `h ⋆ dh'` produced by the
Čech Leibniz rule cancel against those of the singular Leibniz rule.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Opposite TopologicalSpace
universe u v w

namespace CategoryTheory.Sheaf.Leray.SingularComparison

section Transport

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y)

/-- Transport of full Čech cochains of singular cochains along equalities of both degrees. -/
def castC {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a' := by
  subst ha
  subst hn
  exact x

/-- A transport along an equality of types of cochains is the transport along the degrees. -/
theorem cast_eq_castC {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (H : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a =
      TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n') a')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    cast H x = castC f U ha hn x := by
  subst ha
  subst hn
  rfl

/-- Transport along reflexivity is the identity. -/
theorem castC_rfl {a n : ℕ}
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    castC f U (rfl : a = a) (rfl : n = n) x = x :=
  rfl

/-- Two successive transports are one transport. -/
theorem castC_castC {a a' a'' n n' n'' : ℕ} (ha : a = a') (hn : n = n') (ha' : a' = a'')
    (hn' : n' = n'')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    castC f U ha' hn' (castC f U ha hn x) = castC f U (ha.trans ha') (hn.trans hn') x := by
  subst ha ha' hn hn'
  rfl

/-- Transport is additive. -/
theorem castC_add {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (x y : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    castC f U ha hn (x + y) = castC f U ha hn x + castC f U ha hn y := by
  subst ha hn
  rfl

/-- Transport commutes with integer multiples. -/
theorem castC_smul {a a' n n' : ℕ} (ha : a = a') (hn : n = n') (k : ℤ)
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    castC f U ha hn (k • x) = k • castC f U ha hn x := by
  subst ha hn
  rfl

/-- Transport commutes with the Čech differential. -/
theorem differential_castC {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X n') a'
        (castC f U ha hn x) =
      castC f U (congrArg (· + 1) ha) hn
        (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X n) a x) := by
  subst ha hn
  rfl

/-- Transport commutes with the vertical differential. -/
theorem coefficientMap_castC {a a' n n' : ℕ} (ha : a = a') (hn : n = n')
    (x : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X n) a) :
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n' (n' + 1)) a'
        (castC f U ha hn x) =
      castC f U ha (congrArg (· + 1) hn)
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d n (n + 1)) a x) := by
  subst ha hn
  rfl

/-- The signed cup product into a prescribed bidegree is the transported signed cup product. -/
theorem cechCupTo_eq_castC (a b c d e g : ℕ) (ha : a + c = e) (hb : b + d = g)
    (u : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X b) a)
    (v : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X d) c) :
    cechCupTo f U a b c d e g ha hb u v = castC f U ha hb (cechCup f U a b c d u v) := by
  subst ha hb
  rfl

end Transport

set_option linter.unusedVariables false in
/-- The filtration-two derivation identity `[D(X ⋆ Y)]₂ = [DX]₂ ⋆ z' + (-1)^{q+1} z ⋆ [DY]₂` for
corrected total cochains `X = z + h`, `Y = z' + h'`.  The vertical cocycle conditions on `z`, `z'`
are not needed for this identity. -/
theorem filtrationTwo_derivation {X Y : TopCat.{0}} (f : X ⟶ Y) {ι : Type} (U : ι → Opens Y) (q r : ℕ)
    (z : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (q + 1)) (0)) (h : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (q)) (1))
    (z' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (r + 1)) (0)) (h' : TopologicalSpace.OpenCover.FullCech.cochains U ((singularPresheafComplex f).X (r)) (1))
    (hz : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + 1) (q + 2)) 0 z = 0)
    (hz' : TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (r + 1) (r + 2)) 0 z' = 0)
    (hh : TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (q + 1)) 0 z = TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) 1 h)
    (hh' : TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (r + 1)) 0 z' = TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d r (r + 1)) 1 h') :
    TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X (q + r + 1)) 1
      (cechCupTo f U 0 (q + 1) 1 r 1 (q + r + 1) rfl (by omega) z h' +
       cechCupTo f U 1 q 0 (r + 1) 1 (q + r + 1) rfl (by omega) h z') +
    TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d (q + r) (q + r + 1)) 2
      (cechCupTo f U 1 q 1 r 2 (q + r) rfl rfl h h') =
    cechCupTo f U 2 q 0 (r + 1) 2 (q + r + 1) rfl (by omega)
      (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X q) 1 h) z' +
    (-1 : ℤ) ^ (q + 1) • cechCupTo f U 0 (q + 1) 2 r 2 (q + r + 1) rfl (by omega)
      z (TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X r) 1 h') := by
  rw [cechCupTo_eq_castC, cechCupTo_eq_castC, cechCupTo_eq_castC, cechCupTo_eq_castC,
    cechCupTo_eq_castC, map_add, differential_castC, differential_castC, coefficientMap_castC,
    cechCup_horizontal_differential, cechCup_horizontal_differential]
  have hv := cechCup_vertical_differential f U 1 q 1 r h h'
  simp (disch := omega) only [cast_eq_castC f U, castC_add, castC_smul, castC_castC] at hv ⊢
  rw [hh, hh']
  rw [show ((-1 : ℤ) ^ (1 + 1)) = 1 by norm_num, one_smul] at hv
  have hA : q + 1 + r = q + r + 1 := by omega
  have hC : q + (r + 1) = q + r + 1 := by omega
  let dh := TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d q (q + 1)) 1 h
  let dh' := TopologicalSpace.OpenCover.FullCech.coefficientMap U ((singularPresheafComplex f).d r (r + 1)) 1 h'
  let δh := TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X q) 1 h
  let δh' := TopologicalSpace.OpenCover.FullCech.differential U ((singularPresheafComplex f).X r) 1 h'
  let A := castC f U (rfl : (2 : ℕ) = 2) hA (cechCup f U 1 (q + 1) 1 r dh h')
  let B := castC f U (rfl : (2 : ℕ) = 2) hA (cechCup f U 0 (q + 1) 2 r z δh')
  let C := castC f U (rfl : (2 : ℕ) = 2) hC (cechCup f U 2 q 0 (r + 1) δh z')
  let D := castC f U (rfl : (2 : ℕ) = 2) hC (cechCup f U 1 q 1 (r + 1) h dh')
  have hv' : castC f U (rfl : (2 : ℕ) = 2) (rfl : q + r + 1 = q + r + 1)
      (TopologicalSpace.OpenCover.FullCech.coefficientMap U
        ((singularPresheafComplex f).d (q + r) (q + r + 1)) 2 (cechCup f U 1 q 1 r h h')) =
      (-1 : ℤ) ^ 1 • A + (-1 : ℤ) ^ (1 + q + 1) • D := hv
  change A + (-1 : ℤ) ^ (0 + (q + 1)) • B + (C + (-1 : ℤ) ^ (1 + q) • D) +
      castC f U (rfl : (2 : ℕ) = 2) (rfl : q + r + 1 = q + r + 1)
        (TopologicalSpace.OpenCover.FullCech.coefficientMap U
          ((singularPresheafComplex f).d (q + r) (q + r + 1)) 2 (cechCup f U 1 q 1 r h h')) =
    C + (-1 : ℤ) ^ (q + 1) • B
  rw [hv', zero_add, pow_succ ((-1 : ℤ)) (1 + q), pow_one, mul_neg_one, neg_smul, neg_smul, one_smul]
  abel

end CategoryTheory.Sheaf.Leray.SingularComparison
