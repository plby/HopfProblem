/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.AlgebraicTopology.Hurewicz.H1Character
public import Lib.AlgebraicTopology.SingularCochains.DualEvaluation.Free
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Degree-one singular cohomology classes from characters of the fundamental group

On a path-connected space `X`, integral singular cohomology in degree one is
`H¹(X; ℤ) ≅ Hom(π₁(X, x), ℤ)`, naturally in `X` and independently of the basepoint.  We realise
this through Kronecker evaluation `H¹(X; ℤ) ≅ Hom(H₁(X), ℤ)` (the universal coefficient theorem,
whose `Ext` term vanishes because `H₀(X) ≅ ℤ` is free) and the degree-one Hurewicz dictionary
between characters of `π₁` and of `H₁`.

* `h1ClassOfPi1` : the class of a character of `π₁`;
* `h1ClassOfPi1_eval`, `h1ClassOfPi1_loop` : its Kronecker evaluation, on homology and on loops;
* `h1_ext_loops` : degree-one classes are detected by their values on loops;
* `h1ClassOfPi1_naturality` : compatibility with pullback along continuous maps;
* `h1ClassOfPi1_rebase` : independence of the basepoint.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02], Theorem 2A.1 and Theorem 3.2.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace
open scoped ContinuousMap
universe u v w

namespace AlgebraicTopology.SingularCochains

open DualEvaluation DualEvaluation.LocalUCT

/-- The zeroth integral singular homology of a path-connected space is free of rank one, hence
projective. -/
theorem homologyZero_projective (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.Projective ℤ ((chains X).homology 0) := by
  let e : (chains X).homology 0 ≃ₗ[ℤ] ℤ :=
    (asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))).toLinearEquiv
  have : Module.Free ℤ ((chains X).homology 0) := Module.Free.of_equiv e.symm
  exact Module.Projective.of_free

/-- Kronecker evaluation `H¹(X; ℤ) ≅ Hom(H₁(X), ℤ)` on a path-connected space. -/
def h1EvaluationIso (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    (complex X (AddCommGrpCat.of ℤ)).homology 1 ≅
      AddCommGrpCat.of (Module.Dual ℤ ((chains X).homology 1)) :=
  haveI := homologyZero_projective X
  haveI := singularH1Evaluation_isIso X
  asIso (cohomologyEvaluationLinear (chains X) 0)

@[simp]
theorem h1EvaluationIso_hom (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    (h1EvaluationIso X).hom = cohomologyEvaluationLinear (chains X) 0 := rfl

/-- The degree-one singular cohomology class of a homomorphism `π₁(X, x) → ℤ`: the class whose
Kronecker evaluation is the induced character of `H₁(X)`. -/
def h1ClassOfPi1 {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ) :
    (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homology 1 :=
  (h1EvaluationIso X).inv (AlgebraicTopology.Hurewicz.h1CharacterOfPi1 x χ)

/-- The Kronecker evaluation of the class of a character is the induced `H₁` character. -/
theorem h1ClassOfPi1_eval {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ) :
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
      (AlgebraicTopology.SingularCochains.chains X) 0 (h1ClassOfPi1 x χ) =
        AlgebraicTopology.Hurewicz.h1CharacterOfPi1 x χ :=
  (h1EvaluationIso X).inv_hom_id_apply _

/-- The class of a character evaluates on the homology class of a loop to the value of the
character on that loop. -/
theorem h1ClassOfPi1_loop {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X) (χ : FundamentalGroup X x →* Multiplicative ℤ) (p : Path x x) :
    AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
      (AlgebraicTopology.SingularCochains.chains X) 0 (h1ClassOfPi1 x χ)
      (AlgebraicTopology.Hurewicz.loopHomologyClass p) = (χ ⟦p⟧).toAdd := by
  rw [h1ClassOfPi1_eval]
  exact AlgebraicTopology.Hurewicz.h1CharacterOfPi1_loop x χ p

/-- Two degree-one integral classes on a path-connected space agree once their Kronecker
evaluations agree on every loop at one basepoint. -/
theorem h1_ext_loops {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X)
    (a b : (AlgebraicTopology.SingularCochains.complex X (AddCommGrpCat.of ℤ)).homology 1)
    (h : ∀ p : Path x x,
      AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
        (AlgebraicTopology.SingularCochains.chains X) 0 a
        (AlgebraicTopology.Hurewicz.loopHomologyClass p) =
      AlgebraicTopology.SingularCochains.DualEvaluation.LocalUCT.cohomologyEvaluationLinear
        (AlgebraicTopology.SingularCochains.chains X) 0 b
        (AlgebraicTopology.Hurewicz.loopHomologyClass p)) : a = b := by
  have hab : (h1EvaluationIso X).hom a = (h1EvaluationIso X).hom b := by
    apply LinearMap.ext
    intro c
    obtain ⟨p, rfl⟩ := AlgebraicTopology.Hurewicz.loopHomologyClass_surjective x c
    exact h p
  have := congrArg (h1EvaluationIso X).inv hab
  rwa [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at this

/-- Pullback along a continuous map sends the class of a character to the class of the
composite character. -/
theorem h1ClassOfPi1_naturality {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    (f : C(X, Y)) (x : X) (χ : FundamentalGroup Y (f x) →* Multiplicative ℤ) :
    HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback
      (AddCommGrpCat.of ℤ) f) 1 (h1ClassOfPi1 (f x) χ) =
        h1ClassOfPi1 x (χ.comp (FundamentalGroup.map f x)) := by
  let g := ((AlgebraicTopology.singularChainComplexFunctor
    (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)
  have hnat := cohomologyEvaluation_natural (AddCommGrpCat.of ℤ) g 0
  apply (h1EvaluationIso X).addCommGroupIsoToAddEquiv.injective
  change cohomologyEvaluationLinear (chains X) 0 _ = cohomologyEvaluationLinear (chains X) 0 _
  rw [h1ClassOfPi1_eval, AlgebraicTopology.Hurewicz.h1CharacterOfPi1_comp_map]
  apply LinearMap.ext
  intro c
  rw [cohomologyEvaluationLinear_apply]
  have h := congrArg (fun k => k (h1ClassOfPi1 (f x) χ) c)
    (congrArg (fun k => ConcreteCategory.hom k) hnat)
  change cohomologyEvaluation (AddCommGrpCat.of ℤ) (chains X) 0
      (HomologicalComplex.homologyMap (dualMap (AddCommGrpCat.of ℤ) g) (0 + 1)
        (h1ClassOfPi1 (f x) χ)) c =
    cohomologyEvaluation (AddCommGrpCat.of ℤ) (chains Y) 0 (h1ClassOfPi1 (f x) χ)
      ((HomologicalComplex.homologyMap g (0 + 1)).hom c) at h
  refine h.trans ?_
  rw [← cohomologyEvaluationLinear_apply, h1ClassOfPi1_eval]
  rfl

/-- The class of a character does not depend on the basepoint: rebasing along a path gives the
same class. -/
theorem h1ClassOfPi1_rebase {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    {x y : X} (p : Path x y) (χ : FundamentalGroup X y →* Multiplicative ℤ) :
    h1ClassOfPi1 x (AlgebraicTopology.Hurewicz.rebaseCharacter p χ) = h1ClassOfPi1 y χ := by
  unfold h1ClassOfPi1
  rw [AlgebraicTopology.Hurewicz.h1CharacterOfPi1_rebaseCharacter]

end AlgebraicTopology.SingularCochains
