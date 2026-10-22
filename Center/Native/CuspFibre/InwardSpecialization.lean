/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.Specialization
import Lib.AlgebraicTopology.SingularCochains
import Center.Native.CuspFibre.Collapse
import Center.Native.CuspFibre.InwardPush

/-!
# Specialization by the inward push

Let `ε` be at most the bound of the Clemens retraction and `R_ε : 𝒩_ε → W` its endpoint. Since
`R_ε` fixes the central fibre, applying it to the homotopy of the collapse to the marking gives
`R_ε j_r ≃ c`, so by homotopy invariance of singular cohomology the specialization `j_r^* R_ε^*`
is the pullback `c^*` along the collapse, in every degree and independently of `ε`. The circuit
homotopy `j_r ≃ j_r M₀⁻¹` then shows that the image of `c^*` is fixed by `(M₀⁻¹)^*`.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-- Pullback in cohomology is contravariantly functorial. -/
private theorem hpull_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) :
    Hpull (g.comp f) n = (Hpull f n).comp (Hpull g n) := by
  unfold Hpull
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- Homotopic maps induce the same pullback in cohomology. -/
private theorem hpull_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopic g) (n : ℕ) : Hpull f n = Hpull g n := by
  unfold Hpull
  rw [AlgebraicTopology.SingularCochains.homologyMap_eq_of_homotopy Zcoeff H.some n]

/-- The Clemens retraction fixes the central fibre. -/
private theorem clemensToW_fibreIntoTube [ModelHypotheses] (ε : ℝ)
    (hε : 0<ε ∧ ε≤clemensRetraction.bound) :
    (clemensToW ε hε).comp (fibreIntoTube ε hε.1) = ContinuousMap.id W := by
  ext1 w
  apply Subtype.ext
  show clemensRetraction.homotopy (1, w.1) = w.1
  exact clemensRetraction.fixes 1 w.1 (by
    show ‖q w.1‖ = 0
    rw [w.2, norm_zero])

/-- The specialization `j_r^* R_ε^*` is the pullback along the collapse. -/
theorem specialization_eq_collapse [ModelHypotheses] (ε r : ℝ)
    (h : 0<r ∧ r<ε ∧ ε≤clemensRetraction.bound) (n : ℕ) :
    (Hpull (markingInto ε r ⟨h.1,h.2.1,by linarith [clemensRetraction_small]⟩) n).comp
      (Hpull (clemensToW ε ⟨lt_trans h.1 h.2.1,h.2.2⟩) n)=Hpull collapse n := by
  have hε1 : ε < 1 := by linarith [clemensRetraction_small]
  have H := (ContinuousMap.Homotopic.refl (clemensToW ε ⟨lt_trans h.1 h.2.1,h.2.2⟩)).comp
    (collapse_marking_homotopic ε r ⟨h.1, h.2.1, hε1⟩)
  rw [← hpull_comp, ← hpull_homotopic H, ← ContinuousMap.comp_assoc,
    clemensToW_fibreIntoTube, ContinuousMap.id_comp]

/-- The specialization does not depend on the tube. -/
theorem specialization_shrink [ModelHypotheses] (ε δ r : ℝ)
    (hε : 0<r ∧ r<ε ∧ ε≤clemensRetraction.bound)
    (hδ : 0<r ∧ r<δ ∧ δ≤clemensRetraction.bound) (n : ℕ) :
    (Hpull (markingInto ε r ⟨hε.1,hε.2.1,by linarith [clemensRetraction_small]⟩) n).comp
      (Hpull (clemensToW ε ⟨lt_trans hε.1 hε.2.1,hε.2.2⟩) n)=
    (Hpull (markingInto δ r ⟨hδ.1,hδ.2.1,by linarith [clemensRetraction_small]⟩) n).comp
      (Hpull (clemensToW δ ⟨lt_trans hδ.1 hδ.2.1,hδ.2.2⟩) n) := by
  rw [specialization_eq_collapse ε r hε n, specialization_eq_collapse δ r hδ n]

/-- The image of the pullback along the collapse is fixed by the cohomological monodromy. -/
theorem collapse_monodromy_fixed [ModelHypotheses] (n : ℕ) (a : Hco W n) :
    Hpull (PeriodTorusHigherHomology.torusMatrixMap M0inv) n (Hpull collapse n a)=Hpull collapse n a := by
  have hb := clemensRetraction.bound_pos
  have h : 0 < clemensRetraction.bound / 2 ∧ clemensRetraction.bound / 2 < clemensRetraction.bound ∧
      clemensRetraction.bound ≤ clemensRetraction.bound := ⟨by linarith, by linarith, le_rfl⟩
  have hm : 0 < clemensRetraction.bound / 2 ∧ clemensRetraction.bound / 2 < clemensRetraction.bound ∧
      clemensRetraction.bound ≤ 1 := ⟨h.1, h.2.1, by linarith [clemensRetraction_small]⟩
  set m := markingInto clemensRetraction.bound (clemensRetraction.bound / 2) hm with hmdef
  set R := clemensToW clemensRetraction.bound ⟨lt_trans h.1 h.2.1, h.2.2⟩ with hR
  set T := PeriodTorusHigherHomology.torusMatrixMap M0inv with hT
  have hsp : (Hpull m n).comp (Hpull R n) = Hpull collapse n :=
    specialization_eq_collapse _ _ h n
  have hcirc : Hpull (m.comp T) n = Hpull m n :=
    (hpull_homotopic (marking_circuit_homotopic _ _ hm) n).symm
  rw [← hsp]
  calc Hpull T n (((Hpull m n).comp (Hpull R n)) a)
      = ((Hpull T n).comp (Hpull m n)) (Hpull R n a) := rfl
    _ = Hpull (m.comp T) n (Hpull R n a) := by rw [hpull_comp]
    _ = ((Hpull m n).comp (Hpull R n)) a := by rw [hcirc]; rfl

end Geometry.Toric.A2
