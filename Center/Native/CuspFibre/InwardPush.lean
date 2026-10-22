/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Toric.A2.MarkedHomotopy
import Lib.Geometry.Toric.A2.Marking
import Lib.Topology.Homotopy.EquivariantCoveringLift
import Lib.Topology.Homotopy.InwardPush
import Lib.Topology.Homotopy.LatticeInterpolation
import Center.Native.CuspFibre.BoundaryLift
import Center.Native.CuspFibre.PositiveGeometry
import Center.Native.CuspFibre.PositiveLogarithms

/-!
# Pushing the collapse into the tube

For `0 < r < ε < 1` the collapse `c : F → W ⊂ 𝒩_ε` is homotopic in the tube `𝒩_ε` to the marking
`j_r`. First push the positive boundary into the positive interior of height below `ε` by a
homotopy of the positive part, and act by the angular torus: `K(s,z,y) = y · H(s, b(z))`. At the
end of the push, write the pushed boundary in logarithmic coordinates `(f(z), a(z))`; move the
height `a` linearly to `r`. The lift of the push to the positive part of the tube has displacement
`-B₀β` at every time, so the logarithmic lift `f̃` of `f` satisfies `f̃(z+β) = f̃(z) - B₀β`; the
straight-line homotopy from `f̃` to `z ↦ -B₀z` descends to the tori and ends at the marking.
-/

noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2
open _root_.Geometry.Toric.A2

/-! ### Positive coordinates -/

/-- A positive point of the tube of positive depth has nonzero height and real positive torus
coordinates. -/
private theorem positive_torusCoordinate (p : PositiveCover)
    (hp : 0<positiveDepth (positiveCoverProjection p)) :
    height p.val.val ≠ 0 ∧ ∀ k, 0 < (torusCoordinate p.val.val k).re := by
  obtain ⟨σ, x, hx, hpx⟩ := (positiveCover_iff_chart p.val).mp p.2
  have hp' : 0 < (height p.val.val).re := hp
  rw [hpx] at hp' ⊢
  have hne : height (chart σ x) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hp'; exact lt_irrefl 0 hp'
  have hxne : ∀ i, x i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (show ∏ i, x i ≠ 0 from hne) i (Finset.mem_univ i)
  refine ⟨hne, fun k => ?_⟩
  rw [torusCoordinate_chart]
  have hreal := charValue_positive (σ := σ) hx (Pi.single k 1)
  refine lt_of_le_of_ne hreal.2 fun h => ?_
  exact torusCoordinate_chart_ne_zero σ x hxne k (Complex.ext h.symm hreal.1)

/-- The logarithmic lift is continuous along a continuous family of positive points of the tube
of positive depth. -/
private theorem continuous_positiveLogLift_comp {X : Type} [TopologicalSpace X] [ModelHypotheses]
    (g : C(X, PositiveCover)) (hg : ∀ x, 0 < positiveDepth (positiveCoverProjection (g x))) :
    Continuous fun x => positiveLogLift (g x) := by
  have hval : Continuous fun x => (g x).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp g.continuous)
  have htc : Continuous fun x => torusCoordinate (g x).val.val :=
    continuousOn_torusCoordinate.comp_continuous hval fun x => (positive_torusCoordinate _ (hg x)).1
  have hdepth : Continuous fun x => positiveDepth (positiveCoverProjection (g x)) :=
    positiveDepth.continuous.comp (positiveCoverProjection.continuous.comp g.continuous)
  have hlt : ∀ x, positiveDepth (positiveCoverProjection (g x)) < 1 := fun x => by
    rw [← positiveDepth_norm]; exact (g x).val.2
  refine continuous_pi fun i => ?_
  refine Continuous.div ?_ (hdepth.log fun x => (hg x).ne') fun x => (Real.log_neg (hg x) (hlt x)).ne
  exact Continuous.log (Complex.continuous_re.comp ((continuous_apply _).comp htc)) fun x =>
    ((positive_torusCoordinate _ (hg x)).2 _).ne'

/-! ### The push of the positive boundary -/

private theorem positiveInterior_compl : positiveInteriorᶜ = {p : Positive | positiveDepth p = 0} := by
  ext p
  simp only [positiveInterior, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun h => le_antisymm h (positiveDepth_nonnegative p), fun h => h.le⟩

private theorem exists_push [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) :
    ∃ H : C(unitInterval × Positive, Positive), (∀ x, H (0,x) = x) ∧
      (∀ (s : unitInterval), Set.MapsTo (fun x => H (s,x)) {p | positiveDepth p < ε}
        {p | positiveDepth p < ε}) ∧
      (∀ (s : unitInterval), 0 < (s : ℝ) → Set.MapsTo (fun x => H (s,x)) positiveInteriorᶜ
        ({p | positiveDepth p < ε} ∩ positiveInterior)) := by
  obtain ⟨H, h0, -, hV, -, hpos⟩ := Topology.InwardPush.compact_boundary_push positiveInterior
    (by rw [positiveInterior_compl]; exact positive_boundary_compact)
    (fun p hp => positive_boundary_charts p (by
      have := hp; rw [← mem_compl_iff, positiveInterior_compl] at this; exact this))
    {p | positiveDepth p < ε} (isOpen_lt positiveDepth.continuous continuous_const)
    (by
      intro p hp
      rw [positiveInterior_compl] at hp
      show positiveDepth p < ε
      rw [show positiveDepth p = 0 from hp]; exact hε)
  exact ⟨H, h0, hV, hpos⟩

/-- The push of the positive part into the interior near the boundary. -/
private def pushH [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) : C(unitInterval × Positive, Positive) :=
  (exists_push ε hε).choose

private theorem pushH_zero [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (x : Positive) :
    pushH ε hε (0,x) = x :=
  (exists_push ε hε).choose_spec.1 x

/-- The push of a boundary point stays below `ε`. -/
private theorem pushH_boundary_lt [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (s : unitInterval)
    (z : TB) : positiveDepth (pushH ε hε (s, (positiveBoundaryParam z).val)) < ε :=
  (exists_push ε hε).choose_spec.2.1 s (show positiveDepth (positiveBoundaryParam z).val < ε by
    rw [(positiveBoundaryParam z).2]; exact hε)

/-- At time one the push of a boundary point lies in the interior below `ε`. -/
private theorem pushH_one [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (z : TB) :
    0 < positiveDepth (pushH ε hε (1, (positiveBoundaryParam z).val)) ∧
      positiveDepth (pushH ε hε (1, (positiveBoundaryParam z).val)) < ε := by
  have := (exists_push ε hε).choose_spec.2.2 1 (by norm_num)
    (show (positiveBoundaryParam z).val ∈ positiveInteriorᶜ by
      rw [positiveInterior_compl]; exact (positiveBoundaryParam z).2)
  exact ⟨this.2, this.1⟩

/-! ### The lift of the push -/

/-- The push of the boundary, on the base plane. -/
private def pushK [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) :
    C(unitInterval × (Fin 2 → ℝ), Positive) :=
  ⟨fun sz => pushH ε hε (sz.1,
      (positiveBoundaryParam (PeriodTorusHigherHomology.coordinateProjection 2 sz.2)).val),
    (pushH ε hε).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (positiveBoundaryParam.continuous.comp
        ((PeriodTorusHigherHomology.coordinateProjection_continuous 2).comp continuous_snd))))⟩

private theorem pushK_zero [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℝ) :
    pushK ε hε (0,z) = positiveCoverProjection (boundaryLift z) := by
  show pushH ε hε (0, _) = _
  rw [pushH_zero, boundaryParam_lift]

/-- The lift of the push to the positive part of the tube, starting at the boundary lift. -/
private def pushLift [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) :
    C(unitInterval × (Fin 2 → ℝ), PositiveCover) :=
  positiveCoverProjection_isCoveringMap.liftHomotopy (pushK ε hε) boundaryLift (pushK_zero ε hε)

private theorem pushLift_proj [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (s : unitInterval)
    (z : Fin 2 → ℝ) : positiveCoverProjection (pushLift ε hε (s,z)) = pushK ε hε (s,z) :=
  congrFun (positiveCoverProjection_isCoveringMap.liftHomotopy_lifts _ _ (pushK_zero ε hε)) (s,z)

/-- The deck translations of the positive part of the tube. -/
private def coverDeck (g : Multiplicative L) (p : PositiveCover) : PositiveCover :=
  ⟨g • p.val, by
    have : capMk (g • p.val) = capMk p.val := by
      rw [capMk_eq_capMk_iff]
      exact ⟨-g.toAdd, by rw [deckGroup_smul_def, deckTube_val, deck_deck, neg_add_cancel,
        deck_zero_apply]⟩
    show capMk (g • p.val) ∈ positiveCap
    rw [this]; exact p.2⟩

/-- The lift of the push has displacement `-B₀β` at every time. -/
private theorem pushLift_deck [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (s : unitInterval)
    (z : Fin 2 → ℝ) (β : L) :
    (pushLift ε hε (s, z + fun i => (β i : ℝ))).val.val =
      deck (-(B0 *ᵥ β)) (pushLift ε hε (s,z)).val.val := by
  let iΓ : MulAction (Multiplicative L) PositiveCover :=
    { smul := coverDeck
      one_smul := fun p => Subtype.ext (one_smul _ p.val)
      mul_smul := fun g h p => Subtype.ext (mul_smul g h p.val) }
  let iΔ : MulAction (Multiplicative L) (Fin 2 → ℝ) :=
    { smul := fun g z => z + fun i => ((g.toAdd i : ℤ) : ℝ)
      one_smul := fun z => by
        funext i
        show z i + ((Multiplicative.toAdd (1 : Multiplicative L) i : ℤ) : ℝ) = z i
        simp
      mul_smul := fun g h z => by
        funext i
        show z i + ((g * h).toAdd i : ℝ) = z i + (h.toAdd i : ℝ) + (g.toAdd i : ℝ)
        rw [toAdd_mul, Pi.add_apply, Int.cast_add]; ring }
  let d : Multiplicative L →* Multiplicative L :=
    { toFun := fun g => Multiplicative.ofAdd (-(B0 *ᵥ g.toAdd))
      map_one' := by simp
      map_mul' := fun g h => by
        rw [toAdd_mul, Matrix.mulVec_add, neg_add, ofAdd_add] }
  have key := IsCoveringMap.liftHomotopy_equivariant (Γ := Multiplicative L)
    (Δ := Multiplicative L)
    (fun g => Continuous.subtype_mk ((continuous_deckTube g.toAdd).comp continuous_subtype_val) _)
    (fun g => continuous_id.add continuous_const)
    positiveCoverProjection_isCoveringMap
    (fun g p => Subtype.ext (by
      show capMk (g • p.val) = capMk p.val
      rw [capMk_eq_capMk_iff]
      exact ⟨-g.toAdd, by rw [deckGroup_smul_def, deckTube_val, deck_deck, neg_add_cancel,
        deck_zero_apply]⟩))
    d boundaryLift
    (fun g z => Subtype.ext (Subtype.ext (boundaryLift_deck z g.toAdd)))
    (pushK ε hε) (pushK_zero ε hε)
    (fun s g z => by
      show pushH ε hε (s, (positiveBoundaryParam (PeriodTorusHigherHomology.coordinateProjection 2
          (z + fun i => ((g.toAdd i : ℤ) : ℝ)))).val) =
        pushH ε hε (s, (positiveBoundaryParam (PeriodTorusHigherHomology.coordinateProjection 2 z)).val)
      rw [coordinateProjection_add_int])
    s (Multiplicative.ofAdd β) z
  exact congrArg (fun p : PositiveCover => p.val.val) key

/-- The pushed boundary at time one, on the base plane. -/
private theorem pushLift_one_depth [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℝ) :
    0 < positiveDepth (positiveCoverProjection (pushLift ε hε (1,z))) ∧
      positiveDepth (positiveCoverProjection (pushLift ε hε (1,z))) < ε := by
  rw [pushLift_proj]
  exact pushH_one ε hε _

/-- The logarithmic lift `f̃` of the pushed boundary. -/
private def liftF [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) : C((Fin 2 → ℝ), (Fin 2 → ℝ)) :=
  ⟨fun z => positiveLogLift (pushLift ε hε (1,z)),
    continuous_positiveLogLift_comp ((pushLift ε hε).comp
      (ContinuousMap.const _ 1 |>.prodMk (ContinuousMap.id _)))
      fun z => (pushLift_one_depth ε hε z).1⟩

/-- The logarithmic lift has displacement `-B₀β`. -/
private theorem liftF_add [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (z : Fin 2 → ℝ) (β : L) :
    liftF ε hε (z + fun i => (β i : ℝ)) = liftF ε hε z + fun i => ((-(B0 *ᵥ β)) i : ℝ) :=
  positiveLogLift_deck _ _ (pushLift_one_depth ε hε z).1 _ (pushLift_deck ε hε 1 z β)

/-! ### Straight-line interpolation on the base torus -/

/-- The integral lattice `ℤ² ⊂ ℝ²`. -/
private abbrev planeLattice : AddSubgroup (Fin 2 → ℝ) :=
  (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))).toAddSubgroup

private theorem mem_planeLattice (z : Fin 2 → ℝ) :
    z ∈ planeLattice ↔ ∃ β : L, z = fun i => (β i : ℝ) := by
  show z ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ↔ _
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, eq_intCast]
  constructor
  · intro h
    choose β hβ using h
    exact ⟨β, funext fun i => (hβ i).symm⟩
  · rintro ⟨β, rfl⟩ i
    exact ⟨β i, rfl⟩

private theorem span_planeLattice :
    Submodule.span ℝ (planeLattice : Set (Fin 2 → ℝ)) = ⊤ :=
  ZSpan.span_top (Pi.basisFun ℝ (Fin 2))

/-- The rotation `z ↦ (-z₁, z₀)`, that is `z ↦ -B₀z`. -/
private def rotHom : (Fin 2 → ℝ) →+ (Fin 2 → ℝ) where
  toFun z := ![-z 1, z 0]
  map_zero' := by funext i; fin_cases i <;> simp
  map_add' z w := by
    funext i
    fin_cases i <;> simp
    ring

private theorem rotHom_int (β : L) :
    rotHom (fun i => (β i : ℝ)) = fun i => ((-(B0 *ᵥ β)) i : ℝ) := by
  rw [marking_deck_displacement]
  funext i
  fin_cases i <;> simp [rotHom]

/-- The rotation on the lattice. -/
private def rotLattice : planeLattice →+ planeLattice :=
  AddMonoidHom.codRestrict (rotHom.comp planeLattice.subtype) planeLattice fun l => by
    obtain ⟨β, hβ⟩ := (mem_planeLattice _).mp l.2
    rw [mem_planeLattice]
    refine ⟨-(B0 *ᵥ β), ?_⟩
    show rotHom l.val = _
    rw [hβ, rotHom_int]

private def rotC : C((Fin 2 → ℝ), (Fin 2 → ℝ)) :=
  ⟨rotHom, continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply 1).neg
    · exact continuous_apply 0⟩

private theorem liftF_lattice [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (x : Fin 2 → ℝ)
    (l : planeLattice) : liftF ε hε (x + l.val) = liftF ε hε x + (rotLattice l).val := by
  obtain ⟨β, hβ⟩ := (mem_planeLattice _).mp l.2
  show _ = _ + rotHom l.val
  rw [hβ, liftF_add, rotHom_int]

private theorem rotC_lattice (x : Fin 2 → ℝ) (l : planeLattice) :
    rotC (x + l.val) = rotC x + (rotLattice l).val :=
  map_add rotHom x l.val

private theorem isQuotientMap_latticeMk :
    IsQuotientMap (⟨QuotientAddGroup.mk, QuotientAddGroup.continuous_mk⟩ :
      C((Fin 2 → ℝ), (Fin 2 → ℝ) ⧸ planeLattice)) :=
  (QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap

private theorem latticeToTorus_factors :
    Function.FactorsThrough (⟨PeriodTorusHigherHomology.coordinateProjection 2,
      PeriodTorusHigherHomology.coordinateProjection_continuous 2⟩ : C((Fin 2 → ℝ), Tf))
      (⟨QuotientAddGroup.mk, QuotientAddGroup.continuous_mk⟩ :
        C((Fin 2 → ℝ), (Fin 2 → ℝ) ⧸ planeLattice)) := by
  intro a b hab
  have hab' : -a + b ∈ planeLattice := QuotientAddGroup.eq.mp hab
  obtain ⟨β, hβ⟩ := (mem_planeLattice _).mp hab'
  have : b = a + fun i => (β i : ℝ) := by rw [← hβ]; abel
  show PeriodTorusHigherHomology.coordinateProjection 2 a =
    PeriodTorusHigherHomology.coordinateProjection 2 b
  rw [this, coordinateProjection_add_int]

/-- The quotient of the plane by the integral lattice, mapped to the standard torus. -/
private def latticeToTorus : C((Fin 2 → ℝ) ⧸ planeLattice, Tf) :=
  isQuotientMap_latticeMk.lift _ latticeToTorus_factors

private theorem latticeToTorus_mk (z : Fin 2 → ℝ) :
    latticeToTorus (QuotientAddGroup.mk z) = PeriodTorusHigherHomology.coordinateProjection 2 z :=
  DFunLike.congr_fun (isQuotientMap_latticeMk.lift_comp _ latticeToTorus_factors) z

private theorem isQuotientMap_baseTorus :
    IsQuotientMap (⟨PeriodTorusHigherHomology.coordinateProjection 2,
      PeriodTorusHigherHomology.coordinateProjection_continuous 2⟩ : C((Fin 2 → ℝ), TB)) :=
  (show IsOpenQuotientMap (PeriodTorusHigherHomology.coordinateProjection 2) from
    ⟨PeriodTorusHigherHomology.coordinateProjection_surjective 2,
      PeriodTorusHigherHomology.coordinateProjection_continuous 2,
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)⟩).isQuotientMap

private theorem torusToLattice_factors :
    Function.FactorsThrough (⟨QuotientAddGroup.mk, QuotientAddGroup.continuous_mk⟩ :
        C((Fin 2 → ℝ), (Fin 2 → ℝ) ⧸ planeLattice))
      (⟨PeriodTorusHigherHomology.coordinateProjection 2,
        PeriodTorusHigherHomology.coordinateProjection_continuous 2⟩ : C((Fin 2 → ℝ), TB)) := by
  intro a b hab
  have hab' : PeriodTorusHigherHomology.coordinateProjection 2 (-a + b) = 0 := by
    have : PeriodTorusHigherHomology.coordinateProjection 2 a =
        PeriodTorusHigherHomology.coordinateProjection 2 b := hab
    rw [map_add, map_neg, this, neg_add_cancel]
  obtain ⟨β, hβ⟩ := (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff 2 _).mp hab'
  exact QuotientAddGroup.eq.mpr ((mem_planeLattice _).mpr ⟨β, hβ⟩)

/-- The standard torus, mapped to the quotient of the plane by the integral lattice. -/
private def torusToLattice : C(TB, (Fin 2 → ℝ) ⧸ planeLattice) :=
  isQuotientMap_baseTorus.lift _ torusToLattice_factors

private theorem torusToLattice_mk (z : Fin 2 → ℝ) :
    torusToLattice (PeriodTorusHigherHomology.coordinateProjection 2 z) = QuotientAddGroup.mk z :=
  DFunLike.congr_fun (isQuotientMap_baseTorus.lift_comp _ torusToLattice_factors) z

/-- The straight-line homotopy from the logarithmic lift `f̃` to `z ↦ -B₀z`, on the base torus. -/
private def interpolation [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) : C(unitInterval × TB, Tf) :=
  latticeToTorus.comp ((ContinuousMap.equalDisplacementHomotopy planeLattice planeLattice
    span_planeLattice span_planeLattice rotLattice (liftF ε hε) rotC (liftF_lattice ε hε)
    rotC_lattice).toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap torusToLattice))

private theorem interpolation_apply [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (s : unitInterval)
    (z : Fin 2 → ℝ) :
    interpolation ε hε (s, PeriodTorusHigherHomology.coordinateProjection 2 z) =
      PeriodTorusHigherHomology.coordinateProjection 2
        ((1-(s:ℝ)) • liftF ε hε z + (s:ℝ) • rotC z) := by
  show latticeToTorus (ContinuousMap.equalDisplacementHomotopy planeLattice planeLattice
    span_planeLattice span_planeLattice rotLattice (liftF ε hε) rotC (liftF_lattice ε hε)
    rotC_lattice (s, torusToLattice (PeriodTorusHigherHomology.coordinateProjection 2 z))) = _
  rw [torusToLattice_mk, ContinuousMap.equalDisplacementHomotopy_mk, latticeToTorus_mk]

/-! ### The marking in logarithmic coordinates -/

/-- The point `y · h(w, t)` of the tube, `h` the inverse of the logarithmic chart. -/
private def angularPoint [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) :
    C((Tf × Set.Ioo (0:ℝ) ε) × Tf, TubeAt ε) :=
  ⟨fun x => ⟨capAngularAction (x.2, ((positiveLogChart ε hε).symm x.1).val.val), by
      rw [capAngularAction_height, positiveDepth_norm]
      exact ((positiveLogChart ε hε).symm x.1).2.2⟩,
    Continuous.subtype_mk (capAngularAction.continuous.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        ((positiveLogChart ε hε).symm.continuous.comp continuous_fst))))) _⟩

private theorem toCircle_coe (a : ℝ) :
    (AddCircle.toCircle (a : AddCircle (1:ℝ)) : ℂ) = Complex.exp (2 * Real.pi * a * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- The angular action on the class of a torus point. -/
private theorem capAngularAction_torusPoint [ModelHypotheses] (y : Tf) (u : C3)
    (hu : ∀ i, u i ≠ 0) (ht : ‖height (torusPoint u hu)‖ < 1) :
    capAngularAction (y, capMk ⟨torusPoint u hu, ht⟩) =
      capMk ⟨chart (0,0,true) (inwardAngularChart y (0,0,true) (torusCoordinates u)), by
        rw [inwardAngularChart_height]; exact ht⟩ :=
  capAngularAction_mk y (0,0,true) (torusCoordinates u) ht

/-- At the rotation `z ↦ -B₀z` and height `r` the angular point is the marking `j_r`. -/
private theorem angularPoint_rot [ModelHypotheses] (ε r : ℝ) (h : 0<r ∧ r<ε ∧ ε<1)
    (z y : Fin 2 → ℝ) :
    angularPoint ε ⟨lt_trans h.1 h.2.1, h.2.2⟩
        ((PeriodTorusHigherHomology.coordinateProjection 2 (rotC z), ⟨r, h.1, h.2.1⟩),
          PeriodTorusHigherHomology.coordinateProjection 2 y) =
      markingInto ε r ⟨h.1,h.2.1,h.2.2.le⟩
        (productF (PeriodTorusHigherHomology.coordinateProjection 2 z,
          PeriodTorusHigherHomology.coordinateProjection 2 y)) := by
  apply Subtype.ext
  rw [markingInto_val]
  have hF : productF (PeriodTorusHigherHomology.coordinateProjection 2 z,
      PeriodTorusHigherHomology.coordinateProjection 2 y) =
      PeriodTorusHigherHomology.coordinateProjection 4 ![z 0, z 1, y 0, y 1] := by
    funext i; fin_cases i <;> rfl
  rw [hF]
  show _ = sectorMark r _ 0 _
  obtain ⟨hu', ht', hmark⟩ := sectorMark_lift r ⟨h.1, h.2.1.trans h.2.2⟩ 0 ![z 0, z 1, y 0, y 1]
  rw [hmark]
  show capAngularAction (_, ((positiveLogChart ε _).symm _).val.val) = _
  rw [positiveLogChart_inverse]
  obtain ⟨hu, hval⟩ := positiveExpCover_value ε ⟨lt_trans h.1 h.2.1, h.2.2⟩ (rotC z) ⟨r, h.1, h.2.1⟩
  have hcap : (positiveCoverProjection (positiveExpCover ε ⟨lt_trans h.1 h.2.1, h.2.2⟩ (rotC z)
      ⟨r, h.1, h.2.1⟩)).val = capMk ⟨torusPoint _ hu, by
        rw [← hval]; exact (positiveExpCover ε _ (rotC z) ⟨r, h.1, h.2.1⟩).val.2⟩ :=
    congrArg capMk (Subtype.ext hval)
  rw [hcap, capAngularAction_torusPoint]
  congr 1
  apply Subtype.ext
  show chart (0,0,true) _ = chart (0,0,true) (torusCoordinates _)
  congr 1
  funext k
  fin_cases k <;> simp [inwardAngularChart, torusCoordinates, rotC, rotHom, toCircle_coe]
  · rw [← AddCircle.coe_neg, ← AddCircle.coe_sub, toCircle_coe, Complex.exp_add, Complex.exp_add]
    have : Complex.exp (2 * Real.pi * ((-y 0 - y 1 : ℝ) : ℂ) * Complex.I) =
        (Complex.exp (2 * Real.pi * (y 0 : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * (y 1 : ℂ) * Complex.I))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  · exact (Complex.exp_add _ _).symm
  · exact (Complex.exp_add _ _).symm

/-! ### The marked homotopy -/

/-- The boundary point of the base point `z`, pushed into the interior. -/
private def pushedPoint [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) (z : TB) : PositiveInteriorTube ε :=
  ⟨pushH ε hε (1, (positiveBoundaryParam z).val), pushH_one ε hε z⟩

private theorem continuous_pushedPoint [ModelHypotheses] (ε : ℝ) (hε : 0 < ε) :
    Continuous (pushedPoint ε hε) :=
  Continuous.subtype_mk ((pushH ε hε).continuous.comp (continuous_const.prodMk
    (continuous_subtype_val.comp positiveBoundaryParam.continuous))) _

/-- The logarithmic coordinate of the pushed boundary is the class of the logarithmic lift. -/
private theorem pushedPoint_lift [ModelHypotheses] (ε : ℝ) (hε : 0<ε ∧ ε<1) (z : Fin 2 → ℝ) :
    (positiveLogChart ε hε (pushedPoint ε hε.1 (PeriodTorusHigherHomology.coordinateProjection 2 z))).1 =
      PeriodTorusHigherHomology.coordinateProjection 2 (liftF ε hε.1 z) := by
  have : pushedPoint ε hε.1 (PeriodTorusHigherHomology.coordinateProjection 2 z) =
      ⟨positiveCoverProjection (pushLift ε hε.1 (1,z)), pushLift_one_depth ε hε.1 z⟩ :=
    Subtype.ext (pushLift_proj ε hε.1 1 z).symm
  rw [this, positiveLogChart_lift]
  rfl

private theorem convex_mem (a r ε : ℝ) (ha : 0 < a ∧ a < ε) (hr : 0 < r ∧ r < ε)
    (s : unitInterval) : 0 < (1-(s:ℝ))*a + (s:ℝ)*r ∧ (1-(s:ℝ))*a + (s:ℝ)*r < ε := by
  have h1 : 0 ≤ (s:ℝ) := s.2.1
  have h2 : 0 ≤ 1 - (s:ℝ) := sub_nonneg.mpr s.2.2
  have e1 := mul_le_mul_of_nonneg_left (min_le_left a r) h2
  have e2 := mul_le_mul_of_nonneg_left (min_le_right a r) h1
  have e3 := mul_le_mul_of_nonneg_left (le_max_left a r) h2
  have e4 := mul_le_mul_of_nonneg_left (le_max_right a r) h1
  have hm : 0 < min a r := lt_min ha.1 hr.1
  have hM : max a r < ε := max_lt ha.2 hr.2
  have q1 : (1-(s:ℝ))*min a r + (s:ℝ)*min a r = min a r := by ring
  have q2 : (1-(s:ℝ))*max a r + (s:ℝ)*max a r = max a r := by ring
  constructor <;> linarith

/-- **The marked homotopy in every tube.** For `0 < r < ε < 1` the collapse onto the central
fibre, included in the tube `{|t| < ε}`, is homotopic in the tube to the marking `j_r`. -/
theorem collapse_marking_homotopic [ModelHypotheses] (ε r : ℝ)
    (h : 0<r ∧ r<ε ∧ ε<1) :
    ((fibreIntoTube ε (lt_trans h.1 h.2.1)).comp collapse).Homotopic
      (markingInto ε r ⟨h.1,h.2.1,h.2.2.le⟩) := by
  have hε0 : 0 < ε := lt_trans h.1 h.2.1
  have hε : 0<ε ∧ ε<1 := ⟨hε0, h.2.2⟩
  have hcl : Continuous fun z : TB => positiveLogChart ε hε (pushedPoint ε hε0 z) :=
    (positiveLogChart ε hε).continuous.comp (continuous_pushedPoint ε hε0)
  let M0 : C(TB × Tf, TubeAt ε) :=
    ((fibreIntoTube ε hε0).comp collapse).comp (productF : C(TB × Tf, F))
  let M1 : C(TB × Tf, TubeAt ε) := (angularPoint ε hε).comp
    ⟨fun x => (positiveLogChart ε hε (pushedPoint ε hε0 x.1), x.2),
      (hcl.comp continuous_fst).prodMk continuous_snd⟩
  let M2 : C(TB × Tf, TubeAt ε) := (angularPoint ε hε).comp
    ⟨fun x => (((positiveLogChart ε hε (pushedPoint ε hε0 x.1)).1, ⟨r, h.1, h.2.1⟩), x.2),
      ((continuous_fst.comp (hcl.comp continuous_fst)).prodMk continuous_const).prodMk
        continuous_snd⟩
  let M3 : C(TB × Tf, TubeAt ε) :=
    (markingInto ε r ⟨h.1,h.2.1,h.2.2.le⟩).comp (productF : C(TB × Tf, F))
  -- the push of the boundary, acted on by the angular torus
  have hH1 : ∀ sx : unitInterval × TB × Tf, ‖q (capAngularAction (sx.2.2,
      (pushH ε hε0 (sx.1, (positiveBoundaryParam sx.2.1).val)).val))‖ < ε := fun sx => by
    rw [capAngularAction_height, positiveDepth_norm]
    exact pushH_boundary_lt ε hε0 sx.1 sx.2.1
  have hcH1 : Continuous fun sx : unitInterval × TB × Tf => capAngularAction (sx.2.2,
      (pushH ε hε0 (sx.1, (positiveBoundaryParam sx.2.1).val)).val) :=
    capAngularAction.continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk (continuous_subtype_val.comp
        ((pushH ε hε0).continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
          (positiveBoundaryParam.continuous.comp (continuous_fst.comp continuous_snd)))))))
  have H1 : M0.Homotopic M1 := ⟨{
    toFun := fun sx => ⟨_, hH1 sx⟩
    continuous_toFun := Continuous.subtype_mk hcH1 hH1
    map_zero_left := fun x => Subtype.ext (by
      show capAngularAction (x.2, (pushH ε hε0 (0, (positiveBoundaryParam x.1).val)).val) =
        (collapse (productF (x.1, x.2))).val
      rw [pushH_zero, collapseProd_boundaryParam])
    map_one_left := fun x => Subtype.ext (by
      show _ = capAngularAction (x.2, ((positiveLogChart ε hε).symm
        (positiveLogChart ε hε (pushedPoint ε hε0 x.1))).val.val)
      rw [Homeomorph.symm_apply_apply]
      rfl) }⟩
  -- moving the height to `r`
  have H2 : M1.Homotopic M2 := ⟨{
    toFun := fun sx => angularPoint ε hε
      (((positiveLogChart ε hε (pushedPoint ε hε0 sx.2.1)).1,
        ⟨(1-(sx.1:ℝ))*(positiveLogChart ε hε (pushedPoint ε hε0 sx.2.1)).2.val + (sx.1:ℝ)*r,
          convex_mem _ r ε (positiveLogChart ε hε (pushedPoint ε hε0 sx.2.1)).2.2 ⟨h.1, h.2.1⟩
            sx.1⟩), sx.2.2)
    continuous_toFun := by
      refine (angularPoint ε hε).continuous.comp (Continuous.prodMk (Continuous.prodMk
        (continuous_fst.comp (hcl.comp (continuous_fst.comp continuous_snd)))
        (Continuous.subtype_mk ?_ _)) (continuous_snd.comp continuous_snd))
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (continuous_snd.comp (hcl.comp
          (continuous_fst.comp continuous_snd))))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    map_zero_left := fun x => by
      show angularPoint ε hε _ = angularPoint ε hε _
      congr 2
      exact Prod.ext rfl (Subtype.ext (by simp))
    map_one_left := fun x => by
      show angularPoint ε hε _ = angularPoint ε hε _
      congr 2
      exact Prod.ext rfl (Subtype.ext (by simp)) }⟩
  -- the straight-line homotopy from the logarithmic lift to the rotation
  have H3 : M2.Homotopic M3 := ⟨{
    toFun := fun sx => angularPoint ε hε ((interpolation ε hε0 (sx.1, sx.2.1), ⟨r, h.1, h.2.1⟩),
      sx.2.2)
    continuous_toFun := (angularPoint ε hε).continuous.comp (Continuous.prodMk
      (((interpolation ε hε0).continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk continuous_const)
      (continuous_snd.comp continuous_snd))
    map_zero_left := fun x => by
      obtain ⟨z, hz⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 x.1
      show angularPoint ε hε _ = angularPoint ε hε _
      congr 3
      rw [← hz, interpolation_apply, pushedPoint_lift]
      simp
    map_one_left := fun x => by
      obtain ⟨z, hz⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 x.1
      obtain ⟨y, hy⟩ := PeriodTorusHigherHomology.coordinateProjection_surjective 2 x.2
      show angularPoint ε hε ((interpolation ε hε0 (1, x.1), ⟨r, h.1, h.2.1⟩), x.2) =
        markingInto ε r ⟨h.1,h.2.1,h.2.2.le⟩ (productF (x.1, x.2))
      rw [← hz, ← hy, interpolation_apply]
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact angularPoint_rot ε r h z y }⟩
  have H : M0.Homotopic M3 := (H1.trans H2).trans H3
  have H' := H.comp (ContinuousMap.Homotopic.refl (productF.symm : C(F, TB × Tf)))
  convert H' using 1 <;> ext1 x <;> simp [M0, M3]

end Geometry.Toric.A2
