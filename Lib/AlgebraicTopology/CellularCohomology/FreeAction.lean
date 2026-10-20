/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.FiniteQuotientGeometry
import Lib.AlgebraicTopology.CellularCohomology.Basic

/-!
# The lifted CW structure on a finite covering

Let `p : X → Y` be a covering map of degree `m > 0` and let `Y` carry a finite CW structure.  Every
characteristic map `Φ : Dⁿ → Y` lifts through `p`, the disk being simply connected and locally
path connected, and the lifts are indexed by the fibre over `Φ(0)`: a lift is determined by its
value at any one point.  The lifted maps are the characteristic maps of a finite CW structure on
`X` (`liftedCW`, `liftedFinite`) with `m` cells over every cell of `Y` (`lifted_cell_count`), so
`χ(X) = m χ(Y)` for the cellular Euler characteristics (`lifted_euler`; Hatcher, *Algebraic
Topology*, §2.2, Exercise 2.2.29 / the discussion of covering spaces and Euler characteristics).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open IntegralCellularCohomology SingularIntegralCohomology
attribute [local instance 2000] Rep.hV2
open scoped ContinuousMap

namespace FreeCellularAction

open Set Metric Topology

/-! ### The closed disk -/

/-- The closed unit disk of `ℝⁿ` (for the sup norm). -/
abbrev Disk (n : ℕ) : Type := closedBall (0 : Fin n → ℝ) 1

instance disk_simplyConnected (n : ℕ) : SimplyConnectedSpace (Disk n) :=
  haveI := (convex_closedBall (0 : Fin n → ℝ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  inferInstance

instance disk_locallyPathConnected (n : ℕ) : LocallyPathConnectedSpace (Disk n) :=
  (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace

/-- The center of the disk. -/
def diskCenter (n : ℕ) : Disk n := ⟨0, mem_closedBall_self zero_le_one⟩

section Lift

variable {X Y : TopCat.{0}} [Topology.CWComplex (Set.univ : Set Y)]
  (p : X ⟶ Y) (hp : IsCoveringMap p)

/-- The characteristic map of a cell of `Y` on the closed disk. -/
def cellMap (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) : C(Disk n, Y) :=
  ⟨fun t => Topology.CWComplex.map n i t,
    (Topology.CWComplex.continuousOn n i).domRestrict⟩

/-- The points over the center of a cell. -/
abbrev Fiber (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) : Type :=
  {x : X // p x = Topology.CWComplex.map n i 0}

/-- The lift of a characteristic map through `p` with prescribed value at `t₀`. -/
def liftAt (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (t₀ : Disk n) (x : X)
    (hx : p x = cellMap n i t₀) : C(Disk n, X) :=
  (hp.existsUnique_continuousMap_lifts (cellMap n i) t₀ x hx).exists.choose

theorem liftAt_spec (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (t₀ : Disk n)
    (x : X) (hx : p x = cellMap n i t₀) :
    liftAt p hp n i t₀ x hx t₀ = x ∧ p ∘ liftAt p hp n i t₀ x hx = cellMap n i :=
  (hp.existsUnique_continuousMap_lifts (cellMap n i) t₀ x hx).exists.choose_spec

/-- The lift of a characteristic map through the point `x` over its center. -/
def lift (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i) :
    C(Disk n, X) :=
  liftAt p hp n i (diskCenter n) x.1 x.2

theorem lift_center (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i) :
    lift p hp n i x (diskCenter n) = x.1 :=
  (liftAt_spec p hp n i _ _ _).1

theorem lift_lifts (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i)
    (t : Disk n) : p (lift p hp n i x t) = Topology.CWComplex.map n i t :=
  congrFun (liftAt_spec p hp n i _ _ _).2 t

/-- Every lift of a characteristic map is one of the lifts through the fibre over the center. -/
theorem eq_lift (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (F : C(Disk n, X))
    (hF : ∀ t, p (F t) = Topology.CWComplex.map n i t) :
    F = lift p hp n i ⟨F (diskCenter n), hF _⟩ :=
  DFunLike.coe_injective (hp.eq_of_comp_eq F.continuous
    (lift p hp n i ⟨F (diskCenter n), hF _⟩).continuous
    (funext fun t => (hF t).trans (lift_lifts p hp n i _ t).symm) (diskCenter n)
    (lift_center p hp n i ⟨F (diskCenter n), hF _⟩).symm)

/-- Every point over a point of a closed cell lies on one of the lifts. -/
theorem exists_lift_eq (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (t : Disk n)
    (z : X) (hz : p z = Topology.CWComplex.map n i t) :
    ∃ x : Fiber p n i, lift p hp n i x t = z := by
  set F := liftAt p hp n i t z hz
  have hF : ∀ s, p (F s) = Topology.CWComplex.map n i s :=
    fun s => congrFun (liftAt_spec p hp n i t z hz).2 s
  refine ⟨⟨F (diskCenter n), hF _⟩, ?_⟩
  rw [← eq_lift p hp n i F hF]
  exact (liftAt_spec p hp n i t z hz).1

/-- Two lifts agreeing at one point are equal. -/
theorem lift_injective (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n)
    (x x' : Fiber p n i) (t : Disk n) (h : lift p hp n i x t = lift p hp n i x' t) : x = x' := by
  have he := hp.eq_of_comp_eq (lift p hp n i x).continuous (lift p hp n i x').continuous
    (funext fun s => (lift_lifts p hp n i x s).trans (lift_lifts p hp n i x' s).symm) t h
  apply Subtype.ext
  rw [← lift_center p hp n i x, ← lift_center p hp n i x', he]

/-- The lifted characteristic map as a function on `ℝⁿ` (its values off the disk are irrelevant). -/
def liftFun (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i)
    (t : Fin n → ℝ) : X :=
  if ht : t ∈ closedBall (0 : Fin n → ℝ) 1 then lift p hp n i x ⟨t, ht⟩ else x.1

theorem liftFun_of_mem (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n)
    (x : Fiber p n i) {t : Fin n → ℝ} (ht : t ∈ closedBall (0 : Fin n → ℝ) 1) :
    liftFun p hp n i x t = lift p hp n i x ⟨t, ht⟩ :=
  dif_pos ht

theorem liftFun_lifts (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n)
    (x : Fiber p n i) {t : Fin n → ℝ} (ht : t ∈ closedBall (0 : Fin n → ℝ) 1) :
    p (liftFun p hp n i x t) = Topology.CWComplex.map n i t := by
  rw [liftFun_of_mem p hp n i x ht, lift_lifts]

/-- The lifted characteristic map. -/
def liftedMap (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i) :
    PartialEquiv (Fin n → ℝ) X where
  toFun := liftFun p hp n i x
  invFun z := (Topology.CWComplex.map n i).symm (p z)
  source := ball 0 1
  target := liftFun p hp n i x '' ball 0 1
  map_source' t ht := ⟨t, ht, rfl⟩
  map_target' := by
    rintro _ ⟨t, ht, rfl⟩
    rw [liftFun_lifts p hp n i x (ball_subset_closedBall ht)]
    have hs : t ∈ (Topology.CWComplex.map n i).source := by
      rw [Topology.CWComplex.source_eq]; exact ht
    rw [(Topology.CWComplex.map n i).left_inv hs]
    exact ht
  left_inv' t ht := by
    have hs : t ∈ (Topology.CWComplex.map n i).source := by
      rw [Topology.CWComplex.source_eq]; exact ht
    show (Topology.CWComplex.map n i).symm (p (liftFun p hp n i x t)) = t
    rw [liftFun_lifts p hp n i x (ball_subset_closedBall ht)]
    exact (Topology.CWComplex.map n i).left_inv hs
  right_inv' := by
    rintro _ ⟨t, ht, rfl⟩
    have hs : t ∈ (Topology.CWComplex.map n i).source := by
      rw [Topology.CWComplex.source_eq]; exact ht
    show liftFun p hp n i x ((Topology.CWComplex.map n i).symm (p (liftFun p hp n i x t))) = _
    rw [liftFun_lifts p hp n i x (ball_subset_closedBall ht), (Topology.CWComplex.map n i).left_inv hs]

theorem liftedMap_apply (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n)
    (x : Fiber p n i) (t : Fin n → ℝ) : liftedMap p hp n i x t = liftFun p hp n i x t :=
  rfl

/-- The lifted closed cell over a point of the closed cell. -/
theorem mem_liftedMap_image (n : ℕ) (i : Topology.CWComplex.cell (Set.univ : Set Y) n)
    {t : Fin n → ℝ} (ht : t ∈ closedBall (0 : Fin n → ℝ) 1) (z : X)
    (hz : p z = Topology.CWComplex.map n i t) :
    ∃ x : Fiber p n i, z ∈ liftedMap p hp n i x '' closedBall 0 1 := by
  obtain ⟨x, hx⟩ := exists_lift_eq p hp n i ⟨t, ht⟩ z hz
  exact ⟨x, t, ht, by rw [liftedMap_apply, liftFun_of_mem p hp n i x ht, hx]⟩

end Lift

/-! ### The lifted CW structure -/

variable {X Y : TopCat.{0}} [Topology.CWComplex (Set.univ : Set Y)]

/-- The fibres of a covering of constant positive degree are finite. -/
theorem fiber_finite (p : X ⟶ Y) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) (n : ℕ)
    (i : Topology.CWComplex.cell (Set.univ : Set Y) n) : _root_.Finite (Fiber p n i) :=
  (Nat.card_pos_iff.mp (by rw [hm]; exact hmpos)).2

theorem cellX_finite [Topology.CWComplex.Finite (Set.univ : Set Y)] (p : X ⟶ Y) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) (n : ℕ) :
    _root_.Finite (Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i) := by
  have := fun i => fiber_finite p m hmpos hm n i
  have : _root_.Finite (Topology.CWComplex.cell (Set.univ : Set Y) n) :=
    Topology.RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set Y)) (D := ∅) n
  infer_instance

theorem cellX_eventually_isEmpty [Topology.CWComplex.Finite (Set.univ : Set Y)] (p : X ⟶ Y) :
    ∀ᶠ n in Filter.atTop,
      IsEmpty (Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i) := by
  filter_upwards [Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
    (C := (Set.univ : Set Y)) (D := ∅)] with n hn
  exact ⟨fun ⟨i, _⟩ => hn.false i⟩

theorem liftedMap_pairwiseDisjoint (p : X ⟶ Y) (hp : IsCoveringMap p) :
    (Set.univ : Set (Σ n, Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i)).PairwiseDisjoint
      (fun c => liftedMap p hp c.1 c.2.1 c.2.2 '' ball 0 1) := by
  rintro ⟨n, i, x⟩ - ⟨n', i', x'⟩ - hne
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
  have hY : (Topology.CWComplex.map n i t) = Topology.CWComplex.map n' i' t' := by
    rw [← liftFun_lifts p hp n i x (ball_subset_closedBall ht),
      ← liftFun_lifts p hp n' i' x' (ball_subset_closedBall ht')]
    exact congrArg p he.symm
  have hcell : (⟨n, i⟩ : Σ n, Topology.CWComplex.cell (Set.univ : Set Y) n) = ⟨n', i'⟩ := by
    by_contra hc
    have hd := Topology.CWComplex.pairwiseDisjoint' (C := (Set.univ : Set Y)) (Set.mem_univ _)
      (Set.mem_univ _) hc
    exact Set.disjoint_left.mp hd ⟨t, ht, rfl⟩ ⟨t', ht', hY.symm⟩
  obtain ⟨rfl, hii⟩ := Sigma.mk.inj_iff.mp hcell
  obtain rfl := eq_of_heq hii
  have htt : t = t' := by
    have hs : t ∈ (Topology.CWComplex.map n i).source := by
      rw [Topology.CWComplex.source_eq]; exact ht
    have hs' : t' ∈ (Topology.CWComplex.map n i).source := by
      rw [Topology.CWComplex.source_eq]; exact ht'
    exact (Topology.CWComplex.map n i).injOn hs hs' hY
  subst htt
  have hxx : x = x' := by
    apply lift_injective p hp n i x x' ⟨t, ball_subset_closedBall ht⟩
    rw [← liftFun_of_mem p hp n i x (ball_subset_closedBall ht),
      ← liftFun_of_mem p hp n i x' (ball_subset_closedBall ht)]
    exact he.symm
  exact hne (by rw [hxx])

theorem liftedMap_continuousOn (p : X ⟶ Y) (hp : IsCoveringMap p) (n : ℕ)
    (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i) :
    ContinuousOn (liftedMap p hp n i x) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (closedBall (0 : Fin n → ℝ) 1).domRestrict (liftedMap p hp n i x) = lift p hp n i x := by
    funext t
    exact liftFun_of_mem p hp n i x t.2
  rw [h]
  exact (lift p hp n i x).continuous

theorem liftedMap_continuousOn_symm (p : X ⟶ Y) (hp : IsCoveringMap p) (n : ℕ)
    (i : Topology.CWComplex.cell (Set.univ : Set Y) n) (x : Fiber p n i) :
    ContinuousOn (liftedMap p hp n i x).symm (liftedMap p hp n i x).target := by
  refine (Topology.CWComplex.continuousOn_symm n i).comp p.hom.continuous.continuousOn ?_
  rintro _ ⟨t, ht, rfl⟩
  show p (liftFun p hp n i x t) ∈ _
  rw [liftFun_lifts p hp n i x (ball_subset_closedBall ht), ← PartialEquiv.image_source_eq_target,
    Topology.CWComplex.source_eq]
  exact ⟨t, ht, rfl⟩

theorem liftedMap_mapsTo (p : X ⟶ Y) (hp : IsCoveringMap p) (n : ℕ)
    (c : Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i) :
    MapsTo (liftedMap p hp n c.1 c.2) (sphere 0 1)
      (⋃ (m < n) (j : Σ i : Topology.CWComplex.cell (Set.univ : Set Y) m, Fiber p m i),
        liftedMap p hp m j.1 j.2 '' closedBall 0 1) := by
  intro s hs
  obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo' (C := (Set.univ : Set Y)) n c.1
  have hy := hI hs
  simp only [Set.mem_iUnion] at hy
  obtain ⟨k, hk, j, _, t, ht, hjt⟩ := hy
  have hz : p (liftedMap p hp n c.1 c.2 s) = Topology.CWComplex.map k j t := by
    rw [liftedMap_apply, liftFun_lifts p hp n c.1 c.2 (sphere_subset_closedBall hs), hjt]
  obtain ⟨x', hx'⟩ := mem_liftedMap_image p hp k j ht _ hz
  simp only [Set.mem_iUnion]
  exact ⟨k, hk, ⟨j, x'⟩, hx'⟩

theorem liftedMap_union (p : X ⟶ Y) (hp : IsCoveringMap p) :
    ⋃ (n : ℕ) (j : Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i),
      liftedMap p hp n j.1 j.2 '' closedBall 0 1 = (Set.univ : Set X) := by
  apply Set.eq_univ_of_forall
  intro z
  have hy : p z ∈ ⋃ (n : ℕ) (j : Topology.CWComplex.cell (Set.univ : Set Y) n),
      Topology.CWComplex.map n j '' closedBall 0 1 := by
    rw [Topology.CWComplex.union' (C := (Set.univ : Set Y))]
    exact Set.mem_univ _
  simp only [Set.mem_iUnion] at hy
  obtain ⟨n, j, t, ht, hjt⟩ := hy
  obtain ⟨x, hx⟩ := mem_liftedMap_image p hp n j ht z hjt.symm
  simp only [Set.mem_iUnion]
  exact ⟨n, ⟨j, x⟩, hx⟩

/-- **The lifted CW structure** on a finite covering of a finite CW complex: one cell for every
cell of `Y` and every point over its center. -/
@[instance_reducible]
def liftedCW {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)]
    [Topology.CWComplex.Finite (Set.univ : Set Y)]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) :
    Topology.CWComplex (Set.univ : Set X) :=
  Topology.CWComplex.mkFinite (Set.univ : Set X)
    (fun n => Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i)
    (fun n c => liftedMap p hp n c.1 c.2)
    (cellX_eventually_isEmpty p) (cellX_finite p m hmpos hm) (fun _ _ => rfl)
    (fun n c => liftedMap_continuousOn p hp n c.1 c.2)
    (fun n c => liftedMap_continuousOn_symm p hp n c.1 c.2)
    (liftedMap_pairwiseDisjoint p hp) (liftedMap_mapsTo p hp) (liftedMap_union p hp)

/-- The lifted structure has `m` cells over every cell of `Y`. -/
theorem lifted_cell_count {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)]
    [Topology.CWComplex.Finite (Set.univ : Set Y)]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) (n : ℕ) :
    letI := liftedCW p hp m hmpos hm
    Nat.card (Topology.CWComplex.cell (Set.univ : Set X) n) =
      m * Nat.card (Topology.CWComplex.cell (Set.univ : Set Y) n) := by
  show Nat.card (Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i) = _
  have : _root_.Finite (Topology.CWComplex.cell (Set.univ : Set Y) n) :=
    Topology.RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set Y)) (D := ∅) n
  have := Fintype.ofFinite (Topology.CWComplex.cell (Set.univ : Set Y) n)
  have := fun i => @Fintype.ofFinite _ (fiber_finite p m hmpos hm n i)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => (Nat.card_eq_fintype_card (α := Fiber p n i)).symm.trans
    (hm _), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The lifted CW structure is finite. -/
theorem liftedFinite {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)]
    [Topology.CWComplex.Finite (Set.univ : Set Y)]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) :
    letI := liftedCW p hp m hmpos hm
    Topology.CWComplex.Finite (Set.univ : Set X) :=
  Topology.CWComplex.finite_mkFinite (Set.univ : Set X)
    (fun n => Σ i : Topology.CWComplex.cell (Set.univ : Set Y) n, Fiber p n i)
    (fun n c => liftedMap p hp n c.1 c.2)
    (cellX_eventually_isEmpty p) (cellX_finite p m hmpos hm) (fun _ _ => rfl)
    (fun n c => liftedMap_continuousOn p hp n c.1 c.2)
    (fun n c => liftedMap_continuousOn_symm p hp n c.1 c.2)
    (liftedMap_pairwiseDisjoint p hp) (liftedMap_mapsTo p hp) (liftedMap_union p hp)

/-- **The Euler characteristic of a finite covering**: `χ(X) = m χ(Y)` for the lifted CW
structure. -/
theorem lifted_euler {X Y : TopCat.{0}} [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set Y)]
    [Topology.CWComplex.Finite (Set.univ : Set Y)]
    (p : X ⟶ Y) (hp : IsCoveringMap p) (m : ℕ) (hmpos : 0 < m)
    (hm : ∀ y, Nat.card {x : X // p x = y} = m) :
    letI := liftedCW p hp m hmpos hm
    letI := liftedFinite p hp m hmpos hm
    IntegralCellularCohomology.cellularEuler X =
      (m : ℤ) * IntegralCellularCohomology.cellularEuler Y := by
  let := liftedCW p hp m hmpos hm
  have := liftedFinite p hp m hmpos hm
  rw [cellularEuler, cellularEuler, mul_finsum]
  refine finsum_congr fun n => ?_
  rw [lifted_cell_count p hp m hmpos hm n]
  push_cast
  ring

end FreeCellularAction
