/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.MappingTorus.TranslationDefect
import Lib.Topology.Equivariant.AffineSections
import Lib.Geometry.Manifold.Equivariant.AffineSections

/-!
# Integral cocycles of equivariant translation sections

A group `G` acts on a lattice `Λ ⊂ E` through `R : G → Aut(Λ)`, hence on the torus `E / Λ`.  For a
`G`-space `U`, an equivariant map `f : U → E / Λ`, `f (g x) = R_g f(x)`, has a continuous lift `b`
when `U` is simply connected and locally path-connected; `d_g = b(gx) - R_g b(x)` is a lattice
cocycle independent of `x`, changing by a coboundary with the lift.  Its class in
`H¹(G, Λ) = Z¹ / B¹` (defined explicitly) is additive and invariant under equivariant homotopy, it
classifies equivariant maps up to equivariant homotopy, and every class occurs, continuously or
smoothly, under the hypotheses for equivariant affine sections.
-/

universe u v w

noncomputable section

open Set Function Topology
open scoped ContDiff Manifold BigOperators

namespace EquivariantTranslation

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Type v} [Group G]

/-- A lattice in a real normed space with an action of a group by continuous linear
automorphisms preserving it. -/
structure Data (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (G : Type v) [Group G] where
  /-- The lattice. -/
  lattice : Submodule ℤ E
  /-- The real action. -/
  realAction : G →* (E ≃L[ℝ] E)
  /-- The action restricted to the lattice. -/
  integralAction : G →* (lattice ≃ₗ[ℤ] lattice)
  /-- The restriction agrees with the real action. -/
  integral_apply : ∀ g l, (integralAction g l : E) = realAction g l

namespace Data

/-- The torus `E / Λ`. -/
abbrev Fibre (D : Data E G) := E ⧸ D.lattice

/-- Each group element maps the lattice onto itself. -/
private theorem map_lattice (D : Data E G) (g : G) :
    D.lattice.map (((D.realAction g).toLinearEquiv.restrictScalars ℤ : E ≃ₗ[ℤ] E) : E →ₗ[ℤ] E) =
      D.lattice := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change D.realAction g x ∈ D.lattice
    rw [← D.integral_apply g ⟨x, hx⟩]
    exact (D.integralAction g ⟨x, hx⟩).2
  · intro hy
    refine ⟨((D.integralAction g).symm ⟨y, hy⟩ : E), ((D.integralAction g).symm ⟨y, hy⟩).2, ?_⟩
    change D.realAction g ((D.integralAction g).symm ⟨y, hy⟩ : E) = y
    rw [← D.integral_apply, LinearEquiv.apply_symm_apply]

/-- The action on the torus. -/
def fibreAction (D : Data E G) : G → (D.Fibre ≃ₜ+ D.Fibre) := fun g =>
  { toAddEquiv :=
      (Submodule.Quotient.equiv D.lattice D.lattice
        ((D.realAction g).toLinearEquiv.restrictScalars ℤ) (D.map_lattice g)).toAddEquiv
    continuous_toFun := by
      apply (Submodule.isQuotientMap_mkQ D.lattice).continuous_iff.mpr
      exact (Submodule.continuous_mkQ D.lattice).comp (D.realAction g).continuous
    continuous_invFun := by
      apply (Submodule.isQuotientMap_mkQ D.lattice).continuous_iff.mpr
      exact (Submodule.continuous_mkQ D.lattice).comp (D.realAction g).symm.continuous }

theorem fibreAction_mk (D : Data E G) (g : G) (x : E) :
    D.fibreAction g (D.lattice.mkQ x) = D.lattice.mkQ (D.realAction g x) :=
  rfl

/-- The lattice cocycles `d_{gh} = d_g + R_g d_h`. -/
def cocycles (D : Data E G) : AddSubgroup (G → D.lattice) where
  carrier := {d | ∀ g h, d (g * h) = d g + D.integralAction g (d h)}
  add_mem' := by
    intro d d' hd hd' g h
    simp only [Pi.add_apply, hd g h, hd' g h, map_add]
    abel
  zero_mem' := by
    intro g h
    simp
  neg_mem' := by
    intro d hd g h
    simp only [Pi.neg_apply, hd g h, map_neg]
    abel

theorem cocycles_carrier (D : Data E G) :
    (D.cocycles : Set (G → D.lattice)) = {d | ∀ g h, d (g * h) = d g + D.integralAction g (d h)} :=
  rfl

/-- The coboundaries `g ↦ l - R_g l`. -/
def coboundary (D : Data E G) : D.lattice →+ D.cocycles where
  toFun l := ⟨fun g => l - D.integralAction g l, fun g h => by
    change l - D.integralAction (g * h) l = (l - D.integralAction g l) +
      D.integralAction g (l - D.integralAction h l)
    rw [map_mul, map_sub]
    change l - D.integralAction g (D.integralAction h l) = _
    abel⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    simp
  map_add' l l' := by
    apply Subtype.ext
    funext g
    simp only [map_add, AddSubgroup.coe_add, Pi.add_apply]
    abel

theorem coboundary_apply (D : Data E G) (l : D.lattice) (g : G) :
    (D.coboundary l).1 g = l - D.integralAction g l :=
  rfl

/-- The first cohomology `Z¹ / B¹`. -/
abbrev H1 (D : Data E G) := D.cocycles ⧸ D.coboundary.range

variable {U : Type w} [TopologicalSpace U] [MulAction G U]

/-- The equivariant maps `f (g x) = R_g f(x)` into the torus. -/
def sections (D : Data E G) (U : Type w) [TopologicalSpace U] [MulAction G U] :
    AddSubgroup C(U, D.Fibre) where
  carrier := {f | ∀ g x, f (g • x) = D.fibreAction g (f x)}
  add_mem' := by
    intro f f' hf hf' g x
    simp only [ContinuousMap.add_apply, hf g x, hf' g x, map_add]
  zero_mem' := by
    intro g x
    simp
  neg_mem' := by
    intro f hf g x
    simp only [ContinuousMap.neg_apply, hf g x, map_neg]

theorem sections_carrier (D : Data E G) :
    (D.sections U : Set C(U, D.Fibre)) = {f | ∀ g x, f (g • x) = D.fibreAction g (f x)} :=
  rfl

/-- Changing the lift by a lattice vector changes the defect by a coboundary. -/
theorem lift_change (D : Data E G) (b : U → E) (l : D.lattice) (g : G) (x : U) :
    (b (g • x) + l) - D.realAction g (b x + l) =
      b (g • x) - D.realAction g (b x) + (D.coboundary l).1 g := by
  rw [coboundary_apply, Submodule.coe_sub, D.integral_apply, map_add]
  abel

/-- The lattice datum with trivial monodromy, carrying the lifting results for the torus. -/
def toLatticeData (D : Data E G) : MappingTorus.LatticeModel.Data E :=
  ⟨D.lattice, ContinuousLinearEquiv.refl ℝ E, LinearEquiv.refl ℤ D.lattice, fun _ => rfl⟩

/-- The defect `b(gx) - R_g b(x)` of a continuous lift of an equivariant map into the torus is a
lattice cocycle independent of the point. -/
theorem lift_cocycle (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [ConnectedSpace U] (f : D.sections U) (b : C(U, E))
    (hb : ∀ x, D.lattice.mkQ (b x) = f.1 x) :
    ∃ d : D.cocycles, ∀ g x, b (g • x) - D.realAction g (b x) = (d.1 g : E) := by
  have hmem : ∀ g x, b (g • x) - D.realAction g (b x) ∈ D.lattice := by
    intro g x
    apply (Submodule.Quotient.eq D.lattice).mp
    change D.lattice.mkQ (b (g • x)) = D.lattice.mkQ (D.realAction g (b x))
    rw [hb, f.2 g x, ← hb]
    rfl
  have hconst : ∀ g x y, b (g • x) - D.realAction g (b x) = b (g • y) - D.realAction g (b y) := by
    intro g x y
    let k : U → D.lattice := fun x => ⟨_, hmem g x⟩
    have hk : Continuous k := ((b.continuous.comp (continuous_const_smul g)).sub
      ((D.realAction g).continuous.comp b.continuous)).subtype_mk _
    exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hk (x := x) (y := y))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  let d : G → D.lattice := fun g => ⟨_, hmem g x₀⟩
  have hd : d ∈ D.cocycles := by
    intro g h
    apply Subtype.ext
    simp only [d, Submodule.coe_add, D.integral_apply]
    rw [hconst g x₀ (h • x₀), mul_smul, map_mul]
    change _ = _ + D.realAction g (b (h • x₀) - D.realAction h (b x₀))
    rw [map_sub]
    change b (g • h • x₀) - D.realAction g (D.realAction h (b x₀)) = _
    abel
  exact ⟨⟨d, hd⟩, fun g x => hconst g x x₀⟩

/-- Every equivariant map into the torus has a continuous lift. -/
theorem exists_lift (D : Data E G) [DiscreteTopology D.lattice] [SimplyConnectedSpace U]
    [LocallyPathConnectedSpace U] (f : D.sections U) :
    ∃ b : C(U, E), ∀ x, D.lattice.mkQ (b x) = f.1 x := by
  have : DiscreteTopology D.toLatticeData.lattice := inferInstanceAs (DiscreteTopology D.lattice)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  obtain ⟨y, hy⟩ := D.lattice.mkQ_surjective (f.1 x₀)
  obtain ⟨b, ⟨-, hb⟩, -⟩ := D.toLatticeData.lift_unique (U := U) f.1 x₀ y hy
  exact ⟨b, hb⟩

/-- Two lifts with cocycles give the same class. -/
private theorem cocycle_class_eq (D : Data E G) [DiscreteTopology D.lattice] [ConnectedSpace U]
    (f : D.sections U) (b b' : C(U, E)) (hb : ∀ x, D.lattice.mkQ (b x) = f.1 x)
    (hb' : ∀ x, D.lattice.mkQ (b' x) = f.1 x) (d d' : D.cocycles)
    (hd : ∀ g x, b (g • x) - D.realAction g (b x) = (d.1 g : E))
    (hd' : ∀ g x, b' (g • x) - D.realAction g (b' x) = (d'.1 g : E)) :
    (QuotientAddGroup.mk d : D.H1) = QuotientAddGroup.mk d' := by
  have : DiscreteTopology D.toLatticeData.lattice := inferInstanceAs (DiscreteTopology D.lattice)
  obtain ⟨l, hl⟩ := D.toLatticeData.lifts_differ (U := U) b b' (fun y => by
    change D.lattice.mkQ (b y) = D.lattice.mkQ (b' y)
    rw [hb, hb'])
  apply (QuotientAddGroup.eq).mpr
  refine ⟨l, ?_⟩
  apply Subtype.ext
  funext g
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
  apply Subtype.ext
  have h1 := hd' g x₀
  rw [hl, hl, lift_change D b l g x₀, hd] at h1
  change ((D.coboundary l).1 g : E) = ((-d + d').1 g : E)
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    Submodule.coe_add, Submodule.coe_neg]
  rw [← h1]
  abel

/-- The class of an equivariant map in `H¹(G, Λ)` computed from a chosen lift. -/
private def classOf (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (f : D.sections U) : D.H1 :=
  QuotientAddGroup.mk
    (D.lift_cocycle f (D.exists_lift f).choose (D.exists_lift f).choose_spec).choose

private theorem classOf_lift (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f : D.sections U) (b : C(U, E)) (hb : ∀ x, D.lattice.mkQ (b x) = f.1 x)
    (d : D.cocycles) (hd : ∀ g x, b (g • x) - D.realAction g (b x) = (d.1 g : E)) :
    D.classOf f = QuotientAddGroup.mk d :=
  D.cocycle_class_eq f _ b (D.exists_lift f).choose_spec hb _ d
    (D.lift_cocycle f (D.exists_lift f).choose (D.exists_lift f).choose_spec).choose_spec hd

/-- The class of an equivariant map in `H¹(G, Λ)`. -/
def defectHom (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] : D.sections U →+ D.H1 where
  toFun f := D.classOf f
  map_zero' := by
    rw [D.classOf_lift 0 0 (fun x => rfl) 0 (fun g x => by simp)]
    rfl
  map_add' f f' := by
    obtain ⟨b, hb⟩ := D.exists_lift f
    obtain ⟨d, hd⟩ := D.lift_cocycle f b hb
    obtain ⟨b', hb'⟩ := D.exists_lift f'
    obtain ⟨d', hd'⟩ := D.lift_cocycle f' b' hb'
    rw [D.classOf_lift f b hb d hd, D.classOf_lift f' b' hb' d' hd',
      D.classOf_lift (f + f') (b + b') (fun x => by
        simp only [ContinuousMap.add_apply, map_add, hb, hb', AddSubgroup.coe_add]) (d + d')
        (fun g x => by
          simp only [ContinuousMap.add_apply, map_add, ← hd g x, ← hd' g x, AddSubgroup.coe_add,
            Pi.add_apply, Submodule.coe_add]
          abel)]
    rfl

/-- The class is computed by any lift. -/
theorem defectHom_lift (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f : D.sections U) (b : C(U, E)) (hb : ∀ x, D.lattice.mkQ (b x) = f.1 x)
    (d : D.cocycles) (hd : ∀ g x, b (g • x) - D.realAction g (b x) = (d.1 g : E)) :
    D.defectHom f = QuotientAddGroup.mk d :=
  D.classOf_lift f b hb d hd

/-- Equivariant homotopy of equivariant maps into the torus. -/
def Homotopic (D : Data E G) (f g : D.sections U) : Prop :=
  ∃ H : C(unitInterval × U, D.Fibre),
    (∀ x, H (0, x) = f.1 x) ∧ (∀ x, H (1, x) = g.1 x) ∧
    ∀ t a x, H (t, a • x) = D.fibreAction a (H (t, x))

/-- Equivariantly homotopic maps have the same class. -/
theorem homotopy_invariance (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f g : D.sections U) (h : D.Homotopic f g) : D.defectHom f = D.defectHom g := by
  obtain ⟨H, h0, h1, hH⟩ := h
  obtain ⟨b, hb⟩ := D.exists_lift f
  have hcov : IsCoveringMap (D.lattice.mkQ : E → D.Fibre) := by
    have : DiscreteTopology D.toLatticeData.lattice := inferInstanceAs (DiscreteTopology D.lattice)
    exact D.toLatticeData.lattice_covering.1
  let B := hcov.liftHomotopy H b (fun x => by rw [h0, hb])
  have hBl : ∀ p, D.lattice.mkQ (B p) = H p := fun p => congrFun (hcov.liftHomotopy_lifts H b _) p
  have hB0 : ∀ x, B (0, x) = b x := fun x => hcov.liftHomotopy_zero H b _ x
  -- the lattice-valued defect of the lifted homotopy is constant in time
  have hmem : ∀ a (p : unitInterval × U), B (p.1, a • p.2) - D.realAction a (B p) ∈ D.lattice := by
    intro a p
    apply (Submodule.Quotient.eq D.lattice).mp
    change D.lattice.mkQ (B (p.1, a • p.2)) = D.lattice.mkQ (D.realAction a (B p))
    rw [hBl, hH, ← hBl]
    rfl
  have hconst : ∀ a (p q : unitInterval × U),
      B (p.1, a • p.2) - D.realAction a (B p) = B (q.1, a • q.2) - D.realAction a (B q) := by
    intro a p q
    let k : unitInterval × U → D.lattice := fun p => ⟨_, hmem a p⟩
    have hk : Continuous k := ((B.continuous.comp (continuous_fst.prodMk
      ((continuous_const_smul a).comp continuous_snd))).sub
      ((D.realAction a).continuous.comp B.continuous)).subtype_mk _
    exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance hk (x := p) (y := q))
  let b₁ : C(U, E) := ⟨fun x => B (1, x), B.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hb₁ : ∀ x, D.lattice.mkQ (b₁ x) = g.1 x := fun x => by
    change D.lattice.mkQ (B (1, x)) = _
    rw [hBl, h1]
  obtain ⟨d, hd⟩ := D.lift_cocycle f b hb
  rw [D.defectHom_lift f b hb d hd, D.defectHom_lift g b₁ hb₁ d (fun a x => by
    change B (1, a • x) - D.realAction a (B (1, x)) = _
    rw [hconst a (1, x) (0, x), ← hd a x, hB0, hB0])]
/-- The real-valued cocycle of a lattice cocycle. -/
theorem cocycle_real (D : Data E G) (d : D.cocycles) (g h : G) :
    ((d.1 (g * h) : D.lattice) : E) = (d.1 g : E) + D.realAction g (d.1 h : E) := by
  rw [d.2 g h, Submodule.coe_add, D.integral_apply]

/-- The reduction of an equivariant affine section for a lattice cocycle. -/
def sectionOf (D : Data E G) (d : D.cocycles) (h : C(U, E))
    (hh : ∀ g x, h (g • x) = D.realAction g (h x) + (d.1 g : E)) : D.sections U :=
  ⟨⟨fun x => D.lattice.mkQ (h x), D.lattice.continuous_mkQ.comp h.continuous⟩, fun g x => by
    change D.lattice.mkQ (h (g • x)) = D.fibreAction g (D.lattice.mkQ (h x))
    have h0 : D.lattice.mkQ ((d.1 g : D.lattice) : E) = 0 :=
      (Submodule.Quotient.mk_eq_zero D.lattice).mpr (d.1 g).2
    rw [hh, map_add, h0, add_zero]
    rfl⟩

/-- Every cocycle class is the class of an equivariant map. -/
theorem realize (D : Data E G) [DiscreteTopology D.lattice]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [ContinuousConstSMul G U]
    [T2Space (MulAction.orbitRel.Quotient G U)] [ParacompactSpace (MulAction.orbitRel.Quotient G U)]
    (hs : EquivariantAffine.PreciseSlices G U) (d : D.cocycles) :
    ∃ f : D.sections U, D.defectHom f = QuotientAddGroup.mk d := by
  obtain ⟨h, hh⟩ := EquivariantAffine.continuous_section hs D.realAction (fun g => (d.1 g : E))
    (D.cocycle_real d)
  refine ⟨D.sectionOf d h hh, D.defectHom_lift _ h (fun x => rfl) d (fun g x => ?_)⟩
  rw [hh, add_sub_cancel_left]

/-- Lifts of two maps of equal class can be adjusted to have the same cocycle. -/
theorem exists_adjust (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] {f g : D.sections U}
    (heq : D.defectHom f = D.defectHom g) {bf bg : C(U, E)}
    (hbf : ∀ x, D.lattice.mkQ (bf x) = f.1 x) (hbg : ∀ x, D.lattice.mkQ (bg x) = g.1 x)
    {df dg : D.cocycles} (hdf : ∀ a x, bf (a • x) - D.realAction a (bf x) = (df.1 a : E))
    (hdg : ∀ a x, bg (a • x) - D.realAction a (bg x) = (dg.1 a : E)) :
    ∃ l : D.lattice, ∀ a x, (bg (a • x) + l) - D.realAction a (bg x + l) = (df.1 a : E) := by
  rw [D.defectHom_lift f bf hbf df hdf, D.defectHom_lift g bg hbg dg hdg] at heq
  obtain ⟨l, hl⟩ := QuotientAddGroup.eq.mp heq.symm
  refine ⟨l, fun a x => ?_⟩
  rw [lift_change, hdg, hl]
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Pi.add_apply, Pi.neg_apply,
    Submodule.coe_add, Submodule.coe_neg]
  abel

/-- The straight-line interpolation of two lifts with the same cocycle is equivariant. -/
theorem interpolate_equivariant (D : Data E G) (b b' : U → E) (d : D.cocycles)
    (hb : ∀ a x, b (a • x) - D.realAction a (b x) = (d.1 a : E))
    (hb' : ∀ a x, b' (a • x) - D.realAction a (b' x) = (d.1 a : E)) (t : ℝ) (a : G) (x : U) :
    D.lattice.mkQ ((1 - t) • b (a • x) + t • b' (a • x)) =
      D.fibreAction a (D.lattice.mkQ ((1 - t) • b x + t • b' x)) := by
  rw [fibreAction_mk]
  apply (Submodule.Quotient.eq D.lattice).mpr
  have h1 : b (a • x) = D.realAction a (b x) + d.1 a := by rw [← hb a x]; abel
  have h2 : b' (a • x) = D.realAction a (b' x) + d.1 a := by rw [← hb' a x]; abel
  rw [h1, h2, map_add, map_smul, map_smul]
  have hd : (1 - t) • ((d.1 a : D.lattice) : E) + t • ((d.1 a : D.lattice) : E) = d.1 a := by
    rw [← add_smul, sub_add_cancel, one_smul]
  have : (1 - t) • (D.realAction a (b x) + ((d.1 a : D.lattice) : E)) +
      t • (D.realAction a (b' x) + d.1 a) -
      ((1 - t) • D.realAction a (b x) + t • D.realAction a (b' x)) = d.1 a := by
    rw [smul_add, smul_add]
    calc _ = (1 - t) • ((d.1 a : D.lattice) : E) + t • ((d.1 a : D.lattice) : E) := by abel
      _ = d.1 a := hd
  rw [this]
  exact (d.1 a).2

/-- Two equivariant maps are equivariantly homotopic exactly when their classes agree. -/
theorem homotopic_iff (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    (f g : D.sections U) : D.Homotopic f g ↔ D.defectHom f = D.defectHom g := by
  refine ⟨D.homotopy_invariance f g, fun heq => ?_⟩
  obtain ⟨bf, hbf⟩ := D.exists_lift f
  obtain ⟨df, hdf⟩ := D.lift_cocycle f bf hbf
  obtain ⟨bg, hbg⟩ := D.exists_lift g
  obtain ⟨dg, hdg⟩ := D.lift_cocycle g bg hbg
  obtain ⟨l, hl⟩ := D.exists_adjust heq hbf hbg hdf hdg
  have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
  refine ⟨⟨fun p => D.lattice.mkQ ((1 - (p.1 : ℝ)) • bf p.2 + (p.1 : ℝ) • (bg p.2 + l)), ?_⟩,
    fun x => ?_, fun x => ?_, fun t a x => ?_⟩
  · exact D.lattice.continuous_mkQ.comp
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (bf.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((bg.continuous.comp continuous_snd).add continuous_const)))
  · change D.lattice.mkQ ((1 - ((0 : unitInterval) : ℝ)) • bf x +
      ((0 : unitInterval) : ℝ) • (bg x + l)) = f.1 x
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero, hbf]
  · change D.lattice.mkQ ((1 - ((1 : unitInterval) : ℝ)) • bf x +
      ((1 : unitInterval) : ℝ) • (bg x + l)) = g.1 x
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add, map_add, hbg, hl0, add_zero]
  · exact D.interpolate_equivariant bf (fun x => bg x + l) df hdf hl t a x

/-- Equivariant maps up to equivariant homotopy are classified by `H¹(G, Λ)`. -/
def classification (D : Data E G) [DiscreteTopology D.lattice]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [ContinuousConstSMul G U]
    [T2Space (MulAction.orbitRel.Quotient G U)] [ParacompactSpace (MulAction.orbitRel.Quotient G U)]
    (hs : EquivariantAffine.PreciseSlices G U) :
    (D.sections U ⧸ (D.defectHom (U := U)).ker) ≃+ D.H1 :=
  QuotientAddGroup.quotientKerEquivOfSurjective D.defectHom (by
    intro y
    obtain ⟨d, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact D.realize hs d)

theorem classification_mk (D : Data E G) [DiscreteTopology D.lattice]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] [ContinuousConstSMul G U]
    [T2Space (MulAction.orbitRel.Quotient G U)] [ParacompactSpace (MulAction.orbitRel.Quotient G U)]
    (hs : EquivariantAffine.PreciseSlices G U) (f : D.sections U) :
    D.classification hs (QuotientAddGroup.mk f) = D.defectHom f :=
  rfl

/-- Smooth equivariant homotopy over `[0, 1]`. -/
def SmoothHomotopic (D : Data E G) [DiscreteTopology D.lattice]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (f g : D.sections U) : Prop :=
  ∃ K : ℝ × U → D.Fibre,
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, E)) ∞ K (Icc 0 1 ×ˢ Set.univ) ∧
    (∀ x, K (0, x) = f.1 x) ∧ (∀ x, K (1, x) = g.1 x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ a x, K (t, a • x) = D.fibreAction a (K (t, x))

/-- Two smooth equivariant maps are smoothly equivariantly homotopic exactly when their classes
agree. -/
theorem smooth_homotopic_iff (D : Data E G) [DiscreteTopology D.lattice] [ContinuousConstSMul G U]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (f g : D.sections U) (hf : ContMDiff I (𝓘(ℝ, E)) ∞ f.1) (hg : ContMDiff I (𝓘(ℝ, E)) ∞ g.1) :
    D.SmoothHomotopic I f g ↔ D.defectHom f = D.defectHom g := by
  have : DiscreteTopology D.toLatticeData.lattice := inferInstanceAs (DiscreteTopology D.lattice)
  constructor
  · rintro ⟨K, hK, h0, h1, hKe⟩
    apply D.homotopy_invariance f g
    refine ⟨⟨fun p => K ((p.1 : ℝ), p.2), ?_⟩, fun x => h0 x, fun x => h1 x,
      fun t a x => hKe t t.2 a x⟩
    exact hK.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, Set.mem_univ _⟩)
  · intro heq
    obtain ⟨bf, hbf⟩ := D.exists_lift f
    obtain ⟨df, hdf⟩ := D.lift_cocycle f bf hbf
    obtain ⟨bg, hbg⟩ := D.exists_lift g
    obtain ⟨dg, hdg⟩ := D.lift_cocycle g bg hbg
    obtain ⟨l, hl⟩ := D.exists_adjust heq hbf hbg hdf hdg
    have hl0 : D.lattice.mkQ (l : E) = 0 := (Submodule.Quotient.mk_eq_zero D.lattice).mpr l.2
    have hbfs : ContMDiff I (𝓘(ℝ, E)) ∞ bf := D.toLatticeData.lift_smooth I f.1 bf hf hbf
    have hbgs : ContMDiff I (𝓘(ℝ, E)) ∞ bg := D.toLatticeData.lift_smooth I g.1 bg hg hbg
    refine ⟨fun p => D.lattice.mkQ ((1 - p.1) • bf p.2 + p.1 • (bg p.2 + l)), ?_,
      fun x => ?_, fun x => ?_, fun t _ a x => ?_⟩
    · apply ContMDiff.contMDiffOn
      have hc : ContMDiff ((𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × U => 1 - z.1) :=
        contMDiff_const.sub contMDiff_fst
      exact (D.toLatticeData.lattice_smooth).2.1.comp ((hc.smul (hbfs.comp contMDiff_snd)).add
        (contMDiff_fst.smul ((hbgs.comp contMDiff_snd).add contMDiff_const)))
    · change D.lattice.mkQ ((1 - 0) • bf x + (0 : ℝ) • (bg x + l)) = f.1 x
      rw [sub_zero, one_smul, zero_smul, add_zero, hbf]
    · change D.lattice.mkQ ((1 - 1) • bf x + (1 : ℝ) • (bg x + l)) = g.1 x
      rw [sub_self, one_smul, zero_smul, zero_add, map_add, hbg, hl0, add_zero]
    · exact D.interpolate_equivariant bf (fun x => bg x + l) df hdf hl t a x

/-- Under the hypotheses for smooth equivariant affine sections every class is the class of a
smooth equivariant map. -/
theorem realize_smooth (D : Data E G) [DiscreteTopology D.lattice]
    [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    [IsManifold I ∞ U] [T2Space U] [SecondCountableTopology U]
    [TopologicalSpace G] [DiscreteTopology G] [ProperSMul G U]
    [ParacompactSpace (MulAction.orbitRel.Quotient G U)]
    (hG : ∀ a : G, ContMDiff I I ∞ (fun x : U => a • x)) (d : D.cocycles) :
    ∃ f : D.sections U, ContMDiff I (𝓘(ℝ, E)) ∞ f.1 ∧ D.defectHom f = QuotientAddGroup.mk d := by
  have : DiscreteTopology D.toLatticeData.lattice := inferInstanceAs (DiscreteTopology D.lattice)
  obtain ⟨h, hs, hh⟩ := EquivariantAffine.smooth_section I hG D.realAction (fun g => (d.1 g : E))
    (D.cocycle_real d)
  let hc : C(U, E) := ⟨h, hs.continuous⟩
  refine ⟨D.sectionOf d hc hh, (D.toLatticeData.lattice_smooth).2.1.comp hs,
    D.defectHom_lift _ hc (fun x => rfl) d (fun g x => ?_)⟩
  change h (g • x) - D.realAction g (h x) = _
  rw [hh, add_sub_cancel_left]

/-! ### Peripheral restriction -/

/-- The lattice datum of a single group element, as the monodromy of a mapping torus. -/
abbrev peripheralData (D : Data E G) (g : G) : MappingTorus.LatticeModel.Data E :=
  ⟨D.lattice, D.realAction g, D.integralAction g, D.integral_apply g⟩

/-- The restriction of an equivariant map along a path `η` with `η (s + 1) = g η(s)` is a
translation section for the monodromy `R_g`. -/
def restriction (D : Data E G) (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s)
    (f : D.sections U) : (D.peripheralData g).Section :=
  ⟨f.1.comp η, fun s => by
    change f.1 (η (s + 1)) = D.fibreAction g (f.1 (η s))
    rw [hη, f.2]⟩

theorem restriction_apply (D : Data E G) (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s)
    (f : D.sections U) (s : ℝ) : (D.restriction g η hη f).1 s = f.1 (η s) :=
  rfl

/-- The full class of the restriction is the class of the cocycle value at `g`. -/
theorem restriction_defect (D : Data E G) [DiscreteTopology D.lattice]
    (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s)
    (f : D.sections U) (b : C(U, E)) (hb : ∀ x, D.lattice.mkQ (b x) = f.1 x)
    (d : D.cocycles) (hd : ∀ a x, b (a • x) - D.realAction a (b x) = (d.1 a : E)) :
    (D.peripheralData g).defect (D.restriction g η hη f) =
        (D.peripheralData g).image.mkQ (d.1 g) ∧
      ∀ s, b (η (s + 1)) - D.realAction g (b (η s)) = (d.1 g : E) := by
  have hdg : ∀ s, b (η (s + 1)) - D.realAction g (b (η s)) = (d.1 g : E) := by
    intro s
    rw [hη, hd]
  refine ⟨?_, hdg⟩
  have : DiscreteTopology (D.peripheralData g).lattice := inferInstanceAs (DiscreteTopology D.lattice)
  exact (D.peripheralData g).defect_lift (D.restriction g η hη f) (b.comp η)
    (fun s => hb (η s)) (d.1 g) hdg

/-- Restriction carries equivariant homotopies to translation isotopies. -/
theorem restriction_homotopy (D : Data E G) (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s)
    (f₀ f₁ : D.sections U) (h : D.Homotopic f₀ f₁) :
    (D.peripheralData g).Isotopic (D.restriction g η hη f₀) (D.restriction g η hη f₁) := by
  obtain ⟨H, h0, h1, hH⟩ := h
  refine ⟨H.comp ((ContinuousMap.fst).prodMk (η.comp ContinuousMap.snd)), fun s => h0 (η s),
    fun s => h1 (η s), fun t s => ?_⟩
  change H (t, η (s + 1)) = D.fibreAction g (H (t, η s))
  rw [hη, hH]

/-- For smooth data the restriction and the restricted lift are smooth. -/
theorem restriction_smooth (D : Data E G) [DiscreteTopology D.lattice]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s)
    (hηs : ContMDiff (𝓘(ℝ, ℝ)) I ∞ η) (f : D.sections U)
    (hfs : ContMDiff I (𝓘(ℝ, E)) ∞ f.1) (b : C(U, E))
    (hbs : ContMDiff I (𝓘(ℝ, E)) ∞ b) :
    ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (D.restriction g η hη f).1 ∧
      ContDiff ℝ ∞ (b ∘ η) :=
  ⟨hfs.comp hηs, contMDiff_iff_contDiff.mp (hbs.comp hηs)⟩

/-- Restriction carries smooth equivariant homotopies to smooth translation isotopies. -/
theorem restriction_smooth_homotopy (D : Data E G) [DiscreteTopology D.lattice]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] [ChartedSpace H U] (I : ModelWithCorners ℝ F H)
    (g : G) (η : C(ℝ, U)) (hη : ∀ s, η (s + 1) = g • η s) (hηs : ContMDiff (𝓘(ℝ, ℝ)) I ∞ η)
    (f₀ f₁ : D.sections U) (h : D.SmoothHomotopic I f₀ f₁) :
    (D.peripheralData g).SmoothIsotopic (D.restriction g η hη f₀) (D.restriction g η hη f₁) := by
  have : DiscreteTopology (D.peripheralData g).lattice :=
    inferInstanceAs (DiscreteTopology D.lattice)
  obtain ⟨K, hK, h0, h1, hKe⟩ := h
  have hψ : ContMDiff (𝓘(ℝ, ℝ × ℝ)) ((𝓘(ℝ, ℝ)).prod I) ∞ (fun p : ℝ × ℝ => (p.1, η p.2)) :=
    (contDiff_fst.contMDiff).prodMk (hηs.comp contDiff_snd.contMDiff)
  refine ⟨fun p => K (p.1, η p.2), hK.comp hψ.contMDiffOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩),
    fun s => h0 (η s), fun s => h1 (η s), fun t ht s => ?_⟩
  change K (t, η (s + 1)) = D.fibreAction g (K (t, η s))
  rw [hη, hKe t ht]

/-- For an element of finite order `m` the norm `∑_{j < m} R_g^j d_g` of a cocycle vanishes. -/
theorem finite_order_norm (D : Data E G) (d : D.cocycles) (g : G) (m : ℕ) (hm : g ^ m = 1) :
    ∑ j ∈ Finset.range m, D.integralAction (g ^ j) (d.1 g) = 0 := by
  have h1 : d.1 1 = 0 := by
    have h := d.2 1 1
    simp only [mul_one, map_one] at h
    have h' : d.1 1 + 0 = d.1 1 + d.1 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm
  have hpow : ∀ k : ℕ, d.1 (g ^ k) = ∑ j ∈ Finset.range k, D.integralAction (g ^ j) (d.1 g) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Finset.range_zero, Finset.sum_empty, h1]
    | succ k ih => rw [pow_succ, d.2, ih, Finset.sum_range_succ]
  rw [← hpow, hm, h1]

end Data

/-- On a quotient of `U × T` by an action `g (u, x) = (g u, R_g x + a_g(u))`, translation of the
fibre coordinate by an equivariant `f : U → T` descends to a homeomorphism. -/
def quotientTranslation {U : Type u} {T : Type w} [TopologicalSpace U] [TopologicalSpace T]
    [AddCommGroup T] [IsTopologicalAddGroup T] [MulAction G U] [MulAction G (U × T)]
    (R : G → (T ≃ₜ+ T)) (a : G → U → T)
    (ha : ∀ g u x, g • (u, x) = (g • u, R g x + a g u))
    (f : C(U, T)) (hf : ∀ g u, f (g • u) = R g (f u)) :
    MulAction.orbitRel.Quotient G (U × T) ≃ₜ MulAction.orbitRel.Quotient G (U × T) := by
  let Φ : (U × T) → (U × T) := fun q => (q.1, q.2 + f q.1)
  let Ψ : (U × T) → (U × T) := fun q => (q.1, q.2 - f q.1)
  have hΦ : ∀ (g : G) p, Φ (g • p) = g • Φ p := by
    rintro g ⟨u, x⟩
    simp only [Φ, ha, hf, Prod.mk.injEq, true_and, map_add]
    abel
  have hΨ : ∀ (g : G) p, Ψ (g • p) = g • Ψ p := by
    rintro g ⟨u, x⟩
    simp only [Ψ, ha, hf, Prod.mk.injEq, true_and, map_sub]
    abel
  have hΦc : Continuous Φ := continuous_fst.prodMk (continuous_snd.add (f.continuous.comp continuous_fst))
  have hΨc : Continuous Ψ := continuous_fst.prodMk (continuous_snd.sub (f.continuous.comp continuous_fst))
  have hrel : ∀ (Θ : U × T → U × T), (∀ (g : G) p, Θ (g • p) = g • Θ p) →
      ∀ p q, (MulAction.orbitRel G (U × T)) p q → (MulAction.orbitRel G (U × T)) (Θ p) (Θ q) := by
    rintro Θ hΘ p q ⟨g, rfl⟩
    exact ⟨g, (hΘ g q).symm⟩
  exact
    { toFun := Quotient.map' Φ (hrel Φ hΦ)
      invFun := Quotient.map' Ψ (hrel Ψ hΨ)
      left_inv := by
        rintro ⟨p⟩
        change Quotient.mk'' (Ψ (Φ p)) = Quotient.mk'' p
        congr 1
        simp only [Φ, Ψ, add_sub_cancel_right]
      right_inv := by
        rintro ⟨p⟩
        change Quotient.mk'' (Φ (Ψ p)) = Quotient.mk'' p
        congr 1
        simp only [Φ, Ψ, sub_add_cancel]
      continuous_toFun := hΦc.quotient_map' _
      continuous_invFun := hΨc.quotient_map' _ }

theorem quotientTranslation_mk {U : Type u} {T : Type w} [TopologicalSpace U] [TopologicalSpace T]
    [AddCommGroup T] [IsTopologicalAddGroup T] [MulAction G U] [MulAction G (U × T)]
    (R : G → (T ≃ₜ+ T)) (a : G → U → T)
    (ha : ∀ g u x, g • (u, x) = (g • u, R g x + a g u))
    (f : C(U, T)) (hf : ∀ g u, f (g • u) = R g (f u)) (u : U) (x : T) :
    quotientTranslation R a ha f hf (Quotient.mk'' (u, x)) = Quotient.mk'' (u, x + f u) :=
  rfl

/-- An invariant integral form of a lattice cocycle is a character of the group; it vanishes
when the group is generated by elements of finite order. -/
theorem invariant_character_cocycle {G : Type u} [Group G] {L : Type v} [AddCommGroup L]
    (R : G →* (L ≃ₗ[ℤ] L)) (lambda : G → L)
    (hc : ∀ g h, lambda (g*h)=lambda g+R g (lambda h))
    (gamma : L →+ ℤ) (hg : ∀ g l, gamma (R g l)=gamma l)
    (S : Set G) (hgen : Subgroup.closure S=⊤) (hfin : ∀ g ∈ S, IsOfFinOrder g) :
  ∃ chi : G →* Multiplicative ℤ, (∀ g, (chi g).toAdd=gamma (lambda g)) ∧ chi=1 := by
  have hmul : ∀ g h, gamma (lambda (g * h)) = gamma (lambda g) + gamma (lambda h) := by
    intro g h; rw [hc, map_add, hg]
  have hone : gamma (lambda 1) = 0 := by
    have := hmul 1 1
    rw [one_mul] at this
    omega
  let chi : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (gamma (lambda g))
      map_one' := by simp only [hone, ofAdd_zero]
      map_mul' := fun g h => by simp only [hmul, ofAdd_add] }
  refine ⟨chi, fun g => rfl, ?_⟩
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro g hgS
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (MonoidHom.isOfFinOrder chi (hfin g hgS))
  have h0 : n • (chi g).toAdd = 0 := by
    rw [← toAdd_pow, hpow, toAdd_one]
  have : (chi g).toAdd = 0 := by
    rw [nsmul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn.ne')
  simp only [MonoidHom.one_apply]
  exact this

end EquivariantTranslation

end
