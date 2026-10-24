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
theorem map_lattice (D : Data E G) (g : G) :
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
theorem cocycle_class_eq (D : Data E G) [DiscreteTopology D.lattice] [ConnectedSpace U]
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
end Data

end EquivariantTranslation

end
