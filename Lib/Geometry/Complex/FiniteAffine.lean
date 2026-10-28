/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.AffineMap
import Lib.Geometry.Complex.FiniteQuotient
import Lib.Geometry.Complex.AffineLattice

/-!
# Finite affine quotients of torus families

Let `B × (V ⧸ Λ)` be the torus family of a holomorphic period family over a complex base `B`,
with `Λ` a full lattice. Finite affine data of order `m ≥ 2` (`AffineData`) consist of a
biholomorphism `b` of `B` of period `m`, a covariant real automorphism `L` of `V` of order `m`
preserving `Λ`, an `L`-fixed lattice vector `v`, and an `L`-invariant integer character `χ` of `Λ`
with `gcd(χ(v), m) = 1`. The character extends uniquely to an `L`-invariant real functional
(`character_extension`). The affine map `(s, [x]) ↦ (b s, [L x + v / m])` generates a free
holomorphic action of `ℤ/m` (`affineAction`, `affineAction_formula`, `affineAction_free`,
`affineAction_holomorphic`), so the quotient carries the finite quotient complex structure
(`affineAtlas`, `affineAtlas_cover`). The lift `(s, x) ↦ (b s, L x + v / m)` to `B × V` has `m`-th
power the translation by `v` (`affine_lift_period`), and the composite `B × V → B × (V ⧸ Λ) →`
quotient is a real smooth local diffeomorphism for the real product structure
(`affineAtlas_product_marking`).
-/

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff ComplexConjugate Matrix MatrixGroups
set_option autoImplicit false
universe u v w uB uE uV uW uF uG
namespace ComplexGeometry.Finite
section Affine
variable {B : Type uB} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {a : Atlas E B} {R : RealForm V W} (P : HolomorphicPeriodFamily F a R)
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
/-- Finite affine data of order `m` on the torus family `B × (V ⧸ Λ)`: a biholomorphism of the
base of period `m`, a covariant real automorphism of order `m` preserving the lattice, a fixed
lattice vector, and an invariant integer character whose value on the fixed vector is coprime to
`m`. -/
structure AffineData (m : ℕ) where
  at_least_two : 2 ≤ m
  base : B ≃ₜ B
  base_holomorphic : Bihol a.charts a.charts base
  base_period : ∀ s, (base : B → B)^[m] s=s
  linear : V ≃L[ℝ] V
  lattice : ∀ x, x ∈ Λ ↔ linear x ∈ Λ
  linear_period : linear^m=1
  twist : Λ
  twist_fixed : linear twist.val=twist.val
  covariance : Covariant P P base linear.toContinuousLinearMap
  character : Λ →ₗ[ℤ] ℤ
  invariant : ∀ x : Λ, character ⟨linear x.val,(lattice x.val).mp x.property⟩=character x
  coprime : Int.gcd (character twist) (m : ℤ)=1
variable {P Λ} {m : ℕ} (D : AffineData P Λ m)
/-- The character of finite affine data extends uniquely to a real functional on `V`; the
extension is invariant under the linear part. -/
theorem character_extension [FiniteDimensional ℝ V] [IsZLattice ℝ Λ] : ∃! χ : V →L[ℝ] ℝ,
    (∀ x : Λ, χ x.val=(D.character x : ℝ)) ∧ ∀ x, χ (D.linear x)=χ x := by
  let bℤ := Module.Free.chooseBasis ℤ Λ
  let bℝ := bℤ.ofZLatticeBasis ℝ Λ
  have hb : ∀ i, (bℤ i : V) = bℝ i := fun i => (bℤ.ofZLatticeBasis_apply ℝ Λ i).symm
  obtain ⟨χ, hχ, hu⟩ :=
    (ComplexManifold.lattice_extensions Λ bℤ bℝ hb (LinearEquiv.refl ℤ Λ) D.character).2
  have hinv : χ.comp D.linear.toContinuousLinearMap = χ := by
    refine hu _ fun x => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      show D.linear x.val = ((⟨D.linear x.val, (D.lattice x.val).mp x.property⟩ : Λ) : V) from rfl,
      hχ, D.invariant]
  exact ⟨χ, ⟨hχ, fun x => DFunLike.congr_fun hinv x⟩, fun χ' h => hu χ' h.1⟩

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private theorem order_pos (D : AffineData P Λ m) : 0 < m := by
  have := D.at_least_two
  omega

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The iterates of the affine lift `(s, x) ↦ (b s, L x + v / m)`. -/
private theorem lift_iterate (k : ℕ) (p : B × V) :
    (fun q : B × V => (D.base q.1,D.linear q.2+(1/(m:ℝ)) • D.twist.val))^[k] p =
      ((D.base : B → B)^[k] p.1, (D.linear^k) p.2+((k:ℝ)/(m:ℝ)) • D.twist.val) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, pow_zero, Nat.cast_zero,
      zero_div, zero_smul, add_zero]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    refine Prod.ext rfl ?_
    show D.linear ((D.linear^k) p.2+((k:ℝ)/(m:ℝ)) • D.twist.val)+(1/(m:ℝ)) • D.twist.val =
      (D.linear^(k+1)) p.2+(((k+1:ℕ):ℝ)/(m:ℝ)) • D.twist.val
    rw [map_add, D.linear.map_smul, D.twist_fixed, pow_succ', Nat.cast_succ, add_div, add_smul,
      add_assoc, one_div]
    rfl

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The affine homeomorphism `(s, [x]) ↦ (b s, [L x + v / m])` of the torus family. -/
private def generator : (B × (V ⧸ Λ)) ≃ₜ (B × (V ⧸ Λ)) :=
  D.base.prodCongr (ComplexManifold.affineLatticeHomeomorph Λ.toAddSubgroup D.linear m
    (order_pos D) D.linear_period (fun x hx => (D.lattice x).mp hx) D.twist.val)

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private theorem generator_mk (s : B) (x : V) :
    generator D (s,Λ.mkQ x) = (D.base s,Λ.mkQ (D.linear x+(1/(m:ℝ)) • D.twist.val)) :=
  rfl

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private theorem generator_iterate (k : ℕ) (s : B) (x : V) :
    (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[k] (s,Λ.mkQ x) =
      ((D.base : B → B)^[k] s,Λ.mkQ ((D.linear^k) x+((k:ℝ)/(m:ℝ)) • D.twist.val)) := by
  have hsc : Function.Semiconj (fun p : B × V => (p.1,Λ.mkQ p.2))
      (fun q : B × V => (D.base q.1,D.linear q.2+(1/(m:ℝ)) • D.twist.val)) (generator D) :=
    fun p => (generator_mk D p.1 p.2).symm
  have h := hsc.iterate_right k (s,x)
  rw [lift_iterate] at h
  exact h.symm

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
private theorem generator_period (p : B × (V ⧸ Λ)) :
    (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[m] p = p := by
  obtain ⟨s, ξ⟩ := p
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
  rw [generator_iterate, D.base_period, D.linear_period,
    div_self (Nat.cast_ne_zero.mpr (order_pos D).ne'), one_smul]
  refine Prod.ext rfl ?_
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  show x+D.twist.val-x ∈ Λ
  rw [add_sub_cancel_left]
  exact D.twist.property

/-- The affine homeomorphism is a biholomorphism of the torus family: it is the affine
biholomorphism with constant translation part `v / m`. -/
private theorem generator_biholomorphic :
    Bihol (torusAtlas P Λ).charts (torusAtlas P Λ).charts (generator D) := by
  obtain ⟨e, he, hmk, -⟩ := constant_affine P Λ D.base D.base_holomorphic D.linear D.lattice
    D.covariance ((1/(m:ℝ)) • D.twist.val)
  have : e = generator D := by
    ext ⟨s, ξ⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
      rw [hmk, generator_mk]
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
      rw [hmk, generator_mk]
  exact this ▸ he

/-- The affine generator as a biholomorphism of the torus family. -/
private def generatorDiffeo :
    letI := (torusAtlas P Λ).charts
    Diffeomorph 𝓘(ℂ,E × F) 𝓘(ℂ,E × F) (B × (V ⧸ Λ)) (B × (V ⧸ Λ)) 1 :=
  letI := (torusAtlas P Λ).charts
  { toEquiv := (generator D).toEquiv
    contMDiff_toFun := (generator_biholomorphic D).1
    contMDiff_invFun := (generator_biholomorphic D).2 }

/-- The action of `ℤ/m` on the torus family generated by `(s, [x]) ↦ (b s, [L x + v / m])`: the
residue `k` acts by the `k`-th iterate. -/
def affineAction (D : AffineData P Λ m) : MulAction (Multiplicative (ZMod m)) (B × (V ⧸ Λ)) where
  smul g p := (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd g).val] p
  one_smul p := by
    show (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd
      (1 : Multiplicative (ZMod m))).val] p = p
    rw [toAdd_one, ZMod.val_zero, Function.iterate_zero_apply]
  mul_smul g h p := by
    have _n : NeZero m := ⟨(order_pos D).ne'⟩
    show (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd (g * h)).val] p =
      (generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd g).val]
        ((generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd h).val] p)
    rw [toAdd_mul, ZMod.val_add, ← Function.iterate_add_apply,
      ComplexManifold.iterate_mod_apply _ (generator_period D)]

omit [T2Space B] [SecondCountableTopology B] [FiniteDimensional ℂ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- On the base the residue `g` acts by the iterate of the base map of order its value. -/
theorem affineAction_fst (g : Multiplicative (ZMod m)) (p : B × (V ⧸ Λ)) :
    letI := affineAction D
    (g • p).1 = (D.base : B → B)^[(Multiplicative.toAdd g).val] p.1 := by
  show ((generator D : B × (V ⧸ Λ) → B × (V ⧸ Λ))^[(Multiplicative.toAdd g).val] p).1 = _
  generalize (Multiplicative.toAdd g).val = n
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]; rfl

/-- The residue `k` acts by `(s, [x]) ↦ (bᵏ s, [Lᵏ x + (k / m) v])`. -/
theorem affineAction_formula (k : ℕ) (s : B) (x : V) :
    letI := affineAction D
    Multiplicative.ofAdd (k : ZMod m) • (s,Λ.mkQ x) =
      ((D.base : B → B)^[k] s,Λ.mkQ ((D.linear^k) x+((k:ℝ)/(m:ℝ)) • D.twist.val)) := by
  let _c := (torusAtlas P Λ).charts
  have _m := (torusAtlas P Λ).manifold
  have _n : NeZero m := ⟨(order_pos D).ne'⟩
  exact (ComplexManifold.cyclicAction_smul m (generatorDiffeo D) (generator_period D) k
    (s,Λ.mkQ x)).trans (generator_iterate D k s x)

/-- The affine action is free: the invariant character, coprime to `m` on the fixed vector,
excludes fixed points of the nontrivial residues. -/
theorem affineAction_free [FiniteDimensional ℝ V] [IsZLattice ℝ Λ] :
    letI := affineAction D
    ∀ (g : Multiplicative (ZMod m)) (p : B × (V ⧸ Λ)), g • p=p → g=1 := by
  let _c := (torusAtlas P Λ).charts
  have _m := (torusAtlas P Λ).manifold
  have _n : NeZero m := ⟨(order_pos D).ne'⟩
  refine ComplexManifold.cyclicAction_free m (generatorDiffeo D) (generator_period D) ?_
  rintro k ⟨s, ξ⟩ hk hkm hfix
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective Λ ξ
  obtain ⟨χ, ⟨hχΛ, hχL⟩, -⟩ := character_extension D
  have hx := congrArg Prod.snd ((generator_iterate D k s x).symm.trans hfix)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  exact ComplexManifold.affine_coprime_free Λ.toAddSubgroup D.linear χ m (order_pos D)
    D.twist.val (D.character D.twist) hχL (fun y hy => ⟨D.character ⟨y, hy⟩, hχΛ ⟨y, hy⟩⟩)
    (hχΛ D.twist) D.coprime k x hk hkm hx

/-- The affine action is by biholomorphisms of the torus family. -/
theorem affineAction_holomorphic :
    letI := affineAction D
    ∀ g : Multiplicative (ZMod m), Hol (torusAtlas P Λ).charts (torusAtlas P Λ).charts
      (fun p : B × (V ⧸ Λ) => g • p) := by
  let _c := (torusAtlas P Λ).charts
  have _m := (torusAtlas P Λ).manifold
  have _n : NeZero m := ⟨(order_pos D).ne'⟩
  exact ComplexManifold.cyclicAction_holomorphic m (generatorDiffeo D) (generator_period D)

private theorem affine_continuousConstSMul :
    letI := affineAction D
    ContinuousConstSMul (Multiplicative (ZMod m)) (B × (V ⧸ Λ)) := by
  let _i := affineAction D
  refine ⟨fun g => ?_⟩
  have h := affineAction_holomorphic D g
  unfold Hol at h
  let _c := (torusAtlas P Λ).charts
  exact h.continuous

omit [IsZLattice ℝ Λ] [FiniteDimensional ℝ V] [SecondCountableTopology B] [NormedSpace ℝ V] in
private theorem torus_t2 : T2Space (B × (V ⧸ Λ)) := by
  have : T2Space (V ⧸ Λ) := inferInstanceAs (T2Space (V ⧸ Λ.toAddSubgroup))
  infer_instance

omit [IsZLattice ℝ Λ] [T2Space B] [DiscreteTopology Λ] in
private theorem torus_secondCountable : SecondCountableTopology (B × (V ⧸ Λ)) := by
  have : SecondCountableTopology (V ⧸ Λ) :=
    (QuotientAddGroup.isOpenQuotientMap_mk (N := Λ.toAddSubgroup)).isQuotientMap.secondCountableTopology
      (QuotientAddGroup.isOpenQuotientMap_mk (N := Λ.toAddSubgroup)).isOpenMap
  infer_instance

/-- The complex structure on the quotient of the torus family by the affine action. -/
def affineAtlas (D : AffineData P Λ m) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    [T2Space B] [SecondCountableTopology B]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ F] :
    letI := affineAction D
    Atlas (E × F) (MulAction.orbitRel.Quotient (Multiplicative (ZMod m)) (B × (V ⧸ Λ))) :=
  letI := affineAction D
  haveI := affine_continuousConstSMul D
  haveI := torus_t2 (B := B) (Λ := Λ)
  haveI := torus_secondCountable (B := B) (Λ := Λ)
  haveI : NeZero m := ⟨(order_pos D).ne'⟩
  finiteAtlas (torusAtlas P Λ) (Multiplicative (ZMod m)) (affineAction_holomorphic D)
    (affineAction_free D)

/-- The projection from the torus family to its affine quotient is a holomorphic local
diffeomorphism. -/
theorem affineAtlas_cover :
    letI := affineAction D
    letI := (torusAtlas P Λ).charts
    letI := (affineAtlas D).charts
    IsLocalDiffeomorph 𝓘(ℂ,E × F) 𝓘(ℂ,E × F) 1
      (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod m)) (B × (V ⧸ Λ)))) := by
  let _i := affineAction D
  have _s := affine_continuousConstSMul D
  have _t := torus_t2 (B := B) (Λ := Λ)
  have _sc := torus_secondCountable (B := B) (Λ := Λ)
  have _n : NeZero m := ⟨(order_pos D).ne'⟩
  exact (finiteAtlas_cover (torusAtlas P Λ) (Multiplicative (ZMod m))
    (affineAction_holomorphic D) (affineAction_free D)).1

/-- The `m`-th power of the affine lift `(s, x) ↦ (b s, L x + v / m)` is the translation by
`v`. -/
theorem affine_lift_period (p : B × V) :
    (fun q : B × V => (D.base q.1,D.linear q.2+(1/(m:ℝ)) • D.twist.val))^[m] p =
      (p.1,p.2+D.twist.val) := by
  rw [lift_iterate, D.base_period, D.linear_period,
    div_self (Nat.cast_ne_zero.mpr (order_pos D).ne'), one_smul]
  rfl

/-- The composite of the torus covering and the affine quotient projection is a holomorphic local
diffeomorphism from the period structure on `B × V`. -/
private theorem affine_projection_isLocalDiffeomorph :
    letI := affineAction D
    letI := (vectorAtlas P).charts
    letI := (affineAtlas D).charts
    IsLocalDiffeomorph 𝓘(ℂ,E × F) 𝓘(ℂ,E × F) 1
      (fun p : B × V => Quotient.mk
        (MulAction.orbitRel (Multiplicative (ZMod m)) (B × (V ⧸ Λ))) (p.1,Λ.mkQ p.2)) := by
  let _i := affineAction D
  have hcov := affineAtlas_cover D
  let _v := (vectorAtlas P).charts
  have _vm := (vectorAtlas P).manifold
  let _t := (torusAtlas P Λ).charts
  let _q := (affineAtlas D).charts
  have htor : IsLocalDiffeomorph 𝓘(ℂ,E × F) 𝓘(ℂ,E × F) 1
      (fun p : B × V => (p.1,Λ.mkQ p.2)) := by
    let _f := fibreTranslation (B := B) Λ.toAddSubgroup
    exact (ComplexManifold.quotient_isManifold (lattice_isQuotientCoveringMap Λ)
      (fun g => (constant_translation P _).1)).2
  exact fun p => IsLocalDiffeomorphAt.comp (hf := htor p) (hg := hcov _)

/-- The composite `B × V → B × (V ⧸ Λ) →` affine quotient is a real smooth local diffeomorphism
for the real product structure on `B × V`. -/
theorem affineAtlas_product_marking :
    letI := affineAction D
    letI := realProductCharts (V := V) a
    letI := (affineAtlas D).charts
    IsLocalDiffeomorph 𝓘(ℝ,E × V) 𝓘(ℝ,E × F) ∞
      (fun p : B × V => Quotient.mk
        (MulAction.orbitRel (Multiplicative (ZMod m)) (B × (V ⧸ Λ))) (p.1,Λ.mkQ p.2)) := by
  let _i := affineAction D
  have hv := vectorAtlas_real_compatible P
  have hloc := affine_projection_isLocalDiffeomorph D
  let cv := (vectorAtlas P).charts
  let cr := realProductCharts (V := V) a
  let cq := (affineAtlas D).charts
  intro p
  obtain ⟨Φ, hp, heq⟩ := hloc p
  have h₁ : ∀ y ∈ Φ.source, letI := cv; letI := cq
      ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ Φ y := fun y hy =>
    hol_real_at (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy))
  have h₂ : ∀ z ∈ Φ.target, letI := cq; letI := cv
      ContMDiffAt 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ∞ Φ.symm z := fun z hz =>
    hol_real_at (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hz))
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv
            open_source := Φ.open_source
            open_target := Φ.open_target
            contMDiffOn_toFun := fun y hy =>
              (ComplexManifold.real_contMDiffAt_comp cr cv cq (h₁ y hy)
                (hv.2 y)).contMDiffWithinAt
            contMDiffOn_invFun := fun z hz =>
              (ComplexManifold.real_contMDiffAt_comp cq cv cr (hv.1 _)
                (h₂ z hz)).contMDiffWithinAt }, hp, heq⟩
end Affine
end ComplexGeometry.Finite
end
