/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.Cusp.RelativeDeformation

/-!
# Negating the block of a periodic fan

A periodic fan with block `B` and a holomorphic correction `C` give the same corrected action
as the same fan with block `-B` and correction `-C`, after the generator label `m` is replaced
by `-m`: the shear characters and the correction units both change sign together
(`actions_neg`). The two orbit relations on the common height tube therefore coincide
(`orbitRel_neg`), and the identity on tube representatives is a homeomorphism of the filled
quotients (`filledNegBlock`) preserving the height. Its period matrix changes sign
(`periodMatrix_neg`), so in real period coordinates it is `(n, m) ↦ (n, -m)`
(`filledNegBlock_realPeriod`).

Filling data are transported along these quotient homeomorphisms (`fillingData_neg`); for any
two filling data the homeomorphism is biholomorphic (`filledNegBlock_bihol`), since both quotient
maps of the common tube are holomorphic local diffeomorphisms, and it preserves the crossing
orders of the central divisor (`filledNegBlock_crossings`). Crossing orders are invariant under
height-preserving biholomorphisms (`crossingAt_bihol_iff`) and local on open subsets
(`crossingAt_restricted_iff`).
-/

universe u v
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped ContDiff Matrix
namespace ComplexGeometry.CuspFilling.BlockSignReindex
open ComplexGeometry ComplexGeometry.CuspFilling
variable {g : ℕ} {ι : Type u}

/-- The shear invariance of a fan for the block `-B`: the shear by `m` for `-B` is the shear by
`-m` for `B`. -/
def negShears (P : PeriodicFan g ι) : ShearInvariantFan P.fan (-P.block) where
  permutation := P.shears.permutation.comp invMonoidHom
  cones m i := by
    have h : realLatticeShear (-P.block) m = realLatticeShear P.block (-m) := by
      funext x
      unfold realLatticeShear
      rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
    rw [h]
    exact P.shears.cones (-m) i

/-- The periodic fan with the same fan and the negated block. -/
def negBlock (P : PeriodicFan g ι) : PeriodicFan g ι where
  positive_rank := P.positive_rank
  fan := P.fan
  heightOne := P.heightOne
  block := -P.block
  unimodular := by simpa only [Matrix.det_neg, Fintype.card_fin] using (isUnit_neg_one.pow g).mul P.unimodular
  shears := negShears P
  complete := P.complete
  locallyFinite := P.locallyFinite
  pure := P.pure
  finite_mod_translation := by
    obtain ⟨J, hJ⟩ := P.finite_mod_translation
    refine ⟨J, fun i => ?_⟩
    obtain ⟨j, hj, m, hm⟩ := hJ i
    exact ⟨j, hj, -m, by simpa [negShears] using hm⟩

/-- The negated correction, on the same radius. -/
abbrev negCorrection (C : Correction g) : Correction g where
  radius := C.radius
  positive := C.positive
  less_one := C.less_one
  value q := -C.value q
  holomorphic i j := (C.holomorphic i j).neg

/-- The correction units of `-aC` at `m` are those of `aC` at `-m`. -/
theorem correctionUnits_neg (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius)
    (a : ℝ) (m : Fin g → ℤ) (q : ℂ) (j : Fin g) :
    (correctionUnits (scaledCorrection (negCorrection C) a) ρ hρ).value m q j =
      (correctionUnits (scaledCorrection C a) ρ hρ).value (-m) q j := by
  simp [correctionUnits, scaledCorrection, Matrix.mulVec, dotProduct,
    Finset.sum_neg_distrib, mul_neg]

/-- The corrected transformation by `m` for the block `-B` and the correction `-aC` is the one by
`-m` for `B` and `aC`, on every character chart. -/
theorem actions_neg (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) (m : Fin g → ℤ)
    (x : ToricTube P.fan P.heightOne ρ) :
    correctedToricAction (negBlock P).fan (negBlock P).heightOne (negBlock P).block
      (negBlock P).shears ρ (correctionUnits (scaledCorrection (negCorrection C) a) ρ hρ) m x =
    correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hρ) (-m) x := by
  apply Subtype.ext
  obtain ⟨i, p, hp⟩ := toricChartMap_covered P.fan x.val
  change toricUnitShear P.fan P.heightOne (-P.block) (negShears P) ρ
    (correctionUnits (scaledCorrection (negCorrection C) a) ρ hρ) m x.val =
      toricUnitShear P.fan P.heightOne P.block P.shears ρ
        (correctionUnits (scaledCorrection C a) ρ hρ) (-m) x.val
  rw [← hp, toricUnitShear_chart, toricUnitShear_chart]
  apply congrArg (toricChartMap P.fan (P.shears.permutation (Multiplicative.ofAdd (-m)) i))
  apply MonoidHom.ext
  intro n
  have hc : shearCharacter (-P.block) m n.toAdd.val = shearCharacter P.block (-m) n.toAdd.val := by
    unfold shearCharacter
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
  have hu : toricUnitValue ρ (correctionUnits (scaledCorrection (negCorrection C) a) ρ hρ) m =
      toricUnitValue ρ (correctionUnits (scaledCorrection C a) ρ hρ) (-m) := by
    funext q j
    unfold toricUnitValue
    split_ifs <;> simp only [correctionUnits_neg]
  simp only [unitShearChart, MonoidHom.coe_mk, OneHom.coe_mk, hu]
  congr 2
  exact congrArg Multiplicative.ofAdd (Subtype.ext hc)

/-- The orbit relations of the two corrected actions on the common tube coincide. -/
theorem orbitRel_neg (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) (x y : ToricTube P.fan P.heightOne ρ) :
    @MulAction.orbitRel (Multiplicative (Fin g → ℤ)) _ _
      (correctedAction (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) x y ↔
    @MulAction.orbitRel (Multiplicative (Fin g → ℤ)) _ _
      (correctedAction P (scaledCorrection C a) ρ hρ) x y := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨Multiplicative.ofAdd (-m.toAdd), (actions_neg P C ρ hρ a m.toAdd y).symm.trans hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨Multiplicative.ofAdd (-m.toAdd), ?_⟩
    change correctedToricAction _ _ _ _ _ _ _ _ = _
    rw [actions_neg]
    change correctedToricAction P.fan P.heightOne P.block P.shears ρ
      (correctionUnits (scaledCorrection C a) ρ hρ) (-(-m.toAdd)) y = x
    rw [neg_neg]
    exact hm

/-- The filled quotient for `-B` and `-aC` is the filled quotient for `B` and `aC`: the class of
a tube point goes to the class of the same point. -/
def filledNegBlock (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) :
    Filled (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ ≃ₜ
      Filled P (scaledCorrection C a) ρ hρ where
  toEquiv := Quotient.congr (Equiv.refl _) (orbitRel_neg P C ρ hρ a)
  continuous_toFun := by
    letI := correctedAction (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := by
    letI := correctedAction P (scaledCorrection C a) ρ hρ
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

/-- `filledNegBlock` on classes of tube points. -/
theorem filledNegBlock_mk (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) (x : ToricTube P.fan P.heightOne ρ) :
    filledNegBlock P C ρ hρ a (filledMk (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ x) =
      filledMk P (scaledCorrection C a) ρ hρ x := rfl

/-- `filledNegBlock` preserves the height. -/
theorem filledNegBlock_height (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ)
    (x : Filled (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) :
    filledHeight P (scaledCorrection C a) ρ hρ (filledNegBlock P C ρ hρ a x) =
      filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ x := by
  induction x using Quotient.inductionOn
  rfl

/-- The period matrix `ζ(-B) + a(-C)` is `-(ζB + aC)`. -/
theorem periodMatrix_neg (P : PeriodicFan g ι) (C : Correction g) (a : ℝ) (ζ : ℂ) :
    periodMatrix (negBlock P).block (negCorrection C) a ζ = -periodMatrix P.block C a ζ := by
  ext i j
  simp [periodMatrix, negBlock, Matrix.map_apply, add_comm]

/-- In real period coordinates `filledNegBlock` is `(n, m) ↦ (n, -m)`. -/
theorem filledNegBlock_realPeriod (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (a : ℝ) (ζ : ℂ)
    (hζ : ‖Complex.exp (2*Real.pi*Complex.I*ζ)‖ < ρ) (n m : Fin g → ℝ) :
    filledNegBlock P C ρ hρ a (realPeriodPoint (negBlock P) (negCorrection C) ρ hρ a ζ hζ n m) =
      realPeriodPoint P C ρ hρ a ζ hζ n (-m) := by
  unfold realPeriodPoint
  change filledMk P (scaledCorrection C a) ρ hρ _ = filledMk P (scaledCorrection C a) ρ hρ _
  apply congrArg (filledMk P (scaledCorrection C a) ρ hρ)
  have hmat : (periodMatrix (negBlock P).block (negCorrection C) a ζ).mulVec (fun i => (m i : ℂ)) =
      (periodMatrix P.block C a ζ).mulVec (fun i => ((-m) i : ℂ)) := by
    rw [periodMatrix_neg, Matrix.neg_mulVec]
    rw [← Matrix.mulVec_neg]
    congr 1
    funext i
    exact (Complex.ofReal_neg (m i)).symm
  change denseTorusPoint P ρ _ = denseTorusPoint P ρ _
  apply congrArg (denseTorusPoint P ρ)
  apply Subtype.ext
  dsimp only
  rw [hmat]

/-- A periodic fan is determined by its fan and its block. -/
theorem fan_block_ext (P Q : PeriodicFan g ι) (hfan : P.fan = Q.fan)
    (hblock : P.block = Q.block) : P = Q := by
  cases P with
  | mk hp f hf b hb s hc hl hpu hfin =>
    cases Q with
    | mk hp' f' hf' b' hb' s' hc' hl' hpu' hfin' =>
      dsimp only at hfan hblock
      subst f'
      subst b'
      have hs : s = s' := by
        cases s with
        | mk p c =>
          cases s' with
          | mk p' c' =>
            have h : p = p' := by
              apply MonoidHom.ext
              intro m
              apply Equiv.ext
              intro i
              apply f.injective
              exact (c m.toAdd i).symm.trans (c' m.toAdd i)
            subst p'
            rfl
      subst s'
      rfl

/-- Negating the block twice gives the fan back. -/
theorem negBlock_neg (P : PeriodicFan g ι) : negBlock (negBlock P) = P := by
  exact fan_block_ext (negBlock (negBlock P)) P rfl (neg_neg P.block)

/-- Negating the correction twice gives the correction back. -/
theorem negCorrection_neg (C : Correction g) : negCorrection (negCorrection C) = C := by
  cases C
  simp only [negCorrection, neg_neg]

/-! ### Crossing orders -/

/-- Crossings are transported by a biholomorphism preserving the function. -/
private theorem crossingAt_of_bihol {d : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y]
    (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin d → ℂ) Y) (h : X → ℂ) (h' : Y → ℂ)
    (f : X ≃ₜ Y) (hf : Bihol A.charts B.charts f) (hh : ∀ x, h' (f x) = h x) (x : X) (k : ℕ)
    (hx : CrossingAt B h' (f x) k) : CrossingAt A h x k := by
  obtain ⟨hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩ := hx
  let _ := A.charts
  let _ := B.charts
  refine ⟨hk, hkd, f.toOpenPartialHomeomorph.trans φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨trivial, hxφ⟩
  · have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source := by
      let _ := B.charts; exact hφ
    have h2 := hf.1
    unfold HolOn Hol at *
    let _ := A.charts
    let _ := B.charts
    exact h1.comp h2.contMDiffOn fun y hy => hy.2
  · have h1 := hφi
    have h2 := hf.2
    unfold HolOn Hol at *
    let _ := A.charts
    let _ := B.charts
    intro w hw
    exact (h2 (φ.symm w)).comp_contMDiffWithinAt w ((h1 w hw.1).mono fun v hv => hv.1)
  · intro i hi
    exact hz i hi
  · intro y hy
    rw [← hh y]
    exact hp (f y) hy.2

/-- Crossing orders are invariant under biholomorphisms preserving the function. -/
theorem crossingAt_bihol_iff : ∀ {d : ℕ} {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Atlas (Fin d → ℂ) X) (B : Atlas (Fin d → ℂ) Y) (h : X → ℂ) (h' : Y → ℂ)
  (f : X ≃ₜ Y) (hf : Bihol A.charts B.charts f) (hh : ∀ x, h' (f x) = h x) (x : X) (k : ℕ),
  CrossingAt A h x k ↔ CrossingAt B h' (f x) k := by
  intro d X Y _ _ A B h h' f hf hh x k
  refine ⟨fun hx => ?_, crossingAt_of_bihol A B h h' f hf hh x k⟩
  have hf' : Bihol B.charts A.charts f.symm := Bihol.symm A.charts B.charts hf
  have hh' : ∀ y, h (f.symm y) = h' y := fun y => by rw [← hh (f.symm y), f.apply_symm_apply]
  exact crossingAt_of_bihol B A h' h f.symm hf' hh' (f x) k (by simpa only [f.symm_apply_apply] using hx)

/-- Crossing orders are local: they agree for a function and its restriction to an open
subset. -/
theorem crossingAt_restricted_iff : ∀ {d : ℕ} {X : Type u} [TopologicalSpace X]
  (A : Atlas (Fin d → ℂ) X) (U : TopologicalSpace.Opens X) (h : X → ℂ) (x : U) (k : ℕ),
  CrossingAt (restrictedAtlas A U) (fun y => h y.val) x k ↔ CrossingAt A h x.val k := by
  intro d X _ A U h x k
  let _ := A.charts
  have := A.manifold
  have hU : Nonempty U := ⟨x⟩
  have hemb : IsOpenEmbedding (Subtype.val : U → X) := U.isOpen.isOpenEmbedding_subtypeVal
  constructor
  · rintro ⟨hk, hkd, ψ, hxψ, hψ, hψi, hz, hp⟩
    have hψ' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ ψ.source := hψ
    have hψi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 ψ.symm ψ.target := hψi
    refine ⟨hk, hkd, ψ.lift_openEmbedding hemb, ⟨x, hxψ, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ?_
      apply ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
        (ComplexManifold.open_inclusion U u)
      refine (hψ'.contMDiffAt (ψ.open_source.mem_nhds hu)).congr_of_eventuallyEq ?_
      filter_upwards [ψ.open_source.mem_nhds hu] with v _
      exact OpenPartialHomeomorph.lift_openEmbedding_apply ψ hemb
    · intro w hw
      exact (contMDiff_subtype_val.contMDiffAt).comp_contMDiffWithinAt w (hψi' w hw)
    · intro i hi
      have := hz i hi
      rwa [OpenPartialHomeomorph.lift_openEmbedding_apply]
    · rintro _ ⟨u, hu, rfl⟩
      rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
      exact hp u hu
  · rintro ⟨hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩
    have hφ' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ φ.source := hφ
    have hφi' : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm φ.target := hφi
    let ψ := φ.subtypeRestr hU
    have hψs : ψ.source = Subtype.val ⁻¹' φ.source := φ.subtypeRestr_source hU
    refine ⟨hk, hkd, ψ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hψs]; exact hxφ
    · refine hφ'.comp (contMDiff_subtype_val (U := U)).contMDiffOn ?_
      intro y hy; rw [hψs] at hy; exact hy
    · intro w hw
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hwφ : w ∈ φ.target := φ.subtypeRestr_target_subset hU hw
      have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 φ.symm w :=
        hφi'.contMDiffAt (φ.open_target.mem_nhds hwφ)
      have h2 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) 1 (fun v => (ψ.symm v).val) w := by
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [ψ.open_target.mem_nhds hw] with w' hw'
        exact φ.subtypeRestr_symm_apply hU hw'
      exact ComplexManifold.contMDiffAt_of_isLocalDiffeomorphAt_comp
        (ComplexManifold.open_inclusion U (ψ.symm w)) (ψ.continuousAt_symm hw) h2
    · intro i hi
      exact hz i hi
    · intro y hy
      rw [hψs] at hy
      exact hp y.val hy

/-! ### Transport of filling data -/

/-- A reduced normal-crossing zero set is one at whose points the function has a crossing. -/
private theorem normalCrossings_iff {d : ℕ} {X : Type v} [TopologicalSpace X]
    (a : Atlas (Fin d → ℂ) X) (h : X → ℂ) :
    NormalCrossings a h ↔ ∀ x, h x = 0 → ∃ k, CrossingAt a h x k := by
  constructor
  · intro H x hx
    obtain ⟨φ, hxφ, k, hk, hkd, hφ, hφi, hz, hp⟩ := H x hx
    exact ⟨k, hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩
  · intro H x hx
    obtain ⟨k, hk, hkd, φ, hxφ, hφ, hφi, hz, hp⟩ := H x hx
    exact ⟨φ, hxφ, k, hk, hkd, hφ, hφi, hz, hp⟩

/-- Two actions of a group which differ by inverting the group element have the same orbit
relation. -/
private theorem orbitRel_of_inv {G : Type*} {T : Type*} [Group G] (A₁ A₂ : MulAction G T)
    (h : ∀ (m : G) (x : T), A₁.smul m x = A₂.smul m⁻¹ x) (x y : T) :
    @MulAction.orbitRel G T _ A₁ x y ↔ @MulAction.orbitRel G T _ A₂ x y := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m⁻¹, (h m y).symm.trans hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m⁻¹, (h m⁻¹ y).trans ?_⟩
    rw [inv_inv]
    exact hm

/-- Cancellativity is preserved by inverting the group element. -/
private theorem isCancelSMul_of_inv {G : Type*} {T : Type*} [Group G] (A₂ A₁ : MulAction G T)
    (h : ∀ (m : G) (x : T), A₁.smul m x = A₂.smul m⁻¹ x)
    (hc : @IsCancelSMul G T A₂.toSMul) : @IsCancelSMul G T A₁.toSMul :=
  { toIsLeftCancelSMul := ⟨fun m b c hbc => hc.toIsLeftCancelSMul.left_cancel' m⁻¹ b c
      ((h m b).symm.trans (hbc.trans (h m c)))⟩
    right_cancel' := fun m n c hmn => inv_injective (hc.right_cancel' m⁻¹ n⁻¹ c
      ((h m c).symm.trans (hmn.trans (h n c)))) }

/-- Proper discontinuity is preserved by inverting the group element. -/
private theorem properlyDiscontinuous_of_inv {G : Type*} {T : Type*} [Group G]
    [TopologicalSpace T] (A₂ A₁ : MulAction G T)
    (h : ∀ (m : G) (x : T), A₁.smul m x = A₂.smul m⁻¹ x)
    (hp : @ProperlyDiscontinuousSMul G T _ A₂.toSMul) :
    @ProperlyDiscontinuousSMul G T _ A₁.toSMul :=
  ⟨fun {K L} hK hL => by
    refine ((hp.finite_disjoint_inter_image hK hL).preimage inv_injective.injOn).subset ?_
    intro m hm
    have hfun : (fun x => A₁.smul m x) = fun x => A₂.smul m⁻¹ x := funext (h m)
    change ((fun x => A₁.smul m x) '' K ∩ L).Nonempty at hm
    rw [hfun] at hm
    exact hm⟩

/-- The complex atlas carried back along a homeomorphism. -/
private def transportAtlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (a : Atlas E Y) (H : X ≃ₜ Y) : Atlas E X where
  charts := by letI := a.charts; exact ManifoldAtlasTransport.chartedSpace (H := E) H.symm
  manifold := by
    let _ := a.charts
    have := a.manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, E) 1 H.symm

/-- A homeomorphism is biholomorphic for the atlas carried back along it. -/
private theorem transportAtlas_bihol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (a : Atlas E Y) (H : X ≃ₜ Y) : Bihol (transportAtlas a H).charts a.charts H := by
  let _ := a.charts
  have := a.manifold
  change Bihol (ManifoldAtlasTransport.chartedSpace (H := E) H.symm) a.charts H
  let _ := ManifoldAtlasTransport.chartedSpace (H := E) H.symm
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := E) H.symm
  exact ⟨by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph_symm, he, Homeomorph.symm_symm]
      using e.symm.contMDiff,
    by simpa only [Hol, ← Diffeomorph.coe_toHomeomorph, he] using e.contMDiff⟩

/-- The joint corrected transformation by `m` for `-B` and `-C` is the one by `-m` for `B` and
`C`. -/
private theorem jointActions_neg (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) (m : Multiplicative (Fin g → ℤ))
    (x : ToricTube P.fan P.heightOne ρ × Set.Icc (-ε) (1+ε)) :
    (jointAction (negBlock P) (negCorrection C) ρ hρ ε).smul m x =
      (jointAction P C ρ hρ ε).smul m⁻¹ x :=
  Prod.ext (actions_neg P C ρ hρ x.2.val m.toAdd x.1) rfl

/-- The joint quotient for `-B` and `-C` is the joint quotient for `B` and `C`. -/
private def jointNegBlock (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) :
    JointFilled (negBlock P) (negCorrection C) ρ hρ ε ≃ₜ JointFilled P C ρ hρ ε where
  toEquiv := Quotient.congr (Equiv.refl _)
    (orbitRel_of_inv _ _ (jointActions_neg P C ρ hρ ε))
  continuous_toFun := by
    let := jointAction (negBlock P) (negCorrection C) ρ hρ ε
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)
  continuous_invFun := by
    let := jointAction P C ρ hρ ε
    exact continuous_quot_lift _ (continuous_quot_mk.comp continuous_id)

private theorem jointNegBlock_heightParameter (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) (x : JointFilled (negBlock P) (negCorrection C) ρ hρ ε) :
    jointHeightParameter P C ρ hρ ε (jointNegBlock P C ρ hρ ε x) =
      jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε x := by
  induction x using Quotient.inductionOn with
  | h x =>
    have h1 : jointNegBlock P C ρ hρ ε (Quotient.mk _ x) = Quotient.mk _ x := rfl
    rw [h1]
    simp only [jointHeightParameter, Quotient.lift_mk]
    rfl

/-- The open joint quotient for `-B` and `-C` is the open joint quotient for `B` and `C`. -/
private def jointOpenNegBlock (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ)
    (hρ : ρ ≤ C.radius) (ε : ℝ) :
    JointOpen (negBlock P) (negCorrection C) ρ hρ ε ≃ₜ JointOpen P C ρ hρ ε :=
  (jointNegBlock P C ρ hρ ε).subtype fun x => by
    rw [jointNegBlock_heightParameter]

section Transport
variable (P : PeriodicFan g ι) (C : Correction g) (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)

private theorem filledMk_neg (a : ℝ) :
    filledMk (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ =
      (filledNegBlock P C ρ hρ a).symm ∘ filledMk P (scaledCorrection C a) ρ hρ := rfl

private theorem filledHeight_neg (a : ℝ) :
    filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ =
      filledHeight P (scaledCorrection C a) ρ hρ ∘ filledNegBlock P C ρ hρ a :=
  funext fun x => (filledNegBlock_height P C ρ hρ a x).symm

variable (A : FillingData P C ρ hρ ε)
include A


private theorem nondegenerate_neg :
    ∀ a ∈ Set.Icc (-ε) (1+ε), ∀ ζ : ℂ, -Real.log ρ/(2*Real.pi) < ζ.im →
      IsUnit ((periodMatrix (negBlock P).block (negCorrection C) a ζ).map Complex.im).det := by
  intro a ha ζ hζ
  have hM : (periodMatrix (negBlock P).block (negCorrection C) a ζ).map Complex.im =
      -(periodMatrix P.block C a ζ).map Complex.im := by
    rw [periodMatrix_neg]
    ext i j
    simp
  rw [hM, Matrix.det_neg]
  exact (isUnit_neg_one.pow _).mul (A.nondegenerate a ha ζ hζ)

private theorem free_neg : ∀ a ∈ Set.Icc (-ε) (1+ε),
    letI := correctedAction (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ
    IsCancelSMul (Multiplicative (Fin g → ℤ))
      (ToricTube (negBlock P).fan (negBlock P).heightOne ρ) := fun a ha =>
  isCancelSMul_of_inv (correctedAction P (scaledCorrection C a) ρ hρ)
    (correctedAction (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ)
    (fun m x => actions_neg P C ρ hρ a m.toAdd x) (A.free a ha)

private theorem proper_action_neg : letI := jointAction (negBlock P) (negCorrection C) ρ hρ ε
    ProperlyDiscontinuousSMul (Multiplicative (Fin g → ℤ))
      (ToricTube (negBlock P).fan (negBlock P).heightOne ρ × Set.Icc (-ε) (1+ε)) :=
  properlyDiscontinuous_of_inv (jointAction P C ρ hρ ε)
    (jointAction (negBlock P) (negCorrection C) ρ hρ ε) (jointActions_neg P C ρ hρ ε)
    A.proper_action

/-- The transported fibre atlases. -/
private def atlasNeg (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Atlas (Fin (g+1) → ℂ) (Filled (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) :=
  transportAtlas (A.atlas a ha) (filledNegBlock P C ρ hρ a)

private theorem quotient_holomorphic_neg (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Hol (toricTubeAtlas (negBlock P).fan (negBlock P).heightOne ρ).charts
      (atlasNeg P C ρ hρ ε A a ha).charts
      (filledMk (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) := by
  rw [filledMk_neg]
  exact hol_comp _ _ _ (A.quotient_holomorphic a ha)
    (transportAtlas_bihol (A.atlas a ha) (filledNegBlock P C ρ hρ a)).2

private theorem quotient_local_neg (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    letI := (toricTubeAtlas (negBlock P).fan (negBlock P).heightOne ρ).charts
    letI := (atlasNeg P C ρ hρ ε A a ha).charts
    IsLocalDiffeomorph 𝓘(ℂ, Fin (g+1) → ℂ) 𝓘(ℂ, Fin (g+1) → ℂ) 1
      (filledMk (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) := by
  let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
  let _ := (A.atlas a ha).charts
  have := (A.atlas a ha).manifold
  let _ := (atlasNeg P C ρ hρ ε A a ha).charts
  obtain ⟨e, he⟩ := ComplexManifold.transport_biholomorph (E := Fin (g+1) → ℂ)
    (filledNegBlock P C ρ hρ a).symm
  have heq : filledMk (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ =
      (e : Filled P (scaledCorrection C a) ρ hρ →
        Filled (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) ∘
          filledMk P (scaledCorrection C a) ρ hρ := by
    rw [filledMk_neg, ← Diffeomorph.coe_toHomeomorph, he]
  rw [heq]
  intro x
  exact IsLocalDiffeomorphAt.comp (hf := A.quotient_local a ha x) (hg := e.isLocalDiffeomorph _)

private theorem height_holomorphic_neg (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    Hol (atlasNeg P C ρ hρ ε A a ha).charts complexCharts
      (fun x => (filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ x).val) := by
  have hfun : (fun x => (filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ x).val) =
      (fun y => (filledHeight P (scaledCorrection C a) ρ hρ y).val) ∘ filledNegBlock P C ρ hρ a :=
    funext fun x => congrArg Subtype.val (filledNegBlock_height P C ρ hρ a x).symm
  rw [hfun]
  exact hol_comp _ _ _ (transportAtlas_bihol (A.atlas a ha) (filledNegBlock P C ρ hρ a)).1
    (A.height_holomorphic a ha)

private theorem normal_crossings_neg (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)) :
    NormalCrossings (atlasNeg P C ρ hρ ε A a ha)
      (fun x => (filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ x).val) := by
  rw [normalCrossings_iff]
  intro x hx
  have hx' : (filledHeight P (scaledCorrection C a) ρ hρ (filledNegBlock P C ρ hρ a x)).val = 0 := by
    rw [filledNegBlock_height]; exact hx
  obtain ⟨k, hk⟩ := (normalCrossings_iff _ _).1 (A.normal_crossings a ha) _ hx'
  exact ⟨k, (crossingAt_bihol_iff (atlasNeg P C ρ hρ ε A a ha) (A.atlas a ha) _ _
    (filledNegBlock P C ρ hρ a) (transportAtlas_bihol (A.atlas a ha) (filledNegBlock P C ρ hρ a))
    (fun y => congrArg Subtype.val (filledNegBlock_height P C ρ hρ a y)) x k).2 hk⟩

private theorem proper_height_neg : ∀ a ∈ Set.Icc (-ε) (1+ε),
    IsProperMap (filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) := by
  intro a ha
  rw [filledHeight_neg]
  exact (A.proper_height a ha).comp (filledNegBlock P C ρ hρ a).isProperMap

private theorem joint_proper_neg :
    IsProperMap (jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε) := by
  have h : jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε =
      jointHeightParameter P C ρ hρ ε ∘ jointNegBlock P C ρ hρ ε :=
    funext fun x => (jointNegBlock_heightParameter P C ρ hρ ε x).symm
  rw [h]
  exact A.joint_proper.comp (jointNegBlock P C ρ hρ ε).isProperMap

/-- The transported joint charts. -/
@[instance_reducible]
private def jointChartsNeg :
    ChartedSpace ((Fin (g+1) → ℂ) × ℝ) (JointOpen (negBlock P) (negCorrection C) ρ hρ ε) := by
  letI := A.joint_charts
  exact ManifoldAtlasTransport.chartedSpace (H := (Fin (g+1) → ℂ) × ℝ)
    (jointOpenNegBlock P C ρ hρ ε).symm

private theorem joint_smooth_neg : letI := jointChartsNeg P C ρ hρ ε A
    IsManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ (JointOpen (negBlock P) (negCorrection C) ρ hρ ε) := by
  let := A.joint_charts
  have := A.joint_smooth
  exact ManifoldAtlasTransport.isManifold 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
    (jointOpenNegBlock P C ρ hρ ε).symm

private theorem joint_product_neg : letI := jointChartsNeg P C ρ hρ ε A
    ∀ x : JointOpen (negBlock P) (negCorrection C) ρ hρ ε,
      ∃ e : OpenPartialHomeomorph (JointOpen (negBlock P) (negCorrection C) ρ hρ ε)
          ((Fin (g+1) → ℂ) × ℝ),
        x ∈ e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞ e.symm e.target ∧
        ∀ y ∈ e.source,
          (jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε y.val).1.val =
            ∏ i, (e y).1 i ∧
          (jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε y.val).2.val = (e y).2 := by
  let J := jointOpenNegBlock P C ρ hρ ε
  let _ := A.joint_charts
  let _ := jointChartsNeg P C ρ hρ ε A
  obtain ⟨d, hd⟩ := ComplexManifold.real_transport_diffeomorph
    (E := (Fin (g+1) → ℂ) × ℝ) (n := ∞) J.symm
  intro x
  obtain ⟨e, hx, he, hes, hprod⟩ := A.joint_product (J x)
  have hJ : ∀ y, (J y : JointOpen P C ρ hρ ε) = d.symm y := by
    intro y
    rw [← Diffeomorph.coe_toHomeomorph_symm, hd, Homeomorph.symm_symm]
  have hJs : ∀ y, (J.symm y : JointOpen (negBlock P) (negCorrection C) ρ hρ ε) = d y := by
    intro y
    rw [← Diffeomorph.coe_toHomeomorph, hd]
  have hsrc : (J.toOpenPartialHomeomorph.trans e).source = J ⁻¹' e.source := by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, Set.univ_inter]
  have htgt : (J.toOpenPartialHomeomorph.trans e).target = e.target := by
    rw [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      Set.preimage_univ, Set.inter_univ]
  have happ : ⇑(J.toOpenPartialHomeomorph.trans e) = e ∘ J := by
    rw [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply]
  have hsymm : ⇑(J.toOpenPartialHomeomorph.trans e).symm = J.symm ∘ e.symm := by
    rw [OpenPartialHomeomorph.coe_trans_symm, Homeomorph.toOpenPartialHomeomorph_symm_apply]
  refine ⟨J.toOpenPartialHomeomorph.trans e, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact Set.mem_preimage.mpr hx
  · have h1 : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (J : JointOpen (negBlock P) (negCorrection C) ρ hρ ε → JointOpen P C ρ hρ ε) :=
      d.symm.contMDiff.congr hJ
    rw [hsrc, happ]
    exact he.comp h1.contMDiffOn subset_rfl
  · have h1 : ContMDiff 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) 𝓘(ℝ, (Fin (g+1) → ℂ) × ℝ) ∞
        (J.symm : JointOpen P C ρ hρ ε → JointOpen (negBlock P) (negCorrection C) ρ hρ ε) :=
      d.contMDiff.congr hJs
    rw [htgt, hsymm]
    exact h1.comp_contMDiffOn hes
  · intro y hy
    rw [hsrc] at hy
    have h := hprod (J y) (Set.mem_preimage.mp hy)
    have hv : jointHeightParameter P C ρ hρ ε (J y).val =
        jointHeightParameter (negBlock P) (negCorrection C) ρ hρ ε y.val :=
      jointNegBlock_heightParameter P C ρ hρ ε y.val
    rw [hv] at h
    rw [happ, Function.comp_apply]
    exact h

end Transport

/-- Filling data for `B` and `C` give filling data for `-B` and `-C`, transported along the
quotient homeomorphisms which are the identity on tube representatives. -/
def fillingData_neg : ∀ {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
  (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ),
  FillingData P C ρ hρ ε → FillingData (negBlock P) (negCorrection C) ρ hρ ε :=
  fun P C ρ hρ ε A => {
    positive := A.positive
    nondegenerate := nondegenerate_neg P C ρ hρ ε A
    free := free_neg P C ρ hρ ε A
    proper_action := proper_action_neg P C ρ hρ ε A
    atlas := atlasNeg P C ρ hρ ε A
    hausdorff := fun a ha => by
      have := A.hausdorff a ha
      exact (filledNegBlock P C ρ hρ a).isEmbedding.t2Space
    countable := fun a ha => by
      have := A.countable a ha
      exact (filledNegBlock P C ρ hρ a).isEmbedding.secondCountableTopology
    quotient_holomorphic := quotient_holomorphic_neg P C ρ hρ ε A
    quotient_local := quotient_local_neg P C ρ hρ ε A
    height_holomorphic := height_holomorphic_neg P C ρ hρ ε A
    normal_crossings := normal_crossings_neg P C ρ hρ ε A
    proper_height := proper_height_neg P C ρ hρ ε A
    joint_proper := joint_proper_neg P C ρ hρ ε A
    joint_hausdorff := by
      have := A.joint_hausdorff
      exact (jointOpenNegBlock P C ρ hρ ε).isEmbedding.t2Space
    joint_countable := by
      have := A.joint_countable
      exact (jointOpenNegBlock P C ρ hρ ε).isEmbedding.secondCountableTopology
    joint_charts := jointChartsNeg P C ρ hρ ε A
    joint_smooth := joint_smooth_neg P C ρ hρ ε A
    joint_product := joint_product_neg P C ρ hρ ε A }

/-- `filledNegBlock` is biholomorphic for any two filling data: both quotient maps of the common
tube are holomorphic local diffeomorphisms. -/
theorem filledNegBlock_bihol : ∀ {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
  (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
  (A : FillingData P C ρ hρ ε)
  (A' : FillingData (negBlock P) (negCorrection C) ρ hρ ε)
  (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε)),
  Bihol (A'.atlas a ha).charts (A.atlas a ha).charts (filledNegBlock P C ρ hρ a) := by
  intro g ι P C ρ hρ ε A A' a ha
  constructor
  · let _ := (toricTubeAtlas (negBlock P).fan (negBlock P).heightOne ρ).charts
    let _ := (A'.atlas a ha).charts
    let _ := (A.atlas a ha).charts
    intro p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (A'.quotient_local a ha x)
      (A.quotient_holomorphic a ha x)
  · let _ := (toricTubeAtlas P.fan P.heightOne ρ).charts
    let _ := (A.atlas a ha).charts
    let _ := (A'.atlas a ha).charts
    intro p
    obtain ⟨x, rfl⟩ := Quotient.exists_rep p
    exact ComplexManifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (A.quotient_local a ha x)
      (A'.quotient_holomorphic a ha x)

/-- `filledNegBlock` preserves the crossing orders of the central divisor. -/
theorem filledNegBlock_crossings : ∀ {g : ℕ} {ι : Type u} (P : PeriodicFan g ι) (C : Correction g)
  (ρ : ℝ) (hρ : ρ ≤ C.radius) (ε : ℝ)
  (A : FillingData P C ρ hρ ε)
  (A' : FillingData (negBlock P) (negCorrection C) ρ hρ ε)
  (a : ℝ) (ha : a ∈ Set.Icc (-ε) (1+ε))
  (x : Filled (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ) (k : ℕ),
  CrossingAt (A'.atlas a ha)
    (fun y => (filledHeight (negBlock P) (scaledCorrection (negCorrection C) a) ρ hρ y).val) x k ↔
  CrossingAt (A.atlas a ha)
    (fun y => (filledHeight P (scaledCorrection C a) ρ hρ y).val) (filledNegBlock P C ρ hρ a x) k := by
  intro g ι P C ρ hρ ε A A' a ha x k
  exact crossingAt_bihol_iff (A'.atlas a ha) (A.atlas a ha) _ _ (filledNegBlock P C ρ hρ a)
    (filledNegBlock_bihol P C ρ hρ ε A A' a ha)
    (fun y => congrArg Subtype.val (filledNegBlock_height P C ρ hρ a y)) x k

end ComplexGeometry.CuspFilling.BlockSignReindex
end
