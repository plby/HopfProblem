/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Center.Native.FinitePointQuotients
import Center.Native.FinitePointManifolds
import Lib.Geometry.Manifold.ChartedSpace.LocallyContractible
import Lib.Analysis.Normed.LocallyContractible
import Center.Native.RegularFibre
import Center.Native.BaseFaithful
import Center.Native.TorusInvariants

/-!
# The local charts at the two finite cone points

The two elliptic fixed points `p₁ = t₁ i` and `p₂ = i` of the `(3, 4, ∞)` triangle group on `ℍ`
(`point`, `point_values`, `generator_fixed`), the action of `Γ` on `ℍ` by orientation-preserving
smooth isometries (`action_isometry`, `action_smooth`, `action_orientation`), and the separation
properties of the closed total spaces and of the compactified base (`closed_t2`, `base_t2`).
-/

noncomputable section
universe u v w
open CategoryTheory
attribute [local instance] Classical.propDecidable
open scoped BigOperators Matrix
open Center.Native UpperHalfPlane Topology TopologicalSpace
open Center.Native.FinitePoint
open scoped ContinuousMap Manifold ContDiff MatrixGroups

namespace Center.Native.FinitePoint.Charts

/-! ## The two base points -/

/-- The fixed points `p₁ = t₁ i` of `a₁` and `p₂ = i` of `a₂`. -/
def point (i : Fin 2) : ℍ :=
  if i = 0 then ⟨(Center.Native.t₁ : ℂ) * Complex.I, by simp [t₁_pos]⟩ else ⟨Complex.I, by simp⟩

theorem point_values : ((point 0 : ℍ) : ℂ) = ((Real.sqrt 3 * (1+Real.sqrt 2) : ℝ) : ℂ) * Complex.I ∧
    ((point 1 : ℍ) : ℂ) = Complex.I := by
  refine ⟨?_, ?_⟩ <;> simp [point, Center.Native.t₁]

theorem point_zero_coe : ((point 0 : ℍ) : ℂ) = (Center.Native.t₁ : ℂ) * Complex.I := by
  simp [point]

theorem point_one_coe : ((point 1 : ℍ) : ℂ) = Complex.I := by
  simp [point]

/-! ## The action of `Γ` on `ℍ` -/

theorem action_faithful : Function.Injective Center.Native.baseAction :=
  Center.Native.baseAction_injective

/-- Every element of `Γ` acts through a finite product of Möbius transformations of
`SL(2, ℝ)`; a property closed under composition and satisfied by every `slToHomeo m` holds for
every `baseAction g`. -/
theorem action_induction {P : (ℍ → ℍ) → Prop}
    (hsl : ∀ m : SL(2, ℝ), P (fun z => m • z))
    (hcomp : ∀ f g : ℍ → ℍ, P f → P g → P (f ∘ g)) (g : Γ) :
    P (Center.Native.baseAction g) := by
  induction g using Monoid.Coprod.induction_on with
  | inl m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₁, map_pow, baseAction_a₁, ← map_pow]
    exact hsl _
  | inr m =>
    rw [Multiplicative.zmod_eq_pow m, map_pow, ← a₂, map_pow, baseAction_a₂, ← map_pow]
    exact hsl _
  | mul x y hx hy =>
    rw [map_mul]
    have hmul : ⇑(Center.Native.baseAction x * Center.Native.baseAction y) =
        ⇑(Center.Native.baseAction x) ∘ ⇑(Center.Native.baseAction y) :=
      funext fun z => Homeomorph.mul_apply _ _ z
    rw [hmul]
    exact hcomp _ _ hx hy

theorem action_isometry (g : Γ) : Isometry (Center.Native.baseAction g) :=
  action_induction (P := fun f => Isometry f) (fun m => isometry_smul ℍ m)
    (fun _ _ hf hg => hf.comp hg) g

/-- The real-analytic manifold structure of `ℍ` underlying its complex one. -/
instance upperHalfPlane_isManifold_real : IsManifold 𝓘(ℝ, ℂ) ω ℍ :=
  UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton

/-- A complex-smooth map of `ℍ` is real-smooth. -/
theorem contMDiff_real_of_complex {f : ℍ → ℍ} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ⊤ f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f := by
  rw [contMDiff_iff] at hf ⊢
  refine ⟨hf.1, fun x y => ?_⟩
  exact (hf.2 x y).restrict_scalars ℝ

theorem sl_smul_eq_gl_smul (m : SL(2, ℝ)) :
    (fun z : ℍ => m • z) = fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ m) • z :=
  rfl

theorem action_smooth (g : Γ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (Center.Native.baseAction g) :=
  action_induction (P := fun f => ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f)
    (fun m => by
      rw [sl_smul_eq_gl_smul]
      exact contMDiff_real_of_complex (UpperHalfPlane.contMDiff_smul (by simp)))
    (fun _ _ hf hg => hf.comp hg) g

/-- The derivative of a map of `ℍ` is the real derivative of its extension through `ofComplex`. -/
theorem mfderiv_eq_fderiv_ofComplex (f : ℍ → ℍ) (p : ℍ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p =
      fderiv ℝ (fun z : ℂ => ((f (UpperHalfPlane.ofComplex z) : ℍ) : ℂ)) (p : ℂ) := by
  rw [hf.mfderiv]
  simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  rfl

theorem det_fderiv_sl_smul (m : SL(2, ℝ)) (p : ℍ) :
    0 < LinearMap.det (fderiv ℝ (fun z : ℂ =>
      (((Matrix.SpecialLinearGroup.mapGL ℝ m) • UpperHalfPlane.ofComplex z : ℍ) : ℂ)) (p : ℂ)).toLinearMap := by
  rw [(UpperHalfPlane.hasStrictFDerivAt_smul (Matrix.SpecialLinearGroup.mapGL ℝ m) p).hasFDerivAt.fderiv]
  have h := UpperHalfPlane.det_smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ m) p
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ m).det.val = 1 := by simp
  change 0 < (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ m) p).det
  rw [h, hdet]
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ m) p ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  simp only [one_pow, mul_one, sign_one, SignType.coe_one]
  positivity

theorem det_comp_pos (A B : ℂ →L[ℝ] ℂ) (hA : 0 < LinearMap.det A.toLinearMap)
    (hB : 0 < LinearMap.det B.toLinearMap) : 0 < LinearMap.det (A.comp B).toLinearMap := by
  have : (A.comp B).toLinearMap = A.toLinearMap.comp B.toLinearMap := rfl
  rw [this, LinearMap.det_comp]
  exact mul_pos hA hB

theorem action_orientation (g : Γ) (p : ℍ) :
    0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Center.Native.baseAction g) p).toLinearMap := by
  have key : ∀ g : Γ, ∀ p : ℍ,
      0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Center.Native.baseAction g) p).toLinearMap ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (Center.Native.baseAction g) := by
    intro g
    refine action_induction (P := fun f => ∀ p : ℍ,
      0 < LinearMap.det (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p).toLinearMap ∧
        ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ f) ?_ ?_ g
    · intro m p
      have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⊤ (fun z : ℍ => m • z) := by
        rw [sl_smul_eq_gl_smul]
        exact contMDiff_real_of_complex (UpperHalfPlane.contMDiff_smul (by simp))
      refine ⟨?_, hsm⟩
      rw [mfderiv_eq_fderiv_ofComplex _ _ (hsm.mdifferentiableAt (by simp)), sl_smul_eq_gl_smul]
      exact det_fderiv_sl_smul m p
    · intro f g hf hg p
      refine ⟨?_, (hf p).2.comp (hg p).2⟩
      rw [mfderiv_comp p ((hf (g p)).2.mdifferentiableAt (by simp)) ((hg p).2.mdifferentiableAt (by simp))]
      exact det_comp_pos _ _ (hf (g p)).1 (hg p).1
  exact (key g p).1

/-! ## Projection and separation -/

theorem closed_projection_square (ℓ : ℤ) (z : ℍ) (x : Torus 4) :
    toricProjection ℓ (Center.Native.fibreAt ℓ z x) = (baseMk z : CompactBase) :=
  Center.Native.toricProjection_fibreAt ℓ z x

instance closed_t2 (ℓ : ℤ) : T2Space (ToricClosed ℓ) :=
  Center.Native.toricClosed_t2Space ℓ

instance base_locallyCompact : LocallyCompactSpace BaseOrbifold :=
  (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ)).locallyCompactSpace

instance base_t2 : T2Space CompactBase :=
  inferInstance

/-! ## The generators fix the base points -/

theorem generator_fixed (i : Fin 2) : (if i=0 then a₁ else a₂) • point i = point i := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have ht : (Center.Native.t₁ : ℂ) ≠ 0 := by exact_mod_cast t₁_pos.ne'
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    rw [a₁_smul]
    apply UpperHalfPlane.ext
    rw [ell₁_smul_coe, point_zero_coe, div_eq_iff]
    · linear_combination ((√3 : ℝ) : ℂ) * (Center.Native.t₁ : ℂ) ^ 2 * Complex.I_sq
    · intro h
      have := congrArg Complex.re h
      simp at this
      exact t₁_pos.ne' this
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [a₂_smul]
    apply UpperHalfPlane.ext
    rw [ell₂_smul_coe, point_one_coe, div_eq_iff]
    · linear_combination Complex.I_sq
    · intro h
      have := congrArg Complex.re h
      simp at this

/-! ## The cyclic stabilisers -/

/-- The generator `aᵢ` of the cyclic factor at the point `pᵢ`. -/
def gen (i : Fin 2) : Γ := if i = 0 then a₁ else a₂

theorem gen_pow_order (i : Fin 2) : gen i ^ order i = 1 := by
  fin_cases i
  · simp [gen, order, a₁_pow_three]
  · simp [gen, order, a₂_pow_four]

theorem gen_smul_point (i : Fin 2) : gen i • point i = point i :=
  generator_fixed i

/-- The homomorphism `ℤ/mᵢ → Γ`, `1 ↦ aᵢ`. -/
def factor (i : Fin 2) : Multiplicative (ZMod (order i)) →* Γ :=
  MonoidHom.ofPowEqOne (order i) (gen i) (gen_pow_order i)

theorem factor_apply (i : Fin 2) (c : Multiplicative (ZMod (order i))) :
    factor i c = gen i ^ (c.toAdd.val) :=
  rfl

theorem factor_nat (i : Fin 2) (k : ℕ) :
    factor i (Multiplicative.ofAdd (k : ZMod (order i))) = (if i=0 then a₁ else a₂)^k := by
  rw [factor_apply, toAdd_ofAdd, ZMod.val_natCast, ← pow_eq_pow_mod k (gen_pow_order i)]
  rfl

theorem factor_ofAdd_one (i : Fin 2) : factor i (Multiplicative.ofAdd 1) = gen i := by
  have h : (1 : ZMod (order i)) = ((1 : ℕ) : ZMod (order i)) := by simp
  rw [h, factor_nat, pow_one]
  rfl

theorem factor_mem_stabilizer (i : Fin 2) (c : Multiplicative (ZMod (order i))) :
    factor i c ∈ MulAction.stabilizer Γ (point i) := by
  rw [factor_apply]
  exact pow_mem (MulAction.mem_stabilizer_iff.mpr (gen_smul_point i)) _

/-- The torus action of `aᵢᵏ` moves every point for `0 < k < mᵢ`; hence `aᵢᵏ ≠ 1`. -/
theorem gen_pow_ne_one (i : Fin 2) (k : ℕ) (hk0 : 0 < k) (hk : k < order i) : gen i ^ k ≠ 1 := by
  intro h
  match i with
  | 0 =>
    have := paperData.torusAction_a₁_pow_ne k hk0 (by simpa [order] using hk) 0
    simp only [gen, Fin.isValue, ↓reduceIte] at h
    rw [h, map_one] at this
    exact this rfl
  | 1 =>
    have := paperData.torusAction_a₂_pow_ne k hk0 (by simpa [order] using hk) 0
    simp only [gen, Fin.isValue, one_ne_zero, ↓reduceIte] at h
    rw [h, map_one] at this
    exact this rfl

theorem c₁_gt_one : 1 < c₁ := by
  have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  rw [c₁]; linarith

theorem t₁_sq : Center.Native.t₁ ^ 2 = 3 * c₁ ^ 2 := by
  rw [t₁_eq, mul_pow, Real.sq_sqrt (by norm_num)]

theorem factor_injective (i : Fin 2) : Function.Injective (factor i) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro c hc
  rw [MonoidHom.mem_ker, factor_apply] at hc
  rcases Nat.eq_zero_or_pos c.toAdd.val with h0 | h0
  · have : c.toAdd = 0 := (ZMod.val_eq_zero _).mp h0
    exact toAdd_eq_zero.mp this
  · exact absurd hc (gen_pow_ne_one i _ h0 (ZMod.val_lt _))

theorem point_zero_mem_closedTile : point 0 ∈ closedTile := by
  rw [mem_closedTile_iff, point_zero_coe]
  have hc1 := c₁_gt_one
  have hc2 : 1 < c₁ ^ 2 := by nlinarith
  have ht := t₁_sq
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_zero, Complex.mul_im, zero_add, r₁_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hc1, hc2, ht]

theorem point_one_mem_closedTile : point 1 ∈ closedTile := by
  rw [mem_closedTile_iff, point_one_coe]
  have hc1 := c₁_gt_one
  have hc2 : 1 < c₁ ^ 2 := by nlinarith
  simp only [Complex.I_re, Complex.I_im, r₁_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [hc1, hc2]

theorem gen_pow_inv (i : Fin 2) (j : ℕ) (hj : j ≤ order i) :
    (gen i ^ j)⁻¹ = gen i ^ (order i - j) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, Nat.add_sub_cancel' hj, gen_pow_order]

/-- Every element fixing `pᵢ` is a power of `aᵢ`: a neighbourhood of the vertex `pᵢ` of the
quadrilateral is covered by the translates of the quadrilateral under `⟨aᵢ⟩`. -/
theorem exists_pow_of_mem_stabilizer (i : Fin 2) {g : Γ} (hg : g ∈ MulAction.stabilizer Γ (point i)) :
    ∃ j : ℕ, g = gen i ^ j := by
  have hfix : g • point i = point i := hg
  have hcover : ∀ᶠ y in 𝓝 (point i), ∃ s : Γ, (∃ j : ℕ, j ≤ order i ∧ s = gen i ^ j) ∧
      s⁻¹ • y ∈ closedTile := by
    fin_cases i
    · have ht := t₁_sq
      have h1 : Complex.normSq (((point 0 : ℍ) : ℂ) - c₁) = r₁ ^ 2 := by
        rw [point_zero_coe, normSq_sub_ofReal', r₁_eq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, Complex.mul_im]
        nlinarith [ht]
      have h2 : Complex.normSq (((point 0 : ℍ) : ℂ) + c₁) = r₁ ^ 2 := by
        rw [point_zero_coe, normSq_add_ofReal', r₁_eq]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, Complex.mul_im]
        nlinarith [ht]
      filter_upwards [eventually_cover_vertex_three h1 h2] with y hy
      rcases hy with hy | hy | hy
      · exact ⟨1, ⟨0, by simp [order], by simp⟩, by simpa using hy⟩
      · refine ⟨gen 0 ^ 2, ⟨2, by simp [order], rfl⟩, ?_⟩
        rw [gen_pow_inv 0 2 (by simp [order])]
        simpa [order, gen] using hy
      · refine ⟨gen 0 ^ 1, ⟨1, by simp [order], rfl⟩, ?_⟩
        rw [gen_pow_inv 0 1 (by simp [order])]
        simpa [order, gen] using hy
    · have h1 : Complex.normSq (((point 1 : ℍ) : ℂ) - 1) = 2 := by
        rw [point_one_coe, normSq_sub_one']; simp; norm_num
      have h2 : Complex.normSq (((point 1 : ℍ) : ℂ) + 1) = 2 := by
        rw [point_one_coe, normSq_add_one']; simp; norm_num
      filter_upwards [eventually_cover_vertex_four h1 h2] with y hy
      rcases hy with hy | hy | hy | hy
      · exact ⟨1, ⟨0, by simp [order], by simp⟩, by simpa using hy⟩
      · refine ⟨gen 1 ^ 3, ⟨3, by simp [order], rfl⟩, ?_⟩
        rw [gen_pow_inv 1 3 (by simp [order])]
        simpa [order, gen] using hy
      · refine ⟨gen 1 ^ 2, ⟨2, by simp [order], rfl⟩, ?_⟩
        rw [gen_pow_inv 1 2 (by simp [order])]
        simpa [order, gen] using hy
      · refine ⟨gen 1 ^ 1, ⟨1, by simp [order], rfl⟩, ?_⟩
        rw [gen_pow_inv 1 1 (by simp [order])]
        simpa [order, gen] using hy
  have hmem : point i ∈ closedTile := by
    fin_cases i
    · exact point_zero_mem_closedTile
    · exact point_one_mem_closedTile
  obtain ⟨j, hj, hgj⟩ := inv_mem_of_smul_mem_closedTile
    (P := fun s => ∃ j : ℕ, j ≤ order i ∧ s = gen i ^ j) hcover (hfix ▸ hmem)
  refine ⟨order i - j, ?_⟩
  rw [← gen_pow_inv i j hj, ← hgj, inv_inv]

theorem factor_surjective_stabilizer (i : Fin 2) (g : MulAction.stabilizer Γ (point i)) :
    ∃ c : Multiplicative (ZMod (order i)), factor i c = g := by
  obtain ⟨j, hj⟩ := exists_pow_of_mem_stabilizer i g.2
  refine ⟨Multiplicative.ofAdd (j : ZMod (order i)), ?_⟩
  rw [factor_nat, hj]
  rfl

/-- The stabiliser of `pᵢ` in `Γ` is the cyclic factor `ℤ/mᵢ`. -/
def stabilizerEquiv (i : Fin 2) : Multiplicative (ZMod (order i)) ≃* MulAction.stabilizer Γ (point i) :=
  MulEquiv.ofBijective ((factor i).codRestrict _ (factor_mem_stabilizer i))
    ⟨fun c d h => factor_injective i (congrArg Subtype.val h),
     fun g => by
      obtain ⟨c, hc⟩ := factor_surjective_stabilizer i g
      exact ⟨c, Subtype.ext hc⟩⟩

theorem stabilizerEquiv_val (i : Fin 2) (c : Multiplicative (ZMod (order i))) :
    (stabilizerEquiv i c).val = factor i c :=
  rfl

/-! ## The torus action of the stabilisers -/

theorem cyclicAction_ofAdd_one (i : Fin 2) :
    cyclicAction i (Multiplicative.ofAdd 1) = FinitePoint.generator i := by
  have h : (1 : ZMod (order i)) = ((1 : ℤ) : ZMod (order i)) := Int.cast_one.symm
  simp only [cyclicAction, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
  rw [h, ZMod.lift_coe, zmultiplesHom_apply, ← ofMul_zpow, zpow_one]
  rfl

theorem torusAction_gen_pow (i : Fin 2) (k : ℕ) (x : Torus 4) :
    paperData.torusAction (gen i ^ k) x = (FinitePoint.generatorMap i)^[k] x := by
  rw [map_pow]
  fin_cases i
  · simp only [gen, Fin.zero_eta, Fin.isValue, ↓reduceIte, LatticeData.torusAction_a₁]
    rw [LatticeData.capPerm₁_pow_apply]
    rfl
  · simp only [gen, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, LatticeData.torusAction_a₂]
    rw [LatticeData.capPerm₂_pow_apply]
    rfl

theorem torusAction_factor (i : Fin 2) (c : Multiplicative (ZMod (order i))) (x : Torus 4) :
    paperData.torusAction (factor i c) x = cyclicAction i c x := by
  rw [Multiplicative.zmod_eq_pow c]
  simp only [map_pow]
  rw [factor_ofAdd_one, cyclicAction_ofAdd_one, ← map_pow, torusAction_gen_pow,
    FinitePoint.generator_pow_apply]

/-! ## Precisely invariant discs -/

/-- Radii `r > 0` of discs about `pᵢ` that are precisely invariant: translates by elements
outside the stabiliser are disjoint from the disc. -/
abbrev Radius (i : Fin 2) : Type :=
  {r : ℝ // 0 < r ∧ ∀ g : Γ, g ∉ MulAction.stabilizer Γ (point i) →
      Disjoint ((fun z : ℍ => g • z) '' Metric.ball (point i) r) (Metric.ball (point i) r)}

/-- The open disc of radius `r` about `pᵢ`. -/
def disc (i : Fin 2) (r : Radius i) : Opens ℍ :=
  ⟨Metric.ball (point i) r.val, Metric.isOpen_ball⟩

theorem mem_disc_iff (i : Fin 2) (r : Radius i) (z : ℍ) :
    z ∈ disc i r ↔ dist z (point i) < r.val :=
  Iff.rfl

theorem point_mem_disc (i : Fin 2) (r : Radius i) : point i ∈ disc i r :=
  Metric.mem_ball_self r.property.1

/-- The image of `pᵢ` in the compactified base. -/
def basePoint (i : Fin 2) : CompactBase :=
  (baseMk (point i) : CompactBase)

/-- The image of the disc in the compactified base. -/
def baseDisc (i : Fin 2) (r : Radius i) : Opens CompactBase :=
  ⟨(↑) '' (baseMk '' (disc i r : Set ℍ)), isOpen_coe_image_baseMk_image (disc i r).isOpen⟩

theorem mem_baseDisc (i : Fin 2) (r : Radius i) {z : ℍ} (hz : z ∈ disc i r) :
    (baseMk z : CompactBase) ∈ baseDisc i r :=
  ⟨baseMk z, ⟨z, hz, rfl⟩, rfl⟩

theorem baseDisc_center (i : Fin 2) (r : Radius i) : basePoint i ∈ baseDisc i r :=
  mem_baseDisc i r (point_mem_disc i r)

theorem continuous_baseCoe : Continuous fun z : ℍ => (baseMk z : CompactBase) :=
  OnePoint.continuous_coe.comp continuous_baseMk

theorem radius_cofinal (i : Fin 2) (O : Opens CompactBase) (hp : basePoint i ∈ O) :
    ∃ r : Radius i, baseDisc i r ≤ O := by
  let W : Opens ℍ := ⟨(fun z : ℍ => (baseMk z : CompactBase)) ⁻¹' (O : Set CompactBase),
    O.isOpen.preimage continuous_baseCoe⟩
  obtain ⟨U, hpU, hUW, hprec⟩ :=
    StabilizerNeighborhood.preciselyInvariant_exists Γ ℍ (point i) W hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.isOpen (point i) hpU
  refine ⟨⟨ε, hε, fun g hg => ?_⟩, ?_⟩
  · exact (hprec g hg).mono (Set.image_mono hball) hball
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hUW (hball hz)

/-! ## The chart of the total space over a precisely invariant disc -/

theorem factor_smul_mem_disc (i : Fin 2) (r : Radius i) (c : Multiplicative (ZMod (order i)))
    {z : ℍ} (hz : z ∈ disc i r) : factor i c • z ∈ disc i r := by
  rw [mem_disc_iff] at hz ⊢
  have hfix : factor i c • point i = point i := factor_mem_stabilizer i c
  calc dist (factor i c • z) (point i) = dist (factor i c • z) (factor i c • point i) := by rw [hfix]
    _ = dist z (point i) := (action_isometry (factor i c)).dist_eq z (point i)
    _ < r.val := hz

instance discAction (i : Fin 2) (r : Radius i) : MulAction (Multiplicative (ZMod (order i))) (disc i r) where
  smul c z := ⟨factor i c • z.val, factor_smul_mem_disc i r c z.property⟩
  one_smul z := Subtype.ext (by
    show factor i 1 • z.val = z.val
    rw [map_one, one_smul])
  mul_smul c d z := Subtype.ext (by
    show factor i (c * d) • z.val = factor i c • factor i d • z.val
    rw [map_mul, mul_smul])

theorem discAction_val (i : Fin 2) (r : Radius i) (c : Multiplicative (ZMod (order i))) (z : disc i r) :
    (c • z : disc i r).val = factor i c • z.val :=
  rfl

instance discContinuous (i : Fin 2) (r : Radius i) : ContinuousConstSMul (Multiplicative (ZMod (order i))) (disc i r) :=
  ⟨fun c => continuous_induced_rng.2 ((continuous_const_smul (factor i c)).comp continuous_subtype_val)⟩

abbrev ChartSource (i : Fin 2) (r : Radius i) : Type :=
  MulAction.orbitRel.Quotient (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)

abbrev Neighborhood (ℓ : ℤ) (i : Fin 2) (r : Radius i) : Type :=
  toricProjection ℓ ⁻¹' (baseDisc i r : Set CompactBase)

/-- The quotient map of the chart source. -/
abbrev sourceMk (i : Fin 2) (r : Radius i) : disc i r × Torus 4 → ChartSource i r :=
  Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4))

/-- Two points of `ℍ × T⁴` with the same image in the closed family differ by an element of `Γ`
acting diagonally. -/
theorem exists_of_closedLocalTriv_eq (ℓ : ℤ) (U : Set ℍ) {p q : U × Torus 4}
    (h : closedLocalTriv ℓ U p = closedLocalTriv ℓ U q) :
    ∃ g : Γ, g • q.1.1 = p.1.1 ∧ paperData.torusAction g q.2 = p.2 := by
  obtain ⟨u, s⟩ := p
  obtain ⟨v, t⟩ := q
  obtain ⟨x, rfl⟩ := toTorus_surjective s
  obtain ⟨y, rfl⟩ := toTorus_surjective t
  have h' : localTriv U (u, toTorus x) = localTriv U (v, toTorus y) :=
    (toricCuspCap.inclusion_isOpenEmbedding ℓ).injective h
  rw [localTriv_toTorus, localTriv_toTorus] at h'
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact h')
  obtain ⟨g, c, hl⟩ := paperData.deckGroup_le_affineLift e.2
  rw [LatticeData.deckGroup_smul_def, hl.1] at he
  refine ⟨g, congrArg Prod.fst he, ?_⟩
  have h2 : (paperData.linRepReal g).mulVec y + c = x := congrArg Prod.snd he
  rw [← hl.2, h2]

theorem closedLocalTriv_disc_smul (ℓ : ℤ) (i : Fin 2) (r : Radius i)
    (c : Multiplicative (ZMod (order i))) (p : disc i r × Torus 4) :
    closedLocalTriv ℓ (disc i r) (c • p) = closedLocalTriv ℓ (disc i r) p := by
  rw [closedLocalTriv_eq_fibreAt, closedLocalTriv_eq_fibreAt]
  change fibreAt ℓ (factor i c • p.1.val) (cyclicAction i c p.2) = fibreAt ℓ p.1.val p.2
  rw [← torusAction_factor, fibreAt_smul]

/-- The chart map `(D × T⁴)/C → X_ℓ`, `[(z, x)] ↦ [(z, x)]`. -/
def chartMap (ℓ : ℤ) (i : Fin 2) (r : Radius i) : ChartSource i r → ToricClosed ℓ :=
  Quotient.lift (closedLocalTriv ℓ (disc i r)) (by
    intro p q hpq
    obtain ⟨c, hc⟩ := MulAction.orbitRel_apply.mp hpq
    rw [← hc, closedLocalTriv_disc_smul])

theorem chartMap_mk (ℓ : ℤ) (i : Fin 2) (r : Radius i) (p : disc i r × Torus 4) :
    chartMap ℓ i r (sourceMk i r p) = closedLocalTriv ℓ (disc i r) p :=
  rfl

theorem chartMap_continuous (ℓ : ℤ) (i : Fin 2) (r : Radius i) : Continuous (chartMap ℓ i r) :=
  continuous_quot_lift _ (continuous_closedLocalTriv ℓ _)

/-- An element moving a point of the disc into the disc fixes `pᵢ`. -/
theorem mem_stabilizer_of_smul_mem_disc (i : Fin 2) (r : Radius i) {g : Γ} {z : ℍ}
    (hz : z ∈ disc i r) (hgz : g • z ∈ disc i r) : g ∈ MulAction.stabilizer Γ (point i) := by
  by_contra hg
  exact Set.disjoint_left.mp (r.property.2 g hg) ⟨z, hz, rfl⟩ hgz

theorem chartMap_injective (ℓ : ℤ) (i : Fin 2) (r : Radius i) : Function.Injective (chartMap ℓ i r) := by
  intro a b hab
  induction a using Quotient.inductionOn' with
  | h p =>
  induction b using Quotient.inductionOn' with
  | h q =>
  obtain ⟨g, hg1, hg2⟩ := exists_of_closedLocalTriv_eq ℓ _ hab
  have hgs : g ∈ MulAction.stabilizer Γ (point i) :=
    mem_stabilizer_of_smul_mem_disc i r q.1.property (hg1 ▸ p.1.property)
  obtain ⟨c, hc⟩ := factor_surjective_stabilizer i ⟨g, hgs⟩
  apply Quotient.sound
  refine MulAction.orbitRel_apply.mpr ⟨c, Prod.ext (Subtype.ext ?_) ?_⟩
  · change factor i c • q.1.val = p.1.val
    rw [hc]; exact hg1
  · change cyclicAction i c q.2 = p.2
    rw [← torusAction_factor, hc]; exact hg2

theorem chartMap_isOpenMap (ℓ : ℤ) (i : Fin 2) (r : Radius i) : IsOpenMap (chartMap ℓ i r) := by
  intro W hW
  have : chartMap ℓ i r '' W = closedLocalTriv ℓ (disc i r) '' (sourceMk i r ⁻¹' W) := by
    conv_lhs => rw [← Set.image_preimage_eq W (Quotient.mk_surjective (s := MulAction.orbitRel
      (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)))]
    rw [← Set.image_comp]
    rfl
  rw [this]
  exact ((toricCuspCap.inclusion_isOpenEmbedding ℓ).isOpenMap.comp
    (isOpenMap_localTriv _ (disc i r).isOpen)) _ (hW.preimage continuous_quotient_mk')

theorem chartMap_range (ℓ : ℤ) (i : Fin 2) (r : Radius i) :
    Set.range (chartMap ℓ i r) = toricProjection ℓ ⁻¹' (baseDisc i r : Set CompactBase) := by
  change Set.range (chartMap ℓ i r) = toricProjection ℓ ⁻¹' ((↑) '' (baseMk '' (disc i r : Set ℍ)))
  rw [← range_closedLocalTriv]
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn' with
    | h p => exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨sourceMk i r p, rfl⟩

theorem chartMap_isOpenEmbedding (ℓ : ℤ) (i : Fin 2) (r : Radius i) :
    Topology.IsOpenEmbedding (chartMap ℓ i r) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (chartMap_continuous ℓ i r)
    (chartMap_injective ℓ i r) (chartMap_isOpenMap ℓ i r)

/-- The chart `(D × T⁴)/C ≃ f_ℓ⁻¹(j(D))` of the closed family over a precisely invariant disc. -/
def chart (ℓ : ℤ) (i : Fin 2) (r : Radius i) : ChartSource i r ≃ₜ Neighborhood ℓ i r :=
  (chartMap_isOpenEmbedding ℓ i r).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (chartMap_range ℓ i r))

theorem chart_val (ℓ : ℤ) (i : Fin 2) (r : Radius i) (a : ChartSource i r) :
    (chart ℓ i r a).val = chartMap ℓ i r a :=
  rfl

theorem chart_mk (ℓ : ℤ) (i : Fin 2) (r : Radius i) (z : disc i r) (x : Torus 4) :
    (chart ℓ i r (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)) (z,x))).val =
      Center.Native.fibreAt ℓ z.val x :=
  closedLocalTriv_eq_fibreAt ℓ (z, x)

theorem chart_projection (ℓ : ℤ) (i : Fin 2) (r : Radius i) (z : disc i r) (x : Torus 4) :
    toricProjection ℓ (chart ℓ i r (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)) (z,x))).val =
      (baseMk z.val : CompactBase) :=
  rfl

/-! ## The central fibre -/

abbrev Fibre (ℓ : ℤ) (i : Fin 2) : Type :=
  toricProjection ℓ ⁻¹' {basePoint i}

/-- The central slice `({pᵢ} × T⁴)/C` of the chart source. -/
def centralSubset (i : Fin 2) (r : Radius i) : Set (ChartSource i r) :=
  Set.range (fun x : Torus 4 => Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)) (⟨point i,Metric.mem_ball_self r.property.1⟩,x))

/-- A point of `ℍ` in the disc over the base point is a stabiliser translate of `pᵢ`. -/
theorem exists_factor_smul_of_baseMk_eq (i : Fin 2) (r : Radius i) {z : ℍ} (hz : z ∈ disc i r)
    (h : (baseMk z : CompactBase) = basePoint i) :
    ∃ c : Multiplicative (ZMod (order i)), factor i c • point i = z := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (OnePoint.coe_injective h))
  have hg' : g • point i = z := hg
  have hgs : g ∈ MulAction.stabilizer Γ (point i) :=
    mem_stabilizer_of_smul_mem_disc i r (point_mem_disc i r) (hg' ▸ hz)
  obtain ⟨c, hc⟩ := factor_surjective_stabilizer i ⟨g, hgs⟩
  exact ⟨c, by rw [hc]; exact hg'⟩

theorem mem_centralSubset_of_chart_mem (ℓ : ℤ) (i : Fin 2) (r : Radius i) (a : ChartSource i r)
    (ha : (chart ℓ i r a).val ∈ toricProjection ℓ ⁻¹' {basePoint i}) : a ∈ centralSubset i r := by
  induction a using Quotient.inductionOn' with
  | h p =>
  obtain ⟨z, x⟩ := p
  have h : (baseMk z.val : CompactBase) = basePoint i := ha
  obtain ⟨c, hc⟩ := exists_factor_smul_of_baseMk_eq i r z.property h
  refine ⟨c⁻¹ • x, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨c⁻¹, Prod.ext (Subtype.ext ?_) rfl⟩)⟩
  show factor i c⁻¹ • z.val = point i
  rw [map_inv, inv_smul_eq_iff, hc]

theorem chart_centralSubset_mem (ℓ : ℤ) (i : Fin 2) (r : Radius i) (a : centralSubset i r) :
    (chart ℓ i r a.val).val ∈ toricProjection ℓ ⁻¹' {basePoint i} := by
  obtain ⟨a, x, rfl⟩ := a
  exact rfl

/-- The chart restricted to the central slice is a homeomorphism onto the central fibre. -/
def centralFibreHomeo (ℓ : ℤ) (i : Fin 2) (r : Radius i) : centralSubset i r ≃ₜ Fibre ℓ i where
  toFun a := ⟨(chart ℓ i r a.val).val, chart_centralSubset_mem ℓ i r a⟩
  invFun w := ⟨(chart ℓ i r).symm ⟨w.val, by
      show toricProjection ℓ w.val ∈ baseDisc i r
      rw [show toricProjection ℓ w.val = basePoint i from w.property]
      exact baseDisc_center i r⟩,
    mem_centralSubset_of_chart_mem ℓ i r _ (by
      show toricProjection ℓ (chart ℓ i r ((chart ℓ i r).symm ⟨w.val, _⟩)).val = basePoint i
      rw [Homeomorph.apply_symm_apply]
      exact w.property)⟩
  left_inv a := Subtype.ext (by
    show (chart ℓ i r).symm ⟨(chart ℓ i r a.val).val, _⟩ = a.val
    exact (chart ℓ i r).symm_apply_apply a.val)
  right_inv w := Subtype.ext (by
    show (chart ℓ i r ((chart ℓ i r).symm ⟨w.val, _⟩)).val = w.val
    rw [Homeomorph.apply_symm_apply])
  continuous_toFun :=
    (continuous_subtype_val.comp ((chart ℓ i r).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    ((chart ℓ i r).symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

theorem centralFibreHomeo_val (ℓ : ℤ) (i : Fin 2) (r : Radius i) (x : centralSubset i r) : (centralFibreHomeo ℓ i r x).val = (chart ℓ i r x.val).val :=
  rfl

/-! ## The fibre over the cone point as the quotient of the torus -/

theorem fibreAt_point_mem_fibre (ℓ : ℤ) (i : Fin 2) (x : Torus 4) :
    Center.Native.fibreAt ℓ (point i) x ∈ toricProjection ℓ ⁻¹' {basePoint i} :=
  rfl

theorem fibreAt_point_cyclicAction (ℓ : ℤ) (i : Fin 2) (c : Multiplicative (ZMod (order i))) (x : Torus 4) :
    Center.Native.fibreAt ℓ (point i) (cyclicAction i c x) = Center.Native.fibreAt ℓ (point i) x := by
  have h : factor i c • point i = point i := factor_mem_stabilizer i c
  rw [← torusAction_factor]
  calc Center.Native.fibreAt ℓ (point i) (paperData.torusAction (factor i c) x)
      = Center.Native.fibreAt ℓ (factor i c • point i) (paperData.torusAction (factor i c) x) := by
        rw [h]
    _ = Center.Native.fibreAt ℓ (point i) x := fibreAt_smul ℓ _ _ _

/-- The map `Sᵢ → F_{ℓ,i}`, `[x] ↦ [(pᵢ, x)]`. -/
def fibreMap (ℓ : ℤ) (i : Fin 2) : Space i → Fibre ℓ i :=
  Quotient.lift (fun x : Torus 4 => (⟨Center.Native.fibreAt ℓ (point i) x, fibreAt_point_mem_fibre ℓ i x⟩ : Fibre ℓ i))
    (by
      intro x y hxy
      obtain ⟨c, hc⟩ := MulAction.orbitRel_apply.mp hxy
      apply Subtype.ext
      show Center.Native.fibreAt ℓ (point i) x = Center.Native.fibreAt ℓ (point i) y
      rw [← hc]
      exact fibreAt_point_cyclicAction ℓ i c y)

theorem fibreMap_orbit (ℓ : ℤ) (i : Fin 2) (x : Torus 4) :
    (fibreMap ℓ i (orbitMap i x)).val = Center.Native.fibreAt ℓ (point i) x :=
  rfl

theorem fibreMap_continuous (ℓ : ℤ) (i : Fin 2) : Continuous (fibreMap ℓ i) :=
  continuous_quot_lift _ ((continuous_fibreAt ℓ (point i)).subtype_mk _)

theorem fibreMap_injective (ℓ : ℤ) (i : Fin 2) : Function.Injective (fibreMap ℓ i) := by
  intro a b hab
  induction a using Quotient.inductionOn' with
  | h x =>
  induction b using Quotient.inductionOn' with
  | h y =>
  have h : closedLocalTriv ℓ Set.univ (⟨point i, Set.mem_univ _⟩, x) =
      closedLocalTriv ℓ Set.univ (⟨point i, Set.mem_univ _⟩, y) := by
    rw [closedLocalTriv_eq_fibreAt, closedLocalTriv_eq_fibreAt]
    exact congrArg Subtype.val hab
  obtain ⟨g, hg1, hg2⟩ := exists_of_closedLocalTriv_eq ℓ _ h
  have hgs : g ∈ MulAction.stabilizer Γ (point i) := hg1
  obtain ⟨c, hc⟩ := factor_surjective_stabilizer i ⟨g, hgs⟩
  apply Quotient.sound
  refine MulAction.orbitRel_apply.mpr ⟨c, ?_⟩
  change cyclicAction i c y = x
  rw [← torusAction_factor, hc]
  exact hg2

theorem fibreMap_surjective (ℓ : ℤ) (i : Fin 2) : Function.Surjective (fibreMap ℓ i) := by
  intro w
  have hw : w.val ∈ Set.range (closedLocalTriv ℓ Set.univ) := by
    rw [range_closedLocalTriv]
    exact ⟨baseMk (point i), ⟨point i, Set.mem_univ _, rfl⟩, w.property.symm⟩
  obtain ⟨⟨u, x⟩, hux⟩ := hw
  have hb : (baseMk u.val : CompactBase) = basePoint i := by
    rw [← w.property, ← hux]
    rfl
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact (OnePoint.coe_injective hb))
  have hg' : g • point i = u.val := hg
  refine ⟨orbitMap i (paperData.torusAction g⁻¹ x), Subtype.ext ?_⟩
  rw [fibreMap_orbit, ← hux, closedLocalTriv_eq_fibreAt]
  show Center.Native.fibreAt ℓ (point i) (paperData.torusAction g⁻¹ x) = Center.Native.fibreAt ℓ u.val x
  rw [← hg', ← fibreAt_smul ℓ g (point i) (paperData.torusAction g⁻¹ x)]
  congr 1
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- The fibre over the cone point is the quotient `Sᵢ = T⁴/Cᵢ`. -/
def fibreHomeo (ℓ : ℤ) (i : Fin 2) : Space i ≃ₜ Fibre ℓ i :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fibreMap ℓ i) ⟨fibreMap_injective ℓ i, fibreMap_surjective ℓ i⟩)
    (fibreMap_continuous ℓ i)

theorem fibreHomeo_orbit (ℓ : ℤ) (i : Fin 2) (x : Torus 4) :
    (fibreHomeo ℓ i (orbitMap i x)).val = Center.Native.fibreAt ℓ (point i) x :=
  rfl

/-! ## The central square -/

def fibreInclusion (ℓ : ℤ) (i : Fin 2) (r : Radius i) : C(Fibre ℓ i, Neighborhood ℓ i r) :=
  ⟨fun x => ⟨x.val,by change toricProjection ℓ x.val ∈ baseDisc i r; rw [show toricProjection ℓ x.val = basePoint i from x.property]; exact baseDisc_center i r⟩,by fun_prop⟩

def centralInclusion (i : Fin 2) (r : Radius i) : C(Space i,ChartSource i r) :=
  ⟨Quotient.map' (fun x : Torus 4 => ((⟨point i, Metric.mem_ball_self r.property.1⟩ : disc i r), x))
    (by
      intro x y hxy
      obtain ⟨c, hc⟩ := MulAction.orbitRel_apply.mp hxy
      refine MulAction.orbitRel_apply.mpr ⟨c, Prod.ext (Subtype.ext ?_) hc⟩
      exact factor_mem_stabilizer i c),
   (Continuous.prodMk continuous_const continuous_id).quotient_map' _⟩

theorem centralInclusion_mk (i : Fin 2) (r : Radius i) (x : Torus 4) :
    centralInclusion i r (orbitMap i x) = Quotient.mk
      (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4))
      (⟨point i, Metric.mem_ball_self r.property.1⟩,x) :=
  rfl

theorem central_square (ℓ : ℤ) (i : Fin 2) (r : Radius i) :
    (chart ℓ i r : C(ChartSource i r,Neighborhood ℓ i r)).comp (centralInclusion i r) =
      (fibreInclusion ℓ i r).comp (fibreHomeo ℓ i : C(Space i,Fibre ℓ i)) := by
  apply ContinuousMap.ext
  intro a
  induction a using Quotient.inductionOn' with
  | h x =>
  apply Subtype.ext
  show (chart ℓ i r (centralInclusion i r (orbitMap i x))).val = (fibreHomeo ℓ i (orbitMap i x)).val
  rw [centralInclusion_mk, chart_mk, fibreHomeo_orbit]

/-! ## Shrinking -/

theorem disc_mono (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) : disc i s ≤ disc i r :=
  fun _ hz => lt_of_lt_of_le hz h

theorem baseDisc_mono (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) : baseDisc i s ≤ baseDisc i r :=
  Set.image_mono (Set.image_mono (disc_mono i r s h))

def shrink (ℓ : ℤ) (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) :
    C(Neighborhood ℓ i s, Neighborhood ℓ i r) :=
  ⟨fun x => ⟨x.val,baseDisc_mono i r s h x.property⟩,by fun_prop⟩

def chartShrink (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) : C(ChartSource i s,ChartSource i r) :=
  ⟨Quotient.map' (fun p : disc i s × Torus 4 => ((⟨p.1.val, lt_of_lt_of_le p.1.property h⟩ : disc i r), p.2))
    (by
      intro p q hpq
      obtain ⟨c, hc⟩ := MulAction.orbitRel_apply.mp hpq
      have h1 : factor i c • q.1.val = p.1.val := congrArg (fun p : disc i s × Torus 4 => p.1.val) hc
      have h2 : c • q.2 = p.2 := congrArg Prod.snd hc
      exact MulAction.orbitRel_apply.mpr ⟨c, Prod.ext (Subtype.ext h1) h2⟩),
   ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk continuous_snd).quotient_map' _⟩

theorem chartShrink_mk (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) (z : disc i s) (x : Torus 4) :
    chartShrink i r s h (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i s) × Torus 4)) (z,x)) =
      Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4))
        (⟨z.val,lt_of_lt_of_le z.property h⟩,x) :=
  rfl

theorem shrinking_square (ℓ : ℤ) (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) :
    (chart ℓ i r : C(ChartSource i r,Neighborhood ℓ i r)).comp (chartShrink i r s h) =
      (shrink ℓ i r s h).comp (chart ℓ i s : C(ChartSource i s,Neighborhood ℓ i s)) := by
  apply ContinuousMap.ext
  intro a
  induction a using Quotient.inductionOn' with
  | h p =>
  obtain ⟨z, x⟩ := p
  apply Subtype.ext
  show (chart ℓ i r (chartShrink i r s h (sourceMk i s (z, x)))).val = (chart ℓ i s (sourceMk i s (z, x))).val
  rw [chartShrink_mk, chart_mk, chart_mk]

/-! ## The punctured disc is regular -/

theorem gen_pow_smul_eq_self (i : Fin 2) (j : ℕ) (hj0 : 0 < j) (hj : j < order i) {z : ℍ}
    (hz : gen i ^ j • z = z) : z = point i := by
  apply UpperHalfPlane.ext
  match i, j with
  | 0, 1 =>
    rw [point_zero_coe]
    exact eq_of_a₁_smul_eq (by simpa [gen] using hz)
  | 0, 2 =>
    rw [point_zero_coe]
    apply eq_of_a₁_smul_eq
    simp only [gen, Fin.isValue, ↓reduceIte] at hz
    have : a₁ • a₁ ^ 2 • z = a₁ • z := congrArg (fun w : ℍ => a₁ • w) hz
    rw [smul_smul, ← pow_succ', a₁_pow_three, one_smul] at this
    exact this.symm
  | 1, 1 =>
    rw [point_one_coe]
    exact eq_of_a₂_smul_eq (by simpa [gen] using hz)
  | 1, 2 =>
    rw [point_one_coe]
    exact eq_of_a₂_sq_smul_eq (by simpa [gen] using hz)
  | 1, 3 =>
    rw [point_one_coe]
    apply eq_of_a₂_smul_eq
    simp only [gen, Fin.isValue, one_ne_zero, ↓reduceIte] at hz
    have : a₂ • a₂ ^ 3 • z = a₂ • z := congrArg (fun w : ℍ => a₂ • w) hz
    rw [smul_smul, ← pow_succ', a₂_pow_four, one_smul] at this
    exact this.symm
  | 0, j + 3 => exact absurd hj (by simp [order])
  | 1, j + 4 => exact absurd hj (by simp [order])

theorem punctured_regular (i : Fin 2) (r : Radius i) (z : disc i r) (hz : z.val ≠ point i) : z.val ∈ regularLocus := by
  intro g hg
  have hgs : g ∈ MulAction.stabilizer Γ (point i) :=
    mem_stabilizer_of_smul_mem_disc i r z.property (by rw [hg]; exact z.property)
  obtain ⟨j, rfl⟩ := exists_pow_of_mem_stabilizer i hgs
  rw [pow_eq_pow_mod j (gen_pow_order i)]
  rcases Nat.eq_zero_or_pos (j % order i) with h0 | h0
  · rw [h0, pow_zero]
  · exfalso
    apply hz
    rw [pow_eq_pow_mod j (gen_pow_order i)] at hg
    exact gen_pow_smul_eq_self i _ h0 (Nat.mod_lt _ (order_pos i)) hg

/-! ## The retraction onto the central fibre -/

/-- The retraction `f_ℓ⁻¹(j(D)) → F_{ℓ,i}`, `[(z, x)] ↦ [x]`, through the chart. -/
def retraction (ℓ : ℤ) (i : Fin 2) (r : Radius i) : C(Neighborhood ℓ i r,Fibre ℓ i) :=
  (fibreHomeo ℓ i : C(Space i, Fibre ℓ i)).comp
    ((EquivariantQuotientGeometry.retraction (Multiplicative (ZMod (order i))) (U := disc i r)
      (F := Torus 4)).comp ((chart ℓ i r).symm : C(Neighborhood ℓ i r, ChartSource i r)))

theorem retraction_chart (ℓ : ℤ) (i : Fin 2) (r : Radius i) (z : disc i r) (x : Torus 4) :
    retraction ℓ i r (chart ℓ i r (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)) (z,x))) =
      fibreHomeo ℓ i (orbitMap i x) := by
  show fibreHomeo ℓ i (EquivariantQuotientGeometry.retraction _ ((chart ℓ i r).symm (chart ℓ i r _))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem retraction_shrink (ℓ : ℤ) (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val) :
    (retraction ℓ i r).comp (shrink ℓ i r s h) = retraction ℓ i s := by
  apply ContinuousMap.ext
  intro w
  obtain ⟨a, rfl⟩ := (chart ℓ i s).surjective w
  induction a using Quotient.inductionOn' with
  | h p =>
  obtain ⟨z, x⟩ := p
  have hs : shrink ℓ i r s h (chart ℓ i s (sourceMk i s (z, x))) =
      chart ℓ i r (chartShrink i r s h (sourceMk i s (z, x))) :=
    (congrArg (fun f : C(ChartSource i s, Neighborhood ℓ i r) => f (sourceMk i s (z, x)))
      (shrinking_square ℓ i r s h)).symm
  show retraction ℓ i r (shrink ℓ i r s h (chart ℓ i s (sourceMk i s (z, x)))) = _
  rw [hs, chartShrink_mk, retraction_chart, retraction_chart]

/-! ## Charts, separation, countability, metrizability, local contractibility -/

/-- The torus `T⁴` with its atlas transported from `ℝ⁴`. -/
instance torusAtlas' : ChartedSpace (Fin 4 → ℝ) (Torus 4) :=
  EquivariantQuotientGeometry.unitTorusAtlas 4

/-- `ℝ⁶ ≃ ℂ × ℝ⁴` as real vector spaces. -/
def modelLinearEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] ℂ × (Fin 4 → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv (m := 2) (n := 4)) :
      (Fin (2 + 4) → ℝ) ≃ₗ[ℝ] (Fin 2 ⊕ Fin 4 → ℝ)).trans
    ((LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 4) ℝ ℝ).trans
      (LinearEquiv.prodCongr Complex.basisOneI.equivFun.symm (LinearEquiv.refl ℝ (Fin 4 → ℝ))))

/-- `ℝ⁶ ≃ ℂ × ℝ⁴`. -/
def modelEquiv : (Fin 6 → ℝ) ≃ₜ ModelProd ℂ (Fin 4 → ℝ) :=
  modelLinearEquiv.toContinuousLinearEquiv.toHomeomorph

instance modelProdAtlas : ChartedSpace (Fin 6 → ℝ) (ModelProd ℂ (Fin 4 → ℝ)) :=
  modelEquiv.chartedSpace

/-- The product `D × T⁴` is charted on `ℝ⁶`. -/
instance sourceAtlas (i : Fin 2) (r : Radius i) : ChartedSpace (Fin 6 → ℝ) (disc i r × Torus 4) :=
  ChartedSpace.comp (Fin 6 → ℝ) (ModelProd ℂ (Fin 4 → ℝ)) (disc i r × Torus 4)

theorem source_free (i : Fin 2) (r : Radius i) (c : Multiplicative (ZMod (order i)))
    (p : disc i r × Torus 4) (h : c • p = p) : c = 1 :=
  cyclicAction_free i c p.2 (congrArg Prod.snd h)

/-- The chart source `(D × T⁴)/C` is charted on `ℝ⁶`. -/
instance chartSourceAtlas (i : Fin 2) (r : Radius i) : ChartedSpace (Fin 6 → ℝ) (ChartSource i r) :=
  EquivariantQuotientGeometry.quotientAtlas _ (E := Fin 6 → ℝ) (source_free i r)

instance neighborhoodAtlas (ℓ : ℤ) (i : Fin 2) (r : Radius i) : ChartedSpace (Fin 6 → ℝ) (Neighborhood ℓ i r) :=
  (chart ℓ i r).chartedSpace

instance fibreAtlas (ℓ : ℤ) (i : Fin 2) : ChartedSpace (Fin 4 → ℝ) (Fibre ℓ i) :=
  (fibreHomeo ℓ i).chartedSpace

instance neighborhood_t2 (ℓ : ℤ) (i : Fin 2) (r : Radius i) : T2Space (Neighborhood ℓ i r) :=
  inferInstance

instance fibre_t2 (ℓ : ℤ) (i : Fin 2) : T2Space (Fibre ℓ i) :=
  inferInstance

instance chartSource_secondCountable (i : Fin 2) (r : Radius i) : SecondCountableTopology (ChartSource i r) :=
  Quotient.secondCountableTopology isOpenMap_quotient_mk'_mul

instance neighborhood_secondCountable (ℓ : ℤ) (i : Fin 2) (r : Radius i) : SecondCountableTopology (Neighborhood ℓ i r) :=
  (chart ℓ i r).symm.secondCountableTopology

instance fibre_secondCountable (ℓ : ℤ) (i : Fin 2) : SecondCountableTopology (Fibre ℓ i) :=
  (fibreHomeo ℓ i).symm.secondCountableTopology

/-- A metric inducing the topology makes a space metrizable. -/
theorem metrizableSpace_of_metricSpace {X : Type*} [t : TopologicalSpace X] (m : MetricSpace X)
    (hm : m.toUniformSpace.toTopologicalSpace = t) : MetrizableSpace X := by
  subst hm
  infer_instance

instance chartSource_metrizable (i : Fin 2) (r : Radius i) : MetrizableSpace (ChartSource i r) :=
  metrizableSpace_of_metricSpace
    (EquivariantQuotientGeometry.orbitMetric (Multiplicative (ZMod (order i))) (M := disc i r × Torus 4))
    (EquivariantQuotientGeometry.orbitMetric_topology _)

instance space_metrizable (i : Fin 2) : MetrizableSpace (Space i) :=
  metrizableSpace_of_metricSpace
    (EquivariantQuotientGeometry.orbitMetric (Multiplicative (ZMod (order i))) (M := Torus 4))
    (EquivariantQuotientGeometry.orbitMetric_topology _)

instance neighborhood_metrizable (ℓ : ℤ) (i : Fin 2) (r : Radius i) : MetrizableSpace (Neighborhood ℓ i r) :=
  (chart ℓ i r).symm.isEmbedding.metrizableSpace

instance fibre_metrizable (ℓ : ℤ) (i : Fin 2) : MetrizableSpace (Fibre ℓ i) :=
  (fibreHomeo ℓ i).symm.isEmbedding.metrizableSpace

theorem source_locallyContractible (i : Fin 2) (r : Radius i) :
    LocallyContractibleSpace (disc i r × Torus 4) := by
  have := normedSpaceStronglyLocallyContractible (Fin 6 → ℝ)
  have := chartedSpaceStronglyLocallyContractible (Fin 6 → ℝ) (disc i r × Torus 4)
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem torus_locallyContractible : LocallyContractibleSpace (Torus 4) := by
  have := normedSpaceStronglyLocallyContractible (Fin 4 → ℝ)
  have := chartedSpaceStronglyLocallyContractible (Fin 4 → ℝ) (Torus 4)
  exact StronglyLocallyContractibleSpace.locallyContractible

theorem chartSource_locallyContractible (i : Fin 2) (r : Radius i) :
    LocallyContractibleSpace (ChartSource i r) :=
  EquivariantQuotientGeometry.quotient_locallyContractible _ (source_locallyContractible i r)
    (source_free i r)

theorem space_locallyContractible (i : Fin 2) : LocallyContractibleSpace (Space i) :=
  EquivariantQuotientGeometry.quotient_locallyContractible _ torus_locallyContractible
    (cyclicAction_free i)

/-- Local contractibility is transported along a homeomorphism. -/
theorem locallyContractible_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hY : LocallyContractibleSpace Y) : LocallyContractibleSpace X :=
  LocallyContractibleSpace.of_retract hY (e : C(X, Y)) (e.symm : C(Y, X))
    (ContinuousMap.ext fun x => e.symm_apply_apply x)

theorem neighborhood_locallyContractible (ℓ : ℤ) (i : Fin 2) (r : Radius i) : LocallyContractibleSpace (Neighborhood ℓ i r) :=
  locallyContractible_of_homeomorph (chart ℓ i r).symm (chartSource_locallyContractible i r)

theorem fibre_locallyContractible (ℓ : ℤ) (i : Fin 2) : LocallyContractibleSpace (Fibre ℓ i) :=
  locallyContractible_of_homeomorph (fibreHomeo ℓ i).symm (space_locallyContractible i)

/-- The fibre homeomorphism `Sᵢ ≃ F_{ℓ,i}` used in cohomology. -/
abbrev canonicalFibreHomeo (ℓ : ℤ) (i : Fin 2) : Space i ≃ₜ Fibre ℓ i :=
  fibreHomeo ℓ i

/-! ## The strong deformation retraction of the tube onto the central fibre -/

/-- The elliptic generator of `SL(2, ℝ)` at the point `pᵢ`. -/
def ell (i : Fin 2) : SL(2, ℝ) := if i = 0 then ell₁ else ell₂

theorem gen_pow_smul (i : Fin 2) (k : ℕ) (z : ℍ) : gen i ^ k • z = ell i ^ k • z := by
  match i with
  | 0 => simp only [gen, ell, Fin.isValue, ↓reduceIte]; exact a₁_pow_smul k z
  | 1 => simp only [gen, ell, Fin.isValue, one_ne_zero, ↓reduceIte]; exact a₂_pow_smul k z

theorem factor_smul_eq (i : Fin 2) (c : Multiplicative (ZMod (order i))) (z : ℍ) :
    factor i c • z = ell i ^ (c.toAdd.val) • z := by
  rw [factor_apply, gen_pow_smul]

theorem ell_pow_smul_point (i : Fin 2) (c : Multiplicative (ZMod (order i))) :
    ell i ^ (c.toAdd.val) • point i = point i := by
  rw [← factor_smul_eq]
  exact factor_mem_stabilizer i c

/-- The radial contraction of the disc about `pᵢ`. -/
def discContraction (i : Fin 2) (r : Radius i) : C(unitInterval × disc i r, disc i r) :=
  ⟨fun p => ⟨StabilizerNeighborhood.radialContraction (point i) (p.1, p.2.val),
      StabilizerNeighborhood.radial_shrinks (point i) r.val p.1 p.2.val p.2.property⟩,
    ((StabilizerNeighborhood.radialContraction (point i)).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem discContraction_val (i : Fin 2) (r : Radius i) (t : unitInterval) (z : disc i r) :
    (discContraction i r (t, z)).val = StabilizerNeighborhood.radialContraction (point i) (t, z.val) :=
  rfl

theorem discContraction_equivariant (i : Fin 2) (r : Radius i) (c : Multiplicative (ZMod (order i)))
    (t : unitInterval) (z : disc i r) :
    discContraction i r (t, c • z) = c • discContraction i r (t, z) := by
  apply Subtype.ext
  rw [discContraction_val, discAction_val, discAction_val, discContraction_val, factor_smul_eq,
    factor_smul_eq]
  exact StabilizerNeighborhood.radialContraction_sl_smul (point i) _ (ell_pow_smul_point i c) t z.val

theorem discContraction_zero (i : Fin 2) (r : Radius i) (z : disc i r) : discContraction i r (0, z) = z :=
  Subtype.ext (StabilizerNeighborhood.radial_zero (point i) z.val)

/-- The centre of the disc as a point of the disc. -/
abbrev discCenter (i : Fin 2) (r : Radius i) : disc i r := ⟨point i, point_mem_disc i r⟩

theorem discCenter_fixed (i : Fin 2) (r : Radius i) (c : Multiplicative (ZMod (order i))) :
    c • discCenter i r = discCenter i r :=
  Subtype.ext (factor_mem_stabilizer i c)

theorem discContraction_one (i : Fin 2) (r : Radius i) (z : disc i r) :
    discContraction i r (1, z) = discCenter i r :=
  Subtype.ext (StabilizerNeighborhood.radial_one (point i) z.val)

theorem discContraction_center (i : Fin 2) (r : Radius i) (t : unitInterval) :
    discContraction i r (t, discCenter i r) = discCenter i r :=
  Subtype.ext (StabilizerNeighborhood.radial_center (point i) t)

/-- The descended contraction of the chart source. -/
def sourceContraction (i : Fin 2) (r : Radius i) : C(unitInterval × ChartSource i r, ChartSource i r) :=
  EquivariantQuotientGeometry.quotientHomotopy (Multiplicative (ZMod (order i))) (F := Torus 4)
    (discContraction i r) (discContraction_equivariant i r)

def contraction (ℓ : ℤ) (i : Fin 2) (r : Radius i) : C(unitInterval × Neighborhood ℓ i r, Neighborhood ℓ i r) :=
  ⟨fun p => chart ℓ i r (sourceContraction i r (p.1, (chart ℓ i r).symm p.2)),
    (chart ℓ i r).continuous.comp ((sourceContraction i r).continuous.comp
      (continuous_fst.prodMk ((chart ℓ i r).symm.continuous.comp continuous_snd)))⟩

theorem contraction_apply (ℓ : ℤ) (i : Fin 2) (r : Radius i) (s : unitInterval) (x : Neighborhood ℓ i r) :
    contraction ℓ i r (s, x) = chart ℓ i r (sourceContraction i r (s, (chart ℓ i r).symm x)) :=
  rfl

theorem contraction_zero (ℓ : ℤ) (i : Fin 2) (r : Radius i) (x : Neighborhood ℓ i r) : contraction ℓ i r (0,x)=x := by
  rw [contraction_apply]
  unfold sourceContraction
  rw [EquivariantQuotientGeometry.quotientHomotopy_zero _ _ _ (discContraction_zero i r),
    Homeomorph.apply_symm_apply]

theorem chart_inclusion_val (ℓ : ℤ) (i : Fin 2) (r : Radius i) (q : Space i) :
    (chart ℓ i r (EquivariantQuotientGeometry.inclusion (Multiplicative (ZMod (order i))) (F := Torus 4)
      (discCenter i r) (discCenter_fixed i r) q)).val = (fibreHomeo ℓ i q).val := by
  induction q using Quotient.inductionOn' with
  | h y =>
  rw [EquivariantQuotientGeometry.inclusion_mk, chart_mk]
  exact (fibreHomeo_orbit ℓ i y).symm

theorem contraction_one (ℓ : ℤ) (i : Fin 2) (r : Radius i) (x : Neighborhood ℓ i r) :
    contraction ℓ i r (1,x)=fibreInclusion ℓ i r (retraction ℓ i r x) := by
  rw [contraction_apply]
  unfold sourceContraction
  rw [EquivariantQuotientGeometry.quotientHomotopy_one _ (discCenter i r) (discCenter_fixed i r) _ _
    (discContraction_one i r)]
  apply Subtype.ext
  rw [chart_inclusion_val]
  rfl

/-- Every point of the central fibre is the chart image of a central point of the source. -/
theorem exists_central_of_mem_fibre (ℓ : ℤ) (i : Fin 2) (r : Radius i) (x : Fibre ℓ i) :
    ∃ y : Torus 4, fibreInclusion ℓ i r x = chart ℓ i r (sourceMk i r (discCenter i r, y)) := by
  obtain ⟨q, hq⟩ := (fibreHomeo ℓ i).surjective x
  induction q using Quotient.inductionOn' with
  | h y =>
  refine ⟨y, Subtype.ext ?_⟩
  show x.val = (chart ℓ i r (sourceMk i r (discCenter i r, y))).val
  rw [chart_mk, ← hq]
  exact fibreHomeo_orbit ℓ i y

theorem contraction_fixed (ℓ : ℤ) (i : Fin 2) (r : Radius i) (s : unitInterval) (x : Fibre ℓ i) :
    contraction ℓ i r (s,fibreInclusion ℓ i r x)=fibreInclusion ℓ i r x := by
  obtain ⟨y, hy⟩ := exists_central_of_mem_fibre ℓ i r x
  rw [hy, contraction_apply, Homeomorph.symm_apply_apply]
  unfold sourceContraction
  rw [EquivariantQuotientGeometry.quotientHomotopy_mk, discContraction_center]

theorem retraction_inclusion (ℓ : ℤ) (i : Fin 2) (r : Radius i) :
    (retraction ℓ i r).comp (fibreInclusion ℓ i r) = ContinuousMap.id (Fibre ℓ i) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨y, hy⟩ := exists_central_of_mem_fibre ℓ i r x
  show retraction ℓ i r (fibreInclusion ℓ i r x) = x
  rw [hy, retraction_chart]
  apply Subtype.ext
  rw [fibreHomeo_orbit]
  have := congrArg Subtype.val hy
  rw [chart_mk] at this
  exact this.symm

theorem contraction_chart (ℓ : ℤ) (i : Fin 2) (r : Radius i) (s : unitInterval) (z : disc i r) (x : Torus 4) :
    contraction ℓ i r (s,chart ℓ i r (Quotient.mk
      (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4)) (z,x))) =
    chart ℓ i r (Quotient.mk (MulAction.orbitRel (Multiplicative (ZMod (order i))) ((disc i r) × Torus 4))
      (⟨StabilizerNeighborhood.radialContraction (point i) (s,z.val),
        StabilizerNeighborhood.radial_shrinks (point i) r.val s z.val z.property⟩,x)) := by
  rw [contraction_apply, Homeomorph.symm_apply_apply]
  rfl

theorem contraction_shrink (ℓ : ℤ) (i : Fin 2) (r s : Radius i) (h : s.val ≤ r.val)
    (t : unitInterval) (x : Neighborhood ℓ i s) :
    contraction ℓ i r (t,shrink ℓ i r s h x) = shrink ℓ i r s h (contraction ℓ i s (t,x)) := by
  obtain ⟨a, rfl⟩ := (chart ℓ i s).surjective x
  induction a using Quotient.inductionOn' with
  | h p =>
  obtain ⟨z, y⟩ := p
  have hs : ∀ q : ChartSource i s, shrink ℓ i r s h (chart ℓ i s q) = chart ℓ i r (chartShrink i r s h q) :=
    fun q => (congrArg (fun f : C(ChartSource i s, Neighborhood ℓ i r) => f q) (shrinking_square ℓ i r s h)).symm
  show contraction ℓ i r (t, shrink ℓ i r s h (chart ℓ i s (sourceMk i s (z, y)))) =
    shrink ℓ i r s h (contraction ℓ i s (t, chart ℓ i s (sourceMk i s (z, y))))
  rw [hs, chartShrink_mk, contraction_chart, contraction_chart, hs, chartShrink_mk]

end Center.Native.FinitePoint.Charts

end
