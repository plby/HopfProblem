/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Topology.Covering.StabilizerNeighborhood
import Lib.AlgebraicTopology.SingularHomology.OrientedManifold
import Center.Native.FinitePointQuotients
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

end Center.Native.FinitePoint.Charts

end
