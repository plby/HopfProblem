/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.RegularLocus
import Center.Native.BaseFixedPoint
import Center.Native.BaseFaithful

/-!
# The regular locus is connected

The singular locus of `ℍ` (the points with nontrivial stabiliser in `Γ`) is countable: a
nontrivial element with a fixed point is conjugate to a nontrivial power of `a₁` or `a₂`
(`Center/Native/BaseFixedPoint.lean`), and the only fixed point of `a₁^k` (`0 < k < 3`) is `t₁ i`,
of `a₂^k` (`0 < k < 4`) is `i` (the explicit Möbius formulas of `Center/Native/HyperbolicBase.lean`),
so the singular locus is the `Γ`-orbit of `{t₁ i, i}`, with `Γ` countable.  Through the
homeomorphism `ℍ ≃ₜ ℂ`, `z ↦ re z + i log (im z)`, the complement of a countable subset of `ℍ` is
path connected (Mathlib's `Set.Countable.isPathConnected_compl_of_one_lt_rank`), so the regular
locus `ℍ°` is path connected and connected: the hypothesis of `Lib`'s
`globalSectionsEquivInvariantCoefficients` for the principal cover `ℍ° → B°`.

Everything in this module is proved.
-/

open UpperHalfPlane Topology Set Complex
open scoped Pointwise MatrixGroups

noncomputable section

namespace Center.Native

/-! ## The fixed points of the generators -/

/-- A point of `ℍ` with `z² = -c²`, `c > 0`, is `c i`. -/
theorem coe_eq_mul_I_of_sq_eq_neg_sq {z : ℍ} {c : ℝ} (hc : 0 < c)
    (h : (z : ℂ) ^ 2 = -((c : ℂ) ^ 2)) : (z : ℂ) = c * Complex.I := by
  have hfac : ((z : ℂ) - c * Complex.I) * ((z : ℂ) + c * Complex.I) = 0 := by
    linear_combination h - (c : ℂ) ^ 2 * Complex.I_sq
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact sub_eq_zero.mp h1
  · exfalso
    have him := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, Complex.zero_im,
      UpperHalfPlane.coe_im] at him
    have := z.im_pos
    linarith

/-- The only fixed point of `a₁` in `ℍ` is `t₁ i`. -/
theorem eq_of_a₁_smul_eq {z : ℍ} (h : a₁ • z = z) : (z : ℂ) = t₁ * Complex.I := by
  have h' : ((ell₁ • z : ℍ) : ℂ) = z := by
    have := congrArg (fun w : ℍ => (w : ℂ)) h
    simpa only [Γ_smul_def, baseAction_a₁, slToHomeo_apply] using this
  rw [ell₁_smul_coe, div_eq_iff (t₁_sub_sqrt3_coe_ne z)] at h'
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √3 := by positivity
    exact_mod_cast this.ne'
  apply coe_eq_mul_I_of_sq_eq_neg_sq t₁_pos
  have e : ((√3 : ℝ) : ℂ) * ((z : ℂ) ^ 2 + (t₁ : ℂ) ^ 2) = 0 := by linear_combination h'
  have := (mul_eq_zero.mp e).resolve_left h3
  linear_combination this

/-- The only fixed point of `a₂` in `ℍ` is `i`. -/
theorem eq_of_a₂_smul_eq {z : ℍ} (h : a₂ • z = z) : (z : ℂ) = Complex.I := by
  have h' : ((ell₂ • z : ℍ) : ℂ) = z := by
    have := congrArg (fun w : ℍ => (w : ℂ)) h
    simpa only [Γ_smul_def, baseAction_a₂, slToHomeo_apply] using this
  rw [ell₂_smul_coe, div_eq_iff (one_sub_coe_ne z)] at h'
  have := coe_eq_mul_I_of_sq_eq_neg_sq (z := z) (c := 1) one_pos (by
    push_cast; linear_combination h')
  simpa using this

/-- The only fixed point of `a₂²` in `ℍ` is `i`. -/
theorem eq_of_a₂_sq_smul_eq {z : ℍ} (h : a₂ ^ 2 • z = z) : (z : ℂ) = Complex.I := by
  have h' : ((ell₂ ^ 2 • z : ℍ) : ℂ) = z := by
    have := congrArg (fun w : ℍ => (w : ℂ)) h
    simpa only [Γ_smul_def, map_pow, baseAction_a₂, ← slToHomeo_apply, map_pow] using this
  rw [ell₂_sq_smul_coe, div_eq_iff (UpperHalfPlane.ne_zero z)] at h'
  have := coe_eq_mul_I_of_sq_eq_neg_sq (z := z) (c := 1) one_pos (by
    push_cast; linear_combination -h')
  simpa using this

/-- The fixed points of the nontrivial powers of `a₁` and `a₂`. -/
theorem coe_mem_of_generator_pow_smul_eq {z : ℍ} {i : Bool} {k : ℕ} (hk0 : 0 < k)
    (hk : k < (if i then 4 else 3)) (h : (if i then a₂ else a₁) ^ k • z = z) :
    (z : ℂ) = t₁ * Complex.I ∨ (z : ℂ) = Complex.I := by
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk h
    left
    interval_cases k
    · exact eq_of_a₁_smul_eq (by simpa using h)
    · -- `a₁² = a₁⁻¹`
      apply eq_of_a₁_smul_eq
      have h3 : a₁ ^ 3 = 1 := a₁_pow_three
      calc a₁ • z = a₁ • a₁ ^ 2 • z := by rw [h]
        _ = (a₁ ^ 3) • z := by rw [← mul_smul, ← pow_succ']
        _ = z := by rw [h3, one_smul]
  | true =>
    simp only [↓reduceIte] at hk h
    right
    interval_cases k
    · exact eq_of_a₂_smul_eq (by simpa using h)
    · exact eq_of_a₂_sq_smul_eq h
    · apply eq_of_a₂_smul_eq
      have h4 : a₂ ^ 4 = 1 := a₂_pow_four
      calc a₂ • z = a₂ • a₂ ^ 3 • z := by rw [h]
        _ = (a₂ ^ 4) • z := by rw [← mul_smul, ← pow_succ']
        _ = z := by rw [h4, one_smul]

/-! ## The singular locus is countable -/

/-- The two cone points `t₁ i` and `i` of `ℍ`. -/
def conePoints : Set ℍ := {⟨t₁ * Complex.I, by simp [t₁_pos]⟩, ⟨Complex.I, by simp⟩}

theorem conePoints_finite : conePoints.Finite := by
  unfold conePoints; exact (Set.finite_singleton _).insert _

/-- A point with nontrivial stabiliser is a `Γ`-translate of a cone point. -/
theorem mem_orbit_conePoints_of_not_mem_regularLocus {z : ℍ} (hz : z ∉ regularLocus) :
    z ∈ ⋃ u : Γ, u • conePoints := by
  simp only [regularLocus, Set.mem_ofPred_eq, not_forall] at hz
  obtain ⟨g, hgz, hg⟩ := hz
  obtain ⟨u, hu⟩ := baseFixedPointConjugate_of_properlyDiscontinuous inferInstance g hg
    ⟨z, by rw [← Γ_smul_def]; exact hgz⟩
  have key : ∀ (i : Bool) (k : ℕ), 0 < k → k < (if i then 4 else 3) →
      g = u * (if i then a₂ else a₁) ^ k * u⁻¹ → z ∈ ⋃ u : Γ, u • conePoints := by
    intro i k hk0 hk hgu
    have hfix : (if i then a₂ else a₁) ^ k • (u⁻¹ • z) = u⁻¹ • z := by
      rw [hgu] at hgz
      rw [mul_smul, mul_smul] at hgz
      have := congrArg (fun w => u⁻¹ • w) hgz
      simpa [inv_smul_smul] using this
    rcases coe_mem_of_generator_pow_smul_eq hk0 hk hfix with h | h
    · exact Set.mem_iUnion.mpr ⟨u, ⟨u⁻¹ • z, Or.inl (UpperHalfPlane.ext h), smul_inv_smul u z⟩⟩
    · exact Set.mem_iUnion.mpr ⟨u, ⟨u⁻¹ • z,
        Or.inr (Set.mem_singleton_iff.mpr (UpperHalfPlane.ext h)), smul_inv_smul u z⟩⟩
  rcases hu with ⟨k, hk0, hk, hgu⟩ | ⟨k, hk0, hk, hgu⟩
  · exact key false k hk0 (by simpa using hk) (by simpa using hgu)
  · exact key true k hk0 (by simpa using hk) (by simpa using hgu)

/-- `Γ` is countable (a free product of two finite groups). -/
instance : Countable Γ :=
  (Monoid.Coprod.mk_surjective (M := Multiplicative (ZMod 3)) (N := Multiplicative (ZMod 4))).countable

/-- The singular locus is countable. -/
theorem countable_compl_regularLocus : (regularLocusᶜ : Set ℍ).Countable := by
  refine Set.Countable.mono (fun z hz => mem_orbit_conePoints_of_not_mem_regularLocus hz) ?_
  exact Set.countable_iUnion fun u => (conePoints_finite.smul_set).countable

/-! ## `ℍ ≃ₜ ℂ` and the connectedness of the regular locus -/

/-- The homeomorphism `ℍ ≃ₜ ℂ`, `z ↦ re z + i log (im z)`. -/
def logHomeo : ℍ ≃ₜ ℂ where
  toFun z := ⟨(z : ℂ).re, Real.log z.im⟩
  invFun w := ⟨⟨w.re, Real.exp w.im⟩, by simp [Real.exp_pos]⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · show Real.exp (Real.log z.im) = (z : ℂ).im
      rw [Real.exp_log z.im_pos]; rfl
  right_inv w := by
    apply Complex.ext
    · rfl
    · show Real.log (Real.exp w.im) = w.im
      exact Real.log_exp w.im
  continuous_toFun := by
    have : (fun z : ℍ => (⟨(z : ℂ).re, Real.log z.im⟩ : ℂ)) =
        fun z : ℍ => Complex.equivRealProdCLM.symm ((z : ℂ).re, Real.log z.im) := by
      funext z
      apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp UpperHalfPlane.isOpenEmbedding_coe.continuous).prodMk
        (Real.continuousOn_log.comp_continuous UpperHalfPlane.continuous_im fun z => z.im_pos.ne'))
  continuous_invFun := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
    have : ((↑) : ℍ → ℂ) ∘ (fun w : ℂ => (⟨⟨w.re, Real.exp w.im⟩, by simp [Real.exp_pos]⟩ : ℍ)) =
        fun w : ℂ => Complex.equivRealProdCLM.symm (w.re, Real.exp w.im) := by
      funext w
      apply Complex.ext <;> simp
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Complex.continuous_re.prodMk (Real.continuous_exp.comp Complex.continuous_im))

/-- The regular locus is path connected: the complement of a countable set in `ℍ ≃ₜ ℂ`. -/
theorem isPathConnected_regularLocus : IsPathConnected regularLocus := by
  have hc : (logHomeo '' (regularLocusᶜ : Set ℍ)).Countable :=
    countable_compl_regularLocus.image _
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  have hpc : IsPathConnected (logHomeo '' (regularLocusᶜ : Set ℍ))ᶜ :=
    hc.isPathConnected_compl_of_one_lt_rank hrank
  have : regularLocus = logHomeo.symm '' (logHomeo '' (regularLocusᶜ : Set ℍ))ᶜ := by
    rw [Homeomorph.image_symm, Set.preimage_compl, Homeomorph.preimage_image, compl_compl]
  rw [this]
  exact hpc.image logHomeo.symm.continuous

instance : PathConnectedSpace regularLocus :=
  isPathConnected_iff_pathConnectedSpace.mp isPathConnected_regularLocus

instance : ConnectedSpace regularLocus := inferInstance

end Center.Native

end
