module
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-!
# The exponential covering of the exterior of a disc

For `C > 0`, the map `c ↦ C e^{-2πic}` is a universal covering of the exterior disc
`{|w| > C e^{2πα}}` by the half-plane `{Im c > α}`, with integer translations as deck group.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace ComplexGeometry

/-- A continuous function on a preconnected set with integer values is constant there. -/
private theorem integer_valued_constant {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {φ : X → ℂ} (hφ : ContinuousOn φ s)
    (hint : ∀ x ∈ s, ∃ n : ℤ, φ x = n) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : φ x = φ y := by
  refine hs.constant_of_mapsTo (T := (AddSubgroup.zmultiples (1 : ℂ) : Set ℂ)) ?_ hφ ?_ hx hy
  · rw [isDiscrete_iff_discreteTopology]
    exact NormedSpace.discreteTopology_zmultiples (1 : ℂ)
  · intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    exact ⟨n, by simp [hn]⟩

/-- The scaled exponential `c ↦ C e^{-2πic}`. -/
def exteriorExponential (C : ℝ) (c : ℂ) : ℂ := C*Complex.exp (-2*Real.pi*Complex.I*c)
/-- The open half-plane `{Im c > α}`. -/
abbrev upperRegion (α : ℝ) := {c : ℂ // α < c.im}
/-- The exterior `{|w| > C e^{2πα}}` of a disc. -/
abbrev exteriorRegion (C α : ℝ) := {w : ℂ // C*Real.exp (2*Real.pi*α) < ‖w‖}

/-- The modulus of the scaled exponential is `C e^{2π Im c}`. -/
theorem exteriorExponential_norm (C : ℝ) (hC : 0 < C) (c : ℂ) :
    ‖exteriorExponential C c‖ = C*Real.exp (2*Real.pi*c.im) := by
  rw [exteriorExponential, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hC]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

/-- The scaled exponential maps the half-plane `{Im c > α}` into the exterior disc. -/
def exteriorCover (C α : ℝ) (hC : 0 < C) : upperRegion α → exteriorRegion C α :=
  fun c => ⟨exteriorExponential C c, by
    rw [exteriorExponential_norm C hC]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
      have := c.2; nlinarith [Real.pi_pos])) hC⟩

/-- The half-plane is exactly the preimage of the exterior disc. -/
private theorem upperRegion_eq_preimage (C α : ℝ) (hC : 0 < C) :
    {c : ℂ | α < c.im} =
      exteriorExponential C ⁻¹' {w : ℂ | C*Real.exp (2*Real.pi*α) < ‖w‖} := by
  ext c
  simp only [mem_ofPred_eq, mem_preimage, exteriorExponential_norm C hC]
  rw [mul_lt_mul_iff_right₀ hC, Real.exp_lt_exp]
  constructor
  · intro h; nlinarith [Real.pi_pos]
  · intro h; nlinarith [Real.pi_pos]

/-- The scaled exponential is a covering map of the punctured plane. -/
private theorem exteriorExponential_coveringOn (C : ℝ) (hC : 0 < C) :
    IsCoveringMapOn (exteriorExponential C) {0}ᶜ := by
  have hL : (-2*Real.pi*Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  let L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (-2*Real.pi*Complex.I) hL
  let M : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (C : ℂ) hC'
  have h1 := (Complex.isCoveringMapOn_exp.comp_homeomorph L).homeomorph_comp M
  have hs : ({0}ᶜ : Set ℂ) ⊆ M.symm ⁻¹' ({0}ᶜ : Set ℂ) := by
    intro w hw h
    apply hw
    rw [← M.apply_symm_apply w, show M.symm w = 0 from h]
    simp [M]
  exact h1.mono hs

/-- The scaled exponential is a surjective covering of the exterior disc by a simply connected
half-plane. -/
theorem exteriorCover_universal (C α : ℝ) (hC : 0 < C) :
    IsCoveringMap (exteriorCover C α hC) ∧ Function.Surjective (exteriorCover C α hC) ∧
      SimplyConnectedSpace (upperRegion α) := by
  refine ⟨?_, ?_, ?_⟩
  · have hT : {w : ℂ | C*Real.exp (2*Real.pi*α) < ‖w‖} ⊆ {0}ᶜ := by
      intro w hw h0
      simp only [mem_singleton_iff] at h0
      simp only [mem_ofPred_eq, h0, norm_zero] at hw
      exact absurd hw (not_lt.mpr (by positivity))
    have h := ((exteriorExponential_coveringOn C hC).mono hT).isCoveringMap_restrictPreimage
    exact h.comp_homeomorph (Homeomorph.setCongr (upperRegion_eq_preimage C α hC))
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := by
      intro h; simp only [h, norm_zero] at hw; exact absurd hw (not_lt.mpr (by positivity))
    have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    set ℓ := Complex.log (w / C)
    have hE : exteriorExponential C (Complex.I*ℓ/(2*Real.pi)) = w := by
      rw [exteriorExponential]
      have : -2*Real.pi*Complex.I*(Complex.I*ℓ/(2*Real.pi)) = ℓ := by
        field_simp
        linear_combination (-ℓ) * Complex.I_sq
      rw [this, Complex.exp_log (div_ne_zero hw0 hC')]
      field_simp
    have hmem : α < (Complex.I*ℓ/(2*Real.pi)).im := by
      have h1 : (exteriorExponential C (Complex.I*ℓ/(2*Real.pi))) = w := hE
      have h2 := exteriorExponential_norm C hC (Complex.I*ℓ/(2*Real.pi))
      rw [h1] at h2
      rw [h2] at hw
      rw [mul_lt_mul_iff_right₀ hC, Real.exp_lt_exp] at hw
      nlinarith [Real.pi_pos]
    exact ⟨⟨_, hmem⟩, Subtype.ext hE⟩
  · have hconv : Convex ℝ {c : ℂ | α < c.im} := convex_halfSpace_gt (.mk Complex.add_im Complex.smul_im) α
    have hne : ({c : ℂ | α < c.im} : Set ℂ).Nonempty :=
      ⟨(α + 1) * Complex.I, by simp⟩
    have : ContractibleSpace (upperRegion α) := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible (upperRegion α)

/-- The scaled exponential is entire. -/
theorem exteriorExponential_holomorphic (C : ℝ) : Differentiable ℂ (exteriorExponential C) := by
  unfold exteriorExponential
  fun_prop

/-- Two points have the same scaled exponential exactly when they differ by an integer. -/
theorem exteriorExponential_fibres (C : ℝ) (hC : 0 < C) (c d : ℂ) :
    exteriorExponential C c = exteriorExponential C d ↔ ∃ n : ℤ, d = c+n := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  unfold exteriorExponential
  rw [mul_right_inj' hC', Complex.exp_eq_exp_iff_exists_int]
  have hπ : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (2*Real.pi*Complex.I : ℂ) * (d - c - n) = 0 := by linear_combination hn
    have := (mul_eq_zero.mp this).resolve_left hπ
    linear_combination this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

/-- Every deck transformation of the exterior covering is an integer translation. -/
theorem exteriorCover_deck (C α : ℝ) (hC : 0 < C) (f : upperRegion α ≃ₜ upperRegion α)
    (hf : exteriorCover C α hC ∘ f = exteriorCover C α hC) :
    ∃ n : ℤ, ∀ c, (f c).val = c.val+n := by
  have hint : ∀ c : upperRegion α, ∃ n : ℤ, (f c).val - c.val = n := by
    intro c
    have h := congrArg Subtype.val (congrFun hf c)
    obtain ⟨n, hn⟩ := (exteriorExponential_fibres C hC c.val (f c).val).mp h.symm
    exact ⟨n, by rw [hn]; ring⟩
  have hpc : IsPreconnected (univ : Set (upperRegion α)) := by
    have hconv : Convex ℝ {c : ℂ | α < c.im} :=
      convex_halfSpace_gt (.mk Complex.add_im Complex.smul_im) α
    have : PreconnectedSpace (upperRegion α) := Subtype.preconnectedSpace hconv.isPreconnected
    exact isPreconnected_univ
  have hcont : ContinuousOn (fun c : upperRegion α => (f c).val - c.val) univ :=
    ((continuous_subtype_val.comp f.continuous).sub continuous_subtype_val).continuousOn
  let c₀ : upperRegion α := ⟨(α + 1) * Complex.I, by simp⟩
  obtain ⟨n, hn⟩ := hint c₀
  refine ⟨n, fun c => ?_⟩
  have := integer_valued_constant hpc hcont (fun x _ => hint x) (mem_univ c) (mem_univ c₀)
  rw [hn] at this
  linear_combination this

/-- Every integer translation is a deck transformation of the exterior covering. -/
theorem exteriorCover_integer_deck (C α : ℝ) (hC : 0 < C) (n : ℤ) :
    ∃ f : upperRegion α ≃ₜ upperRegion α, (∀ c, (f c).val = c.val+n) ∧
      exteriorCover C α hC ∘ f = exteriorCover C α hC := by
  let f : upperRegion α ≃ₜ upperRegion α :=
    { toFun := fun c => ⟨c.val + n, by simpa using c.2⟩
      invFun := fun c => ⟨c.val - n, by simpa using c.2⟩
      left_inv := fun c => by ext; simp
      right_inv := fun c => by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨f, fun c => rfl, ?_⟩
  funext c
  apply Subtype.ext
  exact ((exteriorExponential_fibres C hC c.val (c.val + n)).mpr ⟨n, rfl⟩).symm

/-- Logarithms of `w / C` with large real part are exactly the parameters `-2πi c` of the
points `c` of the half-plane over `w`. -/
theorem exteriorCover_logarithm (C α : ℝ) (hC : 0 < C) (w ℓ : ℂ) :
    (Complex.exp ℓ = w/C ∧ 2*Real.pi*α < ℓ.re) ↔
      (exteriorExponential C (Complex.I*ℓ/(2*Real.pi)) = w ∧
        α < (Complex.I*ℓ/(2*Real.pi)).im) := by
  have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have hE : exteriorExponential C (Complex.I*ℓ/(2*Real.pi)) = C * Complex.exp ℓ := by
    rw [exteriorExponential]
    congr 2
    field_simp
    linear_combination (-ℓ) * Complex.I_sq
  have him : (Complex.I*ℓ/(2*Real.pi)).im = ℓ.re/(2*Real.pi) := by
    rw [show (2*Real.pi : ℂ) = ((2*Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simp
  rw [hE, him, eq_div_iff hC', mul_comm, lt_div_iff₀ (by positivity), mul_comm α]

end ComplexGeometry

end
