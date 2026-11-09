/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodBasics

/-!
# Local inverses of holomorphic maps and injectivity in equal dimensions

Elementary several-variable complex analysis on open subsets of `ℂⁿ`:

* along a complex line the iterated derivatives of a holomorphic function are its iterated
  Fréchet derivatives on the diagonal, so it equals its Taylor series on every ball in its
  domain (`taylor_expansion_ball`);
* a holomorphic function on a connected domain which is not identically zero has finite vanishing
  order at each zero (`finiteTaylorOrder`);
* the holomorphic inverse and implicit function theorems (`localHolomorphicInverse`,
  `holomorphicImplicitGraph`);
* Rouché's theorem on a closed disc, counting zeros with multiplicity (`rouchClosedDisc`);
* the regular patch of the zero set of a holomorphic function (`regularPatchZeroSet`);
* the holomorphic constant-rank theorem (`holomorphicConstantRank`);
* an injective holomorphic map between equal-dimensional complex manifolds has bijective
  differential (`oneVariableInjectiveDerivative`, `injectiveDerivativeEqualDimensions`), is a local
  biholomorphism (`localBiholomorphicInstance`) and is a biholomorphism onto its open image
  (`inverseActualImage`).
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Matrix TensorProduct Matrix.Norms.Frobenius
universe u v w t

namespace ComplexGeometry

section Taylor

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- Along the complex line `t ↦ p + t • y`, the iterated derivatives of a smooth function are its
iterated Fréchet derivatives evaluated on the diagonal `(y, …, y)`. -/
theorem iterate_deriv_line {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : ContDiffOn ℂ ∞ f U) (p y : E) (k : ℕ) :
    EqOn (deriv^[k] fun t : ℂ => f (p + t • y))
      (fun t => iteratedFDeriv ℂ k f (p + t • y) fun _ => y) {t : ℂ | p + t • y ∈ U} := by
  have hS : IsOpen {t : ℂ | p + t • y ∈ U} :=
    hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    have hev : deriv^[k] (fun t : ℂ => f (p + t • y)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℂ k f (p + s • y) fun _ => y :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds ht) ih
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (p + t • y) := by
      have h1 := hf.differentiableOn_iteratedFDerivWithin (m := k)
        (by exact_mod_cast ENat.natCast_lt_top k) hU.uniqueDiffOn
      have h2 : DifferentiableOn ℂ (iteratedFDeriv ℂ k f) U :=
        h1.congr (fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).symm)
      exact h2.differentiableAt (hU.mem_nhds ht)
    have hline : HasDerivAt (fun s : ℂ => p + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add p
    have hcomp := (hdiff.hasFDerivAt.comp_hasDerivAt t hline)
    have happ : HasDerivAt (fun s : ℂ => iteratedFDeriv ℂ k f (p + s • y) fun _ => y)
        ((fderiv ℂ (iteratedFDeriv ℂ k f) (p + t • y) y) fun _ => y) t := by
      have := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ
        (fun _ => y)).hasFDerivAt.comp_hasDerivAt t hcomp
      exact this
    rw [happ.deriv]
    show _ = iteratedFDeriv ℂ (k + 1) f (p + t • y) fun _ => y
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- A holomorphic function equals its Taylor series on every ball contained in its domain. -/
theorem taylor_expansion_ball {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : ContDiffOn ℂ 1 f U) {p : E} {R : ℝ} (hR : Metric.ball p R ⊆ U) {y : E}
    (hy : ‖y‖ < R) :
    ∑' n : ℕ, ((n.factorial : ℂ))⁻¹ • (iteratedFDeriv ℂ n f p fun _ => y) = f (p + y) := by
  have hinf : ContDiffOn ℂ ∞ f U := ComplexManifold.contDiffOn_infty_of_one hU hf
  set g : ℂ → ℂ := fun t => f (p + t • y) with hg
  -- the line meets the ball for `‖t‖ < ρ`
  obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, 1 < ρ ∧ ∀ t : ℂ, ‖t‖ < ρ → p + t • y ∈ Metric.ball p R := by
    by_cases hy0 : y = 0
    · refine ⟨2, one_lt_two, fun t _ => ?_⟩
      have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg y) hy
      simp [hy0, hR0]
    · have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
      refine ⟨R / ‖y‖, (one_lt_div hyp).2 hy, fun t ht => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖t‖ * ‖y‖ < R / ‖y‖ * ‖y‖ := by gcongr
        _ = R := div_mul_cancel₀ R hyp.ne'
  have hgd : DifferentiableOn ℂ g (Metric.ball 0 ρ) := by
    intro t ht
    have ht' : p + t • y ∈ U := hR (hρ t (by simpa using ht))
    have hfd : DifferentiableAt ℂ f (p + t • y) :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ht')
    have hl : DifferentiableAt ℂ (fun s : ℂ => p + s • y) t := by fun_prop
    exact (hfd.comp t hl).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by simpa using hρ1
  have hT := Complex.taylorSeries_eq_on_ball hgd h1
  have hcoef : ∀ n : ℕ, iteratedDeriv n g 0 = iteratedFDeriv ℂ n f p fun _ => y := by
    intro n
    rw [iteratedDeriv_eq_iterate]
    have := iterate_deriv_line hU hinf p y n (show (0 : ℂ) ∈ {t : ℂ | p + t • y ∈ U} by
      simpa using hR (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg y) hy)))
    simpa using this
  simp only [hg, sub_zero, one_pow, one_smul, one_smul] at hT
  rw [← hT]
  congr 1
  ext n
  rw [hcoef n]

/-- On a preconnected open set, a holomorphic function which is not identically zero has, at
every point, some nonzero iterated derivative. -/
theorem exists_iteratedFDeriv_ne_zero {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f : E → ℂ} (hf : ContDiffOn ℂ 1 f U) (hne : ∃ x ∈ U, f x ≠ 0) {p : E} (hp : p ∈ U) :
    ∃ k : ℕ, iteratedFDeriv ℂ k f p ≠ 0 := by
  have hinf : ContDiffOn ℂ ∞ f U := ComplexManifold.contDiffOn_infty_of_one hU hf
  by_contra hall
  push Not at hall
  -- the set of points where `f` vanishes near the point
  set S : Set E := {x | f =ᶠ[𝓝 x] 0} with hSdef
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact hx.eventually_nhds
  -- at a point of `U` where all derivatives vanish, `f` vanishes nearby
  have hloc : ∀ x ∈ U, (∀ k, iteratedFDeriv ℂ k f x = 0) → x ∈ S := by
    intro x hx hk
    obtain ⟨R, hR0, hR⟩ := Metric.isOpen_iff.1 hU x hx
    have : ∀ z ∈ Metric.ball x R, f z = 0 := by
      intro z hz
      have hy : ‖z - x‖ < R := by simpa [dist_eq_norm] using hz
      have := taylor_expansion_ball hU hf hR hy
      simp only [hk, zero_apply, smul_zero, tsum_zero,
        add_sub_cancel] at this
      exact this.symm
    exact Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds x hR0) this
  -- the complement of `S` in `U` is open
  set T : Set E := U ∩ {x | ∃ k, iteratedFDeriv ℂ k f x ≠ 0} with hTdef
  have hTopen : IsOpen T := by
    have : T = ⋃ k : ℕ, U ∩ (iteratedFDeriv ℂ k f) ⁻¹' {0}ᶜ := by
      ext x; simp [hTdef]
    rw [this]
    refine isOpen_iUnion fun k => ?_
    have hc : ContinuousOn (iteratedFDeriv ℂ k f) U :=
      (hinf.continuousOn_iteratedFDerivWithin (m := k) (by exact_mod_cast le_top)
        hU.uniqueDiffOn).congr (fun x hx => (iteratedFDerivWithin_of_isOpen k hU hx).symm)
    exact hc.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hcover : U ⊆ S ∪ T := by
    intro x hx
    by_cases h : ∀ k, iteratedFDeriv ℂ k f x = 0
    · exact Or.inl (hloc x hx h)
    · push Not at h; exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro x hxS ⟨_, k, hk⟩
    exact hk (by simpa using (hxS.iteratedFDeriv ℂ k).eq_of_nhds)
  have hpS : p ∈ S := hloc p hp hall
  have hsub : U ⊆ S :=
    hconn.subset_left_of_subset_union hSopen hTopen hdisj hcover ⟨p, hp, hpS⟩
  obtain ⟨x, hx, hfx⟩ := hne
  exact hfx (hsub hx).eq_of_nhds

end Taylor

/-- **Finite Taylor order.** A holomorphic function on a connected domain which is not
identically zero vanishes to a finite positive order at each of its zeros. -/
theorem finiteTaylorOrder (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (hconn : IsPreconnected U) (f : (Fin n → ℂ) → ℂ)
    (hf : ContDiffOn ℂ 1 f U) (hne : ∃ x ∈ U, f x ≠ 0)
    (p : Fin n → ℂ) (hp : p ∈ U) (hp0 : f p = 0) :
    ∃ m : ℕ, 0 < m ∧ (∀ k < m, iteratedFDeriv ℂ k f p = 0) ∧
      iteratedFDeriv ℂ m f p ≠ 0 := by
  classical
  have hex := exists_iteratedFDeriv_ne_zero hU hconn hf hne hp
  refine ⟨Nat.find hex, ?_, fun k hk => ?_, Nat.find_spec hex⟩
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Nat.find_spec hex
    rw [h0] at this
    apply this
    ext m
    simp [hp0]
  · by_contra h
    exact Nat.find_min hex hk h

section Inverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The holomorphic inverse function theorem: a holomorphic map with invertible differential at
a point is a biholomorphism between open neighbourhoods, on which its differential stays
invertible. -/
theorem exists_holomorphic_localInverse {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℂ 1 f U) {p : E} (hp : p ∈ U) (e : E ≃L[ℂ] F)
    (he : fderiv ℂ f p = e.toContinuousLinearMap) :
    ∃ φ : OpenPartialHomeomorph E F, (⇑φ = f) ∧ p ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℂ 1 φ φ.source ∧ ContDiffOn ℂ 1 φ.symm φ.target ∧
      ∀ x ∈ φ.source, ∃ e' : E ≃L[ℂ] F, fderiv ℂ f x = e'.toContinuousLinearMap := by
  have hcd : ContDiffAt ℂ 1 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hder : HasFDerivAt f (e : E →L[ℂ] F) p := by
    have := (hcd.differentiableAt one_ne_zero).hasFDerivAt
    rwa [he] at this
  set φ₁ := ContDiffAt.toOpenPartialHomeomorph f hcd hder one_ne_zero
  set V : Set E := U ∩ fderiv ℂ f ⁻¹' range ContinuousLinearEquiv.toContinuousLinearMap
  have hV : IsOpen V :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  set φ := φ₁.restrOpen V hV
  have hcoe : ⇑φ = f := ContDiffAt.toOpenPartialHomeomorph_coe hcd hder one_ne_zero
  have hsrc : φ.source = φ₁.source ∩ V := φ₁.restrOpen_source V hV
  refine ⟨φ, hcoe, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsrc]
    exact ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hcd hder one_ne_zero, hp, e, he.symm⟩
  · intro x hx; rw [hsrc] at hx; exact hx.2.1
  · rw [hcoe]; exact hf.mono fun x hx => by rw [hsrc] at hx; exact hx.2.1
  · intro w hw
    have hx : φ.symm w ∈ φ.source := φ.map_target hw
    rw [hsrc] at hx
    obtain ⟨e', he'⟩ := hx.2.2
    have hcdx : ContDiffAt ℂ 1 f (φ.symm w) := hf.contDiffAt (hU.mem_nhds hx.2.1)
    have hderx : HasFDerivAt f (e' : E →L[ℂ] F) (φ.symm w) := by
      have := (hcdx.differentiableAt one_ne_zero).hasFDerivAt
      rwa [← he'] at this
    rw [← hcoe] at hderx hcdx
    exact (φ.contDiffAt_symm hw hderx hcdx).contDiffWithinAt
  · intro x hx
    rw [hsrc] at hx
    obtain ⟨e', he'⟩ := hx.2.2
    exact ⟨e', he'.symm⟩

end Inverse

/-- **The local holomorphic inverse.** A holomorphic map `U → ℂⁿ` with invertible differential at
`p` restricts to a biholomorphism between open neighbourhoods of `p` and `f p`. -/
theorem localHolomorphicInverse (n : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : ContDiffOn ℂ 1 f U)
    (p : Fin n → ℂ) (hp : p ∈ U) (e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ))
    (he : fderiv ℂ f p = e.toContinuousLinearMap) :
    ∃ φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
      p ∈ φ.source ∧ φ.source ⊆ U ∧ EqOn φ f φ.source ∧
      ContDiffOn ℂ 1 φ φ.source ∧ ContDiffOn ℂ 1 φ.symm φ.target := by
  obtain ⟨φ, hcoe, hp', hsub, h1, h2, -⟩ := exists_holomorphic_localInverse hU hf hp e he
  exact ⟨φ, hp', hsub, fun x _ => by rw [hcoe], h1, h2⟩

/-- **A holomorphic implicit graph.** If `f(p) = 0` and the partial derivative of `f` in the last
variable is nonzero at `p`, then near `p` the zero set of `f` is the graph of a holomorphic
function. -/
theorem holomorphicImplicitGraph (n : ℕ) (U : Set ((Fin n → ℂ) × ℂ))
    (hU : IsOpen U) (f : ((Fin n → ℂ) × ℂ) → ℂ) (hf : ContDiffOn ℂ 1 f U)
    (p : (Fin n → ℂ) × ℂ) (hp : p ∈ U) (hp0 : f p = 0)
    (hd : fderiv ℂ f p (0, 1) ≠ 0) :
    ∃ D : Set (Fin n → ℂ), ∃ V : Set ℂ, ∃ φ : (Fin n → ℂ) → ℂ,
      IsOpen D ∧ IsOpen V ∧ p.1 ∈ D ∧ p.2 ∈ V ∧ D ×ˢ V ⊆ U ∧
      ContDiffOn ℂ 1 φ D ∧ φ p.1 = p.2 ∧ MapsTo φ D V ∧
      ∀ z ∈ D, ∀ w ∈ V, f (z,w) = 0 ↔ w = φ z := by
  set L := fderiv ℂ f p
  set c := L (0, 1)
  have hc : c ≠ 0 := hd
  -- the graph map `G (z, w) = (z, f (z, w))`
  set G : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun x => (x.1, f x) with hGdef
  have hGc : ContDiffOn ℂ 1 G U := contDiffOn_fst.prodMk hf
  set G' : (Fin n → ℂ) × ℂ →L[ℂ] (Fin n → ℂ) × ℂ := (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod L
  set H' : (Fin n → ℂ) × ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
    (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).prod
      (c⁻¹ • ((ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) -
        L.comp ((ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ))))
  have hLsplit : ∀ a : (Fin n → ℂ), ∀ b : ℂ, L (a, b) = L (a, 0) + b * c := by
    intro a b
    have : ((a, b) : (Fin n → ℂ) × ℂ) = (a, 0) + b • ((0 : (Fin n → ℂ)), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have h₁ : Function.LeftInverse H' G' := by
    intro x
    obtain ⟨a, b⟩ := x
    simp only [G', H', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hLsplit a b]
    ext
    · rfl
    · simp only; field_simp; ring
  have h₂ : Function.RightInverse H' G' := by
    intro x
    obtain ⟨a, b⟩ := x
    simp only [G', H', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.inl_apply, smul_eq_mul]
    rw [hLsplit a]
    ext
    · rfl
    · simp only; field_simp; ring
  set e : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) := ContinuousLinearEquiv.equivOfInverse G' H' h₁ h₂
  have hGder : fderiv ℂ G p = e.toContinuousLinearMap := by
    have hfd : HasFDerivAt f L p :=
      ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have := (hasFDerivAt_fst (p := p)).prodMk hfd
    rw [this.fderiv]
    rfl
  obtain ⟨φ', hcoe, hpS, hSU, -, hsymm, -⟩ :=
    exists_holomorphic_localInverse hU hGc hp e hGder
  -- a product box inside the source
  obtain ⟨D₀, V, hD₀, hV, hpD₀, hpV, hbox⟩ :=
    isOpen_prod_iff.1 φ'.open_source p.1 p.2 (by simpa using hpS)
  have hfst : ∀ y ∈ φ'.target, (φ'.symm y).1 = y.1 := by
    intro y hy
    have := φ'.right_inv hy
    rw [hcoe] at this
    simpa [hGdef] using congrArg Prod.fst this
  set ι : (Fin n → ℂ) → (Fin n → ℂ) × ℂ := fun z => (z, 0)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  set T : Set (Fin n → ℂ) := ι ⁻¹' φ'.target
  have hT : IsOpen T := φ'.open_target.preimage hι
  set φ : (Fin n → ℂ) → ℂ := fun z => (φ'.symm (z, 0)).2
  have hφc : ContinuousOn φ T :=
    continuous_snd.comp_continuousOn (φ'.continuousOn_symm.comp hι.continuousOn
      fun z hz => hz)
  set D : Set (Fin n → ℂ) := D₀ ∩ (T ∩ φ ⁻¹' V)
  have hD : IsOpen D := hD₀.inter (hφc.isOpen_inter_preimage hT hV)
  have hGp : G p = (p.1, 0) := by simp [hGdef, hp0]
  have hpT : ι p.1 ∈ φ'.target := by
    show (p.1, (0 : ℂ)) ∈ φ'.target
    rw [← hGp, ← hcoe]; exact φ'.map_source hpS
  have hφp : φ p.1 = p.2 := by
    show (φ'.symm (p.1, 0)).2 = p.2
    rw [← hGp, ← hcoe, φ'.left_inv hpS]
  refine ⟨D, V, φ, hD, hV, ⟨hpD₀, hpT, by simpa [hφp] using hpV⟩, hpV, ?_, ?_, hφp, ?_, ?_⟩
  · rintro ⟨z, w⟩ ⟨hz, hw⟩
    exact hSU (hbox ⟨hz.1, hw⟩)
  · have : ContDiffOn ℂ 1 (fun z : (Fin n → ℂ) => φ'.symm (ι z)) D :=
      hsymm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun z hz => hz.2.1
    exact contDiffOn_snd.comp this (mapsTo_univ _ _) |>.congr fun z _ => rfl
  · intro z hz; exact hz.2.2
  · intro z hz w hw
    have hzw : (z, w) ∈ φ'.source := hbox ⟨hz.1, hw⟩
    constructor
    · intro h0
      have : φ' (z, w) = (z, 0) := by rw [hcoe]; simp [hGdef, h0]
      have h' := φ'.left_inv hzw
      rw [this] at h'
      show w = (φ'.symm (z, 0)).2
      rw [h']
    · intro hwφ
      have hzT : (z, (0 : ℂ)) ∈ φ'.target := hz.2.1
      have heq : φ'.symm (z, 0) = (z, w) := by
        refine Prod.ext ?_ ?_
        · simpa using hfst _ hzT
        · exact hwφ.symm
      have := φ'.right_inv hzT
      rw [heq, hcoe] at this
      simpa [hGdef] using congrArg Prod.snd this

/-- **One-variable injective derivative.** An injective holomorphic function of one variable has
nonzero derivative: a zero of order `m ≥ 2` of `f - f p` is, after a holomorphic change of
coordinate, the map `w ↦ wᵐ`, which is not injective. -/
theorem oneVariableInjectiveDerivative (U : Set ℂ) (hU : IsOpen U)
    (f : ℂ → ℂ) (hf : ContDiffOn ℂ 1 f U) (hi : InjOn f U)
    (p : ℂ) (hp : p ∈ U) : deriv f p ≠ 0 := by
  intro hd0
  have hfa : AnalyticAt ℂ f p := (hf.differentiableOn one_ne_zero).analyticAt (hU.mem_nhds hp)
  set F : ℂ → ℂ := fun z => f z - f p with hFdef
  have hFa : AnalyticAt ℂ F p := hfa.sub analyticAt_const
  -- `F` is not locally zero, by injectivity
  have hnz : ¬∀ᶠ z in 𝓝 p, F z = 0 := by
    intro hev
    have h2 : ∀ᶠ z in 𝓝[≠] p, F z = 0 ∧ z ∈ U :=
      nhdsWithin_le_nhds (hev.and (hU.mem_nhds hp))
    obtain ⟨z, ⟨hz0, hzU⟩, hzp⟩ := (h2.and self_mem_nhdsWithin).exists
    exact hzp (hi hzU hp (sub_eq_zero.1 hz0))
  obtain ⟨m, g, hga, hg0, hFg⟩ := (hFa.exists_eventuallyEq_pow_smul_nonzero_iff).2 hnz
  simp only [smul_eq_mul] at hFg
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := hFg.self_of_nhds
    simp [hFdef] at this
    exact hg0 this.symm
  -- the order is at least two
  have hm1 : m ≠ 1 := by
    rintro rfl
    have hder : HasDerivAt (fun z => (z - p) ^ 1 * g z) (g p) p := by
      have h1 : HasDerivAt (fun z : ℂ => (z - p) ^ 1) 1 p := by
        simpa using (hasDerivAt_id p).sub_const p
      have := h1.fun_mul hga.differentiableAt.hasDerivAt
      simpa using this
    have hF' : HasDerivAt F (g p) p := hder.congr_of_eventuallyEq hFg
    have hf' : HasDerivAt f (g p) p := by
      have := hF'.add_const (f p)
      simpa [hFdef] using this
    exact hg0 (hf'.deriv ▸ hd0)
  have hm2 : 1 < m := by omega
  -- an `m`-th root of `g` near `p`
  set c : ℂ := g p ^ ((m : ℂ)⁻¹)
  have hcm : c ^ m = g p := Complex.cpow_nat_inv_pow _ hm0
  have hc0 : c ≠ 0 := by
    intro h; rw [h, zero_pow hm0] at hcm; exact hg0 hcm.symm
  set q : ℂ → ℂ := fun z => g z / g p
  have hqa : AnalyticAt ℂ q p := hga.div analyticAt_const hg0
  have hq1 : q p = 1 := div_self hg0
  have hqslit : q p ∈ Complex.slitPlane := by rw [hq1]; exact Complex.one_mem_slitPlane
  set h : ℂ → ℂ := fun z => c * Complex.exp (Complex.log (q z) / m)
  have hha : AnalyticAt ℂ h p := by
    have hl := (hqa.clog hqslit).div analyticAt_const (Nat.cast_ne_zero.2 hm0)
    exact analyticAt_const.mul (hl.cexp)
  have hhp : h p = c := by
    show c * Complex.exp (Complex.log (q p) / m) = c
    rw [hq1]; simp
  have hpow : ∀ᶠ z in 𝓝 p, h z ^ m = g z := by
    have hq0 : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hga.continuousAt.eventually_ne hg0
    filter_upwards [hq0] with z hz
    show (c * Complex.exp (Complex.log (q z) / m)) ^ m = g z
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (Complex.log (q z) / m) = Complex.log (q z) := by
      field_simp
    rw [this, Complex.exp_log (div_ne_zero hz hg0), hcm]
    show g p * (g z / g p) = g z
    field_simp
  set k : ℂ → ℂ := fun z => (z - p) * h z
  have hka : AnalyticAt ℂ k p := (analyticAt_id.sub analyticAt_const).mul hha
  have hkder : HasDerivAt k c p := by
    have := ((hasDerivAt_id p).sub_const p).fun_mul hha.differentiableAt.hasDerivAt
    simpa [hhp] using this
  have hFk : ∀ᶠ z in 𝓝 p, F z = k z ^ m := by
    filter_upwards [hFg, hpow] with z hz1 hz2
    rw [hz1, ← hz2]
    exact (mul_pow (z - p) (h z) m).symm
  -- an open neighbourhood on which everything holds
  obtain ⟨D₁, hD₁, hD₁p⟩ := (hFk.and ((hka.eventually_analyticAt).and (hU.mem_nhds hp))).exists_mem
  obtain ⟨D, hDsub, hDo, hpD⟩ := mem_nhds_iff.1 hD₁
  have hkD : ContDiffOn ℂ 1 k D := fun z hz =>
    ((hD₁p z (hDsub hz)).2.1.contDiffAt).contDiffWithinAt
  obtain ⟨ψ, hψ, hpψ, hψD, -⟩ := holomorphic_inverse_chart hDo hkD hpD
    (by rw [hkder.deriv]; exact hc0)
  have hk0 : k p = 0 := by simp [k]
  obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 ψ.open_target 0
    (by rw [← hk0, ← hψ]; exact ψ.map_source hpψ)
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ := Complex.isPrimitiveRoot_exp m hm0
  have hζ1 : ζ ≠ 1 := hζ.ne_one hm2
  have hζn : ‖ζ‖ = 1 := by
    have := hζ.norm'_eq_one hm0
    exact this
  set w₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  set w₂ : ℂ := ((δ / 2 : ℝ) : ℂ) * ζ
  have hw₁ : w₁ ∈ ψ.target := hδ (by
    simp [w₁, abs_of_pos hδ0]; linarith)
  have hw₂ : w₂ ∈ ψ.target := hδ (by
    simp [w₂, hζn, abs_of_pos hδ0]; linarith)
  set z₁ := ψ.symm w₁
  set z₂ := ψ.symm w₂
  have hz₁ : z₁ ∈ D := hψD (ψ.map_target hw₁)
  have hz₂ : z₂ ∈ D := hψD (ψ.map_target hw₂)
  have hkz₁ : k z₁ = w₁ := by rw [← hψ]; exact ψ.right_inv hw₁
  have hkz₂ : k z₂ = w₂ := by rw [← hψ]; exact ψ.right_inv hw₂
  have hFz : F z₁ = F z₂ := by
    rw [(hD₁p z₁ (hDsub hz₁)).1, (hD₁p z₂ (hDsub hz₂)).1, hkz₁, hkz₂, mul_pow,
      hζ.pow_eq_one, mul_one]
  have hfz : f z₁ = f z₂ := by simpa [hFdef] using hFz
  have hzz := hi (hD₁p z₁ (hDsub hz₁)).2.2 (hD₁p z₂ (hDsub hz₂)).2.2 hfz
  have hww : w₁ = w₂ := by rw [← hkz₁, ← hkz₂, hzz]
  have hw0 : w₁ ≠ 0 := by
    simp [w₁, hδ0.ne']
  apply hζ1
  have : w₁ * ζ = w₁ * 1 := by rw [mul_one]; exact hww.symm
  exact mul_left_cancel₀ hw0 this

section Rouche

/-- A holomorphic function on a neighbourhood of a closed disc without zeros on its boundary
circle has finite order at every point of the disc and only finitely many zeros in it. -/
theorem zeros_closedBall_finite {c : ℂ} {r : ℝ} (hr : 0 < r) {W : Set ℂ} (hW : IsOpen W)
    (hsub : Metric.closedBall c r ⊆ W) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H W)
    (hn : ∀ z ∈ Metric.sphere c r, H z ≠ 0) :
    (∀ z ∈ Metric.closedBall c r, analyticOrderAt H z ≠ ⊤) ∧
      (Metric.closedBall c r ∩ H ⁻¹' {0}).Finite := by
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_closedBall c r).exists_thickening_subset_open hW hsub
  rw [thickening_closedBall hδ hr.le] at hδW
  have hA : AnalyticOnNhd ℂ H (Metric.ball c (δ + r)) :=
    (hH.mono hδW).analyticOnNhd Metric.isOpen_ball
  have hcl : Metric.closedBall c r ⊆ Metric.ball c (δ + r) :=
    Metric.closedBall_subset_ball (by linarith)
  set z₀ : ℂ := c + r
  have hz₀ : z₀ ∈ Metric.sphere c r := by simp [z₀, abs_of_pos hr]
  have hz₀t : analyticOrderAt H z₀ ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro h; exact hn z₀ hz₀ h.self_of_nhds
  have htop : ∀ z ∈ Metric.closedBall c r, analyticOrderAt H z ≠ ⊤ := fun z hz =>
    hA.analyticOrderAt_ne_top_of_isPreconnected (convex_ball c (δ + r)).isPreconnected
      (hcl (Metric.sphere_subset_closedBall hz₀)) (hcl hz) hz₀t
  refine ⟨htop, ?_⟩
  have hcomp : IsCompact (Metric.closedBall c r ∩ H ⁻¹' {0}) :=
    (isCompact_closedBall c r).of_isClosed_subset
      ((hH.continuousOn.mono hsub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        isClosed_singleton) inter_subset_left
  refine hcomp.finite (isDiscrete_iff_nhdsNE.2 fun x hx => ?_)
  rcases (hA x (hcl hx.1)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (analyticOrderAt_eq_top.2 h) (htop x hx.1)
  · rw [Filter.inf_principal_eq_bot]
    filter_upwards [h] with z hz hzS
    exact hz hzS.2

/-- **The argument principle** on a circle, by induction on the number of zeros inside counted
with multiplicity: each zero `a` is split off as the factor `z - a` by the slope function. -/
theorem circleIntegral_logDeriv_eq_card {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ∀ n : ℕ, ∀ (H : ℂ → ℂ) (W : Set ℂ), IsOpen W → Metric.closedBall c r ⊆ W →
      DifferentiableOn ℂ H W → (∀ z ∈ Metric.sphere c r, H z ≠ 0) →
      ∀ Z : Finset ℂ, (∀ z, z ∈ Z ↔ z ∈ Metric.ball c r ∧ H z = 0) →
      (∀ z ∈ Z, analyticOrderAt H z ≠ ⊤) →
      ∑ z ∈ Z, analyticOrderNatAt H z = n →
      (∮ z in C(c, r), logDeriv H z) = 2 * Real.pi * Complex.I * n := by
  intro n
  induction n with
  | zero =>
    intro H W hW hsub hH hn Z hZ htop hsum
    have hZe : Z = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have h0 := (Finset.sum_eq_zero_iff.1 hsum) z hz
      have hz' := (hZ z).1 hz
      have hA : AnalyticAt ℂ H z :=
        hH.analyticAt (hW.mem_nhds (hsub (Metric.ball_subset_closedBall hz'.1)))
      have := (hA.analyticOrderNatAt_eq_iff (htop z hz) (n := 0)).1 h0
      obtain ⟨g, -, hg0, hg⟩ := this
      have := hg.self_of_nhds
      simp only [pow_zero, one_smul] at this
      exact hg0 (this ▸ hz'.2)
    have hne : ∀ z ∈ Metric.closedBall c r, H z ≠ 0 := by
      intro z hz h0
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hz) with h | h
      · have : z ∈ Z := (hZ z).2 ⟨Metric.mem_ball.2 h, h0⟩
        rw [hZe] at this; simp at this
      · exact hn z (Metric.mem_sphere.2 h) h0
    set W' : Set ℂ := W ∩ H ⁻¹' {0}ᶜ
    have hW' : IsOpen W' := hH.continuousOn.isOpen_inter_preimage hW
      isClosed_singleton.isOpen_compl
    have hsub' : Metric.closedBall c r ⊆ W' := fun z hz => ⟨hsub hz, hne z hz⟩
    have hd : DifferentiableOn ℂ (logDeriv H) W' := by
      intro z hz
      have hA : AnalyticAt ℂ H z := hH.analyticAt (hW.mem_nhds hz.1)
      have : DifferentiableAt ℂ (fun w => deriv H w / H w) z :=
        (hA.deriv.differentiableAt).div hA.differentiableAt hz.2
      exact this.differentiableWithinAt
    have hcl : closure (Metric.ball c r) = Metric.closedBall c r :=
      closure_ball c hr.ne'
    rw [(hd.mono (hcl ▸ hsub')).diffContOnCl.circleIntegral_eq_zero hr.le]
    simp
  | succ n ih =>
    intro H W hW hsub hH hn Z hZ htop hsum
    obtain ⟨a, ha⟩ : Z.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hsum
    have ha' := (hZ a).1 ha
    have haW : W ∈ 𝓝 a := hW.mem_nhds (hsub (Metric.ball_subset_closedBall ha'.1))
    set H₁ := dslope H a
    have hH₁ : DifferentiableOn ℂ H₁ W := (Complex.differentiableOn_dslope haW).2 hH
    have hfac : ∀ z, H z = (z - a) * H₁ z := by
      intro z
      have := sub_smul_dslope H a z
      rw [ha'.2, sub_zero, smul_eq_mul] at this
      exact this.symm
    have hfacf : H = fun z => (z - a) * H₁ z := funext hfac
    have hAz : ∀ z ∈ W, AnalyticAt ℂ H₁ z := fun z hz => hH₁.analyticAt (hW.mem_nhds hz)
    have hlin : ∀ z, AnalyticAt ℂ (fun w : ℂ => w - a) z := fun z =>
      analyticAt_id.sub analyticAt_const
    have hordlin : ∀ z, analyticOrderAt (fun w : ℂ => w - a) z = if z = a then 1 else 0 := by
      intro z
      split_ifs with h
      · subst h
        have := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := z) (n := 1)
        simp only [pow_one] at this; exact this
      · rw [analyticOrderAt_eq_zero]; right; exact sub_ne_zero.2 h
    have hord : ∀ z ∈ W, analyticOrderAt H z =
        (if z = a then 1 else 0) + analyticOrderAt H₁ z := by
      intro z hz
      rw [hfacf]
      show analyticOrderAt ((fun w => w - a) * H₁) z = _
      rw [analyticOrderAt_mul (hlin z) (hAz z hz), hordlin]
    have hZW : ∀ z ∈ Z, z ∈ W := fun z hz =>
      hsub (Metric.ball_subset_closedBall ((hZ z).1 hz).1)
    have htop₁ : ∀ z ∈ Z, analyticOrderAt H₁ z ≠ ⊤ := by
      intro z hz h
      apply htop z hz
      rw [hord z (hZW z hz), h]; simp
    have hordNat : ∀ z ∈ Z, analyticOrderNatAt H z =
        (if z = a then 1 else 0) + analyticOrderNatAt H₁ z := by
      intro z hz
      have h1 := hord z (hZW z hz)
      have h2 : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
        Nat.cast_analyticOrderNatAt (htop z hz)
      have h3 : (analyticOrderNatAt H₁ z : ℕ∞) = analyticOrderAt H₁ z :=
        Nat.cast_analyticOrderNatAt (htop₁ z hz)
      have : (analyticOrderNatAt H z : ℕ∞) =
          ((if z = a then 1 else 0) + analyticOrderNatAt H₁ z : ℕ) := by
        rw [h2, h1, ← h3]; split_ifs <;> simp
      exact_mod_cast this
    have hsum₁ : ∑ z ∈ Z, analyticOrderNatAt H₁ z = n := by
      rw [Finset.sum_congr rfl hordNat, Finset.sum_add_distrib] at hsum
      simp [Finset.sum_ite_eq', ha] at hsum
      omega
    set Z₁ := Z.filter fun z => H₁ z = 0
    have hZ₁ : ∀ z, z ∈ Z₁ ↔ z ∈ Metric.ball c r ∧ H₁ z = 0 := by
      intro z
      simp only [Z₁, Finset.mem_filter, hZ z]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [hfac, h2, mul_zero]⟩, h2⟩
    have hsumZ₁ : ∑ z ∈ Z₁, analyticOrderNatAt H₁ z = n := by
      rw [← hsum₁]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun z hz hz₁ => ?_)
      have : H₁ z ≠ 0 := fun h => hz₁ (Finset.mem_filter.2 ⟨hz, h⟩)
      have h0 : analyticOrderAt H₁ z = 0 := analyticOrderAt_eq_zero.2 (Or.inr this)
      simp [analyticOrderNatAt, h0]
    have hn₁ : ∀ z ∈ Metric.sphere c r, H₁ z ≠ 0 := by
      intro z hz h; apply hn z hz; rw [hfac, h, mul_zero]
    have hrec := ih H₁ W hW hsub hH₁ hn₁ Z₁ hZ₁
      (fun z hz => htop₁ z (Finset.mem_filter.1 hz).1) hsumZ₁
    have hsph : ∀ z ∈ Metric.sphere c r, z ∈ W := fun z hz =>
      hsub (Metric.sphere_subset_closedBall hz)
    have hza : ∀ z ∈ Metric.sphere c r, z - a ≠ 0 := by
      intro z hz h
      have : z = a := sub_eq_zero.1 h
      subst this
      have h1 := Metric.mem_sphere.1 hz
      have h2 := Metric.mem_ball.1 ha'.1
      linarith
    have hEq : EqOn (logDeriv H) (fun z => (z - a)⁻¹ + logDeriv H₁ z) (Metric.sphere c r) := by
      intro z hz
      rw [hfacf, logDeriv_mul z (hza z hz) (hn₁ z hz) (by fun_prop)
        ((hAz z (hsph z hz)).differentiableAt)]
      congr 1
      rw [logDeriv_apply]
      simp
    rw [circleIntegral.integral_congr hr.le hEq]
    have hci₁ : CircleIntegrable (fun z => (z - a)⁻¹) c r :=
      ContinuousOn.circleIntegrable hr.le fun z hz =>
        ((continuous_id.sub continuous_const).continuousAt.inv₀ (hza z hz)).continuousWithinAt
    have hci₂ : CircleIntegrable (logDeriv H₁) c r := by
      refine ContinuousOn.circleIntegrable hr.le fun z hz => ?_
      have hA := hAz z (hsph z hz)
      have : ContinuousAt (fun w => deriv H₁ w / H₁ w) z :=
        hA.deriv.continuousAt.div hA.continuousAt (hn₁ z hz)
      exact this.continuousWithinAt
    rw [circleIntegral.integral_add hci₁ hci₂, circleIntegral.integral_sub_inv_of_mem_ball ha'.1,
      hrec]
    push_cast
    ring

/-- The argument principle with the zero count written as a finite sum over the open disc. -/
theorem circleIntegral_logDeriv_eq_finsum {c : ℂ} {r : ℝ} (hr : 0 < r) {W : Set ℂ}
    (hW : IsOpen W) (hsub : Metric.closedBall c r ⊆ W) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H W) (hn : ∀ z ∈ Metric.sphere c r, H z ≠ 0) :
    (∮ z in C(c, r), logDeriv H z) =
      2 * Real.pi * Complex.I * ((∑ᶠ z : Metric.ball c r, analyticOrderNatAt H z.val : ℕ) : ℂ) := by
  classical
  obtain ⟨htop, hfin⟩ := zeros_closedBall_finite hr hW hsub hH hn
  have hfin' : (Metric.ball c r ∩ H ⁻¹' {0}).Finite :=
    hfin.subset (inter_subset_inter_left _ Metric.ball_subset_closedBall)
  set Z := hfin'.toFinset
  have hZ : ∀ z, z ∈ Z ↔ z ∈ Metric.ball c r ∧ H z = 0 := by
    intro z; simp [Z]
  have hsum : (∑ᶠ z : Metric.ball c r, analyticOrderNatAt H z.val) =
      ∑ z ∈ Z, analyticOrderNatAt H z := by
    rw [finsum_subtype_eq_finsum_cond (fun z => z ∈ Metric.ball c r)]
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext z
    simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe, hZ]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, apply_eq_zero_of_analyticOrderNatAt_ne_zero h2⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [hsum]
  exact circleIntegral_logDeriv_eq_card hr _ H W hW hsub hH hn Z hZ
    (fun z hz => htop z (Metric.ball_subset_closedBall ((hZ z).1 hz).1)) rfl

/-- **Rouché's theorem on a closed disc.** If `F` has no zero on the boundary circle and
`‖G - F‖ < ‖F‖` there, then `F` and `G` have the same number of zeros in the open disc, counted
with multiplicity. The proof deforms `F` into `G` linearly; the argument principle shows that the
integer zero count is continuous along the deformation, hence constant. -/
theorem rouchClosedDisc (U : Set ℂ) (hU : IsOpen U) (F G : ℂ → ℂ)
    (hF : ContDiffOn ℂ 1 F U) (hG : ContDiffOn ℂ 1 G U)
    (c : ℂ) (r : ℝ) (hr : 0 < r) (hdisc : Metric.closedBall c r ⊆ U)
    (hn : ∀ z ∈ Metric.sphere c r, F z ≠ 0)
    (hlt : ∀ z ∈ Metric.sphere c r, ‖G z - F z‖ < ‖F z‖) :
    (∑ᶠ z : Metric.ball c r, analyticOrderNatAt F z.val) =
      ∑ᶠ z : Metric.ball c r, analyticOrderNatAt G z.val := by
  -- the boundary nonvanishing of `F` is implied by the strict inequality
  have _ := hn
  set s : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hs0 : ∀ t, 0 ≤ s t := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2.1
  have hs1 : ∀ t, s t ≤ 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2.2
  have hsc : Continuous s := continuous_subtype_val.comp continuous_projIcc
  set Ht : ℝ → ℂ → ℂ := fun t z => F z + (s t : ℂ) * (G z - F z)
  have hFd : DifferentiableOn ℂ F U := hF.differentiableOn one_ne_zero
  have hGd : DifferentiableOn ℂ G U := hG.differentiableOn one_ne_zero
  have hHd : ∀ t, DifferentiableOn ℂ (Ht t) U := fun t =>
    hFd.add (differentiableOn_const _ |>.mul (hGd.sub hFd))
  have hsph : ∀ z ∈ Metric.sphere c r, z ∈ U := fun z hz =>
    hdisc (Metric.sphere_subset_closedBall hz)
  have hHn : ∀ t, ∀ z ∈ Metric.sphere c r, Ht t z ≠ 0 := by
    intro t z hz h0
    have h1 : ‖F z‖ ≤ ‖(s t : ℂ) * (G z - F z)‖ := by
      have : F z = -((s t : ℂ) * (G z - F z)) := by
        simp only [Ht] at h0; linear_combination h0
      apply le_of_eq
      conv_lhs => rw [this]
      rw [norm_neg]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs0 t)] at h1
    have : s t * ‖G z - F z‖ ≤ ‖G z - F z‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hs1 t)
    exact absurd (hlt z hz) (not_lt.2 (h1.trans this))
  set N : ℝ → ℕ := fun t => ∑ᶠ z : Metric.ball c r, analyticOrderNatAt (Ht t) z.val
  have hI : ∀ t, (∮ z in C(c, r), logDeriv (Ht t) z) = 2 * Real.pi * Complex.I * (N t : ℂ) :=
    fun t => circleIntegral_logDeriv_eq_finsum hr hU hdisc (hHd t) (hHn t)
  -- the integrand, written with the derivatives of `F` and `G`
  set D : ℝ → ℂ → ℂ := fun t w =>
    (deriv F w + (s t : ℂ) * (deriv G w - deriv F w)) / Ht t w
  have hD : ∀ t, EqOn (logDeriv (Ht t)) (D t) (Metric.sphere c r) := by
    intro t w hw
    have hFw := (hFd.differentiableAt (hU.mem_nhds (hsph w hw)))
    have hGw := (hGd.differentiableAt (hU.mem_nhds (hsph w hw)))
    have : deriv (Ht t) w = deriv F w + (s t : ℂ) * (deriv G w - deriv F w) := by
      have h := (hFw.hasDerivAt.add ((hGw.hasDerivAt.sub hFw.hasDerivAt).const_mul (s t : ℂ)))
      exact h.deriv
    rw [logDeriv_apply, this]
  have hFc : ContinuousOn (deriv F) U := hF.continuousOn_deriv_of_isOpen hU le_rfl
  have hGc : ContinuousOn (deriv G) U := hG.continuousOn_deriv_of_isOpen hU le_rfl
  have hγ : ∀ θ, circleMap c r θ ∈ U := fun θ => hsph _ (circleMap_mem_sphere c hr.le θ)
  have hcont : Continuous fun t => ∮ z in C(c, r), D t z := by
    unfold circleIntegral
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hFγ : Continuous fun θ => F (circleMap c r θ) :=
      hFd.continuousOn.comp_continuous (continuous_circleMap c r) hγ
    have hGγ : Continuous fun θ => G (circleMap c r θ) :=
      hGd.continuousOn.comp_continuous (continuous_circleMap c r) hγ
    have hF'γ : Continuous fun θ => deriv F (circleMap c r θ) :=
      hFc.comp_continuous (continuous_circleMap c r) hγ
    have hG'γ : Continuous fun θ => deriv G (circleMap c r θ) :=
      hGc.comp_continuous (continuous_circleMap c r) hγ
    have hsc' : Continuous fun p : ℝ × ℝ => (s p.1 : ℂ) :=
      Complex.continuous_ofReal.comp (hsc.comp continuous_fst)
    show Continuous fun p : ℝ × ℝ => deriv (circleMap c r) p.2 • D p.1 (circleMap c r p.2)
    simp only [smul_eq_mul]
    refine Continuous.mul ?_ ?_
    · simp only [deriv_circleMap]
      exact ((continuous_circleMap 0 r).comp continuous_snd).mul continuous_const
    · refine Continuous.div ?_ ?_ ?_
      · exact (hF'γ.comp continuous_snd).add (hsc'.mul ((hG'γ.comp continuous_snd).sub
          (hF'γ.comp continuous_snd)))
      · exact (hFγ.comp continuous_snd).add (hsc'.mul ((hGγ.comp continuous_snd).sub
          (hFγ.comp continuous_snd)))
      · intro p
        exact hHn p.1 _ (circleMap_mem_sphere c hr.le p.2)
  have hNc : Continuous fun t => (N t : ℂ) := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (fun t => (N t : ℂ)) =
        fun t => (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, r), D t z := by
      funext t
      rw [← circleIntegral.integral_congr hr.le (hD t), hI t]
      field_simp
    rw [this]
    exact continuous_const.mul hcont
  have hloc : IsLocallyConstant N := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hev : ∀ᶠ y in 𝓝 t, ‖(N y : ℂ) - N t‖ < 1 := by
      filter_upwards [hNc.continuousAt.eventually (Metric.ball_mem_nhds ((N t : ℂ)) one_pos)]
        with y hy
      rwa [dist_eq_norm] at hy
    filter_upwards [hev] with y hy
    have : ((N y : ℤ) - N t : ℤ) = 0 := by
      have h1 : ‖(((N y : ℤ) - N t : ℤ) : ℂ)‖ < 1 := by push_cast; exact hy
      rw [Complex.norm_intCast] at h1
      have h2 : |((N y : ℤ) - N t : ℤ)| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.mp h2
    omega
  have h01 := hloc.apply_eq_of_preconnectedSpace 0 1
  have hH0 : Ht 0 = F := by
    funext z; simp [Ht, s, projIcc]
  have hH1 : Ht 1 = G := by
    funext z; simp [Ht, s, projIcc]
  simp only [N, hH0, hH1] at h01
  exact h01

end Rouche

section Coordinates

/-- The splitting `ℂⁿ⁺¹ = ℂⁿ × ℂ` by the last coordinate, as a linear equivalence. -/
def finSnocLinearEquiv (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun y := Fin.snoc y.1 y.2
  invFun x := (Fin.init x, x (Fin.last n))
  map_add' y y' := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  left_inv y := by simp
  right_inv x := Fin.snoc_init_self x

/-- The splitting `ℂⁿ⁺¹ = ℂⁿ × ℂ` by the last coordinate. -/
def finSnocCLE (n : ℕ) : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  (finSnocLinearEquiv n).toContinuousLinearEquiv

@[simp] theorem finSnocCLE_apply (n : ℕ) (y : (Fin n → ℂ) × ℂ) :
    finSnocCLE n y = Fin.snoc y.1 y.2 := rfl

@[simp] theorem finSnocCLE_symm_apply (n : ℕ) (x : Fin (n + 1) → ℂ) :
    (finSnocCLE n).symm x = (Fin.init x, x (Fin.last n)) := rfl

/-- Permutation of the coordinates of `ℂᵐ`. -/
def permCLE {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ σ).toContinuousLinearEquiv

@[simp] theorem permCLE_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (x : Fin m → ℂ) (i : Fin m) :
    permCLE σ x i = x (σ i) := rfl

end Coordinates

/-- The iterated derivatives of a holomorphic function are holomorphic. -/
theorem contDiffOn_iteratedFDeriv_of_one {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℂ 1 f U) (k : ℕ) : ContDiffOn ℂ 1 (iteratedFDeriv ℂ k f) U := by
  have hinf := ComplexManifold.contDiffOn_infty_of_one hU hf
  intro x hx
  refine ((hinf.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right ?_).contDiffWithinAt
  exact_mod_cast le_top

/-- **Regular patch of the zero set.** Let `f` be holomorphic on a connected open `U ⊂ ℂⁿ⁺¹`, not
identically zero, with a zero. At a zero `p` of minimal vanishing order `m`, some partial
derivative `g` of order `m - 1` vanishes on the zero set and has a nonzero first derivative; near
`p` its zero set is a holomorphic graph, and Rouché's theorem on the transversal discs shows that
every point of that graph is a zero of `f`. Straightening the graph gives the chart `ψ`. -/
theorem regularPatchZeroSet (n : ℕ) (U : Set (Fin (n+1) → ℂ)) (hU : IsOpen U)
    (hconn : IsPreconnected U) (f : (Fin (n+1) → ℂ) → ℂ)
    (hf : ContDiffOn ℂ 1 f U) (hne : ∃ x ∈ U, f x ≠ 0)
    (hz : ∃ x ∈ U, f x = 0) :
    ∃ p ∈ U, f p = 0 ∧ ∃ r : Fin (n+1) → ℝ, (∀ i, 0 < r i) ∧
      ∃ ψ : OpenPartialHomeomorph (Fin (n+1) → ℂ) (Fin (n+1) → ℂ),
        p ∈ ψ.source ∧ ψ.source ⊆ U ∧ ψ p = 0 ∧
        ψ.target = {w | ∀ i, ‖w i‖ < r i} ∧
        ContDiffOn ℂ 1 ψ ψ.source ∧ ContDiffOn ℂ 1 ψ.symm ψ.target ∧
        ψ '' {z ∈ ψ.source | f z = 0} = {w ∈ ψ.target | w (Fin.last n) = 0} := by
  classical
  -- a zero of minimal order
  obtain ⟨x₀, hx₀U, hx₀⟩ := hz
  have hex : ∃ m, ∃ x ∈ U, f x = 0 ∧ iteratedFDeriv ℂ m f x ≠ 0 := by
    obtain ⟨k, hk⟩ := exists_iteratedFDeriv_ne_zero hU hconn hf hne hx₀U
    exact ⟨k, x₀, hx₀U, hx₀, hk⟩
  obtain ⟨p, hpU, hp0, hpm⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ U, f x = 0 → ∀ k < Nat.find hex, iteratedFDeriv ℂ k f x = 0 :=
    fun x hx hfx k hk => by
      by_contra h; exact Nat.find_min hex hk ⟨x, hx, hfx, h⟩
  have hm0 : Nat.find hex ≠ 0 := by
    intro h; apply hpm; rw [h]; ext v; simp [hp0]
  obtain ⟨m', hm'⟩ : ∃ m', Nat.find hex = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  rw [hm'] at hpm hmin
  -- a nonzero partial derivative of order `m' + 1`
  set e := Pi.basisFun ℂ (Fin (n+1))
  obtain ⟨v, hv⟩ : ∃ v : Fin (m'+1) → Fin (n+1),
      iteratedFDeriv ℂ (m'+1) f p (fun k => e (v k)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hpm
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    exact Module.Basis.ext_multilinear (fun _ => e) (fun w => by simpa using h w)
  set j := v 0
  set u : Fin m' → (Fin (n+1) → ℂ) := fun k => e (v k.succ)
  set g : (Fin (n+1) → ℂ) → ℂ := fun x => iteratedFDeriv ℂ m' f x u with hgdef
  have hDm' := contDiffOn_iteratedFDeriv_of_one hU hf m'
  have hg : ContDiffOn ℂ 1 g U :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m' => Fin (n+1) → ℂ) ℂ u).contDiff.comp_contDiffOn
      hDm'
  have hgZ : ∀ x ∈ U, f x = 0 → g x = 0 := by
    intro x hx hfx; simp [g, hmin x hx hfx m' (by omega)]
  have hgp : fderiv ℂ g p (e j) ≠ 0 := by
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ m' f) p :=
      (hDm'.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hpU)
    have hfd : fderiv ℂ g p = (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m' => Fin (n+1) → ℂ)
        ℂ u).comp (fderiv ℂ (iteratedFDeriv ℂ m' f) p) :=
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin m' => Fin (n+1) → ℂ) ℂ u).hasFDerivAt.comp
        p hdiff.hasFDerivAt).fderiv
    rw [hfd]
    have h := iteratedFDeriv_succ_apply_left (𝕜 := ℂ) (f := f) (x := p) (fun k => e (v k))
    rw [h] at hv
    exact hv
  -- linear coordinates in which `e j` is the last direction
  set σ : Equiv.Perm (Fin (n+1)) := Equiv.swap j (Fin.last n)
  set L : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n+1) → ℂ) := (finSnocCLE n).trans (permCLE σ)
  have hL : ∀ y i, L y i = Fin.snoc (α := fun _ => ℂ) y.1 y.2 (σ i) := fun y i => rfl
  have hL01 : L (0, 1) = e j := by
    funext i
    rw [hL]
    simp only [e, Pi.basisFun_apply, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp [σ]
    · have hσ : σ i ≠ Fin.last n := by
        intro h
        have : i = σ (Fin.last n) := by rw [← h, Equiv.swap_apply_self]
        exact hij (by simpa [σ] using this)
      rw [if_neg hij]
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.2 hσ
      rw [← hk, Fin.snoc_castSucc]; rfl
  set Φ : (Fin n → ℂ) × ℂ → (Fin (n+1) → ℂ) := fun y => p + L y with hΦdef
  have hΦc : ContDiff ℂ 1 Φ := contDiff_const.add L.contDiff
  have hΦ0 : Φ 0 = p := by simp [Φ]
  set Ut : Set ((Fin n → ℂ) × ℂ) := Φ ⁻¹' U
  have hUt : IsOpen Ut := hU.preimage hΦc.continuous
  have h0Ut : (0 : (Fin n → ℂ) × ℂ) ∈ Ut := by simp [Ut, hΦ0, hpU]
  set ft : (Fin n → ℂ) × ℂ → ℂ := f ∘ Φ
  set gt : (Fin n → ℂ) × ℂ → ℂ := g ∘ Φ
  have hft : ContDiffOn ℂ 1 ft Ut := hf.comp hΦc.contDiffOn fun y hy => hy
  have hgt : ContDiffOn ℂ 1 gt Ut := hg.comp hΦc.contDiffOn fun y hy => hy
  -- the implicit graph of `gt = 0`
  have hgt00 : gt 0 = 0 := by
    show g (Φ 0) = 0
    rw [hΦ0]; exact hgZ p hpU hp0
  have hgtd : fderiv ℂ gt 0 (0, 1) ≠ 0 := by
    have hgd : DifferentiableAt ℂ g (Φ 0) := by
      rw [hΦ0]; exact (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hpU)
    have hΦd : HasFDerivAt Φ (L : (Fin n → ℂ) × ℂ →L[ℂ] (Fin (n+1) → ℂ)) 0 := by
      exact (L.hasFDerivAt (x := (0 : (Fin n → ℂ) × ℂ))).const_add p
    rw [(hgd.hasFDerivAt.comp 0 hΦd).fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [show ((0, 1) : (Fin n → ℂ) × ℂ) = (0, 1) from rfl, hL01, hΦ0]
    exact hgp
  obtain ⟨D', V, φ, hD', hV, hD'0, hV0, hD'V, hφ, hφ0, hφV, hgraph⟩ :=
    holomorphicImplicitGraph n Ut hUt gt hgt 0 h0Ut hgt00 hgtd
  simp only [Prod.fst_zero, Prod.snd_zero] at hD'0 hV0 hφ0
  have hzero_graph : ∀ z ∈ D', ∀ t ∈ V, ft (z, t) = 0 → t = φ z := by
    intro z hz t ht hft0
    have hmem : Φ (z, t) ∈ U := hD'V ⟨hz, ht⟩
    exact (hgraph z hz t ht).1 (hgZ _ hmem hft0)
  -- the transversal line through `p` meets the zero set only at `p`
  set F₀ : ℂ → ℂ := fun t => ft (0, t)
  set U₀ : Set ℂ := {t | ((0 : Fin n → ℂ), t) ∈ Ut}
  have hU₀ : IsOpen U₀ := hUt.preimage (continuous_const.prodMk continuous_id)
  have hF₀ : ContDiffOn ℂ 1 F₀ U₀ :=
    hft.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ht
  have h0U₀ : (0 : ℂ) ∈ U₀ := by
    show ((0 : Fin n → ℂ), (0 : ℂ)) ∈ Ut; exact h0Ut
  have hF₀a : AnalyticAt ℂ F₀ 0 :=
    (hF₀.differentiableOn one_ne_zero).analyticAt (hU₀.mem_nhds h0U₀)
  have hF₀0 : F₀ 0 = 0 := by
    show f (Φ (0, 0)) = 0
    rw [show ((0, 0) : (Fin n → ℂ) × ℂ) = 0 from rfl, hΦ0]; exact hp0
  have hF₀ne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F₀ t ≠ 0 := by
    rcases hF₀a.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F₀ t = 0 ∧ t ∈ V :=
        nhdsWithin_le_nhds (h.and (hV.mem_nhds hV0))
      obtain ⟨t, ⟨ht0, htV⟩, htne⟩ := (h2.and self_mem_nhdsWithin).exists
      have := hzero_graph 0 hD'0 t htV ht0
      rw [hφ0] at this
      exact htne this
    · exact h
  have hF₀ord : analyticOrderNatAt F₀ 0 ≠ 0 := by
    intro h
    rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h
    rcases h with h | h
    · rcases analyticOrderAt_eq_zero.1 h with h' | h'
      · exact h' hF₀a
      · exact h' hF₀0
    · rw [analyticOrderAt_eq_top] at h
      have h' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F₀ t = 0 := nhdsWithin_le_nhds h
      obtain ⟨t, ht0, htne⟩ := (h'.and hF₀ne).exists
      exact htne ht0
  -- a disc on whose boundary circle `F₀` does not vanish
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1
    ((eventually_nhdsWithin_iff.1 hF₀ne).and ((hV.mem_nhds hV0)))
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hρV : Metric.closedBall (0 : ℂ) ρ ⊆ V := fun t ht =>
    (hεP (lt_of_le_of_lt (Metric.mem_closedBall.1 ht) (half_lt_self hε))).2
  have hρne : ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, t ≠ 0 → F₀ t ≠ 0 := fun t ht =>
    (hεP (lt_of_le_of_lt (Metric.mem_closedBall.1 ht) (half_lt_self hε))).1
  have hρU₀ : ∀ z ∈ D', ∀ t ∈ Metric.closedBall (0 : ℂ) ρ, (z, t) ∈ Ut := fun z hz t ht =>
    hD'V ⟨hz, hρV ht⟩
  have hordz : ∀ (H : ℂ → ℂ) (x : ℂ), H x ≠ 0 → analyticOrderNatAt H x = 0 := by
    intro H x hx
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr hx)]
  -- the minimum of `‖F₀‖` on the circle
  have hsphc : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
  have hF₀cont : ContinuousOn F₀ (Metric.closedBall 0 ρ) :=
    hF₀.continuousOn.mono fun t ht => hρU₀ 0 hD'0 t ht
  obtain ⟨t₀, ht₀, hmint₀⟩ := hsphc.exists_isMinOn (NormedSpace.sphere_nonempty.2 hρ.le)
    (hF₀cont.norm.mono Metric.sphere_subset_closedBall)
  set μ := ‖F₀ t₀‖
  have hsph_ne : ∀ t ∈ Metric.sphere (0 : ℂ) ρ, F₀ t ≠ 0 := by
    intro t ht
    refine hρne t (Metric.sphere_subset_closedBall ht) ?_
    rintro rfl; simp at ht; linarith
  have hμ : 0 < μ := norm_pos_iff.2 (hsph_ne t₀ ht₀)
  -- uniform closeness of the parallel transversal lines
  have hev : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ∀ t ∈ Metric.sphere (0 : ℂ) ρ,
      ‖ft (z, t) - ft (0, t)‖ < μ := by
    refine hsphc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hmem : ((0 : Fin n → ℂ), t) ∈ Ut := hρU₀ 0 hD'0 t (Metric.sphere_subset_closedBall ht)
    have hc1 : ContinuousAt ft ((0 : Fin n → ℂ), t) :=
      hft.continuousOn.continuousAt (hUt.mem_nhds hmem)
    have hc2 : ContinuousAt (fun y : (Fin n → ℂ) × ℂ => ft (0, y.2)) ((0 : Fin n → ℂ), t) :=
      ContinuousAt.comp (g := ft) hc1 (continuous_const.prodMk continuous_snd).continuousAt
    have hq := hc1.sub hc2
    have := hq.eventually (Metric.ball_mem_nhds _ hμ)
    filter_upwards [this] with y hy
    simpa [dist_eq_norm] using hy
  -- every graph point near `0` is a zero of `ft`
  have hgraph_zero : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ft (z, φ z) = 0 := by
    filter_upwards [hev, hD'.mem_nhds hD'0] with z hz hzD
    set G : ℂ → ℂ := fun t => ft (z, t)
    set U₁ : Set ℂ := U₀ ∩ {t | (z, t) ∈ Ut}
    have hU₁ : IsOpen U₁ := hU₀.inter (hUt.preimage (continuous_const.prodMk continuous_id))
    have hG : ContDiffOn ℂ 1 G U₁ :=
      (hft.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ht.2)
    have hball : Metric.closedBall (0 : ℂ) ρ ⊆ U₁ := fun t ht =>
      ⟨hρU₀ 0 hD'0 t ht, hρU₀ z hzD t ht⟩
    have hR := rouchClosedDisc U₁ hU₁ F₀ G (hF₀.mono inter_subset_left) hG 0 ρ hρ hball
      hsph_ne (fun t ht => lt_of_lt_of_le (hz t ht) (hmint₀ ht))
    have hNF : (∑ᶠ x : Metric.ball (0 : ℂ) ρ, analyticOrderNatAt F₀ x.val) =
        analyticOrderNatAt F₀ 0 := by
      refine finsum_eq_single (fun x : Metric.ball (0 : ℂ) ρ => analyticOrderNatAt F₀ x.val)
        ⟨0, Metric.mem_ball_self hρ⟩ fun x hx => hordz F₀ x.val ?_
      refine hρne x.val (Metric.ball_subset_closedBall x.2) fun h => hx ?_
      exact Subtype.ext h
    obtain ⟨t₁, ht₁, hGt₁⟩ : ∃ t ∈ Metric.ball (0 : ℂ) ρ, G t = 0 := by
      by_contra hno
      push Not at hno
      have : (∑ᶠ x : Metric.ball (0 : ℂ) ρ, analyticOrderNatAt G x.val) = 0 :=
        finsum_eq_zero_of_forall_eq_zero fun x => hordz G x.val (hno x.val x.2)
      rw [← hR, hNF] at this
      exact hF₀ord this
    have ht₁V : t₁ ∈ V := hρV (Metric.ball_subset_closedBall ht₁)
    have := hzero_graph z hzD t₁ ht₁V hGt₁
    rw [← this]; exact hGt₁
  -- a polydisc of parameters on which the graph lies in the zero set and stays small
  have hφc : ContinuousOn φ D' := hφ.continuousOn
  have hφsmall : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), ‖φ z‖ < ρ / 2 := by
    have := (hφc.continuousAt (hD'.mem_nhds hD'0)).eventually
      (Metric.ball_mem_nhds (φ 0) (half_pos hρ))
    filter_upwards [this] with z hz
    simpa [hφ0, dist_eq_norm] using hz
  obtain ⟨ε', hε', hε'P⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ D' from hD'.mem_nhds hD'0).and
      (hgraph_zero.and hφsmall))
  set P' : Set (Fin n → ℂ) := Metric.ball 0 ε'
  have hP'D : ∀ z ∈ P', z ∈ D' := fun z hz => (hε'P hz).1
  have hP'zero : ∀ z ∈ P', ft (z, φ z) = 0 := fun z hz => (hε'P hz).2.1
  have hP'small : ∀ z ∈ P', ‖φ z‖ < ρ / 2 := fun z hz => (hε'P hz).2.2
  -- the radii and the polydisc
  set r : Fin (n+1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ : Fin n => ε') (ρ / 2)
  have hr : ∀ i, 0 < r i := by
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · show 0 < Fin.snoc (α := fun _ => ℝ) (fun _ : Fin n => ε') (ρ / 2) (Fin.last n)
      rw [Fin.snoc_last]; exact half_pos hρ
    · show 0 < Fin.snoc (α := fun _ => ℝ) (fun _ : Fin n => ε') (ρ / 2) k.castSucc
      rw [Fin.snoc_castSucc]; exact hε'
  set T : Set (Fin (n+1) → ℂ) := {w | ∀ i, ‖w i‖ < r i}
  set J := finSnocCLE n
  have hJs : ∀ w, J.symm w = (Fin.init w, w (Fin.last n)) := fun w => rfl
  have hJ : ∀ y, J y = Fin.snoc (α := fun _ => ℂ) y.1 y.2 := fun y => rfl
  set B : Set ((Fin n → ℂ) × ℂ) := {y | y.1 ∈ P' ∧ ‖y.2‖ < ρ / 2}
  have hTB : ∀ w, w ∈ T ↔ J.symm w ∈ B := by
    intro w
    simp only [T, B, P', hJs, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff hε', Fin.forall_fin_succ', mem_ofPred_eq]
    simp [r, Fin.init]
  set A : Set ((Fin n → ℂ) × ℂ) := {y | y.1 ∈ P' ∧ ‖y.2 - φ y.1‖ < ρ / 2}
  set Φi : (Fin (n+1) → ℂ) → (Fin n → ℂ) × ℂ := fun x => L.symm (x - p)
  have hΦΦi : ∀ x, Φ (Φi x) = x := by intro x; simp [Φ, Φi]
  have hΦiΦ : ∀ y, Φi (Φ y) = y := by intro y; simp [Φ, Φi]
  have hΦic : ContDiff ℂ 1 Φi := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  set sh : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun y => (y.1, y.2 - φ y.1)
  set shi : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun y => (y.1, y.2 + φ y.1)
  have hsh : ContDiffOn ℂ 1 sh {y | y.1 ∈ D'} :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub (hφ.comp contDiffOn_fst fun y hy => hy))
  have hshi : ContDiffOn ℂ 1 shi {y | y.1 ∈ D'} :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hφ.comp contDiffOn_fst fun y hy => hy))
  set S : Set (Fin (n+1) → ℂ) := Φi ⁻¹' A
  have hA : IsOpen A := by
    have h1 : IsOpen {y : (Fin n → ℂ) × ℂ | y.1 ∈ P'} :=
      Metric.isOpen_ball.preimage continuous_fst
    have h2 : ContinuousOn (fun y : (Fin n → ℂ) × ℂ => ‖y.2 - φ y.1‖) {y | y.1 ∈ P'} :=
      (continuous_snd.continuousOn.sub (hφc.comp continuous_fst.continuousOn
        fun y hy => hP'D _ hy)).norm
    exact h2.isOpen_inter_preimage h1 isOpen_Iio
  have hT : IsOpen T := by
    have : T = ⋂ i, {w : Fin (n+1) → ℂ | ‖w i‖ < r i} := by ext w; simp [T]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const
  have hAD : ∀ y ∈ A, y.1 ∈ D' := fun y hy => hP'D _ hy.1
  have hBD : ∀ y ∈ B, y.1 ∈ D' := fun y hy => hP'D _ hy.1
  let ψ : OpenPartialHomeomorph (Fin (n+1) → ℂ) (Fin (n+1) → ℂ) :=
    { toFun := fun x => J (sh (Φi x))
      invFun := fun w => Φ (shi (J.symm w))
      source := S
      target := T
      map_source' := by
        intro x hx
        rw [hTB, ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨hx.1, hx.2⟩
      map_target' := by
        intro w hw
        rw [hTB] at hw
        show Φi (Φ (shi (J.symm w))) ∈ A
        rw [hΦiΦ]
        refine ⟨hw.1, ?_⟩
        simpa [shi] using hw.2
      left_inv' := by
        intro x _
        simp only [ContinuousLinearEquiv.symm_apply_apply, sh, shi, sub_add_cancel]
        exact hΦΦi x
      right_inv' := by
        intro w _
        simp only [hΦiΦ, sh, shi, add_sub_cancel_right]
        exact J.apply_symm_apply w
      open_source := hA.preimage hΦic.continuous
      open_target := hT
      continuousOn_toFun := by
        refine J.continuous.comp_continuousOn ?_
        exact hsh.continuousOn.comp hΦic.continuous.continuousOn fun x hx => hAD _ hx
      continuousOn_invFun := by
        refine hΦc.continuous.comp_continuousOn ?_
        exact hshi.continuousOn.comp J.symm.continuous.continuousOn fun w hw =>
          hBD _ ((hTB w).1 hw) }
  have hψ : ∀ x, ψ x = J (sh (Φi x)) := fun x => rfl
  have hψs : ∀ w, ψ.symm w = Φ (shi (J.symm w)) := fun w => rfl
  have hΦi_p : Φi p = 0 := by simp [Φi]
  refine ⟨p, hpU, hp0, r, hr, ψ, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · show Φi p ∈ A
    rw [hΦi_p]
    refine ⟨Metric.mem_ball_self hε', ?_⟩
    simp [hφ0, half_pos hρ]
  · intro x hx
    have hy : Φi x ∈ A := hx
    have h1 : (Φi x).1 ∈ D' := hAD _ hy
    have h2 : (Φi x).2 ∈ V := by
      apply hρV
      rw [Metric.mem_closedBall, dist_zero_right]
      have := norm_add_le ((Φi x).2 - φ (Φi x).1) (φ (Φi x).1)
      rw [sub_add_cancel] at this
      linarith [hy.2, hP'small _ hy.1]
    have := hD'V (show Φi x ∈ D' ×ˢ V from ⟨h1, h2⟩)
    simpa [Ut, hΦΦi] using this
  · rw [hψ, hΦi_p]
    simp [sh, hφ0]
  · exact J.contDiff.comp_contDiffOn (hsh.comp hΦic.contDiffOn fun x hx => hAD _ hx)
  · exact hΦc.comp_contDiffOn (hshi.comp J.symm.contDiff.contDiffOn fun w hw =>
      hBD _ ((hTB w).1 hw))
  · ext w
    constructor
    · rintro ⟨x, ⟨hxS, hfx⟩, rfl⟩
      refine ⟨ψ.map_source hxS, ?_⟩
      have hy : Φi x ∈ A := hxS
      have hft0 : ft (Φi x) = 0 := by simpa [ft, hΦΦi] using hfx
      have h2 : (Φi x).2 ∈ V := by
        apply hρV
        rw [Metric.mem_closedBall, dist_zero_right]
        have := norm_add_le ((Φi x).2 - φ (Φi x).1) (φ (Φi x).1)
        rw [sub_add_cancel] at this
        linarith [hy.2, hP'small _ hy.1]
      have := hzero_graph _ (hAD _ hy) _ h2 hft0
      rw [hψ]
      simp [sh, J, this]
    · rintro ⟨hwT, hw0⟩
      refine ⟨ψ.symm w, ⟨ψ.map_target hwT, ?_⟩, ψ.right_inv hwT⟩
      rw [hψs]
      have hb := (hTB w).1 hwT
      have : J.symm w = ((J.symm w).1, 0) := by
        simp [J, hw0]
      have hz := hP'zero _ hb.1
      show f (Φ (shi (J.symm w))) = 0
      simpa [shi, J, hw0, ft] using hz

section Osgood

/-- An injective linear map between spaces of the same finite dimension is bijective. -/
theorem bijective_of_injective_of_finrank_eq {E : Type u} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {F : Type v} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (h : Module.finrank ℂ E = Module.finrank ℂ F) (A : E →ₗ[ℂ] F) (hA : Injective A) :
    Bijective A :=
  (LinearMap.linearEquivOfInjective A hA h).bijective

/-- The statement of the injectivity theorem in a fixed dimension `n`, for spaces in `Type`. -/
def InjectiveDerivativeStatement (n : ℕ) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
    Module.finrank ℂ E = n → Module.finrank ℂ F = n →
    ∀ (U : Set E), IsOpen U → ∀ f : E → F, ContDiffOn ℂ 1 f U → InjOn f U →
    ∀ x ∈ U, Injective (fderiv ℂ f x)

/-- **Critical points have zero differential.** If the injectivity theorem holds in dimension
`n`, then an injective holomorphic map between `(n + 1)`-dimensional spaces whose differential
at `x` is nonzero has injective differential at `x`: a component with nonzero differential is a
local coordinate, and the remaining components on each of its level slices form an injective map
in dimension `n`. -/
theorem injective_fderiv_of_ne_zero (n : ℕ) (ih : InjectiveDerivativeStatement n)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hE : Module.finrank ℂ E = n + 1) (hF : Module.finrank ℂ F = n + 1)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℂ 1 f U) (hi : InjOn f U)
    {x : E} (hx : x ∈ U) (hne : fderiv ℂ f x ≠ 0) : Injective (fderiv ℂ f x) := by
  classical
  set A := fderiv ℂ f x with hAdef
  have hfd : ∀ z ∈ U, HasFDerivAt f (fderiv ℂ f z) z := fun z hz =>
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  -- a functional on `F` not vanishing on the range of `A`
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra h; push Not at h; exact hne (ContinuousLinearMap.ext h)
  obtain ⟨μ, hμ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hv
  set dφ : E →L[ℂ] ℂ := μ.comp A
  set v₀ : E := (dφ v)⁻¹ • v
  have hv₀ : dφ v₀ = 1 := by
    simp only [v₀, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hμ
  set w₀ : F := A v₀
  have hw₀ : μ w₀ = 1 := hv₀
  -- the kernels and the two projections
  set H : Submodule ℂ E := LinearMap.ker (dφ : E →ₗ[ℂ] ℂ)
  set H' : Submodule ℂ F := LinearMap.ker (μ : F →ₗ[ℂ] ℂ)
  have hfr : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ℓ : V →ₗ[ℂ] ℂ) (z : V), ℓ z = 1 →
      Module.finrank ℂ (LinearMap.ker ℓ) + 1 = Module.finrank ℂ V := by
    intro V _ _ _ ℓ z hz
    have hr : LinearMap.range ℓ = ⊤ := by
      rw [LinearMap.range_eq_top]; intro c; exact ⟨c • z, by simp [hz]⟩
    have := LinearMap.finrank_range_add_finrank_ker ℓ
    rw [hr, finrank_top, Module.finrank_self] at this
    omega
  have hH : Module.finrank ℂ H = n := by
    have h := hfr (dφ : E →ₗ[ℂ] ℂ) v₀ hv₀
    change Module.finrank ℂ H + 1 = _ at h
    omega
  have hH' : Module.finrank ℂ H' = n := by
    have h := hfr (μ : F →ₗ[ℂ] ℂ) w₀ hw₀
    change Module.finrank ℂ H' + 1 = _ at h
    omega
  set PH : E →L[ℂ] H := (ContinuousLinearMap.id ℂ E - (dφ.smulRight v₀)).codRestrict H
    (fun z => by simp [H, hv₀])
  have hPH : ∀ z, (PH z : E) = z - dφ z • v₀ := fun z => rfl
  set Q : F →L[ℂ] H' := (ContinuousLinearMap.id ℂ F - (μ.smulRight w₀)).codRestrict H'
    (fun z => by simp [H', hw₀])
  have hQ : ∀ z, (Q z : F) = z - μ z • w₀ := fun z => rfl
  -- the coordinates `Θ z = (μ (f z), PH (z - x))`
  set Θ : E → ℂ × H := fun z => (μ (f z), PH (z - x))
  have hΘc : ContDiffOn ℂ 1 Θ U :=
    (μ.contDiff.comp_contDiffOn hf).prodMk
      (PH.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  set dΘ : E →L[ℂ] ℂ × H := dφ.prod PH
  have hΘd : HasFDerivAt Θ dΘ x := by
    have h1 : HasFDerivAt (fun z => μ (f z)) dφ x := μ.hasFDerivAt.comp x (hfd x hx)
    have h2 : HasFDerivAt (fun z => PH (z - x)) (PH : E →L[ℂ] H) x :=
      (PH.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).congr_fderiv (by ext; simp)
    exact h1.prodMk h2
  have hdΘi : Injective dΘ := by
    intro z z' hzz'
    have h1 : dφ z = dφ z' := congrArg Prod.fst hzz'
    have h2 : (PH z : E) = PH z' := congrArg (fun y => (y.2 : E)) hzz'
    rw [hPH, hPH, h1] at h2
    exact sub_left_injective h2
  have hdimΘ : Module.finrank ℂ E = Module.finrank ℂ (ℂ × H) := by
    rw [Module.finrank_prod, Module.finrank_self, hH, hE]; ring
  set eΘ : E ≃L[ℂ] ℂ × H :=
    (LinearMap.linearEquivOfInjective (dΘ : E →ₗ[ℂ] ℂ × H) hdΘi hdimΘ).toContinuousLinearEquiv
  have heΘ : fderiv ℂ Θ x = eΘ.toContinuousLinearMap := by
    rw [hΘd.fderiv]; rfl
  obtain ⟨θ, hθ, hxθ, hθU, -, hθs, -⟩ := exists_holomorphic_localInverse hU hΘc hx eΘ heΘ
  -- the map in the new coordinates
  set G : ℂ × H → F := fun y => f (θ.symm y)
  have hGc : ContDiffOn ℂ 1 G θ.target :=
    hf.comp hθs fun y hy => hθU (θ.map_target hy)
  have hGi : InjOn G θ.target := by
    intro y hy y' hy' h
    have := hi (hθU (θ.map_target hy)) (hθU (θ.map_target hy')) h
    rw [← θ.right_inv hy, ← θ.right_inv hy', this]
  have hμG : ∀ y ∈ θ.target, μ (G y) = y.1 := by
    intro y hy
    have := θ.right_inv hy
    rw [hθ] at this
    exact congrArg Prod.fst this
  set y₀ := Θ x
  have hy₀ : y₀ ∈ θ.target := by
    show Θ x ∈ θ.target
    rw [← hθ]; exact θ.map_source hxθ
  have hy₀2 : y₀.2 = 0 := by simp [y₀, Θ]
  have hGd : HasFDerivAt G (fderiv ℂ G y₀) y₀ :=
    ((hGc.differentiableOn one_ne_zero).differentiableAt (θ.open_target.mem_nhds hy₀)).hasFDerivAt
  -- the slice map through `y₀`
  set T : Set H := {h | (y₀.1, h) ∈ θ.target}
  have hT : IsOpen T := θ.open_target.preimage (continuous_const.prodMk continuous_id)
  set S : H → H' := fun h => Q (G (y₀.1, h))
  have hSc : ContDiffOn ℂ 1 S T :=
    Q.contDiff.comp_contDiffOn (hGc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun h hh => hh)
  have hSi : InjOn S T := by
    intro h hh h' hh' hS
    have e1 : G (y₀.1, h) = (Q (G (y₀.1, h)) : F) + μ (G (y₀.1, h)) • w₀ := by
      rw [hQ]; abel
    have e2 : G (y₀.1, h') = (Q (G (y₀.1, h')) : F) + μ (G (y₀.1, h')) • w₀ := by
      rw [hQ]; abel
    have hG : G (y₀.1, h) = G (y₀.1, h') := by
      rw [e1, e2, hμG _ hh, hμG _ hh']
      simp only [S] at hS
      rw [hS]
    exact congrArg Prod.snd (hGi hh hh' hG)
  have h0T : (0 : H) ∈ T := by
    show (y₀.1, (0 : H)) ∈ θ.target
    rw [← hy₀2]; exact hy₀
  have hSinj := ih H H' hH hH' T hT S hSc hSi 0 h0T
  -- the differential of `G` at `y₀` is injective
  have hfst : ∀ δ : ℂ × H, μ (fderiv ℂ G y₀ δ) = δ.1 := by
    have hev : (fun y => μ (G y)) =ᶠ[𝓝 y₀] Prod.fst :=
      Filter.eventuallyEq_of_mem (θ.open_target.mem_nhds hy₀) hμG
    have h1 := (μ.hasFDerivAt.comp y₀ hGd)
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have h3 : fderiv ℂ Prod.fst y₀ = ContinuousLinearMap.fst ℂ ℂ H :=
      (hasFDerivAt_fst).fderiv
    intro δ
    have := congrArg (fun L => L δ) (h2.fderiv.symm.trans h3)
    simpa using this
  have hSd : fderiv ℂ S 0 = Q.comp ((fderiv ℂ G y₀).comp (ContinuousLinearMap.inr ℂ ℂ H)) := by
    have hin : HasFDerivAt (fun h : H => (y₀.1, h)) (ContinuousLinearMap.inr ℂ ℂ H) 0 := by
      exact (hasFDerivAt_const (𝕜 := ℂ) y₀.1 (0 : H)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (0 : H))
    have hG0 : HasFDerivAt G (fderiv ℂ G y₀) (y₀.1, (0 : H)) := by
      have : (y₀.1, (0 : H)) = y₀ := by rw [← hy₀2]
      rw [this]; exact hGd
    exact (Q.hasFDerivAt.comp (0 : H) (hG0.comp (0 : H) hin)).fderiv
  have hGinj : Injective (fderiv ℂ G y₀) := by
    refine (injective_iff_map_eq_zero (fderiv ℂ G y₀)).2 fun δ hδ => ?_
    have h1 : δ.1 = 0 := by rw [← hfst δ]; simp [hδ]
    have h2 : fderiv ℂ S 0 δ.2 = 0 := by
      rw [hSd]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.inr_apply]
      have : ((0 : ℂ), δ.2) = δ := by rw [← h1]
      rw [this]
      exact_mod_cast congrArg Q hδ |>.trans (map_zero Q)
    have h3 : δ.2 = 0 := hSinj (by rw [h2, map_zero])
    exact Prod.ext h1 h3
  -- back to `f`
  have hfG : f =ᶠ[𝓝 x] fun z => G (Θ z) := by
    refine Filter.eventuallyEq_of_mem (θ.open_source.mem_nhds hxθ) fun z hz => ?_
    show f z = f (θ.symm (Θ z))
    rw [← hθ, θ.left_inv hz]
  have hcomp := hGd.comp x hΘd
  rw [hAdef, hfG.fderiv_eq, show (fun z => G (Θ z)) = G ∘ Θ from rfl, hcomp.fderiv]
  exact hGinj.comp hdΘi

/-- The determinant of a holomorphic family of matrices is holomorphic. -/
theorem contDiffOn_det_family {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {N : ℕ} {s : Set E} (M : E → Matrix (Fin N) (Fin N) ℂ)
    (h : ∀ i j, ContDiffOn ℂ 1 (fun z => M z i j) s) :
    ContDiffOn ℂ 1 (fun z => (M z).det) s := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

/-- An injective linear endomorphism of `ℂᵐ` is exactly one with nonzero determinant. -/
theorem injective_iff_det_ne_zero {m : ℕ} (A : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) :
    Injective A ↔ LinearMap.det (A : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  constructor
  · intro h
    exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  · exact fun h => h.1

/-- The injectivity theorem in coordinates `ℂⁿ⁺¹`, assuming it in dimension `n`: at a critical
point the differential vanishes; in dimension one this contradicts the one-variable theorem, and
otherwise the Jacobian determinant either vanishes on a ball, making the map constant there, or
has a regular zero-set patch of positive dimension on which the map is constant. -/
theorem injective_fderiv_coord (n : ℕ) (ih : InjectiveDerivativeStatement n)
    {U : Set (Fin (n+1) → ℂ)} (hU : IsOpen U) {f : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)}
    (hf : ContDiffOn ℂ 1 f U) (hi : InjOn f U) {x₀ : Fin (n+1) → ℂ} (hx₀ : x₀ ∈ U) :
    Injective (fderiv ℂ f x₀) := by
  classical
  have hdim : Module.finrank ℂ (Fin (n+1) → ℂ) = n + 1 := Module.finrank_fin_fun ℂ
  -- critical points have vanishing differential
  have hcrit : ∀ z ∈ U, ¬ Injective (fderiv ℂ f z) → fderiv ℂ f z = 0 := by
    intro z hz hnz
    by_contra h
    exact hnz (injective_fderiv_of_ne_zero n ih hdim hdim hU hf hi hz h)
  have hfd : ∀ z ∈ U, DifferentiableAt ℂ f z := fun z hz =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  by_contra hx
  have hA0 := hcrit x₀ hx₀ hx
  cases n with
  | zero =>
    -- dimension one
    set ι : ℂ → (Fin 1 → ℂ) := fun t _ => t
    have hι : ∀ t, HasFDerivAt ι (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ) t :=
      fun t => hasFDerivAt_pi.2 fun _ => hasFDerivAt_id t
    set U₁ : Set ℂ := ι ⁻¹' U
    have hU₁ : IsOpen U₁ := hU.preimage (continuous_pi fun _ => continuous_id)
    set f₁ : ℂ → ℂ := fun t => f (ι t) 0
    have hιx : ι (x₀ 0) = x₀ := by funext i; rw [Fin.fin_one_eq_zero i]
    have hf₁ : ContDiffOn ℂ 1 f₁ U₁ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).contDiff.comp_contDiffOn
        (hf.comp (contDiff_pi.2 fun _ => contDiff_id).contDiffOn fun t ht => ht))
    have hi₁ : InjOn f₁ U₁ := by
      intro t ht t' ht' h
      have : f (ι t) = f (ι t') := by funext i; rw [Fin.fin_one_eq_zero i]; exact h
      have := hi ht ht' this
      exact congrFun this 0
    have hx₁ : x₀ 0 ∈ U₁ := by show ι (x₀ 0) ∈ U; rw [hιx]; exact hx₀
    have hd := oneVariableInjectiveDerivative U₁ hU₁ f₁ hf₁ hi₁ (x₀ 0) hx₁
    apply hd
    have hfx : HasFDerivAt f (fderiv ℂ f x₀) (ι (x₀ 0)) := by
      rw [hιx]; exact (hfd x₀ hx₀).hasFDerivAt
    have := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.comp
      (x₀ 0) (hfx.comp (x₀ 0) (hι (x₀ 0)))).hasDerivAt
    show deriv (⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) ∘ f ∘ ι)
      (x₀ 0) = 0
    rw [this.deriv, hA0]
    simp
  | succ k =>
    -- dimension at least two: the Jacobian determinant
    set δ : (Fin (k+2) → ℂ) → ℂ := fun z =>
      LinearMap.det (fderiv ℂ f z : (Fin (k+2) → ℂ) →ₗ[ℂ] (Fin (k+2) → ℂ))
    have hinf := ComplexManifold.contDiffOn_infty_of_one hU hf
    have hf' : ContDiffOn ℂ 1 (fderiv ℂ f) U :=
      hinf.fderiv_of_isOpen hU (WithTop.coe_le_coe.2 le_top)
    have hδc : ContDiffOn ℂ 1 δ U := by
      have : δ = fun z => (LinearMap.toMatrix'
          (fderiv ℂ f z : (Fin (k+2) → ℂ) →ₗ[ℂ] (Fin (k+2) → ℂ))).det := by
        funext z; rw [LinearMap.det_toMatrix']
      rw [this]
      refine contDiffOn_det_family _ fun i j => ?_
      simp only [LinearMap.toMatrix'_apply]
      have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k+2) => ℂ) i).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.apply ℂ (Fin (k+2) → ℂ)
          (Pi.single j 1)).contDiff.comp_contDiffOn hf')
      exact this
    have hδ0 : ∀ z ∈ U, δ z = 0 → fderiv ℂ f z = 0 := by
      intro z hz h
      refine hcrit z hz fun hinj => ?_
      exact (injective_iff_det_ne_zero _).1 hinj h
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
    set B := Metric.ball x₀ R
    have hBU : B ⊆ U := hRU
    have hconst : ∀ (S : Set (Fin (k+2) → ℂ)) (g : (Fin (k+2) → ℂ) → (Fin (k+2) → ℂ)),
        Convex ℝ S → (∀ w ∈ S, DifferentiableAt ℂ g w) → (∀ w ∈ S, fderiv ℂ g w = 0) →
        ∀ w ∈ S, ∀ w' ∈ S, g w = g w' := by
      intro S g hS hg hg0 w hw w' hw'
      have := hS.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (C := 0) hg
        (fun y hy => by rw [hg0 y hy, norm_zero]) hw' hw
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      exact this
    by_cases hall : ∀ z ∈ B, δ z = 0
    · -- `f` is constant on the ball
      set w := x₀ + (R / 2 : ℂ) • (Pi.single 0 1 : Fin (k+2) → ℂ)
      have hw : w ∈ B := by
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_smul]
        have : ‖(Pi.single 0 1 : Fin (k+2) → ℂ)‖ = 1 := by
          rw [Pi.norm_single, norm_one]
        rw [this, mul_one, Complex.norm_div, Complex.norm_real, Complex.norm_ofNat,
          Real.norm_eq_abs, abs_of_pos hR]
        linarith
      have hx₀B : x₀ ∈ B := Metric.mem_ball_self hR
      have heq := hconst B f (convex_ball x₀ R) (fun y hy => hfd y (hBU hy))
        (fun y hy => hδ0 y (hBU hy) (hall y hy)) x₀ hx₀B w hw
      have := hi (hBU hx₀B) (hBU hw) heq
      have h2 : (R / 2 : ℂ) • (Pi.single 0 1 : Fin (k+2) → ℂ) = 0 := by
        have : x₀ + (R / 2 : ℂ) • (Pi.single 0 1 : Fin (k+2) → ℂ) = x₀ + 0 := by
          rw [add_zero]; exact this.symm
        exact add_left_cancel this
      have h3 := congrFun h2 0
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h3
      have : (R / 2 : ℂ) ≠ 0 := by
        simp [hR.ne']
      exact this h3
    · push Not at hall
      obtain ⟨z₁, hz₁B, hz₁⟩ := hall
      obtain ⟨p, hpB, hp0, r, hr, ψ, hpψ, hψB, hψp, hψT, -, hψs, hψZ⟩ :=
        regularPatchZeroSet (k+1) B Metric.isOpen_ball (convex_ball x₀ R).isPreconnected δ
          (hδc.mono hBU) ⟨z₁, hz₁B, hz₁⟩
          ⟨x₀, Metric.mem_ball_self hR, by
            show δ x₀ = 0
            simp only [δ, hA0]; simp⟩
      set S : Set (Fin (k+2) → ℂ) := {w ∈ ψ.target | w (Fin.last (k+1)) = 0}
      have hSconv : Convex ℝ S := by
        have h1 : Convex ℝ ψ.target := by
          rw [hψT]
          have : {w : Fin (k+2) → ℂ | ∀ i, ‖w i‖ < r i} =
              ⋂ i, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+2) => ℂ) i) ⁻¹'
                Metric.ball 0 (r i) := by
            ext w; simp
          rw [this]
          exact convex_iInter fun i => (convex_ball 0 (r i)).linear_preimage _
        have h2 : Convex ℝ {w : Fin (k+2) → ℂ | w (Fin.last (k+1)) = 0} :=
          (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+2) => ℂ)
            (Fin.last (k+1)))).convex
        exact h1.inter h2
      set g := fun w => f (ψ.symm w)
      have hgd : ∀ w ∈ ψ.target, HasFDerivAt g ((fderiv ℂ f (ψ.symm w)).comp
          (fderiv ℂ ψ.symm w)) w := by
        intro w hw
        have h1 := (hfd _ (hBU (hψB (ψ.map_target hw)))).hasFDerivAt
        have h2 := ((hψs.differentiableOn one_ne_zero).differentiableAt
          (ψ.open_target.mem_nhds hw)).hasFDerivAt
        exact h1.comp w h2
      have hzero : ∀ w ∈ S, fderiv ℂ f (ψ.symm w) = 0 := by
        intro w hw
        have hw' : w ∈ ψ '' {z ∈ ψ.source | δ z = 0} := by rw [hψZ]; exact hw
        obtain ⟨z, ⟨hzs, hz0⟩, rfl⟩ := hw'
        rw [ψ.left_inv hzs]
        exact hδ0 z (hBU (hψB hzs)) hz0
      have hgeq := hconst S g hSconv (fun w hw => (hgd w hw.1).differentiableAt)
        (fun w hw => by rw [(hgd w hw.1).fderiv, hzero w hw, ContinuousLinearMap.zero_comp])
      -- two distinct points of the slab
      have h0 : (0 : Fin (k+2) → ℂ) ∈ S := by
        refine ⟨?_, rfl⟩
        rw [← hψp]; exact ψ.map_source hpψ
      set w₂ : Fin (k+2) → ℂ := Pi.single 0 ((r 0 / 2 : ℝ) : ℂ)
      have hlast : (Fin.last (k+1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hw₂ : w₂ ∈ S := by
        refine ⟨?_, ?_⟩
        · rw [hψT]
          intro i
          by_cases hi0 : i = 0
          · subst hi0
            simp only [w₂, Pi.single_eq_same, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (half_pos (hr 0))]
            linarith [hr 0]
          · simp [w₂, Pi.single_eq_of_ne hi0, hr i]
        · simp [w₂, hlast]
      have hne : (0 : Fin (k+2) → ℂ) ≠ w₂ := by
        intro h
        have := congrFun h 0
        simp only [Pi.zero_apply, w₂, Pi.single_eq_same] at this
        have h' : ((r 0 / 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (half_pos (hr 0)).ne'
        exact h' this.symm
      have hfeq := hgeq 0 h0 w₂ hw₂
      have hU0 := hBU (hψB (ψ.map_target h0.1))
      have hU2 := hBU (hψB (ψ.map_target hw₂.1))
      have := hi hU0 hU2 hfeq
      apply hne
      rw [← ψ.right_inv h0.1, ← ψ.right_inv hw₂.1, this]

/-- The injectivity theorem holds in every dimension. -/
theorem injectiveDerivativeStatement_all : ∀ n, InjectiveDerivativeStatement n := by
  intro n
  induction n with
  | zero =>
    intro E F _ _ _ _ _ _ hE _ U _ f _ _ x _
    have : Subsingleton E := Module.finrank_zero_iff.1 hE
    exact fun a b _ => Subsingleton.elim a b
  | succ n ih =>
    intro E F _ _ _ _ _ _ hE hF U hU f hf hi x hx
    have hc : Module.finrank ℂ (Fin (n+1) → ℂ) = n + 1 := Module.finrank_fin_fun ℂ
    set eE : E ≃L[ℂ] (Fin (n+1) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (hE.trans hc.symm)
    set eF : F ≃L[ℂ] (Fin (n+1) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (hF.trans hc.symm)
    set f' : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ) := fun y => eF (f (eE.symm y))
    set U' : Set (Fin (n+1) → ℂ) := eE.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage eE.symm.continuous
    have hf' : ContDiffOn ℂ 1 f' U' :=
      eF.contDiff.comp_contDiffOn (hf.comp eE.symm.contDiff.contDiffOn fun y hy => hy)
    have hi' : InjOn f' U' := by
      intro y hy y' hy' h
      have := hi hy hy' (eF.injective h)
      exact eE.symm.injective this
    have hx' : eE x ∈ U' := by simp [U', hx]
    have hinj := injective_fderiv_coord n ih hU' hf' hi' hx'
    have hfd : HasFDerivAt f (fderiv ℂ f x) x :=
      ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hfd' : HasFDerivAt f' ((eF : F →L[ℂ] _).comp ((fderiv ℂ f x).comp
        (eE.symm : (Fin (n+1) → ℂ) →L[ℂ] E))) (eE x) := by
      have h1 : HasFDerivAt f (fderiv ℂ f x) (eE.symm (eE x)) := by simpa using hfd
      exact eF.hasFDerivAt.comp _ (h1.comp _ eE.symm.hasFDerivAt)
    rw [hfd'.fderiv] at hinj
    intro a b hab
    apply eE.injective
    apply hinj
    simp [hab]

/-- **The injectivity theorem on open sets.** An injective holomorphic map between open subsets
of complex spaces of the same finite dimension has injective differential everywhere. -/
theorem injective_fderiv_of_injOn {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℂ 1 f U) (hi : InjOn f U)
    {x : E} (hx : x ∈ U) : Injective (fderiv ℂ f x) := by
  set n := Module.finrank ℂ E
  have hc : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  set eE : E ≃L[ℂ] (Fin n → ℂ) := ContinuousLinearEquiv.ofFinrankEq hc.symm
  set eF : F ≃L[ℂ] (Fin n → ℂ) := ContinuousLinearEquiv.ofFinrankEq (hdim.symm.trans hc.symm)
  set f' : (Fin n → ℂ) → (Fin n → ℂ) := fun y => eF (f (eE.symm y))
  set U' : Set (Fin n → ℂ) := eE.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage eE.symm.continuous
  have hf' : ContDiffOn ℂ 1 f' U' :=
    eF.contDiff.comp_contDiffOn (hf.comp eE.symm.contDiff.contDiffOn fun y hy => hy)
  have hi' : InjOn f' U' := by
    intro y hy y' hy' h
    exact eE.symm.injective (hi hy hy' (eF.injective h))
  have hx' : eE x ∈ U' := by simp [U', hx]
  have hinj := injectiveDerivativeStatement_all n (Fin n → ℂ) (Fin n → ℂ) hc hc U' hU' f' hf' hi'
    (eE x) hx'
  have hfd : HasFDerivAt f (fderiv ℂ f x) x :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hfd' : HasFDerivAt f' ((eF : F →L[ℂ] _).comp ((fderiv ℂ f x).comp
      (eE.symm : (Fin n → ℂ) →L[ℂ] E))) (eE x) := by
    have h1 : HasFDerivAt f (fderiv ℂ f x) (eE.symm (eE x)) := by simpa using hfd
    exact eF.hasFDerivAt.comp _ (h1.comp _ eE.symm.hasFDerivAt)
  rw [hfd'.fderiv] at hinj
  intro a b hab
  apply eE.injective
  apply hinj
  simp [hab]

section Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M]
    {N : Type t} [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
/-- A holomorphic map read in the preferred charts at `x` and `f x`: the representation is
holomorphic on an open set containing `chartAt x x`, injective there when `f` is, and its
differential at `chartAt x x` is the manifold differential. -/
theorem chart_representation (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) (x : M) :
    ∃ W : Set E, IsOpen W ∧ chartAt E x x ∈ W ∧ W ⊆ (chartAt E x).target ∧
      (∀ w ∈ W, f ((chartAt E x).symm w) ∈ (chartAt F (f x)).source) ∧
      ContDiffOn ℂ 1 (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) W ∧
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x =
        fderiv ℂ (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) (chartAt E x x) := by
  set W : Set E := (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' (f ⁻¹' (chartAt F (f x)).source)
  have hW : IsOpen W :=
    (chartAt E x).continuousOn_symm.isOpen_inter_preimage (chartAt E x).open_target
      ((chartAt F (f x)).open_source.preimage hf.continuous)
  have hxW : chartAt E x x ∈ W := by
    refine ⟨(chartAt E x).map_source (mem_chart_source E x), ?_⟩
    show f ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt F (f x)).source
    rw [(chartAt E x).left_inv (mem_chart_source E x)]
    exact mem_chart_source F (f x)
  refine ⟨W, hW, hxW, fun w hw => hw.1, fun w hw => hw.2, ?_, ?_⟩
  · have := ((contMDiffOn_iff (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,F))).1 (hf.contMDiffOn (s := univ))).2 x (f x)
    simpa [W, extChartAt_coe, extChartAt_coe_symm, extChartAt_target, extChartAt_source,
      preimage_id, range_id, inter_univ, Function.comp_def] using this
  · rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]
    simp [writtenInExtChartAt, range_id, fderivWithin_univ, Function.comp_def]
    rfl

end Manifold

/-- An injective holomorphic map between complex manifolds of the same dimension has bijective
differential at every point; the statement is local in charts. -/
theorem bijective_mfderiv_of_injective
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M] {N : Type t} [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) (hi : Injective f) (x : M) :
    Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x) := by
  obtain ⟨W, hW, hxW, hWt, hWs, hg, hmf⟩ := chart_representation f hf x
  have hgi : InjOn (chartAt F (f x) ∘ f ∘ (chartAt E x).symm) W := by
    intro w hw w' hw' h
    have h1 := (chartAt F (f x)).injOn (hWs w hw) (hWs w' hw') h
    have h2 := hi h1
    rw [← (chartAt E x).right_inv (hWt hw), ← (chartAt E x).right_inv (hWt hw'), h2]
  have hinj := injective_fderiv_of_injOn hdim hW hg hgi hxW
  rw [hmf]
  exact bijective_of_injective_of_finrank_eq hdim _ hinj

/-- A holomorphic map whose differential is bijective at every point is a local biholomorphism:
in charts the holomorphic inverse function theorem applies. -/
theorem isLocalDiffeomorph_of_bijective_mfderiv
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M] {N : Type t} [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f)
    (hb : ∀ x, Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f := by
  intro x
  obtain ⟨W, hW, hxW, hWt, hWs, hg, hmf⟩ := chart_representation f hf x
  set ex := chartAt E x
  set ey := chartAt F (f x)
  set g := ey ∘ f ∘ ex.symm
  have hbij := hb x
  rw [hmf] at hbij
  set e : E ≃L[ℂ] F := (LinearEquiv.ofBijective (fderiv ℂ g (ex x) : E →ₗ[ℂ] F)
    hbij).toContinuousLinearEquiv
  obtain ⟨φ, hφ, hxφ, hφW, hφc, hφs, -⟩ := exists_holomorphic_localInverse hW hg hxW e rfl
  have hφt : φ.target ⊆ ey.target := by
    intro y hy
    have hs := φ.map_target hy
    have : φ (φ.symm y) = y := φ.right_inv hy
    rw [← this, hφ]
    exact ey.map_source (hWs _ (hφW hs))
  set Ψ := (ex.trans φ).trans ey.symm
  have hΨs : Ψ.source = ex.source ∩ ex ⁻¹' φ.source := by
    simp only [Ψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    ext z
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, hφt (φ.map_source h2)⟩
  have hfeq : EqOn f Ψ Ψ.source := by
    intro z hz
    rw [hΨs] at hz
    show f z = ey.symm (φ (ex z))
    rw [hφ]
    show f z = ey.symm (ey (f (ex.symm (ex z))))
    rw [ex.left_inv hz.1, ey.left_inv]
    have := hWs _ (hφW hz.2)
    rwa [ex.left_inv hz.1] at this
  have hΨt : MapsTo ey Ψ.target φ.target := by
    intro y hy
    simp only [Ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_symm, mem_inter_iff, mem_preimage] at hy
    exact hy.2.1
  have hΨt' : Ψ.target ⊆ ey.source := by
    intro y hy
    simp only [Ψ, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      mem_inter_iff] at hy
    exact hy.1
  refine ⟨{ toPartialEquiv := Ψ.toPartialEquiv
            open_source := Ψ.open_source
            open_target := Ψ.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := ?_ }, ?_, ?_⟩
  · exact (hf.contMDiffOn.congr fun z hz => (hfeq hz).symm)
  · have h1 : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,F) 1 ey ey.source := contMDiffOn_chart
    have h2 : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) 1 φ.symm φ.target := hφs.contMDiffOn
    have h3 : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,E) 1 ex.symm ex.target := contMDiffOn_chart_symm
    have h4 : MapsTo φ.symm φ.target ex.target := fun y hy => hWt (hφW (φ.map_target hy))
    have := h3.comp (h2.comp (h1.mono hΨt') hΨt) (fun y hy => h4 (hΨt hy))
    exact this
  · rw [show Ψ.toPartialEquiv.source = Ψ.source from rfl, hΨs]
    exact ⟨mem_chart_source E x, hxφ⟩
  · exact hfeq

/-- **Injective derivative in equal dimensions.** An injective holomorphic map between complex
manifolds of the same dimension has bijective differential at every point. -/
theorem injectiveDerivativeEqualDimensions
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {N : Type t} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) (hi : Injective f) (x : M) :
    Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x) := by
  exact bijective_mfderiv_of_injective hdim f hf hi x

/-- **The local biholomorphic instance.** An injective holomorphic map between complex manifolds
of the same dimension is a local biholomorphism: in charts it has invertible differential, and
the holomorphic inverse function theorem gives the local inverses. -/
theorem localBiholomorphicInstance
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {N : Type t} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) (hi : Injective f) :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f := by
  exact isLocalDiffeomorph_of_bijective_mfderiv f hf (bijective_mfderiv_of_injective hdim f hf hi)

/-- **The inverse on the actual image.** An injective holomorphic map between complex manifolds
of the same dimension is a biholomorphism onto its open image. -/
theorem inverseActualImage
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {M : Type w} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {N : Type t} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,E) 1 M] [IsManifold 𝓘(ℂ,F) 1 N]
    (hdim : Module.finrank ℂ E = Module.finrank ℂ F)
    (f : M → N) (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) 1 f) (hi : Injective f) :
    ∃ U : TopologicalSpace.Opens N, ∃ e : Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) M U 1,
      ∀ x : M, (e x).val = f x := by
  classical
  have hloc := localBiholomorphicInstance hdim f hf hi
  set U : TopologicalSpace.Opens N := hloc.image
  have hU : ∀ y, y ∈ U ↔ y ∈ range f := fun y => by
    rw [← hloc.image_coe]; rfl
  set F₀ : M → U := fun x => ⟨f x, (hU _).2 ⟨x, rfl⟩⟩
  set G₀ : U → M := fun y => Classical.choose ((hU y.1).1 y.2)
  have hG₀ : ∀ y : U, f (G₀ y) = y.1 := fun y => Classical.choose_spec ((hU y.1).1 y.2)
  have hleft : Function.LeftInverse G₀ F₀ := fun x => hi (hG₀ (F₀ x))
  have hright : Function.RightInverse G₀ F₀ := fun y => Subtype.ext (hG₀ y)
  refine ⟨U, ⟨⟨F₀, G₀, hleft, hright⟩, ?_, ?_⟩, fun x => rfl⟩
  · intro x
    have : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) 1 (Subtype.val ∘ F₀) x := hf x
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff F₀ univ x).1 this
  · intro y
    set x := G₀ y
    have hx := hloc x
    have hL := hx.localInverse_contMDiffAt
    have hfx : f x = y.1 := hG₀ y
    have hev : ∀ᶠ y' : U in 𝓝 y, G₀ y' = hx.localInverse y'.1 := by
      have h1 : ∀ᶠ z in 𝓝 (f x), f (hx.localInverse z) = z :=
        hx.localInverse_eventuallyEq_right
      rw [hfx] at h1
      have h2 : ∀ᶠ y' : U in 𝓝 y, f (hx.localInverse y'.1) = y'.1 :=
        continuous_subtype_val.continuousAt.eventually h1
      filter_upwards [h2] with y' hy'
      exact hi ((hG₀ y').trans hy'.symm)
    have hLy : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) 1 hx.localInverse y.1 := by rw [← hfx]; exact hL
    have : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,E) 1 (fun y' : U => hx.localInverse y'.1) y :=
      contMDiffAt_subtype_iff.2 hLy
    exact this.congr_of_eventuallyEq hev

/-- The complex structure induced on an open subset. -/
def restrictComplexAtlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] (a : Atlas E M) (U : TopologicalSpace.Opens M) : Atlas E U :=
  letI := a.charts
  ⟨inferInstance, by have := a.manifold; infer_instance⟩

end Osgood

section Coordinates
/-- The splitting `ℂᴺ = ℂᵃ × ℂᴺ⁻ᵃ` into the first `a` and the remaining coordinates. -/
def finSplitLinearEquiv (a N : ℕ) (h : a ≤ N) :
    ((Fin a → ℂ) × (Fin (N - a) → ℂ)) ≃ₗ[ℂ] (Fin N → ℂ) where
  toFun y i := if hi : i.val < a then y.1 ⟨i.val, hi⟩ else y.2 ⟨i.val - a, by omega⟩
  invFun z := (fun k => z ⟨k.val, by omega⟩, fun k => z ⟨k.val + a, by omega⟩)
  map_add' y y' := by funext i; split_ifs <;> simp_all
  map_smul' c y := by funext i; split_ifs <;> simp_all
  left_inv y := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp
    · have : ¬ (k.val + a < a) := by omega
      simp only [this, dite_false]
      exact congrArg y.2 (Fin.ext (by simp))
  right_inv z := by
    funext i
    show (if hi : i.val < a then z ⟨i.val, by omega⟩ else z ⟨i.val - a + a, by omega⟩) = z i
    split_ifs with hi
    · rfl
    · congr 1; exact Fin.ext (by simp; omega)

/-- The splitting `ℂᴺ = ℂᵃ × ℂᴺ⁻ᵃ` into the first `a` and the remaining coordinates. -/
def finSplitCLE (a N : ℕ) (h : a ≤ N) :
    ((Fin a → ℂ) × (Fin (N - a) → ℂ)) ≃L[ℂ] (Fin N → ℂ) :=
  (finSplitLinearEquiv a N h).toContinuousLinearEquiv

theorem finSplitCLE_apply (a N : ℕ) (h : a ≤ N) (y : (Fin a → ℂ) × (Fin (N - a) → ℂ))
    (i : Fin N) : finSplitCLE a N h y i =
      if hi : i.val < a then y.1 ⟨i.val, hi⟩ else y.2 ⟨i.val - a, by omega⟩ := rfl

theorem finSplitCLE_symm_apply_fst (a N : ℕ) (h : a ≤ N) (z : Fin N → ℂ) (k : Fin a) :
    ((finSplitCLE a N h).symm z).1 k = z ⟨k.val, by omega⟩ := rfl

/-- **The holomorphic constant-rank theorem.** A holomorphic map `ℂⁿ ⊇ U → ℂᵐ` whose differential
has rank `r` throughout `U` is, in suitable holomorphic coordinates at `p` and `f p`, the map
`(z₁, …, zₙ) ↦ (z₁, …, z_r, 0, …, 0)`. -/
theorem holomorphicConstantRank (n m r : ℕ) (U : Set (Fin n → ℂ)) (hU : IsOpen U)
    (f : (Fin n → ℂ) → (Fin m → ℂ)) (hf : ContDiffOn ℂ 1 f U)
    (p : Fin n → ℂ) (hp : p ∈ U)
    (hrank : ∀ z ∈ U, Module.finrank ℂ (LinearMap.range (fderiv ℂ f z).toLinearMap) = r) :
    ∃ ψ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    ∃ χ : OpenPartialHomeomorph (Fin m → ℂ) (Fin m → ℂ),
      p ∈ ψ.source ∧ ψ.source ⊆ U ∧ f p ∈ χ.source ∧
      MapsTo f ψ.source χ.source ∧ ψ p = 0 ∧ χ (f p) = 0 ∧
      ContDiffOn ℂ 1 ψ ψ.source ∧ ContDiffOn ℂ 1 ψ.symm ψ.target ∧
      ContDiffOn ℂ 1 χ χ.source ∧ ContDiffOn ℂ 1 χ.symm χ.target ∧
      ∀ z ∈ ψ.target, ∀ i : Fin m,
        χ (f (ψ.symm z)) i = if hi : i.val < r ∧ i.val < n then z ⟨i.val,hi.2⟩ else 0 := by
  classical
  set A := fderiv ℂ f p
  have hAr := hrank p hp
  have hrm : r ≤ m := by
    rw [← hAr]
    exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℂ).le
  have hrn : r ≤ n := by
    rw [← hAr]
    exact (LinearMap.finrank_range_le _).trans (Module.finrank_fin_fun ℂ).le
  have hfd : ∀ z ∈ U, HasFDerivAt f (fderiv ℂ f z) z := fun z hz =>
    ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  -- a projection `π` of `ℂᵐ` which is an isomorphism on the range of `A`
  set W := LinearMap.range (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  have hWr : Module.finrank ℂ W = Module.finrank ℂ (Fin r → ℂ) := by
    rw [Module.finrank_fin_fun]; exact hAr
  set eW : W ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.ofFinrankEq _ _ hWr
  set π : (Fin m → ℂ) →L[ℂ] (Fin r → ℂ) :=
    LinearMap.toContinuousLinearMap ((eW : W →ₗ[ℂ] (Fin r → ℂ)).comp (W.projectionOnto C hWC))
  have hπW : ∀ w : W, π w = eW w := fun w => by
    simp [π, Submodule.projectionOnto_apply_left]
  have hπker : ∀ u, π u = 0 ↔ u ∈ C := by
    intro u
    simp only [π, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
    rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  -- a projection `κ` of `ℂⁿ` which is an isomorphism on the kernel of `A`
  set K := LinearMap.ker (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
  obtain ⟨D, hKD⟩ := Submodule.exists_isCompl K
  have hKr : Module.finrank ℂ K = Module.finrank ℂ (Fin (n - r) → ℂ) := by
    rw [Module.finrank_fin_fun]
    have := LinearMap.finrank_range_add_finrank_ker (A : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    rw [Module.finrank_fin_fun] at this
    change Module.finrank ℂ W + Module.finrank ℂ K = n at this
    rw [hAr] at this
    omega
  set eK : K ≃ₗ[ℂ] (Fin (n - r) → ℂ) := LinearEquiv.ofFinrankEq _ _ hKr
  set κ : (Fin n → ℂ) →L[ℂ] (Fin (n - r) → ℂ) :=
    LinearMap.toContinuousLinearMap ((eK : K →ₗ[ℂ] (Fin (n - r) → ℂ)).comp (K.projectionOnto D hKD))
  have hκK : ∀ k : K, κ k = eK k := fun k => by
    simp [κ, Submodule.projectionOnto_apply_left]
  -- the source coordinates `Ψ x = (π (f x - f p), κ (x - p))`
  set Ψ : (Fin n → ℂ) → (Fin r → ℂ) × (Fin (n - r) → ℂ) := fun x => (π (f x - f p), κ (x - p))
  have hΨc : ContDiffOn ℂ 1 Ψ U :=
    (π.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)).prodMk
      (κ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  set dΨ : (Fin n → ℂ) →L[ℂ] (Fin r → ℂ) × (Fin (n - r) → ℂ) := (π.comp A).prod κ
  have hΨd : HasFDerivAt Ψ dΨ p := by
    have h1 : HasFDerivAt (fun x => π (f x - f p)) (π.comp A) p :=
      π.hasFDerivAt.comp p ((hfd p hp).sub_const (f p))
    have h2 : HasFDerivAt (fun x => κ (x - p)) κ p :=
      (κ.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).congr_fderiv (by ext; simp)
    exact h1.prodMk h2
  have hdΨi : Injective dΨ := by
    refine (injective_iff_map_eq_zero dΨ).2 fun v hv => ?_
    have h1 : π (A v) = 0 := congrArg Prod.fst hv
    have h2 : κ v = 0 := congrArg Prod.snd hv
    have hAv : A v = 0 := by
      have hw : A v ∈ W := LinearMap.mem_range_self _ v
      have : eW ⟨A v, hw⟩ = 0 := by rw [← hπW]; exact h1
      have := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff eW).1 this)
      exact this
    have hvK : v ∈ K := hAv
    have : eK ⟨v, hvK⟩ = 0 := by rw [← hκK]; exact h2
    exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff eK).1 this)
  have hdimΨ : Module.finrank ℂ (Fin n → ℂ) =
      Module.finrank ℂ ((Fin r → ℂ) × (Fin (n - r) → ℂ)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  set eΨ := (LinearMap.linearEquivOfInjective (dΨ : (Fin n → ℂ) →ₗ[ℂ] _) hdΨi
    hdimΨ).toContinuousLinearEquiv
  have heΨ : fderiv ℂ Ψ p = eΨ.toContinuousLinearMap := by rw [hΨd.fderiv]; rfl
  obtain ⟨θ, hθ, hpθ, hθU, hθc, hθs, hθd⟩ := exists_holomorphic_localInverse hU hΨc hp eΨ heΨ
  have hΨp : Ψ p = 0 := by simp [Ψ]
  have h0θ : (0 : (Fin r → ℂ) × (Fin (n - r) → ℂ)) ∈ θ.target := by
    rw [← hΨp, ← hθ]; exact θ.map_source hpθ
  -- the map in source coordinates
  set G : (Fin r → ℂ) × (Fin (n - r) → ℂ) → (Fin m → ℂ) := fun y => f (θ.symm y)
  have hGc : ContDiffOn ℂ 1 G θ.target := hf.comp hθs fun y hy => hθU (θ.map_target hy)
  have hπG : ∀ y ∈ θ.target, π (G y - f p) = y.1 := by
    intro y hy
    have := θ.right_inv hy
    rw [hθ] at this
    exact congrArg Prod.fst this
  have hGd : ∀ y ∈ θ.target, HasFDerivAt G (fderiv ℂ G y) y := fun y hy =>
    ((hGc.differentiableOn one_ne_zero).differentiableAt (θ.open_target.mem_nhds hy)).hasFDerivAt
  -- `π ∘ dG = fst`
  have hπdG : ∀ y ∈ θ.target, ∀ δ, π (fderiv ℂ G y δ) = δ.1 := by
    intro y hy δ
    have hev : (fun y' => π (G y' - f p)) =ᶠ[𝓝 y] Prod.fst :=
      Filter.eventuallyEq_of_mem (θ.open_target.mem_nhds hy) hπG
    have h1 : HasFDerivAt (fun y' => π (G y' - f p)) (π.comp (fderiv ℂ G y)) y :=
      π.hasFDerivAt.comp y ((hGd y hy).sub_const (f p))
    have h2 := h1.congr_of_eventuallyEq hev.symm
    have h3 : fderiv ℂ Prod.fst y = ContinuousLinearMap.fst ℂ (Fin r → ℂ) (Fin (n - r) → ℂ) :=
      hasFDerivAt_fst.fderiv
    have := congrArg (fun L => L δ) (h2.fderiv.symm.trans h3)
    simpa using this
  -- the constant rank forces `dG` to vanish in the second factor
  have hdG2 : ∀ y ∈ θ.target, ∀ w, fderiv ℂ G y (0, w) = 0 := by
    intro y hy w
    set z := θ.symm y
    have hzs : z ∈ θ.source := θ.map_target hy
    obtain ⟨e', he'⟩ := hθd z hzs
    have hθz : HasFDerivAt θ (e' : (Fin n → ℂ) →L[ℂ] _) (θ.symm y) := by
      rw [hθ]
      have := (hΨc.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hθU hzs))
      rw [← he']; exact this.hasFDerivAt
    have hθsd := θ.hasFDerivAt_symm hy hθz
    have hGeq : fderiv ℂ G y = (fderiv ℂ f z).comp (e'.symm : _ →L[ℂ] (Fin n → ℂ)) :=
      ((hfd z (hθU hzs)).comp y hθsd).fderiv
    set R := LinearMap.range (fderiv ℂ f z : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    have hR : Module.finrank ℂ R = Module.finrank ℂ (Fin r → ℂ) := by
      rw [Module.finrank_fin_fun]; exact hrank z (hθU hzs)
    set πR : R →ₗ[ℂ] (Fin r → ℂ) := (π : (Fin m → ℂ) →ₗ[ℂ] (Fin r → ℂ)).comp R.subtype
    have hπRs : Surjective πR := by
      intro c
      refine ⟨⟨fderiv ℂ f z (e'.symm (c, 0)), LinearMap.mem_range_self _ _⟩, ?_⟩
      have := hπdG y hy (c, 0)
      rw [hGeq] at this
      simpa [πR] using this
    have hπRi : Injective πR :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hR).2 hπRs
    have hmem : fderiv ℂ f z (e'.symm (0, w)) ∈ R := LinearMap.mem_range_self _ _
    have h0 : πR ⟨_, hmem⟩ = 0 := by
      have := hπdG y hy (0, w)
      rw [hGeq] at this
      simpa [πR] using this
    have := congrArg Subtype.val (hπRi (h0.trans (map_zero πR).symm))
    rw [hGeq]
    simpa using this
  -- a product ball around `0` in the target of `θ`
  obtain ⟨ε, hε, hεθ⟩ := Metric.isOpen_iff.1 θ.open_target 0 h0θ
  set By : Set (Fin r → ℂ) := Metric.ball 0 ε
  set Bw : Set (Fin (n - r) → ℂ) := Metric.ball 0 ε
  have hBθ : ∀ y ∈ By, ∀ w ∈ Bw, (y, w) ∈ θ.target := by
    intro y hy w hw
    apply hεθ
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    rw [Metric.mem_ball, dist_zero_right] at hy hw
    exact max_lt hy hw
  have hGconst : ∀ y ∈ By, ∀ w ∈ Bw, G (y, w) = G (y, 0) := by
    intro y hy w hw
    have hd : ∀ w' ∈ Bw, HasFDerivAt (fun w' => G (y, w'))
        ((fderiv ℂ G (y, w')).comp (ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin (n - r) → ℂ)))
        w' := by
      intro w' hw'
      have h1 : HasFDerivAt (fun w'' : Fin (n - r) → ℂ => (y, w''))
          (ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin (n - r) → ℂ)) w' :=
        (hasFDerivAt_const (𝕜 := ℂ) y w').prodMk (hasFDerivAt_id (𝕜 := ℂ) w')
      exact (hGd _ (hBθ y hy w' hw')).comp w' h1
    have := (convex_ball (0 : Fin (n - r) → ℂ) ε).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℂ) (C := 0) (f := fun w' => G (y, w')) (fun w' hw' => (hd w' hw').differentiableAt)
      (fun w' hw' => by
        rw [(hd w' hw').fderiv]
        have : (fderiv ℂ G (y, w')).comp (ContinuousLinearMap.inr ℂ (Fin r → ℂ) (Fin (n - r) → ℂ))
            = 0 := by
          ext v; simp [hdG2 _ (hBθ y hy w' hw')]
        rw [this, norm_zero])
      (Metric.mem_ball_self hε) hw
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  -- the target coordinates
  set h : (Fin r → ℂ) → (Fin m → ℂ) := fun y => G (y, 0)
  have hhc : ContDiffOn ℂ 1 h By :=
    hGc.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy =>
      hBθ y hy 0 (Metric.mem_ball_self hε)
  have hCr : Module.finrank ℂ C = Module.finrank ℂ (Fin (m - r) → ℂ) := by
    rw [Module.finrank_fin_fun]
    have := Submodule.finrank_add_eq_of_isCompl hWC
    rw [Module.finrank_fin_fun] at this
    change Module.finrank ℂ W + _ = m at this
    rw [hAr] at this
    omega
  set eC : C ≃ₗ[ℂ] (Fin (m - r) → ℂ) := LinearEquiv.ofFinrankEq _ _ hCr
  set τ : (Fin (m - r) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    LinearMap.toContinuousLinearMap (C.subtype.comp (eC.symm : (Fin (m - r) → ℂ) →ₗ[ℂ] C))
  have hπτ : ∀ s, π (τ s) = 0 := fun s => (hπker _).2 (eC.symm s).2
  have hτi : Injective τ := by
    intro s s' hs
    have : eC.symm s = eC.symm s' := Subtype.ext hs
    exact eC.symm.injective this
  set Λ : (Fin r → ℂ) × (Fin (m - r) → ℂ) → (Fin m → ℂ) := fun y => h y.1 + τ y.2
  set BΛ : Set ((Fin r → ℂ) × (Fin (m - r) → ℂ)) := Prod.fst ⁻¹' By
  have hBΛ : IsOpen BΛ := Metric.isOpen_ball.preimage continuous_fst
  have h0BΛ : (0 : (Fin r → ℂ) × (Fin (m - r) → ℂ)) ∈ BΛ := Metric.mem_ball_self hε
  have hΛc : ContDiffOn ℂ 1 Λ BΛ :=
    (hhc.comp contDiffOn_fst fun y hy => hy).add (τ.contDiff.comp contDiff_snd).contDiffOn
  have hhd : HasFDerivAt h (fderiv ℂ h 0) 0 :=
    ((hhc.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).hasFDerivAt
  have hπh : ∀ δ, π (fderiv ℂ h 0 δ) = δ := by
    intro δ
    have h1 : HasFDerivAt (fun y : Fin r → ℂ => ((y, (0 : Fin (n - r) → ℂ)) :
        (Fin r → ℂ) × (Fin (n - r) → ℂ)))
        (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin (n - r) → ℂ)) 0 :=
      (hasFDerivAt_id (𝕜 := ℂ) (0 : Fin r → ℂ)).prodMk (hasFDerivAt_const (𝕜 := ℂ) _ _)
    have h2 := (hGd _ h0θ).comp (0 : Fin r → ℂ) h1
    have h3 : fderiv ℂ h 0 = (fderiv ℂ G 0).comp
        (ContinuousLinearMap.inl ℂ (Fin r → ℂ) (Fin (n - r) → ℂ)) := h2.fderiv
    rw [h3]
    simpa using hπdG 0 h0θ (δ, 0)
  set dΛ : (Fin r → ℂ) × (Fin (m - r) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    (fderiv ℂ h 0).comp (ContinuousLinearMap.fst ℂ _ _) +
      τ.comp (ContinuousLinearMap.snd ℂ _ _)
  have hΛd : HasFDerivAt Λ dΛ 0 := by
    have h1 : HasFDerivAt (fun y : (Fin r → ℂ) × (Fin (m - r) → ℂ) => h y.1)
        ((fderiv ℂ h 0).comp (ContinuousLinearMap.fst ℂ _ _)) 0 :=
      HasFDerivAt.comp (0 : (Fin r → ℂ) × (Fin (m - r) → ℂ)) (g := h) hhd hasFDerivAt_fst
    have h2 : HasFDerivAt (fun y : (Fin r → ℂ) × (Fin (m - r) → ℂ) => τ y.2)
        (τ.comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
      HasFDerivAt.comp (0 : (Fin r → ℂ) × (Fin (m - r) → ℂ)) τ.hasFDerivAt hasFDerivAt_snd
    exact h1.add h2
  have hdΛi : Injective dΛ := by
    refine (injective_iff_map_eq_zero dΛ).2 fun v hv => ?_
    have hv' : fderiv ℂ h 0 v.1 + τ v.2 = 0 := hv
    have h1 : v.1 = 0 := by
      have := congrArg π hv'
      rw [map_add, hπh, hπτ, add_zero, map_zero] at this
      exact this
    rw [h1, map_zero, zero_add] at hv'
    have h2 : v.2 = 0 := hτi (hv'.trans (map_zero τ).symm)
    exact Prod.ext h1 h2
  have hdimΛ : Module.finrank ℂ ((Fin r → ℂ) × (Fin (m - r) → ℂ)) =
      Module.finrank ℂ (Fin m → ℂ) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  set eΛ := (LinearMap.linearEquivOfInjective (dΛ : _ →ₗ[ℂ] (Fin m → ℂ)) hdΛi
    hdimΛ).toContinuousLinearEquiv
  have heΛ : fderiv ℂ Λ 0 = eΛ.toContinuousLinearMap := by rw [hΛd.fderiv]; rfl
  obtain ⟨lam, hlam, h0lam, hlamB, hlamc, hlams, -⟩ := exists_holomorphic_localInverse hBΛ hΛc h0BΛ eΛ heΛ
  have hΛ0 : Λ 0 = f p := by
    show G (0, 0) + τ 0 = f p
    rw [map_zero, add_zero]
    show f (θ.symm 0) = f p
    rw [← hΨp, ← hθ, θ.left_inv hpθ]
  -- restricting the source chart
  set Dθ : Set ((Fin r → ℂ) × (Fin (n - r) → ℂ)) :=
    {y | y.1 ∈ By ∧ y.2 ∈ Bw ∧ (y.1, (0 : Fin (m - r) → ℂ)) ∈ lam.source}
  have hDθ : IsOpen Dθ :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      ((Metric.isOpen_ball.preimage continuous_snd).inter
        (lam.open_source.preimage (continuous_fst.prodMk continuous_const)))
  set θ' := θ.restrOpen (θ.source ∩ θ ⁻¹' Dθ) (θ.isOpen_inter_preimage hDθ)
  have hθ's : θ'.source = θ.source ∩ (θ.source ∩ θ ⁻¹' Dθ) := rfl
  have hθ'coe : (θ' : (Fin n → ℂ) → _) = θ := rfl
  have hθ'scoe : (θ'.symm : _ → (Fin n → ℂ)) = θ.symm := rfl
  -- the points of the restricted target
  have hθ't : ∀ y ∈ θ'.target, y ∈ θ.target ∧ y ∈ Dθ := by
    intro y hy
    have h1 := θ'.map_target hy
    rw [hθ's, hθ'scoe] at h1
    refine ⟨?_, ?_⟩
    · have := θ.map_source h1.1; rwa [θ.right_inv ?_] at this
      exact hy.1
    · have := h1.2.2; rwa [mem_preimage, θ.right_inv hy.1] at this
  have hfG : ∀ y ∈ θ.target, y ∈ Dθ → f (θ.symm y) = lam (y.1, 0) := by
    intro y hy hyD
    rw [hlam]
    show G y = h y.1 + τ 0
    rw [map_zero, add_zero]
    show G y = G (y.1, 0)
    rw [← hGconst y.1 hyD.1 y.2 hyD.2.1]
  set J₁ := (finSplitCLE r n hrn).toHomeomorph.toOpenPartialHomeomorph
  set J₂ := (finSplitCLE r m hrm).toHomeomorph.toOpenPartialHomeomorph
  refine ⟨θ'.trans J₁, lam.symm.trans J₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `p` lies in the source
    simp only [OpenPartialHomeomorph.trans_source, J₁, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    rw [hθ's]
    refine ⟨hpθ, hpθ, ?_⟩
    show θ p ∈ Dθ
    rw [hθ, hΨp]
    exact ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε, h0lam⟩
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, J₁, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hx
    exact hθU (hθ's ▸ hx).1
  · simp only [OpenPartialHomeomorph.trans_source, J₂, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source]
    rw [← hΛ0, ← hlam]; exact lam.map_source h0lam
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, J₁, J₂, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source] at hx ⊢
    rw [hθ's] at hx
    have hy : θ x ∈ θ.target := θ.map_source hx.1
    have := hfG (θ x) hy hx.2.2
    rw [θ.left_inv hx.1] at this
    rw [this]
    exact lam.map_source hx.2.2.2.2
  · show (finSplitCLE r n hrn) (θ p) = 0
    rw [hθ, hΨp, map_zero]
  · show (finSplitCLE r m hrm) (lam.symm (f p)) = 0
    rw [← hΛ0, ← hlam, lam.left_inv h0lam, map_zero]
  · show ContDiffOn ℂ 1 (fun x => (finSplitCLE r n hrn) (θ x)) _
    refine (finSplitCLE r n hrn).contDiff.comp_contDiffOn (hθc.mono fun x hx => ?_)
    simp only [OpenPartialHomeomorph.trans_source, J₁, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ] at hx
    exact (hθ's ▸ hx).1
  · show ContDiffOn ℂ 1 (fun z => θ.symm ((finSplitCLE r n hrn).symm z)) _
    refine hθs.comp (finSplitCLE r n hrn).symm.contDiff.contDiffOn fun z hz => ?_
    simp only [OpenPartialHomeomorph.trans_target, J₁, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter] at hz
    exact (hθ't _ hz).1
  · show ContDiffOn ℂ 1 (fun u => (finSplitCLE r m hrm) (lam.symm u)) _
    refine (finSplitCLE r m hrm).contDiff.comp_contDiffOn (hlams.mono fun u hu => ?_)
    simp only [OpenPartialHomeomorph.trans_source, J₂, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source] at hu
    exact hu
  · show ContDiffOn ℂ 1 (fun z => lam ((finSplitCLE r m hrm).symm z)) _
    refine hlamc.comp (finSplitCLE r m hrm).symm.contDiff.contDiffOn fun z hz => ?_
    simp only [OpenPartialHomeomorph.trans_target, J₂, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, OpenPartialHomeomorph.symm_target] at hz
    exact hz
  · intro z hz i
    simp only [OpenPartialHomeomorph.trans_target, J₁, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter] at hz
    set y := (finSplitCLE r n hrn).symm z
    obtain ⟨hyθ, hyD⟩ := hθ't y hz
    show (finSplitCLE r m hrm) (lam.symm (f (θ.symm y))) i = _
    rw [hfG y hyθ hyD, lam.left_inv hyD.2.2, finSplitCLE_apply]
    by_cases hir : i.val < r
    · have hin : i.val < n := lt_of_lt_of_le hir hrn
      rw [dif_pos hir, dif_pos ⟨hir, hin⟩]
      rfl
    · rw [dif_neg hir, dif_neg fun h => hir h.1]
      rfl

end Coordinates

end ComplexGeometry
