/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.Geometry.Complex.PeriodPlane.Graph
import Lib.Geometry.Complex.Cusp.AffineGauge

/-! # Exponential coordinates for cusp period quotients -/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff ComplexConjugate Matrix
set_option autoImplicit false
namespace ComplexGeometry
structure CuspPeriodData (r : ℕ) where
  radius : ℝ
  positive : 0 < radius
  less_one : radius < 1
  monodromy : Matrix (Fin r) (Fin r) ℤ
  unimodular : IsUnit monodromy.det
  correction : ℂ → Matrix (Fin r) (Fin r) ℂ
  holomorphic : ∀ i j, AnalyticOnNhd ℂ (fun q => correction q i j) (Metric.ball 0 radius)
  nondegenerate : ∀ s : ℂ, -Real.log radius/(2*Real.pi) < s.im →
    IsUnit ((-s • monodromy.map (Int.cast : ℤ → ℂ)+correction (Complex.exp (2*Real.pi*Complex.I*s))).map Complex.im).det
variable {r : ℕ}
def cuspHeight (D : CuspPeriodData r) : ℝ := -Real.log D.radius/(2*Real.pi)
def cuspGraphMatrix (D : CuspPeriodData r) (s : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  -s • D.monodromy.map (Int.cast : ℤ → ℂ)+D.correction (Complex.exp (2*Real.pi*Complex.I*s))
def cuspUnit (D : CuspPeriodData r) (ell : Fin r → ℤ) (q : ℂ) (j : Fin r) : ℂ :=
  Complex.exp (-2*Real.pi*Complex.I*(D.correction q).mulVec (fun i => (ell i : ℂ)) j)

theorem cuspUnit_holomorphic_cocycle (D : CuspPeriodData r) (ell μ : Fin r → ℤ) :
    (∀ j, AnalyticOnNhd ℂ (fun q => cuspUnit D ell q j) (Metric.ball 0 D.radius)) ∧
    (∀ q j, cuspUnit D ell q j ≠ 0) ∧
    (∀ q j, cuspUnit D 0 q j=1) ∧
    ∀ q j, cuspUnit D (ell+μ) q j=cuspUnit D ell q j*cuspUnit D μ q j := by
  refine ⟨?_, fun q j => Complex.exp_ne_zero _, ?_, ?_⟩
  · intro j
    unfold cuspUnit Matrix.mulVec dotProduct
    apply AnalyticOnNhd.cexp
    exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (D.holomorphic j i).mul analyticOnNhd_const)
  · intro q j
    simp [cuspUnit, Matrix.mulVec, dotProduct]
  · intro q j
    have he : (fun i => ((ell+μ) i : ℂ)) =
        (fun i => (ell i : ℂ))+(fun i => (μ i : ℂ)) := by ext i; simp
    unfold cuspUnit
    rw [he, Matrix.mulVec_add]
    simp only [Pi.add_apply, mul_add, Complex.exp_add]

def toricOpenSet (r : ℕ) (ρ : ℝ) : TopologicalSpace.Opens ((Fin r → ℂ) × ℂ) :=
  ⟨{p | (∀ j, p.1 j ≠ 0) ∧ 0 < ‖p.2‖ ∧ ‖p.2‖ < ρ},by
    apply IsOpen.inter
    · convert (show IsOpen {p : ((Fin r → ℂ) × ℂ) | ∀ j : Fin r, p.1 j ≠ 0} from
        by simpa only [Set.iInter_ofPred, Set.preimage_ofPred_eq, Function.comp_apply] using
        (isOpen_iInter_of_finite fun j : Fin r => (isOpen_ne (x := (0:ℂ))).preimage
        ((continuous_apply j).comp (continuous_fst : Continuous
          (Prod.fst : ((Fin r → ℂ) × ℂ) → (Fin r → ℂ)))))) using 1
      rfl
    · exact (isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)⟩
abbrev ToricOpen (r : ℕ) (ρ : ℝ) := toricOpenSet r ρ

def cuspToricAction (D : CuspPeriodData r) :
    MulAction (Multiplicative (Fin r → ℤ)) (ToricOpen r D.radius) where
  smul ell p := ⟨((fun j => p.val.1 j * p.val.2 ^ (D.monodromy.mulVec ell.toAdd j) *
      cuspUnit D ell.toAdd p.val.2 j),p.val.2),by
    refine ⟨fun j => mul_ne_zero (mul_ne_zero (p.property.1 j)
      (zpow_ne_zero _ (norm_pos_iff.mp p.property.2.1))) (Complex.exp_ne_zero _),
      p.property.2⟩⟩
  one_smul p := by
    apply Subtype.ext
    apply Prod.ext
    · ext j
      change p.val.1 j * p.val.2 ^ (D.monodromy.mulVec 0 j) * cuspUnit D 0 p.val.2 j = p.val.1 j
      simp [cuspUnit, Matrix.mulVec, dotProduct]
    · rfl
  mul_smul ell μ p := by
    apply Subtype.ext
    apply Prod.ext
    · ext j
      change p.val.1 j * p.val.2 ^ (D.monodromy.mulVec (ell.toAdd+μ.toAdd) j) *
          cuspUnit D (ell.toAdd+μ.toAdd) p.val.2 j =
        (p.val.1 j * p.val.2 ^ (D.monodromy.mulVec μ.toAdd j) * cuspUnit D μ.toAdd p.val.2 j) *
          p.val.2 ^ (D.monodromy.mulVec ell.toAdd j) * cuspUnit D ell.toAdd p.val.2 j
      rw [Matrix.mulVec_add, Pi.add_apply, zpow_add₀ (norm_pos_iff.mp p.property.2.1),
        (cuspUnit_holomorphic_cocycle D ell.toAdd μ.toAdd).2.2.2]
      ring
    · rfl

def CuspToricQuotient (D : CuspPeriodData r) :=
  letI := cuspToricAction D
  MulAction.orbitRel.Quotient (Multiplicative (Fin r → ℤ)) (ToricOpen r D.radius)
instance cuspToricQuotientTopology (D : CuspPeriodData r) : TopologicalSpace (CuspToricQuotient D) := by
  unfold CuspToricQuotient
  letI := cuspToricAction D
  infer_instance
def cuspToricMk (D : CuspPeriodData r) (p : ToricOpen r D.radius) : CuspToricQuotient D :=
  letI := cuspToricAction D
  Quotient.mk _ p

/-- The exponential multiplier for the primitive logarithmic coordinate is nonzero. -/
theorem cuspPhase_ne_zero : (2*Real.pi*Complex.I : ℂ) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

/-- Integer translates give the same exponential coordinate. -/
theorem cuspExp_add_int (s : ℂ) (k : ℤ) :
    Complex.exp (2*Real.pi*Complex.I*(s+k)) = Complex.exp (2*Real.pi*Complex.I*s) := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  exact ⟨k, by ring⟩

/-- Equality of exponential coordinates is exactly an integer translation. -/
theorem cuspExp_eq_iff (s t : ℂ) :
    Complex.exp (2*Real.pi*Complex.I*s)=Complex.exp (2*Real.pi*Complex.I*t) ↔
      ∃ k : ℤ, s=t+k := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, (mul_left_cancel₀ cuspPhase_ne_zero) ?_⟩
    rw [hk]
    ring
  · rintro ⟨k,rfl⟩
    exact ⟨k,by ring⟩

/-- The norm of the exponential coordinate depends only on logarithmic height. -/
theorem cuspExp_norm (s : ℂ) :
    ‖Complex.exp (2*Real.pi*Complex.I*s)‖ = Real.exp (-2*Real.pi*s.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

def cuspExpPoint (D : CuspPeriodData r)
    (p : LogStrip (cuspHeight D) × (Fin r → ℂ)) : ToricOpen r D.radius :=
  ⟨((fun j => Complex.exp (2*Real.pi*Complex.I*p.2 j)),
    Complex.exp (2*Real.pi*Complex.I*p.1.val)),by
    refine ⟨fun j => Complex.exp_ne_zero _, norm_pos_iff.mpr (Complex.exp_ne_zero _), ?_⟩
    rw [cuspExp_norm, ← Real.exp_log D.positive]
    apply Real.exp_lt_exp.mpr
    have hs : -Real.log D.radius/(2*Real.pi) < p.1.val.im := p.1.property
    have ht := (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) Real.pi_pos)).mp hs
    nlinarith⟩

/-- Exponential coordinates send the integral period translation to its toric action. -/
theorem cusp_lattice_relabelling (D : CuspPeriodData r) (s : LogStrip (cuspHeight D))
    (v : Fin r → ℂ) (m : Fin r → ℤ) :
    letI := cuspToricAction D
    cuspExpPoint D (s,v+(cuspGraphMatrix D s.val).mulVec (fun j => (m j:ℂ))) =
      Multiplicative.ofAdd (-m) • cuspExpPoint D (s,v) := by
  apply Subtype.ext
  apply Prod.ext
  · ext j
    change Complex.exp (2*Real.pi*Complex.I*(v j+(cuspGraphMatrix D s.val).mulVec (fun j => (m j:ℂ)) j)) =
      Complex.exp (2*Real.pi*Complex.I*v j) *
        Complex.exp (2*Real.pi*Complex.I*s.val) ^ (D.monodromy.mulVec (-m) j) *
        cuspUnit D (-m) (Complex.exp (2*Real.pi*Complex.I*s.val)) j
    have hm : ((D.monodromy.mulVec m j : ℤ) : ℂ) =
        (D.monodromy.map (Int.cast : ℤ → ℂ)).mulVec (fun i => (m i:ℂ)) j := by
      simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    have hn : (fun i => ((-m) i : ℂ)) = -(fun i => (m i : ℂ)) := by ext i; simp
    rw [← Complex.exp_int_mul, ← Complex.exp_add, cuspUnit, ← Complex.exp_add]
    congr 1
    rw [hn, Matrix.mulVec_neg]
    simp only [Matrix.mulVec_neg, Pi.neg_apply, Int.cast_neg, hm, cuspGraphMatrix,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rfl

/-- The fibres of exponential coordinates are the integral translations. -/
theorem cuspExpPoint_eq_iff (D : CuspPeriodData r)
    (p q : LogStrip (cuspHeight D) × (Fin r → ℂ)) :
    cuspExpPoint D q = cuspExpPoint D p ↔
      ∃ k : ℤ, ∃ n : Fin r → ℤ, q.1.val=p.1.val+k ∧ q.2=p.2+(fun j => (n j:ℂ)) := by
  constructor
  · intro h
    have hb := congrArg (fun z : ToricOpen r D.radius => z.val.2) h
    obtain ⟨k,hk⟩ := (cuspExp_eq_iff q.1.val p.1.val).mp hb
    have hv : ∀ j, ∃ n : ℤ, q.2 j = p.2 j+n := fun j =>
      (cuspExp_eq_iff (q.2 j) (p.2 j)).mp (congrArg (fun z : ToricOpen r D.radius => z.val.1 j) h)
    choose n hn using hv
    exact ⟨k,n,hk,funext hn⟩
  · rintro ⟨k,n,hk,hv⟩
    apply Subtype.ext
    apply Prod.ext
    · ext j
      change Complex.exp (2*Real.pi*Complex.I*q.2 j) = Complex.exp (2*Real.pi*Complex.I*p.2 j)
      rw [hv]
      exact cuspExp_add_int _ _
    · change Complex.exp (2*Real.pi*Complex.I*q.1.val) = Complex.exp (2*Real.pi*Complex.I*p.1.val)
      rw [hk]
      exact cuspExp_add_int _ _

/-- The logarithmic period relation is precisely equality in the toric quotient. -/
theorem cuspLog_equiv_toric (D : CuspPeriodData r)
    (p q : LogStrip (cuspHeight D) × (Fin r → ℂ)) :
    (∃ k : ℤ, ∃ n m : Fin r → ℤ, q.1.val=p.1.val+k ∧
      q.2=p.2+(fun j => (n j:ℂ))+(cuspGraphMatrix D p.1.val).mulVec (fun j => (m j:ℂ))) ↔
    cuspToricMk D (cuspExpPoint D p) = cuspToricMk D (cuspExpPoint D q) := by
  letI := cuspToricAction D
  change _ ↔ Quotient.mk (MulAction.orbitRel (Multiplicative (Fin r → ℤ)) _) _ = Quotient.mk _ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k,n,m,hk,hv⟩
    refine ⟨Multiplicative.ofAdd (-m), ?_⟩
    rw [← cusp_lattice_relabelling]
    apply Eq.symm
    apply (cuspExpPoint_eq_iff D _ _).mpr
    refine ⟨k,n,hk,?_⟩
    rw [hv]
    simpa only [Prod.fst, Prod.snd] using (add_right_comm p.2
      (fun j => (n j : ℂ)) ((cuspGraphMatrix D p.1.val).mulVec (fun j => (m j : ℂ))))
  · rintro ⟨ell,hell⟩
    let m := -ell.toAdd
    have ht : cuspExpPoint D (p.1,p.2+(cuspGraphMatrix D p.1.val).mulVec (fun j => (m j:ℂ))) =
        cuspExpPoint D q := by
      rw [cusp_lattice_relabelling]
      simpa [m] using hell
    obtain ⟨k,n,hk,hv⟩ := (cuspExpPoint_eq_iff D _ _).mp ht.symm
    refine ⟨k,n,m,hk,?_⟩
    rw [hv]
    simpa only [Prod.fst, Prod.snd] using (add_right_comm p.2
      ((cuspGraphMatrix D p.1.val).mulVec (fun j => (m j : ℂ))) (fun j => (n j : ℂ)))

def cuspLogRelation (D : CuspPeriodData r) : Setoid (LogStrip (cuspHeight D) × (Fin r → ℂ)) where
  r p q := ∃ k : ℤ, ∃ n m : Fin r → ℤ, q.1.val=p.1.val+k ∧
    q.2=p.2+(fun j => (n j:ℂ))+(cuspGraphMatrix D p.1.val).mulVec (fun j => (m j:ℂ))
  iseqv := by
    refine ⟨fun p => (cuspLog_equiv_toric D p p).mpr rfl, ?_, ?_⟩
    · intro p q h
      exact (cuspLog_equiv_toric D q p).mpr ((cuspLog_equiv_toric D p q).mp h).symm
    · intro p q z hp hq
      exact (cuspLog_equiv_toric D p z).mpr
        (((cuspLog_equiv_toric D p q).mp hp).trans ((cuspLog_equiv_toric D q z).mp hq))
def CuspLogQuotient (D : CuspPeriodData r) := Quotient (cuspLogRelation D)
instance cuspLogQuotientTopology (D : CuspPeriodData r) : TopologicalSpace (CuspLogQuotient D) :=
  inferInstanceAs (TopologicalSpace (Quotient (cuspLogRelation D)))
def cuspLogMk (D : CuspPeriodData r)
    (p : LogStrip (cuspHeight D) × (Fin r → ℂ)) : CuspLogQuotient D := Quotient.mk _ p

def realMatrixOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' A).toContinuousLinearMap

theorem realMatrixOperator_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    realMatrixOperator A v=A.mulVec v := rfl

/-- Matrices act continuously on the space of real linear operators. -/
def realMatrixOperatorMap (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.toLin'.toLinearMap)).toContinuousLinearMap

/-- Imaginary correction matrices vary continuously on the disc. -/
theorem cuspCorrection_continuous (D : CuspPeriodData r) :
    ContinuousOn (fun q => realMatrixOperator ((D.correction q).map Complex.im))
      (Metric.ball 0 D.radius) := by
  apply (realMatrixOperatorMap r).continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro j
  exact Complex.continuous_im.comp_continuousOn (D.holomorphic i j).continuousOn

theorem cusp_correction_small (D : CuspPeriodData r) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D.radius ∧ ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ρ →
      ‖realMatrixOperator ((2*Real.pi/Real.log ‖q‖) • (D.correction q).map Complex.im)‖ < ε := by
  have hC := (cuspCorrection_continuous D).continuousAt
    (Metric.ball_mem_nhds (0:ℂ) D.positive)
  have hlog : Tendsto (fun q : ℂ => Real.log ‖q‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have hscalar : Tendsto (fun q : ℂ => 2*Real.pi/Real.log ‖q‖) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot hlog
  have ht : Tendsto (fun q : ℂ =>
      realMatrixOperator ((2*Real.pi/Real.log ‖q‖) • (D.correction q).map Complex.im))
      (𝓝[≠] 0) (𝓝 0) := by
    change Tendsto (fun q : ℂ =>
      (realMatrixOperatorMap r) ((2*Real.pi/Real.log ‖q‖) • (D.correction q).map Complex.im))
      (𝓝[≠] 0) (𝓝 0)
    have h := hscalar.smul (hC.tendsto.mono_left nhdsWithin_le_nhds)
    simpa only [zero_smul] using h.congr (fun q =>
      ((realMatrixOperatorMap r).map_smul (2*Real.pi/Real.log ‖q‖)
        ((D.correction q).map Complex.im)).symm)
  have he : ∀ᶠ q : ℂ in 𝓝[≠] 0,
      ‖realMatrixOperator ((2*Real.pi/Real.log ‖q‖) • (D.correction q).map Complex.im)‖ < ε :=
    by simpa only [Metric.mem_ball, dist_zero_right] using
      ht.eventually (Metric.ball_mem_nhds (0 : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ)) hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨min (δ/2) (D.radius/2), lt_min (by positivity) (half_pos D.positive),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [D.positive]), ?_⟩
  intro q hq hsmall
  apply hball
  refine ⟨?_, norm_pos_iff.mp hq⟩
  simpa only [Metric.mem_ball, dist_zero_right] using
    (lt_of_lt_of_le hsmall (le_trans (min_le_left _ _) (by linarith : δ/2 ≤ δ)))

/-- The real logarithm of a correction unit is its imaginary linear period. -/
theorem cuspUnit_log_norm (D : CuspPeriodData r) (ell : Fin r → ℤ) (q : ℂ) (j : Fin r) :
    Real.log ‖cuspUnit D ell q j‖ =
      2*Real.pi*((D.correction q).map Complex.im).mulVec (fun i => (ell i:ℝ)) j := by
  have hm : ((D.correction q).mulVec (fun i => (ell i:ℂ)) j).im =
      ((D.correction q).map Complex.im).mulVec (fun i => (ell i:ℝ)) j := by
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
  simp only [cuspUnit, Complex.norm_exp, Real.log_exp]
  simp [Complex.mul_re, Complex.mul_im, hm]

theorem cusp_logarithmic_displacement (D : CuspPeriodData r) (ell : Fin r → ℤ)
    (p : ToricOpen r D.radius) :
    letI := cuspToricAction D
    let p' := Multiplicative.ofAdd ell • p
    (fun j => Real.log ‖p'.val.1 j‖-Real.log ‖p.val.1 j‖) =
      Real.log ‖p.val.2‖ • ((D.monodromy.map (Int.cast : ℤ → ℝ)+
        (2*Real.pi/Real.log ‖p.val.2‖) • (D.correction p.val.2).map Complex.im).mulVec
          (fun j => (ell j:ℝ))) := by
  have hq : p.val.2 ≠ 0 := norm_pos_iff.mp p.property.2.1
  have hlog : Real.log ‖p.val.2‖ ≠ 0 := ne_of_lt
    (Real.log_neg p.property.2.1 (p.property.2.2.trans D.less_one))
  funext j
  change Real.log ‖p.val.1 j * p.val.2 ^ (D.monodromy.mulVec ell j) * cuspUnit D ell p.val.2 j‖ -
      Real.log ‖p.val.1 j‖ = _
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero (p.property.1 j) (zpow_ne_zero _ hq)))
      (norm_ne_zero_iff.mpr ((cuspUnit_holomorphic_cocycle D ell 0).2.1 p.val.2 j)),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (p.property.1 j))
      (norm_ne_zero_iff.mpr (zpow_ne_zero _ hq)), norm_zpow, Real.log_zpow, cuspUnit_log_norm]
  have hm : ((D.monodromy.mulVec ell j:ℤ):ℝ) =
      (D.monodromy.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (ell i:ℝ)) j := by
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  simp only [hm, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- The real monodromy matrix is invertible. -/
theorem cuspMonodromy_real_unit (D : CuspPeriodData r) :
    IsUnit (D.monodromy.map (Int.cast : ℤ → ℝ)).det := by
  rw [← Int.cast_det]
  exact D.unimodular.map (Int.castRingHom ℝ)

theorem cusp_logarithmic_lower_bound (D : CuspPeriodData r) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < D.radius ∧ ∀ ell : Fin r → ℤ, ∀ p : ToricOpen r D.radius,
      ‖p.val.2‖ < ρ →
      (letI := cuspToricAction D
       let p' := Multiplicative.ofAdd ell • p
       |Real.log ‖p.val.2‖|/(2*‖realMatrixOperator ((D.monodromy.map (Int.cast : ℤ → ℝ))⁻¹)‖) *
         ‖(fun j => (ell j:ℝ))‖ ≤ ‖(fun j => Real.log ‖p'.val.1 j‖-Real.log ‖p.val.1 j‖)‖) := by
  let B := D.monodromy.map (Int.cast : ℤ → ℝ)
  have hB : IsUnit B.det := cuspMonodromy_real_unit D
  let b := ‖realMatrixOperator B⁻¹‖
  have hb : 0 < b := by
    apply norm_pos_iff.mpr
    intro he
    have hinj : Function.Injective (realMatrixOperator B⁻¹) :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_nonsing_inv_det B hB))
    have h := hinj (show realMatrixOperator B⁻¹ (fun _ => 1) = realMatrixOperator B⁻¹ 0 by rw [he]; rfl)
    have h' := congrFun h ⟨0,hr⟩
    norm_num at h'
  obtain ⟨ρ,hρ,hρD,hsmall⟩ := cusp_correction_small D (1/(2*b)) (by positivity)
  refine ⟨ρ,hρ,hρD,?_⟩
  intro ell p hp
  let x : Fin r → ℝ := fun j => (ell j:ℝ)
  let C := (2*Real.pi/Real.log ‖p.val.2‖) • (D.correction p.val.2).map Complex.im
  have hC : ‖realMatrixOperator C‖ ≤ 1/(2*b) := (hsmall p.val.2 p.property.2.1 hp).le
  have hx : ‖x‖ ≤ b*‖B.mulVec x‖ := by
    have he : realMatrixOperator B⁻¹ (B.mulVec x) = x := by
      rw [realMatrixOperator_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]
    calc
      ‖x‖ = ‖realMatrixOperator B⁻¹ (B.mulVec x)‖ := congrArg norm he.symm
      _ ≤ _ := (realMatrixOperator B⁻¹).le_opNorm _
  have ht : ‖B.mulVec x‖ ≤ ‖(B+C).mulVec x‖+‖realMatrixOperator C‖*‖x‖ := by
    calc
      ‖B.mulVec x‖ = ‖(B+C).mulVec x-C.mulVec x‖ := by rw [Matrix.add_mulVec, add_sub_cancel_right]
      _ ≤ ‖(B+C).mulVec x‖+‖C.mulVec x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl ((realMatrixOperator C).le_opNorm x)
  have hC' := mul_le_mul_of_nonneg_right hC (norm_nonneg x)
  have hhalf : b*(1/(2*b)) = 1/2 := by field_simp
  have hlower : ‖x‖/(2*b) ≤ ‖(B+C).mulVec x‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
    have ht' := mul_le_mul_of_nonneg_left ht hb.le
    have hC'' := mul_le_mul_of_nonneg_left hC' hb.le
    simp only [← mul_assoc] at hC''
    rw [hhalf] at hC''
    nlinarith
  dsimp only
  rw [cusp_logarithmic_displacement D ell p, norm_smul, Real.norm_eq_abs]
  change |Real.log ‖p.val.2‖|/(2*b)*‖x‖ ≤ |Real.log ‖p.val.2‖| *‖(B+C).mulVec x‖
  calc
    _ = |Real.log ‖p.val.2‖| *(‖x‖/(2*b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (abs_nonneg _)

/-- A logarithm divided by the primitive exponential multiplier has the required height. -/
theorem cuspLog_im (q : ℂ) :
    (Complex.log q/(2*Real.pi*Complex.I)).im = -Real.log ‖q‖/(2*Real.pi) := by
  have h := congrArg Complex.re (mul_div_cancel₀ (Complex.log q) cuspPhase_ne_zero)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im,
    mul_zero, mul_one, zero_mul, zero_add, add_zero, sub_zero, zero_sub, Complex.log_re] at h
  norm_num at h
  apply (eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mpr
  nlinarith

/-- Every point of the punctured toric domain has logarithmic coordinates. -/
theorem cuspExpPoint_surjective (D : CuspPeriodData r) : Function.Surjective (cuspExpPoint D) := by
  intro p
  let s : LogStrip (cuspHeight D) := ⟨Complex.log p.val.2/(2*Real.pi*Complex.I),by
    change -Real.log D.radius/(2*Real.pi) < (Complex.log p.val.2/(2*Real.pi*Complex.I)).im
    rw [cuspLog_im]
    apply (div_lt_div_iff_of_pos_right (mul_pos (by norm_num) Real.pi_pos)).mpr
    exact neg_lt_neg (Real.log_lt_log p.property.2.1 p.property.2.2)⟩
  refine ⟨(s, fun j => Complex.log (p.val.1 j)/(2*Real.pi*Complex.I)), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · ext j
    exact (congrArg Complex.exp (mul_div_cancel₀ _ cuspPhase_ne_zero)).trans
      (Complex.exp_log (p.property.1 j))
  · exact (congrArg Complex.exp (mul_div_cancel₀ _ cuspPhase_ne_zero)).trans
      (Complex.exp_log (norm_pos_iff.mp p.property.2.1))

/-- Exponential coordinates are continuous. -/
theorem cuspExpPoint_continuous (D : CuspPeriodData r) : Continuous (cuspExpPoint D) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    exact Complex.continuous_exp.comp (continuous_const.mul ((continuous_apply j).comp continuous_snd))
  · exact Complex.continuous_exp.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))

/-- Exponential coordinates are open onto the punctured toric domain. -/
theorem cuspExpPoint_open (D : CuspPeriodData r) : IsOpenMap (cuspExpPoint D) := by
  have hexp : IsOpenMap (fun s : ℂ => Complex.exp (2*Real.pi*Complex.I*s)) :=
    Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ cuspPhase_ne_zero).isOpenMap
  have hpi : IsOpenMap (fun v : Fin r → ℂ => fun j => Complex.exp (2*Real.pi*Complex.I*v j)) :=
    IsOpenMap.piMap (fun _ => hexp) (by simp)
  have hbase : IsOpenMap (fun p : LogStrip (cuspHeight D) × (Fin r → ℂ) => (p.2,p.1.val)) :=
    ((Homeomorph.refl (Fin r → ℂ)).isOpenMap.prodMap (logStripOpen (cuspHeight D)).isOpen.isOpenMap_subtype_val).comp
      (Homeomorph.prodComm (LogStrip (cuspHeight D)) (Fin r → ℂ)).isOpenMap
  exact (toricOpenSet r D.radius).isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr
    ((hpi.prodMap hexp).comp hbase)

/-- The map induced by exponential coordinates on the logarithmic quotient. -/
def cuspExponentiationMap (D : CuspPeriodData r) : CuspLogQuotient D → CuspToricQuotient D :=
  Quotient.lift (fun p => cuspToricMk D (cuspExpPoint D p))
    (fun p q h => (cuspLog_equiv_toric D p q).mp h)

def cuspExponentiation (D : CuspPeriodData r) : CuspLogQuotient D ≃ₜ CuspToricQuotient D := by
  have ht : IsQuotientMap (cuspToricMk D) := by
    letI := cuspToricAction D
    exact isQuotientMap_quotient_mk'
  have hl : IsQuotientMap (cuspLogMk D) := isQuotientMap_quotient_mk'
  have he : Continuous (cuspExponentiationMap D) :=
    continuous_quot_lift _ (ht.continuous.comp (cuspExpPoint_continuous D))
  have hq : IsQuotientMap (cuspExponentiationMap D) :=
    IsQuotientMap.of_comp hl.continuous he
      (ht.comp ((cuspExpPoint_open D).isQuotientMap
        (cuspExpPoint_continuous D) (cuspExpPoint_surjective D)))
  have hi : Function.Injective (cuspExponentiationMap D) := by
    intro p q
    induction p using Quotient.inductionOn with | h p =>
      induction q using Quotient.inductionOn with | h q =>
        intro h
        exact Quotient.sound ((cuspLog_equiv_toric D p q).mpr h)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq,hi⟩).homeomorph (cuspExponentiationMap D)

theorem cuspExponentiation_mk (D : CuspPeriodData r)
    (p : LogStrip (cuspHeight D) × (Fin r → ℂ)) :
    cuspExponentiation D (cuspLogMk D p) = cuspToricMk D (cuspExpPoint D p) := rfl

theorem cuspExponentiation_log_inverse (D : CuspPeriodData r) (p : ToricOpen r D.radius)
    (s : LogStrip (cuspHeight D)) (v : Fin r → ℂ)
    (hs : Complex.exp (2*Real.pi*Complex.I*s.val)=p.val.2)
    (hv : ∀ j, Complex.exp (2*Real.pi*Complex.I*v j)=p.val.1 j) :
    (cuspExponentiation D).symm (cuspToricMk D p)=cuspLogMk D (s,v) := by
  apply (cuspExponentiation D).injective
  rw [Homeomorph.apply_symm_apply, cuspExponentiation_mk]
  congr 1
  apply Subtype.ext
  exact Prod.ext (funext hv).symm hs.symm

/-- The matrix of real logarithmic displacements. -/
def cuspDrift (D : CuspPeriodData r) (q : ℂ) : Matrix (Fin r) (Fin r) ℝ :=
  Real.log ‖q‖ • D.monodromy.map (Int.cast : ℤ → ℝ) +
    (2*Real.pi) • (D.correction q).map Complex.im

/-- Nondegenerate real periods give a nonsingular logarithmic displacement matrix. -/
theorem cuspDrift_unit (D : CuspPeriodData r) (q : ℂ) (hq : 0 < ‖q‖) (hρ : ‖q‖ < D.radius) :
    IsUnit (cuspDrift D q).det := by
  let s := Complex.log q/(2*Real.pi*Complex.I)
  have hs : -Real.log D.radius/(2*Real.pi) < s.im := by
    rw [cuspLog_im]
    apply (div_lt_div_iff_of_pos_right (mul_pos (by norm_num) Real.pi_pos)).mpr
    exact neg_lt_neg (Real.log_lt_log hq hρ)
  have he : Complex.exp (2*Real.pi*Complex.I*s)=q :=
    (congrArg Complex.exp (mul_div_cancel₀ _ cuspPhase_ne_zero)).trans
      (Complex.exp_log (norm_pos_iff.mp hq))
  have hZ : IsUnit ((cuspGraphMatrix D s).map Complex.im).det := D.nondegenerate s hs
  have hmat : cuspDrift D q = (2*Real.pi) • (cuspGraphMatrix D s).map Complex.im := by
    ext i j
    simp only [cuspDrift, cuspGraphMatrix, he, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_add]
    change Real.log ‖q‖ * (D.monodromy i j:ℝ) + 2*Real.pi*(D.correction q i j).im =
      2*Real.pi*(-s.im*(D.monodromy i j:ℝ)+(D.correction q i j).im)
    rw [cuspLog_im]
    field_simp
  rw [hmat, Matrix.det_smul]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))).mul hZ

/-- The displacement matrix varies continuously on the punctured toric domain. -/
theorem cuspDrift_continuous (D : CuspPeriodData r) :
    Continuous (fun p : ToricOpen r D.radius => cuspDrift D p.val.2) := by
  have hq : Continuous (fun p : ToricOpen r D.radius => p.val.2) := continuous_snd.comp continuous_subtype_val
  have hlog : Continuous (fun p : ToricOpen r D.radius => Real.log ‖p.val.2‖) :=
    hq.norm.log (fun p => ne_of_gt p.property.2.1)
  change Continuous (fun p : ToricOpen r D.radius =>
    Real.log ‖p.val.2‖ • D.monodromy.map (Int.cast : ℤ → ℝ) +
      (2*Real.pi) • (D.correction p.val.2).map Complex.im)
  apply Continuous.add (hlog.smul continuous_const)
  change Continuous (fun p : ToricOpen r D.radius => fun i j =>
    (2*Real.pi)*(D.correction p.val.2 i j).im)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Continuous.mul continuous_const
  apply Complex.continuous_im.comp
  exact (D.holomorphic i j).continuousOn.comp_continuous hq
    (fun p => by simpa only [Metric.mem_ball, dist_zero_right] using p.property.2.2)

/-- Integer toric translations add their integer vector in normalized logarithmic coordinates. -/
def cuspToricCoordinate (D : CuspPeriodData r) (p : ToricOpen r D.radius) : Fin r → ℝ :=
  (cuspDrift D p.val.2)⁻¹.mulVec (fun j => Real.log ‖p.val.1 j‖)

/-- Normalized logarithmic coordinates are continuous. -/
theorem cuspToricCoordinate_continuous (D : CuspPeriodData r) : Continuous (cuspToricCoordinate D) := by
  have hinv : Continuous (fun p : ToricOpen r D.radius => (cuspDrift D p.val.2)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (continuousAt_matrix_inv _ ?_).comp (cuspDrift_continuous D).continuousAt
    change ContinuousAt (fun x : ℝ => Ring.inverse x) _
    simpa only [Ring.inverse_eq_inv] using continuousAt_inv₀
      (cuspDrift_unit D p.val.2 p.property.2.1 p.property.2.2).ne_zero
  have hu : Continuous (fun p : ToricOpen r D.radius => fun j => Real.log ‖p.val.1 j‖) := by
    apply continuous_pi
    intro j
    exact ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)).norm.log
      (fun p => norm_ne_zero_iff.mpr (p.property.1 j))
  exact hinv.matrix_mulVec hu

/-- Real logarithmic coordinates conjugate the toric action to integer translations. -/
theorem cuspToricCoordinate_smul (D : CuspPeriodData r) (ell : Fin r → ℤ)
    (p : ToricOpen r D.radius) :
    letI := cuspToricAction D
    cuspToricCoordinate D (Multiplicative.ofAdd ell • p) =
      cuspToricCoordinate D p + (fun j => (ell j:ℝ)) := by
  letI := cuspToricAction D
  have hlog : Real.log ‖p.val.2‖ ≠ 0 := ne_of_lt
    (Real.log_neg p.property.2.1 (p.property.2.2.trans D.less_one))
  have hm : Real.log ‖p.val.2‖ • (D.monodromy.map (Int.cast : ℤ → ℝ)+
      (2*Real.pi/Real.log ‖p.val.2‖) • (D.correction p.val.2).map Complex.im) =
      cuspDrift D p.val.2 := by
    ext i j
    simp only [cuspDrift, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    field_simp
  have hd := cusp_logarithmic_displacement D ell p
  dsimp only at hd
  rw [← Matrix.smul_mulVec, hm] at hd
  change (fun j => Real.log ‖(Multiplicative.ofAdd ell • p : ToricOpen r D.radius).val.1 j‖) -
    (fun j => Real.log ‖p.val.1 j‖) = _ at hd
  have hv := sub_eq_iff_eq_add.mp hd
  change (cuspDrift D p.val.2)⁻¹.mulVec
      (fun j => Real.log ‖(Multiplicative.ofAdd ell • p : ToricOpen r D.radius).val.1 j‖) = _
  rw [hv, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (cuspDrift_unit D p.val.2 p.property.2.1 p.property.2.2), Matrix.one_mulVec]
  exact add_comm _ _

/-- The toric action is holomorphic in the standard open-subset charts. -/
theorem cuspToricAction_holomorphic (D : CuspPeriodData r) (ell : Multiplicative (Fin r → ℤ)) :
    letI := cuspToricAction D
    ContMDiff 𝓘(ℂ, (Fin r → ℂ) × ℂ) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
      (fun p : ToricOpen r D.radius => ell • p) := by
  letI := cuspToricAction D
  apply (ComplexManifold.holomorphic_into_open_iff (toricOpenSet r D.radius) _).mpr
  let f : ((Fin r → ℂ) × ℂ) → ((Fin r → ℂ) × ℂ) := fun p =>
    ((fun j => p.1 j * p.2 ^ (D.monodromy.mulVec ell.toAdd j) * cuspUnit D ell.toAdd p.2 j),p.2)
  change ContMDiff 𝓘(ℂ, (Fin r → ℂ) × ℂ) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
    (fun p : ToricOpen r D.radius => f p.val)
  apply (ComplexManifold.holomorphic_on_open_iff (toricOpenSet r D.radius) f).mp
  apply ContDiffOn.contMDiffOn
  intro p hp
  have hq : AnalyticAt ℂ (fun p : (Fin r → ℂ) × ℂ => p.2) p :=
    (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ℂ).analyticAt p
  have hu : ∀ j, AnalyticAt ℂ (fun p : (Fin r → ℂ) × ℂ => p.1 j) p := fun j =>
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ℂ)).analyticAt p
  have hA : AnalyticAt ℂ f p := (AnalyticAt.pi fun j =>
    ((hu j).mul (hq.zpow (norm_pos_iff.mp hp.2.1))).mul
      (((cuspUnit_holomorphic_cocycle D ell.toAdd 0).1 j p.2
        (by simpa only [Metric.mem_ball, dist_zero_right] using hp.2.2)).comp hq)).prod hq
  exact hA.contDiffAt.contDiffWithinAt

/-- The toric orbit projection is a covering. -/
theorem cuspToricMk_covering (D : CuspPeriodData r) :
    letI := cuspToricAction D
    IsQuotientCoveringMap (cuspToricMk D) (Multiplicative (Fin r → ℤ)) := by
  letI := cuspToricAction D
  refine { toIsQuotientMap := isQuotientMap_quotient_mk',
           continuous_const_smul := fun ell => (cuspToricAction_holomorphic D ell).continuous,
           apply_eq_iff_mem_orbit := fun {p q} => Quotient.eq,
           disjoint := ?_ }
  intro p
  let U : Set (ToricOpen r D.radius) :=
    {x | ∀ j, |cuspToricCoordinate D x j-cuspToricCoordinate D p j| < 1/4}
  have hU : IsOpen U := by
    simpa only [U, Set.iInter_ofPred, Function.comp_apply, Pi.sub_apply] using isOpen_iInter_of_finite (fun j : Fin r =>
      isOpen_lt ((((continuous_apply j).comp (cuspToricCoordinate_continuous D)).sub continuous_const).abs)
        (continuous_const : Continuous (fun _ : ToricOpen r D.radius => (1/4:ℝ))))
  refine ⟨U,hU.mem_nhds (by simp [U]),?_⟩
  intro ell hell
  obtain ⟨y,⟨x,hx,rfl⟩,hy⟩ := hell
  apply Multiplicative.toAdd.injective
  funext j
  have hx' : |cuspToricCoordinate D x j-cuspToricCoordinate D p j| < 1/4 := hx j
  have hy' : |cuspToricCoordinate D x j+(ell.toAdd j:ℝ)-cuspToricCoordinate D p j| < 1/4 := by
    have h := hy j
    rw [show ell = Multiplicative.ofAdd ell.toAdd from rfl, cuspToricCoordinate_smul] at h
    exact h
  obtain ⟨hx1,hx2⟩ := abs_lt.mp hx'
  obtain ⟨hy1,hy2⟩ := abs_lt.mp hy'
  have h1 : (-1:ℝ) < ell.toAdd j := by linarith
  have h2 : (ell.toAdd j:ℝ) < 1 := by linarith
  have h1' : (-1:ℤ) < ell.toAdd j := by exact_mod_cast h1
  have h2' : ell.toAdd j < (1:ℤ) := by exact_mod_cast h2
  change ell.toAdd j=0
  omega

def cuspToricAtlas (D : CuspPeriodData r) : Atlas ((Fin r → ℂ) × ℂ) (CuspToricQuotient D) :=
  letI := cuspToricAction D
  quotientAtlas ⟨inferInstance,inferInstance⟩ (cuspToricMk_covering D) (cuspToricAction_holomorphic D)

theorem cuspToricMk_localBiholomorphic (D : CuspPeriodData r) :
    letI := (cuspToricAtlas D).charts
    IsLocalDiffeomorph 𝓘(ℂ, (Fin r → ℂ) × ℂ)
      𝓘(ℂ, (Fin r → ℂ) × ℂ) 1 (cuspToricMk D) := by
  letI := cuspToricAction D
  exact (ComplexManifold.quotient_isManifold (cuspToricMk_covering D) (cuspToricAction_holomorphic D)).2

/-- The logarithmic quotient with the complex structure transported from toric coordinates. -/
def cuspLogTransportAtlas (D : CuspPeriodData r) :
    Atlas ((Fin r → ℂ) × ℂ) (CuspLogQuotient D) where
  charts := letI := (cuspToricAtlas D).charts
    ManifoldAtlasTransport.chartedSpace (H := (Fin r → ℂ) × ℂ) (cuspExponentiation D).symm
  manifold := by
    letI := (cuspToricAtlas D).charts
    letI := (cuspToricAtlas D).manifold
    exact ManifoldAtlasTransport.isManifold 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1 (cuspExponentiation D).symm

def cuspLogAtlas (D : CuspPeriodData r) : Atlas (ℂ × (Fin r → ℂ)) (CuspLogQuotient D) where
  charts := letI := (cuspLogTransportAtlas D).charts
    ComplexManifold.modelChange (M := CuspLogQuotient D) (ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) ℂ)
  manifold := by
    letI := (cuspLogTransportAtlas D).charts
    letI := (cuspLogTransportAtlas D).manifold
    exact ComplexManifold.modelChange_isManifold (ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) ℂ)

theorem cuspExponentiation_biholomorphic (D : CuspPeriodData r) :
    Bihol (cuspLogAtlas D).charts (cuspToricAtlas D).charts (cuspExponentiation D) := by
  have ht : Bihol (cuspToricAtlas D).charts (cuspLogTransportAtlas D).charts
      (cuspExponentiation D).symm := by
    letI := (cuspToricAtlas D).charts
    letI := (cuspToricAtlas D).manifold
    obtain ⟨d,hd⟩ := ComplexManifold.transport_biholomorph (E := (Fin r → ℂ) × ℂ) (cuspExponentiation D).symm
    letI := (cuspLogTransportAtlas D).charts
    constructor
    · rw [← hd]
      exact d.contMDiff
    · rw [← hd]
      exact d.symm.contMDiff
  have hm := hol_modelChange (cuspLogTransportAtlas D)
    (ContinuousLinearEquiv.prodComm ℂ (Fin r → ℂ) ℂ)
  constructor
  · intro x
    exact holAt_of_eventuallyEq_comp (cuspLogAtlas D).charts (cuspLogTransportAtlas D).charts
      (cuspToricAtlas D).charts (ht.2 x) (hm.2 x) Filter.EventuallyEq.rfl
  · intro x
    exact holAt_of_eventuallyEq_comp (cuspToricAtlas D).charts (cuspLogTransportAtlas D).charts
      (cuspLogAtlas D).charts (hm.1 ((cuspExponentiation D).symm x)) (ht.1 x) Filter.EventuallyEq.rfl

/-- A product of holomorphic local diffeomorphisms is a local diffeomorphism. -/
theorem cusp_localDiffeomorph_prod
    {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    [ChartedSpace E X] [ChartedSpace E' X'] [ChartedSpace F Y] [ChartedSpace F' Y']
    {f : X → Y} {g : X' → Y'} {x : X} {x' : X'}
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f x)
    (hg : IsLocalDiffeomorphAt 𝓘(ℂ, E') 𝓘(ℂ, F') 1 g x') :
    letI : ChartedSpace (E × E') (X × X') := prodChartedSpace E X E' X'
    letI : ChartedSpace (F × F') (Y × Y') := prodChartedSpace F Y F' Y'
    IsLocalDiffeomorphAt 𝓘(ℂ, E × E') 𝓘(ℂ, F × F') 1 (Prod.map f g) (x,x') := by
  obtain ⟨Φ,hx,hΦ⟩ := hf
  obtain ⟨Ψ,hx',hΨ⟩ := hg
  letI : ChartedSpace (E × E') (X × X') := prodChartedSpace E X E' X'
  letI : ChartedSpace (F × F') (Y × Y') := prodChartedSpace F Y F' Y'
  let Θ : PartialDiffeomorph 𝓘(ℂ, E × E') 𝓘(ℂ, F × F') (X × X') (Y × Y') 1 :=
    { Φ.toOpenPartialHomeomorph.prod Ψ.toOpenPartialHomeomorph with
      contMDiffOn_toFun := by
        rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
        exact Φ.contMDiffOn_toFun.prodMap Ψ.contMDiffOn_toFun
      contMDiffOn_invFun := by
        rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod]
        exact Φ.contMDiffOn_invFun.prodMap Ψ.contMDiffOn_invFun }
  exact ⟨Θ, ⟨hx,hx'⟩,fun p hp => Prod.ext (hΦ hp.1) (hΨ hp.2)⟩

/-- An injective local diffeomorphism can be cancelled from a composite. -/
theorem cusp_localDiffeomorph_cancel
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace E X] [ChartedSpace F Y] [ChartedSpace G Z]
    {f : X → Y} {g : Y → Z} {x : X} (hi : Function.Injective g)
    (hf : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, G) 1 (g ∘ f) x)
    (hg : IsLocalDiffeomorphAt 𝓘(ℂ, F) 𝓘(ℂ, G) 1 g (f x)) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f x := by
  obtain ⟨Φ,hx,hΦ⟩ := hf
  obtain ⟨Ψ,hy,hΨ⟩ := hg
  refine ⟨Φ.trans Ψ.symm, ⟨hx,?_⟩,?_⟩
  · change Φ x ∈ Ψ.target
    rw [← hΦ hx, Function.comp_apply, hΨ hy]
    exact Ψ.map_source hy
  · intro y hy'
    apply hi
    change g (f y) = g (Ψ.symm (Φ y))
    change (g ∘ f) y = g (Ψ.symm (Φ y))
    have hyt : Φ y ∈ Ψ.target := hy'.2
    have hys : Ψ.symm (Φ y) ∈ Ψ.source := Ψ.map_target hyt
    exact (hΦ hy'.1).trans ((Ψ.right_inv hyt).symm.trans (hΨ hys).symm)

/-- A holomorphic map with an everywhere invertible derivative is a local diffeomorphism. -/
theorem cusp_localDiffeomorph_of_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (hf : ContDiff ℂ 1 f) (L : E → E ≃L[ℂ] F)
    (hL : ∀ x, HasFDerivAt f (L x : E →L[ℂ] F) x) :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) 1 f := by
  intro x
  let e := hf.contDiffAt.toOpenPartialHomeomorph f (hL x) one_ne_zero
  let d : PartialDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) E F 1 :=
    { e with
      contMDiffOn_toFun := hf.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        apply ContDiffOn.contMDiffOn
        intro y hy
        exact (e.contDiffAt_symm hy (hL (e.symm y)) hf.contDiffAt).contDiffWithinAt }
  exact ⟨d,hf.contDiffAt.mem_toOpenPartialHomeomorph_source (hL x) one_ne_zero,fun _ _ => rfl⟩

/-- The derivative coefficient of the primitive exponential coordinate. -/
def cuspExpWeight (z : ℂ) : ℂ := Complex.exp (2*Real.pi*Complex.I*z)*(2*Real.pi*Complex.I)

theorem cuspExpWeight_ne_zero (z : ℂ) : cuspExpWeight z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) cuspPhase_ne_zero

/-- The derivative of exponential product coordinates. -/
def cuspExpDerivative (p : ℂ × (Fin r → ℂ)) :
    (ℂ × (Fin r → ℂ)) ≃L[ℂ] ((Fin r → ℂ) × ℂ) where
  toFun v := ((fun j => cuspExpWeight (p.2 j)*v.2 j),cuspExpWeight p.1*v.1)
  invFun w := (w.2/cuspExpWeight p.1, fun j => w.1 j/cuspExpWeight (p.2 j))
  left_inv v := by
    apply Prod.ext
    · exact mul_div_cancel_left₀ _ (cuspExpWeight_ne_zero _)
    · ext j
      exact mul_div_cancel_left₀ _ (cuspExpWeight_ne_zero _)
  right_inv w := by
    apply Prod.ext
    · ext j
      exact mul_div_cancel₀ _ (cuspExpWeight_ne_zero _)
    · exact mul_div_cancel₀ _ (cuspExpWeight_ne_zero _)
  map_add' v w := by
    apply Prod.ext
    · ext j
      exact mul_add _ _ _
    · exact mul_add _ _ _
  map_smul' c v := by
    apply Prod.ext
    · ext j
      change _*(c*_)=c*(_*_)
      ring
    · change _*(c*_)=c*(_*_)
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The ambient exponential map is a holomorphic local diffeomorphism. -/
theorem cuspExpAmbient_local :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
      (fun p : ℂ × (Fin r → ℂ) =>
        ((fun j => Complex.exp (2*Real.pi*Complex.I*p.2 j)),Complex.exp (2*Real.pi*Complex.I*p.1))) := by
  apply cusp_localDiffeomorph_of_derivative _ (by fun_prop) cuspExpDerivative
  intro p
  have hs := (((ContinuousLinearMap.fst ℂ ℂ (Fin r → ℂ)).hasFDerivAt (x := p)).const_mul
    (2*Real.pi*Complex.I)).cexp
  have hv := fun j : Fin r =>
    ((((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ (Fin r → ℂ))).hasFDerivAt (x := p)).const_mul
      (2*Real.pi*Complex.I)).cexp
  have h := (hasFDerivAt_pi.mpr hv).prodMk hs
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · ext j
    simp [cuspExpDerivative, cuspExpWeight, mul_assoc]
  · simp [cuspExpDerivative, cuspExpWeight, mul_assoc]

/-- The punctured exponential map is a holomorphic local diffeomorphism. -/
theorem cuspExpPoint_local (D : CuspPeriodData r) :
    letI := (logProductAtlas (F := Fin r → ℂ) (cuspHeight D)).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
      (cuspExpPoint D) := by
  letI := (logProductAtlas (F := Fin r → ℂ) (cuspHeight D)).charts
  intro p
  have hs : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, ℂ × (Fin r → ℂ)) 1
      (fun p : LogStrip (cuspHeight D) × (Fin r → ℂ) => (p.1.val,p.2)) p := by
    have h := cusp_localDiffeomorph_prod
      (ComplexManifold.open_inclusion (E := ℂ) (logStripOpen (cuspHeight D)) p.1)
      ((Diffeomorph.refl 𝓘(ℂ, Fin r → ℂ) (Fin r → ℂ) 1).isLocalDiffeomorph p.2)
    rw [chartedSpaceSelf_prod] at h
    exact h
  have hc : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
      (Subtype.val ∘ cuspExpPoint D) p :=
    hs.comp (K := 𝓘(ℂ, (Fin r → ℂ) × ℂ)) (P := (Fin r → ℂ) × ℂ)
      (cuspExpAmbient_local (p.1.val,p.2))
  exact cusp_localDiffeomorph_cancel Subtype.val_injective hc
    (ComplexManifold.open_inclusion (E := (Fin r → ℂ) × ℂ) (toricOpenSet r D.radius) (cuspExpPoint D p))

theorem cuspLogMk_localBiholomorphic (D : CuspPeriodData r) :
    letI := (logProductAtlas (F := Fin r → ℂ) (cuspHeight D)).charts
    letI := (cuspLogAtlas D).charts
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × (Fin r → ℂ))
      𝓘(ℂ, ℂ × (Fin r → ℂ)) 1 (cuspLogMk D) := by
  letI := (logProductAtlas (F := Fin r → ℂ) (cuspHeight D)).charts
  letI := (cuspLogAtlas D).charts
  letI := (cuspToricAtlas D).charts
  let e : Diffeomorph 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, (Fin r → ℂ) × ℂ)
      (CuspLogQuotient D) (CuspToricQuotient D) 1 :=
    { (cuspExponentiation D).toEquiv with
      contMDiff_toFun := (cuspExponentiation_biholomorphic D).1
      contMDiff_invFun := (cuspExponentiation_biholomorphic D).2 }
  intro p
  have hc : IsLocalDiffeomorphAt 𝓘(ℂ, ℂ × (Fin r → ℂ)) 𝓘(ℂ, (Fin r → ℂ) × ℂ) 1
      (e ∘ cuspLogMk D) p :=
    (cuspExpPoint_local D p).comp (K := 𝓘(ℂ, (Fin r → ℂ) × ℂ)) (P := CuspToricQuotient D)
      (cuspToricMk_localBiholomorphic D (cuspExpPoint D p))
  exact cusp_localDiffeomorph_cancel e.injective hc (e.isLocalDiffeomorph (cuspLogMk D p))

end ComplexGeometry
end
