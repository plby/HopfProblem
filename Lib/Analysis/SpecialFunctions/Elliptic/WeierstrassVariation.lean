module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Lib.Analysis.Complex.Osgood

/-!
# The Weierstrass function as a function of the lattice

The Weierstrass series is written as a sum over `ℤ × ℤ` for an arbitrary pair of periods
`ω = (ω₁, ω₂)`. For an `ℝ`-independent pair it agrees with Mathlib's `PeriodPair.weierstrassP`.
The lattice points of nearby pairs satisfy a uniform lower bound, which gives local uniform
domination of the series in the periods and the variable jointly; together with homogeneity and
Osgood's lemma this proves joint analyticity off the lattice points.
-/

@[expose] public noncomputable section
open Set Filter Topology
open scoped BigOperators
set_option autoImplicit false
namespace Elliptic

/-- The lattice point `n₁ ω₁ + n₂ ω₂`. -/
def latticePoint (ω : ℂ × ℂ) (n : ℤ × ℤ) : ℂ := n.1*ω.1+n.2*ω.2
/-- Two periods are independent over `ℝ`. -/
def independentPeriods (ω : ℂ × ℂ) : Prop := LinearIndependent ℝ ![ω.1, ω.2]
/-- The `n`-th summand of the Weierstrass series; for `n = 0` it is `1 / x ^ 2`. -/
def summand (ω : ℂ × ℂ) (x : ℂ) (n : ℤ × ℤ) : ℂ :=
  1/(x-latticePoint ω n)^2-1/(latticePoint ω n)^2
/-- The Weierstrass function of the lattice spanned by `ω`, as a sum over `ℤ × ℤ`. -/
def weierstrass (ω : ℂ × ℂ) (x : ℂ) : ℂ := ∑' n : ℤ × ℤ, summand ω x n
/-- Pairs of independent periods and points off their lattice. -/
def regularPairs : Set ((ℂ × ℂ) × ℂ) :=
  {p | independentPeriods p.1 ∧ ∀ n, p.2 ≠ latticePoint p.1 n}

/-- The period pair of an independent pair. -/
private def pair (ω : ℂ × ℂ) (hω : independentPeriods ω) : PeriodPair := ⟨ω.1, ω.2, hω⟩

private lemma pair_equiv_apply (ω : ℂ × ℂ) (hω : independentPeriods ω) (n : ℤ × ℤ) :
    (((pair ω hω).latticeEquivProd.symm.toEquiv n : (pair ω hω).lattice) : ℂ) =
      latticePoint ω n :=
  (PeriodPair.latticeEquiv_symm_apply (pair ω hω) n).trans (by simp [pair, latticePoint])

private lemma summand_eq_lattice (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) :
    summand ω x = (fun l : (pair ω hω).lattice => 1 / (x - l) ^ 2 - 1 / (l : ℂ) ^ 2) ∘
      (pair ω hω).latticeEquivProd.symm.toEquiv := by
  funext n
  simp only [Function.comp_apply, pair_equiv_apply, summand]

private lemma hasSum_summand (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) :
    HasSum (summand ω x) ((pair ω hω).weierstrassP x) := by
  rw [summand_eq_lattice ω hω x]
  exact ((pair ω hω).latticeEquivProd.symm.toEquiv.hasSum_iff).2
    ((pair ω hω).hasSum_weierstrassP x)

private lemma weierstrass_eq_pair (ω : ℂ × ℂ) (hω : independentPeriods ω) :
    weierstrass ω = (pair ω hω).weierstrassP :=
  funext fun x => (hasSum_summand ω hω x).tsum_eq

private lemma mem_pair_lattice (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ) :
    x ∈ (pair ω hω).lattice ↔ ∃ n, x = latticePoint ω n := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨(m, n), by simp [latticePoint, pair, ← h]⟩
  · rintro ⟨n, h⟩
    exact ⟨n.1, n.2, by simp [latticePoint, pair, h]⟩

/-- The series agrees with Mathlib's Weierstrass function of the period pair. -/
theorem weierstrass_eq (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) :
    weierstrass (L.ω₁,L.ω₂) x = L.weierstrassP x :=
  (hasSum_summand (L.ω₁, L.ω₂) L.indep x).tsum_eq

private lemma independent_iff (ω : ℂ × ℂ) :
    independentPeriods ω ↔ ∀ s t : ℝ, (s : ℂ) * ω.1 + (t : ℂ) * ω.2 = 0 → s = 0 ∧ t = 0 := by
  simp only [independentPeriods, LinearIndependent.pair_iff, Complex.real_smul]

private lemma latticePoint_ne_zero (ω : ℂ × ℂ) (hω : independentPeriods ω) (n : ℤ × ℤ)
    (hn : n ≠ 0) : latticePoint ω n ≠ 0 := by
  intro h
  have := (independent_iff ω).1 hω n.1 n.2 (by simpa [latticePoint] using h)
  exact hn (Prod.ext (by exact_mod_cast this.1) (by exact_mod_cast this.2))

/-- A uniform real lower bound for the linear map `t ↦ t₁ ω₁' + t₂ ω₂'` near an independent
pair. -/
private lemma real_lower_bound (ω : ℂ × ℂ) (hω : independentPeriods ω) :
    ∃ m : ℝ, 0 < m ∧ ∀ ω' ∈ Metric.ball ω (m / 4), ∀ t : ℝ × ℝ,
      m / 2 * ‖t‖ ≤ ‖(t.1 : ℂ) * ω'.1 + (t.2 : ℂ) * ω'.2‖ := by
  let g : ℝ × ℝ → ℝ := fun t => ‖(t.1 : ℂ) * ω.1 + (t.2 : ℂ) * ω.2‖
  have hg : Continuous g := by fun_prop
  have hS : IsCompact (Metric.sphere (0 : ℝ × ℝ) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := ⟨(1, 0), by simp⟩
  obtain ⟨t₀, ht₀, hmin⟩ := hS.exists_isMinOn hSne hg.continuousOn
  have hm : 0 < g t₀ := by
    rcases (norm_nonneg ((t₀.1 : ℂ) * ω.1 + (t₀.2 : ℂ) * ω.2)).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := (independent_iff ω).1 hω t₀.1 t₀.2 (norm_eq_zero.1 h.symm)
    have : t₀ = 0 := Prod.ext h0.1 h0.2
    simp [this] at ht₀
  have hlin : ∀ t : ℝ × ℝ, g t₀ * ‖t‖ ≤ g t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [g]
    have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
    have hs : ‖t‖⁻¹ • t ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
      simp [norm_smul, hn.ne']
    have h1 := isMinOn_iff.1 hmin _ hs
    have hsc : g (‖t‖⁻¹ • t) = ‖t‖⁻¹ * g t := by
      simp only [g, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
      rw [show ((‖t‖⁻¹ : ℝ) : ℂ) * (t.1 : ℂ) * ω.1 + ((‖t‖⁻¹ : ℝ) : ℂ) * (t.2 : ℂ) * ω.2 =
          ((‖t‖⁻¹ : ℝ) : ℂ) * ((t.1 : ℂ) * ω.1 + (t.2 : ℂ) * ω.2) by ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hsc] at h1
    calc g t₀ * ‖t‖ ≤ ‖t‖⁻¹ * g t * ‖t‖ := mul_le_mul_of_nonneg_right h1 hn.le
      _ = g t := by field_simp
  refine ⟨g t₀, hm, fun ω' hω' t => ?_⟩
  have hd : ‖ω' - ω‖ < g t₀ / 4 := by simpa [dist_eq_norm] using hω'
  have hd1 : ‖ω'.1 - ω.1‖ ≤ ‖ω' - ω‖ := norm_fst_le (ω' - ω)
  have hd2 : ‖ω'.2 - ω.2‖ ≤ ‖ω' - ω‖ := norm_snd_le (ω' - ω)
  have ht1 : ‖(t.1 : ℂ)‖ ≤ ‖t‖ := by rw [Complex.norm_real]; exact norm_fst_le t
  have ht2 : ‖(t.2 : ℂ)‖ ≤ ‖t‖ := by rw [Complex.norm_real]; exact norm_snd_le t
  have hdiff : ‖(t.1 : ℂ) * (ω'.1 - ω.1) + (t.2 : ℂ) * (ω'.2 - ω.2)‖ ≤ g t₀ / 2 * ‖t‖ := by
    calc _ ≤ ‖(t.1 : ℂ)‖ * ‖ω'.1 - ω.1‖ + ‖(t.2 : ℂ)‖ * ‖ω'.2 - ω.2‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖t‖ * (g t₀ / 4) + ‖t‖ * (g t₀ / 4) := by
          gcongr
          · exact hd1.trans hd.le
          · exact hd2.trans hd.le
      _ = g t₀ / 2 * ‖t‖ := by ring
  have heq : (t.1 : ℂ) * ω'.1 + (t.2 : ℂ) * ω'.2 = ((t.1 : ℂ) * ω.1 + (t.2 : ℂ) * ω.2) +
      ((t.1 : ℂ) * (ω'.1 - ω.1) + (t.2 : ℂ) * (ω'.2 - ω.2)) := by ring
  rw [heq]
  have := norm_sub_norm_le ((t.1 : ℂ) * ω.1 + (t.2 : ℂ) * ω.2)
    (-((t.1 : ℂ) * (ω'.1 - ω.1) + (t.2 : ℂ) * (ω'.2 - ω.2)))
  rw [sub_neg_eq_add, norm_neg] at this
  have h2 := hlin t
  simp only [g] at h2
  linarith

private lemma sqrt_le_two_norm (n : ℤ × ℤ) :
    Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ≤ 2 * ‖((n.1 : ℝ), (n.2 : ℝ))‖ := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : |(n.1 : ℝ)| ≤ ‖((n.1 : ℝ), (n.2 : ℝ))‖ := by
    simp
  have h2 : |(n.2 : ℝ)| ≤ ‖((n.1 : ℝ), (n.2 : ℝ))‖ := by
    simp
  have h1' := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
  have h2' := sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)
  nlinarith [norm_nonneg ((n.1 : ℝ), (n.2 : ℝ))]

/-- Near an independent pair, the lattice points grow at least linearly, uniformly. -/
theorem lattice_lower_bound (ω : ℂ × ℂ) (hω : independentPeriods ω) :
    ∃ U ∈ 𝓝 ω, ∃ C : ℝ, 0 < C ∧ ∀ ω' ∈ U, ∀ n : ℤ × ℤ,
      C*Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ≤ ‖latticePoint ω' n‖ := by
  obtain ⟨m, hm, hb⟩ := real_lower_bound ω hω
  refine ⟨Metric.ball ω (m / 4), Metric.ball_mem_nhds _ (by positivity), m / 4, by positivity,
    fun ω' hω' n => ?_⟩
  have h := hb ω' hω' ((n.1 : ℝ), (n.2 : ℝ))
  simp only [Complex.ofReal_intCast] at h
  calc m / 4 * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ≤ m / 4 * (2 * ‖((n.1 : ℝ), (n.2 : ℝ))‖) :=
        mul_le_mul_of_nonneg_left (sqrt_le_two_norm n) (by positivity)
    _ = m / 2 * ‖((n.1 : ℝ), (n.2 : ℝ))‖ := by ring
    _ ≤ ‖latticePoint ω' n‖ := h

/-- The summands of the Weierstrass series are `O(|λ|⁻³)` uniformly for bounded `x`. -/
theorem summand_bound (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℂ × ℂ) (x : ℂ) (n : ℤ × ℤ),
      ‖x‖ ≤ R → 2*R ≤ ‖latticePoint ω n‖ →
      ‖summand ω x n‖ ≤ C / ‖latticePoint ω n‖^3 := by
  refine ⟨10 * R, by positivity, fun ω s n hs h => ?_⟩
  set l := latticePoint ω n
  have hl : 0 < ‖l‖ := by linarith
  have hsl : s ≠ l := by rintro rfl; linarith
  calc ‖summand ω s n‖ = ‖(l ^ 2 - (s - l) ^ 2) / ((s - l) ^ 2 * l ^ 2)‖ := by
        simp only [summand]
        rw [div_sub_div, one_mul, mul_one]
        · simpa [sub_eq_zero]
        · simpa using hl.ne'
    _ = ‖l ^ 2 - (s - l) ^ 2‖ / (‖s - l‖ ^ 2 * ‖l‖ ^ 2) := by simp
    _ ≤ ‖l ^ 2 - (s - l) ^ 2‖ / ((‖l‖ / 2) ^ 2 * ‖l‖ ^ 2) := by
        gcongr
        rw [norm_sub_rev]
        exact .trans (by linarith) (norm_sub_norm_le l s)
    _ = ‖s * (2 * l - s)‖ / (‖l‖ ^ 4 / 4) := by
        congr 1
        · rw [sq_sub_sq]; simp [← sub_add, two_mul, sub_add_eq_add_sub]
        · ring
    _ = (‖s‖ * ‖2 * l - s‖) / (‖l‖ ^ 4 / 4) := by simp
    _ = (4 * ‖s‖ * ‖2 * l - s‖) / ‖l‖ ^ 4 := by field
    _ ≤ (4 * R * (2.5 * ‖l‖)) / ‖l‖ ^ 4 := by
        gcongr (4 * ?_ * ?_) / ‖l‖ ^ 4
        refine (norm_sub_le _ _).trans ?_
        simp only [Complex.norm_mul, Complex.norm_ofNat]
        linarith
    _ = 10 * R / ‖l‖ ^ 3 := by field

/-- The Weierstrass series converges at points off the lattice. -/
theorem weierstrass_summable (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ)
    (hx : ∀ n, x ≠ latticePoint ω n) : Summable (summand ω x) :=
  (hasSum_summand ω hω x).summable

private lemma regular_ne (q : (ℂ × ℂ) × ℂ) (hq : q ∈ regularPairs) (n : ℤ × ℤ) :
    q.2 - latticePoint q.1 n ≠ 0 ∧ (n ≠ 0 → latticePoint q.1 n ≠ 0) :=
  ⟨sub_ne_zero.2 (hq.2 n), latticePoint_ne_zero q.1 hq.1 n⟩

private lemma summand_zero (ω : ℂ × ℂ) (x : ℂ) : summand ω x 0 = 1 / x ^ 2 := by
  simp [summand, latticePoint]

private lemma summand_continuousAt (q : (ℂ × ℂ) × ℂ) (hq : q ∈ regularPairs) (n : ℤ × ℤ) :
    ContinuousAt (fun q : (ℂ × ℂ) × ℂ => summand q.1 q.2 n) q := by
  have h := regular_ne q hq n
  by_cases hn : n = 0
  · subst hn
    simp only [summand_zero]
    refine continuousAt_const.div (by fun_prop) (pow_ne_zero 2 ?_)
    simpa [latticePoint] using h.1
  · simp only [summand, latticePoint]
    refine ContinuousAt.sub ?_ ?_
    · refine continuousAt_const.div (by fun_prop) (pow_ne_zero 2 ?_)
      simpa [latticePoint] using h.1
    · refine continuousAt_const.div (by fun_prop) (pow_ne_zero 2 ?_)
      simpa [latticePoint] using h.2 hn

private lemma summand_continuousOn (n : ℤ × ℤ) :
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => summand q.1 q.2 n) regularPairs :=
  fun q hq => (summand_continuousAt q hq n).continuousWithinAt

private lemma summable_gauss : Summable fun n : ℤ × ℤ => Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ^
    (-3 : ℝ) := by
  have hI : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent
  let L : PeriodPair := ⟨1, Complex.I, hI⟩
  have hs := ZLattice.summable_norm_rpow L.lattice (-3 : ℝ) (by simp; norm_num)
  have h2 := (L.latticeEquivProd.symm.toEquiv.summable_iff).2 hs
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [show ‖L.latticeEquivProd.symm.toEquiv n‖ = Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) by
    rw [show ‖L.latticeEquivProd.symm.toEquiv n‖ =
        ‖((L.latticeEquivProd.symm n : L.lattice) : ℂ)‖ from rfl,
      PeriodPair.latticeEquiv_symm_apply]
    simp only [L, mul_one, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp; ring]

/-- Local uniform domination of the Weierstrass series in the periods and the variable. -/
private lemma locally_dominated (p : (ℂ × ℂ) × ℂ) (hp : p ∈ regularPairs) :
    ∃ N ∈ 𝓝 p, N ⊆ regularPairs ∧ ∃ u : ℤ × ℤ → ℝ, Summable u ∧
      ∀ q ∈ N, ∀ n, ‖summand q.1 q.2 n‖ ≤ u n := by
  obtain ⟨m, hm, hb⟩ := real_lower_bound p.1 hp.1
  set C := m / 4 with hC
  have hC0 : 0 < C := by positivity
  set R := ‖p.2‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨C₁, hC₁, hsb⟩ := summand_bound R hR0
  have hlb : ∀ ω' ∈ Metric.ball p.1 (m / 4), ∀ n : ℤ × ℤ,
      C * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ≤ ‖latticePoint ω' n‖ := by
    intro ω' hω' n
    have h := hb ω' hω' ((n.1 : ℝ), (n.2 : ℝ))
    simp only [Complex.ofReal_intCast] at h
    calc C * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ≤ C * (2 * ‖((n.1 : ℝ), (n.2 : ℝ))‖) :=
          mul_le_mul_of_nonneg_left (sqrt_le_two_norm n) hC0.le
      _ = m / 2 * ‖((n.1 : ℝ), (n.2 : ℝ))‖ := by rw [hC]; ring
      _ ≤ ‖latticePoint ω' n‖ := h
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * R / C)
  let F : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K
  have hF : ∀ n : ℤ × ℤ, n ∉ F → 2 * R ≤ C * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) := by
    intro n hn
    by_contra hlt
    push Not at hlt
    apply hn
    have hs : Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) < K := by
      have : Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) < 2 * R / C := by
        rw [lt_div_iff₀ hC0]; linarith
      linarith
    have h1 : |(n.1 : ℝ)| < K := lt_of_le_of_lt
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)) hs
    have h2 : |(n.2 : ℝ)| < K := lt_of_le_of_lt
      (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)) hs
    have h1' : |n.1| < K := by exact_mod_cast h1
    have h2' : |n.2| < K := by exact_mod_cast h2
    simp only [F, Finset.mem_product, Finset.mem_Icc]
    constructor <;> constructor <;> linarith [abs_lt.1 h1', abs_lt.1 h2']
  have hev : ∀ᶠ q in 𝓝 p, q.1 ∈ Metric.ball p.1 (m / 4) ∧ ‖q.2‖ < R ∧
      ∀ n ∈ F, q.2 ≠ latticePoint q.1 n ∧
        ‖summand q.1 q.2 n‖ ≤ ‖summand p.1 p.2 n‖ + 1 := by
    refine ((continuous_fst.tendsto p).eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))).and
      (((continuous_snd.norm.tendsto p).eventually (gt_mem_nhds (by rw [hR]; linarith))).and
        ((Filter.eventually_all_finset F).2 fun n _ => ?_))
    have hne : p.2 - latticePoint p.1 n ≠ 0 := (regular_ne p hp n).1
    have h1 : ∀ᶠ q in 𝓝 p, q.2 - latticePoint q.1 n ≠ 0 :=
      (show ContinuousAt (fun q : (ℂ × ℂ) × ℂ => q.2 - latticePoint q.1 n) p by
        simp only [latticePoint]; fun_prop).eventually_ne hne
    have h2 : ∀ᶠ q in 𝓝 p, dist (summand q.1 q.2 n) (summand p.1 p.2 n) < 1 :=
      (summand_continuousAt p hp n).eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h1, h2] with q hq1 hq2
    refine ⟨sub_ne_zero.1 hq1, ?_⟩
    rw [dist_eq_norm] at hq2
    have := norm_sub_norm_le (summand q.1 q.2 n) (summand p.1 p.2 n)
    linarith
  refine ⟨_, hev, ?_, ?_⟩
  · rintro q ⟨hq1, hq2, hq3⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [independent_iff]
      intro s t hst
      have h := hb q.1 hq1 (s, t)
      simp only at h
      rw [hst, norm_zero] at h
      have h0 : ‖(s, t)‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (s, t)]) (norm_nonneg _)
      have h0' := norm_eq_zero.1 h0
      exact ⟨congrArg Prod.fst h0', congrArg Prod.snd h0'⟩
    · by_cases hn : n ∈ F
      · exact (hq3 n hn).1
      · intro heq
        have := (hF n hn).trans (hlb q.1 hq1 n)
        rw [← heq] at this
        linarith
  · refine ⟨fun n => C₁ * (C ^ 3)⁻¹ * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ^ (-3 : ℝ) +
      (if n ∈ F then ‖summand p.1 p.2 n‖ + 1 else 0), ?_, ?_⟩
    · exact (summable_gauss.mul_left _).add
        (summable_of_ne_finset_zero (s := F) fun n hn => if_neg hn)
    · rintro q ⟨hq1, hq2, hq3⟩ n
      have hv : 0 ≤ C₁ * (C ^ 3)⁻¹ * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ^ (-3 : ℝ) := by
        positivity
      by_cases hn : n ∈ F
      · simp only [hn, ↓reduceIte]
        linarith [(hq3 n hn).2]
      · simp only [hn, ↓reduceIte, add_zero]
        have hlam : 2 * R ≤ ‖latticePoint q.1 n‖ := (hF n hn).trans (hlb q.1 hq1 n)
        have hs := hsb q.1 q.2 n hq2.le hlam
        have hs0 : 0 < Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) := by
          have := hF n hn
          by_contra h0
          push Not at h0
          have : Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) = 0 :=
            le_antisymm h0 (Real.sqrt_nonneg _)
          nlinarith
        calc ‖summand q.1 q.2 n‖ ≤ C₁ / ‖latticePoint q.1 n‖ ^ 3 := hs
          _ ≤ C₁ / (C * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2)) ^ 3 :=
            div_le_div_of_nonneg_left hC₁.le (by positivity)
              (pow_le_pow_left₀ (by positivity) (hlb q.1 hq1 n) 3)
          _ = C₁ * (C ^ 3)⁻¹ * Real.sqrt ((n.1 : ℝ)^2+(n.2 : ℝ)^2) ^ (-3 : ℝ) := by
            rw [Real.rpow_neg hs0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
            field_simp

private lemma regularPairs_isOpen : IsOpen regularPairs :=
  isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨N, hN, hNs, -⟩ := locally_dominated p hp
    exact Filter.mem_of_superset hN hNs

private lemma weierstrass_continuousOn :
    ContinuousOn (fun q : (ℂ × ℂ) × ℂ => weierstrass q.1 q.2) regularPairs := by
  intro p hp
  obtain ⟨N, hN, hNs, u, hu, hbd⟩ := locally_dominated p hp
  obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
  have : ContinuousOn (fun q : (ℂ × ℂ) × ℂ => weierstrass q.1 q.2) N' :=
    continuousOn_tsum (fun n => (summand_continuousOn n).mono (hN'N.trans hNs)) hu
      (fun n q hq => hbd q (hN'N hq) n)
  exact (this.continuousAt (hN'o.mem_nhds hpN')).continuousWithinAt

/-- Holomorphy of the Weierstrass series along a continuous one-parameter family of regular
pairs whose summands are holomorphic. -/
private lemma differentiableAt_along (γ : ℂ → (ℂ × ℂ) × ℂ) (hγ : Continuous γ) (z₀ : ℂ)
    (hz₀ : γ z₀ ∈ regularPairs)
    (hγd : ∀ n z, γ z ∈ regularPairs → DifferentiableAt ℂ (fun w => summand (γ w).1 (γ w).2 n) z) :
    DifferentiableAt ℂ (fun w => weierstrass (γ w).1 (γ w).2) z₀ := by
  obtain ⟨N, hN, hNs, u, hu, hbd⟩ := locally_dominated (γ z₀) hz₀
  obtain ⟨N', hN'N, hN'o, hpN'⟩ := mem_nhds_iff.1 hN
  have hU : IsOpen (γ ⁻¹' N') := hN'o.preimage hγ
  have hd := Complex.differentiableOn_tsum_of_summable_norm hu
    (fun n w hw => (hγd n w (hNs (hN'N hw))).differentiableWithinAt) hU
    (fun n w hw => hbd _ (hN'N hw) n)
  exact hd.differentiableAt (hU.mem_nhds hpN')

private lemma summand_differentiableAt_param (τ z : ℂ) (h : ((1, τ), z) ∈ regularPairs)
    (n : ℤ × ℤ) : DifferentiableAt ℂ (fun w => summand (1, w) z n) τ := by
  by_cases hn : n = 0
  · subst hn
    simp only [summand_zero]
    exact differentiableAt_const _
  · have h' := regular_ne _ h n
    have h1 : (z - (↑n.1 * 1 + ↑n.2 * τ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa [latticePoint] using h'.1)
    have h2 : (↑n.1 * 1 + ↑n.2 * τ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by simpa [latticePoint] using h'.2 hn)
    have hd1 : DifferentiableAt ℂ (fun w : ℂ => (z - (↑n.1 * 1 + ↑n.2 * w)) ^ 2) τ := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun w : ℂ => (↑n.1 * 1 + ↑n.2 * w : ℂ) ^ 2) τ := by fun_prop
    exact ((differentiableAt_const (1 : ℂ)).div hd1 h1).sub
      ((differentiableAt_const (1 : ℂ)).div hd2 h2)

private lemma summand_differentiableAt_var (τ z : ℂ) (h : ((1, τ), z) ∈ regularPairs)
    (n : ℤ × ℤ) : DifferentiableAt ℂ (fun w => summand (1, τ) w n) z := by
  have h' := regular_ne _ h n
  have h1 : (z - latticePoint (1, τ) n) ^ 2 ≠ 0 := pow_ne_zero 2 h'.1
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => (w - latticePoint (1, τ) n) ^ 2) z := by fun_prop
  exact ((differentiableAt_const (1 : ℂ)).div hd1 h1).sub (differentiableAt_const _)

private lemma weierstrass_homogeneous (ω : ℂ × ℂ) (x : ℂ) (h : ω.1 ≠ 0) :
    weierstrass ω x = (ω.1 ^ 2)⁻¹ * weierstrass (1, ω.2 / ω.1) (x / ω.1) := by
  unfold weierstrass
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [summand, latticePoint]
  rw [show x / ω.1 - (↑n.1 * 1 + ↑n.2 * (ω.2 / ω.1)) = (x - (↑n.1 * ω.1 + ↑n.2 * ω.2)) / ω.1 by
      field_simp,
    show (↑n.1 * 1 + ↑n.2 * (ω.2 / ω.1) : ℂ) = (↑n.1 * ω.1 + ↑n.2 * ω.2) / ω.1 by field_simp,
    div_pow, div_pow, one_div_div, one_div_div]
  field_simp

private lemma regular_normalize (p : (ℂ × ℂ) × ℂ) (hp : p ∈ regularPairs) :
    p.1.1 ≠ 0 ∧ ((1, p.1.2 / p.1.1), p.2 / p.1.1) ∈ regularPairs := by
  have h1 : p.1.1 ≠ 0 := by
    intro h
    have := (independent_iff p.1).1 hp.1 1 0 (by simp [h])
    exact one_ne_zero this.1
  refine ⟨h1, ?_, fun n hn => ?_⟩
  · rw [independent_iff]
    intro s t hst
    apply (independent_iff p.1).1 hp.1 s t
    have := congrArg (· * p.1.1) hst
    simp only [zero_mul] at this
    rw [← this]
    field_simp
  · apply hp.2 n
    simp only [latticePoint] at hn ⊢
    field_simp at hn
    linear_combination hn

/-- The Weierstrass function is jointly analytic in the periods and the variable off the
lattice points. -/
theorem weierstrass_joint_analytic : AnalyticOnNhd ℂ
    (fun p : (ℂ × ℂ) × ℂ => weierstrass p.1 p.2) regularPairs := by
  have hcont : Continuous fun y : ℂ × ℂ => (((1 : ℂ), y.1), y.2) := by fun_prop
  have hopen : IsOpen {y : ℂ × ℂ | ((1, y.1), y.2) ∈ regularPairs} :=
    regularPairs_isOpen.preimage hcont
  have hc := weierstrass_continuousOn.comp hcont.continuousOn
    (fun y (hy : y ∈ {y : ℂ × ℂ | ((1, y.1), y.2) ∈ regularPairs}) => hy)
  have hW2 := ComplexGeometry.analyticOnNhd_of_separately_holomorphic hopen hc
      (fun y hy => ?_) (fun y hy => ?_)
  rotate_left
  · have hγ : Continuous fun w : ℂ => (((1 : ℂ), w), y.2) := by fun_prop
    exact differentiableAt_along (fun w => ((1, w), y.2)) hγ y.1 hy
        (fun n w hw => summand_differentiableAt_param w y.2 hw n)
  · have hγ : Continuous fun w : ℂ => (((1 : ℂ), y.1), w) := by fun_prop
    exact differentiableAt_along (fun w => ((1, y.1), w)) hγ y.2 hy
        (fun n w hw => summand_differentiableAt_var y.1 w hw n)
  intro p hp
  obtain ⟨h1, hreg⟩ := regular_normalize p hp
  have ha : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.1) p :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt p
  have hb : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.1.2) p :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) ℂ)).analyticAt p
  have hx : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => q.2) p :=
    (ContinuousLinearMap.snd ℂ (ℂ × ℂ) ℂ).analyticAt p
  have hg : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.2 / q.1.1, q.2 / q.1.1)) p :=
    (hb.div ha h1).prod (hx.div ha h1)
  have hcomp := AnalyticAt.comp (f := fun q : (ℂ × ℂ) × ℂ => (q.1.2 / q.1.1, q.2 / q.1.1))
    (x := p) (hW2 (p.1.2 / p.1.1, p.2 / p.1.1) hreg) hg
  have hinv : AnalyticAt ℂ (fun q : (ℂ × ℂ) × ℂ => (q.1.1 ^ 2)⁻¹) p :=
    (ha.pow 2).inv (pow_ne_zero 2 h1)
  refine (hinv.mul hcomp).congr ?_
  filter_upwards [((continuous_fst.fst).continuousAt (x := p)).eventually_ne h1] with q hq
  exact (weierstrass_homogeneous q.1 q.2 hq).symm

/-- The derivative of the Weierstrass function off the lattice. -/
theorem weierstrass_deriv (ω : ℂ × ℂ) (hω : independentPeriods ω) (x : ℂ)
    (hx : ∀ n, x ≠ latticePoint ω n) :
    HasDerivAt (weierstrass ω) (-2*∑' n : ℤ × ℤ, (x-latticePoint ω n)^(-3 : ℤ)) x := by
  rw [weierstrass_eq_pair ω hω]
  have hxL : x ∉ (pair ω hω).lattice := fun h => by
    obtain ⟨n, hn⟩ := (mem_pair_lattice ω hω x).1 h
    exact hx n hn
  have hd : DifferentiableAt ℂ (pair ω hω).weierstrassP x :=
    ((pair ω hω).differentiableOn_weierstrassP x hxL).differentiableAt
      ((pair ω hω).isClosed_lattice.isOpen_compl.mem_nhds hxL)
  have h := hd.hasDerivAt
  rw [(pair ω hω).deriv_weierstrassP] at h
  refine h.congr_deriv ?_
  unfold PeriodPair.derivWeierstrassP
  rw [← ((pair ω hω).latticeEquivProd.symm.toEquiv).tsum_eq, neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pair_equiv_apply, zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-- The Weierstrass function is meromorphic with double poles exactly at the lattice. -/
theorem weierstrass_poles (L : PeriodPair) : MeromorphicOn L.weierstrassP Set.univ ∧
    ∀ x, (x ∈ L.lattice → meromorphicOrderAt L.weierstrassP x = -2) ∧
      (x ∉ L.lattice → 0 ≤ meromorphicOrderAt L.weierstrassP x) :=
  ⟨fun x _ => L.meromorphic_weierstrassP x, fun x =>
    ⟨fun h => L.order_weierstrassP x h,
      fun h => (L.analyticOnNhd_weierstrassP x h).meromorphicOrderAt_nonneg⟩⟩
end Elliptic
namespace Elliptic
/-- The differentiated Weierstrass series converges off the lattice. -/
theorem weierstrass_derivative_summable (ω : ℂ × ℂ) (hω : independentPeriods ω)
    (x : ℂ) (hx : ∀ n, x ≠ latticePoint ω n) :
    Summable (fun n : ℤ × ℤ => (x-latticePoint ω n)^(-3 : ℤ)) := by
  have hs := ((pair ω hω).latticeEquivProd.symm.toEquiv.summable_iff).2
    ((pair ω hω).hasSum_derivWeierstrassP x).summable
  refine (hs.mul_left (-1 / 2)).congr fun n => ?_
  simp only [Function.comp_apply, pair_equiv_apply, zpow_neg, zpow_ofNat]
  ring

/-- The Weierstrass function is even. -/
theorem weierstrass_even (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) :
    L.weierstrassP (-x) = L.weierstrassP x := L.weierstrassP_neg x
/-- The Weierstrass function is periodic for its lattice. -/
theorem weierstrass_periodic (L : PeriodPair) (x : ℂ) (hx : x ∉ L.lattice) (l : L.lattice) :
    L.weierstrassP (x+l) = L.weierstrassP x := L.weierstrassP_add_coe x l
/-- Homogeneity of degree `-2` under scaling of the lattice. -/
theorem weierstrass_scale (L M : PeriodPair) (a x : ℂ) (ha : a ≠ 0)
    (hLM : ∀ z : ℂ, z ∈ M.lattice ↔ ∃ l : L.lattice, z = a*l)
    (hx : x ∉ L.lattice) : M.weierstrassP (a*x) = a^(-2 : ℤ)*L.weierstrassP x := by
  let e : L.lattice ≃ M.lattice := Equiv.ofBijective
    (fun l => ⟨a * l, (hLM _).2 ⟨l, rfl⟩⟩)
    ⟨fun l₁ l₂ h => Subtype.ext (mul_left_cancel₀ ha (congrArg Subtype.val h)),
      fun m => by
        obtain ⟨l, hl⟩ := (hLM m).1 m.2
        exact ⟨l, Subtype.ext hl.symm⟩⟩
  have he : ∀ l, ((e l : M.lattice) : ℂ) = a * l := fun l => rfl
  unfold PeriodPair.weierstrassP
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [he, zpow_neg, zpow_ofNat, ← mul_sub, mul_pow, mul_pow]
  simp only [one_div, mul_inv]
  ring
/-- The Weierstrass function depends only on the lattice. -/
theorem weierstrass_lattice_congr (L M : PeriodPair) (h : L.lattice = M.lattice)
    (x : ℂ) (hx : x ∉ L.lattice) : L.weierstrassP x = M.weierstrassP x := by
  have := weierstrass_scale L M 1 x one_ne_zero (fun z => by
    rw [← h]
    exact ⟨fun hz => ⟨⟨z, hz⟩, by simp⟩, fun ⟨l, hl⟩ => hl ▸ by simp⟩) hx
  simpa using this.symm

end Elliptic

end
