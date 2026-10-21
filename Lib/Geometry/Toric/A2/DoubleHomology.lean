/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Lib.AlgebraicTopology.SingularHomology.Coproduct
import Lib.AlgebraicTopology.SingularHomology.Suspension
import Lib.AlgebraicTopology.SingularHomology.SphereHomology
import Lib.AlgebraicTopology.SingularHomology.PathComponents
import Lib.AlgebraicTopology.SingularHomology.CircleProduct
import Lib.Geometry.Toric.A2.Collapse
import Lib.Geometry.Toric.A2.Model
import Lib.Geometry.Toric.A2.Normalization
import Lib.Geometry.Toric.A2.Surface
import Lib.Geometry.Toric.A2.ProjectiveLineHomology

/-!
# Homology of the double curves

The double locus `D` is three projective lines glued at their poles `P = [0 : 1]` and
`Q = [1 : 0]`; it is homeomorphic to the quotient of `Fin 3 × ℙ¹` identifying the three copies of
each pole.  The complements of the two poles are contractible (scale the affine coordinate to the
other pole) and their intersection is three punctured lines, so Mayer–Vietoris gives
`H₀ = ℤ`, `H₁ = ker(ℤ³ → ℤ) ≅ ℤ²`, `H₂ ≅ H₁(three circles) = ℤ³` and zero above.  The degree-two
coordinates are the degrees of the three retractions `D → ℙ¹` which are the identity on one sphere
and fold the others onto the positive meridian.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

open RelativeSingularHomology SingularChains SingularMayerVietoris

/-! ### The model of three spheres glued at two points -/

/-- The pole `[0 : 1]`. -/
abbrev poleN : CP 1 := Projectivization.mk ℂ ![0, 1] (by simp)
/-- The pole `[1 : 0]`. -/
abbrev poleS : CP 1 := Projectivization.mk ℂ ![1, 0] (by simp)

theorem poleN_ne_poleS : poleN ≠ poleS := by
  rw [Ne, projMk_eq_projMk_iff]
  intro h
  have := h 0 1
  simp at this

/-- Identify the three copies of each pole. -/
def bouquetRel : Setoid (Fin 3 × CP 1) where
  r a b := a = b ∨ (a.2 = poleN ∧ b.2 = poleN) ∨ (a.2 = poleS ∧ b.2 = poleS)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · rintro a b c (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr (Or.inl ⟨h1', h2'⟩)
      · subst h; exact Or.inr (Or.inr ⟨h1', h2'⟩)
      · subst h'; exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · exact absurd (h2.symm.trans h1') poleN_ne_poleS
      · subst h'; exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact absurd (h2.symm.trans h1') poleN_ne_poleS.symm
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)

/-- Three projective lines glued at their poles. -/
def Bouquet := Quotient bouquetRel
instance topologyBouquet : TopologicalSpace Bouquet := inferInstanceAs (TopologicalSpace (Quotient _))
instance compactSpace_bouquet : CompactSpace Bouquet := inferInstanceAs (CompactSpace (Quotient _))

/-- The quotient map. -/
def bouquetMk : C(Fin 3 × CP 1, Bouquet) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isQuotientMap_bouquetMk : IsQuotientMap bouquetMk := isQuotientMap_quotient_mk'

theorem bouquetMk_surjective : Function.Surjective bouquetMk := Quotient.mk_surjective

theorem bouquetMk_eq_iff (a b : Fin 3 × CP 1) : bouquetMk a = bouquetMk b ↔
    a = b ∨ (a.2 = poleN ∧ b.2 = poleN) ∨ (a.2 = poleS ∧ b.2 = poleS) := Quotient.eq

/-- The two glued poles. -/
def bouquetP : Bouquet := bouquetMk (0, poleN)
def bouquetQ : Bouquet := bouquetMk (0, poleS)

theorem bouquetMk_eq_P_iff (a : Fin 3 × CP 1) : bouquetMk a = bouquetP ↔ a.2 = poleN := by
  rw [bouquetP, bouquetMk_eq_iff]
  constructor
  · rintro (h | ⟨h, -⟩ | ⟨-, h'⟩)
    · rw [h]
    · exact h
    · exact absurd (h' : poleN = poleS) poleN_ne_poleS
  · intro h; exact Or.inr (Or.inl ⟨h, rfl⟩)

theorem bouquetMk_eq_Q_iff (a : Fin 3 × CP 1) : bouquetMk a = bouquetQ ↔ a.2 = poleS := by
  rw [bouquetQ, bouquetMk_eq_iff]
  constructor
  · rintro (h | ⟨-, h'⟩ | ⟨h, -⟩)
    · rw [h]
    · exact absurd (h' : poleS = poleN) poleN_ne_poleS.symm
    · exact h
  · intro h; exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem bouquetP_ne_Q : bouquetP ≠ bouquetQ := by
  intro h
  rw [bouquetP, bouquetMk_eq_Q_iff] at h
  exact poleN_ne_poleS h

/-- A map out of the bouquet from maps of the spheres agreeing at the poles. -/
def bouquetLift {X : Type} [TopologicalSpace X] (f : Fin 3 → C(CP 1, X))
    (hN : ∀ k, f k poleN = f 0 poleN) (hS : ∀ k, f k poleS = f 0 poleS) : C(Bouquet, X) :=
  isQuotientMap_bouquetMk.lift ⟨fun a => f a.1 a.2, by
      refine continuous_prod_of_discrete_left.mpr fun k => (f k).continuous⟩ (by
    intro a b e
    rcases (bouquetMk_eq_iff a b).mp e with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
    · show f a.1 a.2 = f b.1 b.2
      rw [h1, h2, hN, hN b.1]
    · show f a.1 a.2 = f b.1 b.2
      rw [h1, h2, hS, hS b.1])

theorem bouquetLift_mk {X : Type} [TopologicalSpace X] (f : Fin 3 → C(CP 1, X))
    (hN : ∀ k, f k poleN = f 0 poleN) (hS : ∀ k, f k poleS = f 0 poleS) (k : Fin 3) (c : CP 1) :
    bouquetLift f hN hS (bouquetMk (k, c)) = f k c := by
  have := DFunLike.congr_fun (isQuotientMap_bouquetMk.lift_comp (⟨fun a : Fin 3 × CP 1 => f a.1 a.2, by
      refine continuous_prod_of_discrete_left.mpr fun k => (f k).continuous⟩ : C(Fin 3 × CP 1, X)) (by
    intro a b e
    rcases (bouquetMk_eq_iff a b).mp e with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
    · show f a.1 a.2 = f b.1 b.2
      rw [h1, h2, hN, hN b.1]
    · show f a.1 a.2 = f b.1 b.2
      rw [h1, h2, hS, hS b.1])) (k, c)
  exact this

/-! ### The two contractible halves -/

theorem projectiveSouth_ne_poleN (z : ℂ) : projectiveSouth z ≠ poleN := by
  rw [Ne, projectiveSouth, projMk_eq_projMk_iff]
  intro h; have := h 0 1; simp at this

theorem projectiveNorth_ne_poleS (z : ℂ) : projectiveNorth z ≠ poleS := by
  rw [Ne, projectiveNorth, projMk_eq_projMk_iff]
  intro h; have := h 0 1; simp at this

theorem mem_range_projectiveSouth_of_ne {c : CP 1} (hc : c ≠ poleN) : c ∈ range projectiveSouth := by
  have h0 : c.rep 0 ≠ 0 := by
    intro h; apply hc
    rw [← projMk_rep c, projMk_eq_projMk_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [h]
  exact ⟨c.rep 1 / c.rep 0, by
    rw [eq_comm]; conv_lhs => rw [← projMk_rep c]
    exact (projMk_eq_projectiveSouth_iff _ _).mpr ⟨h0, rfl⟩⟩

theorem mem_range_projectiveNorth_of_ne {c : CP 1} (hc : c ≠ poleS) : c ∈ range projectiveNorth := by
  have h1 : c.rep 1 ≠ 0 := by
    intro h; apply hc
    rw [← projMk_rep c, projMk_eq_projMk_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [h]
  exact ⟨c.rep 0 / c.rep 1, by
    rw [eq_comm]; conv_lhs => rw [← projMk_rep c]
    exact (projMk_eq_projectiveNorth_iff _ _).mpr ⟨h1, rfl⟩⟩

theorem projectiveSouth_southChart {c : CP 1} (hc : c ≠ poleN) : projectiveSouth (southChart c) = c := by
  obtain ⟨z, rfl⟩ := mem_range_projectiveSouth_of_ne hc
  rw [southChart_projectiveSouth]

theorem projectiveNorth_northChart {c : CP 1} (hc : c ≠ poleS) : projectiveNorth (northChart c) = c := by
  obtain ⟨z, rfl⟩ := mem_range_projectiveNorth_of_ne hc
  rw [northChart_projectiveNorth]

theorem continuous_southChart_off : Continuous fun c : {c : CP 1 // c ≠ poleN} => southChart c.1 :=
  southChart.continuousOn.comp_continuous continuous_subtype_val fun c => by
    rw [southChart_source]; exact mem_range_projectiveSouth_of_ne c.2

theorem continuous_northChart_off : Continuous fun c : {c : CP 1 // c ≠ poleS} => northChart c.1 :=
  northChart.continuousOn.comp_continuous continuous_subtype_val fun c => by
    rw [northChart_source]; exact mem_range_projectiveNorth_of_ne c.2

theorem poleS_eq : poleS = projectiveSouth 0 := rfl
theorem poleN_eq : poleN = projectiveNorth 0 := rfl

/-- The complement of `P`. -/
def bouquetU : Set Bouquet := {bouquetP}ᶜ
/-- The complement of `Q`. -/
def bouquetV : Set Bouquet := {bouquetQ}ᶜ

theorem bouquetMk_preimage_U : bouquetMk ⁻¹' bouquetU = {a | a.2 ≠ poleN} := by
  ext a; exact not_congr (bouquetMk_eq_P_iff a)

theorem bouquetMk_preimage_V : bouquetMk ⁻¹' bouquetV = {a | a.2 ≠ poleS} := by
  ext a; exact not_congr (bouquetMk_eq_Q_iff a)

theorem isOpen_bouquetU : IsOpen bouquetU := by
  rw [← isQuotientMap_bouquetMk.isOpen_preimage, bouquetMk_preimage_U]
  exact isClosed_singleton.isOpen_compl.preimage continuous_snd

theorem isOpen_bouquetV : IsOpen bouquetV := by
  rw [← isQuotientMap_bouquetMk.isOpen_preimage, bouquetMk_preimage_V]
  exact isClosed_singleton.isOpen_compl.preimage continuous_snd

theorem bouquet_cover : bouquetU ∪ bouquetV = univ := by
  ext x
  simp only [bouquetU, bouquetV, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_contra h
  push Not at h
  exact bouquetP_ne_Q (h.1.symm.trans h.2)

theorem bouquetMk_image_U : bouquetMk '' {a | a.2 ≠ poleN} = bouquetU := by
  rw [← bouquetMk_preimage_U, Set.image_preimage_eq _ bouquetMk_surjective]

theorem bouquetMk_image_V : bouquetMk '' {a | a.2 ≠ poleS} = bouquetV := by
  rw [← bouquetMk_preimage_V, Set.image_preimage_eq _ bouquetMk_surjective]

/-- The radial contraction of the complement of the north poles onto the south poles. -/
def southContraction (p : unitInterval × {a : Fin 3 × CP 1 | a.2 ≠ poleN}) :
    {a : Fin 3 × CP 1 | a.2 ≠ poleN} :=
  ⟨(p.2.1.1, projectiveSouth (p.1.1 * southChart p.2.1.2)), projectiveSouth_ne_poleN _⟩

/-- The radial contraction of the complement of the south poles onto the north poles. -/
def northContraction (p : unitInterval × {a : Fin 3 × CP 1 | a.2 ≠ poleS}) :
    {a : Fin 3 × CP 1 | a.2 ≠ poleS} :=
  ⟨(p.2.1.1, projectiveNorth (p.1.1 * northChart p.2.1.2)), projectiveNorth_ne_poleS _⟩

theorem isCollar_south : IsCollar {a : Fin 3 × CP 1 | a.2 = poleS} {a | a.2 ≠ poleN} southContraction := by
  refine ⟨isClosed_singleton.isOpen_compl.preimage continuous_snd, fun a ha => ?_, ?_, fun u => ?_,
    fun u => ?_, fun t u hu => ?_⟩
  · show a.2 ≠ poleN; rw [show a.2 = poleS from ha]; exact poleN_ne_poleS.symm
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    · refine continuous_projectiveSouth.comp ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul ?_)
      exact continuous_southChart_off.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        fun p => p.2.2)
  · apply Subtype.ext
    show (u.1.1, projectiveSouth ((1 : ℝ) * southChart u.1.2)) = u.1
    rw [Complex.ofReal_one, one_mul, projectiveSouth_southChart u.2]
  · show projectiveSouth ((0 : ℝ) * southChart u.1.2) = poleS
    rw [Complex.ofReal_zero, zero_mul]; rfl
  · apply Subtype.ext
    have hu' : u.1.2 = poleS := hu
    show (u.1.1, projectiveSouth (t.1 * southChart u.1.2)) = u.1
    rw [hu', poleS_eq, southChart_projectiveSouth, mul_zero]
    exact Prod.ext rfl (show projectiveSouth 0 = u.1.2 from hu'.symm)

theorem isCollar_north : IsCollar {a : Fin 3 × CP 1 | a.2 = poleN} {a | a.2 ≠ poleS} northContraction := by
  refine ⟨isClosed_singleton.isOpen_compl.preimage continuous_snd, fun a ha => ?_, ?_, fun u => ?_,
    fun u => ?_, fun t u hu => ?_⟩
  · show a.2 ≠ poleS; rw [show a.2 = poleN from ha]; exact poleN_ne_poleS
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    · refine continuous_projectiveNorth.comp ((Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).mul ?_)
      exact continuous_northChart_off.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk
        fun p => p.2.2)
  · apply Subtype.ext
    show (u.1.1, projectiveNorth ((1 : ℝ) * northChart u.1.2)) = u.1
    rw [Complex.ofReal_one, one_mul, projectiveNorth_northChart u.2]
  · show projectiveNorth ((0 : ℝ) * northChart u.1.2) = poleN
    rw [Complex.ofReal_zero, zero_mul]; rfl
  · apply Subtype.ext
    have hu' : u.1.2 = poleN := hu
    show (u.1.1, projectiveNorth (t.1 * northChart u.1.2)) = u.1
    rw [hu', poleN_eq, northChart_projectiveNorth, mul_zero]
    exact Prod.ext rfl (show projectiveNorth 0 = u.1.2 from hu'.symm)

theorem exists_collar_U : ∃ G : unitInterval × bouquetU → bouquetU, IsCollar {bouquetQ} bouquetU G := by
  have hB : bouquetMk ⁻¹' {bouquetQ} = {a : Fin 3 × CP 1 | a.2 = poleS} := by
    ext a; exact bouquetMk_eq_Q_iff a
  obtain ⟨G, hG⟩ := collar_descend_mem isQuotientMap_bouquetMk hB isCollar_south fun z hz z' e => by
    rcases (bouquetMk_eq_iff z z').mp e with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h
    · exact absurd h1 hz
    · exact Or.inr ((bouquetMk_eq_Q_iff z).mpr h1)
  revert G hG
  rw [bouquetMk_image_U]
  exact fun G hG => ⟨G, hG⟩

theorem exists_collar_V : ∃ G : unitInterval × bouquetV → bouquetV, IsCollar {bouquetP} bouquetV G := by
  have hB : bouquetMk ⁻¹' {bouquetP} = {a : Fin 3 × CP 1 | a.2 = poleN} := by
    ext a; exact bouquetMk_eq_P_iff a
  obtain ⟨G, hG⟩ := collar_descend_mem isQuotientMap_bouquetMk hB isCollar_north fun z hz z' e => by
    rcases (bouquetMk_eq_iff z z').mp e with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h
    · exact Or.inr ((bouquetMk_eq_P_iff z).mpr h1)
    · exact absurd h1 hz
  revert G hG
  rw [bouquetMk_image_V]
  exact fun G hG => ⟨G, hG⟩

instance contractible_bouquetU : ContractibleSpace bouquetU := by
  obtain ⟨G, hG⟩ := exists_collar_U
  exact contractibleSpace_of_collar hG

instance contractible_bouquetV : ContractibleSpace bouquetV := by
  obtain ⟨G, hG⟩ := exists_collar_V
  exact contractibleSpace_of_collar hG

/-! ### The overlap: three punctured lines -/

/-- The projective line without its poles. -/
abbrev Cstar := {c : CP 1 // c ≠ poleN ∧ c ≠ poleS}

theorem southChart_ne_zero (c : Cstar) : southChart c.1 ≠ 0 := by
  intro h
  apply c.2.2
  rw [← projectiveSouth_southChart c.2.1, h]; rfl

/-- The unit circle into the punctured line. -/
def circleToCstar : C(_root_.Circle, Cstar) :=
  ⟨fun u => ⟨projectiveSouth u, projectiveSouth_ne_poleN _, by
    rw [poleS_eq]; intro h
    exact (Circle.coe_ne_zero u) (projectiveSouth_injective h)⟩, by
    refine Continuous.subtype_mk (continuous_projectiveSouth.comp continuous_subtype_val) _⟩

theorem norm_southChart_pos (c : Cstar) : 0 < ‖southChart c.1‖ := norm_pos_iff.mpr (southChart_ne_zero c)

/-- The punctured line onto the unit circle. -/
def cstarToCircle : C(Cstar, _root_.Circle) :=
  ⟨fun c => ⟨southChart c.1 / (‖southChart c.1‖ : ℂ), by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_southChart_pos c).ne']⟩, by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun c : Cstar => southChart c.1 :=
      continuous_southChart_off.comp (continuous_subtype_val.subtype_mk fun c => c.2.1)
    exact hc.div (Complex.continuous_ofReal.comp (continuous_norm.comp hc)) fun c => by
      exact_mod_cast (norm_southChart_pos c).ne'⟩

/-- The punctured line is homotopy equivalent to the circle. -/
def cstarHomotopyEquiv : Cstar ≃ₕ _root_.Circle where
  toFun := cstarToCircle
  invFun := circleToCstar
  left_inv := by
    have hc : Continuous fun c : Cstar => southChart c.1 :=
      continuous_southChart_off.comp (continuous_subtype_val.subtype_mk fun c => c.2.1)
    have hfac : ∀ (t : unitInterval) (c : Cstar), 0 < (1 - t.1) / ‖southChart c.1‖ + t.1 := by
      intro t c
      have h1 := t.2.1; have h2 := t.2.2
      have hn := norm_southChart_pos c
      rcases eq_or_lt_of_le h2 with h | h
      · rw [h]; norm_num
      · have : 0 < (1 - t.1) / ‖southChart c.1‖ := div_pos (by linarith) hn
        linarith
    refine ⟨{ toFun := fun p => ⟨projectiveSouth (((1 - p.1.1) / ‖southChart p.2.1‖ + p.1.1 : ℝ) * southChart p.2.1),
        projectiveSouth_ne_poleN _, ?_⟩, continuous_toFun := ?_, map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro h
      have := projectiveSouth_injective (h.trans poleS_eq)
      rcases mul_eq_zero.mp this with h' | h'
      · exact (hfac p.1 p.2).ne' (by exact_mod_cast h')
      · exact southChart_ne_zero p.2 h'
    · refine Continuous.subtype_mk (continuous_projectiveSouth.comp (Continuous.mul ?_ (hc.comp continuous_snd))) _
      refine Complex.continuous_ofReal.comp (Continuous.add ?_ (continuous_subtype_val.comp continuous_fst))
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_norm.comp (hc.comp continuous_snd)) fun p => (norm_southChart_pos p.2).ne'
    · intro c
      apply Subtype.ext
      show projectiveSouth ((((1 - (0 : ℝ)) / ‖southChart c.1‖ + 0 : ℝ) : ℂ) * southChart c.1) =
        projectiveSouth (southChart c.1 / (‖southChart c.1‖ : ℂ))
      congr 1
      push_cast
      ring
    · intro c
      apply Subtype.ext
      show projectiveSouth ((((1 - (1 : ℝ)) / ‖southChart c.1‖ + 1 : ℝ) : ℂ) * southChart c.1) = c.1
      rw [sub_self, zero_div, zero_add, Complex.ofReal_one, one_mul, projectiveSouth_southChart c.2.1]
  right_inv := by
    have : cstarToCircle.comp circleToCstar = ContinuousMap.id _ := by
      ext u
      show southChart (projectiveSouth u) / (‖southChart (projectiveSouth u)‖ : ℂ) = u
      rw [southChart_projectiveSouth, Circle.norm_coe, Complex.ofReal_one, div_one]
    rw [this]

theorem mem_overlap_iff (a : Fin 3 × CP 1) :
    bouquetMk a ∈ bouquetU ∩ bouquetV ↔ a.2 ≠ poleN ∧ a.2 ≠ poleS := by
  have hU : a ∈ bouquetMk ⁻¹' bouquetU ↔ a.2 ≠ poleN := by rw [bouquetMk_preimage_U]; rfl
  have hV : a ∈ bouquetMk ⁻¹' bouquetV ↔ a.2 ≠ poleS := by rw [bouquetMk_preimage_V]; rfl
  exact and_congr hU hV

/-- The three punctured lines into the overlap. -/
def overlapMap : C(Fin 3 × Cstar, (bouquetU ∩ bouquetV : Set Bouquet)) :=
  ⟨fun p => ⟨bouquetMk (p.1, p.2.1), (mem_overlap_iff _).mpr p.2.2⟩,
    (bouquetMk.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem isOpen_overlap : IsOpen (bouquetU ∩ bouquetV) := isOpen_bouquetU.inter isOpen_bouquetV

/-- The inverse on the preimage of the overlap. -/
def overlapPre : C(bouquetMk ⁻¹' (bouquetU ∩ bouquetV), Fin 3 × Cstar) :=
  ⟨fun a => (a.1.1, ⟨a.1.2, (mem_overlap_iff a.1).mp a.2⟩), by
    refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
    exact (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

/-- The quotient map restricted to the overlap. -/
def overlapProj : C(bouquetMk ⁻¹' (bouquetU ∩ bouquetV), (bouquetU ∩ bouquetV : Set Bouquet)) :=
  ⟨(bouquetU ∩ bouquetV).restrictPreimage bouquetMk, bouquetMk.continuous.restrictPreimage⟩

theorem overlapPre_fibre (a b : bouquetMk ⁻¹' (bouquetU ∩ bouquetV))
    (e : overlapProj a = overlapProj b) :
    overlapPre a = overlapPre b := by
  have e' : bouquetMk a.1 = bouquetMk b.1 := congrArg Subtype.val e
  have ha := (mem_overlap_iff a.1).mp a.2
  rcases (bouquetMk_eq_iff a.1 b.1).mp e' with h | ⟨h1, -⟩ | ⟨h1, -⟩
  · have : a = b := Subtype.ext h
    rw [this]
  · exact absurd h1 ha.1
  · exact absurd h1 ha.2

theorem isQuotientMap_overlap : IsQuotientMap overlapProj :=
  isQuotientMap_bouquetMk.restrictPreimage_isOpen isOpen_overlap

/-- The overlap is three punctured lines. -/
def overlapHomeo : Fin 3 × Cstar ≃ₜ (bouquetU ∩ bouquetV : Set Bouquet) where
  toFun := overlapMap
  invFun := isQuotientMap_overlap.lift overlapPre overlapPre_fibre
  left_inv p := by
    have := DFunLike.congr_fun (isQuotientMap_overlap.lift_comp overlapPre overlapPre_fibre)
      ⟨(p.1, p.2.1), (mem_overlap_iff _).mpr p.2.2⟩
    exact this
  right_inv x := by
    obtain ⟨a, rfl⟩ := isQuotientMap_overlap.surjective x
    have := DFunLike.congr_fun (isQuotientMap_overlap.lift_comp overlapPre overlapPre_fibre) a
    show overlapMap ((isQuotientMap_overlap.lift overlapPre overlapPre_fibre) (overlapProj a)) = _
    rw [show (isQuotientMap_overlap.lift overlapPre overlapPre_fibre) (overlapProj a) = overlapPre a from this]
    rfl
  continuous_toFun := overlapMap.continuous
  continuous_invFun := (isQuotientMap_overlap.lift overlapPre overlapPre_fibre).continuous

/-- `Fin 3 × Y ≅ Σ _ : Fin 3, Y`. -/
def prodSigmaHomeo (Y : Type) [TopologicalSpace Y] : Fin 3 × Y ≃ₜ (Σ _ : Fin 3, Y) where
  toFun p := ⟨p.1, p.2⟩
  invFun q := (q.1, q.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun a => by
    exact @continuous_sigmaMk (Fin 3) (fun _ => Y) _ a
  continuous_invFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id

/-! ### The homology of the bouquet -/

def graphCycle : Submodule ℤ (Fin 3 → ℤ) := LinearMap.ker ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 0) + LinearMap.proj 1 + LinearMap.proj 2)

theorem mem_graphCycle (v : Fin 3 → ℤ) : v ∈ graphCycle ↔ v 0 + v 1 + v 2 = 0 := Iff.rfl

/-- The graph cycles are free of rank two. -/
def graphCycleEquiv : graphCycle ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v.1 0, v.1 1]
  invFun b := ⟨![b 0, b 1, -b 0 - b 1], by rw [mem_graphCycle]; simp⟩
  map_add' v w := by funext i; fin_cases i <;> rfl
  map_smul' c v := by funext i; fin_cases i <;> rfl
  left_inv v := by
    have hv := (mem_graphCycle v.1).mp v.2
    apply Subtype.ext; funext i; fin_cases i
    · rfl
    · rfl
    · show -v.1 0 - v.1 1 = v.1 2; linarith
  right_inv b := by funext i; fin_cases i <;> rfl

/-- The homology of the punctured line is that of the circle. -/
def cstarHomology (n : ℕ) : H Cstar n ≃ₗ[ℤ] H _root_.Circle n :=
  SingularHomology.homotopyEquivHomologyEquiv cstarHomotopyEquiv n

/-- A ℤ-linear equivalence from an additive one, for arbitrary `ℤ`-module structures. -/
def intLinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N] {hM : Module ℤ M} {hN : Module ℤ N}
    (e : M ≃+ N) : M ≃ₗ[ℤ] N :=
  { e with
    map_smul' := fun c x =>
      (congrArg e (int_smul_eq_zsmul hM c x)).trans ((map_zsmul e c x).trans (int_smul_eq_zsmul hN c (e x)).symm) }

@[simp] theorem intLinearEquiv_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] {hM : Module ℤ M}
    {hN : Module ℤ N} (e : M ≃+ N) (x : M) : (intLinearEquiv (hM := hM) (hN := hN) e) x = e x := rfl

/-- The homology of the overlap, componentwise. -/
def overlapHomology (n : ℕ) :=
  (SingularHomology.homeomorphHomologyEquiv overlapHomeo n).symm.trans
    ((SingularHomology.homeomorphHomologyEquiv (prodSigmaHomeo Cstar) n).trans
      (Coproduct.sigmaHomologyEquiv (fun _ : Fin 3 => Cstar) n))

theorem cstar_higher_subsingleton (m : ℕ) : Subsingleton (H Cstar (m + 2)) := by
  have := SphereHomology.unitCircle_homology_subsingleton m
  exact (cstarHomology (m + 2)).injective.subsingleton

theorem overlap_higher_subsingleton (m : ℕ) :
    Subsingleton (H (bouquetU ∩ bouquetV : Set Bouquet) (m + 2)) := by
  have := cstar_higher_subsingleton m
  exact (overlapHomology (m + 2)).injective.subsingleton

/-- `H_{m+3}` of the bouquet vanishes. -/
theorem bouquet_higher_subsingleton (m : ℕ) : Subsingleton (H Bouquet (m + 3)) := by
  have := overlap_higher_subsingleton m
  exact (Suspension.contractibleCoverHomologyHigherEquiv bouquetU bouquetV isOpen_bouquetU isOpen_bouquetV
    bouquet_cover (m + 1)).injective.subsingleton

/-- `H₂` of the bouquet is `ℤ³` (abstractly). -/
def bouquetTwoEquiv : H Bouquet 2 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (Suspension.contractibleCoverHomologyHigherEquiv bouquetU bouquetV isOpen_bouquetU isOpen_bouquetV
    bouquet_cover 0).trans ((overlapHomology 1).trans
      (intLinearEquiv (AddEquiv.piCongrRight fun _ : Fin 3 =>
        ((cstarHomology 1).trans SphereHomology.unitCircleHomologyOneEquiv).toAddEquiv)))

/-- The degree-zero coordinates of the overlap. -/
def overlapZero : H (bouquetU ∩ bouquetV : Set Bouquet) 0 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (overlapHomology 0).trans
    (intLinearEquiv (AddEquiv.piCongrRight fun _ : Fin 3 =>
      ((cstarHomology 0).trans SphereHomology.unitCircleHomologyZeroEquiv).toAddEquiv))

theorem overlapZero_pointClass (k : Fin 3) (c : Cstar) :
    overlapZero (SingularHomology.pointClass (overlapHomeo (k, c))) = Pi.single k 1 := by
  have h1 : (SingularHomology.homeomorphHomologyEquiv overlapHomeo 0).symm
      (SingularHomology.pointClass (overlapHomeo (k, c))) = SingularHomology.pointClass (k, c) := by
    rw [LinearEquiv.symm_apply_eq, SingularHomology.homeomorphHomologyEquiv_apply,
      SingularHomology.singularHomologyMap_pointClass]
    rfl
  have h2 : SingularHomology.homeomorphHomologyEquiv (prodSigmaHomeo Cstar) 0
      (SingularHomology.pointClass (k, c)) = SingularHomology.pointClass ⟨k, c⟩ := by
    rw [SingularHomology.homeomorphHomologyEquiv_apply, SingularHomology.singularHomologyMap_pointClass]
    rfl
  have h3 : Coproduct.sigmaHomologyEquiv (fun _ : Fin 3 => Cstar) 0
      (SingularHomology.pointClass (⟨k, c⟩ : Σ _ : Fin 3, Cstar)) =
      Pi.single k (SingularHomology.pointClass c) := by
    rw [← LinearEquiv.eq_symm_apply, Coproduct.sigmaHomologyEquiv_symm_single,
      SingularHomology.singularHomologyMap_pointClass]
    rfl
  rw [overlapZero, LinearEquiv.trans_apply, overlapHomology, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply]
  rw [h1, h2, h3]
  funext j
  rw [intLinearEquiv_apply, AddEquiv.piCongrRight_apply]
  by_cases hj : j = k
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same]
    show SingularHomology.connectedHomologyZeroEquiv _root_.Circle
      (SingularHomology.homotopyEquivHomologyEquiv cstarHomotopyEquiv 0 (SingularHomology.pointClass c)) = 1
    rw [SingularHomology.homotopyEquivHomologyEquiv_apply, SingularHomology.singularHomologyMap_pointClass,
      SingularHomology.connectedHomologyZeroEquiv_pointClass]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]

instance pathConnected_bouquetU : PathConnectedSpace bouquetU := inferInstance
instance pathConnected_bouquetV : PathConnectedSpace bouquetV := inferInstance

theorem augmentation_inclusion (W : Set Bouquet) [PathConnectedSpace W] (hW : bouquetU ∩ bouquetV ⊆ W)
    (a : H (bouquetU ∩ bouquetV : Set Bouquet) 0) :
    SingularHomology.connectedHomologyZeroEquiv W
      (singularHomologyMap (ContinuousMap.inclusion hW) 0 a) =
      overlapZero a 0 + overlapZero a 1 + overlapZero a 2 := by
  have h := MorseCancellation.homologyZero_linearMap_ext
    (L := (SingularHomology.connectedHomologyZeroEquiv W).toLinearMap.comp
      (singularHomologyMap (ContinuousMap.inclusion hW) 0))
    (K := ((LinearMap.proj (R := ℤ) (φ := fun _ : Fin 3 => ℤ) 0) + LinearMap.proj 1 + LinearMap.proj 2).comp
      overlapZero.toLinearMap)
    (fun x => by
      obtain ⟨⟨k, c⟩, rfl⟩ := overlapHomeo.surjective x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, SingularHomology.singularHomologyMap_pointClass,
        SingularHomology.connectedHomologyZeroEquiv_pointClass, overlapZero_pointClass, LinearMap.add_apply,
        LinearMap.proj_apply]
      fin_cases k <;> simp)
  exact LinearMap.congr_fun h a

/-- The kernel of the degree-zero Mayer–Vietoris map is the module of graph cycles. -/
theorem mem_ker_leftHomologyMap (a : H (bouquetU ∩ bouquetV : Set Bouquet) 0) :
    a ∈ LinearMap.ker (leftHomologyMap bouquetU bouquetV 0) ↔ overlapZero a ∈ graphCycle := by
  rw [LinearMap.mem_ker, leftHomologyMap_apply, mem_graphCycle]
  have hU := augmentation_inclusion bouquetU Set.inter_subset_left a
  have hV := augmentation_inclusion bouquetV Set.inter_subset_right a
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rw [← hU, h1, map_zero]
  · intro h
    have e1 : singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_left : bouquetU ∩ bouquetV ⊆ bouquetU)) 0 a = 0 :=
      (SingularHomology.connectedHomologyZeroEquiv bouquetU).injective (by rw [hU, h, map_zero])
    have e2 : singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_right : bouquetU ∩ bouquetV ⊆ bouquetV)) 0 a = 0 :=
      (SingularHomology.connectedHomologyZeroEquiv bouquetV).injective (by rw [hV, h, map_zero])
    rw [e1, e2, neg_zero]; rfl

/-- The kernel of the degree-zero map is `ℤ²`. -/
def kernelEquiv : LinearMap.ker (leftHomologyMap bouquetU bouquetV 0) ≃+ (Fin 2 → ℤ) where
  toFun x := graphCycleEquiv ⟨overlapZero x.1, (mem_ker_leftHomologyMap x.1).mp x.2⟩
  invFun b := ⟨overlapZero.symm (graphCycleEquiv.symm b).1, (mem_ker_leftHomologyMap _).mpr (by
    rw [LinearEquiv.apply_symm_apply]; exact (graphCycleEquiv.symm b).2)⟩
  left_inv x := by
    apply Subtype.ext
    show overlapZero.symm (graphCycleEquiv.symm (graphCycleEquiv _)).1 = x.1
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv b := by
    show graphCycleEquiv ⟨overlapZero (overlapZero.symm _), _⟩ = b
    simp only [LinearEquiv.apply_symm_apply, Subtype.coe_eta]
  map_add' x y := by
    show graphCycleEquiv _ = graphCycleEquiv _ + graphCycleEquiv _
    rw [← map_add]; congr 1; apply Subtype.ext; exact map_add overlapZero _ _

/-- `H₁` of the bouquet is `ℤ²`. -/
def bouquetOneEquiv : H Bouquet 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (Suspension.contractibleCoverHomologyOneEquivKernel bouquetU bouquetV isOpen_bouquetU isOpen_bouquetV
    bouquet_cover).trans (intLinearEquiv kernelEquiv)

instance pathConnected_bouquet : PathConnectedSpace Bouquet := by
  have hz : bouquetMk (0, projectiveSouth 1) ∈ bouquetU ∩ bouquetV := by
    rw [mem_overlap_iff]
    refine ⟨projectiveSouth_ne_poleN 1, fun h => ?_⟩
    have := projectiveSouth_injective (h.trans poleS_eq)
    exact one_ne_zero this
  have hj : ∀ x : Bouquet, Joined x (bouquetMk (0, projectiveSouth 1)) := by
    intro x
    have hx : x ∈ bouquetU ∪ bouquetV := by rw [bouquet_cover]; trivial
    rcases hx with hx | hx
    · exact (PathConnectedSpace.joined (⟨x, hx⟩ : bouquetU) ⟨_, hz.1⟩).map continuous_subtype_val
    · exact (PathConnectedSpace.joined (⟨x, hx⟩ : bouquetV) ⟨_, hz.2⟩).map continuous_subtype_val
  exact ⟨⟨bouquetMk (0, projectiveSouth 1)⟩, fun x y => (hj x).trans (hj y).symm⟩

/-! ### The folding retractions and the degree-two coordinates -/

/-- The modulus ratio `[z₀ : z₁] ↦ |z₁|²/(|z₀|² + |z₁|²)`. -/
def momentRatio : C(CP 1, unitInterval) :=
  ⟨Projectivization.lift (fun v => ⟨Complex.normSq (v.1 1) / vecNormSq v.1, by
      have hp := vecNormSq_pos v.2
      have h0 := Complex.normSq_nonneg (v.1 0)
      have h1 := Complex.normSq_nonneg (v.1 1)
      have hs : vecNormSq v.1 = Complex.normSq (v.1 0) + Complex.normSq (v.1 1) := by
        simp [vecNormSq, Fin.sum_univ_two]
      exact ⟨div_nonneg h1 hp.le, (div_le_one hp).mpr (by rw [hs]; linarith)⟩⟩) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t rfl
      apply Subtype.ext
      have ht : t ≠ 0 := by rintro rfl; exact ha (by simp)
      have hn : vecNormSq (t • b) = Complex.normSq t * vecNormSq b := by
        simp [vecNormSq, Complex.normSq_mul]; ring
      show Complex.normSq ((t • b) 1) / vecNormSq (t • b) = Complex.normSq (b 1) / vecNormSq b
      rw [hn, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
      have : Complex.normSq t ≠ 0 := (Complex.normSq_pos.mpr ht).ne'
      field_simp), by
    rw [continuous_CP_iff]
    refine Continuous.subtype_mk ?_ _
    show Continuous fun v : {v : Fin 2 → ℂ // v ≠ 0} => Complex.normSq (v.1 1) / vecNormSq v.1
    refine Continuous.div (Complex.continuous_normSq.comp ((continuous_apply 1).comp continuous_subtype_val)) ?_
      fun v => (vecNormSq_pos v.2).ne'
    unfold vecNormSq
    exact continuous_finsetSum _ fun k _ =>
      Complex.continuous_normSq.comp ((continuous_apply k).comp continuous_subtype_val)⟩

theorem momentRatio_poleN : momentRatio poleN = 1 := by
  apply Subtype.ext
  show Complex.normSq (![(0 : ℂ), 1] 1) / vecNormSq ![(0 : ℂ), 1] = 1
  simp [vecNormSq, Fin.sum_univ_two]

theorem momentRatio_poleS : momentRatio poleS = 0 := by
  apply Subtype.ext
  show Complex.normSq (![(1 : ℂ), 0] 1) / vecNormSq ![(1 : ℂ), 0] = 0
  simp

/-- The positive meridian `t ↦ [√(1-t) : √t]`. -/
def meridian : C(unitInterval, CP 1) :=
  ⟨fun t => Projectivization.mk ℂ ![(Real.sqrt (1 - t.1) : ℂ), (Real.sqrt t.1 : ℂ)] (by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, Complex.ofReal_eq_zero,
        Real.sqrt_eq_zero'] at h0 h1
      linarith), by
    refine continuous_projMk ?_ _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val))
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)⟩

/-- The fold of a projective line onto its positive meridian. -/
def foldLine : C(CP 1, CP 1) := meridian.comp momentRatio

theorem foldLine_poleN : foldLine poleN = poleN := by
  show meridian (momentRatio poleN) = poleN
  rw [momentRatio_poleN]
  show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  congr 1
  funext i; fin_cases i <;> simp

theorem foldLine_poleS : foldLine poleS = poleS := by
  show meridian (momentRatio poleS) = poleS
  rw [momentRatio_poleS]
  show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  congr 1
  funext i; fin_cases i <;> simp

theorem foldLine_homology : Hmap foldLine 2 = 0 := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : Subsingleton (H unitInterval 2) := SingularHomology.contractible_homology_subsingleton _ 2 (by norm_num)
  show singularHomologyMap (meridian.comp momentRatio) 2 = 0
  rw [SingularHomology.singularHomologyMap_comp]
  ext x
  rw [LinearMap.comp_apply, Subsingleton.elim (singularHomologyMap momentRatio 2 x) 0, map_zero]
  rfl

/-- The retraction of the bouquet onto its `k`-th sphere. -/
def bouquetRetraction (k : Fin 3) : C(Bouquet, CP 1) :=
  bouquetLift (fun j => if j = k then ContinuousMap.id _ else foldLine)
    (fun j => by split_ifs <;> simp [foldLine_poleN])
    (fun j => by split_ifs <;> simp [foldLine_poleS])

/-- The inclusion of the `j`-th sphere. -/
def bouquetSphere (j : Fin 3) : C(CP 1, Bouquet) := bouquetMk.comp ⟨fun c => (j, c), by fun_prop⟩

theorem bouquetRetraction_sphere (k j : Fin 3) :
    (bouquetRetraction k).comp (bouquetSphere j) = if j = k then ContinuousMap.id _ else foldLine := by
  ext c
  show bouquetRetraction k (bouquetMk (j, c)) = _
  rw [bouquetRetraction, bouquetLift_mk]

/-- The degree-two coordinates of the bouquet. -/
def bouquetDegrees : H Bouquet 2 →+ (Fin 3 → ℤ) where
  toFun x k := lineDegree (Hmap (bouquetRetraction k) 2 x)
  map_zero' := by funext k; simp
  map_add' x y := by funext k; simp

theorem bouquetDegrees_sphere (j : Fin 3) :
    bouquetDegrees (Hmap (bouquetSphere j) 2 projectiveLineClass) = Pi.single j 1 := by
  funext k
  show lineDegree (Hmap (bouquetRetraction k) 2 (Hmap (bouquetSphere j) 2 projectiveLineClass)) = _
  rw [← LinearMap.comp_apply, ← SingularHomology.singularHomologyMap_comp]
  show lineDegree (Hmap ((bouquetRetraction k).comp (bouquetSphere j)) 2 projectiveLineClass) = _
  rw [bouquetRetraction_sphere]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, Pi.single_eq_same]
    show lineDegree (singularHomologyMap (ContinuousMap.id _) 2 projectiveLineClass) = 1
    rw [SingularHomology.singularHomologyMap_id, LinearMap.id_apply, lineDegree_projectiveLineClass]
  · rw [if_neg h, foldLine_homology, Pi.single_eq_of_ne (Ne.symm h)]
    simp

theorem bouquetDegrees_surjective : Function.Surjective bouquetDegrees := by
  intro v
  refine ⟨∑ j, v j • Hmap (bouquetSphere j) 2 projectiveLineClass, ?_⟩
  rw [map_sum]
  simp only [map_zsmul, bouquetDegrees_sphere]
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem bouquetDegrees_bijective : Function.Bijective bouquetDegrees := by
  refine ⟨?_, bouquetDegrees_surjective⟩
  let T : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 3 → ℤ) :=
    (bouquetDegrees.comp (bouquetTwoEquiv.symm.toAddEquiv : (Fin 3 → ℤ) →+ H Bouquet 2)).toIntLinearMap
  have key : ∀ z, T (bouquetTwoEquiv z) = bouquetDegrees z := fun z => by
    simp only [T, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_comp, Function.comp_apply]
    congr 1
    exact bouquetTwoEquiv.symm_apply_apply z
  have hT : Function.Surjective T := fun v => by
    obtain ⟨x, rfl⟩ := bouquetDegrees_surjective v
    exact ⟨bouquetTwoEquiv x, key x⟩
  have hTi := OrzechProperty.injective_of_surjective_endomorphism T hT
  intro x y e
  apply bouquetTwoEquiv.injective
  apply hTi
  rw [key, key]; exact e

/-! ### The double locus is the bouquet -/

section DoubleLocus

variable [ModelHypotheses]

theorem doubleSphere_poleN (k : Fin 3) : doubleSphere k poleN = tripleP := (doubleSphere_endpoints k).1
theorem doubleSphere_poleS (k : Fin 3) : doubleSphere k poleS = tripleQ := (doubleSphere_endpoints k).2

/-- The bouquet onto the double locus. -/
def bouquetToD : C(Bouquet, D) :=
  bouquetLift (fun k => doubleSphere k) (fun k => by rw [doubleSphere_poleN, doubleSphere_poleN])
    (fun k => by rw [doubleSphere_poleS, doubleSphere_poleS])

theorem bouquetToD_mk (k : Fin 3) (c : CP 1) : bouquetToD (bouquetMk (k, c)) = doubleSphere k c :=
  bouquetLift_mk _ _ _ k c

theorem bouquetToD_bijective : Function.Bijective bouquetToD := by
  refine ⟨fun x y e => ?_, fun w => ?_⟩
  · obtain ⟨⟨k, c⟩, rfl⟩ := bouquetMk_surjective x
    obtain ⟨⟨j, c'⟩, rfl⟩ := bouquetMk_surjective y
    rw [bouquetToD_mk, bouquetToD_mk] at e
    by_cases hkj : k = j
    · subst hkj
      rw [doubleSphere_injective k e]
    · have hmem : doubleSphere k c ∈ Set.range (doubleSphere k) ∩ Set.range (doubleSphere j) :=
        ⟨⟨c, rfl⟩, ⟨c', e.symm⟩⟩
      rw [doubleSphere_inter k j hkj] at hmem
      rcases hmem with h | h
      · have hc : c = poleN := doubleSphere_injective k (h.trans (doubleSphere_poleN k).symm)
        have hc' : c' = poleN := doubleSphere_injective j ((e.symm.trans h).trans (doubleSphere_poleN j).symm)
        exact (bouquetMk_eq_iff _ _).mpr (Or.inr (Or.inl ⟨hc, hc'⟩))
      · have h' : doubleSphere k c = tripleQ := h
        have hc : c = poleS := doubleSphere_injective k (h'.trans (doubleSphere_poleS k).symm)
        have hc' : c' = poleS := doubleSphere_injective j ((e.symm.trans h').trans (doubleSphere_poleS j).symm)
        exact (bouquetMk_eq_iff _ _).mpr (Or.inr (Or.inr ⟨hc, hc'⟩))
  · obtain ⟨k, c, h⟩ := doubleSphere_cover w
    exact ⟨bouquetMk (k, c), (bouquetToD_mk k c).trans h⟩

/-- `Bouquet ≅ D`. -/
def bouquetHomeo : Bouquet ≃ₜ D :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bouquetToD_bijective) bouquetToD.continuous

theorem bouquetHomeo_comp_mk (k : Fin 3) :
    (bouquetHomeo : C(Bouquet, D)).comp (bouquetMk.comp ⟨fun c => (k, c), by fun_prop⟩) = doubleSphere k := by
  exact ContinuousMap.ext fun c => bouquetToD_mk k c

theorem doubleLocus_higher_subsingleton (m : ℕ) : Subsingleton (H D (m + 3)) := by
  have := bouquet_higher_subsingleton m
  exact (SingularHomology.homeomorphHomologyEquiv bouquetHomeo (m + 3)).symm.injective.subsingleton


end DoubleLocus

def doubleHomologyCoordinates [ModelHypotheses] (n : ℕ) : H D n ≃ₗ[ℤ] (Fin (if n=0 then 1 else if n=1 then 2 else if n=2 then 3 else 0) → ℤ) :=
  match n with
  | 0 => (SingularHomology.homeomorphHomologyEquiv bouquetHomeo 0).symm.trans
      (intLinearEquiv ((SingularHomology.connectedHomologyZeroEquiv Bouquet).toAddEquiv.trans
        (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm.toAddEquiv))
  | 1 => (SingularHomology.homeomorphHomologyEquiv bouquetHomeo 1).symm.trans
      (intLinearEquiv bouquetOneEquiv.toAddEquiv)
  | 2 => (SingularHomology.homeomorphHomologyEquiv bouquetHomeo 2).symm.trans
      (intLinearEquiv (AddEquiv.ofBijective bouquetDegrees bouquetDegrees_bijective))
  | m + 3 =>
    haveI := doubleLocus_higher_subsingleton m
    haveI : IsEmpty (Fin (if m + 3 = 0 then 1 else if m + 3 = 1 then 2 else if m + 3 = 2 then 3 else 0)) := by
      simp only [show m + 3 ≠ 0 by omega, show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, if_false]
      exact Fin.isEmpty'
    LinearEquiv.ofSubsingleton _ _

theorem doubleHomologyCoordinates_generators [ModelHypotheses] (k : Fin 3) :
  doubleHomologyCoordinates 2 (Hmap (doubleSphere k) 2 projectiveLineClass) = Pi.single k 1 := by
  have h : (SingularHomology.homeomorphHomologyEquiv bouquetHomeo 2).symm
      (Hmap (doubleSphere k) 2 projectiveLineClass) = Hmap (bouquetSphere k) 2 projectiveLineClass := by
    rw [LinearEquiv.symm_apply_eq, SingularHomology.homeomorphHomologyEquiv_apply, ← LinearMap.comp_apply,
      ← SingularHomology.singularHomologyMap_comp]
    rw [← bouquetHomeo_comp_mk k]
    rfl
  simp only [doubleHomologyCoordinates, LinearEquiv.trans_apply, h, intLinearEquiv_apply,
    AddEquiv.ofBijective_apply]
  exact bouquetDegrees_sphere k


end Geometry.Toric.A2
