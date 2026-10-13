/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.ToricCap.CollarParam
import Center.Native.BaseCuspEnd
import Center.Native.DeckGroupProper

/-!
# The collar of the cap: `MT(g₀) × (0,1) → N₀`

The parametrisation `affineParam` of `Center/Native/ToricCap/CollarParam.lean` descends, through
the torus `T⁴ = ℝ⁴/ℤ⁴` (integer translations act by `Λ̄`, which the cap quotients out) and the
mapping torus `MT(g₀) = (T⁴ × ℝ)/((x, s) ∼ (M₀ x + c₀, s + 1))` of `Center/Native/CuspShear.lean`
(the gluing identity `affineParam_glue`), to the collar

  `collar : MT(g₀) × (0,1) → N₀`,   `collar ([(x, s)], r) = [torusMk (affineParam (x + f(s), s, r))]`.

This module proves that the collar is an **open embedding** whose image is the torus part
`{t ≠ 0}` of the cap, with `|t ∘ collar| = r` (`norm_capHeight_collar`) and `arg t = 2πs`
(`capHeight_collar_mk`):

* continuity and openness come from the open quotient maps `ℝ⁴ → T⁴`, `T⁴ × ℝ → MT(g₀)` and the
  openness of `affineParam` and of the torus embedding `torusMk`;
* injectivity (`collar_injective`): equal collar points have the same radius (the height has
  norm `r`) and circle coordinates differing by an integer `n` (the height is `e^{log r + 2πis}`);
  after moving the second representative by `glueHomeo^n` the two parameter points share
  `(s, r)` and differ by the twist of `Λ̄`, hence by an integer vector (`affineParam_twist_eq_same`).

Consequently the outer half `collar '' {r ≥ 1/2}` is the closed set `{|t| ≥ 1/2}` and the
complement of `collar '' {r > 1/2}` is `{|t| ≤ 1/2}` (`collar_image_outer`, `collar_image_compl`).

Everything in this module is proved.
-/

open Topology Filter Set Complex

noncomputable section

namespace Center.Native.ToricCap

open Center.Native

/-! ## The lift of the collar to `ℝ⁴ × ℝ × (0,1)` -/

/-- The tube point of a parameter triple. -/
def collarTube (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) : Tube :=
  ⟨torusMk (affineParam (x, s, r.1)), by
    show ‖height (torusMk _)‖ < 1
    rw [height_torusMk (affineParam_ne_zero _), norm_affineParam_two r.2.1]; exact r.2.2⟩

/-- The collar on the universal cover `ℝ⁴ × ℝ × (0,1)`. -/
def collarLift (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) : Cap := capMk (collarTube x s r)

theorem collarTube_val (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    (collarTube x s r).1 = torusMk (affineParam (x, s, r.1)) := rfl

/-- Integer translations of `x` do not change the collar point: they act by `Λ̄`. -/
theorem collarLift_add_int (x : Fin 4 → ℝ) (l : Fin 4 → ℤ) (s : ℝ) (r : Collar) :
    collarLift (x + fun i => (l i : ℝ)) s r = collarLift x s r := by
  unfold collarLift
  rw [← capMk_smul (Multiplicative.ofAdd (-l 1, l 0)) (collarTube x s r)]
  congr 1
  apply Subtype.ext
  show torusMk (affineParam (x + _, s, r.1)) = deckAct (-l 1, l 0) (torusMk (affineParam (x, s, r.1)))
  rw [affineParam_add_int, deckAct_torusMk _ (affineParam_ne_zero _)]

/-- The gluing map of the mapping torus does not change the collar point. -/
theorem collarLift_glue (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    collarLift (M₀ℝ.mulVec x + paperData.cuspShift) (s + 1) r = collarLift x s r := by
  unfold collarLift
  congr 1
  apply Subtype.ext
  show torusMk (affineParam (_, s + 1, r.1)) = torusMk (affineParam (x, s, r.1))
  rw [affineParam_glue]

/-- The collar on `T⁴ × ℝ × (0,1)`, through a chosen lift. -/
def collarTorus (q : Torus 4) (s : ℝ) (r : Collar) : Cap :=
  collarLift (Classical.choose (toTorus_surjective q)) s r

theorem collarTorus_toTorus (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    collarTorus (toTorus x) s r = collarLift x s r := by
  unfold collarTorus
  have h := Classical.choose_spec (toTorus_surjective (toTorus x))
  obtain ⟨l, hl⟩ := exists_int_of_toTorus_eq h
  rw [hl, collarLift_add_int]

theorem cuspMap_toTorus (x : Fin 4 → ℝ) :
    cuspMap (toTorus x) = toTorus (M₀ℝ.mulVec x + paperData.cuspShift) := by
  rw [cuspMap, intAct_toTorus, cuspShiftTorus, toTorus_add]; rfl

theorem collarTorus_glueHomeo (p : Torus 4 × ℝ) (r : Collar) :
    collarTorus (glueHomeo p).1 (glueHomeo p).2 r = collarTorus p.1 p.2 r := by
  obtain ⟨x, hx⟩ := toTorus_surjective p.1
  rw [glueHomeo_apply, ← hx, cuspMap_toTorus, collarTorus_toTorus, collarTorus_toTorus,
    collarLift_glue]

/-- A function on `T⁴ × ℝ` invariant under the gluing map is invariant under its powers. -/
theorem glueHomeo_zpow_invariant {α : Type*} (F : Torus 4 × ℝ → α)
    (hF : ∀ p, F (glueHomeo p) = F p) (k : ℤ) (p : Torus 4 × ℝ) : F ((glueHomeo ^ k) p) = F p := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one]
    show F ((glueHomeo ^ (n : ℤ)) (glueHomeo p)) = F p
    rw [ih, hF]
  | pred n ih =>
    rw [zpow_sub_one]
    show F ((glueHomeo ^ (-(n : ℤ))) (glueHomeo⁻¹ p)) = F p
    rw [ih]
    have := hF (glueHomeo⁻¹ p)
    rw [show glueHomeo (glueHomeo⁻¹ p) = p from glueHomeo.apply_symm_apply p] at this
    exact this.symm

/-- The powers of the gluing map do not change the class in `MT(g₀)`. -/
theorem mappingTorus_mk_glueHomeo_zpow (k : ℤ) (p : Torus 4 × ℝ) :
    (Quotient.mk'' ((glueHomeo ^ k) p) : MappingTorus) = Quotient.mk'' p :=
  Quotient.sound (MulAction.mem_orbit_iff.mpr
    ⟨⟨glueHomeo ^ k, ⟨Multiplicative.ofAdd k, by simp [glueAction]⟩⟩, rfl⟩)

/-! ## The collar -/

/-- The collar of the cap, `MT(g₀) × (0,1) → N₀`. -/
def collar (q : MappingTorus × Collar) : Cap :=
  Quotient.liftOn' q.1 (fun p => collarTorus p.1 p.2 q.2) fun p p' hpp' => by
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpp'
    obtain ⟨g, k, rfl⟩ := g
    simp only [glueAction, zpowersHom_apply] at hg
    change (glueHomeo ^ k.toAdd) p' = p at hg
    rw [← hg]
    exact glueHomeo_zpow_invariant (fun p => collarTorus p.1 p.2 q.2)
      (fun p => collarTorus_glueHomeo p q.2) _ p'

theorem collar_mk (p : Torus 4 × ℝ) (r : Collar) :
    collar (Quotient.mk'' p, r) = collarTorus p.1 p.2 r := rfl

theorem collar_mk_toTorus (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    collar (Quotient.mk'' (toTorus x, s), r) = collarLift x s r := by
  rw [collar_mk, collarTorus_toTorus]

/-! ## The height along the collar -/

theorem capHeight_collarLift (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    capHeight (collarLift x s r) = exp (logHeight s r) := by
  rw [collarLift, capHeight_capMk, tubeHeight, collarTube_val, height_torusMk (affineParam_ne_zero _),
    affineParam_two]

theorem capHeight_collar_mk (x : Fin 4 → ℝ) (s : ℝ) (r : Collar) :
    capHeight (collar (Quotient.mk'' (toTorus x, s), r)) = exp (logHeight s r) := by
  rw [collar_mk_toTorus, capHeight_collarLift]

theorem capHeight_collar_ne_zero (q : MappingTorus × Collar) : capHeight (collar q) ≠ 0 := by
  obtain ⟨m, r⟩ := q
  induction m using Quotient.inductionOn' with
  | h p =>
  obtain ⟨x, hx⟩ := toTorus_surjective p.1
  have : p = (toTorus x, p.2) := by rw [hx]
  rw [this, capHeight_collar_mk]
  exact exp_ne_zero _

theorem norm_capHeight_collar (q : MappingTorus × Collar) : ‖capHeight (collar q)‖ = q.2 := by
  obtain ⟨m, r⟩ := q
  induction m using Quotient.inductionOn' with
  | h p =>
  obtain ⟨x, hx⟩ := toTorus_surjective p.1
  have : p = (toTorus x, p.2) := by rw [hx]
  rw [this, capHeight_collar_mk, norm_exp, logHeight_re, Real.exp_log r.2.1]

/-! ## Continuity and openness -/

/-- The quotient `ℝ⁴ → T⁴` is an open quotient map. -/
theorem isOpenQuotientMap_toTorus : IsOpenQuotientMap (toTorus : (Fin 4 → ℝ) → Torus 4) :=
  ⟨toTorus_surjective, continuous_toTorus, isOpenMap_toTorus⟩

/-- The quotient `T⁴ × ℝ → MT(g₀)` is an open quotient map. -/
theorem isOpenQuotientMap_mappingTorus_mk :
    IsOpenQuotientMap (Quotient.mk'' : Torus 4 × ℝ → MappingTorus) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

/-- The projection `(ℝ⁴ × ℝ) × (0,1) → MT(g₀) × (0,1)`. -/
def collarProj : ((Fin 4 → ℝ) × ℝ) × Collar → MappingTorus × Collar :=
  Prod.map (fun p => (Quotient.mk'' (toTorus p.1, p.2) : MappingTorus)) id

theorem isOpenQuotientMap_collarProj : IsOpenQuotientMap collarProj :=
  (isOpenQuotientMap_mappingTorus_mk.comp (isOpenQuotientMap_toTorus.prodMap IsOpenQuotientMap.id)).prodMap
    IsOpenQuotientMap.id

theorem collar_collarProj (q : ((Fin 4 → ℝ) × ℝ) × Collar) :
    collar (collarProj q) = collarLift q.1.1 q.1.2 q.2 := collar_mk_toTorus _ _ _

/-- The inclusion of the parameters `(ℝ⁴ × ℝ) × (0,1) → ℝ⁴ × ℝ × ℝ`. -/
def paramIncl (q : ((Fin 4 → ℝ) × ℝ) × Collar) : (Fin 4 → ℝ) × ℝ × ℝ := (q.1.1, q.1.2, q.2.1)

theorem continuous_paramIncl : Continuous paramIncl := by unfold paramIncl; fun_prop

theorem paramIncl_mem (q : ((Fin 4 → ℝ) × ℝ) × Collar) :
    0 < (paramIncl q).2.2 ∧ (paramIncl q).2.2 < 1 := q.2.2

theorem isOpenMap_paramIncl : IsOpenMap paramIncl := by
  have : paramIncl = (Homeomorph.prodAssoc (Fin 4 → ℝ) ℝ ℝ) ∘
      Prod.map (id : (Fin 4 → ℝ) × ℝ → (Fin 4 → ℝ) × ℝ) (Subtype.val : Collar → ℝ) := by
    funext q; rfl
  rw [this]
  exact (Homeomorph.prodAssoc _ _ _).isOpenMap.comp (IsOpenMap.id.prodMap isOpen_Ioo.isOpenMap_subtype_val)

/-- The torus coordinates of the base chart are polynomial, hence continuous. -/
theorem continuous_torusCoord_baseCone : Continuous fun x : Fin 3 → ℂ => torusCoord (baseCone, x) := by
  refine continuous_pi fun k => ?_
  simp only [torusCoord_apply]
  refine continuous_finsetProd _ fun i _ => ?_
  refine (continuous_apply i).zpow₀ _ fun _ => Or.inr ?_
  simp only [baseCone, ray]
  fin_cases i <;> fin_cases k <;> simp

/-- The torus embedding is open on nonvanishing coordinates. -/
theorem isOpen_torusMk_image {W : Set (Fin 3 → ℂ)} (hW : IsOpen W) (hW' : ∀ u ∈ W, ∀ k, u k ≠ 0) :
    IsOpen (torusMk '' W) := by
  have : torusMk '' W = chart baseCone '' {x | (∀ i, x i ≠ 0) ∧ torusCoord (baseCone, x) ∈ W} := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' := hW' u hu
      refine ⟨fun i => monomial u (dual baseCone i), ⟨fun i => monomial_ne_zero hu' _, ?_⟩, rfl⟩
      have h1 := chart_eq_torusMk baseCone (x := fun i => monomial u (dual baseCone i))
        fun i => monomial_ne_zero hu' _
      rw [← torusMk] at h1
      rw [← torusMk_injective hu' (torusCoord_ne_zero fun i => monomial_ne_zero hu' _) h1]
      exact hu
    · rintro ⟨x, ⟨hx, hxW⟩, rfl⟩
      exact ⟨_, hxW, (chart_eq_torusMk baseCone hx).symm⟩
  rw [this]
  refine isOpenMap_chart _ _ ?_
  refine IsOpen.inter ?_ (hW.preimage continuous_torusCoord_baseCone)
  show IsOpen {x : Fin 3 → ℂ | ∀ i, x i ≠ 0}
  have : {x : Fin 3 → ℂ | ∀ i, x i ≠ 0} = ⋂ i, {x | x i ≠ 0} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const

/-- The torus embedding is continuous on nonvanishing coordinates. -/
theorem continuousOn_torusMk : ContinuousOn torusMk {u | ∀ k, u k ≠ 0} := by
  refine (continuous_chart baseCone).comp_continuousOn ?_
  refine continuousOn_pi.mpr fun i => ?_
  unfold monomial
  refine continuousOn_finsetProd _ fun k _ => ?_
  intro u hu
  exact ((continuous_apply k).continuousAt.zpow₀ _ (Or.inl (hu k))).continuousWithinAt

theorem continuous_collarLift' :
    Continuous fun q : ((Fin 4 → ℝ) × ℝ) × Collar => collarLift q.1.1 q.1.2 q.2 := by
  refine continuous_capMk.comp (Continuous.subtype_mk ?_ _)
  show Continuous fun q : ((Fin 4 → ℝ) × ℝ) × Collar => torusMk (affineParam (paramIncl q))
  refine continuousOn_torusMk.comp_continuous ?_ fun q => affineParam_ne_zero _
  exact continuousOn_affineParam.comp_continuous continuous_paramIncl fun q => (paramIncl_mem q).1

theorem continuous_collar : Continuous collar := by
  rw [isOpenQuotientMap_collarProj.isQuotientMap.continuous_iff]
  have : collar ∘ collarProj = fun q => collarLift q.1.1 q.1.2 q.2 := funext collar_collarProj
  rw [this]
  exact continuous_collarLift'

/-- The image of the collar on an open set, pulled back to the tube. -/
theorem collar_image_eq (U : Set (MappingTorus × Collar)) :
    collar '' U = capMk '' (Subtype.val ⁻¹' (torusMk '' (affineParam '' (paramIncl '' (collarProj ⁻¹' U))))) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨q', rfl⟩ := isOpenQuotientMap_collarProj.surjective q
    rw [collar_collarProj]
    exact ⟨collarTube _ _ _, ⟨_, ⟨_, ⟨q', hq, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨_, ⟨_, ⟨q', hq', rfl⟩, rfl⟩, hy⟩, rfl⟩
    refine ⟨collarProj q', hq', ?_⟩
    rw [collar_collarProj]
    unfold collarLift
    congr 1
    exact Subtype.ext hy

theorem isOpenMap_collar : IsOpenMap collar := by
  intro U hU
  rw [collar_image_eq]
  refine isOpenMap_capMk _ (continuous_subtype_val.isOpen_preimage _ ?_)
  refine isOpen_torusMk_image ?_ ?_
  · refine isOpen_affineParam_image (isOpenMap_paramIncl _ (hU.preimage isOpenQuotientMap_collarProj.continuous)) ?_
    rintro _ ⟨q, _, rfl⟩
    exact paramIncl_mem q
  · rintro _ ⟨_, _, rfl⟩ k
    exact affineParam_ne_zero _ k

/-! ## Injectivity -/

/-- Equal collar lifts have torus points differing by the twist of `Λ̄`. -/
theorem exists_twist_of_collarLift_eq {x x' : Fin 4 → ℝ} {s s' : ℝ} {r r' : Collar}
    (h : collarLift x s r = collarLift x' s' r') :
    ∃ μ : ℤ × ℤ, twist μ (affineParam (x', s', r'.1)) = affineParam (x, s, r.1) := by
  unfold collarLift at h
  rw [capMk_eq_iff] at h
  obtain ⟨g, hg⟩ := h
  have hg' : deckAct g.toAdd (torusMk (affineParam (x', s', r'.1))) =
      torusMk (affineParam (x, s, r.1)) := congrArg Subtype.val hg
  rw [deckAct_torusMk _ (affineParam_ne_zero _)] at hg'
  exact ⟨g.toAdd, torusMk_injective (twist_ne_zero (affineParam_ne_zero _) _) (affineParam_ne_zero _) hg'⟩

/-- Equal collar lifts have the same radius and circle coordinates differing by an integer. -/
theorem collarLift_eq_radius_angle {x x' : Fin 4 → ℝ} {s s' : ℝ} {r r' : Collar}
    (h : collarLift x s r = collarLift x' s' r') : r = r' ∧ ∃ n : ℤ, s' = s + n := by
  obtain ⟨μ, hμ⟩ := exists_twist_of_collarLift_eq h
  have h2 := congrFun hμ 2
  simp only [twist, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, affineParam_two] at h2
  obtain ⟨hre, n, him⟩ := exp_eq_exp_real_imag h2
  rw [logHeight_re, logHeight_re] at hre
  rw [logHeight_im, logHeight_im] at him
  refine ⟨?_, n, ?_⟩
  · apply Subtype.ext
    exact (Real.log_injOn_pos r'.2.1 r.2.1 hre).symm
  · have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : (2 * Real.pi) * s' = (2 * Real.pi) * (s + n) := by linarith
    exact mul_left_cancel₀ hpi this

/-- Equal collar lifts with the same `(s, r)` have the same torus point. -/
theorem toTorus_eq_of_collarLift_eq {x x' : Fin 4 → ℝ} {s : ℝ} {r : Collar}
    (h : collarLift x s r = collarLift x' s r) : toTorus x = toTorus x' := by
  obtain ⟨μ, hμ⟩ := exists_twist_of_collarLift_eq h
  obtain ⟨l, hl⟩ := affineParam_twist_eq_same r.2.1 r.2.2 μ hμ
  rw [hl, toTorus_add, show toTorus (fun i => (l i : ℝ)) = 0 from toTorus_intCast l, add_zero]

/-- The collar is injective. -/
theorem collar_injective : Function.Injective collar := by
  rintro ⟨m, r⟩ ⟨m', r'⟩ h
  induction m using Quotient.inductionOn' with
  | h p =>
  induction m' using Quotient.inductionOn' with
  | h p' =>
  obtain ⟨x, hx⟩ := toTorus_surjective p.1
  obtain ⟨x', hx'⟩ := toTorus_surjective p'.1
  have hp : p = (toTorus x, p.2) := by rw [hx]
  have hp' : p' = (toTorus x', p'.2) := by rw [hx']
  rw [hp, hp', collar_mk_toTorus, collar_mk_toTorus] at h
  obtain ⟨hr, n, hn⟩ := collarLift_eq_radius_angle h
  subst hr
  -- move `p'` back by `glueHomeo ^ (-n)` to the circle coordinate of `p`
  set p'' : Torus 4 × ℝ := (glueHomeo ^ (-n)) p' with hp''
  have hp''2 : p''.2 = p.2 := by rw [hp'', glueHomeo_zpow_snd, hp']; simp only; rw [hn]; push_cast; ring
  obtain ⟨x'', hx''⟩ := toTorus_surjective p''.1
  have hcol : collarLift x'' p.2 r = collarLift x p.2 r := by
    have h1 : collar (Quotient.mk'' p'', r) = collar (Quotient.mk'' p', r) := by
      rw [hp'', mappingTorus_mk_glueHomeo_zpow]
    have h2 : p'' = (toTorus x'', p.2) := Prod.ext hx''.symm hp''2
    rw [h2, collar_mk_toTorus, hp', collar_mk_toTorus] at h1
    rw [h1, ← h]
  have hxx := toTorus_eq_of_collarLift_eq hcol
  have hpp'' : p = p'' := by
    rw [hp, ← hxx, hx'', ← hp''2]
  refine Prod.ext ?_ rfl
  show (Quotient.mk'' p : MappingTorus) = Quotient.mk'' p'
  rw [hpp'', hp'', mappingTorus_mk_glueHomeo_zpow]

/-- The collar is an open embedding `MT(g₀) × (0,1) → N₀`. -/
theorem collar_isOpenEmbedding : IsOpenEmbedding collar :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_collar collar_injective isOpenMap_collar

/-! ## The image of the collar -/

/-- Every point of the cap with nonvanishing height lies on the collar. -/
theorem exists_collar_eq {p : Cap} (hp : capHeight p ≠ 0) : ∃ q, collar q = p := by
  obtain ⟨y, rfl⟩ := capMk_surjective p
  rw [capHeight_capMk] at hp
  obtain ⟨u, hu, huy⟩ := exists_torusMk_of_height_ne_zero (y := y.1) hp
  have hu2 : ‖u 2‖ < 1 := by
    have : ‖height (torusMk u)‖ < 1 := by rw [huy]; exact y.2
    rwa [height_torusMk hu] at this
  obtain ⟨⟨x, s, r⟩, hr, hr1, hpar⟩ := exists_affineParam_eq hu hu2
  refine ⟨(Quotient.mk'' (toTorus x, s), ⟨r, hr, hr1⟩), ?_⟩
  rw [collar_mk_toTorus, collarLift]
  congr 1
  apply Subtype.ext
  rw [collarTube_val, ← huy]
  simp only
  rw [hpar]

/-- The image of a radial condition on the collar is the same condition on `|t|`, within the
torus part. -/
theorem collar_image_radial (P : ℝ → Prop) :
    collar '' {q | P q.2} = {p | capHeight p ≠ 0 ∧ P ‖capHeight p‖} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨capHeight_collar_ne_zero q, by rw [norm_capHeight_collar]; exact hq⟩
  · rintro ⟨hp, hP⟩
    obtain ⟨q, rfl⟩ := exists_collar_eq hp
    refine ⟨q, ?_, rfl⟩
    show P (q.2 : ℝ)
    rw [← norm_capHeight_collar q]; exact hP

/-- The outer half of the collar is `{|t| ≥ 1/2}`, closed in the cap. -/
theorem collar_image_outer : collar '' {q | 1 / 2 ≤ (q.2 : ℝ)} = {p | 1 / 2 ≤ ‖capHeight p‖} := by
  rw [collar_image_radial]
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun h0 => ?_, h⟩
    rw [h0, norm_zero] at h
    linarith

theorem isClosed_collar_outer : IsClosed (collar '' {q | 1 / 2 ≤ (q.2 : ℝ)}) := by
  rw [collar_image_outer]
  exact isClosed_le continuous_const continuous_capHeight.norm

/-- The complement of the open outer half `{r > 1/2}` of the collar is the inner cap `{|t| ≤ 1/2}`. -/
theorem collar_image_compl : (collar '' {q | 1 / 2 < (q.2 : ℝ)})ᶜ = {p | ‖capHeight p‖ ≤ 1 / 2} := by
  rw [collar_image_radial]
  ext p
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt]
  constructor
  · intro h
    by_cases h0 : capHeight p = 0
    · rw [h0, norm_zero]; linarith
    · exact h h0
  · intro h _; exact h

end Center.Native.ToricCap
