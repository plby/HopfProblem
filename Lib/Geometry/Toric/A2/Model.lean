/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.SingularCochains
import Lib.AlgebraicTopology.SingularHomology.TorusCoordinates

/-!
# The standard marked `A₂` toric cusp model

The rank-two lattice `L = ℤ²` and `N = L ⊕ ℤ`; the fan whose maximal cones are the triangles
`up(a,b) = ⟨(a,b,1), (a+1,b,1), (a,b+1,1)⟩` and `down(a,b) = ⟨(a+1,b,1), (a,b+1,1), (a+1,b+1,1)⟩`
of the standard triangulation of the plane at height one; the toric threefold `Y` obtained by
gluing one copy of `ℂ³` per triangle along the character monomials `χ^m = ∏ xᵢ^{⟨m, vᵢ⟩}`; the
height function `t = x₀x₁x₂`; the translation action of `L` on `Y`; the cap `Cap = {|t| < 1}/L`
with its height `q`, its central fibre `W = {q = 0}` and its tubes `TubeAt ε = {|q| < ε}`.

The dense torus is parametrized by `torusPoint`, and the sector marking
`sectorMark r s : F → Cap` of the four-torus `F = T_B × T_f` at the parameter `t = r e^{2πis}`
is the descent of
`z ↦ [(exp(−(log r + 2πis) B₀ z + 2πi y), r e^{2πis})]`, `B₀ = !![0,1;-1,0]`,
along the covering `ℝ⁴ → F`; the integral shift `z ↦ z + β` induces the deck translation
`μ = −B₀ β`.  The mapping-torus monodromy `M₀ = I + ι B₀ π`, its inverse and the cohomological
monodromy `T₀ = (M₀⁻¹)ᵗ` are recorded as integer matrices.

The global model hypotheses (Hausdorffness, open chart embeddings, the action laws, freeness,
proper discontinuity and the two compactness facts about the inner cap) are collected in the
class `ModelHypotheses`; they are the only global facts about the cap used later.

## Main definitions

* `Geometry.Toric.A2.Y`, `chart`, `height`, `deck`: the glued threefold, its charts, its height
  and the translation action.
* `Geometry.Toric.A2.Cap`, `capMk`, `q`, `W`, `TubeAt`: the cap, its quotient map, its height,
  its central fibre and its tubes.
* `Geometry.Toric.A2.torusPoint`, `sectorMark`, `marking`: the dense torus and the marking.
* `Geometry.Toric.A2.ModelHypotheses`: the global model hypotheses.
* `Geometry.Toric.A2.H`, `Hmap`, `Hco`, `Hpull`: singular homology and cohomology with integer
  coefficients and their induced maps.
-/

set_option autoImplicit false
noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ContinuousMap

namespace Geometry.Toric.A2

/-! ### The fan and the glued threefold -/

/-- The rank-two lattice `L = ℤw ⊕ ℤd`. -/
abbrev L := Fin 2 → ℤ

/-- The lattice `N = L ⊕ ℤ`. -/
abbrev N := Fin 3 → ℤ

/-- A maximal cone: the triangle `up(a,b)` (`true`) or `down(a,b)` (`false`). -/
abbrev Tri := ℤ × ℤ × Bool

/-- The affine chart `ℂ³` of a maximal cone. -/
abbrev C3 := Fin 3 → ℂ

/-- The three ray generators of a maximal cone, each of height one. -/
def ray (σ : Tri) : Fin 3 → N :=
  if σ.2.2 then ![![σ.1,σ.2.1,1],![σ.1+1,σ.2.1,1],![σ.1,σ.2.1+1,1]]
  else ![![σ.1+1,σ.2.1,1],![σ.1,σ.2.1+1,1],![σ.1+1,σ.2.1+1,1]]

/-- The pairing `⟨m, v⟩` of `N` with itself. -/
def pair (m v : N) : ℤ := ∑ i, m i * v i

/-- The rays of a chart point whose coordinate vanishes: they span the cone of its orbit. -/
def zeroRays (p : Tri × C3) : Set N := {v | ∃ i, p.2 i = 0 ∧ ray p.1 i = v}

/-- The character monomial `χ^m = ∏ xᵢ^{⟨m, vᵢ⟩}` of a chart point. -/
def charValue (p : Tri × C3) (m : N) : ℂ := ∏ i, p.2 i ^ pair m (ray p.1 i)

/-- The gluing invariant of a chart point: its orbit cone and all its character values. -/
def chartInv (p : Tri × C3) : Set N × (N → ℂ) := (zeroRays p, charValue p)

/-- The toric threefold: the charts glued along the character monomials. -/
def Y := Quotient (Setoid.ker chartInv)

/-- The quotient topology of the glued charts. -/
instance topologyY : TopologicalSpace Y := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The chart of a maximal cone. -/
def chart (σ : Tri) (x : C3) : Y := Quotient.mk _ (σ,x)

/-- The orbit cone of a point of `Y`, as the set of its vanishing rays. -/
def zeroRaySet : Y → Set N := Quotient.lift zeroRays (by intro a b h; exact congrArg Prod.fst h)

/-- Two chart points define the same point of `Y` exactly when their gluing invariants agree. -/
theorem chart_eq_chart_iff (σ τ : Tri) (x y : C3) :
    chart σ x = chart τ y ↔ chartInv (σ,x) = chartInv (τ,y) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The pairing of the height character `(0,0,1)` with every ray is one. -/
theorem pair_height_ray (σ : Tri) (i : Fin 3) : pair ![0,0,1] (ray σ i) = 1 := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> fin_cases i <;> simp [pair, ray, Fin.sum_univ_three]

/-- The product of the chart coordinates is the value of the height character `(0,0,1)`. -/
theorem prod_eq_charValue (p : Tri × C3) : ∏ i, p.2 i = charValue p ![0,0,1] := by
  unfold charValue
  exact Finset.prod_congr rfl fun i _ => by rw [pair_height_ray, zpow_one]

/-- The height `t = x₀x₁x₂`, a continuous function on `Y`. -/
def height : C(Y,ℂ) := ⟨Quotient.lift (fun p : Tri × C3 => ∏ i, p.2 i) (by
    intro a b h
    rw [prod_eq_charValue, prod_eq_charValue]
    exact congrFun (congrArg Prod.snd h) _),
  Continuous.quotient_lift
    (continuous_finsetProd _ fun i _ => (continuous_apply i).comp continuous_snd) _⟩

/-- The height of a chart point is the product of its coordinates. -/
@[simp]
theorem height_chart (σ : Tri) (x : C3) : height (chart σ x) = ∏ i, x i := rfl

/-! ### The translation action -/

/-- The translation `μ ∈ L` applied to the index of a maximal cone. -/
def shift (μ : L) (σ : Tri) : Tri := (σ.1 + μ 0, σ.2.1 + μ 1, σ.2.2)

/-- The translation `μ` on `N`: `(a, k) ↦ (a + kμ, k)`. -/
def translateRay (μ : L) (v : N) : N := ![v 0 + μ 0 * v 2, v 1 + μ 1 * v 2, v 2]

/-- The transpose of the translation `μ` on characters: `m ↦ (m₀, m₁, m₂ + μ₀m₀ + μ₁m₁)`. -/
def translateChar (μ : L) (m : N) : N := ![m 0, m 1, m 2 + μ 0 * m 0 + μ 1 * m 1]

/-- The rays of the shifted cone are the translated rays. -/
theorem ray_shift (μ : L) (σ : Tri) (i : Fin 3) : ray (shift μ σ) i = translateRay μ (ray σ i) := by
  rcases σ with ⟨a, b, c⟩
  cases c <;> fin_cases i <;> simp [ray, shift, translateRay] <;> omega

/-- The pairing with a translated ray is the pairing of the transposed character. -/
theorem pair_translateRay (μ : L) (m v : N) :
    pair m (translateRay μ v) = pair (translateChar μ m) v := by
  simp [pair, translateRay, translateChar, Fin.sum_univ_three]
  ring

/-- The vanishing rays of a shifted chart point are the translated vanishing rays. -/
theorem zeroRays_shift (μ : L) (σ : Tri) (x : C3) :
    zeroRays (shift μ σ, x) = translateRay μ '' zeroRays (σ, x) := by
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨ray σ i, ⟨i, hi, rfl⟩, (ray_shift μ σ i).symm⟩
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, ray_shift μ σ i⟩

/-- The character values of a shifted chart point are the transposed character values. -/
theorem charValue_shift (μ : L) (σ : Tri) (x : C3) (m : N) :
    charValue (shift μ σ, x) m = charValue (σ, x) (translateChar μ m) := by
  unfold charValue
  exact Finset.prod_congr rfl fun i _ => by rw [ray_shift, pair_translateRay]

/-- The shift of chart points respects the gluing invariant. -/
theorem chartInv_shift (μ : L) {p p' : Tri × C3} (h : chartInv p = chartInv p') :
    chartInv (shift μ p.1, p.2) = chartInv (shift μ p'.1, p'.2) := by
  obtain ⟨σ, x⟩ := p
  obtain ⟨σ', x'⟩ := p'
  have h1 : zeroRays (σ, x) = zeroRays (σ', x') := congrArg Prod.fst h
  have h2 : charValue (σ, x) = charValue (σ', x') := congrArg Prod.snd h
  unfold chartInv
  refine Prod.ext ?_ ?_
  · show zeroRays (shift μ σ, x) = zeroRays (shift μ σ', x')
    rw [zeroRays_shift, zeroRays_shift, h1]
  · show charValue (shift μ σ, x) = charValue (shift μ σ', x')
    funext m
    rw [charValue_shift, charValue_shift, h2]

/-- The translation `μ` on `Y`, as a function. -/
def deckFun (μ : L) : Y → Y :=
  Quotient.map' (fun p : Tri × C3 => (shift μ p.1, p.2)) (fun _ _ h => chartInv_shift μ h)

/-- The translation on `Y` is continuous. -/
theorem deckFun_continuous (μ : L) : Continuous (deckFun μ) := by
  unfold deckFun
  refine Continuous.quotient_map' ?_ _
  exact ((continuous_of_discreteTopology (f := shift μ)).comp continuous_fst).prodMk
    continuous_snd

/-- The translation on `Y` shifts the chart index. -/
theorem deckFun_chart (μ : L) (σ : Tri) (x : C3) :
    deckFun μ (chart σ x) = chart (shift μ σ) x := rfl

/-- The zero shift is the identity. -/
theorem shift_zero (σ : Tri) : shift 0 σ = σ := by
  rcases σ with ⟨a, b, c⟩
  simp [shift]

/-- Shifts compose additively. -/
theorem shift_shift (μ ν : L) (σ : Tri) : shift μ (shift ν σ) = shift (μ + ν) σ := by
  rcases σ with ⟨a, b, c⟩
  simp only [shift, Pi.add_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- Translations on `Y` compose additively. -/
theorem deckFun_deckFun (μ ν : L) (y : Y) : deckFun μ (deckFun ν y) = deckFun (μ + ν) y := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    show chart (shift μ (shift ν σ)) x = chart (shift (μ + ν) σ) x
    rw [shift_shift]

/-- The zero translation on `Y` is the identity. -/
theorem deckFun_zero (y : Y) : deckFun 0 y = y := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    show chart (shift 0 σ) x = chart σ x
    rw [shift_zero]

/-- The translation `μ ∈ L` of `Y`, a homeomorphism with inverse the translation `−μ`. -/
def deck (μ : L) : Y ≃ₜ Y where
  toFun := deckFun μ
  invFun := deckFun (-μ)
  left_inv y := by rw [deckFun_deckFun, neg_add_cancel, deckFun_zero]
  right_inv y := by rw [deckFun_deckFun, add_neg_cancel, deckFun_zero]
  continuous_toFun := deckFun_continuous μ
  continuous_invFun := deckFun_continuous (-μ)

/-- The translation shifts the chart index. -/
theorem deck_chart (μ : L) (σ : Tri) (x : C3) : deck μ (chart σ x) = chart (shift μ σ) x := rfl

/-- The zero translation is the identity. -/
theorem deck_zero_apply (y : Y) : deck 0 y = y := deckFun_zero y

/-- Translations compose additively. -/
theorem deck_deck (μ ν : L) (y : Y) : deck μ (deck ν y) = deck (μ + ν) y := deckFun_deckFun μ ν y

/-- The height is invariant under translation. -/
theorem height_deck_apply (μ : L) (y : Y) : height (deck μ y) = height y := by
  induction y using Quotient.inductionOn with
  | h p =>
    obtain ⟨σ, x⟩ := p
    rfl

/-! ### The cap and its central fibre -/

/-- The tube `{|t| < 1} ⊂ Y`. -/
abbrev Tube := {y : Y // ‖height y‖ < 1}

/-- The orbit relation of the translation action on the tube. -/
def capRel : Setoid Tube where
  r y z := ∃ μ : L, deck μ y.1 = z.1
  iseqv :=
    ⟨fun y => ⟨0, deck_zero_apply y.1⟩,
      fun ⟨μ, h⟩ => ⟨-μ, by rw [← h, deck_deck, neg_add_cancel, deck_zero_apply]⟩,
      fun ⟨μ, h⟩ ⟨ν, h'⟩ => ⟨ν + μ, by rw [← deck_deck, h, h']⟩⟩

/-- The cap `{|t| < 1}/L`. -/
def Cap := Quotient capRel

/-- The quotient topology of the cap. -/
instance topologyCap : TopologicalSpace Cap := inferInstanceAs (TopologicalSpace (Quotient capRel))

/-- The quotient map from the tube to the cap. -/
def capMk : C(Tube,Cap) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- The height `t` of the cap. -/
def q : C(Cap,ℂ) := ⟨Quotient.lift (fun y : Tube => height y.1) (by
    rintro y z ⟨μ, h⟩
    rw [← h, height_deck_apply]),
  Continuous.quotient_lift (height.continuous.comp continuous_subtype_val) _⟩

/-- The height of the cap is the height of any representative. -/
@[simp]
theorem q_capMk (y : Tube) : q (capMk y) = height y.1 := rfl

/-- The central fibre `W = {t = 0}` of the cap. -/
abbrev W := {x : Cap // q x = 0}

/-- The tube `{|t| < ε}` of the cap. -/
abbrev TubeAt (ε : ℝ) := {x : Cap // ‖q x‖ < ε}

/-- The divisor of the ray `(0,0,1)` in `Y`. -/
abbrev S := {y : Y // ![0,0,1] ∈ zeroRaySet y}

/-! ### The marking data -/

/-- The product torus `(ℝ/ℤ)ⁿ`. -/
abbrev Torus (n : ℕ) := PeriodTorusHigherHomology.ProductTorus n

/-- The nearby four-torus `F = T_B × T_f`. -/
abbrev F := Torus 4

/-- The base torus `T_B`. -/
abbrev TB := Torus 2

/-- The fibre torus `T_f`. -/
abbrev Tf := Torus 2

/-- The marking matrix `B₀ : B → L`, `B₀g = −d`, `B₀u = w`. -/
def B0 : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;-1,0]

/-- The mapping-torus monodromy `M₀ = I + ι B₀ π` on `H₁(F)`. -/
def M0 : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0;0,1,0,0;0,1,1,0;-1,0,0,1]

/-- The inverse monodromy `M₀⁻¹`. -/
def M0inv : Matrix (Fin 4) (Fin 4) ℤ := !![1,0,0,0;0,1,0,0;0,-1,1,0;1,0,0,1]

/-- The cohomological monodromy `T₀ = (M₀⁻¹)ᵗ`. -/
def T0 : Matrix (Fin 4) (Fin 4) ℤ := M0inv.transpose

/-- The global hypotheses of the model: Hausdorffness, open chart embeddings, the action
laws, freeness and proper discontinuity of the action on the tube, and the compactness of the
inner cap `{|t| ≤ 1/2}/L` covered by the two compact polydiscs of the triangles at `(0,0)`. -/
class ModelHypotheses : Prop where
  hausdorff : T2Space Y
  charts : ∀ σ, IsOpenEmbedding (chart σ)
  deck_zero : deck 0 = Homeomorph.refl Y
  deck_add : ∀ μ ν x, deck μ (deck ν x) = deck (μ+ν) x
  height_deck : ∀ μ x, height (deck μ x) = height x
  free : ∀ μ x, ‖height x‖ < 1 → deck μ x = x → μ = 0
  proper : ∀ K : Set Tube, IsCompact K →
    {μ : L | ∃ x ∈ K, ∃ y ∈ K, deck μ x.1 = y.1}.Finite
  compact_inner : IsCompact {x : Cap | ‖q x‖ ≤ 1/2}
  compact_representatives : ∀ p : Cap, ‖q p‖ ≤ 1/2 →
    ∃ (b : Bool) (x : C3) (hy : ‖height (chart (0,0,b) x)‖ < 1),
      (∀ i, ‖x i‖ ≤ 1) ∧ capMk ⟨chart (0,0,b) x,hy⟩ = p

/-! ### The dense torus -/

/-- The chart coordinates in `up(0,0)` of the torus point `(u₀, u₁, u₂)`:
`x₁ = u₀`, `x₂ = u₁`, `x₀ = u₂/(u₀u₁)`. -/
def torusCoordinates (u : C3) : C3 := ![u 2 / (u 0 * u 1), u 0, u 1]

/-- The chart coordinates of a torus point are nonzero. -/
theorem torusCoordinates_ne_zero (u : C3) (hu : ∀ i, u i ≠ 0) (i : Fin 3) :
    torusCoordinates u i ≠ 0 := by
  fin_cases i <;> simp [torusCoordinates, hu]

/-- The character values of the chart coordinates of a torus point are its monomials. -/
theorem charValue_torusCoordinates (u : C3) (hu : ∀ i, u i ≠ 0) (m : N) :
    charValue ((0,0,true), torusCoordinates u) m = ∏ i, u i ^ m i := by
  simp [charValue, torusCoordinates, pair, ray, Fin.sum_univ_three, Fin.prod_univ_three]
  rw [div_zpow, mul_zpow, zpow_add₀ (hu 0), zpow_add₀ (hu 1)]
  have h0 : u 0 ^ m 2 ≠ 0 := zpow_ne_zero _ (hu 0)
  have h1 : u 1 ^ m 2 ≠ 0 := zpow_ne_zero _ (hu 1)
  field_simp

/-- No ray vanishes at a chart point with nonzero coordinates. -/
theorem zeroRays_eq_empty (p : Tri × C3) (h : ∀ i, p.2 i ≠ 0) : zeroRays p = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, hi, _⟩ => h i hi

set_option linter.unusedVariables false in
/-- The point of the dense torus with coordinates `u`, in the chart `up(0,0)`. -/
def torusPoint (u : C3) (hu : ∀ i, u i ≠ 0) : Y :=
  chart (0,0,true) (torusCoordinates u)

/-- The character values of a torus point are its monomials. -/
theorem torusPoint_character (u : C3) (hu : ∀ i, u i ≠ 0) (m : N) :
    Quotient.lift (fun p : Tri × C3 => charValue p m) (by intro a b h; exact congrFun (congrArg Prod.snd h) m)
      (torusPoint u hu) = ∏ i, u i ^ m i :=
  charValue_torusCoordinates u hu m

/-- The height of a torus point is its last coordinate. -/
theorem height_torusPoint (u : C3) (hu : ∀ i, u i ≠ 0) : height (torusPoint u hu) = u 2 := by
  show ∏ i, torusCoordinates u i = u 2
  simp [torusCoordinates, Fin.prod_univ_three]
  field_simp [hu 0, hu 1]

/-- Torus points with equal coordinates agree. -/
theorem torusPoint_congr {u u' : C3} (h : u = u') (hu : ∀ i, u i ≠ 0) (hu' : ∀ i, u' i ≠ 0) :
    torusPoint u hu = torusPoint u' hu' := by
  subst h
  rfl

/-- The coordinates of the translate of a torus point by `μ`:
`(u₀, u₁, t) ↦ (u₀ t^{μ₀}, u₁ t^{μ₁}, t)`. -/
theorem deck_torusPoint (μ : L) (u : C3) (hu : ∀ i, u i ≠ 0) :
    deck μ (torusPoint u hu) =
      torusPoint ![u 0 * u 2 ^ μ 0, u 1 * u 2 ^ μ 1, u 2]
        (fun i => by fin_cases i <;> simp [hu, zpow_ne_zero]) := by
  have hu' : ∀ i, (![u 0 * u 2 ^ μ 0, u 1 * u 2 ^ μ 1, u 2] : C3) i ≠ 0 :=
    fun i => by fin_cases i <;> simp [hu, zpow_ne_zero]
  show chart (shift μ (0,0,true)) (torusCoordinates u) =
    chart (0,0,true) (torusCoordinates ![u 0 * u 2 ^ μ 0, u 1 * u 2 ^ μ 1, u 2])
  rw [chart_eq_chart_iff]
  unfold chartInv
  refine Prod.ext ?_ ?_
  · show zeroRays (shift μ (0,0,true), torusCoordinates u) = zeroRays _
    rw [zeroRays_shift, zeroRays_eq_empty _ (torusCoordinates_ne_zero u hu),
      zeroRays_eq_empty _ (torusCoordinates_ne_zero _ hu'), image_empty]
  · show charValue (shift μ (0,0,true), torusCoordinates u) = charValue _
    funext m
    rw [charValue_shift, charValue_torusCoordinates u hu, charValue_torusCoordinates _ hu']
    simp only [translateChar, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [zpow_add₀ (hu 2), zpow_add₀ (hu 2), mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul]
    ring

/-! ### The sector marking -/

/-- The torus coordinates of the lifted sector marking at `z ∈ ℝ⁴`:
`u₀ = exp(−(log r + 2πis) z₁ + 2πi z₂)`, `u₁ = exp((log r + 2πis) z₀ + 2πi z₃)`,
`u₂ = r e^{2πis}`. -/
def sectorCoordinates (r s : ℝ) (z : Fin 4 → ℝ) : C3 :=
  ![Complex.exp (-(Real.log r + 2*Real.pi*s*Complex.I)*(z 1) + 2*Real.pi*(z 2)*Complex.I),
    Complex.exp ((Real.log r + 2*Real.pi*s*Complex.I)*(z 0) + 2*Real.pi*(z 3)*Complex.I),
    (r:ℂ)*Complex.exp (2*Real.pi*s*Complex.I)]

/-- The lifted sector coordinates are nonzero for `r > 0`. -/
theorem sectorCoordinates_ne_zero {r : ℝ} (hr : 0 < r) (s : ℝ) (z : Fin 4 → ℝ) (i : Fin 3) :
    sectorCoordinates r s z i ≠ 0 := by
  fin_cases i <;> simp [sectorCoordinates, Complex.exp_ne_zero, hr.ne']

/-- The norm of the parameter `r e^{2πis}` is `r`. -/
theorem norm_sectorCoordinates_two {r : ℝ} (hr : 0 < r) (s : ℝ) (z : Fin 4 → ℝ) :
    ‖sectorCoordinates r s z 2‖ = r := by
  have : (2*Real.pi*s*Complex.I : ℂ) = ((2*Real.pi*s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp [sectorCoordinates, this, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

/-- The lifted sector coordinates depend continuously on `z`. -/
theorem sectorCoordinates_continuous (r s : ℝ) : Continuous (sectorCoordinates r s) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [sectorCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.mk_one, Fin.reduceFinMk,
    Fin.zero_eta, Fin.isValue] <;> fun_prop

/-- The parameter `exp(log r + 2πis) = r e^{2πis}` for `r > 0`. -/
theorem exp_log_add {r : ℝ} (hr : 0 < r) (s : ℝ) :
    Complex.exp (Real.log r + 2*Real.pi*s*Complex.I) = (r:ℂ)*Complex.exp (2*Real.pi*s*Complex.I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- An integral shift of `z` multiplies the lifted sector coordinates by powers of the
parameter `t = r e^{2πis}`: `(u₀, u₁, t) ↦ (u₀ t^{−β₁}, u₁ t^{β₀}, t)`. -/
theorem sectorCoordinates_add_int {r : ℝ} (hr : 0 < r) (s : ℝ) (z : Fin 4 → ℝ) (β : Fin 4 → ℤ) :
    sectorCoordinates r s (z + fun i => (β i : ℝ)) =
      ![sectorCoordinates r s z 0 * sectorCoordinates r s z 2 ^ (-β 1),
        sectorCoordinates r s z 1 * sectorCoordinates r s z 2 ^ (β 0),
        sectorCoordinates r s z 2] := by
  have ht : ∀ n : ℤ, Complex.exp (n * (Real.log r + 2*Real.pi*s*Complex.I)) =
      ((r:ℂ)*Complex.exp (2*Real.pi*s*Complex.I)) ^ n := by
    intro n
    rw [Complex.exp_int_mul, exp_log_add hr]
  have h2 : ∀ n : ℤ, Complex.exp (n * (2*Real.pi*Complex.I)) = 1 := fun n =>
    Complex.exp_int_mul_two_pi_mul_I n
  ext i
  fin_cases i
  · simp only [sectorCoordinates, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.isValue]
    rw [show -(Real.log r + 2*Real.pi*s*Complex.I)*((z 1 : ℝ) + ((β 1 : ℤ) : ℝ) : ℝ)
        + 2*Real.pi*((z 2 : ℝ) + ((β 2 : ℤ) : ℝ) : ℝ)*Complex.I
        = (-(Real.log r + 2*Real.pi*s*Complex.I)*(z 1) + 2*Real.pi*(z 2)*Complex.I)
          + ((-β 1 : ℤ) * (Real.log r + 2*Real.pi*s*Complex.I))
          + ((β 2 : ℤ) * (2*Real.pi*Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, ht, h2, mul_one]
  · simp only [sectorCoordinates, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.mk_one, Fin.isValue]
    rw [show (Real.log r + 2*Real.pi*s*Complex.I)*((z 0 : ℝ) + ((β 0 : ℤ) : ℝ) : ℝ)
        + 2*Real.pi*((z 3 : ℝ) + ((β 3 : ℤ) : ℝ) : ℝ)*Complex.I
        = ((Real.log r + 2*Real.pi*s*Complex.I)*(z 0) + 2*Real.pi*(z 3)*Complex.I)
          + ((β 0 : ℤ) * (Real.log r + 2*Real.pi*s*Complex.I))
          + ((β 3 : ℤ) * (2*Real.pi*Complex.I)) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, ht, h2, mul_one]
  · rfl

/-- The lifted sector marking `ℝ⁴ → Cap`. -/
def sectorMarkLift (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (z : Fin 4 → ℝ) : Cap :=
  capMk ⟨torusPoint (sectorCoordinates r s z) (sectorCoordinates_ne_zero hr.1 s z), by
    rw [height_torusPoint, norm_sectorCoordinates_two hr.1]
    exact hr.2⟩

/-- Torus points depend continuously on their coordinates. -/
theorem Continuous.torusPoint {X : Type} [TopologicalSpace X] {f : X → C3} (hf : Continuous f)
    (h : ∀ x i, f x i ≠ 0) : Continuous fun x => torusPoint (f x) (h x) := by
  show Continuous fun x => chart (0,0,true) (torusCoordinates (f x))
  refine continuous_quotient_mk'.comp (continuous_const.prodMk ?_)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((continuous_apply 2).comp hf).div
      (((continuous_apply 0).comp hf).mul ((continuous_apply 1).comp hf))
      fun x => mul_ne_zero (h x 0) (h x 1)
  · exact (continuous_apply 0).comp hf
  · exact (continuous_apply 1).comp hf

/-- The lifted sector marking is continuous. -/
theorem sectorMarkLift_continuous (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) :
    Continuous (sectorMarkLift r hr s) :=
  capMk.continuous.comp (Continuous.subtype_mk
    (Continuous.torusPoint (sectorCoordinates_continuous r s) _) _)

/-- The lifted sector marking is invariant under integral shifts: the shift `β` acts on the
torus point by the deck translation `μ = −B₀β = (−β₁, β₀)`. -/
theorem sectorMarkLift_add_int (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (z : Fin 4 → ℝ)
    (β : Fin 4 → ℤ) :
    sectorMarkLift r hr s (z + fun i => (β i : ℝ)) = sectorMarkLift r hr s z := by
  symm
  show Quotient.mk capRel _ = Quotient.mk capRel _
  refine Quotient.sound (Exists.intro ![-β 1, β 0] ?_)
  show deck ![-β 1, β 0] (torusPoint (sectorCoordinates r s z) (sectorCoordinates_ne_zero hr.1 s z)) =
    torusPoint (sectorCoordinates r s (z + fun i => (β i : ℝ))) (sectorCoordinates_ne_zero hr.1 s _)
  rw [deck_torusPoint]
  exact torusPoint_congr (by rw [sectorCoordinates_add_int hr.1]; rfl) _ _

/-- The lifted sector marking only depends on the class in `F`. -/
theorem sectorMarkLift_eq_of_coordinateProjection_eq (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ)
    {z z' : Fin 4 → ℝ}
    (h : PeriodTorusHigherHomology.coordinateProjection 4 z =
      PeriodTorusHigherHomology.coordinateProjection 4 z') :
    sectorMarkLift r hr s z = sectorMarkLift r hr s z' := by
  have h0 : PeriodTorusHigherHomology.coordinateProjection 4 (z' - z) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨β, hβ⟩ := (PeriodTorusHigherHomology.coordinateProjection_eq_zero_iff 4 _).mp h0
  have : z' = z + fun i => (β i : ℝ) := by rw [← hβ]; abel
  rw [this, sectorMarkLift_add_int]

/-- The covering `ℝ⁴ → F` is a quotient map. -/
theorem coordinateProjection_isQuotientMap :
    IsQuotientMap (PeriodTorusHigherHomology.coordinateProjection 4) := by
  refine IsOpenMap.isQuotientMap ?_ (PeriodTorusHigherHomology.coordinateProjection_continuous 4)
    (PeriodTorusHigherHomology.coordinateProjection_surjective 4)
  exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)

/-- The sector marking `F → Cap` at the parameter `t = r e^{2πis}`: the descent of
`z ↦ [(exp(−(log r + 2πis) B₀ z + 2πi y), t)]` along `ℝ⁴ → F`. -/
def sectorMark [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) : C(F,Cap) :=
  ⟨fun x => sectorMarkLift r hr s
      (Function.surjInv (PeriodTorusHigherHomology.coordinateProjection_surjective 4) x), by
    rw [coordinateProjection_isQuotientMap.continuous_iff]
    have : (fun x => sectorMarkLift r hr s
        (Function.surjInv (PeriodTorusHigherHomology.coordinateProjection_surjective 4) x)) ∘
        PeriodTorusHigherHomology.coordinateProjection 4 = sectorMarkLift r hr s := by
      funext z
      exact sectorMarkLift_eq_of_coordinateProjection_eq r hr s
        (Function.surjInv_eq (PeriodTorusHigherHomology.coordinateProjection_surjective 4) _)
    rw [this]
    exact sectorMarkLift_continuous r hr s⟩

/-- The sector marking at the class of `z ∈ ℝ⁴` is the class of the torus point with the
lifted sector coordinates. -/
theorem sectorMark_lift [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) (s : ℝ) (z : Fin 4 → ℝ) :
    ∃ (hu : ∀ i, (![Complex.exp (-(Real.log r + 2*Real.pi*s*Complex.I)*(z 1) + 2*Real.pi*(z 2)*Complex.I),
      Complex.exp ((Real.log r + 2*Real.pi*s*Complex.I)*(z 0) + 2*Real.pi*(z 3)*Complex.I),
      (r:ℂ)*Complex.exp (2*Real.pi*s*Complex.I)] : C3) i ≠ 0)
      (ht : ‖height (torusPoint _ hu)‖ < 1),
    sectorMark r hr s (PeriodTorusHigherHomology.coordinateProjection 4 z) = capMk ⟨torusPoint _ hu,ht⟩ := by
  refine ⟨sectorCoordinates_ne_zero hr.1 s z, ?_, ?_⟩
  · show ‖height (torusPoint (sectorCoordinates r s z) (sectorCoordinates_ne_zero hr.1 s z))‖ < 1
    rw [height_torusPoint, norm_sectorCoordinates_two hr.1]
    exact hr.2
  · show sectorMarkLift r hr s _ = sectorMarkLift r hr s z
    exact sectorMarkLift_eq_of_coordinateProjection_eq r hr s
      (Function.surjInv_eq (PeriodTorusHigherHomology.coordinateProjection_surjective 4) _)

/-- The model marking `j_r = sectorMark r 0` at `t = r > 0`. -/
def marking [ModelHypotheses] (r : ℝ) (hr : 0 < r ∧ r < 1) : C(F,Cap) := sectorMark r hr 0

/-- The integral shift `β` of the marking induces the deck translation `μ = −B₀β = (−β₁, β₀)`. -/
theorem marking_deck_displacement (β : L) : -(B0 *ᵥ β) = ![-β 1, β 0] := by
  ext i
  fin_cases i <;> simp [B0, dotProduct, Fin.sum_univ_two]

/-! ### Singular homology and cohomology with integer coefficients -/

/-- Singular homology with integer coefficients. -/
abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := SingularMayerVietoris.SingularHomology X n

/-- The map on singular homology induced by a continuous map. -/
abbrev Hmap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ) := SingularMayerVietoris.singularHomologyMap f n

/-- The integer coefficient group. -/
abbrev Zcoeff : AddCommGrpCat := AddCommGrpCat.of (ULift.{0} ℤ)

/-- Singular cohomology with integer coefficients. -/
abbrev Hco (X : Type) [TopologicalSpace X] (n : ℕ) := (AlgebraicTopology.SingularCochains.complex X Zcoeff).homology n

/-- The pullback on singular cohomology along a continuous map. -/
abbrev Hpull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ) := (HomologicalComplex.homologyMap (AlgebraicTopology.SingularCochains.pullback Zcoeff f) n).hom

/-- Pullback in cohomology is contravariantly functorial. -/
theorem Hpull_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X,Y)) (g : C(Y,Z)) (n : ℕ) :
    Hpull (g.comp f) n = (Hpull f n).comp (Hpull g n) := by
  unfold Hpull
  rw [AlgebraicTopology.SingularCochains.pullback_comp, HomologicalComplex.homologyMap_comp]
  rfl

/-- Homotopic maps induce the same pullback in cohomology. -/
theorem Hpull_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X,Y)} (H : f.Homotopic g) (n : ℕ) : Hpull f n = Hpull g n := by
  unfold Hpull
  rw [AlgebraicTopology.SingularCochains.homologyMap_eq_of_homotopy Zcoeff H.some n]

/-- Pullback along a homeomorphism, as an isomorphism of integral cohomology. -/
def homeomorphPullbackEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (n : ℕ) : Hco Y n ≃+ Hco X n where
  toFun := Hpull (e : C(X, Y)) n
  invFun := Hpull (e.symm : C(Y, X)) n
  left_inv a := by
    show (Hpull (e.symm : C(Y, X)) n).comp (Hpull (e : C(X, Y)) n) a = a
    unfold Hpull
    rw [← AddCommGrpCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      ← AlgebraicTopology.SingularCochains.pullback_comp]
    have : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by
      ext y; exact e.apply_symm_apply y
    rw [this, AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
    rfl
  right_inv a := by
    show (Hpull (e : C(X, Y)) n).comp (Hpull (e.symm : C(Y, X)) n) a = a
    unfold Hpull
    rw [← AddCommGrpCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      ← AlgebraicTopology.SingularCochains.pullback_comp]
    have : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by
      ext x; exact e.symm_apply_apply x
    rw [this, AlgebraicTopology.SingularCochains.pullback_id, HomologicalComplex.homologyMap_id]
    rfl
  map_add' := map_add _

end Geometry.Toric.A2
