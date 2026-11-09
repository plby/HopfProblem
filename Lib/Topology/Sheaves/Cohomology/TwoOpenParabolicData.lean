/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lib.Topology.Sheaves.Cohomology.ParabolicGeometry
public import Lib.Topology.Sheaves.OpenRestriction.Cohomology
public import Lib.Analysis.Normed.LocallyContractible
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Metrizable.Basic

/-!
# Two-open data for a local system on a three-punctured sphere

Let `U = X \ {p₀, p₁, p₂}` and let `L` be an abelian sheaf on `U`.  Two-open parabolic data
consist of a cover `U = V₀ ∪ V₁` by contractible, locally contractible, metrizable, connected
opens whose overlap is the disjoint union of three connected opens `O₀, O₁, O₂`; three pairwise
disjoint chart discs around the punctures with a cofinal family of smaller discs, each punctured
small disc covered by two connected sectors `Σᵢ,ₙ,ₛ ⊆ Vₛ` whose overlap is two connected pieces
lying in `O_{e(i,0)}` and `O_{e(i,1)}` for the ordered edges `e(0) = (2, 0)`, `e(1) = (0, 1)`,
`e(2) = (1, 2)`; and trivializations of `L` on `V₀, V₁` with fibre `M`, giving additive
coordinates of sections over connected subopens which commute with restriction, in which the
three transitions from the second coordinate to the first are `1, A, B` with `A = S₁` and
`B = S₁ S₂` (Hatcher, *Algebraic Topology*, §1.2, the two-slit cover of the twice-punctured
plane; Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, §8.1).

The twice-punctured plane `ℂ \ {0, 1}` is covered by the complements `V₊`, `V₋` of the two
downward, respectively upward, vertical slits at `0` and `1`; each is contractible by pushing
vertically into a half-plane, and their overlap is the three strips `Re z < 0`, `0 < Re z < 1`,
`1 < Re z`.  A punctured disc in the plane is covered by the two slit discs, whose overlap is the
two half-discs.

## Main definitions

* `TopCat.Sheaf.Parabolic.TwoOpenParabolicGeometry`, `TwoOpenParabolicCoefficients`,
  `TwoOpenParabolicData`.
* `TopCat.Sheaf.Parabolic.TwoOpenParabolicData.coefficientEquiv`: transport of the coefficient
  coordinates along an equivariant additive equivalence.
* `TopCat.Sheaf.Parabolic.slitPiece`, `slitComponent`, `radialSector`, `radialSectorOverlap`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ContinuousMap
open TopCat.Sheaf.OpenRestriction
universe u

namespace TopCat.Sheaf.Parabolic

/-! ### Sections and the coefficient package -/

/-- The sections of a sheaf of abelian groups over an open. -/
abbrev Sections {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (V : Opens X) := F.obj.obj (op V)

/-- Restriction of sections to a smaller open. -/
def sectionRestrict {X : TopCat.{0}} (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    {V W : Opens X} (h : W ≤ V) : Sections F V →+ Sections F W :=
  (F.obj.map (homOfLE h).op).hom

/-- Endpoints of the three ordered peripheral edges: 2→0, 0→1, 1→2. -/
def peripheralEdge (i : Fin 3) : Fin 2 → Fin 3 :=
  ![![2, 0], ![0, 1], ![1, 2]] i

/-- The geometric part of two-open parabolic data on `U = X \ {p₀, p₁, p₂}`: the two covering
pieces, the three overlap components, the punctures with their chart discs and cofinal small
discs, and the two sectors of each small punctured disc with their two overlap pieces. -/
structure TwoOpenParabolicGeometry {X : TopCat.{0}} (U : Opens X) where
  piece : Fin 2 → Opens U
  cover : piece 0 ⊔ piece 1 = ⊤
  contractible : ∀ s, ContractibleSpace (piece s)
  locallyContractible : ∀ s, LocallyContractibleSpace (piece s)
  metrizable : ∀ s, MetrizableSpace (piece s)
  connected : ∀ s, ConnectedSpace (piece s)
  overlap : Fin 3 → Opens U
  overlap_le : ∀ k s, overlap k ≤ piece s
  overlap_cover : (⨆ k, overlap k) = piece 0 ⊓ piece 1
  overlap_disjoint : Pairwise (fun k l => Disjoint (overlap k) (overlap l))
  overlap_connected : ∀ k, ConnectedSpace (overlap k)
  points : Fin 3 → X
  points_injective : Function.Injective points
  complement : ∀ x : X, x ∉ U ↔ ∃ i, x = points i
  disc : Fin 3 → Opens X
  point_mem : ∀ i, points i ∈ disc i
  disc_disjoint : Pairwise (fun i j => Disjoint (disc i) (disc j))
  chart : ∀ i, disc i ≃ₜ (Fin 2 → ℝ)
  chart_point : ∀ i, chart i ⟨points i, point_mem i⟩ = 0
  smallDisc : Fin 3 → ℕ → Opens X
  smallDisc_le : ∀ i n, smallDisc i n ≤ disc i
  smallDisc_mem : ∀ i n, points i ∈ smallDisc i n
  smallDisc_antitone : ∀ i, Antitone (smallDisc i)
  smallDisc_chart : ∀ i n (x : disc i),
    x.val ∈ smallDisc i n ↔ ‖chart i x‖ < 1 / ((n : ℝ) + 1)
  smallDisc_cofinal : ∀ i (V : Opens X), points i ∈ V → ∃ n, smallDisc i n ≤ V
  sector : Fin 3 → ℕ → Fin 2 → Opens U
  sector_le_piece : ∀ i n s, sector i n s ≤ piece s
  sector_cover : ∀ i n,
    sector i n 0 ⊔ sector i n 1 = puncturedDiscOpen U (smallDisc i n)
  sector_connected : ∀ i n s, ConnectedSpace (sector i n s)
  sector_antitone : ∀ i s, Antitone (fun n => sector i n s)
  sectorOverlap : Fin 3 → ℕ → Fin 2 → Opens U
  sectorOverlap_le_sector : ∀ i n e s, sectorOverlap i n e ≤ sector i n s
  sectorOverlap_le_overlap : ∀ i n e, sectorOverlap i n e ≤ overlap (peripheralEdge i e)
  sectorOverlap_cover : ∀ i n,
    sectorOverlap i n 0 ⊔ sectorOverlap i n 1 = sector i n 0 ⊓ sector i n 1
  sectorOverlap_disjoint : ∀ i n, Disjoint (sectorOverlap i n 0) (sectorOverlap i n 1)
  sectorOverlap_connected : ∀ i n e, ConnectedSpace (sectorOverlap i n e)
  sectorOverlap_antitone : ∀ i e, Antitone (fun n => sectorOverlap i n e)

/-- The three transitions `1, A = S₁, B = S₁ S₂` from the second coordinate to the first. -/
def transition {M : Type} [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) (k : Fin 3) : M ≃+ M :=
  (![1, ρ (AddEquiv.Parabolic.punctureLoop 1),
      ρ (AddEquiv.Parabolic.punctureLoop 1 * AddEquiv.Parabolic.punctureLoop 2)] k).toAdd

/-- The section over `V` corresponding to the constant section `m` under a trivialization of
the restriction of `L` to `V`. -/
def constantSection {Y : TopCat.{0}} {L : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {M : Type} [AddCommGroup M] (V : Opens Y)
    (ε : (restriction V).obj L ≅ TopCat.ConstantSheaf.sheaf (TopCat.of V) (AddCommGrpCat.of M))
    (m : M) : Sections L V :=
  restrictionGlobalEquiv V L (ε.inv.hom.app (op ⊤)
    ((TopCat.ConstantSheaf.unit (TopCat.of V) (AddCommGrpCat.of M)).app (op ⊤) m))

/-- The coefficient part of two-open parabolic data: trivializations of `L` on the two pieces,
the induced additive coordinates of sections over connected subopens, normalized by the constant
sections and commuting with restriction, and the transitions `1, A, B` on the three overlap
components. -/
structure TwoOpenParabolicCoefficients {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (G : TwoOpenParabolicGeometry U) where
  trivialization : ∀ s, (restriction (G.piece s)).obj L ≅
    TopCat.ConstantSheaf.sheaf (TopCat.of (G.piece s)) (AddCommGrpCat.of M)
  coordinate : ∀ s (V : Opens U), V ≤ G.piece s → ConnectedSpace V → Sections L V ≃+ M
  coordinate_constant : ∀ s m,
    coordinate s (G.piece s) le_rfl (G.connected s) (constantSection (L := L) (G.piece s) (trivialization s) m) = m
  coordinate_restrict : ∀ s (V W : Opens U) (hV : V ≤ G.piece s) (hWV : W ≤ V)
    (hC : ConnectedSpace V) (hD : ConnectedSpace W) (t : Sections L V),
    coordinate s W (hWV.trans hV) hD (sectionRestrict L hWV t) = coordinate s V hV hC t
  transition_eq : ∀ k (t : Sections L (G.overlap k)),
    coordinate 0 (G.overlap k) (G.overlap_le k 0) (G.overlap_connected k) t =
      transition ρ k (coordinate 1 (G.overlap k) (G.overlap_le k 1) (G.overlap_connected k) t)

/-- Two-open parabolic data for an abelian sheaf `L` on `U` and an action `ρ` of `F(a₁, a₂)`. -/
structure TwoOpenParabolicData {X : TopCat.{0}} (U : Opens X)
    {M : Type} [AddCommGroup M]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) where
  geometry : TwoOpenParabolicGeometry U
  coefficients : TwoOpenParabolicCoefficients U L ρ geometry

/-- The action conjugated by an additive equivalence `e : M ≃+ N`. -/
def coordinateAction {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : M ≃+ N) (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M)) :
    FreeGroup (Fin 2) →* Multiplicative (N ≃+ N) where
  toFun g := Multiplicative.ofAdd (e.symm.trans ((ρ g).toAdd.trans e))
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [map_mul]

/-- The constant section of a coefficient homomorphism's image is the image of the constant
section. -/
private theorem constantSheaf_map_unit {Y : TopCat.{0}} {A B : AddCommGrpCat.{0}} (f : A ⟶ B)
    (V : Opens Y) (a : A) :
    ((CategoryTheory.constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}).map f).hom.app
        (op V) ((TopCat.ConstantSheaf.unit Y A).app (op V) a) =
      (TopCat.ConstantSheaf.unit Y B).app (op V) (f a) := by
  have h := CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Y)
    ((Functor.const (Opens Y)ᵒᵖ).map f)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) a).symm

/-- Composing a trivialization with a change of fibre `e` changes the constant section of `n`
into the constant section of `e⁻¹ n`. -/
private theorem constantSection_trans {Y : TopCat.{0}} {L : TopCat.Sheaf AddCommGrpCat.{0} Y}
    {M N : Type} [AddCommGroup M] [AddCommGroup N] (V : Opens Y)
    (ε : (restriction V).obj L ≅ TopCat.ConstantSheaf.sheaf (TopCat.of V) (AddCommGrpCat.of M))
    (e : M ≃+ N) (n : N) :
    constantSection (L := L) V (ε ≪≫
      (CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of V))
        AddCommGrpCat.{0}).mapIso
        (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of M) (Y := AddCommGrpCat.of N) e)) n =
      constantSection (L := L) V ε (e.symm n) := by
  unfold constantSection
  congr 1
  change ε.inv.hom.app (op ⊤) (((CategoryTheory.constantSheaf
      (Opens.grothendieckTopology (TopCat.of V)) AddCommGrpCat.{0}).map
        (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of M) (Y := AddCommGrpCat.of N) e).inv).hom.app
          (op ⊤) _) = _
  rw [constantSheaf_map_unit]
  rfl

/-- Transport of two-open parabolic data along an equivariant additive equivalence `e : M ≃+ N`:
the geometry is kept and every coordinate is composed with `e`. -/
def TwoOpenParabolicData.coefficientEquiv {X : TopCat.{0}} (U : Opens X)
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U))
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (σ : FreeGroup (Fin 2) →* Multiplicative (N ≃+ N))
    (e : M ≃+ N) (he : ∀ g m, e ((ρ g).toAdd m) = (σ g).toAdd (e m))
    (D : TwoOpenParabolicData U L ρ) : TwoOpenParabolicData U L σ where
  geometry := D.geometry
  coefficients :=
    { trivialization := fun s => D.coefficients.trivialization s ≪≫
        (CategoryTheory.constantSheaf (Opens.grothendieckTopology (TopCat.of (D.geometry.piece s)))
          AddCommGrpCat.{0}).mapIso
            (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of M) (Y := AddCommGrpCat.of N) e)
      coordinate := fun s V hV hC => (D.coefficients.coordinate s V hV hC).trans e
      coordinate_constant := fun s n => by
        change e (D.coefficients.coordinate s _ le_rfl (D.geometry.connected s)
          (constantSection (L := L) _ (D.coefficients.trivialization s ≪≫ _) n)) = n
        rw [constantSection_trans, D.coefficients.coordinate_constant, AddEquiv.apply_symm_apply]
      coordinate_restrict := fun s V W hV hWV hC hD t => by
        change e (D.coefficients.coordinate s W _ hD _) = e (D.coefficients.coordinate s V hV hC t)
        rw [D.coefficients.coordinate_restrict s V W hV hWV hC hD t]
      transition_eq := fun k t => by
        change e (D.coefficients.coordinate 0 _ _ _ t) =
          transition σ k (e (D.coefficients.coordinate 1 _ _ _ t))
        rw [D.coefficients.transition_eq k t]
        generalize D.coefficients.coordinate 1 _ _ _ t = m
        match k with
        | 0 => simp [transition]
        | 1 => exact he _ m
        | 2 => exact he _ m }

/-- The coordinates of a section over a sector and of its restriction to an overlap piece agree. -/
theorem TwoOpenParabolicData.sector_gauge {X : TopCat.{0}} (U : Opens X) {M : Type}
    [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (i : Fin 3) (n : ℕ) (e s : Fin 2) (t : Sections L (D.geometry.sector i n s)) :
    D.coefficients.coordinate s (D.geometry.sectorOverlap i n e)
      ((D.geometry.sectorOverlap_le_sector i n e s).trans (D.geometry.sector_le_piece i n s))
      (D.geometry.sectorOverlap_connected i n e)
      (sectionRestrict L (D.geometry.sectorOverlap_le_sector i n e s) t) =
    D.coefficients.coordinate s (D.geometry.sector i n s)
      (D.geometry.sector_le_piece i n s) (D.geometry.sector_connected i n s) t :=
  D.coefficients.coordinate_restrict s _ _ _ _ _ _ t

/-- The coordinates of a section over a sector and of its restriction to a smaller sector agree. -/
theorem TwoOpenParabolicData.sector_shrink {X : TopCat.{0}} (U : Opens X) {M : Type}
    [AddCommGroup M]
    (ρ : FreeGroup (Fin 2) →* Multiplicative (M ≃+ M))
    (L : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of U)) (D : TwoOpenParabolicData U L ρ)
    (i : Fin 3) (n m : ℕ) (h : n ≤ m) (s : Fin 2) (t : Sections L (D.geometry.sector i n s)) :
    D.coefficients.coordinate s (D.geometry.sector i m s)
      (D.geometry.sector_le_piece i m s) (D.geometry.sector_connected i m s)
      (sectionRestrict L (D.geometry.sector_antitone i s h) t) =
    D.coefficients.coordinate s (D.geometry.sector i n s)
      (D.geometry.sector_le_piece i n s) (D.geometry.sector_connected i n s) t :=
  D.coefficients.coordinate_restrict s _ _ _ _ _ _ t

/-! ### The two-slit cover of the twice-punctured plane -/

/-- The twice-punctured plane `ℂ \ {0, 1}`. -/
abbrev TwicePuncturedPlane := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

/-- The two slit pieces: the complements of the downward (`s = 0`), respectively upward
(`s = 1`), vertical slits at `0` and `1`. -/
def slitPiece (s : Fin 2) : Opens TwicePuncturedPlane :=
  if s = 0 then
    ⟨{z | 0 < z.val.im ∨ (z.val.re ≠ 0 ∧ z.val.re ≠ 1)}, by
      exact (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).union
        ((isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
          (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const))⟩
  else
    ⟨{z | z.val.im < 0 ∨ (z.val.re ≠ 0 ∧ z.val.re ≠ 1)}, by
      exact (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const).union
        ((isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const).inter
          (isOpen_ne_fun (Complex.continuous_re.comp continuous_subtype_val) continuous_const))⟩

/-- The three strips `Re z < 0`, `0 < Re z < 1`, `1 < Re z` forming the overlap of the slit
pieces. -/
def slitComponent (k : Fin 3) : Opens TwicePuncturedPlane :=
  if k = 0 then
    ⟨{z | z.val.re < 0}, isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const⟩
  else if k = 1 then
    ⟨{z | 0 < z.val.re ∧ z.val.re < 1},
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
        (isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const)⟩
  else
    ⟨{z | 1 < z.val.re}, isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)⟩

/-- Membership in the first slit piece. -/
private theorem mem_slitPiece_zero (z : TwicePuncturedPlane) :
    z ∈ slitPiece 0 ↔ 0 < z.val.im ∨ (z.val.re ≠ 0 ∧ z.val.re ≠ 1) := Iff.rfl

/-- Membership in the second slit piece. -/
private theorem mem_slitPiece_one (z : TwicePuncturedPlane) :
    z ∈ slitPiece 1 ↔ z.val.im < 0 ∨ (z.val.re ≠ 0 ∧ z.val.re ≠ 1) := Iff.rfl

/-- The two slit pieces cover the twice-punctured plane. -/
theorem slitPiece_cover : slitPiece 0 ⊔ slitPiece 1 = ⊤ := by
  ext z
  simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, mem_slitPiece_zero,
    mem_slitPiece_one, Opens.coe_top, Set.mem_univ, iff_true]
  rcases lt_trichotomy z.val.im 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · refine Or.inl (Or.inr ⟨fun h0 => z.property.1 ?_, fun h1 => z.property.2 ?_⟩)
    · exact Complex.ext h0 h
    · exact Complex.ext h1 h
  · exact Or.inl (Or.inl h)

/-- A subset of `ℂ` closed under moving in the direction `ε i` (`ε = ±1`) and containing the
half-plane `ε Im z > 0` is contractible: push vertically into the half-plane, then contract it
to `ε i`. -/
private theorem contractibleSpace_of_vertical (s : Set ℂ) (ε : ℝ) (hε : ε * ε = 1)
    (hup : ∀ z ∈ s, ∀ τ : ℝ, 0 ≤ τ → z + τ * (ε * Complex.I) ∈ s)
    (hH : ∀ z : ℂ, 0 < ε * z.im → z ∈ s) : ContractibleSpace s := by
  have hεI : ε * Complex.I ∈ s := hH _ (by simp [hε])
  rw [contractible_iff_id_nullhomotopic]
  have hpush_mem : ∀ z : s, z.1 + (|z.1.im| + 1 : ℝ) * (ε * Complex.I) ∈ s :=
    fun z => hup z.1 z.2 _ (by positivity)
  let push : C(s, s) := ⟨fun z => ⟨z.1 + (|z.1.im| + 1 : ℝ) * (ε * Complex.I), hpush_mem z⟩,
    by fun_prop⟩
  have habs : ∀ x : ℝ, -(ε * x) ≤ |x| := fun x => by
    have : |ε * x| = |x| := by
      rw [abs_mul]
      have : |ε| = 1 := by
        have h2 : |ε| * |ε| = 1 := by rw [← abs_mul, hε, abs_one]
        nlinarith [abs_nonneg ε]
      rw [this, one_mul]
    linarith [neg_abs_le (ε * x)]
  have hpush_im : ∀ z : s, 1 ≤ ε * (push z).1.im := fun z => by
    simp only [push, ContinuousMap.coe_mk, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_zero, mul_one, zero_mul, add_zero]
    have := habs z.1.im
    nlinarith [abs_nonneg z.1.im]
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id s) push :=
    { toFun := fun p => ⟨p.2.1 + ((p.1 : ℝ) * (|p.2.1.im| + 1) : ℝ) * (ε * Complex.I),
        hup p.2.1 p.2.2 _ (mul_nonneg p.1.2.1 (by positivity))⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by ext; simp
      map_one_left := fun z => by ext; simp [push] }
  let H₂ : ContinuousMap.Homotopy push (ContinuousMap.const s ⟨ε * Complex.I, hεI⟩) :=
    { toFun := fun p => ⟨(1 - (p.1 : ℝ) : ℝ) * (push p.2).1 + (p.1 : ℝ) * (ε * Complex.I), hH _ (by
        have h1 := hpush_im p.2
        have ht0 := p.1.2.1
        have ht1 := p.1.2.2
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_im, Complex.I_re, zero_mul, add_zero, mul_one, mul_zero] at h1 ⊢
        nlinarith)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by ext; simp
      map_one_left := fun z => by ext; simp }
  exact ⟨⟨ε * Complex.I, hεI⟩, ⟨H₁.trans H₂⟩⟩

/-- An open of the twice-punctured plane described by a subset `S ⊆ ℂ \ {0, 1}` is homeomorphic
to `S`. -/
private def openHomeomorph (S : Set ℂ) (hS : ∀ w ∈ S, w ≠ 0 ∧ w ≠ 1) (V : Opens TwicePuncturedPlane)
    (hV : ∀ z : TwicePuncturedPlane, z ∈ V ↔ z.1 ∈ S) : V ≃ₜ S where
  toFun z := ⟨z.1.1, (hV z.1).1 z.2⟩
  invFun w := ⟨⟨w.1, hS w.1 w.2⟩, (hV _).2 w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The slit set `ε Im w > 0 or (Re w ≠ 0 and Re w ≠ 1)` avoids `0` and `1`. -/
private theorem slitSet_ne (ε : ℝ) (w : ℂ) (hw : 0 < ε * w.im ∨ (w.re ≠ 0 ∧ w.re ≠ 1)) :
    w ≠ 0 ∧ w ≠ 1 := by
  rcases hw with hw | hw
  · exact ⟨fun h => by simp [h] at hw, fun h => by simp [h] at hw⟩
  · exact ⟨fun h => hw.1 (by simp [h]), fun h => hw.2 (by simp [h])⟩

/-- Each slit piece is contractible. -/
theorem slitPiece_contractible : ∀ s, ContractibleSpace (slitPiece s) := by
  intro s
  let ε : ℝ := if s = 0 then 1 else -1
  have hε : ε * ε = 1 := by by_cases h : s = 0 <;> simp [ε, h]
  let S : Set ℂ := {w | 0 < ε * w.im ∨ (w.re ≠ 0 ∧ w.re ≠ 1)}
  have hV : ∀ z : TwicePuncturedPlane, z ∈ slitPiece s ↔ z.1 ∈ S := by
    intro z
    fin_cases s
    · simp [S, ε, mem_slitPiece_zero]
    · simp only [S, ε, Fin.mk_one, one_ne_zero, if_false, Set.mem_ofPred_eq, mem_slitPiece_one]
      constructor <;> rintro (h | h) <;> first | (left; linarith) | exact Or.inr h
  rw [(openHomeomorph S (fun w hw => slitSet_ne ε w hw) _ hV).contractibleSpace_iff]
  apply contractibleSpace_of_vertical S ε hε
  · intro z hz τ hτ
    rcases hz with hz | hz
    · left
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_mul, add_zero]
      nlinarith
    · right
      simpa [Complex.add_re] using hz
  · exact fun z hz => Or.inl hz

/-- The twice-punctured plane is an open subset of `ℂ`. -/
private theorem isOpen_twicePuncturedPlane : IsOpen {z : ℂ | z ≠ 0 ∧ z ≠ 1} :=
  isOpen_ne.inter isOpen_ne

/-- Each slit piece is locally contractible. -/
theorem slitPiece_locallyContractible : ∀ s, LocallyContractibleSpace (slitPiece s) := by
  intro s
  have : StronglyLocallyContractibleSpace ℂ := normedSpaceStronglyLocallyContractible ℂ
  have h : Topology.IsOpenEmbedding (fun z : slitPiece s => z.1.1) :=
    isOpen_twicePuncturedPlane.isOpenEmbedding_subtypeVal.comp
      (slitPiece s).isOpen.isOpenEmbedding_subtypeVal
  have := h.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

/-- Each slit piece is metrizable. -/
theorem slitPiece_metrizable : ∀ s, MetrizableSpace (slitPiece s) := fun _ => inferInstance

/-- The strip described by the `k`-th overlap component. -/
private def stripSet (k : Fin 3) : Set ℂ :=
  if k = 0 then {w | w.re < 0} else if k = 1 then {w | 0 < w.re ∧ w.re < 1} else {w | 1 < w.re}

/-- Membership in an overlap component is membership of the point in its strip. -/
private theorem mem_slitComponent (k : Fin 3) (z : TwicePuncturedPlane) :
    z ∈ slitComponent k ↔ z.1 ∈ stripSet k := by
  fin_cases k <;> rfl

/-- Each overlap strip is convex. -/
private theorem stripSet_convex (k : Fin 3) : Convex ℝ (stripSet k) := by
  fin_cases k
  · exact convex_halfSpace_lt Complex.reLm.isLinear 0
  · exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1)
  · exact convex_halfSpace_gt Complex.reLm.isLinear 1

/-- Points of an overlap strip have real part different from `0` and `1`. -/
private theorem stripSet_re (k : Fin 3) (w : ℂ) (hw : w ∈ stripSet k) : w.re ≠ 0 ∧ w.re ≠ 1 := by
  fin_cases k
  · have h : w.re < 0 := hw
    constructor <;> intro h' <;> linarith
  · have h : 0 < w.re ∧ w.re < 1 := hw
    constructor <;> intro h' <;> linarith [h.1, h.2]
  · have h : 1 < w.re := hw
    constructor <;> intro h' <;> linarith

/-- Each overlap strip avoids `0` and `1`. -/
private theorem stripSet_ne (k : Fin 3) (w : ℂ) (hw : w ∈ stripSet k) : w ≠ 0 ∧ w ≠ 1 := by
  have hre := stripSet_re k w hw
  exact ⟨fun h => hre.1 (by simp [h]), fun h => hre.2 (by simp [h])⟩

/-- Each overlap strip is nonempty. -/
private theorem stripSet_nonempty (k : Fin 3) : (stripSet k).Nonempty := by
  fin_cases k
  · exact ⟨-1, by simp [stripSet]⟩
  · exact ⟨1 / 2, by norm_num [stripSet]⟩
  · exact ⟨2, by norm_num [stripSet]⟩

/-- Each overlap component is connected. -/
theorem slitComponent_connected : ∀ k, ConnectedSpace (slitComponent k) := by
  intro k
  have hS : ConnectedSpace (stripSet k) :=
    isConnected_iff_connectedSpace.mp
      ((stripSet_convex k).isConnected (stripSet_nonempty k))
  exact (openHomeomorph (stripSet k) (stripSet_ne k) _ (mem_slitComponent k)).symm.surjective
    |>.connectedSpace (openHomeomorph _ _ _ _).symm.continuous

/-- The overlap components are pairwise disjoint. -/
theorem slitComponent_disjoint :
    Pairwise (fun k l => Disjoint (slitComponent k) (slitComponent l)) := by
  intro k l hkl
  rw [disjoint_iff]
  ext z
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_slitComponent,
    Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
  intro hk hl
  fin_cases k <;> fin_cases l <;> simp_all [stripSet] <;> linarith

/-- The overlap of the two slit pieces is the union of the three strips. -/
theorem slitComponent_cover : (⨆ k, slitComponent k) = slitPiece 0 ⊓ slitPiece 1 := by
  ext z
  simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, mem_slitComponent, Opens.coe_inf,
    Set.mem_inter_iff, mem_slitPiece_zero, mem_slitPiece_one]
  constructor
  · rintro ⟨k, hk⟩
    have hre := stripSet_re k z.1 hk
    exact ⟨Or.inr hre, Or.inr hre⟩
  · rintro ⟨h0, h1⟩
    have hre : z.1.re ≠ 0 ∧ z.1.re ≠ 1 := by
      rcases h0 with h0 | h0
      · rcases h1 with h1 | h1
        · exact absurd h1 (by linarith)
        · exact h1
      · exact h0
    rcases lt_trichotomy z.1.re 0 with h | h | h
    · exact ⟨0, by simp [stripSet, h]⟩
    · exact absurd h hre.1
    · rcases lt_trichotomy z.1.re 1 with h' | h' | h'
      · exact ⟨1, by simp [stripSet, h, h']⟩
      · exact absurd h' hre.2
      · exact ⟨2, by simp [stripSet, h', show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]⟩

/-! ### Two sectors of a punctured disc in the plane -/

/-- The two slit discs of radius `r`: the disc minus the ray `x₁ = 0, x₀ ≤ 0` (`s = 0`),
respectively minus the ray `x₁ = 0, x₀ ≥ 0` (`s = 1`). -/
def radialSector (r : ℝ) (s : Fin 2) : Opens (Fin 2 → ℝ) :=
  if s = 0 then
    ⟨{x | ‖x‖ < r ∧ (0 < x 0 ∨ x 1 ≠ 0)},
      (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 0)).union
          (isOpen_ne_fun (continuous_apply 1) continuous_const))⟩
  else
    ⟨{x | ‖x‖ < r ∧ (x 0 < 0 ∨ x 1 ≠ 0)},
      (isOpen_lt continuous_norm continuous_const).inter
        ((isOpen_lt (continuous_apply 0) continuous_const).union
          (isOpen_ne_fun (continuous_apply 1) continuous_const))⟩

/-- The two half-discs `x₁ < 0` (`e = 0`) and `x₁ > 0` (`e = 1`) of radius `r`. -/
def radialSectorOverlap (r : ℝ) (e : Fin 2) : Opens (Fin 2 → ℝ) :=
  if e = 0 then
    ⟨{x | ‖x‖ < r ∧ x 1 < 0},
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_apply 1) continuous_const)⟩
  else
    ⟨{x | ‖x‖ < r ∧ 0 < x 1},
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_apply 1))⟩

/-- Membership in the first slit disc. -/
private theorem mem_radialSector_zero (r : ℝ) (x : Fin 2 → ℝ) :
    x ∈ radialSector r 0 ↔ ‖x‖ < r ∧ (0 < x 0 ∨ x 1 ≠ 0) := Iff.rfl

/-- Membership in the second slit disc. -/
private theorem mem_radialSector_one (r : ℝ) (x : Fin 2 → ℝ) :
    x ∈ radialSector r 1 ↔ ‖x‖ < r ∧ (x 0 < 0 ∨ x 1 ≠ 0) := Iff.rfl

/-- Membership in the lower half-disc. -/
private theorem mem_radialSectorOverlap_zero (r : ℝ) (x : Fin 2 → ℝ) :
    x ∈ radialSectorOverlap r 0 ↔ ‖x‖ < r ∧ x 1 < 0 := Iff.rfl

/-- Membership in the upper half-disc. -/
private theorem mem_radialSectorOverlap_one (r : ℝ) (x : Fin 2 → ℝ) :
    x ∈ radialSectorOverlap r 1 ↔ ‖x‖ < r ∧ 0 < x 1 := Iff.rfl

/-- The two slit discs cover the punctured disc. -/
theorem radialSector_cover (r : ℝ) :
    (radialSector r 0 : Set (Fin 2 → ℝ)) ∪ radialSector r 1 = {x | ‖x‖ < r ∧ x ≠ 0} := by
  ext x
  simp only [Set.mem_union, SetLike.mem_coe, mem_radialSector_zero, mem_radialSector_one,
    Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩) <;> refine ⟨hr, fun hx => ?_⟩ <;> subst hx <;> simp at h
  · rintro ⟨hr, hx⟩
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 => hx (funext fun i => by fin_cases i <;> simp [h0, h1])
      rcases lt_or_gt_of_ne h0 with h | h
      · exact Or.inr ⟨hr, Or.inl h⟩
      · exact Or.inl ⟨hr, Or.inl h⟩
    · exact Or.inl ⟨hr, Or.inr h1⟩

/-- A slit disc is star-shaped about the point `(±r/2, 0)`. -/
private theorem radialSector_starConvex (r : ℝ) (hr : 0 < r) (s : Fin 2) :
    StarConvex ℝ (if s = 0 then ![r / 2, 0] else ![-(r / 2), 0])
      (radialSector r s : Set (Fin 2 → ℝ)) := by
  have hball : ∀ x : Fin 2 → ℝ, ‖x‖ < r ↔ x ∈ Metric.ball (0 : Fin 2 → ℝ) r := fun x => by
    rw [mem_ball_zero_iff]
  have hc : ∀ c : ℝ, |c| = r / 2 → ‖(![c, 0] : Fin 2 → ℝ)‖ < r := fun c hcabs => by
    rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs, hcabs]; linarith
    · simp [hr]
  intro y hy a b ha hb hab
  fin_cases s
  · simp only [Fin.zero_eta, Fin.isValue, if_true, SetLike.mem_coe, mem_radialSector_zero] at hy ⊢
    refine ⟨(hball _).2 ((convex_ball (0 : Fin 2 → ℝ) r) ((hball _).1
      (hc (r / 2) (abs_of_pos (by linarith)))) ((hball _).1 hy.1) ha hb hab), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add]
    rcases hy.2 with h | h
    · left
      rcases eq_or_lt_of_le ha with ha' | ha'
      · subst ha'; simp only [zero_add] at hab; subst hab; simp [h]
      · nlinarith
    · by_cases hb0 : b = 0
      · subst hb0; simp only [add_zero] at hab; subst hab; left; simp; linarith
      · right; exact mul_ne_zero hb0 h
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false, SetLike.mem_coe,
      mem_radialSector_one] at hy ⊢
    refine ⟨(hball _).2 ((convex_ball (0 : Fin 2 → ℝ) r) ((hball _).1
      (hc (-(r / 2)) (by rw [abs_neg]; exact abs_of_pos (by linarith)))) ((hball _).1 hy.1)
        ha hb hab), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add]
    rcases hy.2 with h | h
    · left
      rcases eq_or_lt_of_le ha with ha' | ha'
      · subst ha'; simp only [zero_add] at hab; subst hab; simp [h]
      · nlinarith
    · by_cases hb0 : b = 0
      · subst hb0; simp only [add_zero] at hab; subst hab; left; simp; linarith
      · right; exact mul_ne_zero hb0 h

/-- A slit disc of positive radius is connected. -/
theorem radialSector_connected (r : ℝ) (hr : 0 < r) (s : Fin 2) :
    ConnectedSpace (radialSector r s) := by
  have hmem : (if s = 0 then ![r / 2, 0] else ![-(r / 2), 0]) ∈
      (radialSector r s : Set (Fin 2 → ℝ)) := by
    have hn : ∀ c : ℝ, |c| = r / 2 → ‖(![c, 0] : Fin 2 → ℝ)‖ < r := fun c hcabs => by
      rw [pi_norm_lt_iff hr]
      intro i
      fin_cases i
      · simp [Real.norm_eq_abs, hcabs]; linarith
      · simp [hr]
    fin_cases s
    · exact ⟨hn _ (abs_of_pos (by linarith)), Or.inl (by simp; linarith)⟩
    · exact ⟨hn _ (by rw [abs_neg]; exact abs_of_pos (by linarith)), Or.inl (by simp; linarith)⟩
  exact isConnected_iff_connectedSpace.mp
    ((radialSector_starConvex r hr s).isPathConnected hmem).isConnected

/-- Slit discs increase with the radius. -/
theorem radialSector_mono {r t : ℝ} (h : r ≤ t) (s : Fin 2) :
    radialSector r s ≤ radialSector t s := by
  intro x hx
  fin_cases s
  · exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  · exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

/-- The overlap of the two slit discs is the union of the two half-discs. -/
theorem radialSectorOverlap_cover (r : ℝ) :
    radialSectorOverlap r 0 ⊔ radialSectorOverlap r 1 = radialSector r 0 ⊓ radialSector r 1 := by
  ext x
  simp only [Opens.coe_sup, Opens.coe_inf, Set.mem_union, Set.mem_inter_iff, SetLike.mem_coe,
    mem_radialSectorOverlap_zero, mem_radialSectorOverlap_one, mem_radialSector_zero,
    mem_radialSector_one]
  constructor
  · rintro (⟨hr, h⟩ | ⟨hr, h⟩)
    · exact ⟨⟨hr, Or.inr h.ne⟩, ⟨hr, Or.inr h.ne⟩⟩
    · exact ⟨⟨hr, Or.inr h.ne'⟩, ⟨hr, Or.inr h.ne'⟩⟩
  · rintro ⟨⟨hr, h0⟩, ⟨_, h1⟩⟩
    have hx1 : x 1 ≠ 0 := by
      rcases h0 with h0 | h0
      · rcases h1 with h1 | h1
        · exact absurd h1 (by linarith)
        · exact h1
      · exact h0
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr ⟨hr, h⟩

/-- A half-disc of positive radius is connected. -/
theorem radialSectorOverlap_connected (r : ℝ) (hr : 0 < r) (e : Fin 2) :
    ConnectedSpace (radialSectorOverlap r e) := by
  have hlin : IsLinearMap ℝ (fun x : Fin 2 → ℝ => x 1) := (LinearMap.proj (R := ℝ) 1).isLinear
  have hn : ∀ c : ℝ, |c| = r / 2 → ‖(![0, c] : Fin 2 → ℝ)‖ < r := fun c hcabs => by
    rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · simp [hr]
    · simp [Real.norm_eq_abs, hcabs]; linarith
  have hconv : Convex ℝ (radialSectorOverlap r e : Set (Fin 2 → ℝ)) := by
    have hball : Convex ℝ {x : Fin 2 → ℝ | ‖x‖ < r} := by
      simpa [Metric.ball, dist_zero_right] using convex_ball (0 : Fin 2 → ℝ) r
    fin_cases e
    · exact hball.inter (convex_halfSpace_lt hlin 0)
    · exact hball.inter (convex_halfSpace_gt hlin 0)
  have hne : (radialSectorOverlap r e : Set (Fin 2 → ℝ)).Nonempty := by
    fin_cases e
    · exact ⟨![0, -(r / 2)], hn _ (by rw [abs_neg]; exact abs_of_pos (by linarith)),
        by simp; linarith⟩
    · exact ⟨![0, r / 2], hn _ (abs_of_pos (by linarith)), by simp; linarith⟩
  exact isConnected_iff_connectedSpace.mp (hconv.isConnected hne)

/-- The two half-discs are disjoint. -/
theorem radialSectorOverlap_disjoint (r : ℝ) :
    Disjoint (radialSectorOverlap r 0) (radialSectorOverlap r 1) := by
  rw [disjoint_iff]
  ext x
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_radialSectorOverlap_zero,
    mem_radialSectorOverlap_one, Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 _ h1
  linarith [h0.2]

/-- Half-discs increase with the radius. -/
theorem radialSectorOverlap_mono {r t : ℝ} (h : r ≤ t) (e : Fin 2) :
    radialSectorOverlap r e ≤ radialSectorOverlap t e := by
  intro x hx
  fin_cases e
  · exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩
  · exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

end TopCat.Sheaf.Parabolic
