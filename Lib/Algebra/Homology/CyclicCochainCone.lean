/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Lib.AlgebraicTopology.CellularCohomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory

/-!
# The cone of a cyclic automorphism of a cochain complex

For a `ℤ`-indexed cochain complex `E` of abelian groups and an automorphism `G`, the cone of
`G - 1` has `Eⁿ × Eⁿ⁻¹` in degree `n` and the differential `(a, b) ↦ (d a, (G - 1) a - d b)`. Its
cohomology sits in the exact sequence
`0 → coker (Hⁿ⁻¹(G) - 1) → Hⁿ(cone) → ker (Hⁿ(G) - 1) → 0`,
which splits once lifts of a basis of the invariants are chosen. An `ℕ`-indexed complex is
extended by zero in negative degrees.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open IntegralCellularCohomology

namespace CyclicCochainCone

/-- `ℤ`-indexed cochain complexes of abelian groups. -/
abbrev Complex : Type 1 := CochainComplex AddCommGrpCat.{0} ℤ

/-! ## Extension of an `ℕ`-indexed complex by zero -/

/-- Extension by zero in negative degrees. -/
def extendFunctor : CochainComplex AddCommGrpCat.{0} ℕ ⥤ Complex :=
  ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0}

theorem embeddingUpNat_f_eq (n : ℕ) : ComplexShape.embeddingUpNat.f n = (n : ℤ) := rfl

/-- The components of the extension in nonnegative degrees. -/
def extendComponent (E : CochainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    (extendFunctor.obj E).X n ≅ E.X n :=
  E.extendXIso ComplexShape.embeddingUpNat (embeddingUpNat_f_eq n)

/-- The extension vanishes in negative degrees. -/
theorem extendNegative (E : CochainComplex AddCommGrpCat.{0} ℕ) (n : ℤ) (hn : n < 0) :
    Subsingleton ((extendFunctor.obj E).X n) :=
  AddCommGrpCat.subsingleton_of_isZero (E.isZero_extend_X ComplexShape.embeddingUpNat n
    (fun i h => by rw [embeddingUpNat_f_eq] at h; omega))

/-- The cohomology of the extension in nonnegative degrees. -/
def extendHomology (E : CochainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    E.homology n ≃+ (extendFunctor.obj E).homology n :=
  (E.extendHomologyIso ComplexShape.embeddingUpNat (embeddingUpNat_f_eq n)).symm.addCommGroupIsoToAddEquiv

/-! ## Cycles and classes -/

/-- The cycles in degree `n`. -/
abbrev Cycles (E : Complex) (n : ℤ) : AddSubgroup (E.X n) :=
  (E.sc n).g.hom.ker

theorem mem_cycles_iff (E : Complex) (n : ℤ) (x : E.X n) :
    x ∈ Cycles E n ↔ E.d n (n + 1) x = 0 := by
  change (E.d n ((ComplexShape.up ℤ).next n)) x = 0 ↔ _
  rw [CochainComplex.next]

/-- A cochain with vanishing coboundary as a cycle. -/
def cycleOf (E : Complex) (n : ℤ) (x : E.X n) (hx : E.d n (n+1) x=0) : Cycles E n :=
  ⟨x, (mem_cycles_iff E n x).mpr hx⟩

@[simp] theorem cycleOf_val (E : Complex) (n : ℤ) (x : E.X n) (hx : E.d n (n+1) x=0) :
    (cycleOf E n x hx).val = x :=
  rfl

theorem cycle_d (E : Complex) (n : ℤ) (z : Cycles E n) : E.d n (n + 1) z.val = 0 :=
  (mem_cycles_iff E n z.val).mp z.property

theorem cycle_d' (E : Complex) {n m : ℤ} (h : n + 1 = m) (z : Cycles E n) : E.d n m z.val = 0 := by
  subst h
  exact cycle_d E n z

/-- The class of a cycle. -/
def classOf (E : Complex) (n : ℤ) : Cycles E n →+ E.homology n :=
  ((E.sc n).abCyclesIso.inv ≫ (E.sc n).homologyπ).hom

theorem classOf_apply (E : Complex) (n : ℤ) (z : Cycles E n) :
    classOf E n z = ShortComplex.shortCycleClass (E.sc n) z.val z.property :=
  rfl

theorem classOf_surjective (E : Complex) (n : ℤ) : Function.Surjective (classOf E n) := by
  intro x
  obtain ⟨z, hz, rfl⟩ := ShortComplex.shortCycleClass_surjective (E.sc n) x
  exact ⟨⟨z, hz⟩, rfl⟩

/-- A class vanishes exactly when the cycle is a coboundary. -/
theorem classOf_eq_zero_iff (E : Complex) (n : ℤ) (z : Cycles E n) :
    classOf E n z = 0 ↔ ∃ b : E.X (n - 1), E.d (n - 1) n b = z.val := by
  rw [classOf_apply]
  refine (ShortComplex.shortCycleClass_eq_zero_iff (E.sc n) z.val z.property).trans ?_
  change (∃ b : E.X ((ComplexShape.up ℤ).prev n),
    E.d ((ComplexShape.up ℤ).prev n) n b = z.val) ↔ _
  rw [CochainComplex.prev]

theorem classOf_eq_iff (E : Complex) (n : ℤ) (z w : Cycles E n) :
    classOf E n z = classOf E n w ↔ ∃ b : E.X (n - 1), E.d (n - 1) n b = z.val - w.val := by
  rw [← sub_eq_zero, ← map_sub, classOf_eq_zero_iff]
  rfl

instance boundaries_normal (E : Complex) (n : ℤ) : (AddMonoidHom.range (E.sc n).abToCycles).Normal :=
  AddSubgroup.normal_of_isAddCommutative _

/-- The lift of an additive map on cycles vanishing on coboundaries to cycles modulo
coboundaries. -/
def descendLift (E : Complex) (n : ℤ) {M : Type*} [AddCommGroup M] (f : Cycles E n →+ M)
    (hf : ∀ (b : E.X (n - 1)) (hb : E.d (n - 1) n b ∈ Cycles E n), f ⟨E.d (n - 1) n b, hb⟩ = 0) :
    (Cycles E n ⧸ AddMonoidHom.range (E.sc n).abToCycles) →+ M :=
  QuotientAddGroup.lift (AddMonoidHom.range (E.sc n).abToCycles) f (by
    rintro _ ⟨b, rfl⟩
    refine (AddMonoidHom.mem_ker).mpr ?_
    have hb : E.d (n - 1) n ((E.XIsoOfEq (CochainComplex.prev ℤ n)).hom b) ∈ Cycles E n :=
      (mem_cycles_iff E n _).mpr (by
        rw [← ConcreteCategory.comp_apply, E.d_comp_d]
        rfl)
    have h : (E.sc n).abToCycles b = ⟨E.d (n - 1) n ((E.XIsoOfEq (CochainComplex.prev ℤ n)).hom b), hb⟩ := by
      apply Subtype.ext
      exact (congrArg (fun φ : (E.X ((ComplexShape.up ℤ).prev n) ⟶ E.X n) =>
        (ConcreteCategory.hom φ) b)
        (HomologicalComplex.XIsoOfEq_hom_comp_d E (CochainComplex.prev ℤ n) n)).symm
    rw [h]
    exact hf _ hb)

/-- Descent of an additive map on cycles vanishing on coboundaries. -/
def descend (E : Complex) (n : ℤ) {M : Type*} [AddCommGroup M] (f : Cycles E n →+ M)
    (hf : ∀ (b : E.X (n - 1)) (hb : E.d (n - 1) n b ∈ Cycles E n), f ⟨E.d (n - 1) n b, hb⟩ = 0) :
    E.homology n →+ M :=
  (descendLift E n f hf).comp (E.sc n).abHomologyIso.hom.hom

theorem descend_classOf (E : Complex) (n : ℤ) {M : Type*} [AddCommGroup M] (f : Cycles E n →+ M)
    (hf : ∀ (b : E.X (n - 1)) (hb : E.d (n - 1) n b ∈ Cycles E n), f ⟨E.d (n - 1) n b, hb⟩ = 0)
    (z : Cycles E n) : descend E n f hf (classOf E n z) = f z := by
  change descendLift E n f hf ((E.sc n).abHomologyIso.hom
    (ShortComplex.shortCycleClass (E.sc n) z.val z.property)) = f z
  refine (congrArg (descendLift E n f hf)
    (ShortComplex.shortCycleClass_quotient (E.sc n) z.val z.property)).trans ?_
  rfl

theorem homology_hom_ext (E : Complex) (n : ℤ) {M : Type*} [AddCommGroup M]
    {f g : E.homology n →+ M} (h : ∀ z : Cycles E n, f (classOf E n z) = g (classOf E n z)) :
    f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := classOf_surjective E n x
  exact h z

/-- The image of a cycle under a map of complexes. -/
def mapCycle {E E' : Complex} (φ : E ⟶ E') (n : ℤ) (z : Cycles E n) : Cycles E' n :=
  ⟨φ.f n z.val, by
    rw [mem_cycles_iff, ← ConcreteCategory.comp_apply, φ.comm n (n + 1),
      ConcreteCategory.comp_apply, cycle_d, map_zero]⟩

@[simp] theorem mapCycle_val {E E' : Complex} (φ : E ⟶ E') (n : ℤ) (z : Cycles E n) :
    (mapCycle φ n z).val = φ.f n z.val :=
  rfl

theorem homologyMap_classOf {E E' : Complex} (φ : E ⟶ E') (n : ℤ) (z : Cycles E n) :
    (HomologicalComplex.homologyMap φ n).hom (classOf E n z) = classOf E' n (mapCycle φ n z) := by
  rw [classOf_apply, classOf_apply]
  exact ShortComplex.shortHomologyMap_cycleClass
    ((HomologicalComplex.shortComplexFunctor _ _ n).map φ) _ _ _

/-! ## Transport along equal degrees -/

/-- Transport of cochains along an equality of degrees. -/
def transport (E : Complex) {p q : ℤ} (h : p = q) : E.X p ≃+ E.X q :=
  (E.XIsoOfEq h).addCommGroupIsoToAddEquiv

theorem transport_rfl (E : Complex) (p : ℤ) (x : E.X p) : transport E (rfl : p = p) x = x := by
  change (E.XIsoOfEq rfl).hom x = x
  rw [HomologicalComplex.XIsoOfEq_rfl]
  rfl

theorem transport_eq_cast (E : Complex) {p q : ℤ} (h : p = q) (x : E.X p) :
    transport E h x = cast (by rw [h]) x := by
  subst h
  exact transport_rfl E p x

theorem transport_d (E : Complex) {p q r : ℤ} (h : q = r) (x : E.X p) :
    transport E h (E.d p q x) = E.d p r x := by
  change ((E.XIsoOfEq h).hom) (E.d p q x) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_XIsoOfEq_hom]

theorem d_transport (E : Complex) {p q r : ℤ} (h : p = q) (x : E.X p) :
    E.d q r (transport E h x) = E.d p r x := by
  change E.d q r ((E.XIsoOfEq h).hom x) = _
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.XIsoOfEq_hom_comp_d]

theorem transport_f {E E' : Complex} (φ : E ⟶ E') {p q : ℤ} (h : p = q) (x : E.X p) :
    transport E' h (φ.f p x) = φ.f q (transport E h x) := by
  change (E'.XIsoOfEq h).hom (φ.f p x) = φ.f q ((E.XIsoOfEq h).hom x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    HomologicalComplex.XIsoOfEq_hom_naturality]

/-! ## The cone of `G - 1` -/

/-- The differential of the cone: `(a, b) ↦ (d a, (G - 1) a - d b)`. -/
def coneD (E : Complex) (G : E ≅ E) (i j : ℤ) :
    AddCommGrpCat.of (E.X i × E.X (i - 1)) ⟶ AddCommGrpCat.of (E.X j × E.X (j - 1)) :=
  AddCommGrpCat.ofHom
    { toFun := fun p => (E.d i j p.1,
        (if h : i + 1 = j then transport E (by omega : i = j - 1) ((G.hom.f i) p.1 - p.1) else 0) -
          E.d (i - 1) (j - 1) p.2)
      map_zero' := by
        split_ifs <;> simp
      map_add' := fun p q => by
        ext
        · simp [map_add]
        · split_ifs <;> simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, zero_sub] <;> abel }

theorem coneD_apply (E : Complex) (G : E ≅ E) (i j : ℤ) (p : E.X i × E.X (i - 1)) :
    coneD E G i j p = (E.d i j p.1,
      (if h : i + 1 = j then transport E (by omega : i = j - 1) ((G.hom.f i) p.1 - p.1) else 0) -
        E.d (i - 1) (j - 1) p.2) :=
  rfl

/-- The cone of `G - 1`. -/
def cone (E : Complex) (G : E ≅ E) : Complex where
  X n := AddCommGrpCat.of (E.X n × E.X (n - 1))
  d i j := coneD E G i j
  shape i j hij := by
    have hij' : ¬ i + 1 = j := hij
    ext p
    · change E.d i j p.1 = 0
      rw [E.shape i j hij]
      rfl
    · change (if h : i + 1 = j then transport E (by omega : i = j - 1) ((G.hom.f i) p.1 - p.1)
        else 0) - E.d (i - 1) (j - 1) p.2 = 0
      rw [dif_neg hij', E.shape (i - 1) (j - 1) (fun h => hij' (by change i - 1 + 1 = j - 1 at h; omega))]
      simp
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst hij
    subst hjk
    ext p
    · change E.d (i + 1) (i + 1 + 1) (E.d i (i + 1) p.1) = 0
      rw [← ConcreteCategory.comp_apply, E.d_comp_d]
      rfl
    · change (if h : i + 1 + 1 = i + 1 + 1 then
          transport E (by omega : i + 1 = i + 1 + 1 - 1)
            ((G.hom.f (i + 1)) (E.d i (i + 1) p.1) - E.d i (i + 1) p.1) else 0) -
        E.d (i + 1 - 1) (i + 1 + 1 - 1)
          ((if h : i + 1 = i + 1 then transport E (by omega : i = i + 1 - 1)
            ((G.hom.f i) p.1 - p.1) else 0) - E.d (i - 1) (i + 1 - 1) p.2) = 0
      rw [dif_pos rfl, dif_pos rfl]
      have h1 : E.d (i + 1 - 1) (i + 1 + 1 - 1) (E.d (i - 1) (i + 1 - 1) p.2) = 0 := by
        rw [← ConcreteCategory.comp_apply, E.d_comp_d]
        rfl
      have h2 : (G.hom.f (i + 1)) (E.d i (i + 1) p.1) = E.d i (i + 1) ((G.hom.f i) p.1) := by
        rw [← ConcreteCategory.comp_apply, ← G.hom.comm, ConcreteCategory.comp_apply]
      rw [h2, ← map_sub, transport_d,
        map_sub (ConcreteCategory.hom (E.d (i + 1 - 1) (i + 1 + 1 - 1))), h1, sub_zero,
        d_transport, sub_self]

/-- The components of the cone. -/
def coneComponent (E : Complex) (G : E ≅ E) (n : ℤ) :
    (cone E G).X n ≅ AddCommGrpCat.of (E.X n × E.X (n-1)) :=
  Iso.refl _

theorem cone_d (E : Complex) (G : E ≅ E) (n : ℤ) (a : E.X n) (b : E.X (n-1)) :
    (coneComponent E G (n+1)).hom ((cone E G).d n (n+1) ((coneComponent E G n).inv (a,b))) =
      (E.d n (n+1) a, cast (by congr 2; omega) ((G.hom.f n) a - a - E.d (n-1) n b)) := by
  change coneD E G n (n + 1) (a, b) = _
  rw [coneD_apply, dif_pos rfl]
  dsimp only
  rw [← transport_d E (by omega : n = n + 1 - 1) b, ← map_sub, transport_eq_cast]

/-- The cone differential in adjacent degrees. -/
theorem cone_d_pair (E : Complex) (G : E ≅ E) {i j : ℤ} (h : i + 1 = j) (p : (cone E G).X i) :
    (cone E G).d i j p =
      (E.d i j p.1, transport E (by omega : i = j - 1) ((G.hom.f i) p.1 - p.1 - E.d (i - 1) i p.2)) := by
  show (E.d i j p.1, (if h' : i + 1 = j then transport E (by omega : i = j - 1)
    ((G.hom.f i) p.1 - p.1) else 0) - E.d (i - 1) (j - 1) p.2) = _
  rw [dif_pos h, ← transport_d E (by omega : i = j - 1) p.2, ← map_sub]

/-- The cycle condition of the cone. -/
theorem cone_cycle_iff (E : Complex) (G : E ≅ E) (n : ℤ) (p : (cone E G).X n) :
    p ∈ Cycles (cone E G) n ↔
      E.d n (n + 1) p.1 = 0 ∧ (G.hom.f n) p.1 - p.1 - E.d (n - 1) n p.2 = 0 := by
  rw [mem_cycles_iff, cone_d_pair E G rfl]
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, (transport E _).map_eq_zero_iff.mp (congrArg Prod.snd h)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, map_zero]
    rfl

/-! ## The exact sequence of the cone -/

/-- The coinvariants `coker (Hⁿ(G) - 1)`. -/
abbrev coinvariants (E : Complex) (G : E ≅ E) (n : ℤ) : Type :=
  (E.homology n) ⧸ (HomologicalComplex.homologyMap G.hom n - 𝟙 (E.homology n)).hom.range

/-- The invariants `ker (Hⁿ(G) - 1)`. -/
abbrev invariants (E : Complex) (G : E ≅ E) (n : ℤ) : AddSubgroup (E.homology n) :=
  (HomologicalComplex.homologyMap G.hom n - 𝟙 (E.homology n)).hom.ker

theorem homologyMap_sub_id_apply (E : Complex) (G : E ≅ E) (n : ℤ) (x : E.homology n) :
    (HomologicalComplex.homologyMap G.hom n - 𝟙 (E.homology n)).hom x =
      (HomologicalComplex.homologyMap G.hom n).hom x - x := by
  rw [AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply]
  rfl

theorem homologyMap_sub_id_classOf (E : Complex) (G : E ≅ E) (n : ℤ) (z : Cycles E n) :
    (HomologicalComplex.homologyMap G.hom n - 𝟙 (E.homology n)).hom (classOf E n z) =
      classOf E n (mapCycle G.hom n z - z) := by
  rw [homologyMap_sub_id_apply, homologyMap_classOf, map_sub]

/-- The cycle `(0, b)` of the cone attached to a cycle `b` of `E`. -/
def includedCycle (E : Complex) (G : E ≅ E) (n : ℤ) (b : Cycles E (n-1)) : Cycles (cone E G) n :=
  ⟨(coneComponent E G n).inv (0, b.val), by
    rw [cone_cycle_iff]
    change E.d n (n + 1) 0 = 0 ∧ (G.hom.f n) 0 - 0 - E.d (n - 1) n b.val = 0
    rw [map_zero, map_zero, cycle_d' E (by omega) b]
    simp⟩

theorem includedCycle_val (E : Complex) (G : E ≅ E) (n : ℤ) (b : Cycles E (n-1)) :
    (includedCycle E G n b).val = (coneComponent E G n).inv (0,b.val) :=
  rfl

/-- `includedCycle` as an additive map. -/
def includedCycleHom (E : Complex) (G : E ≅ E) (n : ℤ) : Cycles E (n-1) →+ Cycles (cone E G) n :=
  AddMonoidHom.mk' (includedCycle E G n) fun b c => Subtype.ext (Prod.ext
    (by change (0 : E.X n) = 0 + 0; rw [add_zero]) rfl)

/-- The map `Hⁿ⁻¹(E) → Hⁿ(cone)`, `[b] ↦ [(0, b)]`. -/
def kappaHom (E : Complex) (G : E ≅ E) (n : ℤ) : E.homology (n-1) →+ (cone E G).homology n :=
  descend E (n-1) ((classOf (cone E G) n).comp (includedCycleHom E G n)) (fun b hb => by
    rw [AddMonoidHom.comp_apply, classOf_eq_zero_iff]
    refine ⟨(coneComponent E G (n - 1)).inv ((0 : E.X (n - 1)), -b), ?_⟩
    rw [cone_d_pair E G (by omega), transport_rfl]
    change (E.d (n - 1) n 0, (G.hom.f (n - 1)) 0 - 0 - E.d (n - 1 - 1) (n - 1) (-b)) =
      ((0 : E.X n), E.d (n - 1 - 1) (n - 1) b)
    rw [map_zero, map_zero, sub_zero, zero_sub, map_neg, neg_neg])

theorem kappaHom_classOf (E : Complex) (G : E ≅ E) (n : ℤ) (b : Cycles E (n-1)) :
    kappaHom E G n (classOf E (n-1) b) = classOf (cone E G) n (includedCycle E G n b) :=
  descend_classOf E (n-1) _ _ b

instance coinvariants_normal (E : Complex) (G : E ≅ E) (n : ℤ) :
    ((HomologicalComplex.homologyMap G.hom n - 𝟙 (E.homology n)).hom.range).Normal :=
  AddSubgroup.normal_of_isAddCommutative _

/-- `κ_n : coker (Hⁿ⁻¹(G) - 1) → Hⁿ(cone)`, `[[b]] ↦ [(0, b)]`. -/
def kappa (E : Complex) (G : E ≅ E) (n : ℤ) : coinvariants E G (n-1) →+ (cone E G).homology n :=
  QuotientAddGroup.lift _ (kappaHom E G n) (by
    rintro _ ⟨y, rfl⟩
    refine (AddMonoidHom.mem_ker).mpr ?_
    obtain ⟨z, rfl⟩ := classOf_surjective E (n-1) y
    rw [homologyMap_sub_id_classOf, kappaHom_classOf, classOf_eq_zero_iff]
    refine ⟨(coneComponent E G (n - 1)).inv (z.val, 0), ?_⟩
    rw [cone_d_pair E G (by omega), transport_rfl]
    change (E.d (n - 1) n z.val, (G.hom.f (n - 1)) z.val - z.val - E.d (n - 1 - 1) (n - 1) 0) =
      ((0 : E.X n), (G.hom.f (n-1)) z.val - z.val)
    rw [map_zero, sub_zero, cycle_d' E (by omega) z])

theorem kappa_class (E : Complex) (G : E ≅ E) (n : ℤ) (b : Cycles E (n-1)) :
    kappa E G n (QuotientAddGroup.mk (classOf E (n-1) b)) =
      classOf (cone E G) n (includedCycle E G n b) := by
  change kappaHom E G n (classOf E (n-1) b) = _
  exact kappaHom_classOf E G n b

/-- The first component of a cycle of the cone. -/
def projectedCycle (E : Complex) (G : E ≅ E) (n : ℤ) (c : Cycles (cone E G) n) : Cycles E n :=
  ⟨((coneComponent E G n).hom c.val).1, by
    have h := c.property
    rw [cone_cycle_iff] at h
    exact (mem_cycles_iff E n _).mpr h.1⟩

theorem projectedCycle_val (E : Complex) (G : E ≅ E) (n : ℤ) (c : Cycles (cone E G) n) :
    (projectedCycle E G n c).val = ((coneComponent E G n).hom c.val).1 :=
  rfl

/-- The class of the first component of a cycle of the cone is invariant. -/
theorem projectedCycle_invariant (E : Complex) (G : E ≅ E) (n : ℤ) (c : Cycles (cone E G) n) :
    classOf E n (projectedCycle E G n c) ∈ invariants E G n := by
  have h := c.property
  rw [cone_cycle_iff] at h
  rw [AddMonoidHom.mem_ker, homologyMap_sub_id_classOf, classOf_eq_zero_iff]
  refine ⟨c.val.2, ?_⟩
  change E.d (n - 1) n c.val.2 = (G.hom.f n) c.val.1 - c.val.1
  exact (sub_eq_zero.mp h.2).symm

/-- `projectedCycle` followed by the class, as an additive map into the invariants. -/
def rhoHom (E : Complex) (G : E ≅ E) (n : ℤ) : Cycles (cone E G) n →+ invariants E G n :=
  AddMonoidHom.mk' (fun c => ⟨classOf E n (projectedCycle E G n c), projectedCycle_invariant E G n c⟩)
    fun c c' => Subtype.ext (by
      change classOf E n (projectedCycle E G n (c + c')) =
        classOf E n (projectedCycle E G n c) + classOf E n (projectedCycle E G n c')
      rw [← map_add]
      rfl)

/-- `ρ_n : Hⁿ(cone) → ker (Hⁿ(G) - 1)`, `[(a, b)] ↦ [a]`. -/
def rho (E : Complex) (G : E ≅ E) (n : ℤ) : (cone E G).homology n →+ invariants E G n :=
  descend (cone E G) n (rhoHom E G n) (fun p hp => by
    apply Subtype.ext
    change classOf E n (projectedCycle E G n ⟨(cone E G).d (n - 1) n p, hp⟩) = 0
    rw [classOf_eq_zero_iff]
    refine ⟨p.1, ?_⟩
    change E.d (n - 1) n p.1 = ((cone E G).d (n - 1) n p).1
    rw [cone_d_pair E G (by omega)])

theorem rho_class (E : Complex) (G : E ≅ E) (n : ℤ) (c : Cycles (cone E G) n) :
    (rho E G n (classOf (cone E G) n c)).val =
      classOf E n (projectedCycle E G n c) := by
  rw [rho, descend_classOf]
  rfl

/-- `κ_n` is injective. -/
theorem kappa_injective (E : Complex) (G : E ≅ E) (n : ℤ) : Function.Injective (kappa E G n) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
  obtain ⟨z, rfl⟩ := classOf_surjective E (n-1) y
  rw [kappa_class, classOf_eq_zero_iff] at hv
  obtain ⟨p, hp⟩ := hv
  rw [includedCycle_val, cone_d_pair E G (by omega), transport_rfl] at hp
  have ha : E.d (n - 1) n p.1 = 0 := congrArg Prod.fst hp
  have hz : (G.hom.f (n - 1)) p.1 - p.1 - E.d (n - 1 - 1) (n - 1) p.2 = z.val :=
    congrArg Prod.snd hp
  rw [QuotientAddGroup.eq_zero_iff]
  have ha' : p.1 ∈ Cycles E (n - 1) := (mem_cycles_iff E (n - 1) p.1).mpr
    (by rw [← transport_d E (by omega : n = n - 1 + 1), ha, map_zero])
  refine ⟨classOf E (n-1) ⟨p.1, ha'⟩, ?_⟩
  rw [homologyMap_sub_id_classOf, classOf_eq_iff]
  refine ⟨p.2, ?_⟩
  change E.d (n - 1 - 1) (n - 1) p.2 = ((G.hom.f (n-1)) p.1 - p.1) - z.val
  rw [← hz]
  abel

/-- Exactness at `Hⁿ(cone)`: `im κ_n = ker ρ_n`. -/
theorem cone_exact (E : Complex) (G : E ≅ E) (n : ℤ) : (kappa E G n).range = (rho E G n).ker := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨z, rfl⟩ := classOf_surjective E (n-1) y
    rw [AddMonoidHom.mem_ker, kappa_class]
    apply Subtype.ext
    rw [rho_class]
    change classOf E n ⟨(0 : E.X n), _⟩ = 0
    exact map_zero _
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨c, rfl⟩ := classOf_surjective (cone E G) n x
    have hc := c.property
    rw [cone_cycle_iff] at hc
    have h1 := congrArg Subtype.val hx
    rw [rho_class] at h1
    change classOf E n (projectedCycle E G n c) = 0 at h1
    rw [classOf_eq_zero_iff] at h1
    obtain ⟨a', ha'⟩ := h1
    change E.d (n - 1) n a' = c.val.1 at ha'
    have hb : E.d (n - 1) n (c.val.2 - ((G.hom.f (n-1)) a' - a')) = 0 := by
      have h2 := hc.2
      rw [← ha', ← ConcreteCategory.comp_apply, ← G.hom.comm, ConcreteCategory.comp_apply,
        ← map_sub, sub_eq_zero] at h2
      rw [map_sub, ← h2, sub_self]
    have hb' : c.val.2 - ((G.hom.f (n-1)) a' - a') ∈ Cycles E (n - 1) :=
      (mem_cycles_iff E (n - 1) _).mpr
        (by rw [← transport_d E (by omega : n = n - 1 + 1), hb, map_zero])
    refine ⟨QuotientAddGroup.mk (classOf E (n-1) ⟨_, hb'⟩), ?_⟩
    rw [kappa_class, classOf_eq_iff]
    refine ⟨(coneComponent E G (n - 1)).inv (-a', 0), ?_⟩
    rw [includedCycle_val, cone_d_pair E G (by omega), transport_rfl]
    change (E.d (n - 1) n (-a'), (G.hom.f (n - 1)) (-a') - (-a') - E.d (n - 1 - 1) (n - 1) 0) =
      (((0 : E.X n), c.val.2 - ((G.hom.f (n-1)) a' - a')) : E.X n × E.X (n - 1)) -
        (c.val.1, c.val.2)
    rw [map_zero, sub_zero, map_neg, map_neg, ha', Prod.mk_sub_mk, zero_sub]
    congr 1
    abel

/-- `ρ_n` is surjective. -/
theorem rho_surjective (E : Complex) (G : E ≅ E) (n : ℤ) : Function.Surjective (rho E G n) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, rfl⟩ := classOf_surjective E n x
  rw [AddMonoidHom.mem_ker, homologyMap_sub_id_classOf, classOf_eq_zero_iff] at hx
  obtain ⟨b, hb⟩ := hx
  have hc : (coneComponent E G n).inv (z.val, b) ∈ Cycles (cone E G) n := by
    rw [cone_cycle_iff]
    exact ⟨cycle_d E n z, by change (G.hom.f n) z.val - z.val - E.d (n - 1) n b = 0; rw [hb]; exact sub_self _⟩
  refine ⟨classOf (cone E G) n ⟨_, hc⟩, Subtype.ext ?_⟩
  rw [rho_class]
  rfl

/-- The section `s_n` of `ρ_n` attached to lifts of a basis of the invariants. -/
def splitting (E : Complex) (G : E ≅ E) (n : ℤ) {ι : Type u}
    (w : Module.Basis ι ℤ (invariants E G n)) (c : ι → Cycles (cone E G) n)
    (hc : ∀ j, rho E G n (classOf (cone E G) n (c j)) = w j) : invariants E G n →+ (cone E G).homology n :=
  (Finsupp.liftAddHom (fun j => zmultiplesHom _ (classOf (cone E G) n (c j)))).comp
    w.repr.toAddMonoidHom

theorem splitting_apply (E : Complex) (G : E ≅ E) (n : ℤ) {ι : Type u}
    (w : Module.Basis ι ℤ (invariants E G n)) (c : ι → Cycles (cone E G) n)
    (hc : ∀ j, rho E G n (classOf (cone E G) n (c j)) = w j) (x : invariants E G n) :
    splitting E G n w c hc x = (w.repr x).sum (fun j t => t • classOf (cone E G) n (c j)) := by
  rw [splitting, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply]
  rfl

theorem splitting_rightInverse (E : Complex) (G : E ≅ E) (n : ℤ) {ι : Type u}
    (w : Module.Basis ι ℤ (invariants E G n)) (c : ι → Cycles (cone E G) n)
    (hc : ∀ j, rho E G n (classOf (cone E G) n (c j)) = w j) :
    Function.RightInverse (splitting E G n w c hc) (rho E G n) := by
  intro x
  rw [splitting_apply, map_finsuppSum]
  simp only [map_zsmul, hc]
  exact w.linearCombination_repr x

/-- The direct-sum decomposition `coker (Hⁿ⁻¹(G) - 1) ⊕ ker (Hⁿ(G) - 1) ≃ Hⁿ(cone)`,
`(v, x) ↦ κ_n v + s_n x`. -/
def splitEquiv (E : Complex) (G : E ≅ E) (n : ℤ) {ι : Type u}
    (w : Module.Basis ι ℤ (invariants E G n)) (c : ι → Cycles (cone E G) n)
    (hc : ∀ j, rho E G n (classOf (cone E G) n (c j)) = w j) :
    (coinvariants E G (n-1) × invariants E G n) ≃+ (cone E G).homology n :=
  AddEquiv.ofBijective ((kappa E G n).coprod (splitting E G n w c hc)) (by
    have hrk : ∀ v, rho E G n (kappa E G n v) = 0 := fun v => by
      have h : kappa E G n v ∈ (rho E G n).ker := by
        rw [← cone_exact]
        exact ⟨v, rfl⟩
      exact AddMonoidHom.mem_ker.mp h
    constructor
    · intro p q hpq
      rw [AddMonoidHom.coprod_apply, AddMonoidHom.coprod_apply] at hpq
      have h1 := congrArg (rho E G n) hpq
      rw [map_add, map_add, hrk, hrk, zero_add, zero_add, splitting_rightInverse,
        splitting_rightInverse] at h1
      have h2 : kappa E G n p.1 = kappa E G n q.1 := by
        rw [h1] at hpq
        exact add_right_cancel hpq
      exact Prod.ext (kappa_injective E G n h2) h1
    · intro y
      have hmem : y - splitting E G n w c hc (rho E G n y) ∈ (kappa E G n).range := by
        rw [cone_exact, AddMonoidHom.mem_ker, map_sub, splitting_rightInverse, sub_self]
      obtain ⟨v, hv⟩ := hmem
      refine ⟨(v, rho E G n y), ?_⟩
      rw [AddMonoidHom.coprod_apply]
      change kappa E G n v + splitting E G n w c hc (rho E G n y) = y
      rw [hv, sub_add_cancel])

theorem splitEquiv_apply (E : Complex) (G : E ≅ E) (n : ℤ) {ι : Type u}
    (w : Module.Basis ι ℤ (invariants E G n)) (c : ι → Cycles (cone E G) n)
    (hc : ∀ j, rho E G n (classOf (cone E G) n (c j)) = w j) (v : coinvariants E G (n-1)) (x : invariants E G n) :
    splitEquiv E G n w c hc (v,x) = kappa E G n v + splitting E G n w c hc x :=
  rfl

end CyclicCochainCone

end
