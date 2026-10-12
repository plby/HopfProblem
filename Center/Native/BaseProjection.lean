/-
Copyright (c) 2026 Fabian Franz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Franz
-/
import Center.Native.DeckGroupStructure

/-!
# The projection of the open center to the base orbifold

The base of the open center is the orbifold `ℍ/Γ` — the sphere with cone points of orders `3`
and `4` and a puncture (the paper's pair of pants with its two finite caps).  Since every deck
transformation is an affine lift `(h, x) ↦ (g · h, A_g x + c)` (`deckGroup_le_affineLift`), the
first projection `ℍ × ℝⁿ → ℍ` descends to a continuous surjection

  `LatticeData.baseProjection : D.OpenCenter → BaseOrbifold`,   `BaseOrbifold := ℍ / Γ`.

This is the first half of placeholder P9: the Leray page of the paper is that of the extension of
this map to the compactified base `S² = ℍ/Γ ∪ {cusp}` (part of P3).  Over a point of `ℍ/Γ` with
trivial stabiliser the fibre is the torus `Tⁿ` and over a cone point it is `Tⁿ/⟨g_i⟩`
(`fibre_eq`, stated through the torus action); the identification of these fibres with the
paper's `T⁴` and `S_i` is left to the page construction.
-/

open UpperHalfPlane Topology

noncomputable section

namespace Center.Native

/-- The base orbifold `ℍ/Γ` (its underlying space), with the quotient topology. -/
abbrev BaseOrbifold := MulAction.orbitRel.Quotient Γ ℍ

/-- The quotient map `ℍ → ℍ/Γ`. -/
def baseMk : ℍ → BaseOrbifold := Quotient.mk _

theorem continuous_baseMk : Continuous baseMk := continuous_quotient_mk'

theorem isOpenMap_baseMk : IsOpenMap baseMk := isOpenMap_quotient_mk'_mul

theorem baseMk_smul (g : Γ) (h : ℍ) : baseMk (g • h) = baseMk h := Quotient.sound ⟨g, rfl⟩

theorem baseMk_surjective : Function.Surjective baseMk := Quotient.mk_surjective

namespace LatticeData

variable {n : ℕ} (D : LatticeData n)

/-- The base part of a deck transformation: `(e p).1 = g · p.1` for the `g` of its affine lift. -/
theorem exists_fst_eq_smul (e : D.DeckGroup) (p : Total n) :
    ∃ g : Γ, ((e : Total n ≃ₜ Total n) p).1 = g • p.1 := by
  obtain ⟨g, c, he⟩ := D.deckGroup_le_affineLift e.2
  exact ⟨g, by rw [he.1]; rfl⟩

/-- The projection `X° → ℍ/Γ` of the open center to the base orbifold. -/
def baseProjection : D.OpenCenter → BaseOrbifold :=
  Quotient.map' Prod.fst fun p q hpq => by
    obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp hpq
    obtain ⟨g, hg⟩ := D.exists_fst_eq_smul e q
    exact MulAction.mem_orbit_iff.mpr ⟨g, by rw [← hg, deckGroup_smul_def] at *; rw [he]⟩

@[simp] theorem baseProjection_mk (p : Total n) :
    D.baseProjection (D.openCenterMk p) = baseMk p.1 := rfl

theorem continuous_baseProjection : Continuous D.baseProjection :=
  continuous_fst.quotient_map' _

theorem baseProjection_surjective : Function.Surjective D.baseProjection := by
  intro b
  obtain ⟨h, rfl⟩ := baseMk_surjective b
  exact ⟨D.openCenterMk (h, 0), rfl⟩

/-- The projection commutes with the quotient maps: `baseProjection ∘ openCenterMk = baseMk ∘ fst`. -/
theorem baseProjection_comp_openCenterMk :
    D.baseProjection ∘ D.openCenterMk = baseMk ∘ Prod.fst := rfl

/-! ## Fibres -/

/-- Two points of `ℍ × ℝⁿ` over the same base point with the same `ℍ`-coordinate are identified
in `X°` exactly when their fibre coordinates differ by the torus action of an element of the
stabiliser of that coordinate: this is the description of the fibre over `[h]` as
`Tⁿ / Stab_Γ(h)`.  Here the direction "identified ⇒ related by a stabiliser element". -/
theorem exists_stabilizer_of_openCenterMk_eq {h : ℍ} {x y : E n}
    (hxy : D.openCenterMk (h, x) = D.openCenterMk (h, y)) :
    ∃ g : Γ, g • h = h ∧ D.torusAction g (toTorus y) = toTorus x := by
  obtain ⟨e, he⟩ := MulAction.mem_orbit_iff.mp (Quotient.exact hxy)
  obtain ⟨g, c, hl⟩ := D.deckGroup_le_affineLift e.2
  rw [deckGroup_smul_def, hl.1] at he
  refine ⟨g, congrArg Prod.fst he, ?_⟩
  have := congrArg Prod.snd he
  simp only at this
  rw [← hl.2, this]

end LatticeData

/-! ## The paper's instance -/

/-- The projection of the paper's open center to the base orbifold. -/
abbrev baseProjection : OpenCenter → BaseOrbifold := paperData.baseProjection

theorem continuous_baseProjection : Continuous baseProjection := paperData.continuous_baseProjection

theorem baseProjection_surjective : Function.Surjective baseProjection :=
  paperData.baseProjection_surjective

end Center.Native
