# Item 22 — P3b, the open toric cusp cap: analysis and registration (round 8)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `358bd7b3`.
No code change; the register entry P3 (now P3b only) is sharpened below.

## What the cap is

The paper's Construction 2.5: `Λ_tor = ⟨w, d⟩ ≅ ℤ²`, `Λ̄ = Λ/Λ_tor`, the unimodular exchange
`B₀ : Λ̄ ≅ Λ_tor` (the nilpotent part of `M₀`: `M₀ - I = Λ ↠ Λ̄ →B₀ Λ_tor ↪ Λ`).  Let `Σ` be the fan
in `Λ_tor ⊕ ℤ` of cones over the triangles of the periodic `A₂` triangulation of `Λ_tor ⊗ ℝ`
(edge directions `w`, `d - w`, `-d`) placed at height one; every maximal cone is unimodular, so
the toric threefold `Y = Y_Σ` is smooth, and the height character is a toric morphism
`t : Y → ℂ`.  `Λ̄` acts on `Λ_tor ⊕ ℤ` by `(y, k) ↦ (y + k B₀ λ, k)`, preserving `Σ`, hence by toric
automorphisms `Φ_λ` of `Y` over the identity of `ℂ`; on a fibre `0 < |t| < 1`, in logarithmic
coordinates, `Φ_λ` is the translation by `(log t) B₀ λ`, so the fibre quotient is a compact
four-torus; at `t = 0` a nonzero `λ` translates the periodic fan and fixes no point.  On the tube
`|t| < ε` the action is free and properly discontinuous and

* the **open cap** is `N₀ = Y_{<ε}/Λ̄`;
* the **collar** is `{0 < |t| < ε}/Λ̄ ≅ MT(g₀) × (0,1)`: going once around `t = 0` composes the
  deck translation with the shear `B₀`, which is the monodromy `M₀ = I + ι B₀ π` of the mapping
  torus (ITEM-12: the affine cusp map `g₀ = x ↦ M₀ x + c₀`); the radius `|t|` is the collar
  coordinate `t ∈ (0,1)` and the angle `arg t` the circle coordinate `s ∈ ℝ/ℤ` of `mtProj`;
* the **inner cap** is `{|t| ≤ ε/2}/Λ̄`, compact (the quotient triangulation is finite: one vertex,
  three edges, two triangles); its central fibre is the degree-six toric surface with opposite
  boundary curves identified — a normal-crossings surface, the "Type III" central fibre of
  Mumford's toroidal degeneration of the abelian surface `T⁴` with unipotent monodromy of rank two;
* the **projection** to the compactified base is `t` to the disc of radius `ε` around the cusp
  point, matched on the collar with the base cusp end `baseCuspEnd R (s, t)` of `BaseCuspEnd.lean`
  (horocyclic coordinates: `s = re w mod 1/2 · 2`, `t ↔ im w`), the central fibre to the cusp point.

Lemma 2.6 adds the receipt the later placeholders consume: `π₁(N₀) = Λ̄`, and the collar inclusion
kills exactly the normal closure of `Λ_tor` and of the meridian (the `t`-circle).

## Why it is not discharged in this seat

Toric varieties from fans are not in Mathlib or `Lib`.  Three routes were weighed:

1. **Toric charts.**  Build `N₀` directly from the quotient fan: two unimodular maximal cones give
   two charts `ℂ³` glued along monomial transition maps, modulo the identifications of the
   quotient; then the free `Λ̄`-quotient and Hausdorffness, properness of `t`, compactness of the
   central fibre, the logarithmic identification of the collar with `MT(g₀) × (0,1)`.  Estimate:
   three to six seat-weeks, dominated by Hausdorffness of the gluing and the collar identification.
2. **A topological model.**  `N₀` as a quotient of `MT(g₀) × [0,1)` collapsing the fibres over
   `t = 0` along the tropicalisation (moment map) to the dual complex of the quotient fan.  The
   identification with the toric model is the content of the Kulikov–Mumford picture and would
   itself be a theorem to prove; the quotient alone does not give P4.  Not cheaper than 1.
3. **A cheap filling** (e.g. the cone on the fibres, `MT(g₀) × [0,1)` with the fibres over `t = 0`
   collapsed to the circle).  This satisfies P3b but makes P4 false and `π₁(X_0) = Γ ≠ 1`, so the
   register would become jointly unsatisfiable (`ITEM-14.md`'s warning).  Rejected.

So P3b stays a placeholder.  Its inhabitation entry now names the object (Mumford's construction)
and the receipt (Lemma 2.6) precisely; nothing downstream (P4–P8) can move before it exists, except
through further reductions of the kind of item 21 (P5 and P6 to a van Kampen computation with the
Lemma 2.6 receipt as cap fields — the mapping-torus fundamental group and the naturality of the
covering-space `π₁` along the horoball embedding are the two pieces to build first).

## Recommendation to the owner

Decide between route 1 (the honest cap, several weeks, gives P4 for free) and holding P3b as the
single geometric placeholder while the algebraic-topological reductions (P5, P6 via van Kampen; the
left-edge coordinates of P9 via the local systems `Rᵇ f_* ℤ`) are developed against the abstract
`CuspData` with Lemma 2.6 as fields.  The seat recommends the second for the next round: it keeps
every commit green and small, and each reduction shrinks the register independently of the cap.
