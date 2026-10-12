# Item 11 — the cusp lift and the fractional Euler number (towards the cusp end, P3)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `489fa710`.

`Center/Native/CuspLift.lean` (all proved): `LatticeData.liftHomeo₀ := (ã₁ ã₂)⁻¹ ∈ DeckGroup`, the
affine lift of `a₀` with affine part `cuspShift = -M₀ (A₁ v₂/4 + v₁/3)` (`liftHomeo₀_isAffineLift`);
for the paper's datum, `chargeReal_γ` (the real charge is the first coordinate),
`homologyRep_apply_zero` (the first row of every monodromy matrix is `e₀`),
`chargeReal_linRepReal` (invariance), and **`chargeReal_cuspShift : γ(c₀) = -1/12`**: the fractional
Euler number `e = ℓ₀ - 1/12` of the paper's (2.17) at `ℓ₀ = 0` is the `γ`-charge of the cusp lift's
affine part.

Finding for the cusp end (first field of P3): the cusp end of `X°` is `(B × ℝ⁴)/⟨ã₀, Λ⟩` for a horoball
`B` at the fixed point of `a₀`; `⟨ã₀, Λ⟩` acts on `ℝ⁴` by the *affine* map `x ↦ M₀ x + c₀`, and since
`γ(c₀) = -1/12 ∉ ℤ` while `γ` vanishes on `(M₀ - 1)ℝ⁴ + Λ`, this map is not conjugate to the linear `M₀`
by a translation: the identification of the cusp end with `MT(M₀) × (0,1)` (the `cuspEnd` field of
`CuspCapData`) goes through the isotopy of affine maps (the paper's §2.5 remark), and embeddedness of
the horoball needs discreteness (P2′).  Both are recorded in the register; the field stays a placeholder.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9593 jobs).`;
136 probes, all standard.
