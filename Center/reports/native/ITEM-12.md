# Item 12 — the mapping torus of the affine cusp map (owner decision 2026-10-13)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `b63fb18a`.

Old form (`Center/Native/CuspShear.lean` until `b63fb18a`): `glueHomeo (x, s) = (M₀ x, s + 1)`,
`MappingTorus = (T⁴ × ℝ)/⟨glueHomeo⟩` the mapping torus of the **linear** monodromy `M₀`, the shear
`cuspShear ℓ` descended to it.

New form: `cuspShiftTorus = [c₀]` (the affine part of the cusp lift `ã₀ = (ã₁ã₂)⁻¹`, `CuspLift.lean`),
`cuspMap x = M₀ x + c₀` (the action of `ã₀` on the fibre), **`glueHomeo (x, s) = (M₀ x + c₀, s + 1)`**
with inverse `(y, s) ↦ (M₀⁻¹ (y - c₀), s - 1)`, `MappingTorus = (T⁴ × ℝ)/⟨glueHomeo⟩` the mapping torus
of the **affine** cusp map `g₀`.  `shearHomeo_comm_glueHomeo` reproved (the translation `c₀` commutes
with the shear on the abelian torus; the equivariance `a_ℓ(s+1) ≡ M₀ a_ℓ(s)` is the same identity),
`cuspShear ℓ : MappingTorus → MappingTorus` continuous as before.  `CuspCapData` and the register
refer to `MT(g₀)`.  No statement was weakened; the paper's identification of `MT(g₀)` with `MT(M₀)` by
the isotopy of affine maps is no longer needed anywhere.

Check lines: `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9593 jobs).`;
all probes and the native theorems standard.
