# Stage 3 — the native center (open center constructed; closed center and receipts as placeholders)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, after Stage 2 (`a631b6ac`).

## Constructed and proved (nothing from `Hopf/`)

| module | content |
|---|---|
| `Center/Native/HomeomorphAction.lean` | the evaluation action of `X ≃ₜ X` on `X` (`(f * g) x = f (g x)`), continuous |
| `Center/Native/HyperbolicBase.lean` | `rot θ ∈ SL(2,ℝ)` with `rot_mul`, `rot_pi`; `ell₂ = rot (π/4)`, `ell₂⁴ = -1`; the trace parameter `s = 2(1+2√2)/√3 ≥ 4`, `t₁ = (s + √(s²-4))/2 > 0` with `t₁ + 1/t₁ = s`; `ell₁ = !![1/2, t₁√3/2; -√3/(2t₁), 1/2]` (the rotation by `2π/3` about `t₁ i`), `det = 1`, `tr = 1`; Cayley–Hamilton `M² = (tr M) M - 1` on `SL(2,ℝ)`, hence `ell₁³ = -1` and (again) `ell₂⁴ = -1`; **`tr(ell₁ ell₂) = -2`**: the product is parabolic, i.e. `⟨ell₁, ell₂⟩` is the `(3,4,∞)` triangle group; `-1` acts trivially on `ℍ`; `slToHomeo : SL(2,ℝ) →* (ℍ ≃ₜ ℍ)`; `baseAction : Γ →* (ℍ ≃ₜ ℍ)` with `a₁ ↦ ell₁`, `a₂ ↦ ell₂`; `MulAction Γ ℍ`, `ContinuousConstSMul Γ ℍ` |
| `Center/Native/OpenCenter.lean` | `Total = ℍ × ℝ⁴`; `translationHomeo λ`, `liftHomeo₁ = (ell₁·, A₁ x + v₁/3)`, `liftHomeo₂ = (ell₂·, A₂ x + v₂/4)`; `DeckGroup = ⟨Λ, ã₁, ã₂⟩ ≤ (Total ≃ₜ Total)`; the relations **`ã_i t_λ ã_i⁻¹ = t_{A_i λ}`** and **`ã₁³ = t_{v₁}`, `ã₂⁴ = t_{v₂}`** (the paper's (4.1)–(4.2)); `OpenCenter = Total / DeckGroup` with the quotient topology, `openCenterMk` continuous and open; `OpenCenterHypotheses` (P1, P2) ⟹ `T2Space OpenCenter`, `IsQuotientCoveringMap openCenterMk DeckGroup`, `IsCoveringMap openCenterMk` (Mathlib) |
| `Center/Native/CuspShear.lean` | `shearVector ℓ s = ℓ(s γ̃ - s(s-1)/2 δ̃)`, **`shearVector_succ`: `a_ℓ(s+1) - M₀ a_ℓ(s) = ℓ γ̃`** (the paper's (2.15)); `glueHomeo (x,s) = (M₀ x, s+1)` with inverse `M₀inv = A₁A₂` (added to `Lattice.lean`, `decide`); `MappingTorus = (T⁴ × ℝ)/⟨glueHomeo⟩`; `shearHomeo ℓ` commutes with `glueHomeo` and all its powers; **`cuspShear ℓ : MappingTorus → MappingTorus`** continuous — the paper's framing shear `Γ_ℓ` on the cusp boundary |
| `Center/Native/ClosedCenter.lean` | `ClosedCenter` (data: the family `X_ℓ ⊇ X°`, compact Hausdorff second-countable, compact complement, smooth zero member), `ClosedCenter.Receipts` (Prop: P5–P8), `Placeholders` (P1–P10), **`nativeCarrier : Placeholders → Center.Carrier`**, `AnalyticRealization` (P11) |
| `W4W1/NativeCircuit.lean` | **`native_threeStepCircuit (P : Placeholders) (ℓ)`**: the six arrows for the native family; `native_w1_zero`; **`mathoverflow_1973_of_native (P) (A : AnalyticRealization P.closed)`**: the statement of `Challenge.lean` |

The final statement, verbatim (`#check`):
```
Center.Native.mathoverflow_1973_of_native : ∀ (P : Center.Native.Placeholders)
  (A : Center.Native.AnalyticRealization P.closed),
  ∃ atlas, IsManifold (modelWithCornersSelf ℂ (EuclideanSpace ℂ (Fin 3))) 1 ↑(Metric.sphere 0 1)
```
`#print axioms` → `[propext, Classical.choice, Quot.sound]` for both final theorems.

## Design decisions (and why)

* **`DeckGroup` as a closure subgroup of homeomorphisms**, not as an abstract extension
  (`Λ ⋊ F₂` modulo relations, or `Monoid.PushoutI` of the two Bieberbach groups over `Λ`).  The
  action and its continuity are then tautological, the relations are theorems, and nothing is
  assumed; the price is that structure theorems about `DeckGroup` (normal forms, `DeckGroup/Λ ≅ Γ`)
  are future work.  They are needed for P1, not for the definition.
* **`ℍ` is Mathlib's `UpperHalfPlane` with explicit matrices.**  The alternative base models (a
  combinatorial thickening of the Bass–Serre tree of `ℤ/3 * ℤ/4`) avoid P2 but do not give a
  surface, hence no six-manifold, which `W2 → W1` needs.
* **The closed center is data.**  The toric cap is a toric threefold quotient; constructing it
  natively is the largest single item (P3).  Its *boundary* (`MappingTorus`) and the framing
  shear are constructed; the cap and the gluing are the placeholder.
* **`AnalyticRealization` is separate from `Placeholders`**: the circuit (homeomorphism to `S⁶`)
  does not need it; only `Challenge.lean`'s complex atlas does.  This is the paper's own split
  (Theorem 1.1 vs Corollary 1.2 / Interface 2.3).

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9577 jobs).`
* `#print axioms Center.Native.mathoverflow_1973_of_native`, `Center.Native.native_threeStepCircuit`
  → standard; 68 probes in `Center/Proof/AxiomAudit.lean`, all `⊆ [propext, Classical.choice, Quot.sound]`.
* Closure (`scripts/closure_count.lean`): `Center.Native.mathoverflow_1973_of_native` → 87,832
  constants, **437 from `Hopf.*` modules** (the generic recognition stock only, as for the generic
  circuit; none from `Hopf.Proof.LCP`); `native_threeStepCircuit` → 87,780 / 437.
* `grep -rnE '^(public )?import (Hopf|W4W1)' Center/ Center.lean` → 0; no `sorry`/`axiom`/`opaque`
  in `Center/Native/`.
* Register: `Center/Native/PLACEHOLDERS.md`, 11 entries.
