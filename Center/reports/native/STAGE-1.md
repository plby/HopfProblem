# Stage 1 — the center as data (`Center/Native/`, fully proved)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, after Stage 0 (`83c8daad`).

## Modules (913 lines, Mathlib + `Center.Native` imports only, no `sorry`/`axiom`, all probes standard)

| module | content | proof method |
|---|---|---|
| `Center/Native/Lattice.lean` | `V`, `Λ`, `T₁ T₂ T₀ A₁ A₂ M₀` (paper (2.3)–(2.6)), `γ`, `ε ε' v₁ v₂`, `B₀`; orders `T₁³ = A₁³ = 1`, `T₂⁴ = A₂⁴ = 1` and their sharpness, `T₀ T₁ T₂ = 1`, `M₀ A₁ A₂ = 1`, contragredience `A_iᵗ T_i = 1`, `(T₀-1)² = (M₀-1)² = 0`, `det B₀ = 1`, `A_i v_i = v_i`, cyclic averages `(1+A₁+A₁²) γ̃ = 3ε`, `(1+A₂+…+A₂³) γ̃ = 4ε'`, `γ ∘ A_i = γ`, `γ(v₁) = 1`, `γ(v₂) = -1`, `(M₀ - 1) x = (0, 0, x₁, -x₀)` (the factorisation through `B₀`) | `decide`, `simp` |
| `Center/Native/TriangleGroup.lean` | `Γ := Monoid.Coprod (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))`, generators `a₁ a₂`, `a₀ = (a₁a₂)⁻¹`, `a₁³ = a₂⁴ = 1`; `MonoidHom.ofPowEqOne` (generic lift of an element of finite order to a hom out of `Multiplicative (ZMod n)`), `Γ.lift`, `Γ.hom_ext`; `homologyRep : Γ →* GL(Λ)` (`a_i ↦ A_i`), `cohomologyRep : Γ →* GL(V)` (`a_i ↦ T_i`), `homologyRep a₀ = M₀`, `cohomologyRep a₀ = T₀`, the two are contragredient on every element, `γ` is invariant under the whole representation | universal property of `Coprod`, induction |
| `Center/Native/Torus.lean` | `Torus := Fin 4 → AddCircle 1`, `intAct : M4 → Torus → Torus` (action, `intAct_one/mul`), `affineCap A v m : x ↦ A x + v/m`, `capMap₁ capMap₂`; **`affineCap_iterate`**: `g^k x = A^k x + (k/m) v` when `A v = v`; **`capMap₁_iterate_ne`, `capMap₂_iterate_ne`** (the arithmetic core of the paper's Lemma 2.4: `g_i^k` has no fixed point for `0 < k < m_i`, by the `γ`-argument), `g₁³ = id`, `g₂⁴ = id`, continuity | `AddCircle.coe_eq_zero_iff`, `omega` |
| `Center/Native/EulerClass.lean` | `ℓ₁ = γ(v₁) = 1`, `ℓ₂ = γ(v₂) = -1` (computed, not postulated), `p ℓ₀ = 12ℓ₀ - 4ℓ₁ - 3ℓ₂ = 12ℓ₀ - 1`, `12 e = p`, `R ℓ₀ = !![3, -ℓ₁; 4, ℓ₂ - 4ℓ₀]`, **`det R = -p`** (Prop. 4.2), `IsUnit p ↔ ℓ₀ = 0`, `IsUnit R ↔ ℓ₀ = 0`, `|p| = 1 ↔ ℓ₀ = 0` | `ring`, `omega` |
| `Center/Native/LatticeTable.lean` | explicit formulas for `T_i x`, `(T_i - 1) x`, `(A_i - 1) x`; **`invariant_iff`**: `V^{⟨T₁,T₂⟩} = ℤγ` (Lemma 4.3, `b = 1`); **`mem_coinvariantRelations_iff`**: `(T₁-1)V + (T₂-1)V = ker δ = ⟨γ,u,w⟩` (so `V_G = ℤ δ̄`), with explicit witnesses; **`hiddenKernelRelation_iff`**: `Λ_tor + (A₁-1)Λ + (A₂-1)Λ = ker γ` (Lemma 4.1) | `omega` on components |

Not done in Stage 1 (moved to Stage 4): the degree-2/3 lattice table (`∧²`, `∧³`), the finite
specialization indices (Lemma 4.5), the cusp specialization (Lemma 4.4).

## The reframing, checked against the paper and the Lean

The brief's reading of the center as a representation of the triangle group on a rank-4 lattice:

1. **Base and group.** Correct: the paper's pair of pants with the two finite caps has orbifold
   fundamental group `Γ = ℤ/3 * ℤ/4` (`π₁(P) = F(a₁,a₂)` modulo `a₁³ = a₂⁴ = 1` imposed by the cone
   points; `a₀ = (a₁a₂)⁻¹` is the cusp), and `a_i ↦ A_i` factors through `Γ` (`A₁³ = A₂⁴ = I`).  This is
   `Center.Native.homologyRep`.
2. **Affine datum and the open center.** Correct: the caps `N_i = (T⁴ × D²)/⟨g_i⟩` are the quotient of
   a neighbourhood of the cone point, and `X° = J ∪ N₁ ∪ N₂ = (ℍ² × ℝ⁴)/Γ̃` where `Γ̃ = ⟨Λ, ã₁, ã₂ |
   ã_i λ ã_i⁻¹ = A_i λ, ã_i^{m_i} = t_{v_i}⟩` (the paper's (4.1)–(4.2)).  `Γ̃` is a **non-split**
   extension of `Γ` by `Λ`: its class in `H²(ℤ/3; Λ) ⊕ H²(ℤ/4; Λ) = Λ^{A₁}/N₁Λ ⊕ Λ^{A₂}/N₂Λ` is
   `(v₁, v₂)`, nonzero since `γ(v₁) = 1` while `γ(N₁ λ) = 3 γ(λ)`.  Freeness of `Γ̃` on `ℍ² × ℝ⁴`
   reduces to Lemma 2.4 (`capMap_i_iterate_ne`) plus "a torsion element of `ℤ/3 * ℤ/4` is conjugate
   into a factor" plus discreteness of `Γ` in `PSL₂(ℝ)`; the first is proved here, the other two are
   Stage 3 placeholders.
3. **`X°` does not depend on `ℓ₀`.** The shear only changes the gluing of the cusp cap `N₀`.  Hence
   `p = 12ℓ₀ - 1` is **not** visible in `Γ̃` or in any group cohomology of `Γ`: the extension class
   records the local charges `(ℓ₁, ℓ₂) = (1, -1)` only.  The brief's "`d₂ = ×p` is the Euler class of
   `Λ → Γ̃ → Γ` in `H²(Γ; Λ)`" is therefore **wrong as stated**: `H²(Γ; Λ)` is finite (torsion of
   exponents 3 and 4), it cannot carry `p`.  What the cyclic-group cohomology does carry is the
   `12 = lcm(3,4)`: on the `γ̃`-line the classes have orders exactly 3 and 4 (Lemma 4.5's degree-one
   indices `3ℤγ`, `4ℤγ`, whence `E₂^{0,1} = ℤ(12γ)`), and `d₂^{0,1}(12γ) = p ω` is the Mayer–Vietoris
   count of Prop. 4.8 over the three caps on `S²`, where the cusp contributes `12ℓ₀` and the finite caps
   `4ℓ₁`, `3ℓ₂`.
4. **The page.** The brief's "`E₂^{a,b} = H^a(Γ; ∧^b V)`, for `a ≥ 2` equal to `H^a(ℤ/3) ⊕ H^a(ℤ/4)`"
   is the Hochschild–Serre page of `Λ ⊂ Γ̃`, which converges to `H^*(Γ̃) = H^*(X°)`, the **open**
   center.  The paper's page is the Leray page of `f : X_ℓ → S²` for the **closed** center, and its
   `E₂^{2,0} = H²(S²; ℤ) = ℤω` is not `H²(Γ; ℤ) = ℤ/3 ⊕ ℤ/4`.  The two pages agree over the pair of pants
   (there `R^b f_* ℤ` is the local system `∧^b V`) and differ at the three special points, where the
   paper's `R^b f_* ℤ` has the stalks `H^b(S_i)` (finite index in `(∧^b V)^{T_i}`) and `H^b(W) ≅
   (∧^b V)^{T₀}`.  So the derived Leray page `W4W1` builds (`CenterLowerPage`) and the group-cohomology
   page do **not** "meet" as the same object; the honest connection is: `H^*(X°) = H^*(Γ̃)` by
   Hochschild–Serre, then Mayer–Vietoris of `X_ℓ = X° ∪ N₀` along the mapping torus of `M₀`.  That is a
   legitimate alternative route to `H^{1,2,3}(X_ℓ) = 0` but not the paper's Lemma 4.11/Props 4.8–4.9.
5. **The smooth structure "for free".** True for `X°` (quotient of a manifold by a free properly
   discontinuous action), false for `X_ℓ`: the toric cusp cap and its gluing are a separate
   construction (the paper's Constr. 2.5–2.7), and `W2 → W1` in `W4W1` needs the smooth structure of
   the closed `X_0` (Morse recognition).
6. **Sign convention.** `Center.Native.R` uses the paper's `(ℓ₀, 1, -1)`; `W4W1.CenterResidualCharacter`
   uses `(3, 4, ℓ, -1, 1)` with defect `12ℓ + 1` (review's open question).  Both are units iff `ℓ = 0`; the
   bridge `W4W1/CenterNativeBridge.lean` (Stage 2) identifies only `p` and `R` with `CenterBoundary`.

## Check lines

* `lake build Center Center.Proof.AxiomAudit` → `Build completed successfully (8868 jobs).`
* 41 probes in `Center/Proof/AxiomAudit.lean` (16 new), all `⊆ [propext, Classical.choice, Quot.sound]`.
* `grep -rnE '^(public )?import (Hopf|W4W1)' Center/ Center.lean` → 0.
