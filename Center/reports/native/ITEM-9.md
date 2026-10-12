# Item 9 — faithfulness of `Γ = ℤ/3 * ℤ/4` on `ℍ` by ping-pong (half of P2′, proved)

Seat: Claude Fable 5.1 (model ID `claude-fable-5-1`).  Branch `center/native`, base of the item `f69088f3`.

## The geometry

`HyperbolicBase.lean`: `t₁` is now **defined** as `√3 (1 + √2)` (the larger root of `t + 1/t = s`,
`t₁_add_inv` reproved), because the rotation by `2π/3` about `t₁ i` must exchange the ideal points
`±(1 + √2)`, the endpoints of the rays at `±π/4` from `i`; nothing else in the file changed.

`Center/Native/BaseFaithful.lean` (all proved):

* Möbius formulas for the generators as complex numbers: `ell₂ z = (z+1)/(1-z)`, `ell₂² z = -1/z`,
  `ell₂³ z = (z-1)/(z+1)`, `ell₁ z = (t₁ z + √3 t₁²)/(t₁ - √3 z)`,
  `ell₁² z = (t₁ z - √3 t₁²)/(√3 z + t₁)` (with `ell₁²` computed as an explicit matrix);
* the ping-pong sets `pingX₂ = {|z-1|² < 2 ∨ |z+1|² < 2}` (complement of the closed sector of angle
  `π/2` at `i` around the upward direction) and `pingX₁ = {|z-c₁|² > r₁² ∨ |z+c₁|² > r₁²}`,
  `c₁ = 1+√2`, `r₁ = 2(1+√2)` (complement of the closed sector of angle `2π/3` at `t₁ i` around the
  downward direction); `large_of_small` / `small_of_large`: the two small discs lie strictly inside
  both large discs (internally tangent at the ideal points), so the two sectors cover `ℍ`;
  nonemptiness, disjointness;
* the four inclusions `ell₂^k pingX₁ ⊆ pingX₂` (`k = 1,2,3`) and `ell₁^k pingX₂ ⊆ pingX₁`
  (`k = 1,2`), each a one-line norm computation: `|ell₂ z + 1| = 2/|1-z|`, `|ell₂² z + 1| = |z+1|/|z|`,
  `|ell₂³ z - 1| = 2/|z+1|`, `|ell₁ z + c₁| = 4t₁²/(√3·√3|z - c₁|)`, `|ell₁² z - c₁| = 4t₁²/(3|z + c₁|)`;
* the factors `CyclicFactor b = Multiplicative (ZMod (bif b then 4 else 3))` acting through
  `factorAction`, Mathlib's `Monoid.CoprodI.lift_injective_of_ping_pong` ⟹ `coprodI_lift_injective`;
  `Γ ≅ CoprodI CyclicFactor` (`toCoprodI` with left inverse `ofCoprodI`); **`baseAction_injective`**.

`DeckGroupProper.lean`: `BaseDiscreteness` is now proper discontinuity of `Γ` on `ℍ` alone (its proof
never needed faithfulness: the injection `e ↦ (g, c)` uses the chosen base element).  Register: P2′ is
discreteness only.

## Check lines

* `lake build Center Center.Proof.AxiomAudit W4W1` → `Build completed successfully (9590 jobs).`
* 126 probes, all standard; the native theorems standard.
