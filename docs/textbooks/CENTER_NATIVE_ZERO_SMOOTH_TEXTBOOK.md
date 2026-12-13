# Real smoothness of the existing native zero-framing atlas

Canonical reviewed ordinary mathematics, 2026-09-19.
Independent GO without corrections: CENTER_NATIVE_ZERO_SMOOTH_REVIEW.md,
reviewed draft SHA256036f952c066bcc3101933fdcb451a5554ae45de43bec18bd1a35f026329db053.
Canonicalization changes only this status header; the mathematics is unchanged.
Ground: center-solution, commit22a9dc7de190fcbedea4c077f0a8f2c896ab9100.

## Statement and fixed construction data

Let E = ℂ × ℂ², with its usual norm and topology, regarded when appropriate as
a real normed vector space. Its real dimension is six. Let J be the index set
of the already constructed regular, cusp and elliptic local pieces, and write
Pᵢ for the piece with index i. Each Pᵢ carries its existing local charts into E.
These are the SAME piece charts used in both the original and native gluings.
The established local geometry says that these charts form a complex-analytic
manifold structure on each Pᵢ.

For each ordered pair (i,j), let

    tᵢⱼ : Dᵢⱼ → Rᵢⱼ ⊆ Pⱼ

be the original gluing transition, where Dᵢⱼ is open in Pᵢ and Rᵢⱼ is open in
Pⱼ. It is a homeomorphism between these open subsets. The established local
transition geometry says that tᵢⱼ is complex analytic on Dᵢⱼ in the specified
piece charts. This is a transition-level input, not a theorem about the
completed original global manifold. Empty transition domains cause no exception.

Let M be the existing native quotient at framing zero, equipped with its
existing quotient topology. Write

    sᵢⱼ : D⁰ᵢⱼ → R⁰ᵢⱼ ⊆ Pⱼ

for its transition system and qᵢ : Pᵢ → M for its native local inclusions.
The established gluing properties say that qᵢ is an open embedding, the images
qᵢ(Pᵢ) cover M, and whenever qᵢ(u) lies in qⱼ(Pⱼ), one has u ∈ D⁰ᵢⱼ and
qⱼ⁻¹(qᵢ(u)) = sᵢⱼ(u). Conversely, u ∈ D⁰ᵢⱼ gives this identification.
Here qⱼ⁻¹ is used only on qⱼ(Pⱼ).

The established zero-framing comparison, for EVERY ordered pair, is precisely

    D⁰ᵢⱼ = Dᵢⱼ,       sᵢⱼ(u) = tᵢⱼ(u) for u ∈ Dᵢⱼ.                 (1)

No equality of arbitrarily extended maps outside these sources is assumed.

For each chosen piece chart φ : Uφ → Vφ ⊆ E, based at a point of Pᵢ, the native
atlas already contains the glued chart

    Φ : qᵢ(Uφ) → Vφ,       Φ = φ ∘ qᵢ⁻¹.

The atlas consists exactly of these glued chosen charts as i and its basepoint
vary; the chart selected at a native point comes from its chosen quotient
representative. We keep this atlas and this choice of charts unchanged.

**Claim.** This existing atlas on M is a real C∞ atlas, modeled on E regarded
over ℝ. Thus the native zero-framing charted space is a real smooth manifold
with its already established topology and charts. If the convention for
“manifold” includes Hausdorffness and second countability, use the already
established native topological properties; they are not additional smoothness
hypotheses to prove here.

## Standard background used

1. Restriction of scalars: a complex-analytic map between complex manifolds is
   real smooth in the SAME charts, using ℝ ⊆ ℂ and the compatible real scalar
   actions on the model spaces. In particular a complex-analytic atlas is a
   real smooth atlas without changing any chart or its domain. One may first
   restrict analytic regularity to the real field and then lower the regularity
   order to C∞. This statement holds for maps on an open domain as well as
   globally on a piece.
2. Locality: maps agreeing on an open set have the same smoothness there.
   Equivalently, a smooth-on-set statement is invariant under equality on that
   set. It does not require agreement outside the set.
3. Smooth gluing: for an existing topological gluing of smooth pieces by open
   transition homeomorphisms, if every ordered transition is smooth on its
   source, then the atlas formed from the local inclusions and piece charts is
   smooth. The proof is the coordinate-change formula detailed below; it does
   not construct a different quotient or replace an existing atlas.

## Proof

First regard each fixed piece atlas over ℝ. Its complex-analytic coordinate
changes are real smooth by scalar restriction, so each Pᵢ is real smooth in
exactly its existing charts. Apply the same scalar restriction to the local
transition input: tᵢⱼ is real smooth on Dᵢⱼ for every ordered pair (i,j).

Now fix (i,j). By (1), the native source is the same open set, and the native
transition agrees there with tᵢⱼ. Consequently sᵢⱼ is real smooth on D⁰ᵢⱼ.
Explicitly, at a point u of that open source, a sufficiently small neighborhood
of u stays in the source; on that neighborhood the two transition maps, and
therefore all their coordinate expressions, agree. Smoothness transfers on
this neighborhood. Nothing is asserted about values outside the source.
If the source is empty, the required smoothness assertion is vacuous. Since
the argument applies to every ordered pair, it also supplies the reverse
transition whenever that is needed; no global inverse extension is involved.

For completeness, check how this gives compatibility of the actual glued
charts. Let Φ = φ ∘ qᵢ⁻¹ and Ψ = ψ ∘ qⱼ⁻¹ be any two of them, with piece-chart
domains Uφ ⊆ Pᵢ and Uψ ⊆ Pⱼ. Their coordinate-change domain is the open set

    Ω = { z ∈ Vφ : φ⁻¹(z) ∈ D⁰ᵢⱼ and sᵢⱼ(φ⁻¹(z)) ∈ Uψ }.

Indeed, these conditions say exactly that Φ⁻¹(z) = qᵢ(φ⁻¹(z)) belongs to
qⱼ(Uψ), using the native overlap identification. On Ω that same identification
gives the equality

    Ψ ∘ Φ⁻¹ = ψ ∘ sᵢⱼ ∘ φ⁻¹.                                  (2)

The inverse chart φ⁻¹ is smooth on Vφ, the middle map is smooth on its open
source, and ψ is smooth on Uψ. All three compositions in (2) are used only on
the domains just displayed. Their composition is therefore real smooth on Ω.
This proves smooth compatibility for every pair in the existing native atlas.
The charts cover M by the established quotient construction, so the standard
smooth-gluing criterion applies and proves the claim.

Only local piece geometry and zero-transition agreement were used. In
particular we did not pull back a completed original global atlas through a
homeomorphism. We did not change the native quotient, its charts, or its
topology. No assertion is made for nonzero framing. The conclusion here is
real smooth compatibility only; it is not a complex-analytic realization of a
sphere or a further finite-cell or recognition conclusion. ∎

## Source provenance appendix (not a typed implementation plan)

- Existing native constructor and atlas: W4W1/CenterFamily.lean,
  `twistedStar`, `TwistedSpace`, `instTwistedPieceChartedSpace`,
  `twistedChartedSpace`, `CenterSpace`, `chartedSpace`.
- The exact comparison (1): `CenterFamily.zeroTransition_eqOnSource`, for all
  ordered pairs. It is stronger than just a comparison of cusp overlaps and
  deliberately weaker than equality of whole partial-map records.
- Shared piece geometry: Hopf/Proof/LCP/GlobalAssembly.lean,
  `SpecialPeriods.Threefold.localPieceChartedSpace`, `localPiece_isManifold`.
  Local transition regularity: `gluingData_transition_holomorphic`, whose
  inputs are local overlap regularity and inverse-overlap regularity.
- Scalar restriction: Lib/Geometry/Manifold/RestrictScalars.lean,
  `IsManifold.restrictScalars`, `ContMDiffOn.restrictScalars`.
  Equality on source corresponds to Mathlib `contMDiffOn_congr`.
- Existing native gluing atlas and formula (2):
  Lib/Geometry/Manifold/Gluing/OverBase.lean,
  `ThreefoldGluing.Data.chartedSpace`, `gluedChart_transition_apply`,
  `isManifold_of_contMDiffOn_transition`. The topology and overlap
  identifications come from Lib/Topology/Gluing/OverBase.lean.
- Native Hausdorffness/countability are in W4W1/CenterTopology.lean; model
  dimension is the existing equality `SpecialPeriods.Threefold.real_dimension`,
  not an additional global-carrier theorem.

The source census supports every mathematical input above. Exact instance,
scalar/order coercion and export checks remain future alignment work, not a
claim of completed formalization. No probes, builds or production edits were
performed for this draft.
