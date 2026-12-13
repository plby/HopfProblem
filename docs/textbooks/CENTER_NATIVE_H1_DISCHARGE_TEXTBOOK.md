# Native degree-one integral homology — AUTHOR DRAFT

## Ordinary mathematical statement and proof

Let X be the actual zero-framed glued Center: the quotient obtained by gluing its regular piece, finite-cap pieces and cusp piece by the prescribed zero-framing gluing maps, with its quotient topology. Then its integral singular homology in degree one is zero:

H₁(X; ℤ) = 0.

Here zero means the trivial abelian group, or equivalently that every integral singular one-dimensional homology class is zero. This is an unconditional conclusion for this fixed constructed space.

Proof. Let R be the regular piece, let r₀ be its existing marked point, and let i : R → X be the regular inclusion supplied by the gluing construction. Put x₀ = i(r₀). This is a point of the actual quotient X, so X is nonempty. The banked native simple-connectivity theorem applies to this same X. In particular, X is path connected and its based fundamental group π₁(X,x₀) is trivial: every based loop represents the identity class.

The degree-one integral Hurewicz theorem states that for any path-connected topological space Y and point y ∈ Y, the Hurewicz homomorphism induces an isomorphism

π₁(Y,y) / [π₁(Y,y), π₁(Y,y)] ≅ H₁(Y; ℤ).

The quotient on the left is the abelianization of the based fundamental group. This form requires no CW, local contractibility, separation or other nice-space hypothesis. Its hypotheses hold here by the preceding paragraph. Applying it to (X,x₀), the left-hand group is the abelianization of the trivial group and hence has only its identity element. The isomorphism is surjective and sends that identity to zero. Thus every element of H₁(X; ℤ) is zero, proving the assertion. ∎

## Separate provenance and scope receipt

Source ground supplied by coordinator: Pass64 FINAL GO, commit 03de2e9fcca66d1cde242b64a04328e40b0d7c73. The complete H1 planning note was read and its SHA256 matched ac8cf98025e56230ff24a9a1967ab8eb6d82e3dc24dc5dc766b3e14cf11b3d1e; this is not proof acceptance.

The plan §2 locates the native point at `W4W1/CenterNativeFundamentalGroup.lean:330–333`, its regular inclusion at 120–122, and banked native simple connectivity at 1323–1334. Native SC and its reviews are accepted inputs, not re-proved or re-reviewed here.

Generic provenance: `Lib/docs/C.md` §14, lines 691–697, invokes degree-one Hurewicz (Hatcher Theorem 2A.1). Lines 1246–1254 record the historical review and incorporated corrections. `Lib/docs/C-STAGE2-REVIEW.md:1–14` is the recovered §§1–16 review; the original reviewer's identity is not recorded. Recovery is not a new mathematical review. `Lib/docs/C14-NATURALITY.md:8–32,43–51` links that source to the existing degree-one bridge; it discloses a design-review attribution limitation and no preimplementation compiled interface probe. No independent certification is invented here.

The actual theorem form was checked by source reading: `Lib/AlgebraicTopology/Hurewicz/Degree1.lean:1003–1007,1027–1029` gives the isomorphism and loop-class surjectivity for a path-connected space with a point; `Naturality.lean:208–220` specializes to simple connectivity and a point. This was a hypothesis check, not a renewed proof review or compilation.

No-added-hypothesis check: the point, nonemptiness and path connectivity come from existing native geometry and banked native SC on the same quotient. No endpoint assumption, W3, analytic atlas, compactness, smoothness, sphere or homeomorphism is used. The conclusion is integral singular H1, not sheaf cohomology and not H2 vanishing.

This narrow specialization is intended to support one future CHARGED receipt at CenterSphereCohomology, discharging the explicit H1 input of the separately owned NS surjectivity work. No typed signature, decomposition, placement decision or consumer rewrite is made here. No dependency-removal measurement or full-reduction completion is claimed.

Status: AUTHOR DRAFT ready for a DIFFERENT ordinary mathematical reviewer. No mathematical gap found in applying the banked inputs. Only this new notes artifact was authored; no production edit, probe, compiler, dependency tool, process polling, staging or commit was performed. No active command or unfinished verification belongs to this author. Next action: coordinator releases the independent ordinary review; later axes remain unreleased by this draft.


## Canonical integration metadata — outside the mathematical text

Current status: ordinary mathematical GO, no corrections; canonical publication by d2eb4136 under coordinator root d84b3a. The preceding complete draft, including historical status and provenance, is conserved verbatim. Its AUTHOR DRAFT and awaiting-review wording is historical and superseded by this paragraph only.

Author02c32ca4; different reviewer924e743c. Source: CENTER_NATIVE_H1_DISCHARGE_TEXTBOOK_DRAFT.md, SHA256 7681db59a70bdfb9c12eec92eb75ced10357ff352f23915c062d8e4b700f07fa. Review: CENTER_NATIVE_H1_DISCHARGE_TEXTBOOK_REVIEW.md, SHA256 bd9958dd4a70b7f331a61743dba1e07b334c85514573104dd086488ea05b87ff. Coordinator fully read and hash-accepted the review. H1 is unconditional. No certified Lean interface, H2 vanishing, or later-axis release is claimed. See CENTER_NATIVE_H1_H2_CANONICAL_RECEIPT.md for publication identity and preservation checks.
