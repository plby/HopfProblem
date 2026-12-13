# A six-sphere map realizing a specified homology generator

Reviewed canonical proof, 2026-09-18. Independent GO without corrections:
CENTER_GENERATOR_MAP_REVIEW.md, reviewed corrected draft SHA-256
55b14af6dc1ccde764b8266b79c60bd09fcc1178f7e86d034f925bcb123d00c6.
Only reviewed-status metadata changed; mathematical text is preserved verbatim. Notes only.

## Models, hypotheses and conclusion

Fix the standard unit six-sphere S⁶ in real seven-dimensional Euclidean space
with the fixed boundary-collapse model q:I⁶→S⁶. Here I=[0,1], and ∂I⁶ consists
of points with at least one coordinate 0 or 1. The chosen quotient model
identifies I⁶/∂I⁶ homeomorphically with S⁶; write b for the image of the collapsed
boundary. In particular q(0)=b, where 0 is the all-zero cube point. Regard q as
a based cube at b. Fix the integral source class

\[
\sigma=h_{S^6,b}([q])\in H_6(S^6;\mathbb Z),
\]

where h is the degree-six Hurewicz map with the standard cube-chain convention.
Equivalently σ is the homology class of the standard oriented cube cycle pushed
forward by q. This fixes the source class by the quotient map, not by an
independent choice of generator sign.

Let X be a simply connected topological space, choose x∈X, and suppose
π_k(X,y)=0 for every y∈X and k=2,3,4,5. Supply an integral linear equivalence
e:H₆(X;ℤ)→ℤ, and put c=e⁻¹(1).

There exists a continuous f:S⁶→X such that f(b)=x and
H₆(f)(σ)=c. Moreover the actual induced maps H₆(f) and
π₆(f):π₆(S⁶,b)→π₆(X,f(b)) are bijective. The latter is stated at the actual
image basepoint; the displayed basepoint equation identifies it with x.

## Naturality observation

For any continuous f:S⁶→X under these connectivity assumptions, bijectivity
of H₆(f) implies bijectivity of its induced π₆ map at b.
Indeed S⁶ is simply connected and its homotopy groups in degrees two through
five vanish. The same conditions hold for X at f(b) by the assumptions.
The degree-six Hurewicz theorem therefore gives isomorphisms

\[
h_S:\pi_6(S^6,b)\longrightarrow H_6(S^6;\mathbb Z),\qquad
h_X:\pi_6(X,f(b))\longrightarrow H_6(X;\mathbb Z).
\]

Naturality for the actual map f says, for every α∈π₆(S⁶,b),

\[
h_X(\pi_6(f)(\alpha))=H_6(f)(h_S(\alpha)).
\]

Applying h_X⁻¹ gives equality of functions
π₆(f)=h_X⁻¹∘H₆(f)∘h_S. Thus π₆(f) is a composition of bijections when
H₆(f) is bijective. This identifies the induced map itself, not an unrelated
abstract isomorphism between the homotopy groups.

## Construction and proof

The Hurewicz theorem at x gives a linear equivalence
h:π₆(X,x)→H₆(X;ℤ), because X is simply connected with the stated lower
homotopy vanishing. Let α=h⁻¹(c), so h(α)=c. In the cube model of the homotopy
group choose a continuous representative p:I⁶→X of α, constant at x on
∂I⁶. By the cube description of h, the homology class of p's standard cube
cycle is h([p])=h(α)=c.

Because p is constant on the whole collapsed boundary, the universal property
of the quotient supplies a continuous map f:S⁶→X with f∘q=p. The fixed
identification I⁶/∂I⁶≃S⁶ is the one in the statement. At the zero cube point,
f(b)=f(q(0))=p(0)=x, since 0 belongs to ∂I⁶. Thus the factorization controls
the actual basepoint without a separate basepoint-change choice.

Functoriality of the cube-cycle homology construction gives

\[
H_6(f)(\sigma)=H_6(f)([q\text{'s cube cycle}])
 =[ (f\circ q)\text{'s cube cycle}]
 =[p\text{'s cube cycle}]=c.
\]

This is the actual induced homology map of the factor f. It follows either
directly by postcomposing the singular cube chain or by Hurewicz naturality
for the quotient cube, using f∘q=p and f(b)=x.

Write T=H₆(f). For any z∈H₆(X;ℤ), the normalization e(c)=1 and linearity
give e(e(z)·c)=e(z)·1=e(z). Injectivity of e implies z=e(z)·c. Since
T(σ)=c, linearity of T now gives

\[
T(e(z)\cdot\sigma)=e(z)\cdot T(\sigma)=e(z)\cdot c=z.
\]

Hence T is surjective, with an explicit preimage for every z. To establish
injectivity we use the integral sphere homology calculation H₆(S⁶;ℤ)≃ℤ
and the supplied equivalence e; these imply that source and target of T are
isomorphic rank-one free integral modules. The target is Noetherian. The
standard Noetherian surjective-map criterion says that a surjective linear
map A→B is injective if B is Noetherian and there is an injective linear map
A→B. Here, writing s:H₆(S⁶;ℤ)→ℤ for the sphere homology equivalence, such
an injection is e⁻¹∘s:H₆(S⁶;ℤ)→H₆(X;ℤ). Thus that criterion applies to T itself and
proves it injective. In rank one the same criterion is visible by conjugating
T to a surjective endomorphism of ℤ: it is multiplication by its value at 1,
and surjectivity forces that integer to be ±1. Rank agreement alone would not
give this conclusion; the established surjectivity is essential.

We have proved T bijective. The naturality observation applied to this f now
proves bijectivity of its actual induced π₆ map. All assertions follow. The
chosen target sign is precisely c=e⁻¹(1); no geometric orientation or identity
with a separately chosen sphere map has been asserted. ∎

## Source appendix (outside the mathematical proof)

Bounded source census: CENTER_GENERATOR_MAP_EXTRACTION_CANDIDATE.md, checkpoint
`abcb24db671eaaedfd183ec41ddbdf5fd2f4cc1a`.
Existing assembly in `Hopf/Proof/Recognition.lean`: target Hurewicz/generator/
cube representative near217–268; degree-six homology surjectivity/bijectivity
near311–338; factor map/source class near367–379; π₆ naturality near397.
This draft does not replace old public choices or claim equality with them.

Existing FREE suppliers: DegreeSix Hurewicz equivalence and naturality;
CubeSphere quotient, point, factorMap, factorMap_quotient and
factor_cubeHomologyClass_cycle (dimension6, m=4); sphere homology equivalence;
Mathlib Noetherian injectivity criterion. Source class is
`Hurewicz.cubeHomologyClass (SphereCube.quotientLoop 6)`; basepoint is
`SphereCube.point 6` on `SphereCube.Sphere 6`. Exact general/DegreeSix class
alignment and universe-zero interfaces remain future typed checks.

No native H6 completion, smoothness, finite-cell construction, homotopy inverse
or finished recognition is claimed. No code, probes, builds, decomposition or
production edits performed. Stop for independent ordinary-math review.
