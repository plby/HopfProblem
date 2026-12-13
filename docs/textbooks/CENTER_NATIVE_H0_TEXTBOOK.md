# Native zeroth homology from the connected cover

2026-09-19. CANONICAL — independent ordinary GO, no corrections.
Integral homology is unreduced singular homology throughout.

## Native geometric inputs and conclusion

Let M be the actual native zero-framing center. Let U be its native regular
patch and V_c,V_3,V_4 its three native filling patches. Retain the following
established geometric receipts on M itself: U is nonempty and path connected;
each V_i is path connected; U∩V_i is nonempty for each i; and

    M = U ∪ V_c ∪ V_3 ∪ V_4.

Path connectedness here means that any two points can be joined by a continuous
path lying in the indicated subset. These receipts concern the actual native
patches, not patches transported from another ambient carrier. We will prove
that M is nonempty and path connected, then exhibit the integral homology
isomorphism

    ε̄:H_0(M;ℤ) → ℤ

induced by summing the coefficients of a zero-chain. Its inverse sends an
integer n to n times the class of any point of M. Both maps and inverse laws
will be identified; this is not merely an abstract rank calculation.

## Paths through the finite native cover

We first spell out the elementary union argument. Suppose A and B are path
connected subsets of a space and choose z∈A∩B. Given x,y∈A∪B, choose for
each endpoint one of A,B containing it. Within that chosen subset, there is
a path α from x to z and a path β from z to y, since z belongs to both.
Concatenate them by following α(2t) for 0≤t≤1/2 and β(2t−1) for
1/2≤t≤1. The two formulas agree at1/2, where both equal z, so the pasting
lemma on these two closed subintervals makes a continuous path. It has
endpoints x,y and lies in A∪B. Thus the union is path connected and is
nonempty because it contains z. This argument needs no separation property
of the ambient space and does not require the two subsets to be disjoint.

Now start with A_0=U and successively set A_1=A_0∪V_c,
A_2=A_1∪V_3 and A_3=A_2∪V_4. At each step the previous union contains U,
so its intersection with the new filling contains the given nonempty
intersection U∩V_i. The preceding union argument proves inductively that
all A_j are path connected. They are all nonempty since U is nonempty.
The cover identity says A_3=M, so M is nonempty and path connected. Fix
a point x_0∈U⊆M. No simple-connectivity, homology or recognition result
was used to obtain these paths.

## Zero-chains, path boundaries and augmentation

For any topological space X, a singular zero-simplex is the choice of a
point x∈X. Write [x]_0 for its generator in the free abelian zero-chain
group C_0(X;ℤ). Every zero-chain is a finite integer linear combination
z=Σ_j n_j[x_j]_0. Repeated points may be combined, and zero coefficients
discarded. Define the augmentation homomorphism ε:C_0(X;ℤ)→ℤ by

    ε(z)=Σ_j n_j.

It is well defined as the unique homomorphism sending each free generator
[x]_0 to1. In degree zero every chain is a cycle, because the unreduced
singular chain complex has zero differential out of C_0. Thus
H_0(X;ℤ)=C_0(X;ℤ)/image(∂_1).

With the usual oriented identification of the one-simplex with [0,1],
a continuous path γ from x to y is a singular one-simplex and its boundary
is [y]_0−[x]_0. Its augmentation is1−1=0. A general one-chain is a finite
integer linear combination of such simplices, so linearity shows that the
augmentation of its boundary is zero too. Consequently ε annihilates
image(∂_1) and descends to a homomorphism ε̄:H_0(X;ℤ)→ℤ. Denote the
homology class of [x]_0 by [x]; then ε̄([x])=1 for every point.

Apply this to M. For any x∈M, path connectedness supplies a path from x_0
to x. Its boundary is [x]_0−[x_0]_0, so [x]=[x_0] in H_0(M;ℤ).
There is no requirement that the path be unique: any such path proves
the same equality of these two fixed classes.

## The explicit inverse and its two laws

Define η:ℤ→H_0(M;ℤ) by η(n)=n[x_0], using integer multiplication in the
abelian homology group. This is a homomorphism since
(n+m)[x_0]=n[x_0]+m[x_0] and0[x_0]=0. Negative coefficients mean additive
inverses; no nonnegativity restriction is imposed.

For any homology class a, choose a finite zero-chain representative
Σ_j n_j[x_j]_0. The point-class equalities proved above imply

    a = Σ_j n_j[x_j] = Σ_j n_j[x_0] = (Σ_j n_j)[x_0].

These identities hold for arbitrary integer coefficients, since multiplying
equal group elements by any integer preserves equality. Since ε̄(a)=Σ_j n_j,
the displayed equation is η(ε̄(a))=a. The value ε̄(a) is independent of the
chosen representative because augmentation annihilates boundaries.

Conversely, for every n∈ℤ, homomorphicity and ε̄([x_0])=1 give

    ε̄(η(n)) = ε̄(n[x_0]) = n ε̄([x_0]) = n.

Thus ε̄ and η are inverse homomorphisms, hence inverse integer-linear maps.
In particular ε̄ is the required integral H0 isomorphism and the class of
each point maps to1. If x_1 is chosen in place of x_0, a path between them
gives [x_1]=[x_0], so n[x_1]=n[x_0] for every n. The inverse is therefore
independent of the chosen point; the forward augmentation was already
defined without choosing one. This completes the native H0 calculation.

## Reusable content and separate bounded provenance

The finite union path argument and the augmentation equivalence for every
nonempty path-connected space are FREE topology/algebraic topology. The
selection of these actual native patches and their existing geometric
receipts is CHARGED. No new general lemma or formal file is selected here;
reuse and placement belong to later stages.

Source ground is hopf center-solution cdeb00ff3bc5e0dbd7d831be0f33d4f5ff181efe.
Read immediate statements/bodies in W4W1/CenterChargedAssembly.lean:
Space is the native twisted-star carrier, and liftedPatch is its actual
lifted base-cover patch. liftedPatch_isPathConnected (26) uses the native
charted-space local path connectedness, native projection properness and
connected fibers, together with base-patch connectedness.
liftedPatch_regular_inter_nonempty (62) comes from the corresponding native
intersection path-connectedness proof using the same projection/fiber data.
partialPatch_isPathConnected (162) is the finite-insertion union argument;
partialPatch_univ (135) uses jointly-surjective native inclusions to prove
coverage. At framing zero these are exactly the inputs above. None of the
inspected immediate bodies calls zeroComparison or an old ambient H0,
simple-connectivity or recognition theorem. Their retained local geometry
was not transitively audited; no stronger dependency-independence claim is made.

Current CenterSphereCohomology.centerHomologyZeroEquiv (92) instead composes
zeroComparison on H0 with the original singularH0Equiv. Its eventual native
H0-to-integers conclusion and existing consumers are to be preserved; this
ordinary draft does not change source or claim the old forward map has been
proved equal to the augmentation described here. The direct argument needs
neither that comparison nor the old ambient H0 equivalence as an input.

No ordinary mathematical gap found at this scope. No API census, formal
signature/design/proof/probe/compiler/build/closure, production change,
concurrent-job inspection, child, commit or /tmp use. Stop at this draft for
one different-agent mathematical review; native H4 remains the formal front.
Independent GO is CENTER_NATIVE_H0_REVIEW.md. The reviewed draft is archived
unchanged as CENTER_NATIVE_H0_TEXTBOOK_REVIEWED_DRAFT.md; only status and this
provenance were added. Additive placement is CENTER_NATIVE_H0_DECOMPOSITION.md.
