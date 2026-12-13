# Reviewed background: C1 and finite-piece length-distance conventions

Frozen 2026-09-30 after DIFFERENT mathematical GO, without corrections.
Accepted draft SHA256 6e12b2b7ae984cc24da8766dc845e7e22f3f8336b71bf892d83fb0e51655380a.
Review CENTER_LCP_FREE_IDEAL_REFLECTION_C5_CONVENTION_TEXTBOOK_REVIEW.md
SHA256 7fa6d3471785af8c38b5f550c427cd98d0729df096cd9cd14049f580ff5afc2e.
Root read both complete artifacts and verified their exact identities.
The complete reviewed draft follows byte-for-byte. Its draft/pending-review
wording below is historical and superseded by this freeze.
This is supplementary ordinary background for the existing canonical G01.l
convention obligation, not a change to the original reflection proof, model
metrics, curve families or two-way infimum argument. No formal interface,
new mandatory library boundary or implementation readiness is asserted.

# Two conventions for Riemannian length distance

2026-09-30. DRAFT supplementary background, awaiting DIFFERENT mathematical
review. Not adopted into the canonical proof; no formal interface or new
mandatory library boundary is asserted.

## Setting and admissible curves

Let M be a finite-dimensional smooth manifold with a smooth positive
Riemannian metric g. All tangent norms and lengths in this argument come
from this single metric. Fix points x,y in M. We take infima in the ordered
set [0,∞], with the infimum of the empty set equal to ∞.

The first family consists of C1 paths c:[0,1]→M with c(0)=x and c(1)=y.
C1 on a closed interval means C1 up to its boundary, with one-sided
derivatives there. It does not mean that a global C1 extension to the real
line is supplied. Its length is

    L(c) = ∫₀¹ ‖c′(t)‖g dt.

For purposes of the infimum, this nonnegative real number is regarded as
an element of [0,∞]. Write d₁(x,y) for the infimum of these lengths.

The second family consists of data a≤b, a continuous curve γ:[a,b]→M,
and a finite weak subdivision

    a = t₀ ≤ t₁ ≤ … ≤ tₙ = b,

where n may be zero, γ(a)=x and γ(b)=y. On every strict piece tᵢ<tᵢ₊₁,
the restriction of γ to [tᵢ,tᵢ₊₁] is C1 up to both endpoints. No derivative
condition is imposed on a repeated-cut piece. Velocities from neighboring
pieces need not agree at a joint. Its length is the finite real sum

    Lpw(γ) = Σᵢ₌₀ⁿ⁻¹ ∫ₜᵢᵗᵢ₊₁ ‖γ′ᵢ(t)‖g dt,

with each repeated-cut contribution defined to be zero. Here γ′ᵢ is the
within-piece velocity, including one-sided endpoint velocities on strict
pieces. We again regard this sum as a member of [0,∞], and write dpw(x,y)
for the infimum over all these data, not over a fixed subdivision.

Using curves defined on the whole real line with these conditions only on
the specified interval gives the same family for this purpose. Restriction
forgets outside values. Conversely any such interval curve can be extended
constantly with its endpoint values on the two outer rays. This preserves
the interval curve and endpoints and supplies no claim of global C1
regularity. When a=b it extends the single value constantly.

On a strict piece the velocity norm is continuous on a compact interval:
the piece is C1 and the metric is smooth. Hence it is bounded and integrable,
and its integral is a finite nonnegative real number. There are only finitely
many pieces, so Lpw is finite and nonnegative. The same argument applies
to L(c). We use the already established length facts that this piece sum
does not depend on the chosen admissible subdivision, that joint values
of a speed representative do not affect its integral, and that it agrees
with the nonnegative integral of speed. In particular, embedding the real
sum in [0,∞] is the same as adding the embedded piece lengths; no signed
or infinite-subtraction operation occurs.

## Earlier C1-distance background and its logical role

The following properties of d₁ are available independently of the proposed
comparison with dpw:

1. d₁(z,z)=0 for every z.
2. d₁(u,w)≤d₁(u,v)+d₁(v,w) for all u,v,w, in [0,∞].
3. If c is C1 on any closed interval [s,t] with s≤t, then
   d₁(c(s),c(t))≤L(c|[s,t]).

These are properties of the C1-defined infimum, not assumptions that it
already equals a piecewise-defined distance. The single-interval comparison
uses the same metric length and exact endpoint values. The C1 triangle
inequality has an independent proof using near-infimum C1 paths made locally
constant at their joining endpoints, and then concatenating those paths.
It does not assume the present equality of curve-family infima. No theorem
smoothing every given piecewise curve with exactly unchanged length is
needed here.

## First comparison: dpw(x,y) ≤ d₁(x,y)

Take any C1 path c:[0,1]→M from x to y. Regard it as a finite-piece path
with a=0, b=1, n=1, t₀=0 and t₁=1. Its continuity and C1 condition are
exactly the required conditions for this single strict piece. Endpoints
are still x and y. The within-piece velocity is the original interval
velocity; any choice of values at the two endpoints has no effect on the
integral. Thus Lpw(c)=L(c), both as real numbers and in [0,∞].

By the defining infimum, dpw(x,y)≤L(c). This holds for every member of the
C1 family, so dpw(x,y) is a lower bound for that family's lengths. The
greatest-lower-bound property therefore gives dpw(x,y)≤d₁(x,y).
If the C1 family is empty, the same conclusion is simply dpw(x,y)≤∞;
the argument does not assume existence of a minimizing or any C1 path.

## Second comparison: d₁(x,y) ≤ dpw(x,y)

Take any admissible finite-piece curve and weak subdivision. Put
xᵢ=γ(tᵢ) and let ℓᵢ be its ith piece length, regarded as an element of
[0,∞]. We first show d₁(xᵢ,xᵢ₊₁)≤ℓᵢ for every i<n.

If tᵢ<tᵢ₊₁, this is exactly the earlier C1 closed-interval comparison
applied to that restriction, with its actual endpoints and one-sided
regularity. If tᵢ=tᵢ₊₁, then xᵢ=xᵢ₊₁ because both are evaluations of the
same function at the same parameter. The diagonal identity gives distance
zero, and ℓᵢ=0 by the repeated-cut convention. These two cases exhaust weak
endpoint order. In particular, no derivative is requested on a singleton.

For completeness, the finite triangle-chain step is the following induction.
For every k with 0≤k≤n, claim

    d₁(x₀,xₖ) ≤ ℓ₀ + … + ℓₖ₋₁.

At k=0 both sides are zero, the right side being the empty sum. If the
claim holds at k<n, the triangle inequality and the piece bound give

    d₁(x₀,xₖ₊₁)
      ≤ d₁(x₀,xₖ) + d₁(xₖ,xₖ₊₁)
      ≤ (ℓ₀ + … + ℓₖ₋₁) + ℓₖ.

Addition is monotone in [0,∞], so this inference is valid even without
any prior finiteness assertion about the distances. At k=n the endpoint
conditions give x₀=x and xₙ=y. Finite additivity of the nonnegative
real-to-extended embedding identifies the right side with Lpw(γ).
Thus d₁(x,y)≤Lpw(γ).

If n=0, the subdivision conditions force a=b and its two prescribed
endpoint values coincide, so x=y. The base case of the same induction
already proves the result with length zero. If a=b and n>0, monotonicity
forces every cut to equal a; all pieces and all chain terms are zero.
For a<b, any mixture of strict and repeated pieces is covered by the two
piece cases above; no strictness of the full subdivision is assumed.

We have shown that d₁(x,y) is a lower bound for the length of every member
of the finite-piece family. Taking its infimum gives d₁(x,y)≤dpw(x,y).
If that family is empty the inequality is d₁(x,y)≤∞, again without an
existence assumption.

## Equality, infinite cases and the real-distance qualification

The two comparisons prove d₁(x,y)=dpw(x,y) in [0,∞] for every x,y.
No minimizer is required. In particular, if the C1 family is empty, its
infimum is ∞ and equality forces dpw(x,y)=∞. Since every admissible
finite-piece curve has finite length, this also rules out such a curve.
Conversely an empty finite-piece family has infimum ∞; single-piece
inclusion already rules out any C1 path. Thus no disconnected/no-path case
was suppressed by replacing the extended infimum with a real number.

To conclude that the common value is a finite real distance for a specific
pair, one must supply a path-existence witness of finite length. For example,
an admissible finite-piece curve provides a finite upper bound by the
second comparison; a C1 path does so directly. To conclude finiteness for
all pairs, such witnesses must be available for all pairs. This proof does
not supply model-specific witnesses or assume them. Nor does it prove the
separate local positivity/topology facts about Riemannian length distance;
it only identifies which infimum convention those independent facts concern.

## Separate provenance note

This proposed reusable background fills the convention obligation isolated
in C5_DISTANCE_CONVENTION_CENSUS.md (40a65e44), for canonical background40–45
and length statement88–93. It leaves the canonical proof and G01.l's two-way
same-family model infimum argument unchanged. No new metric, model-distance
proof, exact-length global smoothing requirement, formal signature or
implementation is proposed. No unresolved mathematical point was found in
this bounded draft; a DIFFERENT review is required before adoption.
