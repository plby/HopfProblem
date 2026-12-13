# Ideal-cusp paired boundary limits — canonical textbook proof

Frozen 2026-09-25 after DIFFERENT mathematical review, GO without corrections.
Draft SHA256 cd518f03edf1b761f779ec4d3c81741003e828b1041b45953c5c28813a5a4dbc.
Review SHA256 bba159d1ea954dc1853b7538455e443a58dd354ad0d12f9b0d74c52a2ccf7823.
The mathematical body below is unchanged from draft lines 6–144.

## Statement and established mathematical inputs

Put v=1+√2, a=−(v+1)/2, d=−1/2, κ=v/(2π), so κ>0 and
d=a+κπ. Let T={z∈ℂ:a<Re z<d, Im z>0, |z+1|>1}, and let
Δ={y∈ℂ:|y|<1}. For q≠0 put L(q)=a−iκ Log q, with principal
argument in (−π,π]. In particular Im L(q)=−κ log|q| in ALL directions.
These are exactly the data of CENTER_LCP_FREE_IDEAL_CUSP_TEXTBOOK.md,
SHA256 a848de9866cc5e063003ceae40d4348ade74a842e317ed0b00402475f0ae8778,
accepted with review ee83fb87449a298c7559e00c6c7d8b4a3ff9726001855c6db226d2347e477723.

Fix ANY homeomorphism e:T→Δ and ANY holomorphic representative f on T
agreeing with e. Fix ANY admissible established ideal germ: ε>0 and H
holomorphic on Bε, with all the conclusions of that canonical statement.
In particular upper q∈Bε has L(q)∈T and H(q)=f(L(q)); |H(0)|=1;
H has a strict complex derivative λ≠0 at zero; and throughout Bε,
|H(q)|<1 implies Im q>0, L(q)∈T and H(q)=f(L(q)).
The canonical whole-ball H nonvanishing and LOWER-only reflected-denominator
statements remain unchanged; no additional denominator assertion is needed.

Let X=ℂ∪{∞} be the one-point compactification, and i:ℂ→X its finite
embedding. A neighborhood basis at ∞ consists of {∞}∪i(ℂ\K), where K
is compact in ℂ. The finite embedding is an open topological embedding.
These are the usual one-point compactification facts for the locally compact,
noncompact Hausdorff plane. Set ζ=H(0). We prove |ζ|=1 and BOTH limits

f(z)→ζ as i(z)→∞ with z∈T,
and i(e⁻¹(y))→∞ as y→ζ with y∈Δ.

The first means: for every τ>0 some compact K⊂ℂ has
z∈T\K ⇒ |f(z)−ζ|<τ. The second means: for every compact K⊂ℂ some
ν>0 has y∈Δ and |y−ζ|<ν ⇒ e⁻¹(y)∉K. These describe relative
neighborhood limits, not a value of f at infinity or of e⁻¹ on the circle.
Both limits use the SAME supplied e,f,ε,H and ζ. Existence of such a pair
of limits for every e,f then follows by choosing a germ from the established
ideal theorem, only after proving this stronger any-admissible-germ assertion.

We use the existing general boundary-chart inverse-limit theorem in the
following ordinary form. In any topological space Y, let D⊂Y and let
E:D→Δ be a homeomorphism represented by F:Y→ℂ on D. Suppose Φ:ℂ→Y
is continuous at zero, G has a strict complex derivative λ≠0 at zero, and
on some neighborhood of zero, |G(q)|<1 implies Φ(q)∈D and F(Φ(q))=G(q).
Then E⁻¹(y), viewed in Y, tends to Φ(0) as y→G(0) within Δ.
No holomorphicity of F on Y or prior boundary extension is a hypothesis.
Indeed the strict inverse function theorem gives a local inverse k of G near
G(0), continuous there with k(G(0))=0 and G(k(y))=y. For y∈Δ sufficiently
near G(0), the source condition gives Φ(k(y))∈D and E(Φ(k(y)))=y.
Injectivity of E identifies its inverse with Φ(k(y)); continuity of Φ at zero
and of k proves the limit. All inverses of E here are evaluated only in Δ.

## Continuous proof

Define the exponential coordinate Q(z)=exp(i(z−a)/κ). Write z=x+it.
Then i(z−a)/κ=−t/κ+i(x−a)/κ, so
Q(z)=exp(−t/κ)(cos θ+i sin θ), where θ=(x−a)/κ.
If z∈T, the exact strip inequalities and d−a=κπ give 0<θ<π.
Consequently Q(z)≠0, Im Q(z)>0, |Q(z)|=exp(−t/κ), and the principal
argument of Q(z) is θ itself: θ already lies inside the principal interval.
Thus log|Q(z)|=−t/κ and
Log(Q(z))=−t/κ+i(x−a)/κ=i(z−a)/κ.
Substitution gives L(Q(z))=a−iκ·i(z−a)/κ=z. The sign and scale are
essential here; no unrestricted identity Log(exp u)=u is being asserted.
Conversely, for every q≠0, direct substitution and exp(Log q)=q give
Q(L(q))=exp(Log q)=q. This last identity does not assert L(q)∈T outside
its established upper small-ball domain.

We next relate escape to height, including its compactness content. For M>0,
the closed rectangle K_M={z:a≤Re z≤d, 0≤Im z≤M} is compact by the
Heine–Borel theorem in ℝ²: it is closed and bounded. Every z∈T with
Im z≤M lies in K_M. Therefore T points outside K_M have Im z>M.
In neighborhood language, as i(z)→∞ within i(T), height tends to +∞:
given any real height threshold choose M>max(0,threshold), and exclude K_M.
Conversely, every compact K⊂ℂ has bounded imaginary part, since the
continuous real function Im is bounded on a compact set (the empty K is
trivial). Hence height tending to +∞ forces escape from every such K.
This equivalence uses the bounded real strip and positive height in the
forward direction, not a claim that every plane escape has positive height.

In particular Q(z) tends to zero along T at infinity. Quantitatively, for
any b>0 put M_b=max(1,−κ log b+1). For z∈T\K_{M_b}, we have
t>M_b>−κ log b, so 0<|Q(z)|=exp(−t/κ)<b by κ>0 and strict
monotonicity of exp. Its upper-half-plane sign was proved independently.

Now fix τ>0. Continuity of H at zero gives η>0 such that
|q|<η and q∈Bε imply |H(q)−H(0)|<τ. Take b=min(ε,η)/2>0 and
K=K_{M_b}. For z∈T\K the coordinate q=Q(z) satisfies |q|<b<ε,
|q|<η and Im q>0. The established upper agreement, applied at precisely
this q, gives H(Q(z))=f(L(Q(z)))=f(z). All f evaluations in this
equality lie in T. Thus |f(z)−ζ|<τ, proving the first relative limit.
The real-modulus germ conclusion at q=0 already gives |ζ|=1.

For the inverse direction define the X-valued map on the WHOLE plane by
Φ(0)=∞ and Φ(q)=i(L(q)) for q≠0. We prove full continuity at zero,
not merely upper-relative continuity. Given any compact K⊂ℂ, choose M≥1
with Im z≤M for all z∈K. Let ρ=exp(−(M+1)/κ)>0. For every
0<|q|<ρ, regardless of its argument, the logarithm component identity gives
Im L(q)=−κ log|q|>M+1>M, so L(q)∉K. At q=0 the value Φ(q)=∞
also belongs to {∞}∪i(ℂ\K). Therefore the entire Bρ maps into this
neighborhood of infinity. The compact-complement neighborhood basis proves
continuity of Φ at zero. This proof requires neither continuity of L across
its negative-real cut at other points nor any finite value or finite limit
of L at zero. It uses only its imaginary component for nonzero arguments.

For clarity we transport every datum of the inverse theorem explicitly.
Let D=i(T)⊂X. The restriction j:T→D, j(z)=i(z), is a homeomorphism:
it is a bijection onto its image and both it and its inverse are continuous
by the subspace property of a topological embedding. Define E=e∘j⁻¹:D→Δ.
This is a homeomorphism with E⁻¹=j∘e⁻¹. Define F:X→ℂ to equal f(z)
at i(z) for z∈T and to equal zero outside D. If f was supplied on all ℂ,
only its restriction to T is used in this definition. No continuity of F
on X is claimed or needed. For x=j(z)∈D we have F(x)=f(z)=e(z)=E(x),
so F represents exactly the transported SAME homeomorphism on D.

Apply the general theorem with Y=X, this D,E,F, G=H and Φ as above.
The space X has its specified topology; E is the homeomorphism just checked;
F agrees with E on D; and Φ is continuous at zero with Φ(0)=∞.
The germ supplies the strict derivative λ≠0. If H is only specified on
Bε, give it arbitrary values off that ball; its strict derivative and all
local statements at zero are unchanged. Finally for |q|<ε and |H(q)|<1,
the full source triple gives Im q>0, L(q)∈T and H(q)=f(L(q)). In
particular q≠0 (also |H(0)|=1 already rules out q=0 under this premise).
Hence Φ(q)=i(L(q))∈D and F(Φ(q))=f(L(q))=H(q). This verifies the
entire eventual source condition on an actual neighborhood Bε, without
evaluating L at zero and without evaluating f outside T.

The inverse theorem now yields E⁻¹(y)→∞ as y→H(0)=ζ within Δ.
Since its value in X is E⁻¹(y)=j(e⁻¹(y))=i(e⁻¹(y)), this is exactly
the second promised limit, with the same ζ as the first. Specializing its
neighborhood conclusion to {∞}∪i(ℂ\K) gives the stated compact-escape
form for each K; the finite inverse values cannot equal ∞.

The argument held for every supplied e,f and every admissible ε,H. The
established ideal germ existence therefore supplies such witnesses whenever
e,f are supplied. No chosen normalization, old ideal-limit theorem, finite
logarithmic extension, off-domain analytic premise, other boundary case or
global compactified-domain classification enters the proof. Exponential and
logarithm identities with their branch hypotheses, compact escape, embedding
transport and the general inverse theorem are reusable mathematics; only the
displayed strip constants, T and the actual ideal-germ inputs are specific
to this construction. This ends the ordinary proof, before later axes.
