# Corner-three chart and analytic boundary germ

CANONICAL ORDINARY PROOF — mathematical GO. Coordinator verified exact preservation of the reviewed mathematical text; only metadata/provenance packaging differs.

Ordinary mathematical GO, no corrections, was independently supplied by reviewer8f6b5dae for authorc9e41795's complete draft. This canonical mathematical text conserves draft lines5–69 verbatim. Historical source provenance and the author checkpoint remain in the immutable draft, rather than being duplicated here.

Author artifact: CENTER_LCP_FREE_CORNER3_TEXTBOOK_DRAFT.md
SHA256 f75ab3b7b32bf5afff052a81c33781c729afeecaab358ce338949c9358fe8a76.
Independent review: CENTER_LCP_FREE_CORNER3_TEXTBOOK_REVIEW.md
SHA256 4c90a37f5e38346feec9efd8af37b8aef49c5ca3ae56234387c8f9fba0398942.

No LCP theorem is a mathematical premise. Only the bounded corner-three chart, independent disc-map existence and germ are accepted. No typed interface, implementation, global uniformization, period/cusp construction, endpoint or complete LCP-independence certificate is supplied. Additive decomposition, placement and certified alignment remain separate later stages.

## Statement and conventions

Put s=√3, b=s/2, w₀=1+√2, a=−(w₀+1)/2, c=−1/2+ib, and
T={z∈ℂ : a<Re z<−1/2, Im z>0, |z+1|>1}.
Use Arg z∈(−π,π] for z≠0. Define r(0)=0 and
r(w)=|w|^(1/3) exp(i Arg(w)/3) for w≠0. Set
C(u)=(c−conj(c)u)/(1−u), and φ(w)=C(r(w)) wherever r(w)≠1.
All claims below concern a ball on which this denominator is nonzero; values outside it are immaterial.

There exists δ>0 such that φ is holomorphic on Bδ∩{Im w>0}, continuous on Bδ∩{Im w≥0}, maps the former into T, and maps every real t with |t|<δ outside T. For every w∈Bδ, Im φ(w)>0 and
((φ(w)−c)/(φ(w)−conj(c)))³=w.
Here Bδ={w:|w|<δ}; continuity on the closed-upper part is relative continuity, not a claim about the lower side of the negative real ray.

Moreover T admits a conformal homeomorphism f onto the unit disc. For every such f there are ε>0 and H holomorphic on Bε with H=f∘φ above the real axis and H(w)=1/conj(f(φ(conj w))) below it. On the real diameter |H|=1; H'(0)≠0; H is strictly complex differentiable at 0; and throughout Bε,
|H(w)|<1 ⇔ Im w>0.
Consequently |H(w)|<1 implies φ(w)∈T and H(w)=f(φ(w)) there. No normalization of f is required.

## Proof: the fixed concrete geometry

For u=x+iy with |u|<1, put d=|1−u|²>0. Since c=−1/2+ib,
C(u)=−1/2+ib(1+u)/(1−u).
Multiplication by 1−conj(u) gives
Re C(u)=−1/2−s y/d,
Im C(u)=b(1−|u|²)/d,
and |C(u)+1|²−1=(3x−s y)/d.
For the last identity, C(u)+1=(ρ−conj(ρ)u)/(1−u), where ρ=1/2+ib, |ρ|=1 and ρ²=−1/2+ib. Thus the difference of squared numerator and denominator norms is 2x−2 Re(ρ² conj(u))=3x−s y. In particular Im C(u)>0, Re C(u)<−1/2 iff y>0, and |C(u)+1|>1 iff 3x−s y>0.

Let g=−1/2−a=w₀/2>0 and choose
R=min(1/2,g/(4s)), δ=R³>0.
For |w|<δ the root norm formula gives |u|=|r(w)|<R. Therefore |1−u|≥1−|u|>1/2, and
|C(u)−c|=s|u|/|1−u|<2sR≤g/2.
It follows that Re C(u)>−1/2−g/2>a, for EVERY w in this ball, irrespective of its argument. Together with the three identities this proves the exact local equivalence
C(u)∈T ⇔ y>0 and 3x−s y>0
for all |u|<R. The strict left-strip bound and positivity of the imaginary part have not been omitted from this equivalence.

If Im w>0 then θ=Arg(w)/3 lies strictly between 0 and π/3. Writing u=q(cos θ+i sin θ), q=|w|^(1/3)>0, gives y>0 and
3x−s y=2s q sin(π/3−θ)>0.
Thus φ(w)∈T. If t>0 is real, r(t)=t^(1/3)>0, so y=0 and Re φ(t)=−1/2: φ(t)∉T. If t<0, Arg(t)=π, hence r(t)=|t|^(1/3)(1/2+i s/2); then 3x−s y=0 and |φ(t)+1|=1, again excluding T. At t=0, φ(0)=c, Re c=−1/2 and |c+1|=1, so both strict boundary conditions fail.

For all w∈Bδ, the already proved formula for Im C proves Im φ(w)>0, including on and below the cut. Also
C(u)−conj(c)=(c−conj(c))/(1−u)=is/(1−u)≠0,
C(u)−c=is u/(1−u).
Their quotient is u. The polar formula proves r(w)³=w for w≠0, and the definition proves it at 0. This establishes the required cubed identity on the ENTIRE ball, with both denominators justified.

On the upper half-plane the logarithm with this argument is holomorphic, so r(w)=exp(log(w)/3) is holomorphic there. C is holomorphic off u=1; hence φ is holomorphic on the upper half-ball. On the closed upper half-plane away from 0, the argument is continuous relative to that half-plane, including limit π at a negative real point. At 0, |r(w)|=|w|^(1/3)→0 from every direction. Thus r, and consequently φ, are continuous on the closed-upper part of Bδ. These facts assert no holomorphicity on the whole ball and no two-sided continuity along the negative real cut away from 0.

## Existence of the disc map

The general Riemann mapping theorem used here says that every nonempty simply connected proper open subset of ℂ admits a biholomorphic map onto the unit disc. No boundary extension is part of this input.

For real x define h(x)=√max(0,1−(x+1)²), a continuous nonnegative function. For y>0, the condition (x+1)²+y²>1 is equivalent to y>h(x). Indeed, when 1−(x+1)²≤0 both conditions follow from y>0, and when it is positive the equivalence follows by squaring positive numbers. Consequently
T={x+iy:a<x<−1/2, y>h(x)}.
The map (x,v)↦x+i(v+h(x)) is a homeomorphism from the convex open strip S=(a,−1/2)×(0,∞) onto T, with inverse z↦(Re z,Im z−h(Re z)). Both maps are continuous by the displayed formulas. The interval is nonempty because g>0. Thus S is nonempty and contracts to any fixed point of S by straight-line interpolation; transporting this contraction proves T contractible and in particular connected and simply connected. T is open from its original strict continuous inequalities, nonempty by the homeomorphism, and proper since 0∉T. All Riemann mapping hypotheses hold. Choose any resulting conformal disc homeomorphism f. Its restriction to T is holomorphic; no value of f outside T is used below.

## General boundary input and its application

We use the following general boundary form of Schwarz reflection. Let D⊂ℂ carry a homeomorphism e onto the open unit disc, represented by a function f holomorphic on D. Let U⊂ℂ be open, let x₀∈ℝ∩U, and let ψ be holomorphic on U∩{Im z>0} and continuous on U∩{Im z≥0}. Assume ψ maps U∩{Im z>0} into D and ψ(t)∉D for every real t∈U. Then, on some ball about x₀, there is a holomorphic H agreeing with f∘ψ above and with 1/conj(f(ψ(conj z))) below the real axis, having modulus one on the real diameter. It is strictly complex differentiable at x₀ with H'(x₀)≠0, and near x₀ one has |H(z)|<1 iff Im z>0. These are the hypotheses and conclusions of the general half-chart boundary theorem; chart injectivity, a pre-existing boundary value of f, and a global sphere map are NOT hypotheses. We invoke this general theorem, not a corner-specific version.

For clarity, the boundary norm mechanism does not assume the germ: if upper points zₙ→t∈U had |f(ψ(zₙ))|≤q<1, compactness of the closed disc of radius q and continuity of e⁻¹ would give a subsequence with ψ(zₙ)→p∈D. Closed-upper continuity also gives ψ(zₙ)→ψ(t), contradicting ψ(t)∉D. Thus the modulus tends to one. The general theorem supplies reflection and the nonzero derivative from these hypotheses; it is standard background here, not an additional unproved concrete-geometric premise.

Apply it with D=T, e=f, ψ=φ, U=Bδ and x₀=0. The disc homeomorphism and holomorphic f were just obtained without boundary assumptions. U is open and contains 0 because δ>0. Upper holomorphicity, closed-upper continuity, the mapping into T, and exclusion of every real point of U were all proved using the same δ. These exhaust the hypotheses. We obtain a radius η>0 and H with the asserted analytic reflection identities, unit real boundary values, strict derivative and H'(0)≠0. In one complex variable holomorphic functions are analytic, so this also gives analyticity near every point of the resulting ball.

Choose q>0 so that the theorem's local side equivalence holds on Bq. Since |H(0)|=1 and H is continuous at 0, choose k>0 so that |H(w)|>1/2 on Bk. Now take one final radius ε=min(δ,η,q,k)/2>0. All conclusions hold simultaneously on Bε. If Im w<0 and |w|<ε, then conj w lies in the upper half of Bε, where f(φ(conj w))=H(conj w)≠0; thus the reflected expression has a genuinely nonzero denominator. This also explains why the possible zero of f elsewhere in T causes no difficulty. For |H(w)|<1, the side equivalence gives Im w>0, the concrete chart gives φ(w)∈T, and upper agreement gives H(w)=f(φ(w)). This is the required local source correspondence. The proof of the bounded statement is complete.

A later normalized disc map, once independently constructed and proved to have these same disc-homeomorphism and holomorphicity properties, may be substituted for f. Nothing here constructs that normalization or identifies any global quotient with a sphere. Corner four, the ideal cusp, reflected global uniformization, period functions, matched cusp data, toric quotients, the full concrete Center and both endpoints remain outside this proof.
